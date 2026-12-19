/-
  TileCert/Isa/TtgirOverflow.lean
  ===============================
  Address-sink 32-bit integer overflow, shift-UB, and address div-by-zero
  verification for Triton / Gluon MLIR (`.ttgir`), backed by the formally
  verified `TileCert.Hardware.IntRangeModel` abstract domain and
  `TileCert.Isa.OverflowSoundness` end-to-end `AddrIrInstr` certificates.

  Anti-noise discipline (matching PTX, SASS, and AMDGPU):
  - Strictly backward-slices from Triton pointer/memory address sinks
    (`tt.addptr`, `tt.make_tensor_ptr`, `tt.advance`, `tt.load`, `tt.store`,
    `tt.atomic_rmw`, `tt.atomic_cas`, `tt.*descriptor_load/store`).
  - Ignores non-address payload arithmetic (hashes, PRNGs, attention scores).
  - Recognizes safe 64-bit `arith.extsi` -> `arith.muli : i64` widening,
    constant `arith.andi` bitmask clamping, and bounded `tt.make_range`.
-/

import Std.Data.HashMap
import Std.Data.HashSet
import TileCert.Hardware.IntRangeModel
import TileCert.Isa.Common
import TileCert.Isa.OverflowCommon
import TileCert.Isa.OverflowSoundness

namespace TileCert.Isa.Ttgir

open TileCert.Hardware
open TileCert.Isa

private def hasSubT (s sub : String) : Bool :=
  (s.splitOn sub).length > 1

private def isIdChar (c : Char) : Bool :=
  c.isAlphanum || c == '_' || c == '.' || c == '$'

/-- Extract all `%ssa` tokens appearing in `s` (in order). -/
private def extractSsaRefs (s : String) : Array String := Id.run do
  let cs := s.toList.toArray
  let n := cs.size
  let mut out : Array String := #[]
  let mut i := 0
  while i < n do
    if cs[i]! == '%' then
      let mut j := i + 1
      while j < n && isIdChar cs[j]! do
        j := j + 1
      if j > i + 1 then
        let tok := String.ofList ((cs.extract i j).toList)
        out := out.push tok
      i := j
    else
      i := i + 1
  return out

/-- Parse a signed decimal integer literal (e.g. `42`, `-16`, `65536`). -/
private def parseMlirInt? (raw : String) : Option Int :=
  let s := trimStr raw
  if s.isEmpty then none
  else if s.startsWith "-" then
    match (s.drop 1).toString.toNat? with
    | some n => some (-(n : Int))
    | none   => none
  else
    match s.toNat? with
    | some n => some (n : Int)
    | none   => none

/-- Determine scalar element bit-width from the MLIR type suffix (`: i64`, `xi64`, `: i32`, `xi32`, `i16`). -/
private def mlirTypeBitWidth (rhs : String) : Nat :=
  let afterColon := match (rhs.splitOn " : ").tail? with
    | some parts => String.intercalate " : " parts
    | none       => rhs
  if hasSubT afterColon "i64" then 64
  else if hasSubT afterColon "i16" then 16
  else if hasSubT afterColon "i8" then 8
  else 32

/-- Parse a single MLIR line into `(lineNo, defSsa?, opName, rhsText, operandSsas)`. -/
private structure RawTtgirInst where
  lineNo   : Nat
  defSsa?  : Option String
  opName   : String
  rhs      : String
  operands : Array String
  deriving Repr, Inhabited

private def parseTtgirOpLine (lineNo : Nat) (raw : String) : Option RawTtgirInst :=
  let s := trimStr raw
  if s.isEmpty || s.startsWith "//" || s.startsWith "#" || s.startsWith "module" ||
     s.startsWith "}" || s.startsWith "tt.return" || s.startsWith "scf.yield" then
    none
  else if s.startsWith "tt.func" then
    some { lineNo, defSsa? := none, opName := "tt.func", rhs := s, operands := #[] }
  else if s.startsWith "%" && hasSubT s " = " then
    let parts := s.splitOn " = "
    let lhs := trimStr (parts.headD "")
    let rhs := trimStr (String.intercalate " = " parts.tail!)
    let defTok := trimStr ((lhs.splitOn " ").headD "")
    let opTok := trimStr ((rhs.splitOn " ").headD "")
    let opsPart := (rhs.splitOn " : ").headD rhs
    let opRefs := extractSsaRefs opsPart
    if defTok.startsWith "%" && !opTok.isEmpty then
      some { lineNo, defSsa? := some defTok, opName := opTok, rhs, operands := opRefs }
    else none
  else
    let opTok := trimStr ((s.splitOn " ").headD "")
    if opTok.startsWith "tt." || opTok.startsWith "ttg." || opTok.startsWith "ttng." then
      let opsPart := (s.splitOn " : ").headD s
      some { lineNo, defSsa? := none, opName := opTok, rhs := s, operands := extractSsaRefs opsPart }
    else none

private def isTtgirAddressSinkOp (op : String) : Bool :=
  op == "tt.addptr" || op == "tt.make_tensor_ptr" || op == "tt.advance" ||
  op == "tt.load" || op == "tt.store" ||
  op == "tt.atomic_rmw" || op == "tt.atomic_cas" ||
  op == "tt.descriptor_load" || op == "tt.descriptor_store" ||
  op == "tt.experimental_descriptor_load" || op == "tt.experimental_descriptor_store"

private def extractTtgirSinkSeedSsas (ins : RawTtgirInst) : Array String :=
  let op := ins.opName
  if op == "tt.addptr" then
    -- `tt.addptr %ptr, %offset` -> seed offset (and ptr chain)
    if ins.operands.size ≥ 2 then #[ins.operands[0]!, ins.operands[1]!] else ins.operands
  else if op == "tt.store" then
    -- `tt.store %ptr, %val` -> only `%ptr` (and optional mask), NOT stored value `%val`!
    if ins.operands.size ≥ 1 then #[ins.operands[0]!] else #[]
  else if op == "tt.load" then
    if ins.operands.size ≥ 1 then #[ins.operands[0]!] else #[]
  else
    ins.operands

/-- Strict backward def-use reachability from Triton pointer/memory address sinks. -/
private def computeTtgirAddressSinkMask (insts : Array RawTtgirInst) : Array Bool := Id.run do
  let n := insts.size
  let mut sinkMask : Array Bool := Array.replicate n false
  let mut liveSsa : Std.HashSet String := {}
  for _ in [0:2] do
    let mut i := n
    while i > 0 do
      i := i - 1
      let ins := insts[i]!
      if ins.opName == "tt.func" then
        sinkMask := sinkMask.set! i true
      else
        if let some d := ins.defSsa? then
          if liveSsa.contains d then
            sinkMask := sinkMask.set! i true
            liveSsa := liveSsa.erase d
            for r in ins.operands do
              liveSsa := liveSsa.insert r
        if isTtgirAddressSinkOp ins.opName then
          sinkMask := sinkMask.set! i true
          for r in extractTtgirSinkSeedSsas ins do
            liveSsa := liveSsa.insert r
  return sinkMask

/-- Extract `(paramSsa, bitWidth)` pairs from `tt.func ... @name(%arg0: !tt.ptr<...>, %arg1: i32, ...)`. -/
private def parseFuncIntArgs (line : String) : Array (String × Nat) := Id.run do
  let mut out : Array (String × Nat) := #[]
  let parts := line.splitOn "("
  if parts.length < 2 then return out
  let afterOpen := String.intercalate "(" parts.tail!
  let inside := (afterOpen.splitOn ")").headD ""
  for chunk in inside.splitOn "," do
    let c := trimStr chunk
    if c.startsWith "%" && hasSubT c ":" then
      let segs := c.splitOn ":"
      let nm := trimStr (segs.headD "")
      let ty := trimStr (String.intercalate ":" segs.tail!)
      if !hasSubT ty "ptr" then
        if ty.startsWith "i32" then out := out.push (nm, 32)
        else if ty.startsWith "i64" then out := out.push (nm, 64)
        else if ty.startsWith "i16" then out := out.push (nm, 16)
  return out

/-- Extract constant value from `arith.constant 42 : i32` or `arith.constant dense<42> : tensor<...xi32>`. -/
private def parseArithConstant? (rhs : String) : Option Int :=
  if hasSubT rhs "dense<" then
    match (rhs.splitOn "dense<").tail? with
    | some (after :: _) =>
        let inner := (after.splitOn ">").headD ""
        parseMlirInt? inner
    | _ => none
  else
    let beforeColon := (rhs.splitOn " : ").headD rhs
    let toks := (beforeColon.splitOn " ").filter (fun t => !t.isEmpty)
    if toks.length ≥ 2 then parseMlirInt? toks[1]! else none

/-- Extract `(start, end)` from `tt.make_range {end = 128 : i32, start = 0 : i32}`. -/
private def parseMakeRange? (rhs : String) : Option (Int × Int) :=
  let getField (key : String) : Option Int :=
    match (rhs.splitOn (key ++ " = ")).tail? with
    | some (after :: _) =>
        let tok := ((after.splitOn " ").headD "").splitOn ":" |>.headD ""
        let tok := (tok.splitOn ",").headD ""
        let tok := (tok.splitOn "}").headD ""
        parseMlirInt? tok
    | _ => none
  match getField "start", getField "end" with
  | some s, some e => if s < e then some (s, e) else none
  | _, _ => none

private def ttgirDiagCfg : OvDiagCfg := {
  gridLabel := "program_id",
  lineOrigin := true,
  widenVerb := "feeds",
  widenAdvice := "cast to tl.int64 before multiplying"
}

private structure TtgirOvState where
  env               : Std.HashMap String OvMeta := {}
  acc               : OvAccum := {}
  unmodeledSliceOps : Nat := 0

private def TtgirOvState.killSsa (st : TtgirOvState) (dst : String) : TtgirOvState :=
  let ir1 := match st.acc.ir.regIds[dst]? with
    | some dId => st.acc.ir.push (.kill dId)
    | none     => st.acc.ir
  { st with env := st.env.erase dst, acc := { st.acc with ir := ir1 } }

private def TtgirOvState.recordFinding (st : TtgirOvState) (lineNo : Nat) (op : String)
    (kind : OverflowFindingKind) (proved : Bool) (detail : String) : TtgirOvState :=
  { st with acc := st.acc.recordFinding lineNo op kind proved detail none (some lineNo) }

private def TtgirOvState.recordBound (st : TtgirOvState) (lineNo : Nat) (op : String)
    (kind : VerifiedBoundKind) (lo hi : Int) : TtgirOvState :=
  { st with acc := st.acc.recordBound lineNo op kind lo hi }

private def TtgirOvState.checkWidening (st : TtgirOvState) (lineNo : Nat) (op : String)
    (isU : Bool) (mIn : OvMeta) (srcSsa : String) : TtgirOvState :=
  let fits := if isU then mIn.range.fitsU32 else mIn.range.fitsS32
  let (sId?, ir1) :=
    if fits && mIn.paramNames.isEmpty && !mIn.usesGrid then
      let (id, ir') := st.acc.ir.intern srcSsa
      (some id, ir')
    else (none, st.acc.ir)
  let acc0 := { st.acc with ir := ir1 }
  { st with acc := acc0.checkWidening ttgirDiagCfg lineNo op isU mIn none (some lineNo) true sId? }

private def stepTtgirOvInst (st : TtgirOvState) (ins : RawTtgirInst) : TtgirOvState :=
  let op := ins.opName
  let ln := ins.lineNo
  if op == "tt.func" then
    -- Isolate SSA namespaces across functions while preserving a single module-wide
    -- `AddrIrBuilder` (fresh disjoint register IDs via preserved `nextId`), so ALL
    -- functions in a multi-function `.ttgir` module are checked together (failing closed
    -- if total address-IR instructions exceed the 128-op budget).
    let irReset : AddrIrBuilder := { st.acc.ir with regIds := {} }
    let stReset : TtgirOvState := { st with env := {}, acc := { st.acc with ir := irReset } }
    let args := parseFuncIntArgs ins.rhs
    args.foldl (fun accSt (nm, bw) =>
      let rng := if bw == 64 then IntRange.s64Full else IntRange.s32Full
      let (id, ir1) := accSt.acc.ir.intern nm
      { accSt with
        env := accSt.env.insert nm { range := rng, paramNames := [nm], bitWidth := bw },
        acc := { accSt.acc with ir := ir1.push (.movParam id rng.lo rng.hi) } }) stReset
  else if op == "tt.addptr" && ins.operands.size ≥ 2 then
    let offSsa := ins.operands[1]!
    match st.env[offSsa]? with
    | some mOff =>
        if mOff.bitWidth == 32 then st.checkWidening ln op false mOff offSsa else st
    | none => st
  else if op == "tt.make_tensor_ptr" && ins.operands.size ≥ 2 then
    let stChecked := (ins.operands.extract 1 ins.operands.size).foldl (fun accSt ssa =>
      match accSt.env[ssa]? with
      | some m => if m.bitWidth == 32 then accSt.checkWidening ln op false m ssa else accSt
      | none   => accSt) st
    match ins.defSsa? with
    | some dst => stChecked.killSsa dst
    | none     => stChecked
  else match ins.defSsa? with
  | none => st
  | some dst =>
      let bw := mlirTypeBitWidth ins.rhs
      if op == "arith.constant" then
        match parseArithConstant? ins.rhs with
        | some c =>
            let (dId, ir1) := st.acc.ir.intern dst
            { st with
              env := st.env.insert dst { range := IntRange.const c, bitWidth := bw },
              acc := { st.acc with ir := ir1.push (.movConst dId c) } }
        | none => st.killSsa dst
      else if op == "tt.get_program_id" then
        let (dId, ir1) := st.acc.ir.intern dst
        { st with
          env := st.env.insert dst { range := IntRange.u32Full, usesGrid := true, bitWidth := 32 },
          acc := { st.acc with ir := ir1.push (.movParam dId 0 U32_MAX) } }
      else if op == "tt.make_range" then
        match parseMakeRange? ins.rhs with
        | some (lo, hiExcl) =>
            let (dId, ir1) := st.acc.ir.intern dst
            { st with
              env := st.env.insert dst { range := ⟨lo, hiExcl - 1⟩, bitWidth := 32 },
              acc := { st.acc with ir := ir1.push (.movParam dId lo (hiExcl - 1)) } }
        | none => st.killSsa dst
      else if (op == "tt.splat" || op == "tt.broadcast" || op == "tt.expand_dims" ||
               op == "ttg.convert_layout" || op == "triton_gpu.convert_layout") && ins.operands.size ≥ 1 then
        match st.env[ins.operands[0]!]? with
        | some m =>
            let (sId, ir1) := st.acc.ir.intern ins.operands[0]!
            let (dId, ir2) := ir1.intern dst
            { st with env := st.env.insert dst m, acc := { st.acc with ir := ir2.push (.movReg dId sId) } }
        | none => st.killSsa dst
      else if (op == "arith.extsi" || op == "arith.extui") && ins.operands.size ≥ 1 then
        let src := ins.operands[0]!
        match st.env[src]? with
        | some mIn =>
            let isU := op == "arith.extui"
            let st1 := st.checkWidening ln op isU mIn src
            let (sId, ir1) := st1.acc.ir.intern src
            let (dId, ir2) := ir1.intern dst
            { st1 with
              env := st1.env.insert dst { range := mIn.range, paramNames := mIn.paramNames, usesGrid := mIn.usesGrid, bitWidth := 64 },
              acc := { st1.acc with ir := ir2.push (.movReg dId sId) } }
        | none => st.killSsa dst
      else if op == "arith.andi" && ins.operands.size ≥ 2 then
        match st.env[ins.operands[0]!]?, st.env[ins.operands[1]!]? with
        | some m0, some m1 =>
            if m1.isConst && m1.range.lo ≥ 0 then
              let mask := m1.range.lo.toNat
              let (aId, ir1) := st.acc.ir.intern ins.operands[0]!
              let (dId, ir2) := ir1.intern dst
              let ir3 := if m0.range.fitsU32 then ir2.push (.andMask dId aId mask) else ir2.push (.kill dId)
              { st with
                env := st.env.insert dst { range := IntRange.andMaskNonneg m0.range mask, paramNames := m0.paramNames, usesGrid := m0.usesGrid, bitWidth := bw },
                acc := { st.acc with ir := ir3 } }
            else if m0.isConst && m0.range.lo ≥ 0 then
              let mask := m0.range.lo.toNat
              let (aId, ir1) := st.acc.ir.intern ins.operands[1]!
              let (dId, ir2) := ir1.intern dst
              let ir3 := if m1.range.fitsU32 then ir2.push (.andMask dId aId mask) else ir2.push (.kill dId)
              { st with
                env := st.env.insert dst { range := IntRange.andMaskNonneg m1.range mask, paramNames := m1.paramNames, usesGrid := m1.usesGrid, bitWidth := bw },
                acc := { st.acc with ir := ir3 } }
            else st.killSsa dst
        | _, _ => st.killSsa dst
      else if (op == "arith.shli" || op == "arith.shrui" || op == "arith.shrsi") && ins.operands.size ≥ 2 then
        match st.env[ins.operands[1]!]? with
        | none => st.killSsa dst
        | some shM =>
            if shM.range.provablyShiftUb bw then
              let detail := s!"provable shift UB on {bw}-bit Triton `{op}`: shift amount in [{shM.range.lo}, {shM.range.hi}] is outside [0, {bw - 1}]"
              (st.recordFinding ln op .shiftUb true detail).killSsa dst
            else
              let st1 :=
                if shM.range.shiftSafe bw then
                  let stB := st.recordBound ln op (.shiftSafe bw) shM.range.lo shM.range.hi
                  let (shId, ir1) := stB.acc.ir.intern ins.operands[1]!
                  { stB with acc := { stB.acc with ir := ir1.push (.checkShiftSafe shId bw) } }
                else st
              if op == "arith.shli" && shM.isConst && 0 ≤ shM.range.lo && shM.range.lo < bw then
                let kSh := shM.range.lo.toNat
                match st1.env[ins.operands[0]!]? with
                | some baseM =>
                    let newRng := IntRange.shlConst baseM.range kSh
                    let is32 := bw == 32
                    let (aId, ir1) := st1.acc.ir.intern ins.operands[0]!
                    let (dId, ir2) := ir1.intern dst
                    let mRes : OvMeta := {
                      range := newRng, paramNames := baseM.paramNames, usesGrid := baseM.usesGrid,
                      mul32Depth := if is32 && kSh > 0 then baseM.mul32Depth + 1 else baseM.mul32Depth,
                      mulByParam := baseM.mulByParam, bitWidth := bw,
                      srcPc := if baseM.srcPc != 0 then baseM.srcPc else ln,
                      srcOp := if !baseM.srcOp.isEmpty then baseM.srcOp else op
                    }
                    let st2 := { st1 with env := st1.env.insert dst mRes, acc := { st1.acc with ir := ir2.push (.shlConst dId aId kSh) } }
                    if is32 && baseM.paramNames.isEmpty && !baseM.usesGrid && !newRng.fitsS32 && !newRng.fitsU32 then
                      let detail := s!"provable 32-bit shift overflow in `{op}`: exact range [{newRng.lo}, {newRng.hi}] exceeds 32-bit range"
                      st2.recordFinding ln op .int32OffsetOverflow true detail
                    else st2
                | none => st1.killSsa dst
              else if op == "arith.shrui" && shM.isConst && 0 ≤ shM.range.lo && shM.range.lo < bw then
                let kSh := shM.range.lo.toNat
                match st1.env[ins.operands[0]!]? with
                | some baseM =>
                    if baseM.range.fitsU32 then
                      let (aId, ir1) := st1.acc.ir.intern ins.operands[0]!
                      let (dId, ir2) := ir1.intern dst
                      { st1 with
                        env := st1.env.insert dst { range := IntRange.shrNatConst baseM.range kSh, paramNames := baseM.paramNames, usesGrid := baseM.usesGrid, bitWidth := bw },
                        acc := { st1.acc with ir := ir2.push (.shrNatConst dId aId kSh) } }
                    else st1.killSsa dst
                | none => st1.killSsa dst
              else st1.killSsa dst
      else if (op == "arith.divsi" || op == "arith.divui" || op == "arith.remsi" || op == "arith.remui") && ins.operands.size ≥ 2 then
        let isUnsigned := op.endsWith "ui"
        let st1 := match st.env[ins.operands[1]!]? with
          | none => st
          | some dM =>
              let dFits := if isUnsigned then dM.range.fitsU32 else dM.range.fitsS32
              if dM.range.lo == 0 && dM.range.hi == 0 then
                let detail := s!"provable division by zero in Triton address-sink `{op}` (divisor is identically 0)"
                st.recordFinding ln op .divByZero true detail
              else if !dM.range.mayBeZero && dFits then
                let stB := st.recordBound ln op .nonZero dM.range.lo dM.range.hi
                let (dvId, ir1) := stB.acc.ir.intern ins.operands[1]!
                { stB with acc := { stB.acc with ir := ir1.push (.checkNonZero dvId) } }
              else if dM.range.mayBeZero && dM.paramNames.isEmpty && !dM.usesGrid && dM.range.lo ≤ 0 && dM.range.hi ≥ 0 && dM.range.hi ≤ 1024 then
                let detail := s!"unguarded Triton address-sink `{op}`: divisor `{ins.operands[1]!}` range [{dM.range.lo}, {dM.range.hi}] includes 0"
                st.recordFinding ln op .divByZero false detail
              else st
        if (op == "arith.remsi" || op == "arith.remui") then
          match st1.env[ins.operands[0]!]?, st1.env[ins.operands[1]!]? with
          | some aM, some dM =>
              if dM.isConst && dM.range.lo > 0 then
                let mVal := dM.range.lo.toNat
                let remOk :=
                  if isUnsigned then aM.range.fitsU32 && dM.range.fitsU32 && 0 < mVal
                  else aM.range.lo ≥ 0 && aM.range.fitsS32 && dM.range.fitsS32 && 0 < mVal
                if remOk then
                  let (aId, ir1) := st1.acc.ir.intern ins.operands[0]!
                  let (dId, ir2) := ir1.intern dst
                  { st1 with
                    env := st1.env.insert dst { range := IntRange.modConstNonneg aM.range mVal, paramNames := aM.paramNames, usesGrid := aM.usesGrid, bitWidth := bw },
                    acc := { st1.acc with ir := ir2.push (.modConst dId aId mVal) } }
                else st1.killSsa dst
              else st1.killSsa dst
          | _, _ => st1.killSsa dst
        else st1.killSsa dst
      else if (op == "arith.addi" || op == "arith.subi") && ins.operands.size ≥ 2 then
        match st.env[ins.operands[0]!]?, st.env[ins.operands[1]!]? with
        | some m0, some m1 =>
            let isSub := op == "arith.subi"
            let (aId, ir1) := st.acc.ir.intern ins.operands[0]!
            let (bId, ir2) := ir1.intern ins.operands[1]!
            let (dId, ir3) := ir2.intern dst
            let irIns := if isSub then AddrIrInstr.sub dId aId bId else AddrIrInstr.add dId aId bId
            { st with
              env := st.env.insert dst (OvMeta.combineAddSub isSub m0 m1 bw),
              acc := { st.acc with ir := ir3.push irIns } }
        | _, _ => st.killSsa dst
      else if op == "arith.muli" && ins.operands.size ≥ 2 then
        match st.env[ins.operands[0]!]?, st.env[ins.operands[1]!]? with
        | some m0, some m1 =>
            if (m0.isConst && m0.range.lo == 0) || (m1.isConst && m1.range.lo == 0) then
              let (dId, ir1) := st.acc.ir.intern dst
              { st with env := st.env.insert dst { range := IntRange.const 0, bitWidth := bw }, acc := { st.acc with ir := ir1.push (.movConst dId 0) } }
            else
              let (aId, ir1) := st.acc.ir.intern ins.operands[0]!
              let (bId, ir2) := ir1.intern ins.operands[1]!
              let (dId, ir3) := ir2.intern dst
              { st with
                env := st.env.insert dst (OvMeta.combineMul (bw == 32) false ln op m0 m1 none bw),
                acc := { st.acc with ir := ir3.push (.mul dId aId bId) } }
        | _, _ => st.killSsa dst
      else
        let unm := if isTtgirAddressSinkOp op || op == "tt.load" || op == "tt.store" then st.unmodeledSliceOps else st.unmodeledSliceOps + 1
        { st.killSsa dst with unmodeledSliceOps := unm }

/-- Analyze an entire Triton `.ttgir` text module for address-sink 32-bit integer overflow,
    shift UB, and division by zero, returning structured `OvAuditResult`. -/
def auditTtgirAddressOverflowFull (ttgir : String) : OvAuditResult := Id.run do
  let rawLines := fastSplitLines ttgir
  let mut insts : Array RawTtgirInst := #[]
  for idx in [0:rawLines.size] do
    if let some ins := parseTtgirOpLine (idx + 1) rawLines[idx]! then
      insts := insts.push ins
  let sinkMask := computeTtgirAddressSinkMask insts
  let mut st : TtgirOvState := {}
  for idx in [0:insts.size] do
    if sinkMask[idx]! then
      st := stepTtgirOvInst st insts[idx]!
    else if let some d := insts[idx]!.defSsa? then
      st := st.killSsa d
  let (finalIr, certStatus) := st.acc.ir.finalizeWithStatus
  let bounds := if finalIr.isEmpty then #[] else st.acc.verifiedBounds
  return {
    findings := st.acc.findings,
    verifiedBounds := bounds,
    verifiedAddrIr := finalIr,
    addrIrCertStatus := certStatus,
    unmodeledSliceOps := st.unmodeledSliceOps
  }

end TileCert.Isa.Ttgir
