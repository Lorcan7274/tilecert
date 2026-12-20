/-
  TileCert/Isa/Amd/Overflow.lean
  ==============================
  Phase 1 Address-Sink 32-Bit Integer Overflow & Shift-UB analysis for compiled
  AMDGPU CDNA3/CDNA4 assembly & `llvm-objdump` disassembly, backed by the
  formally verified `TileCert.Hardware.IntRangeModel` abstract domain.

  Anti-noise discipline (matching `Ptx/Overflow.lean` and `Sass/Overflow.lean`):
  - Strictly backward-slices from memory address sinks (`global_load/store/atomic`,
    `flat_load/store/atomic`, `buffer_load/store/atomic`, `ds_read/write/atomic`).
  - Ignores non-address arithmetic (hashes, PRNGs, payload math).
  - Recognizes true 64-bit widening multiplies (`v_mul_lo_u32` + `v_mul_hi_{u32,i32}`
    or `s_mul_i32` + `s_mul_hi_{u32,i32}`) as safe, while flagging 32-bit narrowed
    products widened via sign-extension (`v_ashrrev_i32 dst, 31, src` / `s_ashr_i32 dst, src, 31`)
    or zero-extension (`0` high word into `v_addc_co_u32` / `v_lshlrev_b64`).
  - Respects AMD `_rev` shift operand order (`v_lshlrev_b32 dst, shift, val` vs
    `s_lshl_b32 dst, val, shift`) and constant bitmask clamping (`v_and_b32`, `s_and_b32`).
-/

import Std.Data.HashMap
import Std.Data.HashSet
import TileCert.Hardware.IntRangeModel
import TileCert.Isa.OverflowCommon
import TileCert.Isa.Amd.Parse
import TileCert.Isa.Amd.Symbolic

namespace TileCert.Isa

open TileCert.Hardware

private def amdOvRegKey (kind : AmdRegKind) (idx : Nat) : String :=
  match kind with
  | .vgpr => s!"v{idx}"
  | .sgpr => s!"s{idx}"

/-- Expand a single AMDGPU register or range token (`v4`, `v[4:5]`, `s[0:3]`) into register keys. -/
private def expandAmdRegTok (tok : String) : Array String := Id.run do
  let t := trimStr tok
  match parseRegRange? t with
  | some rng =>
      let mut out : Array String := #[]
      if rng.lo ≤ rng.hi && rng.hi - rng.lo < 16 then
        for i in [rng.lo : rng.hi + 1] do
          out := out.push (amdOvRegKey rng.kind i)
      return out
  | none => return #[]

/-- Parsed lightweight raw AMDGPU instruction for address-sink overflow analysis. -/
private structure RawAmdInst where
  pc          : Nat
  op          : String       -- lowercased, encoding suffix stripped
  ops         : Array String -- comma-separated operands (modifiers stripped)
  startsBlock : Bool := false
  sourceFile  : Option String := none
  sourceLine  : Option Nat := none
  deriving Repr, Inhabited

private def parseAmdRawInsts (lines : Array String) (fileTable : Std.HashMap Nat String) :
    Array RawAmdInst := Id.run do
  let mut out : Array RawAmdInst := Array.mkEmpty lines.size
  let mut curFile : Option String := none
  let mut curLine : Option Nat := none
  let mut pendingLabel := false
  for idx in [0:lines.size] do
    let raw := lines[idx]!
    let tr := trimStr raw
    if tr.startsWith ".loc " then
      let parts := (tr.splitOn " ").filter (fun s => !s.isEmpty)
      if parts.length ≥ 3 then
        if let (some fid, some ln) := (parts[1]!.toNat?, parts[2]!.toNat?) then
          if let some fp := fileTable[fid]? then curFile := some fp
          curLine := some ln
    else
      let clean := stripCommentsAndObjdump raw
      if clean.endsWith ":" then
        pendingLabel := true
      else
        let b0 := firstNonWsByte clean
        if b0 != 0 && b0 != 59 && b0 != 46 then
          let (opRaw, opsTail) := splitFirstWs clean
          let op := stripEncSuffix opRaw.toLower
          let (_, _, _, cleanedTail) := extractModifiersAndClean opsTail
          let ops := (splitOperands cleanedTail).toArray
          out := out.push { pc := idx, op, ops, startsBlock := pendingLabel, sourceFile := curFile, sourceLine := curLine }
          pendingLabel := false
  return out

private def isAmdAddressSinkOp (op : String) : Bool :=
  op.startsWith "global_load" || op.startsWith "global_store" || op.startsWith "global_atomic" ||
  op.startsWith "flat_load" || op.startsWith "flat_store" || op.startsWith "flat_atomic" ||
  op.startsWith "buffer_load" || op.startsWith "buffer_store" || op.startsWith "buffer_atomic" ||
  op.startsWith "ds_read" || op.startsWith "ds_write" || isDsAtomicOp op

private def isAmdStoreOrNoDstOp (op : String) : Bool :=
  op.startsWith "global_store" || op.startsWith "flat_store" || op.startsWith "buffer_store" ||
  op.startsWith "ds_write" || op.startsWith "scratch_store" ||
  op.startsWith "s_branch" || op.startsWith "s_cbranch" || op.startsWith "s_barrier" ||
  op.startsWith "s_waitcnt" || op.startsWith "s_endpgm" || op.startsWith "s_nop" ||
  op.startsWith "s_cmp" || op.startsWith "v_cmp"

private def extractAmdSinkSeedRegs (ins : RawAmdInst) : Array String := Id.run do
  let op := ins.op
  let ops := ins.ops
  let mut out : Array String := #[]
  if op.startsWith "global_load" || op.startsWith "flat_load" then
    if ops.size ≥ 2 then out := out ++ expandAmdRegTok ops[1]!
    if ops.size ≥ 3 then out := out ++ expandAmdRegTok ops[2]!
  else if op.startsWith "global_store" || op.startsWith "flat_store" then
    if ops.size ≥ 1 then out := out ++ expandAmdRegTok ops[0]!
    if ops.size ≥ 3 then out := out ++ expandAmdRegTok ops[2]!
  else if op.startsWith "global_atomic" || op.startsWith "flat_atomic" then
    for i in [0 : min 4 ops.size] do
      out := out ++ expandAmdRegTok ops[i]!
  else if op.startsWith "buffer_load" || op.startsWith "buffer_store" || op.startsWith "buffer_atomic" then
    if ops.size ≥ 2 then out := out ++ expandAmdRegTok ops[1]!
    if ops.size ≥ 4 then out := out ++ expandAmdRegTok ops[3]!
  else if op.startsWith "ds_read" then
    if ops.size ≥ 2 then out := out ++ expandAmdRegTok ops[1]!
  else if op.startsWith "ds_write" then
    if ops.size ≥ 1 then out := out ++ expandAmdRegTok ops[0]!
  else if isDsAtomicOp op then
    if fastHasSub op "_rtn" then
      if ops.size ≥ 2 then out := out ++ expandAmdRegTok ops[1]!
    else
      if ops.size ≥ 1 then out := out ++ expandAmdRegTok ops[0]!
  return out

private def amdInstrWrittenAndReadRegs (ins : RawAmdInst) : Array String × Array String := Id.run do
  let op := ins.op
  let ops := ins.ops
  if isAmdStoreOrNoDstOp op || ops.isEmpty then return (#[], #[])
  let mut written : Array String := expandAmdRegTok ops[0]!
  let mut srcStart : Nat := 1
  if (op.startsWith "v_add_co_" || op.startsWith "v_sub_co_" || op.startsWith "v_subrev_co_" ||
      op.startsWith "v_addc_co_" || op.startsWith "v_subb_co_" || op.startsWith "v_subbrev_co_") &&
      ops.size ≥ 3 then
    let cTok := trimStr ops[1]!
    if cTok == "vcc" || cTok.startsWith "s[" then
      written := written.push cTok
      written := written ++ expandAmdRegTok cTok
      srcStart := 2
  let mut read : Array String := #[]
  for i in [srcStart : ops.size] do
    let tok := trimStr ops[i]!
    if tok == "vcc" then read := read.push "vcc"
    read := read ++ expandAmdRegTok tok
  return (written, read)

/-- Strict backward def-use reachability from AMDGPU memory address sinks. -/
private def computeAmdAddressSinkPcs (insts : Array RawAmdInst) : Array Bool := Id.run do
  let n := insts.size
  let mut sinkPcs : Array Bool := Array.replicate n false
  let mut sinkRegs : Std.HashSet String := {}
  for _ in [0:2] do
    let mut i := n
    while i > 0 do
      i := i - 1
      let ins := insts[i]!
      let (written, read) := amdInstrWrittenAndReadRegs ins
      if written.any (fun r => sinkRegs.contains r) then
        sinkPcs := sinkPcs.set! i true
        for wr in written do
          sinkRegs := sinkRegs.erase wr
        for r in read do
          sinkRegs := sinkRegs.insert r
      else
        for wr in written do
          sinkRegs := sinkRegs.erase wr
      if isAmdAddressSinkOp ins.op then
        sinkPcs := sinkPcs.set! i true
        for r in extractAmdSinkSeedRegs ins do
          sinkRegs := sinkRegs.insert r
  return sinkPcs

private structure AmdOvState where
  env          : Std.HashMap String OvMeta := {}
  carrySrc     : Std.HashMap String (String × OvMeta) := {}
  mulLoByPair  : Std.HashMap (String × String) String := {}
  mulHiPairs   : Std.HashSet (String × String) := {}
  acc          : OvAccum := {}

private def amdDiagCfg : OvDiagCfg := { gridLabel := "wgid" }

private def killAmdIr (ir : AddrIrBuilder) (r : String) : AddrIrBuilder :=
  match ir.regIds[r]? with
  | some id => ir.push (.kill id)
  | none    => ir

private def matAmdIrOp (ir : AddrIrBuilder) (rawTok : String) : Nat × AddrIrBuilder :=
  let t := trimStr rawTok
  match parseIntHexDec? t with
  | some k =>
      let (id, ir1) := ir.fresh
      (id, ir1.push (.movConst id k))
  | none =>
      match parseRegRange? t with
      | some rng =>
          let key := amdOvRegKey rng.kind rng.lo
          match ir.regIds[key]? with
          | some id => (id, ir)
          | none =>
              if rng.kind == .sgpr then
                let (id, ir1) := ir.intern key
                (id, ir1.push (.movParam id 0 U32_MAX))
              else ir.intern key
      | none =>
          let (id, ir1) := ir.fresh
          (id, ir1.push (.kill id))

private def evalAmdOvOperand (env : Std.HashMap String OvMeta) (rawTok : String) :
    Option OvMeta :=
  let t := trimStr rawTok
  if t.isEmpty then none
  else match parseIntHexDec? t with
  | some k => some { range := IntRange.const k }
  | none =>
      match parseRegRange? t with
      | some rng =>
          let key := amdOvRegKey rng.kind rng.lo
          match env[key]? with
          | some m => some m
          | none =>
              if rng.kind == .sgpr then some { range := IntRange.u32Full, usesGrid := true }
              else none
      | none => none

private def AmdOvState.withIr (st : AmdOvState) (ir' : AddrIrBuilder) : AmdOvState :=
  { st with acc := { st.acc with ir := ir' } }

private def AmdOvState.recordFinding (st : AmdOvState) (pc : Nat) (op : String)
    (kind : OverflowFindingKind) (proved : Bool) (detail : String)
    (sf : Option String) (sl : Option Nat) : AmdOvState :=
  { st with acc := st.acc.recordFinding pc op kind proved detail sf sl }

private def AmdOvState.recordBound (st : AmdOvState) (pc : Nat) (op : String)
    (kind : VerifiedBoundKind) (lo hi : Int) : AmdOvState :=
  { st with acc := st.acc.recordBound pc op kind lo hi }

private def AmdOvState.checkWidening (st : AmdOvState) (pc : Nat) (op : String) (isU : Bool)
    (mIn : OvMeta) (sf : Option String) (sl : Option Nat)
    (srcTok? : Option String := none) : AmdOvState :=
  let fits := if isU then mIn.range.fitsU32 else mIn.range.fitsS32
  let (st0, sId?) :=
    if fits && mIn.paramNames.isEmpty && !mIn.usesGrid then
      match srcTok? with
      | some tok =>
          let (sId, ir1) := matAmdIrOp st.acc.ir tok
          (st.withIr ir1, some sId)
      | none => (st, none)
    else (st, none)
  { st0 with acc := st0.acc.checkWidening amdDiagCfg pc op isU mIn sf sl true sId? }

private def stepAmdShift (st0 : AmdOvState) (ins : RawAmdInst) (dstRng : AmdRegRange) (dst : String)
    (isRevShift : Bool) : AmdOvState :=
  let op := ins.op
  let ops := ins.ops
  let pc := ins.pc
  let w : Nat := if op.endsWith "_b64" || op.endsWith "_i64" then 64 else 32
  let (valTok, shTok) :=
    if isRevShift then (ops[2]!, ops[1]!)
    else if op == "v_add_lshl_u32" && ops.size ≥ 4 then (ops[1]!, ops[3]!)
    else (ops[1]!, ops[2]!)
  let mVal? := evalAmdOvOperand st0.env valTok
  let mSh? := evalAmdOvOperand st0.env shTok
  -- Sign-extension widening idiom: `v_ashrrev_i32 vHi, 31, vLo` or `s_ashr_i32 sHi, sLo, 31`
  if op == "v_ashrrev_i32" || op == "s_ashr_i32" then
    match mSh?, mVal? with
    | some mSh, some mVal =>
        if mSh.isConst && mSh.range.lo == 31 then
          let st1 := st0.checkWidening pc op false mVal ins.sourceFile ins.sourceLine (some valTok)
          let (dId, ir1) := st1.acc.ir.intern dst
          { st1.withIr (ir1.push (.movParam dId (-1) 0)) with env := st1.env.insert dst { range := ⟨-1, 0⟩ } }
        else { st0.withIr (killAmdIr st0.acc.ir dst) with env := st0.env.erase dst }
    | _, _ => { st0.withIr (killAmdIr st0.acc.ir dst) with env := st0.env.erase dst }
  else
    -- 64-bit left shift `v_lshlrev_b64 v[lo:hi], sh, v[lo:hi]`: check zero-extended low word
    let st1 :=
      if (op == "v_lshlrev_b64" || op == "s_lshl_b64") && w == 64 then
        match parseRegRange? valTok with
        | some vRng =>
            if vRng.hi == vRng.lo + 1 then
              let loK := amdOvRegKey vRng.kind vRng.lo
              let hiK := amdOvRegKey vRng.kind vRng.hi
              let hiIsZero := match st0.env[hiK]? with
                | some mh => !mh.isWideHi && mh.isConst && mh.range.lo == 0
                | none => false
              if hiIsZero then
                match st0.env[loK]? with
                | some mLo => st0.checkWidening pc op true mLo ins.sourceFile ins.sourceLine
                | none => st0
              else st0
            else st0
        | none => st0
      else st0
    match mSh? with
    | none => { st1 with env := st1.env.erase dst }
    | some shM =>
        if shM.range.provablyShiftUb w then
          let detail := s!"provable shift UB on {w}-bit AMDGPU `{op}`: shift amount in [{shM.range.lo}, {shM.range.hi}] is outside [0, {w - 1}]"
          let st2 := st1.recordFinding pc op .shiftUb true detail ins.sourceFile ins.sourceLine
          { st2 with env := st2.env.erase dst }
        else
          let st2 :=
            if shM.range.shiftSafe w then
              let stB := st1.recordBound pc op (.shiftSafe w) shM.range.lo shM.range.hi
              let (shId, ir1) := matAmdIrOp stB.acc.ir shTok
              stB.withIr (ir1.push (.checkShiftSafe shId w))
            else st1
          let isLeft := fastHasSub op "lshl"
          let isRight := fastHasSub op "lshr" || fastHasSub op "ashr"
          if isLeft && w == 32 && shM.isConst && shM.range.lo ≥ 0 && shM.range.lo < 32 then
            let kSh := shM.range.lo.toNat
            if op == "v_add_lshl_u32" && ops.size ≥ 4 then
              match evalAmdOvOperand st2.env ops[1]!, evalAmdOvOperand st2.env ops[2]! with
              | some mA, some mB =>
                  let newRng := IntRange.shlConst (IntRange.add mA.range mB.range) kSh
                  let carry := if mA.mul32Depth ≥ mB.mul32Depth then mA else mB
                  let mRes : OvMeta := {
                    range := newRng,
                    paramNames := mergeUniqueParams mA.paramNames mB.paramNames,
                    usesGrid := mA.usesGrid || mB.usesGrid,
                    mul32Depth := max mA.mul32Depth mB.mul32Depth + (if kSh > 0 then 1 else 0),
                    mulByParam := mA.mulByParam || mB.mulByParam,
                    srcPc := if carry.srcPc != 0 then carry.srcPc else pc,
                    srcOp := if !carry.srcOp.isEmpty then carry.srcOp else op
                  }
                  let (aId, ir1) := matAmdIrOp st2.acc.ir ops[1]!
                  let (bId, ir2) := matAmdIrOp ir1 ops[2]!
                  let (tId, ir3) := ir2.fresh
                  let (dId, ir4) := ir3.intern dst
                  let ir5 := (ir4.push (.add tId aId bId)).push (.shlConst dId tId kSh)
                  { st2.withIr ir5 with env := st2.env.insert dst mRes }
              | _, _ => { st2.withIr (killAmdIr st2.acc.ir dst) with env := st2.env.erase dst }
            else match mVal? with
            | none => { st2.withIr (killAmdIr st2.acc.ir dst) with env := st2.env.erase dst }
            | some baseM =>
                let shifted := IntRange.shlConst baseM.range kSh
                let (newRng, extraParams, extraGrid, extraDepth, extraMulP) :=
                  if op == "v_lshl_add_u32" && ops.size ≥ 4 then
                    match evalAmdOvOperand st2.env ops[3]! with
                    | some mC => (IntRange.add shifted mC.range, mC.paramNames, mC.usesGrid, mC.mul32Depth, mC.mulByParam)
                    | none => (shifted, [], false, 0, false)
                  else (shifted, [], false, 0, false)
                let newDepth := max baseM.mul32Depth extraDepth + (if kSh > 0 then 1 else 0)
                let srcPc := if baseM.srcPc != 0 then baseM.srcPc else pc
                let srcOp := if !baseM.srcOp.isEmpty then baseM.srcOp else op
                let mRes : OvMeta := {
                  range := newRng,
                  paramNames := mergeUniqueParams baseM.paramNames extraParams,
                  usesGrid := baseM.usesGrid || extraGrid,
                  mul32Depth := newDepth,
                  mulByParam := baseM.mulByParam || extraMulP,
                  srcPc := srcPc, srcOp := srcOp
                }
                let (aId, ir1) := matAmdIrOp st2.acc.ir valTok
                let (dId, ir2) := ir1.intern dst
                let ir3 :=
                  if op == "v_lshl_add_u32" && ops.size ≥ 4 then
                    let (tId, ir2a) := ir2.fresh
                    let (cId, ir2b) := matAmdIrOp ir2a ops[3]!
                    (ir2b.push (.shlConst tId aId kSh)).push (.add dId tId cId)
                  else ir2.push (.shlConst dId aId kSh)
                { st2.withIr ir3 with env := st2.env.insert dst mRes }
          else if isRight && w == 32 && shM.isConst && shM.range.lo ≥ 0 && shM.range.lo < 32 then
            let isArithRight := fastHasSub op "ashr"
            match mVal? with
            | some baseM =>
                let rangeOk :=
                  if isArithRight then baseM.range.lo ≥ 0 && baseM.range.fitsS32
                  else baseM.range.fitsU32
                if rangeOk then
                  let mRes : OvMeta := {
                    range := IntRange.shrNatConst baseM.range shM.range.lo.toNat,
                    paramNames := baseM.paramNames, usesGrid := baseM.usesGrid
                  }
                  let (aId, ir1) := matAmdIrOp st2.acc.ir valTok
                  let (dId, ir2) := ir1.intern dst
                  { st2.withIr (ir2.push (.shrNatConst dId aId shM.range.lo.toNat)) with env := st2.env.insert dst mRes }
                else { st2.withIr (killAmdIr st2.acc.ir dst) with env := st2.env.erase dst }
            | none => { st2.withIr (killAmdIr st2.acc.ir dst) with env := st2.env.erase dst }
          else
            let env1 := st2.env.erase dst
            let ir1 := killAmdIr st2.acc.ir dst
            let (env2, ir2) := if w == 64 && dstRng.hi == dstRng.lo + 1 then
              let hiK := amdOvRegKey dstRng.kind dstRng.hi
              (env1.erase hiK, killAmdIr ir1 hiK)
            else (env1, ir1)
            { st2.withIr ir2 with env := env2 }

private def stepAmdOvInst (st : AmdOvState) (ins : RawAmdInst) : AmdOvState :=
  let op := ins.op
  let ops := ins.ops
  let pc := ins.pc
  if ops.isEmpty || isAmdStoreOrNoDstOp op then st
  else match parseRegRange? ops[0]! with
  | none => st
  | some dstRng =>
      let dst := amdOvRegKey dstRng.kind dstRng.lo
      -- 1. `s_load_dword*`: runtime kernel arguments
      if op.startsWith "s_load_dword" && ops.size ≥ 3 then
        let baseOff := (parseIntHexDec? (trimStr ops[2]!)).getD 0
        let count :=
          if op == "s_load_dwordx4" then 4
          else if op == "s_load_dwordx2" then 2
          else if op == "s_load_dwordx8" then 8
          else 1
        let (env', ir') := (List.range count).foldl (fun (env, ir) k =>
          let rk := amdOvRegKey dstRng.kind (dstRng.lo + k)
          let pName := s!"kernarg+0x{toHexStr (baseOff.toNat + k * 4)}"
          let (rId, ir1) := ir.intern rk
          (env.insert rk { range := IntRange.s32Full, paramNames := [pName] }, ir1.push (.movParam rId S32_MIN S32_MAX))) (st.env, st.acc.ir)
        { st.withIr ir' with env := env' }
      -- 2. Moves & lane reads
      else if (op == "v_mov_b32" || op == "s_mov_b32" || op == "v_readfirstlane_b32") && ops.size ≥ 2 then
        match evalAmdOvOperand st.env ops[1]! with
        | some m =>
            let (sId, ir1) := matAmdIrOp st.acc.ir ops[1]!
            let (dId, ir2) := ir1.intern dst
            { st.withIr (ir2.push (.movReg dId sId)) with env := st.env.insert dst m }
        | none   => { st.withIr (killAmdIr st.acc.ir dst) with env := st.env.erase dst }
      -- 3. Bitmask clamping
      else if (op == "v_and_b32" || op == "s_and_b32") && ops.size ≥ 3 then
        match evalAmdOvOperand st.env ops[1]!, evalAmdOvOperand st.env ops[2]! with
        | some m0, some m1 =>
            if m1.isConst && m1.range.lo ≥ 0 then
              let mask := m1.range.lo.toNat
              let (aId, ir1) := matAmdIrOp st.acc.ir ops[1]!
              let (dId, ir2) := ir1.intern dst
              let ir3 := if m0.range.fitsU32 then ir2.push (.andMask dId aId mask) else killAmdIr ir2 dst
              { st.withIr ir3 with env := st.env.insert dst { range := IntRange.andMaskNonneg m0.range mask, paramNames := m0.paramNames, usesGrid := m0.usesGrid } }
            else if m0.isConst && m0.range.lo ≥ 0 then
              let mask := m0.range.lo.toNat
              let (aId, ir1) := matAmdIrOp st.acc.ir ops[2]!
              let (dId, ir2) := ir1.intern dst
              let ir3 := if m1.range.fitsU32 then ir2.push (.andMask dId aId mask) else killAmdIr ir2 dst
              { st.withIr ir3 with env := st.env.insert dst { range := IntRange.andMaskNonneg m1.range mask, paramNames := m1.paramNames, usesGrid := m1.usesGrid } }
            else { st.withIr (killAmdIr st.acc.ir dst) with env := st.env.erase dst }
        | _, _ => { st.withIr (killAmdIr st.acc.ir dst) with env := st.env.erase dst }
      else if (op == "v_bfe_u32" || op == "s_bfe_u32") && ops.size ≥ 4 then
        match evalAmdOvOperand st.env ops[3]! with
        | some mW =>
            if mW.isConst && 0 ≤ mW.range.lo && mW.range.lo ≤ 31 then
              let mask : Nat := (1 <<< mW.range.lo.toNat) - 1
              { st with env := st.env.insert dst { range := IntRange.natRange mask } }
            else { st with env := st.env.erase dst }
        | none => { st with env := st.env.erase dst }
      -- 4. Shifts
      else if (op == "v_lshlrev_b32" || op == "v_lshrrev_b32" || op == "v_ashrrev_i32" ||
               op == "v_lshlrev_b64" || op == "v_lshrrev_b64" || op == "v_ashrrev_i64") && ops.size ≥ 3 then
        stepAmdShift st ins dstRng dst true
      else if (op == "s_lshl_b32" || op == "s_lshr_b32" || op == "s_ashr_i32" ||
               op == "s_lshl_b64" || op == "s_lshr_b64" || op == "s_ashr_i64" ||
               op == "v_lshl_add_u32" || op == "v_add_lshl_u32") && ops.size ≥ 3 then
        stepAmdShift st ins dstRng dst false
      -- 5. High-word widening multiplies (safe 64-bit)
      else if (op == "v_mul_hi_u32" || op == "v_mul_hi_i32" || op == "s_mul_hi_u32" || op == "s_mul_hi_i32") && ops.size ≥ 3 then
        let isU := op.endsWith "_u32"
        let pairKey := canonOvPair (trimStr ops[1]!) (trimStr ops[2]!)
        let st1 := match evalAmdOvOperand st.env ops[1]! with
          | some m => st.checkWidening pc op isU m ins.sourceFile ins.sourceLine
          | none => st
        let st2 := match evalAmdOvOperand st1.env ops[2]! with
          | some m => st1.checkWidening pc op isU m ins.sourceFile ins.sourceLine
          | none => st1
        -- Pairing: if `mul_lo` already ran on `(ops[1], ops[2])`, clear its 32-bit narrowing taint
        -- because `(loReg, dst)` forms a true 64-bit product (e.g. LLVM 64x64 multiply lowering).
        let env1 := match st2.mulLoByPair[pairKey]? with
          | some loR =>
              match st2.env[loR]? with
              | some lm => st2.env.insert loR { lm with mul32Depth := 0, mulByParam := false }
              | none => st2.env
          | none => st2.env
        { st2 with
          env := env1.insert dst { range := IntRange.s32Full, isWideHi := true },
          mulHiPairs := st2.mulHiPairs.insert pairKey }
      -- 6. 32-bit narrowing multiplies (or low half of a 64-bit `mul_lo` + `mul_hi` pair)
      else if (op == "v_mul_lo_u32" || op == "v_mul_u32_u24" || op == "v_mul_i32_i24" ||
               op == "v_mad_u32_u24" || op == "v_mad_i32_i24" || op == "s_mul_i32") && ops.size ≥ 3 then
        let isExactPairable := op == "v_mul_lo_u32" || op == "s_mul_i32"
        let pairKey := canonOvPair (trimStr ops[1]!) (trimStr ops[2]!)
        let alreadyHasHi := isExactPairable && st.mulHiPairs.contains pairKey
        let m2? := if (op == "v_mad_u32_u24" || op == "v_mad_i32_i24") && ops.size ≥ 4 then evalAmdOvOperand st.env ops[3]! else none
        let m0? := evalAmdOvOperand st.env ops[1]!
        let m1? := evalAmdOvOperand st.env ops[2]!
        let isZero0 := match m0? with | some m => m.isConst && m.range.lo == 0 | none => false
        let isZero1 := match m1? with | some m => m.isConst && m.range.lo == 0 | none => false
        if isZero0 || isZero1 then
          match m2? with
          | some m2 => { st with env := st.env.insert dst m2 }
          | none    => { st with env := st.env.insert dst { range := IntRange.const 0 } }
        else match m0?, m1? with
        | some m0, some m1 =>
            let isTrivialMul := (m0.isConst && m0.range.lo == 1) || (m1.isConst && m1.range.lo == 1)
            let mRes := OvMeta.combineMul true alreadyHasHi pc op m0 m1 m2?
            let (aId, ir1) := matAmdIrOp st.acc.ir ops[1]!
            let (bId, ir2) := matAmdIrOp ir1 ops[2]!
            let (dId, ir3) := ir2.intern dst
            let ir4 :=
              if (op == "v_mad_u32_u24" || op == "v_mad_i32_i24") && ops.size ≥ 4 && m2?.isSome then
                let (cId, ir3a) := matAmdIrOp ir3 ops[3]!
                ir3a.push (.mad dId aId bId cId)
              else ir3.push (.mul dId aId bId)
            let ml' := if isExactPairable && !alreadyHasHi && !isTrivialMul then st.mulLoByPair.insert pairKey dst else st.mulLoByPair
            { st.withIr ir4 with env := st.env.insert dst mRes, mulLoByPair := ml' }
        | _, _ => { st.withIr (killAmdIr st.acc.ir dst) with env := st.env.erase dst }
      -- 7. Adds / subtracts (with carry tracking)
      else if (op == "v_add_co_u32" || op == "v_add_u32" || op == "v_add3_u32" ||
               op == "s_add_u32" || op == "s_add_i32" || op == "v_sub_u32" || op == "s_sub_u32") && ops.size ≥ 3 then
        let (carryKey?, s0Idx) :=
          if op == "v_add_co_u32" && ops.size ≥ 4 && (trimStr ops[1]! == "vcc" || (trimStr ops[1]!).startsWith "s[") then
            (some (trimStr ops[1]!), 2)
          else if op == "s_add_u32" then
            (some "scc", 1)
          else (none, 1)
        let isSub := op == "v_sub_u32" || op == "s_sub_u32"
        let m0? := if s0Idx < ops.size then evalAmdOvOperand st.env ops[s0Idx]! else none
        let m1? := if s0Idx + 1 < ops.size then evalAmdOvOperand st.env ops[s0Idx + 1]! else none
        match m0?, m1? with
        | some m0, some m1 =>
            let best := if m0.mul32Depth ≥ m1.mul32Depth then m0 else m1
            let resMeta := OvMeta.combineAddSub isSub m0 m1
            let cs' := match carryKey? with
              | some ck =>
                  if best.mul32Depth > 0 then st.carrySrc.insert ck (dst, best)
                  else st.carrySrc.erase ck
              | none => st.carrySrc
            let (aId, ir1) := matAmdIrOp st.acc.ir ops[s0Idx]!
            let (bId, ir2) := matAmdIrOp ir1 ops[s0Idx + 1]!
            let (dId, ir3) := ir2.intern dst
            let irIns := if isSub then AddrIrInstr.sub dId aId bId else AddrIrInstr.add dId aId bId
            { st.withIr (ir3.push irIns) with env := st.env.insert dst resMeta, carrySrc := cs' }
        | _, _ =>
            let cs' := match carryKey? with | some ck => st.carrySrc.erase ck | none => st.carrySrc
            { st.withIr (killAmdIr st.acc.ir dst) with env := st.env.erase dst, carrySrc := cs' }
      else if (op == "v_addc_co_u32" || op == "s_addc_u32") && ops.size ≥ 3 then
        let (ck, s0Idx) :=
          if op == "v_addc_co_u32" && ops.size ≥ 5 then (trimStr ops[4]!, 2)
          else ("scc", 1)
        let m0? := if s0Idx < ops.size then evalAmdOvOperand st.env ops[s0Idx]! else none
        let m1? := if s0Idx + 1 < ops.size then evalAmdOvOperand st.env ops[s0Idx + 1]! else none
        let isZeroNonWide (m? : Option OvMeta) : Bool :=
          match m? with
          | some m => !m.isWideHi && m.isConst && m.range.lo == 0
          | none => false
        let anyWideHi := (match m0? with | some m => m.isWideHi | none => false) ||
                         (match m1? with | some m => m.isWideHi | none => false)
        let (st1, loReg?) :=
          match st.carrySrc[ck]? with
          | some (loR, cm) =>
              let s' :=
                if !anyWideHi && (isZeroNonWide m0? || isZeroNonWide m1?) then
                  st.checkWidening pc op true cm ins.sourceFile ins.sourceLine
                else st
              (s', some loR)
          | none => (st, none)
        let env1 := st1.env.erase dst
        let env2 := match loReg? with
          | some loR =>
              match env1[loR]? with
              | some lm => env1.insert loR { lm with mul32Depth := 0, mulByParam := false }
              | none => env1
          | none => env1
        { st1 with env := env2, carrySrc := st1.carrySrc.erase ck }
      -- 8. Any other write invalidates dst range
      else
        let cnt := min (dstRng.hi + 1 - dstRng.lo) 8
        let (env', ir') := (List.range cnt).foldl (fun (env, ir) k =>
          let rk := amdOvRegKey dstRng.kind (dstRng.lo + k)
          (env.erase rk, killAmdIr ir rk)) (st.env, st.acc.ir)
        { st.withIr ir' with env := env' }

private def isAmdIndirectCfOp (op : String) : Bool :=
  op.startsWith "s_setpc" || op.startsWith "s_swappc" || op.startsWith "s_call"

private def isAmdCfOp (op : String) : Bool :=
  op.startsWith "s_branch" || op.startsWith "s_cbranch" || op.startsWith "s_endpgm" ||
  isAmdIndirectCfOp op

private def computeAmdCfKillRegs (insts : Array RawAmdInst) : Std.HashSet String × Bool := Id.run do
  let mut firstCfIdx : Nat := insts.size
  let mut hasAnyBranch := false
  let mut hasAnyInternalLabel := false
  let mut hasIndirect := false
  for idx in [0:insts.size] do
    let ins := insts[idx]!
    if idx > 0 && ins.startsBlock then hasAnyInternalLabel := true
    if isAmdIndirectCfOp ins.op then hasIndirect := true
    if ins.op.startsWith "s_branch" || ins.op.startsWith "s_cbranch" then hasAnyBranch := true
    if firstCfIdx == insts.size && ((idx > 0 && ins.startsBlock) || isAmdCfOp ins.op) then
      firstCfIdx := idx
  -- If branches exist with zero internal labels (e.g. `llvm-objdump` without label symbols)
  -- or any indirect transfer (`s_setpc`/`s_swappc`/`s_call`) exists, fail closed on cert IR.
  let hasUnresolvedCf := hasIndirect || (hasAnyBranch && !hasAnyInternalLabel)
  let mut defsSet : Std.HashSet String := {}
  for idx in [firstCfIdx:insts.size] do
    let (written, _) := amdInstrWrittenAndReadRegs insts[idx]!
    for r in written do
      defsSet := defsSet.insert r
  return (defsSet, hasUnresolvedCf)

private def killAmdRegs (st : AmdOvState) (regs : Array String) : AmdOvState :=
  let env' := regs.foldl (fun e r => e.erase r) st.env
  let ir' := regs.foldl (fun b r => killAmdIr b r) st.acc.ir
  { st.withIr ir' with env := env' }

private def killAmdRegSet (st : AmdOvState) (killSet : Std.HashSet String) : AmdOvState := Id.run do
  if killSet.isEmpty || st.env.isEmpty then return st
  let mut toKill : Array String := #[]
  for (r, _) in st.env.toList do
    if killSet.contains r then toKill := toKill.push r
  return killAmdRegs st toKill

/-- Analyze an AMDGPU kernel's lines for address-sink 32-bit integer offset overflow
    and provable shift-amount UB, returning structured `OvAuditResult`. -/
def auditAmdAddressOverflowFull (lines : Array String)
    (fileTable : Std.HashMap Nat String := {})
    (constArgs : List (String × Nat) := []) : OvAuditResult := Id.run do
  let insts := parseAmdRawInsts lines fileTable
  let sinkPcs := computeAmdAddressSinkPcs insts
  let (cfKillSet, hasUnresolvedCf) := computeAmdCfKillRegs insts
  let mut initEnv : Std.HashMap String OvMeta := {}
  initEnv := initEnv.insert "v0" { range := IntRange.natRange 1023 }
  initEnv := initEnv.insert "v1" { range := IntRange.natRange 1023 }
  initEnv := initEnv.insert "v2" { range := IntRange.natRange 63 }
  let mut initIr : AddrIrBuilder := {}
  let (v0Id, ir1) := initIr.intern "v0"
  let (v1Id, ir2) := (ir1.push (.movTid v0Id 1024)).intern "v1"
  let (v2Id, ir3) := (ir2.push (.movTid v1Id 1024)).intern "v2"
  initIr := ir3.push (.movTid v2Id 64)
  for (nm, val) in constArgs do
    if let some r := parseRegName? nm then
      let rk := amdOvRegKey r.kind r.idx
      initEnv := initEnv.insert rk { range := IntRange.const (val : Int) }
      let (rId, irN) := initIr.intern rk
      initIr := irN.push (.movConst rId (val : Int))
  let mut st : AmdOvState := { env := initEnv, acc := { ir := initIr } }
  for idx in [0:insts.size] do
    let ins := insts[idx]!
    if idx > 0 && ins.startsBlock then
      st := killAmdRegSet st cfKillSet
    if sinkPcs[idx]! then
      st := stepAmdOvInst st ins
    else
      let (written, _) := amdInstrWrittenAndReadRegs ins
      if !written.isEmpty then
        st := killAmdRegs st written
    if isAmdIndirectCfOp ins.op || ins.op.startsWith "s_branch" || ins.op.startsWith "s_endpgm" then
      st := killAmdRegSet st cfKillSet
  let irFinal := if hasUnresolvedCf then { st.acc.ir with truncated := true } else st.acc.ir
  let (finalIr, certStatus) := irFinal.finalizeWithStatus
  let bounds := if finalIr.isEmpty then #[] else st.acc.verifiedBounds
  return {
    findings := st.acc.findings,
    verifiedBounds := bounds,
    verifiedAddrIr := finalIr,
    addrIrCertStatus := certStatus
  }

def auditAmdAddressOverflowWithBounds (lines : Array String)
    (fileTable : Std.HashMap Nat String := {})
    (constArgs : List (String × Nat) := []) :
    Array IsaOverflowFinding × Array VerifiedAddressBound :=
  let r := auditAmdAddressOverflowFull lines fileTable constArgs
  (r.findings, r.verifiedBounds)

def auditAmdAddressOverflow (lines : Array String)
    (fileTable : Std.HashMap Nat String := {})
    (constArgs : List (String × Nat) := []) : Array IsaOverflowFinding :=
  (auditAmdAddressOverflowWithBounds lines fileTable constArgs).1

end TileCert.Isa
