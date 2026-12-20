/-
  TileCert/Isa/Ptx/Overflow.lean
  ==============================
  Phase 1 Address-Sink 32-Bit Integer Overflow, Shift-UB & Address Div-by-Zero
  analysis for compiled NVPTX kernels, backed by the formally verified
  `TileCert.Hardware.IntRangeModel` abstract domain.

  Anti-noise discipline:
  - Strictly backward-slices from memory/TMA/TMEM address sinks (`ld`/`st`/
    `atom`/`red` global/shared/local, `cp.async.bulk.tensor`, `tcgen05.ld`/`st`)
    with kill-on-def backward liveness so non-SSA register reuse cannot leak.
  - Ignores non-address arithmetic (hashes, PRNGs, XOR swizzles, payload math).
  - Recognizes 64-bit `mul.lo` + `mul.hi` pairing and trivial `* 0` / `* 1`.
  - Never flags bare 1D `blockIdx.x * blockDim.x + threadIdx.x` unless `--assume`
    bounds concretely exceed `2^31 - 1` (or `2^32 - 1` for unsigned).
  - Respects dominating zero-guards (`setp.eq`/`ne`/`gt`/`ge` against `0`) and
    bitmask clamping (`and.b32` with mask `< 2^31`).
-/

import Std.Data.HashMap
import Std.Data.HashSet
import TileCert.Hardware.IntRangeModel
import TileCert.Isa.OverflowCommon
import TileCert.Isa.Ptx.Parse

namespace TileCert.Isa

open TileCert.Hardware

/-- Compatibility alias for shared `IsaOverflowFinding`. -/
abbrev PtxOverflowFinding := IsaOverflowFinding

private def stripPtxReg (tok : String) : String :=
  let t := trimS tok
  let t := if t.startsWith "{" then trimS (t.drop 1).toString else t
  let t := if t.endsWith "}" then trimS (t.dropEnd 1).toString else t
  let t := if t.startsWith "[" then (parseAddrBracket t).1 else t
  trimS t

private def isPtxRegName (tok : String) : Bool :=
  tok.startsWith "%"

private def isPtxAddressSinkOp (op : String) : Bool :=
  op.startsWith "ld.global" || op.startsWith "st.global" ||
  op.startsWith "atom.global" || op.startsWith "red.global" ||
  op.startsWith "ld.shared" || op.startsWith "st.shared" ||
  op.startsWith "atom.shared" || op.startsWith "red.shared" ||
  op.startsWith "ld.local" || op.startsWith "st.local" ||
  op.startsWith "cp.async.bulk.tensor" || op.startsWith "cp.async.cg.shared" ||
  op.startsWith "cp.async.ca.shared" || op.startsWith "tcgen05.ld" ||
  op.startsWith "tcgen05.st" || op.startsWith "prefetch.global"

private def isPtxStoreLikeDst (inst : RawPtxInst) : Bool :=
  match inst.dst with
  | some d => (trimS d).startsWith "["
  | none   => true

private def extractMemRegs (inst : RawPtxInst) : Array String := Id.run do
  let mut regs : Array String := #[]
  for s in inst.srcs do
    let t := trimS s
    if t.startsWith "[" then
      let (base, _) := parseAddrBracket t
      if isPtxRegName base then regs := regs.push base
    else if inst.opcode.startsWith "cp.async.bulk.tensor" ||
            inst.opcode.startsWith "tcgen05.ld" ||
            inst.opcode.startsWith "tcgen05.st" then
      for part in (t.replace "{" "").replace "}" "" |>.splitOn "," do
        let r := stripPtxReg part
        if isPtxRegName r then regs := regs.push r
  -- For `st.global [addr], val`, `parsePtxInst` puts `[addr]` in `dst`.
  if let some d := inst.dst then
    let td := trimS d
    if td.startsWith "[" then
      let (base, _) := parseAddrBracket td
      if isPtxRegName base then regs := regs.push base
  return regs

/-- Compute the boolean mask of instruction PCs transitively feeding at least one
    memory, TMA, or TMEM address sink using kill-on-def backward liveness (2 passes
    to handle loop-carried back-edges cleanly while isolating non-SSA register reuse). -/
def computeAddressSinkPcs (insts : Array RawPtxInst) : Array Bool := Id.run do
  let n := insts.size
  let mut sinkPcs : Array Bool := Array.replicate n false
  let mut sinkRegs : Std.HashSet String := {}
  for _ in [0:2] do
    let mut i := n
    while i > 0 do
      i := i - 1
      let inst := insts[i]!
      if !inst.isLabel then
        if !isPtxStoreLikeDst inst then
          if let some d := inst.dst then
            let dr := stripPtxReg d
            if isPtxRegName dr then
              if sinkRegs.contains dr then
                sinkPcs := sinkPcs.set! i true
                if inst.pred.isNone then
                  sinkRegs := sinkRegs.erase dr
                for s in inst.srcs do
                  let sr := stripPtxReg s
                  if isPtxRegName sr then
                    sinkRegs := sinkRegs.insert sr
              else if inst.pred.isNone then
                sinkRegs := sinkRegs.erase dr
        if isPtxAddressSinkOp inst.opcode then
          sinkPcs := sinkPcs.set! i true
          for r in extractMemRegs inst do
            sinkRegs := sinkRegs.insert r
  return sinkPcs

private structure PtxOvState where
  env          : Std.HashMap String OvMeta := {}
  nonzeroRegs  : Std.HashSet String := {}
  predNonzero  : Std.HashMap String (String × Bool) := {}
  mulLoByPair  : Std.HashMap (String × String) String := {}
  mulHiPairs   : Std.HashSet (String × String) := {}
  acc          : OvAccum := {}

private def lookupConstAssume (constArgs : List (String × Nat)) (name : String) : Option Nat :=
  (constArgs.find? (fun kv => kv.1 == name || name.endsWith ("_" ++ kv.1))).map Prod.snd

private def matPtxIrOp (ir : AddrIrBuilder) (constArgs : List (String × Nat))
    (ntidX ntidY : Nat) (tok : String) : Nat × AddrIrBuilder :=
  let t := stripPtxReg tok
  if let some c := parseIntConst? t then
    let (id, ir1) := ir.fresh
    (id, ir1.push (.movConst id c))
  else if t == "%tid.x" then
    let lim := (lookupConstAssume constArgs "ntid.x").getD ntidX
    let (id, ir1) := ir.fresh
    (id, ir1.push (.movTid id lim))
  else if t == "%tid.y" then
    let lim := (lookupConstAssume constArgs "ntid.y").getD ntidY
    let (id, ir1) := ir.fresh
    (id, ir1.push (.movTid id lim))
  else if t == "%tid.z" then
    let (id, ir1) := ir.fresh
    (id, ir1.push (.movTid id 64))
  else if t == "%laneid" then
    let (id, ir1) := ir.fresh
    (id, ir1.push (.movTid id 32))
  else if t == "%ntid.x" then
    let (id, ir1) := ir.fresh
    match lookupConstAssume constArgs "ntid.x" with
    | some v => (id, ir1.push (.movConst id (v : Int)))
    | none   => (id, ir1.push (.movParam id 1 (ntidX : Int)))
  else if t == "%ntid.y" then
    let (id, ir1) := ir.fresh
    match lookupConstAssume constArgs "ntid.y" with
    | some v => (id, ir1.push (.movConst id (v : Int)))
    | none   => (id, ir1.push (.movParam id 1 (ntidY : Int)))
  else if t == "%ntid.z" then
    let (id, ir1) := ir.fresh
    (id, ir1.push (.movParam id 1 64))
  else if t == "%ctaid.x" || t == "%ctaid.y" || t == "%ctaid.z" then
    let key := if t == "%ctaid.x" then "nctaid.x" else if t == "%ctaid.y" then "nctaid.y" else "nctaid.z"
    let (id, ir1) := ir.fresh
    match lookupConstAssume constArgs key with
    | some v => (id, ir1.push (.movTid id v))
    | none   => (id, ir1.push (.movParam id 0 U32_MAX))
  else if t == "%nctaid.x" || t == "%nctaid.y" || t == "%nctaid.z" then
    let key := (t.drop 1).toString
    let (id, ir1) := ir.fresh
    match lookupConstAssume constArgs key with
    | some v => (id, ir1.push (.movConst id (v : Int)))
    | none   => (id, ir1.push (.movParam id 1 U32_MAX))
  else
    ir.intern t

private def shortPtxParamName (name : String) : String :=
  match name.splitOn "_param_" with
  | [_, suffix] => s!"param_{suffix}"
  | _ => name

private def ptxDiagCfg : OvDiagCfg :=
  { paramDisplay := shortPtxParamName }

private def evalRegOrLit (env : Std.HashMap String OvMeta)
    (constArgs : List (String × Nat)) (ntidX ntidY : Nat) (tok : String) : Option OvMeta :=
  let t := stripPtxReg tok
  if let some c := parseIntConst? t then
    some { range := IntRange.const c }
  else if t == "%tid.x" then
    let lim := (lookupConstAssume constArgs "ntid.x").getD ntidX
    some { range := IntRange.natRange (if lim > 0 then lim - 1 else 0) }
  else if t == "%tid.y" then
    let lim := (lookupConstAssume constArgs "ntid.y").getD ntidY
    some { range := IntRange.natRange (if lim > 0 then lim - 1 else 0) }
  else if t == "%tid.z" then
    some { range := IntRange.natRange 63 }
  else if t == "%laneid" then
    some { range := IntRange.natRange 31 }
  else if t == "%ntid.x" then
    match lookupConstAssume constArgs "ntid.x" with
    | some v => some { range := IntRange.const (v : Int) }
    | none   => some { range := ⟨1, (ntidX : Int)⟩ }
  else if t == "%ntid.y" then
    match lookupConstAssume constArgs "ntid.y" with
    | some v => some { range := IntRange.const (v : Int) }
    | none   => some { range := ⟨1, (ntidY : Int)⟩ }
  else if t == "%ntid.z" then
    some { range := ⟨1, 64⟩ }
  else if t == "%ctaid.x" || t == "%ctaid.y" || t == "%ctaid.z" then
    let key := if t == "%ctaid.x" then "nctaid.x" else if t == "%ctaid.y" then "nctaid.y" else "nctaid.z"
    match lookupConstAssume constArgs key with
    | some v => some { range := IntRange.natRange (if v > 0 then v - 1 else 0), usesGrid := true }
    | none   => some { range := IntRange.u32Full, usesGrid := true }
  else if t == "%nctaid.x" || t == "%nctaid.y" || t == "%nctaid.z" then
    let key := (t.drop 1).toString
    match lookupConstAssume constArgs key with
    | some v => some { range := IntRange.const (v : Int), usesGrid := true }
    | none   => some { range := ⟨1, U32_MAX⟩, usesGrid := true }
  else
    env.get? t

private def opBitWidth (op : String) : Nat :=
  if hasSub op ".64" || hasSub op ".s64" || hasSub op ".u64" || hasSub op ".b64" then 64
  else if hasSub op ".16" || hasSub op ".s16" || hasSub op ".u16" || hasSub op ".b16" then 16
  else 32

private def isUnsignedOp (op : String) : Bool :=
  hasSub op ".u32" || hasSub op ".u64" || hasSub op ".u16"

private def parsePredTok (g : String) : String × Bool :=
  let s := trimS g
  let s := if s.startsWith "@" then trimS (s.drop 1).toString else s
  let isNeg := s.startsWith "!"
  let s := if isNeg then trimS (s.drop 1).toString else s
  (stripPtxReg s, isNeg)

private def PtxOvState.recordFinding (st : PtxOvState) (pc : Nat) (op : String)
    (kind : OverflowFindingKind) (proved : Bool) (detail : String)
    (sf : Option String) (sl : Option Nat) : PtxOvState :=
  { st with acc := st.acc.recordFinding pc op kind proved detail sf sl }

private def PtxOvState.recordBound (st : PtxOvState) (pc : Nat) (op : String)
    (kind : VerifiedBoundKind) (lo hi : Int) : PtxOvState :=
  { st with acc := st.acc.recordBound pc op kind lo hi }

private def PtxOvState.withIr (st : PtxOvState) (ir' : AddrIrBuilder) : PtxOvState :=
  { st with acc := { st.acc with ir := ir' } }

private def PtxOvState.killReg (st : PtxOvState) (dst : String) : PtxOvState :=
  let ir1 := match st.acc.ir.regIds[dst]? with
    | some dId => st.acc.ir.push (.kill dId)
    | none     => st.acc.ir
  { st with env := st.env.erase dst, nonzeroRegs := st.nonzeroRegs.erase dst, acc := { st.acc with ir := ir1 } }

private def PtxOvState.setReg (st : PtxOvState) (dst : String) (m : OvMeta)
    (preserveNz : Bool := false) : PtxOvState :=
  let nz' :=
    if preserveNz then st.nonzeroRegs
    else if !m.range.mayBeZero then st.nonzeroRegs.insert dst
    else st.nonzeroRegs.erase dst
  { st with env := st.env.insert dst m, nonzeroRegs := nz' }

private def PtxOvState.checkWidening (st : PtxOvState) (pc : Nat) (op : String)
    (isU : Bool) (mIn : OvMeta) (sf : Option String) (sl : Option Nat)
    (recordVerified : Bool := true) (srcTok? : Option String := none) : PtxOvState :=
  let fits := if isU then mIn.range.fitsU32 else mIn.range.fitsS32
  let (st0, sId?) :=
    if recordVerified && fits && mIn.paramNames.isEmpty && !mIn.usesGrid then
      match srcTok? with
      | some tok =>
          let t := stripPtxReg tok
          if isPtxRegName t then
            let (sId, ir1) := st.acc.ir.intern t
            (st.withIr ir1, some sId)
          else (st, none)
      | none => (st, none)
    else (st, none)
  { st0 with acc := st0.acc.checkWidening ptxDiagCfg pc op isU mIn sf sl recordVerified sId? }

private def stepPtxShift (st : PtxOvState) (pc : Nat) (inst : RawPtxInst)
    (constArgs : List (String × Nat)) (ntidX ntidY : Nat) (dst : String) : PtxOvState :=
  let op := inst.opcode
  let w := opBitWidth op
  let m0? := evalRegOrLit st.env constArgs ntidX ntidY inst.srcs[0]!
  let m1? := evalRegOrLit st.env constArgs ntidX ntidY inst.srcs[1]!
  match m1? with
  | none => st.killReg dst
  | some shM =>
      if shM.range.provablyShiftUb w then
        let detail := s!"provable shift UB on {w}-bit `{op}`: shift amount in [{shM.range.lo}, {shM.range.hi}] is outside [0, {w - 1}]"
        (st.recordFinding pc op .shiftUb true detail inst.sourceFile inst.sourceLine).killReg dst
      else
        let st1 :=
          if shM.range.shiftSafe w then
            let stB := st.recordBound pc op (.shiftSafe w) shM.range.lo shM.range.hi
            let (shId, ir1) := matPtxIrOp stB.acc.ir constArgs ntidX ntidY inst.srcs[1]!
            stB.withIr (ir1.push (.checkShiftSafe shId w))
          else st
        if op.startsWith "shl." && shM.isConst && shM.range.lo ≥ 0 && shM.range.lo < w then
          let kSh := shM.range.lo.toNat
          match m0? with
          | none => st1.killReg dst
          | some baseM =>
              let newRng := IntRange.shlConst baseM.range kSh
              let is32 := w == 32
              let newDepth := if is32 && kSh > 0 then baseM.mul32Depth + 1 else baseM.mul32Depth
              let srcPc := if baseM.srcPc != 0 then baseM.srcPc else pc
              let srcOp := if !baseM.srcOp.isEmpty then baseM.srcOp else op
              let mRes : OvMeta := {
                range := newRng, paramNames := baseM.paramNames, usesGrid := baseM.usesGrid,
                mul32Depth := newDepth, mulByParam := baseM.mulByParam,
                srcPc := srcPc, srcOp := srcOp
              }
              let (aId, ir1) := matPtxIrOp st1.acc.ir constArgs ntidX ntidY inst.srcs[0]!
              let (dId, ir2) := ir1.intern dst
              let st2 := (st1.setReg dst mRes).withIr (ir2.push (.shlConst dId aId kSh))
              if is32 && baseM.paramNames.isEmpty && !baseM.usesGrid && !newRng.fitsS32 && !newRng.fitsU32 then
                let detail := s!"provable 32-bit shift overflow in `{op}`: exact range [{newRng.lo}, {newRng.hi}] exceeds 32-bit range"
                st2.recordFinding pc op .int32OffsetOverflow true detail inst.sourceFile inst.sourceLine
              else st2
        else if op.startsWith "shr." && shM.isConst && shM.range.lo ≥ 0 && shM.range.lo < w then
          let kSh := shM.range.lo.toNat
          let isSignedShr := op.startsWith "shr.s"
          match m0? with
          | some baseM =>
              let rangeOk :=
                if isSignedShr then baseM.range.lo ≥ 0 && baseM.range.fitsS32
                else baseM.range.fitsU32
              if rangeOk then
                let (aId, ir1) := matPtxIrOp st1.acc.ir constArgs ntidX ntidY inst.srcs[0]!
                let (dId, ir2) := ir1.intern dst
                (st1.setReg dst {
                  range := IntRange.shrNatConst baseM.range kSh,
                  paramNames := baseM.paramNames, usesGrid := baseM.usesGrid
                }).withIr (ir2.push (.shrNatConst dId aId kSh))
              else st1.killReg dst
          | none => st1.killReg dst
        else st1.killReg dst

private def stepPtxDivRem (st : PtxOvState) (pc : Nat) (inst : RawPtxInst)
    (constArgs : List (String × Nat)) (ntidX ntidY : Nat) (dst : String) : PtxOvState :=
  let op := inst.opcode
  let divTok := stripPtxReg inst.srcs[1]!
  let m0? := evalRegOrLit st.env constArgs ntidX ntidY inst.srcs[0]!
  let m1? := evalRegOrLit st.env constArgs ntidX ntidY inst.srcs[1]!
  let isUnsigned := isUnsignedOp op
  let instGuardedNz (r : String) : Bool :=
    if st.nonzeroRegs.contains r then true
    else match inst.pred with
    | none => false
    | some g =>
        let (pName, isNeg) := parsePredTok g
        match st.predNonzero.get? pName with
        | some (gr, posMeansNz) => gr == r && (if isNeg then !posMeansNz else posMeansNz)
        | none => false
  let st1 :=
    match m1? with
    | none => st
    | some dM =>
        let dFits := if isUnsigned then dM.range.fitsU32 else dM.range.fitsS32
        if dM.range.lo == 0 && dM.range.hi == 0 then
          let detail := s!"provable division by zero in address-sink `{op}` (divisor is identically 0)"
          st.recordFinding pc op .divByZero true detail inst.sourceFile inst.sourceLine
        else if !dM.range.mayBeZero && dFits then
          let stB := st.recordBound pc op .nonZero dM.range.lo dM.range.hi
          let (dvId, ir1) := matPtxIrOp stB.acc.ir constArgs ntidX ntidY inst.srcs[1]!
          stB.withIr (ir1.push (.checkNonZero dvId))
        else if dM.range.mayBeZero && !(isPtxRegName divTok && instGuardedNz divTok) then
          if dM.paramNames.isEmpty && !dM.usesGrid && dM.range.lo ≤ 0 && dM.range.hi ≥ 0 && dM.range.hi ≤ 1024 then
            let detail := s!"unguarded address-sink `{op}`: divisor `{divTok}` range [{dM.range.lo}, {dM.range.hi}] includes 0 without dominating zero-guard"
            st.recordFinding pc op .divByZero false detail inst.sourceFile inst.sourceLine
          else st
        else st
  match m0?, m1? with
  | some aM, some dM =>
      if op.startsWith "rem." && dM.isConst && dM.range.lo > 0 then
        let mVal := dM.range.lo.toNat
        let remOk :=
          if isUnsigned then aM.range.fitsU32 && dM.range.fitsU32 && 0 < mVal
          else aM.range.lo ≥ 0 && aM.range.fitsS32 && dM.range.fitsS32 && 0 < mVal
        if remOk then
          let (aId, ir1) := matPtxIrOp st1.acc.ir constArgs ntidX ntidY inst.srcs[0]!
          let (dId, ir2) := ir1.intern dst
          (st1.setReg dst {
            range := IntRange.modConstNonneg aM.range mVal,
            paramNames := aM.paramNames, usesGrid := aM.usesGrid
          }).withIr (ir2.push (.modConst dId aId mVal))
        else st1.killReg dst
      else st1.killReg dst
  | _, _ => st1.killReg dst

private def stepPtxOvInst (st : PtxOvState) (pc : Nat) (inst : RawPtxInst)
    (inSink : Bool) (constArgs : List (String × Nat)) (ntidX ntidY : Nat) : PtxOvState :=
  if inst.isLabel then st
  else
    let op := inst.opcode
    -- Track `setp.{eq,ne,gt,ge,lt,le}.* %p, %r, 0` for zero-guard awareness.
    if op.startsWith "setp." && inst.srcs.size ≥ 2 then
      match inst.dst with
      | none => st
      | some dstP =>
          let pName := stripPtxReg dstP
          let s0 := stripPtxReg inst.srcs[0]!
          let s1 := stripPtxReg inst.srcs[1]!
          let isZeroLit (x : String) := parseIntConst? x == some 0
          let pn' :=
            if isPtxRegName s0 && isZeroLit s1 then
              if op.startsWith "setp.ne." || op.startsWith "setp.gt." then st.predNonzero.insert pName (s0, true)
              else if op.startsWith "setp.eq." || op.startsWith "setp.le." then st.predNonzero.insert pName (s0, false)
              else st.predNonzero.erase pName
            else if isPtxRegName s1 && isZeroLit s0 then
              if op.startsWith "setp.ne." || op.startsWith "setp.lt." then st.predNonzero.insert pName (s1, true)
              else if op.startsWith "setp.eq." || op.startsWith "setp.ge." then st.predNonzero.insert pName (s1, false)
              else st.predNonzero.erase pName
            else st.predNonzero.erase pName
          { st with predNonzero := pn' }
    -- Track early-exit zero guards (`@%p bra EXIT` where `p` means `r == 0` -> fall-through `r != 0`).
    else if op.startsWith "bra" then
      match inst.pred with
      | none => st
      | some g =>
          let (pName, isNeg) := parsePredTok g
          match st.predNonzero.get? pName with
          | some (reg, posMeansNz) =>
              let branchTakenMeansZero := if isNeg then posMeansNz else !posMeansNz
              if branchTakenMeansZero then { st with nonzeroRegs := st.nonzeroRegs.insert reg } else st
          | none => st
    else if isPtxStoreLikeDst inst then st
    else match inst.dst with
    | none => st
    | some rawDst =>
        let dst := stripPtxReg rawDst
        if !isPtxRegName dst then st
        else if !inSink then
          -- Kill stale metadata whenever a non-sink instruction may redefine `dst`.
          st.killReg dst
        else if inst.pred.isSome then
          -- Predicated instructions are conditional writes; never install their result
          -- unconditionally or retain a stale pre-predicate value.
          if (op.startsWith "div." || op.startsWith "rem.") && inst.srcs.size ≥ 2 then
            (stepPtxDivRem st pc inst constArgs ntidX ntidY dst).killReg dst
          else
            st.killReg dst
        -- 1. `ld.param.{u32,s32,b32,u64,s64,b64}`: seed parameter symbol or `--assume` constant.
        else if op.startsWith "ld.param." && inst.srcs.size ≥ 1 then
          let pname := stripPtxReg inst.srcs[0]!
          let w := opBitWidth op
          let (dId, ir1) := st.acc.ir.intern dst
          match lookupConstAssume constArgs pname with
          | some v =>
              (st.setReg dst { range := IntRange.const (v : Int) }).withIr (ir1.push (.movConst dId (v : Int)))
          | none =>
              let rng :=
                if w == 64 then (if isUnsignedOp op then IntRange.u64Full else IntRange.s64Full)
                else if isUnsignedOp op then IntRange.u32Full
                else IntRange.s32Full
              (st.setReg dst { range := rng, paramNames := [pname] }).withIr (ir1.push (.movParam dId rng.lo rng.hi))
        -- 2. `mov.* %d, %s`
        else if op.startsWith "mov." && inst.srcs.size ≥ 1 then
          match evalRegOrLit st.env constArgs ntidX ntidY inst.srcs[0]! with
          | some m =>
              let srcTok := stripPtxReg inst.srcs[0]!
              let (sId, ir1) := matPtxIrOp st.acc.ir constArgs ntidX ntidY inst.srcs[0]!
              let (dId, ir2) := ir1.intern dst
              let st1 := (st.setReg dst m).withIr (ir2.push (.movReg dId sId))
              if isPtxRegName srcTok && st.nonzeroRegs.contains srcTok then
                { st1 with nonzeroRegs := st1.nonzeroRegs.insert dst }
              else st1
          | none => st.killReg dst
        -- 3. `and.b32` / `and.b64` with constant mask -> tightens range & clears 32-bit wrap risk.
        else if op.startsWith "and." && inst.srcs.size ≥ 2 then
          match evalRegOrLit st.env constArgs ntidX ntidY inst.srcs[0]!,
                evalRegOrLit st.env constArgs ntidX ntidY inst.srcs[1]! with
          | some m0, some m1 =>
              if m1.isConst && m1.range.lo ≥ 0 then
                let mask := m1.range.lo.toNat
                let (aId, ir1) := matPtxIrOp st.acc.ir constArgs ntidX ntidY inst.srcs[0]!
                let (dId, ir2) := ir1.intern dst
                let ir3 := if m0.range.fitsU32 then ir2.push (.andMask dId aId mask) else ir2.push (.kill dId)
                (st.setReg dst { range := IntRange.andMaskNonneg m0.range mask, paramNames := m0.paramNames, usesGrid := m0.usesGrid }).withIr ir3
              else if m0.isConst && m0.range.lo ≥ 0 then
                let mask := m0.range.lo.toNat
                let (aId, ir1) := matPtxIrOp st.acc.ir constArgs ntidX ntidY inst.srcs[1]!
                let (dId, ir2) := ir1.intern dst
                let ir3 := if m1.range.fitsU32 then ir2.push (.andMask dId aId mask) else ir2.push (.kill dId)
                (st.setReg dst { range := IntRange.andMaskNonneg m1.range mask, paramNames := m1.paramNames, usesGrid := m1.usesGrid }).withIr ir3
              else st.killReg dst
          | _, _ => st.killReg dst
        -- 4. `shl.*` / `shr.*`
        else if (op.startsWith "shl." || op.startsWith "shr.") && inst.srcs.size ≥ 2 then
          stepPtxShift st pc inst constArgs ntidX ntidY dst
        -- 5. `div.*` / `rem.*`
        else if (op.startsWith "div." || op.startsWith "rem.") && inst.srcs.size ≥ 2 then
          stepPtxDivRem st pc inst constArgs ntidX ntidY dst
        -- 6. `add.*` / `sub.*`
        else if (op.startsWith "add." || op.startsWith "sub.") && inst.srcs.size ≥ 2 then
          match evalRegOrLit st.env constArgs ntidX ntidY inst.srcs[0]!,
                evalRegOrLit st.env constArgs ntidX ntidY inst.srcs[1]! with
          | some m0, some m1 =>
              let (aId, ir1) := matPtxIrOp st.acc.ir constArgs ntidX ntidY inst.srcs[0]!
              let (bId, ir2) := matPtxIrOp ir1 constArgs ntidX ntidY inst.srcs[1]!
              let (dId, ir3) := ir2.intern dst
              let irIns := if op.startsWith "add." then AddrIrInstr.add dId aId bId else AddrIrInstr.sub dId aId bId
              (st.setReg dst (OvMeta.combineAddSub (op.startsWith "sub.") m0 m1)).withIr (ir3.push irIns)
          | _, _ => st.killReg dst
        -- 7. `mul.wide.{s32,u32}` / `mad.wide.{s32,u32}`: safe 64-bit widening
        else if (op.startsWith "mul.wide." || op.startsWith "mad.wide.") && inst.srcs.size ≥ 2 then
          let m0? := evalRegOrLit st.env constArgs ntidX ntidY inst.srcs[0]!
          let m1? := evalRegOrLit st.env constArgs ntidX ntidY inst.srcs[1]!
          let m2? := if inst.srcs.size ≥ 3 then evalRegOrLit st.env constArgs ntidX ntidY inst.srcs[2]! else none
          let isU := isUnsignedOp op
          let st1 := match m0? with | some m => st.checkWidening pc op isU m inst.sourceFile inst.sourceLine false | none => st
          let st2 := match m1? with | some m => st1.checkWidening pc op isU m inst.sourceFile inst.sourceLine false | none => st1
          match m0?, m1? with
          | some m0, some m1 =>
              let prod := IntRange.mul m0.range m1.range
              let rng := match m2? with | some m2 => IntRange.add prod m2.range | none => prod
              let (aId, ir1) := matPtxIrOp st2.acc.ir constArgs ntidX ntidY inst.srcs[0]!
              let (bId, ir2) := matPtxIrOp ir1 constArgs ntidX ntidY inst.srcs[1]!
              let (dId, ir3) := ir2.intern dst
              let ir4 :=
                if inst.srcs.size ≥ 3 && m2?.isSome then
                  let (cId, ir3') := matPtxIrOp ir3 constArgs ntidX ntidY inst.srcs[2]!
                  ir3'.push (.mad dId aId bId cId)
                else ir3.push (.mul dId aId bId)
              (st2.setReg dst {
                range := rng,
                paramNames := mergeUniqueParams m0.paramNames m1.paramNames,
                usesGrid := m0.usesGrid || m1.usesGrid
              }).withIr ir4
          | _, _ => st2.killReg dst
        -- 8. `mul.hi.{s32,u32}` / `mad.hi.{s32,u32}`: pair with matching `mul.lo` for 64-bit products
        else if (op.startsWith "mul.hi." || op.startsWith "mad.hi.") && inst.srcs.size ≥ 2 then
          let pairKey := canonOvPair (stripPtxReg inst.srcs[0]!) (stripPtxReg inst.srcs[1]!)
          let env1 := match st.mulLoByPair[pairKey]? with
            | some loR =>
                match st.env[loR]? with
                | some lm => st.env.insert loR { lm with mul32Depth := 0, mulByParam := false }
                | none => st.env
            | none => st.env
          let st1 := { st with env := env1, mulHiPairs := st.mulHiPairs.insert pairKey }
          st1.killReg dst
        -- 9. `mul.lo.{s32,u32}` / `mad.lo.{s32,u32}`: 32-bit narrowing multiply/mad
        else if (op.startsWith "mul.lo." || op.startsWith "mad.lo.") && inst.srcs.size ≥ 2 then
          let w := opBitWidth op
          let is32 := w == 32
          let pairKey := canonOvPair (stripPtxReg inst.srcs[0]!) (stripPtxReg inst.srcs[1]!)
          let alreadyHasHi := is32 && st.mulHiPairs.contains pairKey
          let m0? := evalRegOrLit st.env constArgs ntidX ntidY inst.srcs[0]!
          let m1? := evalRegOrLit st.env constArgs ntidX ntidY inst.srcs[1]!
          let m2? := if inst.srcs.size ≥ 3 then evalRegOrLit st.env constArgs ntidX ntidY inst.srcs[2]! else none
          let isZero0 := match m0? with | some m => m.isConst && m.range.lo == 0 | none => false
          let isZero1 := match m1? with | some m => m.isConst && m.range.lo == 0 | none => false
          if isZero0 || isZero1 then
            match m2? with
            | some m2 =>
                let (cId, ir1) := matPtxIrOp st.acc.ir constArgs ntidX ntidY inst.srcs[2]!
                let (dId, ir2) := ir1.intern dst
                (st.setReg dst m2).withIr (ir2.push (.movReg dId cId))
            | none =>
                let (dId, ir1) := st.acc.ir.intern dst
                (st.setReg dst { range := IntRange.const 0 }).withIr (ir1.push (.movConst dId 0))
          else
            match m0?, m1? with
            | some m0, some m1 =>
                let isTrivialMul := (m0.isConst && m0.range.lo == 1) || (m1.isConst && m1.range.lo == 1)
                let mRes := OvMeta.combineMul is32 alreadyHasHi pc op m0 m1 m2?
                let (aId, ir1) := matPtxIrOp st.acc.ir constArgs ntidX ntidY inst.srcs[0]!
                let (bId, ir2) := matPtxIrOp ir1 constArgs ntidX ntidY inst.srcs[1]!
                let (dId, ir3) := ir2.intern dst
                let ir4 :=
                  if inst.srcs.size ≥ 3 && m2?.isSome then
                    let (cId, ir3') := matPtxIrOp ir3 constArgs ntidX ntidY inst.srcs[2]!
                    ir3'.push (.mad dId aId bId cId)
                  else ir3.push (.mul dId aId bId)
                let st1 := (st.setReg dst mRes).withIr ir4
                if is32 && !alreadyHasHi && !isTrivialMul then
                  { st1 with mulLoByPair := st1.mulLoByPair.insert pairKey dst }
                else st1
            | _, _ => st.killReg dst
        -- 10. `cvt.{s64.s32, u64.u32, u64.s32, s64.u32}`: widening 32-bit offset into 64-bit pointer
        else if (op.startsWith "cvt.s64.s32" || op.startsWith "cvt.u64.u32" ||
                 op.startsWith "cvt.u64.s32" || op.startsWith "cvt.s64.u32") && inst.srcs.size ≥ 1 then
          match evalRegOrLit st.env constArgs ntidX ntidY inst.srcs[0]! with
          | none => st.killReg dst
          | some mIn =>
              let isU := op.endsWith ".u32"
              let st1 := st.checkWidening pc op isU mIn inst.sourceFile inst.sourceLine true (some inst.srcs[0]!)
              let (sId, ir1) := matPtxIrOp st1.acc.ir constArgs ntidX ntidY inst.srcs[0]!
              let (dId, ir2) := ir1.intern dst
              (st1.setReg dst { range := mIn.range, paramNames := mIn.paramNames, usesGrid := mIn.usesGrid }).withIr
                (ir2.push (.movReg dId sId))
        -- 11. Any other instruction redefining `dst` invalidates stale metadata & nonzero proof.
        else
          st.killReg dst

/-- Compute branch-target label PCs, all registers defined at or after the first
    control-flow point (`bra`/`brx`/`call`/`ret`/`exit` or branch target), and whether
    any unmodeled indirect/unresolved control transfer exists (which fails closed on
    certificate emission). -/
private def computePtxCfKills (k : ParsedPtxKernel) : Std.HashSet Nat × Std.HashSet String × Bool := Id.run do
  let insts := k.insts
  let mut targets : Std.HashSet Nat := {}
  let mut firstCfPc : Nat := insts.size
  let mut hasUnresolvedCf := false
  for pc in [0:insts.size] do
    let ins := insts[pc]!
    if !ins.isLabel then
      let op := ins.opcode
      if op.startsWith "brx" || op == "call" || op.startsWith "call." then
        hasUnresolvedCf := true
        if pc < firstCfPc then firstCfPc := pc
      else if op.startsWith "bra" || op == "ret" || op.startsWith "ret." || op == "exit" || op.startsWith "exit." then
        if pc < firstCfPc then firstCfPc := pc
        if op.startsWith "bra" then
          if ins.srcs.size ≥ 1 then
            let tgtTok := trimS ins.srcs[0]!
            let tgt? :=
              match k.scopedLabels[(ins.scopeId, tgtTok)]? with
              | some p => some p
              | none   => k.labels[tgtTok]?
            match tgt? with
            | some tp =>
                targets := targets.insert tp
                if tp < firstCfPc then firstCfPc := tp
            | none => hasUnresolvedCf := true
          else hasUnresolvedCf := true
  let mut defsSet : Std.HashSet String := {}
  for pc in [firstCfPc:insts.size] do
    let ins := insts[pc]!
    if !ins.isLabel && !isPtxStoreLikeDst ins then
      if let some d := ins.dst then
        let dr := stripPtxReg d
        if isPtxRegName dr then
          defsSet := defsSet.insert dr
  return (targets, defsSet, hasUnresolvedCf)

/-- Kill only registers currently live in `env` or `nonzeroRegs` that belong to `killSet`,
    reducing control-flow kill cost from O(|branches| * |all_regs|) to O(|insts|) amortized. -/
private def PtxOvState.killMany (st : PtxOvState) (killSet : Std.HashSet String) : PtxOvState := Id.run do
  if killSet.isEmpty || (st.env.isEmpty && st.nonzeroRegs.isEmpty) then
    return st
  let mut toKill : Array String := #[]
  for (r, _) in st.env.toList do
    if killSet.contains r then toKill := toKill.push r
  for r in st.nonzeroRegs.toList do
    if killSet.contains r && !st.env.contains r then toKill := toKill.push r
  let mut s := st
  for r in toKill do
    s := s.killReg r
  return s

/-- Analyze a parsed NVPTX kernel for address-sink 32-bit integer offset overflow,
    provable shift-amount UB, and unguarded address-calculation division by zero,
    returning structured `OvAuditResult` (including certificate status for `--emit-cert`). -/
def auditPtxAddressOverflowFull (k : ParsedPtxKernel) (constArgs : List (String × Nat) := []) :
    OvAuditResult := Id.run do
  let insts := k.insts
  let sinkPcs := computeAddressSinkPcs insts
  let (branchTargets, cfKillRegs, hasUnresolvedCf) := computePtxCfKills k
  -- `.maxntid` bounds total CTA threads (`x*y*z`), not individual dimensions, so
  -- both `ntidX` and `ntidY` default to `maxThreads` (1024 if unspecified) unless
  -- pinned per-dimension by `.reqntid` or `--assume`.
  let maxThreads := k.maxThreadsPerCta?.getD 1024
  let ntidX := k.ntidX?.getD maxThreads
  let ntidY := k.ntidY?.getD maxThreads
  let mut st : PtxOvState := {}
  for pc in [0:insts.size] do
    let ins := insts[pc]!
    if ins.isLabel && branchTargets.contains pc then
      st := st.killMany cfKillRegs
    else
      st := stepPtxOvInst st pc ins sinkPcs[pc]! constArgs ntidX ntidY
      let op := ins.opcode
      if op.startsWith "brx" || op == "call" || op.startsWith "call." ||
         (ins.pred.isNone && (op.startsWith "bra" || op == "ret" || op.startsWith "ret." || op == "exit" || op.startsWith "exit.")) then
        st := st.killMany cfKillRegs
  let irFinal := if hasUnresolvedCf then { st.acc.ir with truncated := true } else st.acc.ir
  let (finalIr, certStatus) := irFinal.finalizeWithStatus
  let bounds := if finalIr.isEmpty then #[] else st.acc.verifiedBounds
  return {
    findings := st.acc.findings,
    verifiedBounds := bounds,
    verifiedAddrIr := finalIr,
    addrIrCertStatus := certStatus
  }

def auditPtxAddressOverflowWithBounds (k : ParsedPtxKernel) (constArgs : List (String × Nat) := []) :
    Array IsaOverflowFinding × Array VerifiedAddressBound :=
  let r := auditPtxAddressOverflowFull k constArgs
  (r.findings, r.verifiedBounds)

def auditPtxAddressOverflow (k : ParsedPtxKernel) (constArgs : List (String × Nat) := []) :
    Array IsaOverflowFinding :=
  (auditPtxAddressOverflowWithBounds k constArgs).1

end TileCert.Isa
