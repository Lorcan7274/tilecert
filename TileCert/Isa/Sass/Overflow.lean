/-
  TileCert/Isa/Sass/Overflow.lean
  ===============================
  Phase 1 Address-Sink 32-Bit Integer Overflow & Shift-UB analysis for compiled
  NVIDIA SASS (`cuobjdump --dump-sass` / `nvdisasm`), backed by the formally
  verified `TileCert.Hardware.IntRangeModel` abstract domain.

  Anti-noise discipline (matching `Ptx/Overflow.lean` and `Amd/Overflow.lean`):
  - Strictly backward-slices from memory/TMA/TMEM address sinks (`LDG`, `STG`,
    `LDS`, `STS`, `LDSM`, `STSM`, `LDGSTS`, `LDL`, `STL`, `ATOM*`, `RED*`,
    `UTMALDG`, `UTMASTG`, `UBLKCP`, `LDTM`, `STTM`, `UTCCP`).
  - Ignores non-address arithmetic (hashes, PRNGs, payload math).
  - Treats `IMAD.WIDE` as safe 64-bit widening (only flags if an *input* already
    wrapped in 32-bit narrowing `IMAD`).
  - Never flags bare 1D `SR_CTAID.X * c[0x0][0x0] + SR_TID.X` (`blockDim.x` at
    `c[0x0][0x0..0x8]` is distinguished from user kernel parameters at `>= 0x160`).
  - Respects `LOP3` constant bitmask clamping (`a & mask`).
-/

import Std.Data.HashMap
import Std.Data.HashSet
import TileCert.Hardware.IntRangeModel
import TileCert.Isa.OverflowCommon
import TileCert.Isa.Sass.Types
import TileCert.Isa.Sass.Eval

namespace TileCert.Isa

open TileCert.Hardware

private def sassOvRegKey : SassReg → Option String
  | .r i  => some s!"R{i}"
  | .ur i => some s!"UR{i}"
  | .rz   => none
  | .urz  => none

private def sassOvRegKeyNext : SassReg → Option String
  | .r i  => some s!"R{i + 1}"
  | .ur i => some s!"UR{i + 1}"
  | .rz   => none
  | .urz  => none

private def isSassAddressSinkOp (b : String) : Bool :=
  b == "LDG" || b == "LDGMC" || b == "STG" || b == "LDGSTS" ||
  b == "LDS" || b == "STS" || b == "LDSM" || b == "STSM" ||
  b == "LDL" || b == "STL" ||
  b == "ATOM" || b == "ATOMG" || b == "ATOMS" ||
  b == "RED" || b == "REDG" || b == "REDS" ||
  b == "UTMALDG" || b == "UTMASTG" || b == "UTMAREDG" || b == "UBLKCP" || b == "UBLKRED" ||
  b == "LDTM" || b == "STTM" || b == "LDT" || b == "STT" || b == "UTCCP" || b == "UTCSHIFT"

private def extractSassBracketRegs (tok : String) : Array String := Id.run do
  let n := tok.utf8ByteSize
  let mut lb := n
  let mut rb := n
  for i in [0:n] do
    let ch := fastByteAt tok i
    if ch == 91 && lb == n then lb := i
    else if ch == 93 && lb < n && rb == n then rb := i
  if lb ≥ n || rb ≤ lb + 1 then return #[]
  let inner := fastSlice tok (lb + 1) rb
  let m := inner.utf8ByteSize
  let mut out : Array String := #[]
  let mut start := 0
  let mut i := 0
  while i ≤ m do
    let isEnd := i == m
    let ch := if isEnd then 0 else fastByteAt inner i
    if isEnd || (i > start && (ch == 43 || ch == 45)) then
      let sub := fastTrimSlice inner start i
      if !sub.isEmpty then
        if let some rg := parseSassReg sub then
          if let some k := sassOvRegKey rg then
            out := out.push k
          if fastHasSub sub ".64" then
            if let some k2 := sassOvRegKeyNext rg then
              out := out.push k2
      start := i + 1
    i := i + 1
  return out

private def extractSassOperandRegKeys (tok : String) : Array String := Id.run do
  let t0 := trimStr tok
  if t0.isEmpty then return #[]
  if fastHasSub t0 "[" then
    if t0.startsWith "c[" || t0.startsWith "C[" then
      let mut out : Array String := #[]
      for part in t0.splitOn "[" do
        if fastHasSub part "]" then
          out := out ++ extractSassBracketRegs ("[" ++ part)
      return out
    else
      return extractSassBracketRegs t0
  let mut s := t0
  while !s.isEmpty && (s.startsWith "-" || s.startsWith "~" || s.startsWith "|") do
    s := trimStr (fastSlice s 1 s.utf8ByteSize)
  if s.endsWith "|" then
    s := trimStr (fastSlice s 0 (s.utf8ByteSize - 1))
  match parseSassReg s with
  | some rg =>
      let mut out : Array String := #[]
      if let some k := sassOvRegKey rg then out := out.push k
      if fastHasSub s ".64" then
        if let some k2 := sassOvRegKeyNext rg then out := out.push k2
      return out
  | none => return #[]

private def extractSassSinkSeedRegs (ins : SassInstr) : Array String := Id.run do
  let mut regs : Array String := #[]
  let b := ins.baseOp
  for tok in ins.operands do
    if fastHasSub tok "[" && !tok.startsWith "c[" && !tok.startsWith "C[" then
      regs := regs ++ extractSassBracketRegs tok
    else if b == "UTMALDG" || b == "UTMASTG" || b == "UTMAREDG" ||
            b == "UBLKCP" || b == "UBLKRED" ||
            b == "LDTM" || b == "STTM" || b == "LDT" || b == "STT" ||
            b == "UTCCP" || b == "UTCSHIFT" then
      regs := regs ++ extractSassOperandRegKeys tok
  return regs

private def sassInstrWrittenRegs (ins : SassInstr) : Array String × Nat := Id.run do
  let b := ins.baseOp
  if isNonRegWriteOp b || isPredOnlyWriteOp b ||
     b == "ISETP" || b == "UISETP" || b == "PLOP3" || b == "UPLOP3" ||
     b == "UR2UP" || b == "R2P" then
    return (#[], 0)
  let offP := skipPredPrefix ins.operands 0
  if offP ≥ ins.operands.size then return (#[], offP)
  let dstTok := ins.operands[offP]!
  if fastHasSub dstTok "[" then return (#[], offP)
  match parseSassReg dstTok with
  | some rg =>
      let mut w : Array String := #[]
      if let some k := sassOvRegKey rg then w := w.push k
      let isWide := fastHasSub ins.opcode ".WIDE" || fastHasSub ins.opcode ".64" ||
                    b == "CS2R" || b == "MOV64IUR" || b == "UCLEA"
      if isWide then
        if let some k2 := sassOvRegKeyNext rg then w := w.push k2
      let mut nextSrc := offP + 1
      if nextSrc < ins.operands.size then
        if let some (_, isU, pIdx) := parsePredToken ins.operands[nextSrc]! then
          if pIdx < 7 then
            w := w.push (if isU then s!"UP{pIdx}" else s!"P{pIdx}")
          nextSrc := nextSrc + 1
      return (w, nextSrc)
  | none => return (#[], offP + 1)

private def sassInstrReadRegs (ins : SassInstr) (srcStart : Nat) : Array String := Id.run do
  let mut regs : Array String := #[]
  for i in [srcStart:ins.operands.size] do
    let tok := ins.operands[i]!
    regs := regs ++ extractSassOperandRegKeys tok
    if let some (_, isU, pIdx) := parsePredToken tok then
      if pIdx < 7 then
        regs := regs.push (if isU then s!"UP{pIdx}" else s!"P{pIdx}")
  return regs

/-- Strict backward def-use reachability from NVIDIA SASS memory/TMA/TMEM address sinks. -/
def computeSassAddressSinkPcs (instrs : Array SassInstr) : Array Bool := Id.run do
  let n := instrs.size
  let mut sinkPcs : Array Bool := Array.replicate n false
  let mut sinkRegs : Std.HashSet String := {}
  for _ in [0:2] do
    let mut i := n
    while i > 0 do
      i := i - 1
      let ins := instrs[i]!
      let deadG := match ins.guard with | some (true, _, 7) => true | _ => false
      if !deadG then
        let (written, srcStart) := sassInstrWrittenRegs ins
        let feedsSink := written.any (fun r => sinkRegs.contains r)
        if feedsSink then
          sinkPcs := sinkPcs.set! i true
          let reads := sassInstrReadRegs ins srcStart
          if ins.guard.isNone then
            for wr in written do
              sinkRegs := sinkRegs.erase wr
          for sr in reads do
            sinkRegs := sinkRegs.insert sr
        else if ins.guard.isNone then
          for wr in written do
            sinkRegs := sinkRegs.erase wr
        if isSassAddressSinkOp ins.baseOp then
          sinkPcs := sinkPcs.set! i true
          for r in extractSassSinkSeedRegs ins do
            sinkRegs := sinkRegs.insert r
  return sinkPcs

private structure SassOvState where
  env          : Std.HashMap String OvMeta := {}
  carrySrc     : Std.HashMap String (String × OvMeta) := {}
  mulLoByPair  : Std.HashMap (String × String) String := {}
  mulHiPairs   : Std.HashSet (String × String) := {}
  acc          : OvAccum := {}

private def sassDiagCfg : OvDiagCfg := { hexPc := true }

private def killSassIr (ir : AddrIrBuilder) (r : String) : AddrIrBuilder :=
  match ir.regIds[r]? with
  | some id => ir.push (.kill id)
  | none    => ir

private def evalSassConstBank? (tok : String) : Option OvMeta :=
  let t := trimStr tok
  if !(t.startsWith "c[" || t.startsWith "C[") then none
  else match t.splitOn "][" with
  | bankRaw :: offRaw :: _ =>
      let bankStr := (bankRaw.drop 2).toString
      let offStr := if offRaw.endsWith "]" then fastSlice offRaw 0 (offRaw.utf8ByteSize - 1) else offRaw
      match parseSassInt bankStr, parseSassInt offStr with
      | some bank, some off =>
          if bank == 0 && off ≥ 0 && off ≤ 0x8 then
            some { range := ⟨1, 1024⟩ }
          else if bank == 0 && off ≥ 0xc && off ≤ 0x14 then
            some { range := IntRange.u32Full, usesGrid := true }
          else
            some { range := IntRange.s32Full, paramNames := [t] }
      | _, _ => none
  | _ => none

private def matSassIrOp (ir : AddrIrBuilder) (rawTok : String) : Nat × AddrIrBuilder :=
  let t0 := trimStr rawTok
  let neg := t0.startsWith "-"
  let t := if neg then trimStr (fastSlice t0 1 t0.utf8ByteSize) else t0
  match parseSassInt t with
  | some k =>
      let (id, ir1) := ir.fresh
      (id, ir1.push (.movConst id (if neg then -k else k)))
  | none =>
      match evalSassConstBank? t with
      | some cb =>
          let r := if neg then IntRange.neg cb.range else cb.range
          let (id, ir1) := ir.fresh
          (id, ir1.push (.movParam id r.lo r.hi))
      | none =>
          match parseSassReg t with
          | some .rz | some .urz =>
              let (id, ir1) := ir.fresh
              (id, ir1.push (.movConst id 0))
          | some rg =>
              match sassOvRegKey rg with
              | some key =>
                  let (id, ir1) := ir.intern key
                  if neg then
                    let (nid, ir2) := ir1.fresh
                    (nid, ir2.push (.neg nid id))
                  else (id, ir1)
              | none =>
                  let (id, ir1) := ir.fresh
                  (id, ir1.push (.kill id))
          | none =>
              let (id, ir1) := ir.fresh
              (id, ir1.push (.kill id))

private def evalSassOperand (env : Std.HashMap String OvMeta) (rawTok : String) :
    Option OvMeta :=
  let t0 := trimStr rawTok
  if t0.isEmpty then none
  else
    let neg := t0.startsWith "-"
    let t := if neg then trimStr (fastSlice t0 1 t0.utf8ByteSize) else t0
    match parseSassInt t with
    | some k => some { range := IntRange.const (if neg then -k else k) }
    | none =>
        match evalSassConstBank? t with
        | some cb => some (if neg then { cb with range := IntRange.neg cb.range } else cb)
        | none =>
            match parseSassReg t with
            | some .rz | some .urz => some { range := IntRange.const 0 }
            | some rg =>
                match sassOvRegKey rg with
                | some key =>
                    match env[key]? with
                    | some m => some (if neg then { m with range := IntRange.neg m.range } else m)
                    | none => none
                | none => none
            | none => none

private def isUnsignedSassOp (op : String) : Bool :=
  fastHasSub op ".U32" || fastHasSub op ".U64" || fastHasSub op ".U16"

private def sassOpBitWidth (op : String) : Nat :=
  if fastHasSub op ".64" || fastHasSub op ".U64" || fastHasSub op ".S64" then 64 else 32

private def SassOvState.withIr (st : SassOvState) (ir' : AddrIrBuilder) : SassOvState :=
  { st with acc := { st.acc with ir := ir' } }

private def SassOvState.recordFinding (st : SassOvState) (pc : Nat) (op : String)
    (kind : OverflowFindingKind) (proved : Bool) (detail : String)
    (sf : Option String) (sl : Option Nat) : SassOvState :=
  { st with acc := st.acc.recordFinding pc op kind proved detail sf sl }

private def SassOvState.recordBound (st : SassOvState) (pc : Nat) (op : String)
    (kind : VerifiedBoundKind) (lo hi : Int) : SassOvState :=
  { st with acc := st.acc.recordBound pc op kind lo hi }

private def SassOvState.checkWidening (st : SassOvState) (pc : Nat) (op : String) (isU : Bool)
    (mIn : OvMeta) (sf : Option String) (sl : Option Nat)
    (srcTok? : Option String := none) : SassOvState :=
  let fits := if isU then mIn.range.fitsU32 else mIn.range.fitsS32
  let (st0, sId?) :=
    if fits && mIn.paramNames.isEmpty && !mIn.usesGrid then
      match srcTok? with
      | some tok =>
          let (sId, ir1) := matSassIrOp st.acc.ir tok
          (st.withIr ir1, some sId)
      | none => (st, none)
    else (st, none)
  { st0 with acc := st0.acc.checkWidening sassDiagCfg pc op isU mIn sf sl true sId? }

private def stepSassShift (st : SassOvState) (ins : SassInstr) (offP : Nat) (dst : String) : SassOvState :=
  let b := ins.baseOp
  let op := ins.opcode
  let pc := ins.pc
  let w := sassOpBitWidth op
  let isShf := b == "SHF" || b == "USHF"
  let isLeft := b == "SHL" || fastHasSub op ".L."
  let isRight := b == "SHR" || fastHasSub op ".R."
  let isHi := fastHasSub op ".HI"
  let (baseIdx, shIdx, hiIdx?) :=
    if isShf && offP + 3 < ins.operands.size then (offP + 1, offP + 2, some (offP + 3))
    else (offP + 1, offP + 2, none)
  let mBase? := evalSassOperand st.env ins.operands[baseIdx]!
  let mSh? := evalSassOperand st.env ins.operands[shIdx]!
  let mHi? := match hiIdx? with | some hi => evalSassOperand st.env ins.operands[hi]! | none => none
  -- Sign-extension idiom `SHF.R.S32.HI Rd, RZ, 0x1f, R_off` (widening s32 -> s64)
  if isShf && isRight && isHi && fastHasSub op ".S32" then
    match mSh?, mHi?, hiIdx? with
    | some mSh, some mHi, some hiI =>
        if mSh.isConst && mSh.range.lo == 31 then
          let st1 := st.checkWidening pc op false mHi ins.sourceFile ins.sourceLine (some ins.operands[hiI]!)
          let (dId, ir1) := st1.acc.ir.intern dst
          { st1.withIr (ir1.push (.movParam dId (-1) 0)) with env := st1.env.insert dst { range := ⟨-1, 0⟩ } }
        else { st.withIr (killSassIr st.acc.ir dst) with env := st.env.erase dst }
    | _, _, _ => { st.withIr (killSassIr st.acc.ir dst) with env := st.env.erase dst }
  else
    match mSh? with
    | none => { st.withIr (killSassIr st.acc.ir dst) with env := st.env.erase dst }
    | some shM =>
        let isLegalHiExtract := isShf && isHi && shM.isConst && shM.range.lo == 32
        if shM.range.provablyShiftUb w && !isLegalHiExtract then
          let detail := s!"provable shift UB on {w}-bit SASS `{op}`: shift amount in [{shM.range.lo}, {shM.range.hi}] is outside [0, {w - 1}]"
          let st1 := st.recordFinding pc op .shiftUb true detail ins.sourceFile ins.sourceLine
          { st1.withIr (killSassIr st1.acc.ir dst) with env := st1.env.erase dst }
        else
          let st1 :=
            if shM.range.shiftSafe w then
              let stB := st.recordBound pc op (.shiftSafe w) shM.range.lo shM.range.hi
              let (shId, ir1) := matSassIrOp stB.acc.ir ins.operands[shIdx]!
              stB.withIr (ir1.push (.checkShiftSafe shId w))
            else st
          if isLeft && !isHi && shM.isConst && shM.range.lo ≥ 0 && shM.range.lo < w then
            let kSh := shM.range.lo.toNat
            match mBase? with
            | none => { st1.withIr (killSassIr st1.acc.ir dst) with env := st1.env.erase dst }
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
                let (aId, ir1) := matSassIrOp st1.acc.ir ins.operands[baseIdx]!
                let (dId, ir2) := ir1.intern dst
                { st1.withIr (ir2.push (.shlConst dId aId kSh)) with env := st1.env.insert dst mRes }
          else if isRight && shM.isConst && shM.range.lo ≥ 0 && shM.range.lo < w then
            let kSh := shM.range.lo.toNat
            let isSigned := fastHasSub op ".S32" || fastHasSub op ".S64"
            let srcM? := if isShf && isHi then mHi? else mBase?
            let srcTok? := if isShf && isHi then hiIdx?.map (fun hiI => ins.operands[hiI]!) else some ins.operands[baseIdx]!
            match srcM?, srcTok? with
            | some baseM, some sTok =>
                let rangeOk :=
                  if isSigned then baseM.range.lo ≥ 0 && baseM.range.fitsS32
                  else baseM.range.fitsU32
                if rangeOk then
                  let mRes : OvMeta := {
                    range := IntRange.shrNatConst baseM.range kSh,
                    paramNames := baseM.paramNames, usesGrid := baseM.usesGrid
                  }
                  let (aId, ir1) := matSassIrOp st1.acc.ir sTok
                  let (dId, ir2) := ir1.intern dst
                  { st1.withIr (ir2.push (.shrNatConst dId aId kSh)) with env := st1.env.insert dst mRes }
                else { st1.withIr (killSassIr st1.acc.ir dst) with env := st1.env.erase dst }
            | _, _ => { st1.withIr (killSassIr st1.acc.ir dst) with env := st1.env.erase dst }
          else
            { st1.withIr (killSassIr st1.acc.ir dst) with env := st1.env.erase dst }

private def stepSassImad (st : SassOvState) (ins : SassInstr) (offP : Nat) (dstRg : SassReg) (dst : String) : SassOvState :=
  let op := ins.opcode
  let pc := ins.pc
  let m0? := evalSassOperand st.env ins.operands[offP + 1]!
  let m1? := evalSassOperand st.env ins.operands[offP + 2]!
  let m2? := evalSassOperand st.env ins.operands[offP + 3]!
  if fastHasSub op ".WIDE" then
    let isU := isUnsignedSassOp op
    let st1 := match m0? with | some m => st.checkWidening pc op isU m ins.sourceFile ins.sourceLine (some ins.operands[offP + 1]!) | none => st
    let st2 := match m1? with | some m => st1.checkWidening pc op isU m ins.sourceFile ins.sourceLine (some ins.operands[offP + 2]!) | none => st1
    let (env1, ir1) := match m0?, m1? with
      | some m0, some m1 =>
          let prod := IntRange.mul m0.range m1.range
          let rng := match m2? with | some m2 => IntRange.add prod m2.range | none => prod
          let (aId, i1) := matSassIrOp st2.acc.ir ins.operands[offP + 1]!
          let (bId, i2) := matSassIrOp i1 ins.operands[offP + 2]!
          let (dId, i3) := i2.intern dst
          let i4 := match m2? with
            | some _ => let (cId, i3a) := matSassIrOp i3 ins.operands[offP + 3]!; i3a.push (.mad dId aId bId cId)
            | none   => i3.push (.mul dId aId bId)
          (st2.env.insert dst { range := rng, paramNames := mergeUniqueParams m0.paramNames m1.paramNames, usesGrid := m0.usesGrid || m1.usesGrid }, i4)
      | _, _ => (st2.env.erase dst, killSassIr st2.acc.ir dst)
    let (env2, ir2) := match sassOvRegKeyNext dstRg with | some d2 => (env1.erase d2, killSassIr ir1 d2) | none => (env1, ir1)
    { st2.withIr ir2 with env := env2 }
  else if fastHasSub op ".HI" then
    let pairKey := canonOvPair (trimStr ins.operands[offP + 1]!) (trimStr ins.operands[offP + 2]!)
    let env1 := match st.mulLoByPair[pairKey]? with
      | some loR =>
          match st.env[loR]? with
          | some lm => st.env.insert loR { lm with mul32Depth := 0, mulByParam := false }
          | none => st.env
      | none => st.env
    { st.withIr (killSassIr st.acc.ir dst) with env := env1.erase dst, mulHiPairs := st.mulHiPairs.insert pairKey }
  else if fastHasSub op ".MOV" then
    match m2? with
    | some m2 =>
        let (sId, ir1) := matSassIrOp st.acc.ir ins.operands[offP + 3]!
        let (dId, ir2) := ir1.intern dst
        { st.withIr (ir2.push (.movReg dId sId)) with env := st.env.insert dst m2 }
    | none => { st.withIr (killSassIr st.acc.ir dst) with env := st.env.erase dst }
  else if fastHasSub op ".IADD" then
    match m0?, m2? with
    | some m0, some m2 =>
        let mRes := OvMeta.combineAddSub false m0 m2
        let (aId, ir1) := matSassIrOp st.acc.ir ins.operands[offP + 1]!
        let (cId, ir2) := matSassIrOp ir1 ins.operands[offP + 3]!
        let (dId, ir3) := ir2.intern dst
        { st.withIr (ir3.push (.add dId aId cId)) with env := st.env.insert dst mRes }
    | _, _ => { st.withIr (killSassIr st.acc.ir dst) with env := st.env.erase dst }
  else
    let isZero0 := match m0? with | some m => m.isConst && m.range.lo == 0 | none => false
    let isZero1 := match m1? with | some m => m.isConst && m.range.lo == 0 | none => false
    if isZero0 || isZero1 then
      match m2? with
      | some m2 =>
          let (sId, ir1) := matSassIrOp st.acc.ir ins.operands[offP + 3]!
          let (dId, ir2) := ir1.intern dst
          { st.withIr (ir2.push (.movReg dId sId)) with env := st.env.insert dst m2 }
      | none => { st.withIr (killSassIr st.acc.ir dst) with env := st.env.erase dst }
    else
      match m0?, m1? with
      | some m0, some m1 =>
          let pairKey := canonOvPair (trimStr ins.operands[offP + 1]!) (trimStr ins.operands[offP + 2]!)
          let alreadyHasHi := st.mulHiPairs.contains pairKey
          let isTrivialMul := (m0.isConst && m0.range.lo == 1) || (m1.isConst && m1.range.lo == 1)
          let mRes := OvMeta.combineMul true alreadyHasHi pc op m0 m1 m2?
          let (aId, ir1) := matSassIrOp st.acc.ir ins.operands[offP + 1]!
          let (bId, ir2) := matSassIrOp ir1 ins.operands[offP + 2]!
          let (dId, ir3) := ir2.intern dst
          let ir4 := match m2? with
            | some _ => let (cId, ir3a) := matSassIrOp ir3 ins.operands[offP + 3]!; ir3a.push (.mad dId aId bId cId)
            | none   => ir3.push (.mul dId aId bId)
          let ml' := if !alreadyHasHi && !isTrivialMul then st.mulLoByPair.insert pairKey dst else st.mulLoByPair
          { st.withIr ir4 with env := st.env.insert dst mRes, mulLoByPair := ml' }
      | _, _ => { st.withIr (killSassIr st.acc.ir dst) with env := st.env.erase dst }

private def stepSassLea (st : SassOvState) (ins : SassInstr) (offP : Nat) (dst : String) : SassOvState :=
  let op := ins.opcode
  let pc := ins.pc
  let (carryPred?, src0Idx) :=
    match parsePredToken ins.operands[offP + 1]! with
    | some (_, isU, pIdx) =>
        (if pIdx < 7 then some (if isU then s!"UP{pIdx}" else s!"P{pIdx}") else none, offP + 2)
    | none => (none, offP + 1)
  if fastHasSub op ".HI" then
    let mOff? := if src0Idx < ins.operands.size then evalSassOperand st.env ins.operands[src0Idx]! else none
    let isSx32 := fastHasSub op ".SX32"
    let offHiIsZero :=
      if src0Idx + 2 < ins.operands.size then
        match evalSassOperand st.env ins.operands[src0Idx + 2]! with
        | some mh => mh.isConst && mh.range.lo == 0
        | none => false
      else true
    let st1 :=
      if isSx32 || offHiIsZero then
        match mOff? with
        | some mOff => st.checkWidening pc op (!isSx32 && isUnsignedSassOp op) mOff ins.sourceFile ins.sourceLine (some ins.operands[src0Idx]!)
        | none => st
      else st
    { st1.withIr (killSassIr st1.acc.ir dst) with env := st1.env.erase dst }
  else if src0Idx + 2 < ins.operands.size then
    match evalSassOperand st.env ins.operands[src0Idx]!,
          evalSassOperand st.env ins.operands[src0Idx + 1]!,
          parseSassInt ins.operands[src0Idx + 2]! with
    | some mA, some mB, some sh =>
        if 0 ≤ sh && sh < 32 then
          let kSh := sh.toNat
          let st1 := st.recordBound pc op (.shiftSafe 32) sh sh
          let (shId, ir0) := st1.acc.ir.fresh
          let ir1 := (ir0.push (.movConst shId sh)).push (.checkShiftSafe shId 32)
          let (aId, ir2) := matSassIrOp ir1 ins.operands[src0Idx]!
          let (bId, ir3) := matSassIrOp ir2 ins.operands[src0Idx + 1]!
          let (tId, ir4) := ir3.fresh
          let (dId, ir5) := ir4.intern dst
          let ir6 := (ir5.push (.shlConst tId aId kSh)).push (.add dId tId bId)
          let rng := IntRange.add (IntRange.shlConst mA.range kSh) mB.range
          let newDepth := if kSh > 0 then max mA.mul32Depth mB.mul32Depth + 1 else max mA.mul32Depth mB.mul32Depth
          let carry := if mA.mul32Depth ≥ mB.mul32Depth then mA else mB
          let resMeta : OvMeta := {
            range := rng,
            paramNames := mergeUniqueParams mA.paramNames mB.paramNames,
            usesGrid := mA.usesGrid || mB.usesGrid,
            mul32Depth := newDepth,
            mulByParam := mA.mulByParam || mB.mulByParam,
            srcPc := if carry.srcPc != 0 then carry.srcPc else pc,
            srcOp := if !carry.srcOp.isEmpty then carry.srcOp else op
          }
          let cs' := match carryPred? with | some cp => st1.carrySrc.insert cp (dst, mA) | none => st1.carrySrc
          { st1.withIr ir6 with env := st1.env.insert dst resMeta, carrySrc := cs' }
        else { st.withIr (killSassIr st.acc.ir dst) with env := st.env.erase dst }
    | _, _, _ => { st.withIr (killSassIr st.acc.ir dst) with env := st.env.erase dst }
  else { st.withIr (killSassIr st.acc.ir dst) with env := st.env.erase dst }

private def stepSassIadd3 (st : SassOvState) (ins : SassInstr) (offP : Nat) (dst : String) : SassOvState :=
  let op := ins.opcode
  let pc := ins.pc
  let (carryPred?, src0Idx) :=
    match parsePredToken ins.operands[offP + 1]! with
    | some (_, isU, pIdx) =>
        (if pIdx < 7 then some (if isU then s!"UP{pIdx}" else s!"P{pIdx}") else none, offP + 2)
    | none => (none, offP + 1)
  if fastHasSub op ".X" then
    let carried? : Option (String × String × OvMeta) := Id.run do
      let mut res : Option (String × String × OvMeta) := none
      for oi in [src0Idx:ins.operands.size] do
        if let some (_, isU, pIdx) := parsePredToken ins.operands[oi]! then
          if pIdx < 7 then
            let pk := if isU then s!"UP{pIdx}" else s!"P{pIdx}"
            if let some (loR, cm) := st.carrySrc[pk]? then res := some (pk, loR, cm)
      return res
    let hasZeroHi :=
      (src0Idx < ins.operands.size && (parseSassReg ins.operands[src0Idx]! == some .rz || parseSassReg ins.operands[src0Idx]! == some .urz)) ||
      (src0Idx + 1 < ins.operands.size && (parseSassReg ins.operands[src0Idx + 1]! == some .rz || parseSassReg ins.operands[src0Idx + 1]! == some .urz))
    let (st1, pk?, loR?) :=
      match carried? with
      | some (pk, loR, cm) =>
          let s' := if hasZeroHi then st.checkWidening pc op true cm ins.sourceFile ins.sourceLine else st
          (s', some pk, some loR)
      | none => (st, none, none)
    let env1 := st1.env.erase dst
    let env2 := match loR? with
      | some loR =>
          match env1[loR]? with
          | some lm => env1.insert loR { lm with mul32Depth := 0, mulByParam := false }
          | none => env1
      | none => env1
    let cs' := match pk? with | some pk => st1.carrySrc.erase pk | none => st1.carrySrc
    { st1 with env := env2, carrySrc := cs' }
  else if src0Idx + 1 < ins.operands.size then
    let m0? := evalSassOperand st.env ins.operands[src0Idx]!
    let m1? := evalSassOperand st.env ins.operands[src0Idx + 1]!
    let m2? := if src0Idx + 2 < ins.operands.size then evalSassOperand st.env ins.operands[src0Idx + 2]! else some { range := IntRange.const 0 }
    match m0?, m1?, m2? with
    | some m0, some m1, some m2 =>
        let best :=
          if m0.mul32Depth ≥ m1.mul32Depth && m0.mul32Depth ≥ m2.mul32Depth then m0
          else if m1.mul32Depth ≥ m2.mul32Depth then m1
          else m2
        let resMeta := OvMeta.combineAddSub false (OvMeta.combineAddSub false m0 m1) m2
        let cs' := match carryPred? with
          | some cp => if best.mul32Depth > 0 then st.carrySrc.insert cp (dst, best) else st.carrySrc.erase cp
          | none => st.carrySrc
        let (aId, ir1) := matSassIrOp st.acc.ir ins.operands[src0Idx]!
        let (bId, ir2) := matSassIrOp ir1 ins.operands[src0Idx + 1]!
        let (dId, ir3) := ir2.intern dst
        let ir4 :=
          if src0Idx + 2 < ins.operands.size then
            let (tId, ir3a) := ir3.fresh
            let (cId, ir3b) := matSassIrOp ir3a ins.operands[src0Idx + 2]!
            (ir3b.push (.add tId aId bId)).push (.add dId tId cId)
          else ir3.push (.add dId aId bId)
        { st.withIr ir4 with env := st.env.insert dst resMeta, carrySrc := cs' }
    | _, _, _ =>
        let cs' := match carryPred? with | some cp => st.carrySrc.erase cp | none => st.carrySrc
        { st.withIr (killSassIr st.acc.ir dst) with env := st.env.erase dst, carrySrc := cs' }
  else { st.withIr (killSassIr st.acc.ir dst) with env := st.env.erase dst }

private def stepSassOvInst (st : SassOvState) (ins : SassInstr) : SassOvState :=
  let b := ins.baseOp
  let op := ins.opcode
  let offP := skipPredPrefix ins.operands 0
  if offP ≥ ins.operands.size then st
  else match parseSassReg ins.operands[offP]! with
  | none => st
  | some dstRg =>
      match sassOvRegKey dstRg with
      | none => st
      | some dst =>
          if (b == "S2R" || b == "S2UR") && offP + 1 < ins.operands.size then
            let sr := trimStr ins.operands[offP + 1]!
            let (dId, ir1) := st.acc.ir.intern dst
            let mRes? : Option (OvMeta × AddrIrInstr) :=
              if sr == "SR_LANEID" then some ({ range := IntRange.natRange 31 }, .movTid dId 32)
              else if sr == "SR_TID.X" || sr == "SR_TID.Y" then some ({ range := IntRange.natRange 1023 }, .movTid dId 1024)
              else if sr == "SR_TID.Z" then some ({ range := IntRange.natRange 63 }, .movTid dId 64)
              else if sr.startsWith "SR_CTAID." then some ({ range := IntRange.u32Full, usesGrid := true }, .movParam dId 0 U32_MAX)
              else if sr.startsWith "SR_NTID." then some ({ range := ⟨1, 1024⟩ }, .movParam dId 1 1024)
              else none
            match mRes? with
            | some (mRes, irIns) => { st.withIr (ir1.push irIns) with env := st.env.insert dst mRes }
            | none => { st.withIr (killSassIr st.acc.ir dst) with env := st.env.erase dst }
          else if (b == "MOV" || b == "UMOV" || b == "LDC" || b == "LDCU" || b == "ULDC" || b == "MOV32I" || b == "UMOV32I") &&
              offP + 1 < ins.operands.size then
            if fastHasSub op ".64" then
              let env1 := st.env.erase dst
              let ir1 := killSassIr st.acc.ir dst
              let (env2, ir2) := match sassOvRegKeyNext dstRg with
                | some d2 => (env1.erase d2, killSassIr ir1 d2)
                | none => (env1, ir1)
              { st.withIr ir2 with env := env2 }
            else match evalSassOperand st.env ins.operands[offP + 1]! with
            | some m =>
                let (sId, ir1) := matSassIrOp st.acc.ir ins.operands[offP + 1]!
                let (dId, ir2) := ir1.intern dst
                { st.withIr (ir2.push (.movReg dId sId)) with env := st.env.insert dst m }
            | none => { st.withIr (killSassIr st.acc.ir dst) with env := st.env.erase dst }
          else if (b == "LOP3" || b == "ULOP3") && offP + 4 < ins.operands.size then
            let m0? := evalSassOperand st.env ins.operands[offP + 1]!
            let m1? := evalSassOperand st.env ins.operands[offP + 2]!
            let m2? := evalSassOperand st.env ins.operands[offP + 3]!
            let lut? := parseSassInt ins.operands[offP + 4]!
            let applyAnd (ma? mb? : Option OvMeta) : Option OvMeta :=
              match ma?, mb? with
              | some ma, some mb =>
                  if mb.isConst && mb.range.lo ≥ 0 then
                    some { range := IntRange.andMaskNonneg ma.range mb.range.lo.toNat, paramNames := ma.paramNames, usesGrid := ma.usesGrid }
                  else if ma.isConst && ma.range.lo ≥ 0 then
                    some { range := IntRange.andMaskNonneg mb.range ma.range.lo.toNat, paramNames := mb.paramNames, usesGrid := mb.usesGrid }
                  else none
              | _, _ => none
            let res? := match lut? with
              | some 0xc0 => applyAnd m0? m1?
              | some 0xa0 => applyAnd m0? m2?
              | some 0x88 => applyAnd m1? m2?
              | some 0xf0 => m0?
              | some 0xcc => m1?
              | some 0xaa => m2?
              | _ => none
            match res? with
            | some m => { st with env := st.env.insert dst m }
            | none => { st with env := st.env.erase dst }
          else if (b == "SHF" || b == "USHF" || b == "SHL" || b == "SHR") && offP + 2 < ins.operands.size then
            stepSassShift st ins offP dst
          else if (b == "IMAD" || b == "UIMAD") && offP + 3 < ins.operands.size then
            stepSassImad st ins offP dstRg dst
          else if (b == "LEA" || b == "ULEA") && offP + 2 < ins.operands.size then
            stepSassLea st ins offP dst
          else if (b == "IADD3" || b == "UIADD3") && offP + 2 < ins.operands.size then
            stepSassIadd3 st ins offP dst
          else
            { st.withIr (killSassIr st.acc.ir dst) with env := st.env.erase dst }

private def isSassBranchOrCfOp (b : String) : Bool :=
  b == "BRA" || b == "BRX" || b == "JMP" || b == "JMX" || b == "CALL" ||
  b == "RET" || b == "EXIT" || b == "BREAK" || b == "BSSY" || b == "BSYNC" ||
  b == "WARPSYNC"

private def isSassIndirectCfOp (b : String) : Bool :=
  b == "BRX" || b == "JMX" || b == "CALL"

/-- Resolve a SASS branch target token: either a hex/decimal PC (`0x1a0`) from
    `cuobjdump` or a symbolic label (`.L_x_12` / `` `(.L_x_12) ``) from `nvdisasm`. -/
private def resolveSassOvTarget? (labelToPc : Std.HashMap String Nat) (rawTok : String) : Option Nat := Id.run do
  if let some k := parseSassInt (trimStr rawTok) then
    return if k ≥ 0 then some k.toNat else none
  let s0 := trimStr rawTok
  let n := s0.utf8ByteSize
  let mut lo := 0
  let mut hi := n
  while lo < hi && (fastByteAt s0 lo == 96 || fastByteAt s0 lo == 40) do
    lo := lo + 1
  while hi > lo && fastByteAt s0 (hi - 1) == 41 do
    hi := hi - 1
  if hi ≤ lo then return none
  return labelToPc.get? (fastSlice s0 lo hi)

private def computeSassCfKills (instrs : Array SassInstr) (labelToPc : Std.HashMap String Nat) :
    Std.HashSet Nat × Std.HashSet String × Bool := Id.run do
  let mut pcToIdx : Std.HashMap Nat Nat := {}
  for idx in [0:instrs.size] do
    pcToIdx := pcToIdx.insert instrs[idx]!.pc idx
  let mut targets : Std.HashSet Nat := {}
  let mut firstCfIdx : Nat := instrs.size
  let mut hasUnresolvedCf := false
  for idx in [0:instrs.size] do
    let ins := instrs[idx]!
    if isSassBranchOrCfOp ins.baseOp then
      if idx < firstCfIdx then firstCfIdx := idx
      if isSassIndirectCfOp ins.baseOp then
        hasUnresolvedCf := true
      else if ins.baseOp == "BRA" || ins.baseOp == "JMP" then
        let mut resolved := false
        for tok in ins.operands do
          if let some tpc := resolveSassOvTarget? labelToPc tok then
            if let some tidx := pcToIdx[tpc]? then
              targets := targets.insert tidx
              if tidx < firstCfIdx then firstCfIdx := tidx
              resolved := true
        if !resolved then hasUnresolvedCf := true
  let mut defsSet : Std.HashSet String := {}
  for idx in [firstCfIdx:instrs.size] do
    let (written, _) := sassInstrWrittenRegs instrs[idx]!
    for r in written do
      defsSet := defsSet.insert r
  return (targets, defsSet, hasUnresolvedCf)

private def killSassRegs (st : SassOvState) (regs : Array String) : SassOvState :=
  let env' := regs.foldl (fun e r => e.erase r) st.env
  let ir' := regs.foldl (fun b r => killSassIr b r) st.acc.ir
  { st.withIr ir' with env := env' }

private def killSassRegSet (st : SassOvState) (killSet : Std.HashSet String) : SassOvState := Id.run do
  if killSet.isEmpty || st.env.isEmpty then return st
  let mut toKill : Array String := #[]
  for (r, _) in st.env.toList do
    if killSet.contains r then toKill := toKill.push r
  return killSassRegs st toKill

/-- Analyze parsed NVIDIA SASS instructions for address-sink 32-bit integer offset overflow
    and provable shift-amount UB, returning structured `OvAuditResult`. -/
def auditSassAddressOverflowFull (instrs : Array SassInstr)
    (labelToPc : Std.HashMap String Nat := {}) : OvAuditResult := Id.run do
  let sinkPcs := computeSassAddressSinkPcs instrs
  let (branchTargets, cfKillSet, hasUnresolvedCf) := computeSassCfKills instrs labelToPc
  let mut st : SassOvState := {}
  for idx in [0:instrs.size] do
    if branchTargets.contains idx then
      st := killSassRegSet st cfKillSet
    let ins := instrs[idx]!
    let deadG := match ins.guard with | some (true, _, 7) => true | _ => false
    if !deadG then
      if ins.guard.isSome then
        -- Predicated SASS writes are conditional; kill destination registers.
        let (written, _) := sassInstrWrittenRegs ins
        if !written.isEmpty then
          st := killSassRegs st written
      else if sinkPcs[idx]! then
        st := stepSassOvInst st ins
      else
        let (written, _) := sassInstrWrittenRegs ins
        if !written.isEmpty then
          st := killSassRegs st written
      if isSassIndirectCfOp ins.baseOp ||
         (ins.guard.isNone && (ins.baseOp == "BRA" || ins.baseOp == "JMP" || ins.baseOp == "RET" || ins.baseOp == "EXIT")) then
        st := killSassRegSet st cfKillSet
  let irFinal := if hasUnresolvedCf then { st.acc.ir with truncated := true } else st.acc.ir
  let (finalIr, certStatus) := irFinal.finalizeWithStatus
  let bounds := if finalIr.isEmpty then #[] else st.acc.verifiedBounds
  return {
    findings := st.acc.findings,
    verifiedBounds := bounds,
    verifiedAddrIr := finalIr,
    addrIrCertStatus := certStatus
  }

def auditSassAddressOverflowWithBounds (instrs : Array SassInstr) :
    Array IsaOverflowFinding × Array VerifiedAddressBound :=
  let r := auditSassAddressOverflowFull instrs
  (r.findings, r.verifiedBounds)

def auditSassAddressOverflow (instrs : Array SassInstr) : Array IsaOverflowFinding :=
  (auditSassAddressOverflowWithBounds instrs).1

end TileCert.Isa
