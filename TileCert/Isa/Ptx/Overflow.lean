/-
  TileCert/Isa/Ptx/Overflow.lean
  ==============================
  Phase 1 Address-Sink 32-Bit Integer Overflow, Shift-UB & Address Div-by-Zero
  analysis for compiled NVPTX kernels, backed by the formally verified
  `TileCert.Hardware.IntRangeModel` abstract domain.

  Anti-noise discipline:
  - Strictly backward-slices from memory/TMA/TMEM address sinks (`ld`/`st`/
    `atom`/`red` global/shared/local, `cp.async.bulk.tensor`, `tcgen05.ld`/`st`).
  - Ignores non-address arithmetic (hashes, PRNGs, XOR swizzles, payload math).
  - Never flags bare 1D `blockIdx.x * blockDim.x + threadIdx.x` unless `--assume`
    bounds concretely exceed `2^31 - 1` (or `2^32 - 1` for unsigned).
  - Respects dominating zero-guards (`setp.eq`/`ne`/`gt`/`ge` against `0`) and
    bitmask clamping (`and.b32` with mask `< 2^31`).
-/

import Std.Data.HashMap
import Std.Data.HashSet
import TileCert.Hardware.IntRangeModel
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
      -- Coordinates / TMEM address registers
      for part in (t.replace "{" "").replace "}" "" |>.splitOn "," do
        let r := stripPtxReg part
        if isPtxRegName r then regs := regs.push r
  -- For `st.global [addr], val`, `parsePtxInst` puts `[addr]` in `dst`!
  if let some d := inst.dst then
    let td := trimS d
    if td.startsWith "[" then
      let (base, _) := parseAddrBracket td
      if isPtxRegName base then regs := regs.push base
  return regs

/-- Compute the boolean mask of instruction PCs transitively feeding at least one
    memory, TMA, or TMEM address sink (strict backward def-use reachability). -/
def computeAddressSinkPcs (insts : Array RawPtxInst) : Array Bool := Id.run do
  let n := insts.size
  let mut sinkPcs : Array Bool := Array.replicate n false
  let mut sinkRegs : Std.HashSet String := {}
  -- Pass 1: seed address registers from every sink instruction.
  for i in [0:n] do
    let inst := insts[i]!
    if !inst.isLabel && isPtxAddressSinkOp inst.opcode then
      sinkPcs := sinkPcs.set! i true
      for r in extractMemRegs inst do
        sinkRegs := sinkRegs.insert r
  -- Pass 2: backward def-use closure (2 passes handle loop-carried back-edges cleanly).
  for _ in [0:2] do
    let mut i := n
    while i > 0 do
      i := i - 1
      let inst := insts[i]!
      if !inst.isLabel then
        if let some d := inst.dst then
          let dr := stripPtxReg d
          if isPtxRegName dr && sinkRegs.contains dr then
            sinkPcs := sinkPcs.set! i true
            for s in inst.srcs do
              let sr := stripPtxReg s
              if isPtxRegName sr then
                sinkRegs := sinkRegs.insert sr
  return sinkPcs

/-- Per-register taint metadata tracking whether a 32-bit value originated from
    a potentially-overflowing 32-bit multiply/shift over runtime dimensions. -/
private structure RegOverflowMeta where
  range       : IntRange
  paramNames  : List String := []   -- runtime ld.param names contributing to this reg
  usesGrid    : Bool := false       -- depends on %ctaid.{x,y,z}
  mul32Depth  : Nat := 0            -- number of 32-bit mul.lo/mad.lo/shl.b32 ops in chain
  mulByParam  : Bool := false       -- a 32-bit mul/mad multiplied by a runtime ld.param
  mulByConst  : Nat := 1            -- largest constant factor in a 32-bit mul/shl
  srcPc       : Nat := 0            -- PC of the 32-bit mul/mad/shl that introduced wrap risk
  srcOp       : String := ""
  deriving Repr

private def mergeParamNames (a b : List String) : List String :=
  b.foldl (fun acc x => if acc.contains x then acc else acc ++ [x]) a

private def lookupConstAssume (constArgs : List (String × Nat)) (name : String) : Option Nat :=
  (constArgs.find? (fun kv => kv.1 == name || name.endsWith ("_" ++ kv.1))).map Prod.snd

private def evalRegOrLit (env : Std.HashMap String RegOverflowMeta)
    (constArgs : List (String × Nat)) (ntidX ntidY : Nat) (tok : String) : Option RegOverflowMeta :=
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

private def isConstMeta (m : RegOverflowMeta) : Bool :=
  m.range.lo == m.range.hi && m.paramNames.isEmpty && !m.usesGrid

private def opBitWidth (op : String) : Nat :=
  if hasSub op ".64" || hasSub op ".s64" || hasSub op ".u64" || hasSub op ".b64" then 64
  else if hasSub op ".16" || hasSub op ".s16" || hasSub op ".u16" || hasSub op ".b16" then 16
  else 32

private def isUnsignedOp (op : String) : Bool :=
  hasSub op ".u32" || hasSub op ".u64" || hasSub op ".u16"

/-- Analyze a parsed NVPTX kernel for address-sink 32-bit integer offset overflow,
    provable shift-amount UB, and unguarded address-calculation division by zero,
    returning `(findings, verifiedBounds)` for `--emit-cert`. -/
def auditPtxAddressOverflowWithBounds (k : ParsedPtxKernel) (constArgs : List (String × Nat) := []) :
    Array IsaOverflowFinding × Array VerifiedAddressBound := Id.run do
  let insts := k.insts
  let n := insts.size
  let sinkPcs := computeAddressSinkPcs insts
  let ntidX := k.ntidX?.getD 1024
  let ntidY := k.ntidY?.getD 64

  let mut env : Std.HashMap String RegOverflowMeta := {}
  let mut nonzeroRegs : Std.HashSet String := {}
  let mut predNonzero : Std.HashMap String (String × Bool) := {} -- pred -> (reg, trueIfPosGuardMeansNonZero)
  let mut findings : Array IsaOverflowFinding := #[]
  let mut verifiedBounds : Array VerifiedAddressBound := #[]
  let mut seenKeys : Std.HashSet (Nat × Nat) := {}

  let record (pc : Nat) (op : String) (kind : OverflowFindingKind) (proved : Bool)
      (detail : String) (sf : Option String) (sl : Option Nat)
      (fArr : Array IsaOverflowFinding) (sk : Std.HashSet (Nat × Nat)) :
      Array IsaOverflowFinding × Std.HashSet (Nat × Nat) :=
    let ktag := match kind with | .int32OffsetOverflow => 0 | .shiftUb => 1 | .divByZero => 2
    if sk.contains (pc, ktag) then (fArr, sk)
    else (fArr.push { pc, opcode := op, kind, proved, detail, sourceFile := sf, sourceLine := sl }, sk.insert (pc, ktag))

  for pc in [0:n] do
    let inst := insts[pc]!
    if inst.isLabel then continue
    let op := inst.opcode

    -- Track `setp.{eq,ne,gt,ge,lt,le}.* %p, %r, 0` for zero-guard awareness.
    if op.startsWith "setp." && inst.srcs.size ≥ 2 then
      if let some dstP := inst.dst then
        let pName := stripPtxReg dstP
        let s0 := stripPtxReg inst.srcs[0]!
        let s1 := stripPtxReg inst.srcs[1]!
        let isZeroLit (x : String) := parseIntConst? x == some 0
        if isPtxRegName s0 && isZeroLit s1 then
          if op.startsWith "setp.ne." || op.startsWith "setp.gt." then
            predNonzero := predNonzero.insert pName (s0, true)
          else if op.startsWith "setp.eq." || op.startsWith "setp.le." then
            predNonzero := predNonzero.insert pName (s0, false)
        else if isPtxRegName s1 && isZeroLit s0 then
          if op.startsWith "setp.ne." || op.startsWith "setp.lt." then
            predNonzero := predNonzero.insert pName (s1, true)
          else if op.startsWith "setp.eq." || op.startsWith "setp.ge." then
            predNonzero := predNonzero.insert pName (s1, false)
      continue

    -- Helper to parse `inst.pred` (`"@%p1"`, `"@!%p1"`, `"%p1"`, `"!%p1"`) into `(predName, isNeg)`.
    let parsePredTok (g : String) : String × Bool :=
      let s := trimS g
      let s := if s.startsWith "@" then trimS (s.drop 1).toString else s
      let isNeg := s.startsWith "!"
      let s := if isNeg then trimS (s.drop 1).toString else s
      (stripPtxReg s, isNeg)

    -- Track early-exit zero guards (`@%p bra EXIT` where `p` means `r == 0` -> after branch `r != 0`).
    if op.startsWith "bra" then
      if let some g := inst.pred then
        let (pName, isNeg) := parsePredTok g
        if let some (reg, posMeansNz) := predNonzero.get? pName then
          -- If branch is taken when reg == 0, fall-through guarantees reg != 0.
          let branchTakenMeansZero := if isNeg then posMeansNz else !posMeansNz
          if branchTakenMeansZero then
            nonzeroRegs := nonzeroRegs.insert reg
      continue

    if !sinkPcs[pc]! then continue
    let some rawDst := inst.dst | continue
    let dst := stripPtxReg rawDst
    if !isPtxRegName dst then continue

    -- Check predicated zero-guard on this instruction itself (`@%p div ...` where p => reg != 0).
    let instGuardedNz (r : String) : Bool :=
      if nonzeroRegs.contains r then true
      else match inst.pred with
      | none => false
      | some g =>
          let (pName, isNeg) := parsePredTok g
          match predNonzero.get? pName with
          | some (gr, posMeansNz) => gr == r && (if isNeg then !posMeansNz else posMeansNz)
          | none => false

    -- 1. `ld.param.{u32,s32,b32,u64,s64,b64}`: seed parameter symbol or `--assume` constant.
    if op.startsWith "ld.param." && inst.srcs.size ≥ 1 then
      let pname := stripPtxReg inst.srcs[0]!
      let w := opBitWidth op
      match lookupConstAssume constArgs pname with
      | some v =>
          env := env.insert dst { range := IntRange.const (v : Int) }
          if v != 0 then nonzeroRegs := nonzeroRegs.insert dst
      | none =>
          let rng :=
            if w == 64 then (if isUnsignedOp op then IntRange.u64Full else IntRange.s64Full)
            else if isUnsignedOp op then IntRange.u32Full
            else IntRange.s32Full
          env := env.insert dst { range := rng, paramNames := [pname] }
      continue

    -- 2. `mov.* %d, %s`
    if op.startsWith "mov." && inst.srcs.size ≥ 1 then
      if let some m := evalRegOrLit env constArgs ntidX ntidY inst.srcs[0]! then
        env := env.insert dst m
      continue

    -- 3. `and.b32` / `and.b64` with constant mask -> tightens range & clears 32-bit wrap risk.
    if op.startsWith "and." && inst.srcs.size ≥ 2 then
      let m0? := evalRegOrLit env constArgs ntidX ntidY inst.srcs[0]!
      let m1? := evalRegOrLit env constArgs ntidX ntidY inst.srcs[1]!
      match m0?, m1? with
      | some m0, some m1 =>
          if isConstMeta m1 && m1.range.lo ≥ 0 then
            let mask := m1.range.lo.toNat
            let rng := IntRange.andMaskNonneg m0.range mask
            env := env.insert dst { range := rng, paramNames := m0.paramNames, usesGrid := m0.usesGrid }
          else if isConstMeta m0 && m0.range.lo ≥ 0 then
            let mask := m0.range.lo.toNat
            let rng := IntRange.andMaskNonneg m1.range mask
            env := env.insert dst { range := rng, paramNames := m1.paramNames, usesGrid := m1.usesGrid }
          else
            env := env.erase dst
      | _, _ => pure ()
      continue

    -- 4. `shl.*` / `shr.*`: check shift-amount UB (`shift < 0 ∨ shift ≥ width`) via `IntRangeModel`.
    if (op.startsWith "shl." || op.startsWith "shr.") && inst.srcs.size ≥ 2 then
      let w := opBitWidth op
      let m0? := evalRegOrLit env constArgs ntidX ntidY inst.srcs[0]!
      let m1? := evalRegOrLit env constArgs ntidX ntidY inst.srcs[1]!
      if let some shM := m1? then
        if shM.range.provablyShiftUb w then
          let detail := s!"provable shift UB on {w}-bit `{op}`: shift amount in [{shM.range.lo}, {shM.range.hi}] is outside [0, {w - 1}]"
          let (f', sk') := record pc op .shiftUb true detail inst.sourceFile inst.sourceLine findings seenKeys
          findings := f'; seenKeys := sk'
        else
          if shM.range.shiftSafe w then
            verifiedBounds := verifiedBounds.push { pc, opcode := op, kind := .shiftSafe w, lo := shM.range.lo, hi := shM.range.hi }
          if op.startsWith "shl." && isConstMeta shM && shM.range.lo ≥ 0 && shM.range.lo < w then
            let kSh := shM.range.lo.toNat
            if let some baseM := m0? then
              let newRng := IntRange.shlConst baseM.range kSh
              let is32 := w == 32
              let newDepth := if is32 && kSh > 0 then baseM.mul32Depth + 1 else baseM.mul32Depth
              let newMulConst := if is32 then baseM.mulByConst * (2 ^ kSh) else baseM.mulByConst
              let srcPc := if baseM.srcPc != 0 then baseM.srcPc else pc
              let srcOp := if !baseM.srcOp.isEmpty then baseM.srcOp else op
              env := env.insert dst {
                range := newRng, paramNames := baseM.paramNames, usesGrid := baseM.usesGrid,
                mul32Depth := newDepth, mulByParam := baseM.mulByParam,
                mulByConst := newMulConst, srcPc := srcPc, srcOp := srcOp
              }
              -- Concrete provable overflow on 32-bit `shl.b32` with bounded inputs
              -- (only when magnitude exceeds BOTH s32 and u32, never small signed offsets like [-508, 12])
              if is32 && baseM.paramNames.isEmpty && !baseM.usesGrid && !newRng.fitsS32 && !newRng.fitsU32 then
                let detail := s!"provable 32-bit shift overflow in `{op}`: exact range [{newRng.lo}, {newRng.hi}] exceeds 32-bit range"
                let (f', sk') := record pc op .int32OffsetOverflow true detail inst.sourceFile inst.sourceLine findings seenKeys
                findings := f'; seenKeys := sk'
          else if op.startsWith "shr." && isConstMeta shM && shM.range.lo ≥ 0 && shM.range.lo < w then
            let kSh := shM.range.lo.toNat
            if let some baseM := m0? then
              env := env.insert dst {
                range := IntRange.shrNatConst baseM.range kSh,
                paramNames := baseM.paramNames, usesGrid := baseM.usesGrid
              }
      continue

    -- 5. `div.*` / `rem.*`: check unguarded divisor zero (`mayBeZero`) via `IntRangeModel`.
    if (op.startsWith "div." || op.startsWith "rem.") && inst.srcs.size ≥ 2 then
      let divTok := stripPtxReg inst.srcs[1]!
      let m0? := evalRegOrLit env constArgs ntidX ntidY inst.srcs[0]!
      let m1? := evalRegOrLit env constArgs ntidX ntidY inst.srcs[1]!
      if let some dM := m1? then
        if dM.range.lo == 0 && dM.range.hi == 0 then
          let detail := s!"provable division by zero in address-sink `{op}` (divisor is identically 0)"
          let (f', sk') := record pc op .divByZero true detail inst.sourceFile inst.sourceLine findings seenKeys
          findings := f'; seenKeys := sk'
        else if !dM.range.mayBeZero then
          verifiedBounds := verifiedBounds.push { pc, opcode := op, kind := .nonZero, lo := dM.range.lo, hi := dM.range.hi }
        else if dM.range.mayBeZero && !(isPtxRegName divTok && instGuardedNz divTok) then
          -- Anti-FP rule: only warn on computed expressions whose bounded interval contains 0
          -- (e.g., `tid.x`, `n - k`, `x & mask`), never bare `ld.param` kernel dimensions unless `--assume p=0`.
          if dM.paramNames.isEmpty && !dM.usesGrid && dM.range.lo ≤ 0 && dM.range.hi ≥ 0 && dM.range.hi ≤ 1024 then
            let detail := s!"unguarded address-sink `{op}`: divisor `{divTok}` range [{dM.range.lo}, {dM.range.hi}] includes 0 without dominating zero-guard"
            let (f', sk') := record pc op .divByZero false detail inst.sourceFile inst.sourceLine findings seenKeys
            findings := f'; seenKeys := sk'
        -- Propagate modulo upper bound for positive constant divisors (`rem.u32 %r, %x, C`).
        if op.startsWith "rem." && isConstMeta dM && dM.range.lo > 0 then
          if let some aM := m0? then
            env := env.insert dst {
              range := IntRange.modConstNonneg aM.range dM.range.lo.toNat,
              paramNames := aM.paramNames, usesGrid := aM.usesGrid
            }
      continue

    -- 6. `add.*` / `sub.*`
    if (op.startsWith "add." || op.startsWith "sub.") && inst.srcs.size ≥ 2 then
      let m0? := evalRegOrLit env constArgs ntidX ntidY inst.srcs[0]!
      let m1? := evalRegOrLit env constArgs ntidX ntidY inst.srcs[1]!
      match m0?, m1? with
      | some m0, some m1 =>
          let rng := if op.startsWith "add." then IntRange.add m0.range m1.range else IntRange.sub m0.range m1.range
          let carry := if m0.mul32Depth ≥ m1.mul32Depth then m0 else m1
          env := env.insert dst {
            range := rng,
            paramNames := mergeParamNames m0.paramNames m1.paramNames,
            usesGrid := m0.usesGrid || m1.usesGrid,
            mul32Depth := max m0.mul32Depth m1.mul32Depth,
            mulByParam := m0.mulByParam || m1.mulByParam,
            mulByConst := max m0.mulByConst m1.mulByConst,
            srcPc := carry.srcPc, srcOp := carry.srcOp
          }
      | _, _ => pure ()
      continue

    -- 7. `mul.wide.{s32,u32}` / `mad.wide.{s32,u32}`: safe 64-bit widening!
    if (op.startsWith "mul.wide." || op.startsWith "mad.wide.") && inst.srcs.size ≥ 2 then
      let m0? := evalRegOrLit env constArgs ntidX ntidY inst.srcs[0]!
      let m1? := evalRegOrLit env constArgs ntidX ntidY inst.srcs[1]!
      let m2? := if inst.srcs.size ≥ 3 then evalRegOrLit env constArgs ntidX ntidY inst.srcs[2]! else none
      -- Check if an INPUT to `mul.wide` ALREADY suffered a 32-bit mul-by-param wrap!
      for mIn? in [m0?, m1?] do
        if let some mIn := mIn? then
          let isU := isUnsignedOp op
          let concreteOverflow :=
            mIn.mul32Depth > 0 && mIn.paramNames.isEmpty && !mIn.usesGrid &&
            (if isU then U32_MAX < mIn.range.hi else (mIn.range.lo < S32_MIN || S32_MAX < mIn.range.hi))
          let paramProductRisk :=
            mIn.mulByParam && (mIn.mul32Depth ≥ 2 || mIn.usesGrid || mIn.paramNames.length ≥ 2) &&
            (if isU then !mIn.range.fitsU32 else !mIn.range.fitsS32)
          if concreteOverflow then
            let detail := s!"provable 32-bit offset overflow feeding `{op}`: exact range [{mIn.range.lo}, {mIn.range.hi}] wraps {if isU then "u32" else "s32"} before widening (origin pc={mIn.srcPc} `{mIn.srcOp}`)"
            let (f', sk') := record pc op .int32OffsetOverflow true detail inst.sourceFile inst.sourceLine findings seenKeys
            findings := f'; seenKeys := sk'
          else if paramProductRisk then
            let syms := (if mIn.usesGrid then ["ctaid"] else []) ++ mIn.paramNames
            let exprDesc := String.intercalate " * " syms
            let lim := if isU then "2^32" else "2^31"
            let detail := s!"32-bit `{mIn.srcOp}` (pc={mIn.srcPc}) widens via `{op}`: wraps {if isU then "u32" else "s32"} when ({exprDesc}) >= {lim}; widen to int64_t before multiplying"
            let (f', sk') := record pc op .int32OffsetOverflow false detail inst.sourceFile inst.sourceLine findings seenKeys
            findings := f'; seenKeys := sk'
      match m0?, m1? with
      | some m0, some m1 =>
          let prod := IntRange.mul m0.range m1.range
          let rng := match m2? with | some m2 => IntRange.add prod m2.range | none => prod
          env := env.insert dst {
            range := rng,
            paramNames := mergeParamNames m0.paramNames m1.paramNames,
            usesGrid := m0.usesGrid || m1.usesGrid
          }
      | _, _ => pure ()
      continue

    -- 8. `mul.lo.{s32,u32}` / `mad.lo.{s32,u32}`: 32-bit narrowing multiply/mad!
    if (op.startsWith "mul.lo." || op.startsWith "mad.lo.") && inst.srcs.size ≥ 2 then
      let w := opBitWidth op
      let m0? := evalRegOrLit env constArgs ntidX ntidY inst.srcs[0]!
      let m1? := evalRegOrLit env constArgs ntidX ntidY inst.srcs[1]!
      let m2? := if inst.srcs.size ≥ 3 then evalRegOrLit env constArgs ntidX ntidY inst.srcs[2]! else none
      match m0?, m1? with
      | some m0, some m1 =>
          let prod := IntRange.mul m0.range m1.range
          let rng := match m2? with | some m2 => IntRange.add prod m2.range | none => prod
          let params :=
            let p01 := mergeParamNames m0.paramNames m1.paramNames
            match m2? with | some m2 => mergeParamNames p01 m2.paramNames | none => p01
          let grid := m0.usesGrid || m1.usesGrid || (match m2? with | some m2 => m2.usesGrid | none => false)
          let is32 := w == 32
          let mulP :=
            if !is32 then false
            else m0.mulByParam || m1.mulByParam ||
                 ((!m0.paramNames.isEmpty && !isConstMeta m1) || (!m1.paramNames.isEmpty && !isConstMeta m0))
          let depth :=
            if !is32 then 0
            else max m0.mul32Depth m1.mul32Depth + 1
          let cFac :=
            if isConstMeta m0 && m0.range.lo ≥ 0 then m0.range.lo.toNat
            else if isConstMeta m1 && m1.range.lo ≥ 0 then m1.range.lo.toNat
            else 1
          env := env.insert dst {
            range := rng, paramNames := params, usesGrid := grid,
            mul32Depth := depth, mulByParam := mulP,
            mulByConst := max (max m0.mulByConst m1.mulByConst) cFac,
            srcPc := pc, srcOp := op
          }
      | _, _ => pure ()
      continue

    -- 9. `cvt.{s64.s32, u64.u32, u64.s32, s64.u32}`: widening 32-bit offset into 64-bit pointer!
    if (op.startsWith "cvt.s64.s32" || op.startsWith "cvt.u64.u32" ||
        op.startsWith "cvt.u64.s32" || op.startsWith "cvt.s64.u32") && inst.srcs.size ≥ 1 then
      if let some mIn := evalRegOrLit env constArgs ntidX ntidY inst.srcs[0]! then
        let isU := op.endsWith ".u32"
        let fits := if isU then mIn.range.fitsU32 else mIn.range.fitsS32
        if fits && mIn.paramNames.isEmpty && !mIn.usesGrid then
          verifiedBounds := verifiedBounds.push {
            pc, opcode := op, kind := if isU then .fitsU32 else .fitsS32,
            lo := mIn.range.lo, hi := mIn.range.hi
          }
        if !fits && mIn.mul32Depth > 0 then
          let concreteOverflow :=
            mIn.paramNames.isEmpty && !mIn.usesGrid &&
            (if isU then U32_MAX < mIn.range.hi else (mIn.range.lo < S32_MIN || S32_MAX < mIn.range.hi))
          -- Anti-FP filter: require either concrete provable overflow OR a 32-bit multiply by a runtime
          -- param (e.g. `batch * stride` or `ctaid * param` or chained 32-bit muls), NOT bare `ctaid * ntid + tid`.
          let paramProductRisk :=
            mIn.mulByParam && (mIn.mul32Depth ≥ 2 || mIn.usesGrid || mIn.paramNames.length ≥ 2)
          if concreteOverflow then
            let detail := s!"provable 32-bit offset overflow widened by `{op}`: exact range [{mIn.range.lo}, {mIn.range.hi}] wraps {if isU then "u32" else "s32"} (origin pc={mIn.srcPc} `{mIn.srcOp}`)"
            let (f', sk') := record pc op .int32OffsetOverflow true detail inst.sourceFile inst.sourceLine findings seenKeys
            findings := f'; seenKeys := sk'
          else if paramProductRisk then
            let syms := (if mIn.usesGrid then ["ctaid"] else []) ++ mIn.paramNames
            let exprDesc := String.intercalate " * " syms
            let lim := if isU then "2^32" else "2^31"
            let detail := s!"32-bit `{mIn.srcOp}` (pc={mIn.srcPc}) widened by `{op}`: wraps {if isU then "u32" else "s32"} when ({exprDesc}) >= {lim}; widen to int64_t before multiplying"
            let (f', sk') := record pc op .int32OffsetOverflow false detail inst.sourceFile inst.sourceLine findings seenKeys
            findings := f'; seenKeys := sk'
        env := env.insert dst { range := mIn.range, paramNames := mIn.paramNames, usesGrid := mIn.usesGrid }
      continue

  return (findings, verifiedBounds)

def auditPtxAddressOverflow (k : ParsedPtxKernel) (constArgs : List (String × Nat) := []) :
    Array IsaOverflowFinding :=
  (auditPtxAddressOverflowWithBounds k constArgs).1

end TileCert.Isa
