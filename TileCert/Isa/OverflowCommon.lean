/-
  TileCert/Isa/OverflowCommon.lean
  ================================
  Shared address-sink integer overflow, shift-UB, and div-by-zero metadata,
  arithmetic combinators, widening-risk classification, and `AddrIrBuilder`
  recording shared across NVPTX, NVIDIA SASS, AMDGPU CDNA3/CDNA4, and
  Triton `.ttgir` frontends.

  Keeping widening classification, deduplication, and bound/IR recording in one
  module eliminates drift across the four ISA analyzers.
-/

import Std.Data.HashSet
import TileCert.Hardware.IntRangeModel
import TileCert.Isa.Common
import TileCert.Isa.OverflowSoundness

namespace TileCert.Isa

open TileCert.Hardware

/-- Canonical commutative operand pair key (for 64-bit `mul_lo` + `mul_hi` pairing). -/
def canonOvPair (a b : String) : String × String :=
  if a ≤ b then (a, b) else (b, a)

/-- Order-preserving deduplicated union of runtime parameter names. -/
def mergeUniqueParams (a b : List String) : List String :=
  b.foldl (fun acc x => if acc.contains x then acc else acc ++ [x]) a

/-- Shared abstract taint + interval metadata for a register or SSA value along
    an address-computation slice across PTX, SASS, AMDGPU, and TTGIR. -/
structure OvMeta where
  range         : IntRange
  paramNames    : List String := []
  usesGrid      : Bool := false
  mul32Depth    : Nat := 0
  mulByParam    : Bool := false
  isWideHi      : Bool := false
  hasOverapprox : Bool := false
  bitWidth      : Nat := 32
  srcPc         : Nat := 0
  srcOp         : String := ""
  deriving Repr

/-- True iff `m` is an exact compile-time constant independent of parameters and grid IDs. -/
@[inline] def OvMeta.isConst (m : OvMeta) : Bool :=
  m.range.lo == m.range.hi && m.paramNames.isEmpty && !m.usesGrid

/-- Combine two operand metadata records under addition or subtraction. -/
def OvMeta.combineAddSub (isSub : Bool) (m0 m1 : OvMeta) (bitWidth : Nat := 32) : OvMeta :=
  let rng := if isSub then IntRange.sub m0.range m1.range else IntRange.add m0.range m1.range
  let carry := if m0.mul32Depth ≥ m1.mul32Depth then m0 else m1
  { range := rng,
    paramNames := mergeUniqueParams m0.paramNames m1.paramNames,
    usesGrid := m0.usesGrid || m1.usesGrid,
    mul32Depth := max m0.mul32Depth m1.mul32Depth,
    mulByParam := m0.mulByParam || m1.mulByParam,
    hasOverapprox := m0.hasOverapprox || m1.hasOverapprox || (isSub && !m0.isConst && !m1.isConst),
    bitWidth := bitWidth,
    srcPc := carry.srcPc,
    srcOp := carry.srcOp }

/-- Combine operands under narrowing or widening multiply / multiply-add (`m0 * m1 + m2?`). -/
def OvMeta.combineMul (is32 alreadyHasHi : Bool) (pc : Nat) (op : String)
    (m0 m1 : OvMeta) (m2? : Option OvMeta := none) (bitWidth : Nat := 32) : OvMeta :=
  let isTrivial := (m0.isConst && m0.range.lo == 1) || (m1.isConst && m1.range.lo == 1)
  let prod := IntRange.mul m0.range m1.range
  let rng := match m2? with | some m2 => IntRange.add prod m2.range | none => prod
  let p01 := mergeUniqueParams m0.paramNames m1.paramNames
  let params := match m2? with | some m2 => mergeUniqueParams p01 m2.paramNames | none => p01
  let grid := m0.usesGrid || m1.usesGrid || (match m2? with | some m2 => m2.usesGrid | none => false)
  let overapprox :=
    m0.hasOverapprox || m1.hasOverapprox ||
    (match m2? with | some m2 => m2.hasOverapprox | none => false) ||
    (m0.range.lo < 0 && m0.range.hi > 0 && !m1.isConst) ||
    (m1.range.lo < 0 && m1.range.hi > 0 && !m0.isConst)
  let mulP :=
    if !is32 || alreadyHasHi then false
    else if isTrivial then
      m0.mulByParam || m1.mulByParam || (match m2? with | some m2 => m2.mulByParam | none => false)
    else
      m0.mulByParam || m1.mulByParam ||
      ((!m0.paramNames.isEmpty && !m1.isConst) || (!m1.paramNames.isEmpty && !m0.isConst))
  let depth :=
    if !is32 || alreadyHasHi then 0
    else if isTrivial then
      max (max m0.mul32Depth m1.mul32Depth) (match m2? with | some m2 => m2.mul32Depth | none => 0)
    else
      max m0.mul32Depth m1.mul32Depth + 1
  { range := rng,
    paramNames := params,
    usesGrid := grid,
    mul32Depth := depth,
    mulByParam := mulP,
    hasOverapprox := overapprox,
    bitWidth := bitWidth,
    srcPc := pc,
    srcOp := op }

/-- Per-ISA diagnostic formatting parameters for shared widening checks. -/
structure OvDiagCfg where
  gridLabel    : String := "ctaid"
  hexPc        : Bool := false
  lineOrigin   : Bool := false
  widenVerb    : String := "widened by"
  widenAdvice  : String := "widen to int64_t before multiplying"
  paramDisplay : String → String := id

private def fmtOvPc (cfg : OvDiagCfg) (pc : Nat) : String :=
  if cfg.lineOrigin then s!"line {pc}"
  else if cfg.hexPc then s!"pc=0x{toHexStr pc}"
  else s!"pc={pc}"

/-- Shared accumulator for overflow findings, verified address bounds, dedup keys, and `AddrIrBuilder`. -/
structure OvAccum where
  findings       : Array IsaOverflowFinding := #[]
  verifiedBounds : Array VerifiedAddressBound := #[]
  seenKeys       : Std.HashSet (Nat × Nat) := {}
  ir             : AddrIrBuilder := {}

def OvAccum.recordFinding (acc : OvAccum) (pc : Nat) (op : String)
    (kind : OverflowFindingKind) (proved : Bool) (detail : String)
    (sf : Option String := none) (sl : Option Nat := none) : OvAccum :=
  let ktag := match kind with | .int32OffsetOverflow => 0 | .shiftUb => 1 | .divByZero => 2
  if acc.seenKeys.contains (pc, ktag) then acc
  else
    { acc with
      findings := acc.findings.push { pc, opcode := op, kind, proved, detail, sourceFile := sf, sourceLine := sl },
      seenKeys := acc.seenKeys.insert (pc, ktag) }

def OvAccum.recordBound (acc : OvAccum) (pc : Nat) (op : String)
    (kind : VerifiedBoundKind) (lo hi : Int) : OvAccum :=
  { acc with verifiedBounds := acc.verifiedBounds.push { pc, opcode := op, kind, lo, hi } }

/-- Shared 32-to-64-bit widening safety & overflow-risk checker used by PTX, SASS, AMDGPU, and TTGIR. -/
def OvAccum.checkWidening (acc : OvAccum) (cfg : OvDiagCfg) (pc : Nat) (op : String)
    (isU : Bool) (mIn : OvMeta) (sf : Option String := none) (sl : Option Nat := none)
    (recordVerified : Bool := true) (irCheckSrcId? : Option Nat := none) : OvAccum :=
  let fits := if isU then mIn.range.fitsU32 else mIn.range.fitsS32
  let acc1 :=
    if recordVerified && fits && mIn.paramNames.isEmpty && !mIn.usesGrid then
      let accB := acc.recordBound pc op (if isU then .fitsU32 else .fitsS32) mIn.range.lo mIn.range.hi
      match irCheckSrcId? with
      | some sId => { accB with ir := accB.ir.push (if isU then .checkFitsU32 sId else .checkFitsS32 sId) }
      | none     => accB
    else acc
  if !fits then
    let concreteOverflow :=
      !mIn.hasOverapprox && mIn.paramNames.isEmpty && !mIn.usesGrid &&
      (if isU then U32_MAX < mIn.range.hi else (mIn.range.lo < S32_MIN || S32_MAX < mIn.range.hi))
    let paramProductRisk :=
      mIn.mul32Depth > 0 && mIn.mulByParam && (mIn.mul32Depth ≥ 2 || mIn.usesGrid || mIn.paramNames.length ≥ 2)
    if concreteOverflow then
      let originSfx := if mIn.srcOp.isEmpty then "" else s!" (origin {fmtOvPc cfg mIn.srcPc} `{mIn.srcOp}`)"
      let detail := s!"provable 32-bit offset overflow {cfg.widenVerb} `{op}`: exact range [{mIn.range.lo}, {mIn.range.hi}] wraps {if isU then "u32" else "s32"}{originSfx}"
      acc1.recordFinding pc op .int32OffsetOverflow true detail sf sl
    else if paramProductRisk then
      let syms := (if mIn.usesGrid then [cfg.gridLabel] else []) ++ mIn.paramNames.map cfg.paramDisplay
      let exprDesc := String.intercalate " * " syms
      let lim := if isU then "2^32" else "2^31"
      let detail := s!"32-bit `{mIn.srcOp}` ({fmtOvPc cfg mIn.srcPc}) {cfg.widenVerb} `{op}`: wraps {if isU then "u32" else "s32"} when ({exprDesc}) >= {lim}; {cfg.widenAdvice}"
      acc1.recordFinding pc op .int32OffsetOverflow false detail sf sl
    else acc1
  else acc1

/-- Structured output of an ISA address-sink overflow analysis, including certificate
    finalization status (`"certified"`, `"refused_truncated_or_cfg"`, `"refused_check_failed"`,
    or `"none"`) and unmodeled slice-op count for `--strict` coverage enforcement. -/
structure OvAuditResult where
  findings          : Array IsaOverflowFinding := #[]
  verifiedBounds    : Array VerifiedAddressBound := #[]
  verifiedAddrIr    : List AddrIrInstr := []
  addrIrCertStatus  : String := "none"
  unmodeledSliceOps : Nat := 0
  deriving Repr

end TileCert.Isa
