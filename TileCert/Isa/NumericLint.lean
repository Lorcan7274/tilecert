/-
  TileCert/Isa/NumericLint.lean — Isolated static ISA numeric lowering guardrails
  (non-proved heuristic lints, cleanly separated from TileCert's proved memory/layout core).

  Provides shared classification, FP64-kernel-name allowlisting, and uniform warning/JSON
  formatting across SASS, AMDGPU, and PTX backends.
-/

namespace TileCert.Isa

/-- Heuristic summary counters for hot-loop numeric lowering guardrails. -/
structure NumericLintCounts where
  hotNumericSlowpaths : Nat := 0
  hotAccidentalFp64   : Nat := 0
  hotIntDivOps        : Nat := 0
  hotFp16ScalarOps    : Nat := 0
  deriving Repr, Inhabited, BEq

/-- True when a kernel symbol explicitly indicates intentional FP64 computation
    (e.g. `double`, `fp64`, `f64`, `dgemm`, `double*` (`Pd`/`PKd`), or C++ `<double>` (`IdE`)). -/
def isLegitFp64KernelName (name : String) : Bool :=
  let hasSub (s sub : String) : Bool := (s.splitOn sub).length > 1
  let lo := name.toLower
  hasSub lo "double" || hasSub lo "fp64" || hasSub lo "f64" ||
  hasSub lo "dgemm" || hasSub name "Pd" || hasSub name "PKd" ||
  hasSub name "IdE"

/-- Build uniform `[LINT]` warning strings from raw hot-loop instruction counts. -/
def finalizeNumericLint
    (isLegitFp64 : Bool)
    (slowpathLabel : String)
    (hotCalls hotF32ToF64 hotFp64Alu hotF64ToF32 : Nat)
    (intDivCnt : Nat) (intDivDetail : String)
    (hotFp16Scalar hotFp16Packed : Nat) (fp16Label : String) :
    NumericLintCounts × Array String := Id.run do
  let mut warns : Array String := #[]
  if hotCalls > 0 then
    warns := warns.push s!"NUMERIC-SLOWPATH (hot loop): {hotCalls}x {slowpathLabel} slowpath call(s) inside detected loop(s)"
  let accFp64 :=
    if !isLegitFp64 && hotF32ToF64 > 0 && hotFp64Alu > 0 && hotF64ToF32 > 0 then hotFp64Alu else 0
  if accFp64 > 0 then
    warns := warns.push s!"ACCIDENTAL-FP64 (hot loop): {accFp64}x FP64 ALU op(s) with F32->F64->F32 round-trip ({hotF32ToF64} widen, {hotF64ToF32} narrow); check for untyped double literals or double math calls"
  if intDivCnt > 0 then
    warns := warns.push s!"HOT-INT-DIV (hot loop): {intDivDetail} inside detected loop(s)"
  let fp16Devec :=
    if hotFp16Scalar ≥ 4 && hotFp16Packed == 0 then hotFp16Scalar else 0
  if fp16Devec > 0 then
    warns := warns.push s!"FP16-DEVEC (hot loop): {fp16Devec}x scalar {fp16Label}"
  return ({
    hotNumericSlowpaths := hotCalls,
    hotAccidentalFp64 := accFp64,
    hotIntDivOps := intDivCnt,
    hotFp16ScalarOps := fp16Devec
  }, warns)

/-- Format the four uniform top-level JSON fields for numeric guardrails. -/
def numericLintJsonFields (c : NumericLintCounts) : List String :=
  [ s!"\"hot_numeric_slowpaths\":{c.hotNumericSlowpaths}",
    s!"\"hot_accidental_fp64\":{c.hotAccidentalFp64}",
    s!"\"hot_int_div\":{c.hotIntDivOps}",
    s!"\"hot_fp16_scalar_ops\":{c.hotFp16ScalarOps}" ]

end TileCert.Isa
