/-
  TileCert/Cli/Sarif.lean
  =======================
  Shared SARIF 2.1.0 emitter and overflow/warning rule-mapping helpers used
  across PTX, AMDGPU, NVIDIA SASS, and Triton `.ttgir` CLI audit subcommands.
-/

import TileCert.Isa.Common

namespace TileCert.Cli

open TileCert.Isa

structure SarifFinding where
  ruleId  : String
  level   : String  -- "error" | "warning" | "note"
  message : String
  uri     : String
  line    : Nat := 1

/-- True iff a diagnostic string is already emitted via structured `overflowFindings`. -/
def isOverflowDiagMsg (msg : String) : Bool :=
  msg.startsWith "INT32-OFFSET-OVERFLOW" ||
  msg.startsWith "SHIFT-UB" ||
  msg.startsWith "DIV-BY-ZERO"

/-- Convert structured address-sink overflow findings into SARIF 2.1.0 entries. -/
def overflowFindingsToSarif (kernelPrefix? : Option String) (defaultUri : String)
    (hexPc : Bool) (lineOrigin : Bool) (ovs : Array IsaOverflowFinding) : List SarifFinding :=
  ovs.toList.map fun ov =>
    let fUri := ov.sourceFile.getD defaultUri
    let fLine := if lineOrigin then ov.sourceLine.getD ov.pc else ov.sourceLine.getD 1
    let lvl := if ov.proved then "error" else "warning"
    let locTag :=
      if lineOrigin then s!"line {ov.pc}"
      else if hexPc then s!"pc=0x{toHexStr ov.pc}"
      else s!"pc={ov.pc}"
    let pfx := match kernelPrefix? with | some k => s!"{k}: " | none => ""
    { ruleId := ov.kind.sarifRuleId,
      level := lvl,
      message := s!"{pfx}{ov.kind.tag} {locTag}: {ov.detail}",
      uri := fUri,
      line := fLine }

/-- Map a kernel-level error message to its typed SARIF rule ID, skipping messages
    already emitted with exact locations from `overflowFindings` or per-site reports. -/
def errorSarifRule? (e : String) (hasSiteReports : Bool := true) : Option String :=
  (classifyKernelError e hasSiteReports).sarifRuleId?

/-- Map a compiler/ISA warning string to `(sarifRuleId, sarifLevel)`. -/
def warningSarifRule? (w : String) (includeSassFallback : Bool := false) : Option (String × String) :=
  if w.startsWith "GLOBAL-DEVEC" then some ("tilecert/global-devectorization", "warning")
  else if w.startsWith "PATTERN-09" then some ("tilecert/hot-loop-spills", "warning")
  else if w.startsWith "NUMERIC-SLOWPATH" then some ("tilecert/numeric-slowpath", "warning")
  else if w.startsWith "ACCIDENTAL-FP64" then some ("tilecert/accidental-fp64", "warning")
  else if w.startsWith "HOT-INT-DIV" then some ("tilecert/hot-int-div", "warning")
  else if w.startsWith "FP16-DEVEC" then some ("tilecert/fp16-devectorization", "warning")
  else if includeSassFallback then some ("tilecert/sass-pattern", "note")
  else none

/-- Emit a complete SARIF 2.1.0 JSON report with all TileCert rule descriptors. -/
def emitSarifJson (version : String) (findings : List SarifFinding) : String :=
  let resultsJson := findings.map fun f =>
    "{\"ruleId\":\"" ++ jsonEscape f.ruleId ++
    "\",\"level\":\"" ++ jsonEscape f.level ++
    "\",\"message\":{\"text\":\"" ++ jsonEscape f.message ++
    "\"},\"locations\":[{\"physicalLocation\":{\"artifactLocation\":{\"uri\":\"" ++ jsonEscape f.uri ++
    "\"},\"region\":{\"startLine\":" ++ toString (max 1 f.line) ++ "}}}]}"
  "{\"$schema\":\"https://json.schemastore.org/sarif-2.1.0.json\",\"version\":\"2.1.0\",\"runs\":[{\"tool\":{\"driver\":{\"name\":\"TileCert\",\"version\":\"" ++ version ++ "\",\"informationUri\":\"https://github.com/djsaunde/tilecert\",\"rules\":[" ++
  "{\"id\":\"tilecert/bank-conflict\",\"shortDescription\":{\"text\":\"Shared-memory / LDS bank conflict\"}}," ++
  "{\"id\":\"tilecert/parametric-bank-conflict\",\"shortDescription\":{\"text\":\"Parametric shared-memory / LDS bank conflict across runtime parameter values\"}}," ++
  "{\"id\":\"tilecert/parametric-precondition\",\"shortDescription\":{\"text\":\"Conditional parametric shared-memory bank-conflict precondition\"}}," ++
  "{\"id\":\"tilecert/bounds-violation\",\"shortDescription\":{\"text\":\"Shared-memory / LDS out-of-bounds access\"}}," ++
  "{\"id\":\"tilecert/uninit-read\",\"shortDescription\":{\"text\":\"Read of uninitialized shared memory / LDS\"}}," ++
  "{\"id\":\"tilecert/alignment-trap\",\"shortDescription\":{\"text\":\"Misaligned shared-memory / LDS access\"}}," ++
  "{\"id\":\"tilecert/write-race\",\"shortDescription\":{\"text\":\"Concurrent write collision in shared memory / LDS\"}}," ++
  "{\"id\":\"tilecert/loop-war-race\",\"shortDescription\":{\"text\":\"Cross-warp shared-memory write-after-read race across a loop back-edge\"}}," ++
  "{\"id\":\"tilecert/tmem-error\",\"shortDescription\":{\"text\":\"Blackwell TMEM allocation, packing, or sync error\"}}," ++
  "{\"id\":\"tilecert/descriptor-error\",\"shortDescription\":{\"text\":\"Invalid 64-bit Hopper WGMMA or Blackwell UMMA matrix descriptor\"}}," ++
  "{\"id\":\"tilecert/invalid-swizzle\",\"shortDescription\":{\"text\":\"Invalid CuTe Swizzle parameter invariant\"}}," ++
  "{\"id\":\"tilecert/hot-loop-spills\",\"shortDescription\":{\"text\":\"Hot-loop local/scratch register spills (static ISA guardrail)\"}}," ++
  "{\"id\":\"tilecert/global-devectorization\",\"shortDescription\":{\"text\":\"Contiguous narrow global load/store burst (static ISA guardrail)\"}}," ++
  "{\"id\":\"tilecert/numeric-slowpath\",\"shortDescription\":{\"text\":\"Slow-path numeric instruction sequence (static ISA guardrail)\"}}," ++
  "{\"id\":\"tilecert/accidental-fp64\",\"shortDescription\":{\"text\":\"Accidental FP64 arithmetic in non-FP64 hot path (static ISA guardrail)\"}}," ++
  "{\"id\":\"tilecert/hot-int-div\",\"shortDescription\":{\"text\":\"Integer division or modulo inside a hot loop (static ISA guardrail)\"}}," ++
  "{\"id\":\"tilecert/fp16-devectorization\",\"shortDescription\":{\"text\":\"Scalarized FP16/BF16 arithmetic burst (static ISA guardrail)\"}}," ++
  "{\"id\":\"tilecert/int32-offset-overflow\",\"shortDescription\":{\"text\":\"32-bit integer address-offset overflow before 64-bit widening\"}}," ++
  "{\"id\":\"tilecert/shift-ub\",\"shortDescription\":{\"text\":\"Address-sink shift amount outside [0, width-1] (undefined behavior)\"}}," ++
  "{\"id\":\"tilecert/div-by-zero\",\"shortDescription\":{\"text\":\"Unguarded division or remainder by zero in address calculation\"}}," ++
  "{\"id\":\"tilecert/isa-legality\",\"shortDescription\":{\"text\":\"Target architecture ISA legality or hardware capacity violation\"}}," ++
  "{\"id\":\"tilecert/strict-coverage\",\"shortDescription\":{\"text\":\"Strict-mode verification coverage gap (unresolved or unmodeled site)\"}}," ++
  "{\"id\":\"tilecert/sass-pattern\",\"shortDescription\":{\"text\":\"SASS lowering or performance guardrail warning\"}}" ++
  "]}},\"results\":[" ++ String.intercalate "," resultsJson ++ "]}]}"

end TileCert.Cli
