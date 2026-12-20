/-
  TileCert/Isa/Amd/Emit.lean — JSON serialization and standalone proof-carrying
  Lean 4 certificate emission for AMDGPU CDNA3/CDNA4 audits.
-/
import TileCert.Isa.NumericLint
import TileCert.Isa.Amd.Audit

namespace TileCert.Isa

open TileCert.Hardware

/-! ### 6. JSON Serializer for Native CLI Output -/

private def amdSiteKindStr (s : AmdSiteResult) : String :=
  match s.kind with
  | .atomic => "atomic"
  | .store  => "store"
  | .load   => if s.isStore then "store" else "load"

private def amdSiteToJson (s : AmdSiteResult) : String :=
  "{" ++ String.intercalate "," [
    s!"\"pc\":{s.pc}",
    s!"\"opcode\":{jsonStr s.opcode}",
    s!"\"width\":{jsonStr (amdWidthStr s.width)}",
    s!"\"is_store\":{s.isStore}",
    s!"\"kind\":{jsonStr (amdSiteKindStr s)}",
    s!"\"access_bytes\":{s.accessBytes}",
    s!"\"offset\":{s.offset}",
    s!"\"max_way\":{s.maxWay}",
    s!"\"excess_wavefronts\":{s.excessWavefronts}",
    s!"\"bank_conflict_free\":{s.bankConflictFree}",
    s!"\"aligned\":{s.aligned}",
    s!"\"active_mask\":{s.activeMask}",
    s!"\"active_lanes\":{s.activeLanes}",
    s!"\"in_loop\":{s.inLoop}",
    "\"lean_verified\":true",
    s!"\"source_file\":{jsonOptStr s.sourceFile}",
    s!"\"source_line\":{jsonOptNat s.sourceLine}",
    s!"\"loop_depth\":{s.loopDepth}",
    s!"\"impact_tier\":{jsonStr s.impactTier}",
    s!"\"priority_score\":{s.priorityScore}",
    s!"\"bounds_ok\":{s.boundsOk}",
    s!"\"bounds_violation_max_end\":{jsonOptNat s.boundsViolationMaxEnd}",
    s!"\"uninit_read\":{s.uninitRead}",
    s!"\"is_direct_lds\":{s.isDirectLds}",
    s!"\"is_transpose\":{s.isTranspose}",
    s!"\"write_collision\":{s.writeCollision}",
    s!"\"iv_strides\":{jsonNatList s.ivStrides}",
    s!"\"stage_mod\":{jsonOptNat s.stageMod}"
  ] ++ "}"

private def amdGlobalSiteToJson (g : AmdGlobalSiteResult) : String :=
  "{" ++ String.intercalate "," [
    s!"\"pc\":{g.pc}",
    s!"\"opcode\":{jsonStr g.opcode}",
    s!"\"access_bytes\":{g.accessBytes}",
    s!"\"distinct_cache_lines_64\":{g.distinctCacheLines64}",
    s!"\"ideal_cache_lines_64\":{g.idealCacheLines64}",
    s!"\"coalesced\":{g.coalesced}"
  ] ++ "}"

private def amdParamSiteToJson (p : AmdParamSiteResult) : String :=
  let kindStr := match p.kind with | .load => "load" | .store => "store" | .atomic => "atomic"
  jsonParamSite p.pc p.opcode kindStr
    [ s!"\"width\":{jsonStr (amdWidthStr p.width)}",
      s!"\"is_store\":{p.isStore}",
      s!"\"offset\":{p.offset}" ]
    p.activeMask p.activeLanes p.inLoop p.paramName p.param2Name
    p.modulus p.alignStep p.periodicityProved p.proofMethod p.verdict.toStr p.precondition
    p.goodResidues p.badResidues p.worstWay p.worstWitness p.sourceFile p.sourceLine

private def amdLoopWarToJson (lw : LoopWarFinding) : String :=
  "{" ++ String.intercalate "," [
    s!"\"hdr_pc\":{lw.hdrPc}",
    s!"\"read_pc\":{lw.readPc}",
    s!"\"write_pc\":{lw.writePc}",
    s!"\"base_sym\":{jsonStr lw.baseSym}",
    s!"\"read_loc\":{jsonStr lw.readLoc}",
    s!"\"write_loc\":{jsonStr lw.writeLoc}",
    s!"\"read_op\":{jsonStr lw.readOp}",
    s!"\"write_op\":{jsonStr lw.writeOp}",
    s!"\"overlap_lo\":{lw.overlapLo}",
    s!"\"overlap_hi\":{lw.overlapHi}",
    "\"lean_verified\":true"
  ] ++ "}"

def amdKernelResultToJson (k : AmdKernelResult) : String :=
  let sitesJson := "[" ++ String.intercalate "," (k.sites.toList.map amdSiteToJson) ++ "]"
  let gsitesJson := "[" ++ String.intercalate "," (k.globalSites.toList.map amdGlobalSiteToJson) ++ "]"
  let psitesJson := "[" ++ String.intercalate "," (k.parametricSites.toList.map amdParamSiteToJson) ++ "]"
  let overflowJson := "[" ++ String.intercalate "," (k.overflowFindings.toList.map jsonOverflowFinding) ++ "]"
  let loopWarJson := "[" ++ String.intercalate "," (k.loopWarFindings.toList.map amdLoopWarToJson) ++ "]"
  let errsJson := jsonStrList k.errors.toList
  let warnsJson := jsonStrList k.warnings.toList
  let assumesJson := jsonStrList k.assumptions.toList
  let resolvedTotal := k.ldsSitesSliced + k.parametricSites.size
  let covJson := ({
    sitesTotal := k.ldsSitesTotal,
    sitesModeled := min k.ldsSitesTotal resolvedTotal,
    sitesUnresolved := k.ldsSitesTotal - min k.ldsSitesTotal resolvedTotal,
    unmodeledOps := k.unmodeledLdsOps,
    addrIrCertStatus := k.addrIrCertStatus,
    barrierCertStatus := "none"
  } : CertCoverage).toJson
  let boundaryJson := jsonVerificationBoundary
    ["cdna3_cdna4_lds_bank_conflicts", "alignment", "bounds", "exec_mask_pruning", "parametric_periodicity", "int_range_address_overflow_shift_ub", "loop_war_races"]
    ["hot_loop_scratch_spills", "global_devectorization", "numeric_slowpath", "accidental_fp64", "hot_int_div", "fp16_devectorization", "parametric_int32_offset_overflow"]
  "{" ++ String.intercalate "," [
    s!"\"name\":{jsonStr k.name}",
    s!"\"arch\":{jsonStr (amdArchStr k.arch)}",
    s!"\"ok\":{k.errors.isEmpty}",
    s!"\"smem_sites_total\":{k.ldsSitesTotal}",
    s!"\"resolved_sites\":{resolvedTotal}",
    s!"\"conflicts\":{k.ldsSitesConf}",
    s!"\"hot_conflicts\":{k.ldsSitesHotConf}",
    s!"\"hot_spills\":{k.scratchHotOps}",
    s!"\"global_devec_bursts\":{k.globalDevecBursts}",
    s!"\"hot_numeric_slowpaths\":{k.hotNumericSlowpaths}",
    s!"\"hot_accidental_fp64\":{k.hotAccidentalFp64}",
    s!"\"hot_int_div\":{k.hotIntDivOps}",
    s!"\"hot_fp16_scalar_ops\":{k.hotFp16ScalarOps}",
    s!"\"verification_boundary\":{boundaryJson}",
    s!"\"cert_coverage\":{covJson}",
    s!"\"isa_lines\":{k.isaLines}",
    s!"\"static_lds_bytes\":{k.staticLdsBytes}",
    s!"\"private_scratch_bytes\":{k.scratchBytes}",
    s!"\"vgpr_count\":{k.vgprCount}",
    s!"\"sgpr_count\":{k.sgprCount}",
    s!"\"ds_read_ops\":{k.dsReadOps}",
    s!"\"ds_write_ops\":{k.dsWriteOps}",
    s!"\"ds_atomic_ops\":{k.dsAtomicOps}",
    s!"\"ds_transpose_ops\":{k.dsTransposeOps}",
    s!"\"unmodeled_lds_ops\":{k.unmodeledLdsOps}",
    s!"\"global_mem_ops\":{k.globalMemOps}",
    s!"\"buffer_lds_ops\":{k.bufferLdsOps}",
    s!"\"mfma_ops\":{k.mfmaOps}",
    s!"\"scratch_ops\":{k.scratchOps}",
    s!"\"scratch_load_ops\":{k.scratchLoadOps}",
    s!"\"scratch_store_ops\":{k.scratchStoreOps}",
    s!"\"scratch_hot_ops\":{k.scratchHotOps}",
    s!"\"lds_sites_total\":{k.ldsSitesTotal}",
    s!"\"lds_sites_sliced\":{k.ldsSitesSliced}",
    s!"\"lds_sites_verified_bcf\":{k.ldsSitesBcf}",
    s!"\"lds_sites_bank_conflicts\":{k.ldsSitesConf}",
    s!"\"lds_sites_hot_loop_conflicts\":{k.ldsSitesHotConf}",
    s!"\"lds_sites_misaligned\":{k.ldsSitesMisaligned}",
    s!"\"masked_sites\":{k.maskedSites}",
    s!"\"lds_bounds_violations\":{k.ldsBoundsViolations}",
    s!"\"lds_uninit_reads\":{k.ldsUninitReads}",
    s!"\"direct_lds_sites_total\":{k.directLdsSitesTotal}",
    s!"\"direct_lds_sites_sliced\":{k.directLdsSitesSliced}",
    s!"\"assumptions\":{assumesJson}",
    s!"\"lds_site_reports\":{sitesJson}",
    s!"\"parametric_sites\":{psitesJson}",
    s!"\"global_site_reports\":{gsitesJson}",
    s!"\"overflow_findings\":{overflowJson}",
    s!"\"loop_war_findings\":{loopWarJson}",
    s!"\"errors\":{errsJson}",
    s!"\"warnings\":{warnsJson}"
  ] ++ "}"

def auditAmdResultsToJson (ks : Array AmdKernelResult) : String :=
  "{\"verifier\":\"tilecert-lean\",\"isa\":\"amdgpu\",\"kernels\":[" ++
    String.intercalate "," (ks.toList.map amdKernelResultToJson) ++ "]}"

/-! ### 7. Proof-Carrying Standalone Lean 4 Certificate Emitter (`--emit-cert`) -/

private abbrev sanitizeAmdIdent (s : String) : String := sanitizeIdent s

private def amdArchLeanCtor : AmdGpuArch → String
  | .cdna3 => ".cdna3" | .cdna4 => ".cdna4"

private def amdArchFullCtor : AmdGpuArch → String
  | .cdna3 => "AmdGpuArch.cdna3" | .cdna4 => "AmdGpuArch.cdna4"

@[inline] private def amdWidthLeanCtor (w : AmdLdsWidth) : String := fmtCertWidth w

abbrev fmtAmdUserAssumeBinders := fmtUserAssumeBinders

private def extractFirstCycleAligned (reqCycle : Nat) :
    List (String × Nat) → Option ((String × Nat) × List (String × Nat))
  | [] => none
  | (nm, al) :: rest =>
      if al > 0 && al % reqCycle == 0 then
        some ((nm, al), rest)
      else
        match extractFirstCycleAligned reqCycle rest with
        | some (hit, rem) => some (hit, (nm, al) :: rem)
        | none => none

/-- Emit a standalone, independently kernel-checkable Lean 4 certificate file proving both:
    1. String-free `AmdCertInstr` AST soundness (`AmdCertAstSound` via `amd_ast_cert_theorem`), and
    2. Per-site `MaskedAmdLdsConflictFree` / `MaskedAmdDualLdsConflictFree` theorems
       (carrying explicit hypotheses for all user `--assume` preconditions). -/
def emitAmdLeanCert (ks : Array AmdKernelResult) (maxCertSites : Nat := 32) : String := Id.run do
  let hasBvCert := ks.any fun k =>
    k.parametricSites.any fun ps =>
      ps.affineColBase?.isNone && ps.verdict == .alwaysBcf && ps.kind != .atomic &&
      ps.bvCertExpr?.isSome &&
      (match k.arch, ps.width with
        | .cdna3, .b8 | .cdna3, .b16 | .cdna3, .b32 => true
        | .cdna4, .b8 | .cdna4, .b16 | .cdna4, .b32 | .cdna4, .b64 => true
        | _, _ => false)
  let hasOverflowBounds := ks.any fun k => !k.verifiedAddressBounds.isEmpty
  let hasAddrIr := ks.any fun k => !k.verifiedAddrIr.isEmpty
  let hasLoopWar := ks.any fun k => !k.loopWarFindings.isEmpty
  let mut lines : Array String := #[
    "import TileCert.Hardware.AmdLdsModel",
    "import TileCert.Hardware.Parametric",
    "import TileCert.Isa.Soundness"
  ]
  if hasOverflowBounds then
    lines := lines.push "import TileCert.Hardware.IntRangeModel"
  if hasAddrIr then
    lines := lines.push "import TileCert.Isa.OverflowSoundness"
  if hasLoopWar then
    lines := lines.push "import TileCert.Isa.BarrierSoundness"
  if hasBvCert then
    lines := lines.push "import Std.Tactic.BVDecide"
  lines := lines ++ #[
    "",
    "/-!",
    "  Auto-generated TileCert Proof-Carrying AMDGPU Audit Certificate",
    "  Independently kernel-checkable via `lake env lean <this_file.lean>`.",
    "  Zero `sorry`, zero `native_decide`.",
    "-/",
    "",
    "open TileCert.Hardware TileCert.Isa",
    "set_option maxRecDepth 16384",
    "",
    "namespace TileCert.Cert.AmdGpu",
    ""
  ]
  let mut emitted := 0
  let mut kIdx := 0
  for k in ks do
    let kTag := sanitizeAmdIdent k.name
    let archCtor := amdArchLeanCtor k.arch
    let archFull := amdArchFullCtor k.arch
    let allAssumeBinders := fmtAmdUserAssumeBinders k.constAssumptions k.alignedAssumptions
    let shiftedAligned? := extractFirstCycleAligned k.arch.bankCycleBytes k.alignedAssumptions
    -- Emit string-free AST soundness certificate (`amd_ast_cert_theorem`) when eligible
    if k.certAstEligible && k.certAstHasBcfSite && !k.certAstOps.isEmpty && k.certAstOps.size ≤ 40 then
      let astDefName := s!"k{kIdx}_{kTag}_ast"
      let astThmName := s!"k{kIdx}_{kTag}_ast_sound"
      lines := lines.push s!"/-- String-free AMDGPU AST certificate for `{k.name}` ({k.certAstOps.size} instructions). -/"
      lines := lines.push s!"def {astDefName} : List AmdCertInstr :="
      for idx in [0:k.certAstOps.size] do
        let pfx := if idx == 0 then "  [ " else "  , "
        let sfx := if idx + 1 == k.certAstOps.size then " ]" else ""
        lines := lines.push s!"{pfx}{k.certAstOps[idx]!}{sfx}"
      lines := lines.push ""
      lines := lines.push s!"theorem {astThmName} :"
      lines := lines.push s!"    AmdCertAstSound {archCtor} (AmdCertAbsState.init 8) {astDefName} :="
      lines := lines.push s!"  amd_ast_cert_theorem {archCtor} (AmdCertAbsState.init 8) {astDefName}"
      lines := lines.push "    (by decide) (by decide) (by decide)"
      lines := lines.push ""
    for s in k.sites do
      if emitted ≥ maxCertSites then break
      if !s.bankConflictFree || s.sampleAddrs.size != 64 then continue
      let kindCtor := match s.kind with
        | .atomic => ".atomic"
        | .store  => ".store"
        | .load   => if s.isStore then ".store" else ".load"
      let wCtor := amdWidthLeanCtor s.width
      let arrStr := String.intercalate ", " (s.sampleAddrs.toList.map toString)
      if s.sampleAddrs1.size == 64 then
        let arrStr1 := String.intercalate ", " (s.sampleAddrs1.toList.map toString)
        let off1Val := s.offset1.getD 0
        let thmName := s!"k{kIdx}_{kTag}_pc{s.pc}_off{s.offset}_{off1Val}_dual_bcf"
        lines := lines.push s!"/-- Verified dual-offset AMDGPU `{s.opcode}` at pc={s.pc} (offsets={s.offset}/{off1Val}, active_lanes={s.activeLanes}). -/"
        lines := lines.push s!"theorem {thmName}{allAssumeBinders} :"
        lines := lines.push s!"    MaskedAmdDualLdsConflictFree {archCtor} {kindCtor} {wCtor} {s.activeMask} (fun l => #[{arrStr}][l.val]!) (fun l => #[{arrStr1}][l.val]!) :="
        lines := lines.push s!"  (fastMaskedAmdDualLdsStats_bcf_iff {archCtor} {kindCtor} {wCtor} {s.activeMask} _ _).mp (by decide)"
        lines := lines.push ""
      else
        let thmName := s!"k{kIdx}_{kTag}_pc{s.pc}_off{s.offset}_bcf"
        let siteKind : AccessKind := match s.kind with
          | .atomic => .atomic
          | .store  => .store
          | .load   => if s.isStore then .store else .load
        let multiIvOk : Bool :=
          if s.ivStrides.length ≥ 3 && s.stageMod.isNone && !s.hasAlignedBase then
            let prod := s.ivStrides.foldl (fun acc st => min 65 (acc * amdPeriod256 st)) 1
            if prod ≤ 64 then
              let baseFn : Fin 64 → Nat := fun l => s.sampleAddrs[l.val]!
              checkAmdAffineList256 k.arch siteKind s.width s.activeMask baseFn s.ivStrides
            else false
          else false
        if multiIvOk then
          let stridesStr := fmtCertNatList s.ivStrides
          lines := lines.push s!"/-- Verified universal N-loop AMDGPU `{s.opcode}` at pc={s.pc} (offset={s.offset}, active_lanes={s.activeLanes}, strides={stridesStr}). -/"
          lines := lines.push s!"theorem {thmName}{allAssumeBinders} :"
          lines := lines.push s!"    ∀ ks : List Nat,"
          lines := lines.push s!"      MaskedAmdLdsConflictFree {archCtor} {kindCtor} {wCtor} {s.activeMask}"
          lines := lines.push s!"        (fun l => (#[{arrStr}] : Array Nat)[l.val]! + affineDot ks {stridesStr}) :="
          lines := lines.push s!"  maskedAmdLdsConflictFree_affineList_of_check {archCtor} {kindCtor} {wCtor} {s.activeMask}"
          lines := lines.push s!"    {stridesStr} (fun l => (#[{arrStr}] : Array Nat)[l.val]!) (by decide)"
          lines := lines.push ""
        else match (if s.hasAlignedBase then shiftedAligned? else none) with
        | some ((alNm, alBytes), remAligned) =>
            let (otherBinders, alId) := Id.run do
              let mut used : Std.HashSet String := {}
              let mut out := ""
              for (nm, v) in k.constAssumptions do
                let (id, u') := freshAssumeId used nm; used := u'
                out := out ++ s!" (assume_{id} : Nat) (_h_assume_{id} : assume_{id} = {v})"
              for (nm, al) in remAligned do
                let (id, u') := freshAssumeId used nm; used := u'
                out := out ++ s!" (assume_{id} : Nat) (_h_assume_{id} : assume_{id} % {al} = 0)"
              let (aid, _) := freshAssumeId used alNm
              return (out, aid)
            lines := lines.push s!"/-- Verified AMDGPU `{s.opcode}` at pc={s.pc} (offset={s.offset}, active_lanes={s.activeLanes}, explicit aligned-base hypothesis `{sanitizeCommentStr alNm}%{alBytes}=0`). -/"
            lines := lines.push s!"theorem {thmName}{otherBinders} (assume_{alId} : Nat) (h_assume_{alId} : assume_{alId} % {alBytes} = 0) :"
            lines := lines.push s!"    MaskedAmdLdsConflictFree {archCtor} {kindCtor} {wCtor} {s.activeMask} (fun l => (#[{arrStr}] : Array Nat)[l.val]! + assume_{alId}) := by"
            lines := lines.push s!"  have hmul : assume_{alId} = {archFull}.bankCycleBytes * (assume_{alId} / {archFull}.bankCycleBytes) := by"
            lines := lines.push "    dsimp [AmdGpuArch.bankCycleBytes, AmdGpuArch.numBanks]; omega"
            lines := lines.push s!"  have hfun : (fun l : Fin 64 => (#[{arrStr}] : Array Nat)[l.val]! + assume_{alId}) ="
            lines := lines.push s!"      (fun l : Fin 64 => (#[{arrStr}] : Array Nat)[l.val]! + {archFull}.bankCycleBytes * (assume_{alId} / {archFull}.bankCycleBytes)) := by"
            lines := lines.push s!"    funext l; exact congrArg ((#[{arrStr}] : Array Nat)[l.val]! + ·) hmul"
            lines := lines.push "  rw [hfun, maskedAmdLdsConflictFree_add_const_mul_cycle]"
            lines := lines.push s!"  exact (fastMaskedAmdLdsStats_bcf_iff {archCtor} {kindCtor} {wCtor} {s.activeMask} _).mp (by decide)"
            lines := lines.push ""
        | none =>
            lines := lines.push s!"/-- Verified AMDGPU `{s.opcode}` at pc={s.pc} (offset={s.offset}, active_lanes={s.activeLanes}). -/"
            lines := lines.push s!"theorem {thmName}{allAssumeBinders} :"
            lines := lines.push s!"    MaskedAmdLdsConflictFree {archCtor} {kindCtor} {wCtor} {s.activeMask} (fun l => #[{arrStr}][l.val]!) :="
            lines := lines.push s!"  (fastMaskedAmdLdsStats_bcf_iff {archCtor} {kindCtor} {wCtor} {s.activeMask} _).mp (by decide)"
            lines := lines.push ""
      emitted := emitted + 1
    let mut paramEmitted := 0
    for ps in k.parametricSites do
      if paramEmitted ≥ maxCertSites then break
      let pTag := sanitizeAmdIdent ps.paramName
      let pVar := s!"p_{pTag}"
      let pDoc := sanitizeCommentStr ps.paramName
      let preDoc := sanitizeCommentStr ps.precondition
      let thmName := s!"k{kIdx}_{kTag}_pc{ps.pc}_param_{pTag}_bcf"
      let kindCtor := match ps.kind with | .atomic => ".atomic" | .store => ".store" | .load => ".load"
      let wCtor := amdWidthLeanCtor ps.width
      match ps.affineColBase? with
      | some (base, sc) =>
          if sc > 0 && ps.periodicityProved && ps.activeMask == fullWaveMask64 && ps.kind != .atomic then
            match k.arch, ps.width with
            | .cdna3, .b32 =>
                lines := lines.push s!"/-- Universally verified AMDGPU CDNA3 parameter `{pDoc}` (`{preDoc}`) for `{ps.opcode}` at pc={ps.pc}. -/"
                lines := lines.push s!"theorem {thmName} ({pVar} : Nat) (hpre : ({pVar} * {sc}) % 8 = 4) :"
                lines := lines.push s!"    AmdLdsConflictFree .cdna3 .b32 (fun l : Fin 64 => {base} + l.val * ({pVar} * {sc})) :="
                lines := lines.push s!"  amd_cdna3_col_stride_b32_bcf {base} ({pVar} * {sc}) hpre"
                lines := lines.push ""
                paramEmitted := paramEmitted + 1
            | .cdna3, .b64 =>
                lines := lines.push s!"/-- Universally verified AMDGPU CDNA3 parameter `{pDoc}` (`{preDoc}`) for `{ps.opcode}` at pc={ps.pc}. -/"
                lines := lines.push s!"theorem {thmName} ({pVar} : Nat) (hpre : ({pVar} * {sc}) % 16 = 8) :"
                lines := lines.push s!"    AmdLdsConflictFree .cdna3 .b64 (fun l : Fin 64 => {base} + l.val * ({pVar} * {sc})) :="
                lines := lines.push s!"  amd_cdna3_col_stride_b64_bcf {base} ({pVar} * {sc}) hpre"
                lines := lines.push ""
                paramEmitted := paramEmitted + 1
            | .cdna3, .b128 =>
                lines := lines.push s!"/-- Universally verified AMDGPU CDNA3 parameter `{pDoc}` (`{preDoc}`) for `{ps.opcode}` at pc={ps.pc}. -/"
                lines := lines.push s!"theorem {thmName} ({pVar} : Nat) (hpre : ({pVar} * {sc}) % 32 = 16) :"
                lines := lines.push s!"    AmdLdsConflictFree .cdna3 .b128 (fun l : Fin 64 => {base} + l.val * ({pVar} * {sc})) :="
                lines := lines.push s!"  amd_cdna3_col_stride_b128_bcf {base} ({pVar} * {sc}) hpre"
                lines := lines.push ""
                paramEmitted := paramEmitted + 1
            | .cdna4, .b32 =>
                lines := lines.push s!"/-- Universally verified AMDGPU CDNA4 parameter `{pDoc}` (`{preDoc}`) for `{ps.opcode}` at pc={ps.pc}. -/"
                lines := lines.push s!"theorem {thmName} ({pVar} : Nat) (hpre : ({pVar} * {sc}) % 8 = 4) :"
                lines := lines.push s!"    AmdLdsConflictFree .cdna4 .b32 (fun l : Fin 64 => {base} + l.val * ({pVar} * {sc})) :="
                lines := lines.push s!"  amd_cdna4_col_stride_b32_bcf {base} ({pVar} * {sc}) hpre"
                lines := lines.push ""
                paramEmitted := paramEmitted + 1
            | .cdna4, .b64 =>
                lines := lines.push s!"/-- Universally verified AMDGPU CDNA4 parameter `{pDoc}` (`{preDoc}`) for `{ps.opcode}` at pc={ps.pc}. -/"
                lines := lines.push s!"theorem {thmName} ({pVar} : Nat) (hpre : ({pVar} * {sc}) % 16 = 8) :"
                lines := lines.push s!"    AmdLdsConflictFree .cdna4 .b64 (fun l : Fin 64 => {base} + l.val * ({pVar} * {sc})) :="
                lines := lines.push s!"  amd_cdna4_col_stride_b64_bcf {base} ({pVar} * {sc}) hpre"
                lines := lines.push ""
                paramEmitted := paramEmitted + 1
            | .cdna4, .b128 =>
                lines := lines.push s!"/-- Universally verified AMDGPU CDNA4 parameter `{pDoc}` (`{preDoc}`) for `{ps.opcode}` at pc={ps.pc}. -/"
                lines := lines.push s!"theorem {thmName} ({pVar} : Nat) (hpre : ({pVar} * {sc}) % 32 = 16) :"
                lines := lines.push s!"    AmdLdsConflictFree .cdna4 .b128 (fun l : Fin 64 => {base} + l.val * ({pVar} * {sc})) :="
                lines := lines.push s!"  amd_cdna4_col_stride_b128_bcf {base} ({pVar} * {sc}) hpre"
                lines := lines.push ""
                paramEmitted := paramEmitted + 1
            | _, _ => pure ()
      | none =>
          let emittedBv : Bool :=
            if ps.verdict == .alwaysBcf && ps.kind != .atomic && ps.bvCertExpr?.isSome then
              match k.arch, ps.width with
              | .cdna3, .b8 | .cdna3, .b16 | .cdna3, .b32 => true
              | .cdna4, .b8 | .cdna4, .b16 | .cdna4, .b32 | .cdna4, .b64 => true
              | _, _ => false
            else false
          if emittedBv then
            let bvExpr := ps.bvCertExpr?.getD "0#32"
            let alignHyp (pVar : String) (st : Nat) : String :=
              if st > 1 && (st &&& (st - 1)) == 0 then
                s!" (halign_{pVar} : ({pVar} &&& {st - 1}#32) = 0#32)"
              else ""
            let binders := match ps.param2Name with
              | some _ => s!"(p1 p2 : BitVec 32){alignHyp "p1" ps.alignStep}{alignHyp "p2" ps.alignStep2}"
              | none => s!"(p : BitVec 32){alignHyp "p" ps.alignStep}"
            let bvFn := s!"(fun (l : BitVec 32) => {bvExpr})"
            lines := lines.push s!"/-- Exact 32-bit `bv_decide` certificate over all `2^32` values of `{pDoc}` (`{preDoc}`, method={ps.proofMethod}) for `{ps.opcode}` at pc={ps.pc}. -/"
            lines := lines.push s!"theorem {thmName}_bv32 {binders} :"
            lines := lines.push s!"    MaskedAmdLdsConflictFree {archCtor} {kindCtor} {wCtor} {ps.activeMask} (fun l => ({bvFn} (BitVec.ofNat 32 l.val)).toNat) := by"
            match k.arch, ps.width with
            | .cdna3, .b8 | .cdna3, .b16 | .cdna3, .b32 =>
                lines := lines.push s!"  apply maskedAmdLdsConflictFree_of_bv32_cdna3_w1 {kindCtor} (by decide) {wCtor} rfl rfl rfl rfl {ps.activeMask} {bvFn}"
                lines := lines.push "  intro i j hph hi hj"
                lines := lines.push "  bv_decide"
            | .cdna4, .b8 | .cdna4, .b16 | .cdna4, .b32 =>
                lines := lines.push s!"  apply maskedAmdLdsConflictFree_of_bv32_cdna4_w1 {kindCtor} (by decide) {wCtor} rfl rfl rfl rfl {ps.activeMask} {bvFn}"
                lines := lines.push "  intro i j hph hi hj"
                lines := lines.push "  bv_decide"
            | .cdna4, .b64 =>
                lines := lines.push s!"  apply maskedAmdLdsConflictFree_of_bv32_cdna4_b64 {kindCtor} (by decide) {ps.activeMask} {bvFn}"
                lines := lines.push "  intro i j wi wj hph hi hj"
                lines := lines.push "  bv_decide"
            | _, _ => pure ()
            lines := lines.push ""
            paramEmitted := paramEmitted + 1
          else
            match ps.sampleGoodAddrs? with
            | some (p0, addrs) =>
                if addrs.size == 64 then
                  let arrStr := String.intercalate ", " (addrs.toList.map toString)
                  lines := lines.push s!"/-- Verified AMDGPU parametric witness `{pDoc} = {p0}` (`{preDoc}`) for `{ps.opcode}` at pc={ps.pc}. -/"
                  lines := lines.push s!"theorem {thmName}_witness :"
                  lines := lines.push s!"    MaskedAmdLdsConflictFree {archCtor} {kindCtor} {wCtor} {ps.activeMask} (fun l => (#[{arrStr}] : Array Nat)[l.val]!) :="
                  lines := lines.push s!"  (fastMaskedAmdLdsStats_bcf_iff {archCtor} {kindCtor} {wCtor} {ps.activeMask} _).mp (by decide)"
                  lines := lines.push ""
                  paramEmitted := paramEmitted + 1
            | none => pure ()
    if !k.verifiedAddressBounds.isEmpty then
      lines := lines ++ emitVerifiedBoundsCertLines kIdx kTag "AMDGPU" k.verifiedAddressBounds maxCertSites
    if !k.verifiedAddrIr.isEmpty then
      lines := lines ++ emitAddrIrCertLines kIdx kTag "AMDGPU" k.verifiedAddrIr
    let mut lwIdx := 0
    for lw in k.loopWarFindings do
      if !checkLoopWarRaceFree 2 lw.witnessOps then
        let defNm := s!"k{kIdx}_{kTag}_loop_war_body_{lwIdx}"
        let thmNm := s!"k{kIdx}_{kTag}_loop_war_race_{lwIdx}"
        let body := String.intercalate ", " (lw.witnessOps.map fmtBarrierOp)
        lines := lines.push s!"/-- Extracted AMDGPU loop-carried LDS WAR race witness at loop hdr pc={lw.hdrPc} (`{sanitizeCommentStr lw.readOp}` vs `{sanitizeCommentStr lw.writeOp}`, `{sanitizeCommentStr lw.baseSym}` bytes [{lw.overlapLo}, {lw.overlapHi})). -/"
        lines := lines.push s!"def {defNm} : List BarrierOp := [ {body} ]"
        lines := lines.push ""
        lines := lines.push s!"theorem {thmNm} :"
        lines := lines.push s!"    ¬ TraceWarRaceFree 2 (unrollLoop {defNm} 2) :="
        lines := lines.push s!"  checkLoopWarRaceFree_false_implies_race 2 {defNm} (by decide)"
        lines := lines.push ""
        lwIdx := lwIdx + 1
    kIdx := kIdx + 1
  lines := lines.push "end TileCert.Cert.AmdGpu"
  return String.intercalate "\n" lines.toList ++ "\n"


end TileCert.Isa
