/-
  TileCert/Isa/Ptx/Emit.lean — JSON serialization and standalone proof-carrying
  Lean 4 certificate emission for NVPTX audits.
-/
import TileCert.Isa.NumericLint
import TileCert.Isa.Ptx.Audit

namespace TileCert.Isa

open TileCert.Hardware

/-! ### 7. JSON Serializer for Native CLI Output -/

private abbrev ptxJsonStr := jsonStr

private def accessKindStr : AccessKind → String
  | .load   => "load"
  | .store  => "store"
  | .atomic => "atomic"

private def ptxWidthStr : AccessWidth → String
  | .b8 => "b8" | .b16 => "b16" | .b32 => "b32" | .b64 => "b64"
  | .b128 => "b128" | .b256 => "b256"
  | .ldmatrix_x1 => "ldmatrix_x1" | .ldmatrix_x2 => "ldmatrix_x2" | .ldmatrix_x4 => "ldmatrix_x4"

private def ptxSiteToJson (s : PtxSiteResult) : String :=
  let fusedWJson := jsonOptStr (s.ptxasFusedWidth?.map ptxWidthStr)
  "{" ++ String.intercalate "," [
    s!"\"pc\":{s.pc}",
    s!"\"opcode\":{ptxJsonStr s.opcode}",
    s!"\"access_bytes\":{s.accessBytes}",
    s!"\"is_store\":{s.isStore}",
    s!"\"access_kind\":{ptxJsonStr (accessKindStr s.kind)}",
    s!"\"max_way\":{s.maxWay}",
    s!"\"excess_wavefronts\":{s.excessWavefronts}",
    s!"\"total_wavefronts\":{s.totalWavefronts}",
    s!"\"bank_conflict_free\":{s.bankConflictFree}",
    s!"\"ptxas_fused_width\":{fusedWJson}",
    s!"\"ptxas_fused_max_way\":{jsonOptNat s.ptxasFusedMaxWay?}",
    s!"\"active_mask\":{s.activeMask}",
    s!"\"active_lanes\":{s.activeLanes}",
    s!"\"in_loop\":{s.inLoop}",
    s!"\"has_loop_iv\":{s.hasLoopIv}",
    s!"\"source_file\":{jsonOptStr s.sourceFile}",
    s!"\"source_line\":{jsonOptNat s.sourceLine}",
    s!"\"loop_depth\":{s.loopDepth}",
    s!"\"impact_tier\":{ptxJsonStr s.impactTier}",
    s!"\"priority_score\":{s.priorityScore}",
    s!"\"bounds_ok\":{s.boundsOk}",
    s!"\"uninit_read\":{s.uninitRead}",
    s!"\"misaligned\":{s.misaligned}",
    s!"\"write_race\":{s.writeRace}",
    s!"\"iv_strides\":{jsonNatList s.ivStrides}",
    s!"\"stage_mod\":{jsonOptNat s.stageMod}",
    s!"\"has_unresolved_guard\":{s.hasUnresolvedGuard}",
    s!"\"compaction_triggered\":{s.compactionTriggered}",
    "\"evaluator\":\"tilecert_lean_native\"",
    "\"cert_replayed\":false"
  ] ++ "}"

private def ptxGlobalSiteToJson (g : PtxGlobalSiteResult) : String :=
  "{" ++ String.intercalate "," [
    s!"\"pc\":{g.pc}",
    s!"\"opcode\":{ptxJsonStr g.opcode}",
    s!"\"access_bytes\":{g.accessBytes}",
    s!"\"is_store\":{g.isStore}",
    s!"\"distinct_sectors_32b\":{g.distinctSectors32}",
    s!"\"ideal_sectors_32b\":{g.idealSectors32}",
    s!"\"coalesced\":{g.coalesced}",
    s!"\"in_loop\":{g.inLoop}",
    s!"\"source_file\":{jsonOptStr g.sourceFile}",
    s!"\"source_line\":{jsonOptNat g.sourceLine}"
  ] ++ "}"

private def ptxWgmmaDescToJson (w : PtxWgmmaDescResult) : String :=
  "{" ++ String.intercalate "," [
    s!"\"pc\":{w.pc}",
    s!"\"opcode\":{ptxJsonStr w.opcode}",
    s!"\"operand\":{ptxJsonStr w.operand}",
    s!"\"swizzle_mode\":{ptxJsonStr w.swizzleMode}",
    s!"\"lbo_bytes\":{jsonOptNat w.lboBytes}",
    s!"\"sbo_bytes\":{jsonOptNat w.sboBytes}",
    s!"\"base_offset\":{jsonOptNat w.baseOffset}",
    s!"\"start_addr_bytes\":{jsonOptNat w.startAddrBytes}",
    s!"\"ok\":{w.ok}",
    s!"\"errors\":{jsonStrList w.errors.toList}",
    s!"\"source_file\":{jsonOptStr w.sourceFile}",
    s!"\"source_line\":{jsonOptNat w.sourceLine}"
  ] ++ "}"

private def ptxUmmaDescToJson (u : PtxUmmaDescResult) : String :=
  "{" ++ String.intercalate "," [
    s!"\"pc\":{u.pc}",
    s!"\"opcode\":{ptxJsonStr u.opcode}",
    s!"\"operand\":{ptxJsonStr u.operand}",
    s!"\"swizzle_mode\":{ptxJsonStr u.swizzleMode}",
    s!"\"version\":{jsonOptNat u.version}",
    s!"\"lbo_bytes\":{jsonOptNat u.lboBytes}",
    s!"\"sbo_bytes\":{jsonOptNat u.sboBytes}",
    s!"\"base_offset\":{jsonOptNat u.baseOffset}",
    s!"\"start_addr_bytes\":{jsonOptNat u.startAddrBytes}",
    s!"\"ok\":{u.ok}",
    s!"\"errors\":{jsonStrList u.errors.toList}",
    s!"\"source_file\":{jsonOptStr u.sourceFile}",
    s!"\"source_line\":{jsonOptNat u.sourceLine}"
  ] ++ "}"

private def ptxParamSiteToJson (p : PtxParamSiteResult) : String :=
  jsonParamSite p.pc p.opcode (accessKindStr p.kind)
    [ s!"\"access_bytes\":{p.accessBytes}", s!"\"is_store\":{p.isStore}" ]
    p.activeMask p.activeLanes p.inLoop p.paramName p.param2Name
    p.modulus p.alignStep p.periodicityProved p.proofMethod p.verdict.toStr p.precondition
    p.goodResidues p.badResidues p.worstWay p.worstWitness p.sourceFile p.sourceLine

def ptxKernelResultToJson (k : PtxKernelResult) : String :=
  let sitesJson := "[" ++ String.intercalate "," (k.sites.toList.map ptxSiteToJson) ++ "]"
  let paramSitesJson := "[" ++ String.intercalate "," (k.parametricSites.toList.map ptxParamSiteToJson) ++ "]"
  let globalSitesJson := "[" ++ String.intercalate "," (k.globalSites.toList.map ptxGlobalSiteToJson) ++ "]"
  let wgmmaDescsJson := "[" ++ String.intercalate "," (k.wgmmaDescReports.toList.map ptxWgmmaDescToJson) ++ "]"
  let ummaDescsJson := "[" ++ String.intercalate "," (k.ummaDescReports.toList.map ptxUmmaDescToJson) ++ "]"
  let overflowJson := "[" ++ String.intercalate "," (k.overflowFindings.toList.map jsonOverflowFinding) ++ "]"
  let loopWarJson := "[" ++ String.intercalate "," (k.loopWarFindings.toList.map jsonLoopWarFinding) ++ "]"
  let resolvedTotal := k.smemSitesSliced + k.parametricSites.size
  let covJson := ({
    sitesTotal := k.smemSitesTotal,
    sitesModeled := min k.smemSitesTotal resolvedTotal,
    sitesUnresolved := k.smemSitesTotal - min k.smemSitesTotal resolvedTotal,
    unmodeledOps := k.unresolvedGenericMemOps,
    addrIrCertStatus := k.addrIrCertStatus,
    barrierCertStatus := k.barrierCertStatus
  } : CertCoverage).toJson
  let boundaryJson := jsonVerificationBoundary
    ["layout_bank_conflicts", "alignment", "bounds", "wgmma_umma_descriptors", "tma_alignment", "tmem_bounds", "parametric_periodicity", "int_range_address_overflow_shift_ub", "loop_war_races"]
    ["generic_mem_warnings", "ptxas_fusion_heuristics", "accidental_fp64", "hot_int_div", "fp16_devectorization", "parametric_int32_offset_overflow"]
  "{" ++ String.intercalate "," [
    s!"\"name\":{ptxJsonStr k.name}",
    s!"\"arch\":{ptxJsonStr k.arch}",
    s!"\"ok\":{k.errors.isEmpty}",
    s!"\"resolved_sites\":{resolvedTotal}",
    s!"\"conflicts\":{k.smemSitesConf}",
    s!"\"hot_conflicts\":{k.smemSitesHotConf}",
    s!"\"hot_spills\":0",
    s!"\"hot_numeric_slowpaths\":0",
    s!"\"hot_accidental_fp64\":{k.hotAccidentalFp64}",
    s!"\"hot_int_div\":{k.hotIntDivOps}",
    s!"\"hot_fp16_scalar_ops\":{k.hotFp16ScalarOps}",
    s!"\"verification_boundary\":{boundaryJson}",
    s!"\"cert_coverage\":{covJson}",
    s!"\"ptx_lines\":{k.ptxLines}",
    s!"\"static_smem_bytes\":{k.staticSmemBytes}",
    s!"\"local_spill_ops\":{k.localSpillOps}",
    s!"\"ldmatrix_ops\":{k.ldmatrixOps}",
    s!"\"stmatrix_ops\":{k.stmatrixOps}",
    s!"\"wgmma_ops\":{k.wgmmaOps}",
    s!"\"wgmma_descs_checked\":{k.wgmmaDescsChecked}",
    s!"\"wgmma_descs_invalid\":{k.wgmmaDescsInvalid}",
    s!"\"wgmma_desc_reports\":{wgmmaDescsJson}",
    s!"\"tcgen05_mma_ops\":{k.tcgen05MmaOps}",
    s!"\"umma_descs_checked\":{k.ummaDescsChecked}",
    s!"\"umma_descs_invalid\":{k.ummaDescsInvalid}",
    s!"\"umma_desc_reports\":{ummaDescsJson}",
    s!"\"tma_ops\":{k.tmaOps}",
    s!"\"tmem_alloc_cols\":{jsonOptNat k.tmemAllocCols}",
    s!"\"tmem_cta_groups\":{jsonStrList k.tmemCtaGroups.toList}",
    s!"\"tmem_max_row_end\":{k.tmemMaxRowEnd}",
    s!"\"tmem_max_col_end\":{k.tmemMaxColEnd}",
    s!"\"smem_sites_total\":{k.smemSitesTotal}",
    s!"\"smem_sites_sliced\":{k.smemSitesSliced}",
    s!"\"smem_sites_verified_bcf\":{k.smemSitesBcf}",
    s!"\"smem_sites_bank_conflicts\":{k.smemSitesConf}",
    s!"\"smem_sites_hot_loop_conflicts\":{k.smemSitesHotConf}",
    s!"\"smem_layout_conflicts\":{k.smemLayoutConflicts}",
    s!"\"smem_atomic_contention\":{k.smemAtomicContention}",
    s!"\"total_smem_wavefronts\":{k.totalSmemWavefronts}",
    s!"\"smem_ops_b32\":{k.smemOpsB32}",
    s!"\"smem_ops_b64\":{k.smemOpsB64}",
    s!"\"smem_ops_b128\":{k.smemOpsB128}",
    s!"\"ptxas_fused_groups\":{k.ptxasFusedGroups}",
    s!"\"masked_sites\":{k.maskedSites}",
    s!"\"smem_bounds_violations\":{k.smemBoundsViolations}",
    s!"\"smem_uninit_reads\":{k.smemUninitReads}",
    s!"\"global_mem_ops\":{k.globalMemOps}",
    s!"\"shared_mem_ops\":{k.sharedMemOps}",
    s!"\"smem_atomic_ops\":{k.smemAtomicOps}",
    s!"\"unresolved_generic_mem_ops\":{k.unresolvedGenericMemOps}",
    s!"\"global_sites_total\":{k.globalSitesTotal}",
    s!"\"global_sites_sliced\":{k.globalSitesSliced}",
    s!"\"global_sites_uncoalesced\":{k.globalSitesUncoalesced}",
    s!"\"global_site_reports\":{globalSitesJson}",
    s!"\"assumptions\":{jsonStrList k.assumptions.toList}",
    s!"\"smem_site_reports\":{sitesJson}",
    s!"\"parametric_sites\":{paramSitesJson}",
    s!"\"overflow_findings\":{overflowJson}",
    s!"\"loop_war_findings\":{loopWarJson}",
    s!"\"errors\":{jsonStrList k.errors.toList}",
    s!"\"warnings\":{jsonStrList k.warnings.toList}"
  ] ++ "}"

def auditPtxResultsToJson (ks : Array PtxKernelResult) : String :=
  "{\"verifier\":\"tilecert-lean\",\"isa\":\"ptx\",\"kernels\":[" ++
    String.intercalate "," (ks.toList.map ptxKernelResultToJson) ++ "]}"

/-! ### 8. Proof-Carrying Standalone Lean 4 Certificate Emitter (`--emit-cert`) -/

private def accessWidthLeanCtor : AccessWidth → String
  | .b8 => ".b8" | .b16 => ".b16" | .b32 => ".b32" | .b64 => ".b64"
  | .b128 => ".b128" | .b256 => ".b256"
  | .ldmatrix_x1 => ".ldmatrix_x1" | .ldmatrix_x2 => ".ldmatrix_x2" | .ldmatrix_x4 => ".ldmatrix_x4"

private def ptxBinOpLeanCtor : PtxBinOp → String
  | .add => ".add" | .sub => ".sub" | .mul => ".mul" | .div => ".div" | .rem => ".rem"
  | .shl => ".shl" | .shr => ".shr" | .band => ".band" | .bor => ".bor" | .bxor => ".bxor"
  | .minU => ".minU" | .minS => ".minS" | .maxU => ".maxU" | .maxS => ".maxS"
  | .mulHiU => ".mulHiU" | .mulHiS => ".mulHiS"
  | .ashr => ".ashr" | .ashr16 => ".ashr16" | .shr16 => ".shr16" | .shl16 => ".shl16"
  | .mulWideS16 => ".mulWideS16" | .mulWideU16 => ".mulWideU16"

/-- Compile a straight-line lane-indexed `SymPtxExpr` into string-free `PtxCertInstr` source terms. -/
private def compileSymExprToCert : SymPtxExpr → Nat → Option (List String × String × Nat)
  | .const 0, nextR => some ([], ".zero", nextR)
  | .const v, nextR => some ([], s!"(.lit {v % 0x100000000})", nextR)
  | .var "l", nextR => some ([], ".laneId", nextR)
  | .bin op a b, nextR => do
      let (insA, opA, r1) ← compileSymExprToCert a nextR
      let (insB, opB, r2) ← compileSymExprToCert b r1
      let ins := s!".binOp {ptxBinOpLeanCtor op} {r2} {opA} {opB}"
      let all := insA ++ insB ++ [ins]
      if all.length > 16 then none
      else some (all, s!"(.reg {r2})", r2 + 1)
  | .lop3 a b c imm, nextR => do
      let (insA, opA, r1) ← compileSymExprToCert a nextR
      let (insB, opB, r2) ← compileSymExprToCert b r1
      let (insC, opC, r3) ← compileSymExprToCert c r2
      let ins := s!".lop3 {r3} {opA} {opB} {opC} {imm}"
      let all := insA ++ insB ++ insC ++ [ins]
      if all.length > 16 then none
      else some (all, s!"(.reg {r3})", r3 + 1)
  | .iv _, _ => none
  | _, _ => none

/-- Emit a standalone, independently kernel-checkable Lean 4 certificate file proving
    `MaskedBankConflictFree`, AST-linked `PtxCertAstSound` (via `ptx_ast_cert_theorem`),
    and universal `∀ k : Nat` / `∀ k1 k2 stage : Nat` periodicity theorems for every
    bank-conflict-free SMEM site across the audited PTX kernels. -/
def emitPtxLeanCert (ks : Array PtxKernelResult) (maxCertSites : Nat := 32) : String := Id.run do
  let hasBvCert := ks.any fun k =>
    k.parametricSites.any fun ps =>
      ps.affineColBase?.isNone && ps.verdict == .alwaysBcf && ps.kind != .atomic &&
      ps.bvCertExpr?.isSome &&
      (match ps.accessWidth with | .b8 | .b16 | .b32 | .b64 | .b128 => true | _ => false)
  let hasOverflowBounds := ks.any fun k => !k.verifiedAddressBounds.isEmpty
  let hasAddrIr := ks.any fun k => !k.verifiedAddrIr.isEmpty
  let hasBarrierCert := ks.any fun k => !k.verifiedBarrierOps.isEmpty || !k.loopWarFindings.isEmpty
  let mut lines : Array String := #[
    "import TileCert.Hardware.BankModel",
    "import TileCert.Hardware.Parametric",
    "import TileCert.Isa.Soundness"
  ]
  if hasOverflowBounds then
    lines := lines.push "import TileCert.Hardware.IntRangeModel"
  if hasAddrIr then
    lines := lines.push "import TileCert.Isa.OverflowSoundness"
  if hasBarrierCert then
    lines := lines.push "import TileCert.Isa.BarrierSoundness"
  if hasBvCert then
    lines := lines.push "import Std.Tactic.BVDecide"
  lines := lines ++ #[
    "",
    "/-!",
    "  Auto-generated TileCert Proof-Carrying NVPTX Audit Certificate",
    "  Independently kernel-checkable via `lake env lean <this_file.lean>`.",
    "  Zero `sorry`, zero `native_decide`.",
    "-/",
    "",
    "open TileCert.Hardware TileCert.Isa",
    "set_option maxRecDepth 8192",
    "",
    "namespace TileCert.Cert.Ptx",
    ""
  ]
  let mut emitted := 0
  let mut kIdx := 0
  for k in ks do
    let kTag := sanitizeIdent k.name
    let userAssumeBinders := fmtUserAssumeBinders k.constAssumptions k.alignedAssumptions
    for s in k.sites do
      if emitted ≥ maxCertSites then break
      if !s.bankConflictFree || s.sampleAddrs.size != 32 then continue
      let kind : AccessKind :=
        match s.kind with
        | .atomic => .atomic
        | .store  => .store
        | .load   => if s.isStore then .store else .load
      let kindCtor :=
        match kind with
        | .atomic => ".atomic"
        | .store  => ".store"
        | .load   => ".load"
      let w := s.accessWidth
      let wCtor := accessWidthLeanCtor w
      let arrStr := String.intercalate ", " (s.sampleAddrs.toList.map toString)
      let thmName := s!"k{kIdx}_{kTag}_pc{s.pc}_bcf"
      let baseFn : Fin 32 → Nat := fun l => s.sampleAddrs[l.val]!
      if !s.hasLoopIv then
        if s.hasAlignedBase then
          lines := lines.push s!"/-- Verified NVPTX `{s.opcode}` at pc={s.pc} (active_lanes={s.activeLanes}, explicit 128B base-alignment hypothesis). -/"
          lines := lines.push s!"theorem {thmName}{userAssumeBinders} (base : Nat) (hBase : base % 128 = 0) :"
          lines := lines.push s!"    MaskedBankConflictFree {kindCtor} {wCtor} {s.activeMask} (fun l => (#[{arrStr}] : Array Nat)[l.val]! + base) :="
          lines := lines.push s!"  (TileCert.Hardware.maskedBankConflictFree_add_aligned128 {kindCtor} {wCtor} {s.activeMask} _ base hBase).mpr"
          lines := lines.push s!"    ((fastMaskedBankStats_bcf_iff {kindCtor} {wCtor} {s.activeMask} _).mp (by decide))"
          lines := lines.push ""
          match k.alignedAssumptions with
          | [(alNm, al)] =>
              if al > 0 && al % 128 == 0 then
                let mut usedConst : Std.HashSet String := {}
                let mut constBinders := ""
                for (cnm, cv) in k.constAssumptions do
                  let (cid, used') := freshAssumeId usedConst cnm
                  usedConst := used'
                  constBinders := constBinders ++ s!" (assume_{cid} : Nat) (_h_assume_{cid} : assume_{cid} = {cv})"
                let (alId, _) := freshAssumeId usedConst alNm
                let alProof := if al == 128 then s!"h_assume_{alId}" else "(by omega)"
                lines := lines.push s!"/-- Load-bearing user alignment certificate (`{alNm} % {al} = 0`) for `{s.opcode}` at pc={s.pc}. -/"
                lines := lines.push s!"theorem {thmName}_aligned_assume{constBinders} (assume_{alId} : Nat) (h_assume_{alId} : assume_{alId} % {al} = 0) :"
                lines := lines.push s!"    MaskedBankConflictFree {kindCtor} {wCtor} {s.activeMask} (fun l => (#[{arrStr}] : Array Nat)[l.val]! + assume_{alId}) :="
                lines := lines.push s!"  (TileCert.Hardware.maskedBankConflictFree_add_aligned128 {kindCtor} {wCtor} {s.activeMask} _ assume_{alId} {alProof}).mpr"
                lines := lines.push s!"    ((fastMaskedBankStats_bcf_iff {kindCtor} {wCtor} {s.activeMask} _).mp (by decide))"
                lines := lines.push ""
          | _ => pure ()
        else
          if s.hasUnresolvedGuard && w.canCompact kind then
            lines := lines.push s!"/-- Verified NVPTX `{s.opcode}` at pc={s.pc} (unresolved dynamic guard: compacted-phase soundness for all dynamic subset masks). -/"
            lines := lines.push s!"theorem {thmName}{userAssumeBinders} :"
            lines := lines.push s!"    CompactedBankConflictFree {kindCtor} {wCtor} {s.activeMask} (fun l => (#[{arrStr}] : Array Nat)[l.val]!) :="
            lines := lines.push s!"  (fastCompactedBankConflictFree_iff {kindCtor} {wCtor} {s.activeMask} _).mp (by decide)"
            lines := lines.push ""
          else
            lines := lines.push s!"/-- Verified NVPTX `{s.opcode}` at pc={s.pc} (active_lanes={s.activeLanes}). -/"
            lines := lines.push s!"theorem {thmName}{userAssumeBinders} :"
            lines := lines.push s!"    MaskedBankConflictFree {kindCtor} {wCtor} {s.activeMask} (fun l => (#[{arrStr}] : Array Nat)[l.val]!) :="
            lines := lines.push s!"  (fastMaskedBankStats_bcf_iff {kindCtor} {wCtor} {s.activeMask} _).mp (by decide)"
            lines := lines.push ""
        -- Emit AST-linked string-free `PtxCertInstr` soundness theorem via `ptx_ast_cert_theorem`
        let useShifted := s.hasAlignedBase && s.sampleAddrs.all (fun a => a < 2 ^ 31)
        let compiled? := match s.certExpr? with
          | some e => compileSymExprToCert e 1
          | none => none
        let (stateExpr, progList) : (String × List String) :=
          match compiled? with
          | some (insList, addrOp, nextR) =>
              let baseSt :=
                if useShifted then "(PtxCertAbsState.init 7).withBaseReg 0"
                else "PtxCertAbsState.init 7"
              let (stE, gStr) :=
                if s.hasUnresolvedGuard && w.canCompact kind then (baseSt, "(.pos 0)")
                else if s.activeMask == fullWarpMask32 then (baseSt, ".none")
                else (s!"({baseSt}).setPred 0 (some {s.activeMask})", "(.pos 0)")
              let (allIns, finalOp) :=
                if useShifted then
                  (insList ++ [s!".binOp .add {nextR} {addrOp} (.reg 0)"], s!"(.reg {nextR})")
                else
                  (insList, addrOp)
              (stE, allIns ++ [s!".smemMem {wCtor} {kindCtor} {gStr} {finalOp} 0"])
          | none =>
              let valCtor := if useShifted then ".shifted" else ".exact"
              let baseSt := s!"(PtxCertAbsState.init 7).setReg 1 ({valCtor} (fun l => UInt32.ofNat ((#[{arrStr}] : Array Nat)[l.val]!)))"
              let (stE, gStr) :=
                if s.hasUnresolvedGuard && w.canCompact kind then (baseSt, "(.pos 0)")
                else if s.activeMask == fullWarpMask32 then (baseSt, ".none")
                else (s!"({baseSt}).setPred 0 (some {s.activeMask})", "(.pos 0)")
              (stE, [s!".smemMem {wCtor} {kindCtor} {gStr} (.reg 1) 0"])
        lines := lines.push s!"/-- End-to-end AST soundness certificate (`PtxCertInstr` → `AllPtxSitesBcf`) for `{s.opcode}` at pc={s.pc}. -/"
        lines := lines.push s!"def {thmName}_ast_state : PtxCertAbsState :="
        lines := lines.push s!"  {stateExpr}"
        lines := lines.push ""
        lines := lines.push s!"def {thmName}_ast_prog : List PtxCertInstr :="
        lines := lines.push s!"  [ {String.intercalate ", " progList} ]"
        lines := lines.push ""
        lines := lines.push s!"theorem {thmName}_ast_sound{userAssumeBinders} :"
        lines := lines.push s!"    PtxCertAstSound {thmName}_ast_state {thmName}_ast_prog :="
        lines := lines.push s!"  ptx_ast_cert_theorem {thmName}_ast_state {thmName}_ast_prog (by decide) (by decide) (by decide)"
        lines := lines.push ""
        emitted := emitted + 1
      else if s.hasLoopIv && s.ivStrides.length ≥ 3 && s.affineStageStride?.isNone then
        let prod := s.ivStrides.foldl (fun acc st => acc * ptxPeriod128 st) 1
        if prod ≤ 64 && checkAffineList128 kind w s.activeMask baseFn s.ivStrides then
          let stridesLit := "[" ++ String.intercalate ", " (s.ivStrides.map toString) ++ "]"
          lines := lines.push s!"/-- Universally verified (`∀ ks : List Nat`) N-loop NVPTX `{s.opcode}` at pc={s.pc} (strides={s.ivStrides}). -/"
          lines := lines.push s!"theorem {thmName}_nloop_forall{userAssumeBinders} :"
          lines := lines.push s!"    ∀ ks : List Nat, MaskedBankConflictFree {kindCtor} {wCtor} {s.activeMask} (fun l => (#[{arrStr}] : Array Nat)[l.val]! + affineDot ks {stridesLit}) :="
          lines := lines.push s!"  maskedBankConflictFree_affineList_of_check {kindCtor} {wCtor} {s.activeMask} {stridesLit} _ (by decide)"
          lines := lines.push ""
          emitted := emitted + 1
      else if s.affineK2Stride?.isSome || s.affineStageStride?.isSome then
        let s1 := s.affineKStride?.getD 0
        let s2 := s.affineK2Stride?.getD 0
        let (nSt, sStage) := match s.affineStageStride? with
          | some (n, ss) => (max 1 n, ss)
          | none => (1, 0)
        if ptxPeriod128 s1 * ptxPeriod128 s2 * nSt ≤ 64 then
          let okMulti :=
            (List.range (ptxPeriod128 s1)).all fun k1 =>
              (List.range (ptxPeriod128 s2)).all fun k2 =>
                (List.range nSt).all fun stg =>
                  (fastMaskedBankStats kind w s.activeMask
                    (fun l => baseFn l + k1 * s1 + k2 * s2 + (stg % nSt) * sStage)).1
          if okMulti then
            lines := lines.push s!"/-- Universally verified (`∀ k1 k2 stage : Nat`) NVPTX `{s.opcode}` at pc={s.pc} (s1={s1}B, s2={s2}B, stage_mod={nSt}). -/"
            lines := lines.push s!"theorem {thmName}_multi_forall{userAssumeBinders} :"
            lines := lines.push s!"    ∀ k1 k2 stage : Nat, MaskedBankConflictFree {kindCtor} {wCtor} {s.activeMask} (fun l => (#[{arrStr}] : Array Nat)[l.val]! + k1 * {s1} + k2 * {s2} + (stage % {nSt}) * {sStage}) :="
            lines := lines.push s!"  maskedBankConflictFree_multiAffine_of_check {kindCtor} {wCtor} {s.activeMask} _ {s1} {s2} {sStage} {nSt} (by decide) (by decide)"
            lines := lines.push ""
            emitted := emitted + 1
      else if let some st := s.affineKStride? then
        if st % 4 == 0 then
          let ok32 := (List.range 32).all fun kv =>
            (fastMaskedBankStats kind w s.activeMask (fun l => baseFn l + kv * st)).1
          if ok32 then
            lines := lines.push s!"/-- Universally verified (`∀ k : Nat`) NVPTX `{s.opcode}` at pc={s.pc} (affine stride={st}B). -/"
            lines := lines.push s!"theorem {thmName}_forall_k{userAssumeBinders} :"
            lines := lines.push s!"    ∀ k : Nat, MaskedBankConflictFree {kindCtor} {wCtor} {s.activeMask} (fun l => (#[{arrStr}] : Array Nat)[l.val]! + k * {st}) :="
            lines := lines.push s!"  maskedBankConflictFree_affine_forall_k_of_check32 {kindCtor} {wCtor} {s.activeMask} _ {st} (by decide) (by decide)"
            lines := lines.push ""
            emitted := emitted + 1
        else
          let ok128 := (List.range 128).all fun kv =>
            (fastMaskedBankStats kind w s.activeMask (fun l => baseFn l + kv * st)).1
          if ok128 then
            lines := lines.push s!"/-- Universally verified (`∀ k : Nat`) NVPTX `{s.opcode}` at pc={s.pc} (affine stride={st}B). -/"
            lines := lines.push s!"theorem {thmName}_forall_k{userAssumeBinders} :"
            lines := lines.push s!"    ∀ k : Nat, MaskedBankConflictFree {kindCtor} {wCtor} {s.activeMask} (fun l => (#[{arrStr}] : Array Nat)[l.val]! + k * {st}) :="
            lines := lines.push s!"  maskedBankConflictFree_affine_forall_k_of_check128 {kindCtor} {wCtor} {s.activeMask} _ {st} (by decide)"
            lines := lines.push ""
            emitted := emitted + 1
    -- Emit universal known-bits Hopper `wgmma` and Blackwell `tcgen05` `umma` descriptor certificates
    let gArch := gpuArchFromPtxStr k.arch
    let archCtor : String :=
      match gArch with
      | .sm80 => "GpuArch.sm80" | .sm86 => "GpuArch.sm86" | .sm89 => "GpuArch.sm89"
      | .sm90 => "GpuArch.sm90" | .sm100 => "GpuArch.sm100"
      | .sm103 => "GpuArch.sm103" | .sm107 => "GpuArch.sm107"
      | .sm110 => "GpuArch.sm110" | .sm120 => "GpuArch.sm120"
    let mut descEmitted := 0
    let emitDescThm (ls : Array String) (thmName docDetail goalStr soundFn : String)
        (kbMask kbVal : UInt64) (needsHiRes : Bool) : Array String :=
      let kbStr := s!"(KnownBits64.mk ({kbMask.toNat} : UInt64) ({kbVal.toNat} : UInt64))"
      let hiHyp := if needsHiRes then " (raw &&& descLowResMask64) = 0 →" else ""
      let note := if needsHiRes then ", explicit low-word reserved-bit hypothesis" else " over all dynamic SMEM bases"
      ls.push s!"/-- Universally verified {docDetail}{note}. -/"
        |>.push s!"theorem {thmName} :"
        |>.push s!"    ∀ raw : UInt64, {kbStr}.Matches raw →{hiHyp} {goalStr} :="
        |>.push s!"  {soundFn} {archCtor} {kbStr} (by decide)"
        |>.push ""
    for w in k.wgmmaDescReports do
      if descEmitted ≥ maxCertSites then break
      let kb : KnownBits64 := ⟨w.kbMask, w.kbVal⟩
      let thmName := s!"k{kIdx}_{kTag}_pc{w.pc}_wgmma_{w.operand}_valid"
      let doc := s!"Hopper `wgmma` {w.operand} descriptor at pc={w.pc} ({w.swizzleMode}, SBO={w.sboBytes.getD 0}B)"
      let goal := s!"ValidWgmmaDesc {archCtor} (decodeWgmmaDesc64 raw)"
      if w.ok && checkWgmmaDescKbBool gArch kb then
        lines := emitDescThm lines thmName doc goal "checkWgmmaDescKbBool_sound" w.kbMask w.kbVal false
        descEmitted := descEmitted + 1
      else if w.ok && checkWgmmaDescHiKbBool gArch kb then
        lines := emitDescThm lines thmName doc goal "checkWgmmaDescHiKbBool_sound" w.kbMask w.kbVal true
        descEmitted := descEmitted + 1
    for u in k.ummaDescReports do
      if descEmitted ≥ maxCertSites then break
      let kb : KnownBits64 := ⟨u.kbMask, u.kbVal⟩
      let thmName := s!"k{kIdx}_{kTag}_pc{u.pc}_umma_{u.operand}_valid"
      let doc := s!"Blackwell `tcgen05` UMMA {u.operand} descriptor at pc={u.pc} ({u.swizzleMode}, v={u.version.getD 1}, SBO={u.sboBytes.getD 0}B)"
      let goal := s!"∃ m, ValidUmmaDesc {archCtor} (decodeUmmaDesc64 raw) m"
      if u.ok && checkUmmaDescKbBool gArch kb then
        lines := emitDescThm lines thmName doc goal "checkUmmaDescKbBool_sound" u.kbMask u.kbVal false
        descEmitted := descEmitted + 1
      else if u.ok && checkUmmaDescHiKbBool gArch kb then
        lines := emitDescThm lines thmName doc goal "checkUmmaDescHiKbBool_sound" u.kbMask u.kbVal true
        descEmitted := descEmitted + 1
    -- Emit universal parametric theorems for runtime `ld.param` SMEM sites
    let mut paramEmitted := 0
    for ps in k.parametricSites do
      if paramEmitted ≥ maxCertSites then break
      let pTag := sanitizeIdent ps.paramName
      let pVar := s!"p_{pTag}"
      let pDoc := sanitizeCommentStr ps.paramName
      let preDoc := sanitizeCommentStr ps.precondition
      let thmName := s!"k{kIdx}_{kTag}_pc{ps.pc}_param_{pTag}_bcf"
      let kindCtor := match ps.kind with | .atomic => ".atomic" | .store => ".store" | .load => ".load"
      let wCtor := accessWidthLeanCtor ps.accessWidth
      match ps.affineColBase? with
      | some (base, sc) =>
          if sc > 0 && ps.activeMask == fullWarpMask32 && ps.kind != .atomic then
            match ps.accessWidth with
            | .b32 =>
                lines := lines.push s!"/-- Universally verified runtime parameter `{pDoc}` (`{preDoc}`) for `{ps.opcode}` at pc={ps.pc}. -/"
                lines := lines.push s!"theorem {thmName} ({pVar} : Nat) (hpre : ({pVar} * {sc}) % 8 = 4) :"
                lines := lines.push s!"    BankConflictFree .b32 (fun l : Fin 32 => {base} + l.val * ({pVar} * {sc})) :="
                lines := lines.push s!"  (nvidia_col_stride_b32_bcf_iff {base} ({pVar} * {sc}) (by omega) (by omega)).mpr (by omega)"
                lines := lines.push ""
                paramEmitted := paramEmitted + 1
            | .b64 =>
                lines := lines.push s!"/-- Universally verified runtime parameter `{pDoc}` (`{preDoc}`) for `{ps.opcode}` at pc={ps.pc}. -/"
                lines := lines.push s!"theorem {thmName} ({pVar} : Nat) (hpre : ({pVar} * {sc}) % 16 = 8) :"
                lines := lines.push s!"    BankConflictFree .b64 (fun l : Fin 32 => {base} + l.val * ({pVar} * {sc})) :="
                lines := lines.push s!"  nvidia_col_stride_b64_bcf {base} ({pVar} * {sc}) hpre"
                lines := lines.push ""
                paramEmitted := paramEmitted + 1
            | .b128 =>
                lines := lines.push s!"/-- Universally verified runtime parameter `{pDoc}` (`{preDoc}`) for `{ps.opcode}` at pc={ps.pc}. -/"
                lines := lines.push s!"theorem {thmName} ({pVar} : Nat) (hpre : ({pVar} * {sc}) % 32 = 16) :"
                lines := lines.push s!"    BankConflictFree .b128 (fun l : Fin 32 => {base} + l.val * ({pVar} * {sc})) :="
                lines := lines.push s!"  nvidia_col_stride_b128_bcf {base} ({pVar} * {sc}) hpre"
                lines := lines.push ""
                paramEmitted := paramEmitted + 1
            | _ => pure ()
      | none =>
          let emittedBv : Bool :=
            if ps.verdict == .alwaysBcf && ps.kind != .atomic then
              match ps.bvCertExpr?, ps.accessWidth with
              | some _, .b8 | some _, .b16 | some _, .b32 => true
              | some _, .b64 | some _, .b128 => true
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
            lines := lines.push s!"    MaskedBankConflictFree {kindCtor} {wCtor} {ps.activeMask} (fun l => ({bvFn} (BitVec.ofNat 32 l.val)).toNat) := by"
            match ps.accessWidth with
            | .b8 | .b16 | .b32 =>
                lines := lines.push s!"  apply maskedBankConflictFree_of_bv32_w1 {kindCtor} (by decide) {wCtor} rfl rfl rfl {ps.activeMask} {bvFn}"
                lines := lines.push "  intro i j hi hj"
                lines := lines.push "  bv_decide"
            | .b64 =>
                if ps.forceCompacted || ps.accessWidth.loadCompacts ps.kind ps.activeMask then
                  lines := lines.push s!"  apply maskedBankConflictFree_of_bv32_b64_compacted {kindCtor} (by decide) {ps.activeMask} {bvFn}"
                  lines := lines.push "  intro i j wi wj hi hj"
                  lines := lines.push "  bv_decide"
                else
                  lines := lines.push s!"  apply maskedBankConflictFree_of_bv32_b64 {kindCtor} (by decide) {ps.activeMask} {bvFn}"
                  lines := lines.push "  intro i j wi wj hph hi hj"
                  lines := lines.push "  bv_decide"
            | .b128 =>
                if ps.forceCompacted || ps.accessWidth.loadCompacts ps.kind ps.activeMask then
                  lines := lines.push s!"  apply maskedBankConflictFree_of_bv32_b128_compacted {kindCtor} (by decide) {ps.activeMask} {bvFn}"
                  lines := lines.push "  intro i j wi wj hph hi hj"
                  lines := lines.push "  bv_decide"
                else
                  lines := lines.push s!"  apply maskedBankConflictFree_of_bv32_b128 {kindCtor} (by decide) {ps.activeMask} {bvFn}"
                  lines := lines.push "  intro i j wi wj hph hi hj"
                  lines := lines.push "  bv_decide"
            | _ => pure ()
            lines := lines.push ""
            paramEmitted := paramEmitted + 1
          else
            match ps.sampleGoodAddrs? with
            | some (p0, addrs) =>
                if addrs.size == 32 then
                  let arrStr := String.intercalate ", " (addrs.toList.map toString)
                  lines := lines.push s!"/-- Verified clean witness `{pDoc} = {p0}` (`{preDoc}`) for `{ps.opcode}` at pc={ps.pc}. -/"
                  lines := lines.push s!"theorem {thmName}_witness :"
                  lines := lines.push s!"    MaskedBankConflictFree {kindCtor} {wCtor} {ps.activeMask} (fun l => (#[{arrStr}] : Array Nat)[l.val]!) :="
                  lines := lines.push s!"  (fastMaskedBankStats_bcf_iff {kindCtor} {wCtor} {ps.activeMask} _).mp (by decide)"
                  lines := lines.push ""
                  paramEmitted := paramEmitted + 1
            | none => pure ()
    if !k.verifiedAddressBounds.isEmpty then
      lines := lines ++ emitVerifiedBoundsCertLines kIdx kTag "NVPTX" k.verifiedAddressBounds maxCertSites
    if !k.verifiedAddrIr.isEmpty then
      lines := lines ++ emitAddrIrCertLines kIdx kTag "NVPTX" k.verifiedAddrIr
    if !k.verifiedBarrierOps.isEmpty then
      lines := lines ++ emitBarrierCertLines kIdx kTag "NVPTX" k.verifiedBarrierNumWarps k.verifiedBarrierOps
    if !k.loopWarFindings.isEmpty then
      lines := lines ++ emitLoopWarCertLines kIdx kTag "SMEM" k.loopWarFindings
    kIdx := kIdx + 1
  lines := lines.push "end TileCert.Cert.Ptx"
  return String.intercalate "\n" lines.toList ++ "\n"


end TileCert.Isa
