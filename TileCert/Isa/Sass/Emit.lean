/-
  TileCert/Isa/Sass/Emit.lean — Proof-carrying Lean 4 certificate emission
  and JSON serialization for NVIDIA SASS audits.
-/
import TileCert.Isa.NumericLint
import TileCert.Isa.Sass.Audit

namespace TileCert.Isa

open TileCert.Hardware

/-! ### 7. Proof-Carrying Lean 4 Certificate Emission -/

private def sassWidthCtor : AccessWidth → String
  | .b8 => ".b8"
  | .b16 => ".b16"
  | .b32 => ".b32"
  | .b64 => ".b64"
  | .b128 => ".b128"
  | .b256 => ".b256"
  | .ldmatrix_x1 => ".ldmatrix_x1"
  | .ldmatrix_x2 => ".ldmatrix_x2"
  | .ldmatrix_x4 => ".ldmatrix_x4"

private def sassKindCtor : AccessKind → String
  | .load => ".load"
  | .store => ".store"
  | .atomic => ".atomic"

private def sassTmemShapeCtor : TmemShape → String
  | .dp16x64b   => ".dp16x64b"
  | .dp16x32bx2 => ".dp16x32bx2"
  | .dp16x128b  => ".dp16x128b"
  | .dp16x256b  => ".dp16x256b"
  | .dp32x32b   => ".dp32x32b"

private def sassTmemPackingCtor : TmemPacking → String
  | .packed    => ".packed"
  | .sparse16b => ".sparse16b"

/-- Emit a standalone kernel-checkable Lean 4 certificate covering verified SASS SMEM
    bank-conflict-freedom, byte-level write-race-freedom, post-`SHFL.BFLY` idempotent
    broadcast stores, 64-bit WGMMA/UMMA descriptors (`certified` + `verified_hi32`),
    TMA 16-byte SMEM alignment, and Blackwell SM100 TMEM bounds. -/
def emitSassLeanCert (ks : Array SassKernelResult) (maxCertSites : Nat := 32) : String := Id.run do
  let hasIdemSts := ks.any fun k => k.sites.any fun s =>
    s.resolved && s.kind == .store && !s.writeRace && s.sampleAddrs.size == 32 && s.idempotentRedMask.isSome
  let hasTmaCert := ks.any fun k => k.tmaSites.any fun t =>
    t.ok && t.aligned16 == some true && (t.kbMask &&& 0xf) == 0xf && (t.kbVal &&& 0xf) == 0
  let hasTmemCert := ks.any fun k => k.tmemSites.any fun tm =>
    tm.ok && tm.inBounds == some true && tm.rawAddr.isSome && tm.shape.isSome
  let hasDescCert := ks.any fun k => k.descSites.any fun d =>
    (d.status == "certified" || d.status == "verified_hi32") && d.ok
  let hasOverflowBounds := ks.any fun k => !k.verifiedAddressBounds.isEmpty
  let hasAddrIr := ks.any fun k => !k.verifiedAddrIr.isEmpty
  let hasLoopWar := ks.any fun k => !k.loopWarFindings.isEmpty
  let needsSoundness := hasIdemSts || hasTmaCert || hasTmemCert
  let needsIsa := needsSoundness || hasDescCert || hasAddrIr || hasLoopWar
  let mut lines : Array String := #[
    "import TileCert.Hardware.BankModel"
  ]
  if hasOverflowBounds then
    lines := lines.push "import TileCert.Hardware.IntRangeModel"
  if hasAddrIr then
    lines := lines.push "import TileCert.Isa.OverflowSoundness"
  if hasLoopWar then
    lines := lines.push "import TileCert.Isa.BarrierSoundness"
  if needsSoundness then
    lines := lines.push "import TileCert.Isa.Soundness"
  else if hasDescCert then
    lines := lines.push "import TileCert.Isa.PtxIsa"
  lines := lines ++ #[
    "",
    "/-!",
    "  Auto-generated TileCert Proof-Carrying NVIDIA SASS Audit Certificate",
    "  Independently kernel-checkable via `lake env lean <this_file.lean>`.",
    "  Zero `sorry`, zero `native_decide`.",
    "-/",
    "",
    if needsIsa then "open TileCert.Hardware TileCert.Isa" else "open TileCert.Hardware",
    "set_option maxRecDepth 8192",
    "",
    "namespace TileCert.Cert.Sass",
    ""
  ]
  let mut kIdx := 0
  for k in ks do
    let kTag := sanitizeIdent k.name
    let mut smemEmitted := 0
    for s in k.sites do
      if smemEmitted ≥ maxCertSites then break
      if !s.resolved || s.sampleAddrs.size != 32 then continue
      let kC := sassKindCtor s.kind
      let wC := sassWidthCtor s.accessWidth
      let arrStr := String.intercalate ", " (s.sampleAddrs.toList.map toString)
      let opDoc := sanitizeCommentStr s.opcode
      -- 1. Masked bank-conflict-freedom
      if s.bankConflictFree && (fastMaskedBankStatsArr s.kind s.accessWidth s.activeMask s.sampleAddrs).1 then
        let thmName := s!"k{kIdx}_{kTag}_pc{s.pc}_bcf"
        lines := lines.push s!"/-- Verified NVIDIA SASS `{opDoc}` at pc={s.pc} (arch={sanitizeCommentStr k.arch}, active_lanes={s.activeLanes}). -/"
        lines := lines.push s!"theorem {thmName} :"
        lines := lines.push s!"    MaskedBankConflictFree {kC} {wC} {s.activeMask} (fun l => (#[{arrStr}] : Array Nat)[l.val]!) :="
        lines := lines.push s!"  (fastMaskedBankStats_bcf_iff {kC} {wC} {s.activeMask} _).mp (by decide)"
        lines := lines.push ""
        smemEmitted := smemEmitted + 1
      -- 2. Byte-level write-race-freedom (disjoint `STS`) or idempotent post-`SHFL.BFLY` broadcast safety
      if s.kind == .store && !s.writeRace then
        if fastCheckMaskedWarpByteWriteRaceFreeArr s.accessWidth s.activeMask s.sampleAddrs then
          let thmName := s!"k{kIdx}_{kTag}_pc{s.pc}_wrf"
          lines := lines.push s!"/-- Verified byte-level write-race-free NVIDIA SASS `{opDoc}` at pc={s.pc}. -/"
          lines := lines.push s!"theorem {thmName} :"
          lines := lines.push s!"    MaskedWarpByteWriteRaceFree {wC} {s.activeMask} (fun l => (#[{arrStr}] : Array Nat)[l.val]!) :="
          lines := lines.push s!"  (checkMaskedWarpByteWriteRaceFree_eq_true_iff {wC} {s.activeMask} _).mp (by decide)"
          lines := lines.push ""
        else if let some rm := s.idempotentRedMask then
          let rmHex := String.ofList (Nat.toDigits 16 rm)
          let thmName := s!"k{kIdx}_{kTag}_pc{s.pc}_idem_sts"
          lines := lines.push s!"/-- Verified idempotent post-`SHFL.BFLY` broadcast SASS `{opDoc}` (XOR symmetry mask 0x{rmHex}) at pc={s.pc}. -/"
          lines := lines.push s!"theorem {thmName} \{α : Type} (val : Fin 32 → α)"
          lines := lines.push s!"    (hsym : LaneXorSymmetric 0x{rmHex} val) :"
          lines := lines.push s!"    IdempotentWarpByteStoreSafe {wC} {s.activeMask} (fun l => (#[{arrStr}] : Array Nat)[l.val]!) val :="
          lines := lines.push s!"  checkIdempotentBroadcastStore_sound {wC} {s.activeMask} 0x{rmHex} _ val hsym (by decide)"
          lines := lines.push ""
    -- 3. Universal 64-bit Hopper WGMMA & Blackwell UMMA descriptor certificates (`certified` & `verified_hi32`)
    let mut descEmitted := 0
    let mut dIdx := 0
    for d in k.descSites do
      if descEmitted ≥ maxCertSites then break
      if !d.ok || (d.status != "certified" && d.status != "verified_hi32") then continue
      let effArch : GpuArch :=
        match parseSassGpuArch k.arch with
        | some g => g
        | none => if d.kind == "wgmma" then .sm90 else .sm100
      let archCtor :=
        match effArch with
        | .sm90 => ".sm90"
        | .sm103 => ".sm103"
        | .sm107 => ".sm107"
        | .sm110 => ".sm110"
        | .sm100 => ".sm100"
        | _ => if d.kind == "wgmma" then ".sm90" else ".sm100"
      let kb : KnownBits64 := ⟨d.kbMask, d.kbVal⟩
      let thmName := s!"k{kIdx}_{kTag}_pc{d.pc}_desc{dIdx}"
      let opDoc := sanitizeCommentStr d.opcode
      let mHex := toHexStr d.kbMask.toNat
      let vHex := toHexStr d.kbVal.toNat
      let isWgmma := d.kind == "wgmma"
      let goalStr :=
        if isWgmma then s!"ValidWgmmaDesc {archCtor} (decodeWgmmaDesc64 raw)"
        else s!"∃ mode, ValidUmmaDesc {archCtor} (decodeUmmaDesc64 raw) mode"
      let certSpec? : Option (String × String × Bool) :=
        if d.status == "certified" then
          if isWgmma && checkWgmmaDescKbBool effArch kb then
            some ("64-bit", "checkWgmmaDescKbBool_sound", false)
          else if !isWgmma && checkUmmaDescKbBool effArch kb then
            some ("64-bit", "checkUmmaDescKbBool_sound", false)
          else none
        else if d.status == "verified_hi32" then
          if isWgmma && checkWgmmaDescHiKbBool effArch kb then
            some ("high-word", "checkWgmmaDescHiKbBool_sound", true)
          else if !isWgmma && checkUmmaDescHiKbBool effArch kb then
            some ("high-word", "checkUmmaDescHiKbBool_sound", true)
          else none
        else none
      if let some (label, soundFn, needsHiRes) := certSpec? then
        let note := if needsHiRes then ", explicit low-word reserved-bit hypothesis" else ""
        lines := lines.push s!"/-- Universally certified {label} SASS `{opDoc}` {d.kind} descriptor `{d.regName}` ({d.swizzleMode}{note}) at pc={d.pc}. -/"
        if needsHiRes then
          lines := lines.push s!"theorem {thmName} (raw : UInt64) (h : KnownBits64.Matches ⟨0x{mHex}, 0x{vHex}⟩ raw)"
          lines := lines.push s!"    (hres : (raw &&& descLowResMask64) = 0) :"
          lines := lines.push s!"    {goalStr} :="
          lines := lines.push s!"  {soundFn} {archCtor} ⟨0x{mHex}, 0x{vHex}⟩ (by decide) raw h hres"
        else
          lines := lines.push s!"theorem {thmName} (raw : UInt64) (h : KnownBits64.Matches ⟨0x{mHex}, 0x{vHex}⟩ raw) :"
          lines := lines.push s!"    {goalStr} :="
          lines := lines.push s!"  {soundFn} {archCtor} ⟨0x{mHex}, 0x{vHex}⟩ (by decide) raw h"
        lines := lines.push ""
        descEmitted := descEmitted + 1
        dIdx := dIdx + 1
    -- 4. Universal TMA / bulk-copy 16-byte SMEM alignment certificates
    let mut tmaEmitted := 0
    let mut tIdx := 0
    for t in k.tmaSites do
      if tmaEmitted ≥ maxCertSites then break
      if !t.ok || t.aligned16 != some true then continue
      if (t.kbMask &&& 0xf) != 0xf || (t.kbVal &&& 0xf) != 0 then continue
      let mHex := toHexStr t.kbMask.toNat
      let vHex := toHexStr t.kbVal.toNat
      let thmName := s!"k{kIdx}_{kTag}_pc{t.pc}_tma{tIdx}_align16"
      let opDoc := sanitizeCommentStr t.opcode
      lines := lines.push s!"/-- Universally certified 16B-aligned SASS TMA `{opDoc}` ({t.direction}) at pc={t.pc}. -/"
      lines := lines.push s!"theorem {thmName} (addr : UInt32) (h : KnownBits32.Matches ⟨0x{mHex}, 0x{vHex}⟩ addr) :"
      lines := lines.push s!"    addr.toNat % 16 = 0 :="
      lines := lines.push s!"  sass_tma_align16_sound ⟨0x{mHex}, 0x{vHex}⟩ addr h (by decide) (by decide)"
      lines := lines.push ""
      tmaEmitted := tmaEmitted + 1
      tIdx := tIdx + 1
    -- 5. Blackwell SM100 TMEM row & column bounds certificates (`LDTM` / `STTM`)
    let mut tmemEmitted := 0
    let mut tmIdx := 0
    for tm in k.tmemSites do
      if tmemEmitted ≥ maxCertSites then break
      if !tm.ok || tm.inBounds != some true then continue
      let (some v, some sh) := (tm.rawAddr, tm.shape) | continue
      let vHex := toHexStr v.toNat
      let shC := sassTmemShapeCtor sh
      let pkC := sassTmemPackingCtor tm.packing
      let thmName := s!"k{kIdx}_{kTag}_pc{tm.pc}_tmem{tmIdx}_bounds"
      let opDoc := sanitizeCommentStr tm.opcode
      lines := lines.push s!"/-- Verified Blackwell SM100 TMEM bounds for SASS `{opDoc}` (row={tm.row.getD 0}, col={tm.col.getD 0}, cols={tm.cols}) at pc={tm.pc}. -/"
      lines := lines.push s!"theorem {thmName} :"
      lines := lines.push s!"    tmemAddrRow (0x{vHex} : UInt32).toNat < SM100_MAX_TMEM_ROWS ∧"
      lines := lines.push s!"    tmemOpInBounds SM100_MAX_TMEM_COLS \{"
      lines := lines.push s!"      shape := {shC}, instrMult := {tm.mult}, packing := {pkC},"
      lines := lines.push s!"      baseCol := tmemAddrCol (0x{vHex} : UInt32).toNat, colStride := 0, numIters := 1"
      lines := lines.push s!"    } :="
      lines := lines.push s!"  sass_tmem_bounds_sound (0x{vHex} : UInt32) {shC} {tm.mult} {pkC} (by decide) (by decide)"
      lines := lines.push ""
      tmemEmitted := tmemEmitted + 1
      tmIdx := tmIdx + 1
    -- 6. Verified address-sink integer range & shift safety certificates
    if !k.verifiedAddressBounds.isEmpty then
      lines := lines ++ emitVerifiedBoundsCertLines kIdx kTag "SASS" k.verifiedAddressBounds maxCertSites
    if !k.verifiedAddrIr.isEmpty then
      lines := lines ++ emitAddrIrCertLines kIdx kTag "SASS" k.verifiedAddrIr
    if !k.loopWarFindings.isEmpty then
      lines := lines ++ emitLoopWarCertLines kIdx kTag "SASS SMEM" k.loopWarFindings
    kIdx := kIdx + 1
  lines := lines.push "end TileCert.Cert.Sass"
  return String.intercalate "\n" lines.toList ++ "\n"

/-! ### 8. JSON Serialization -/

private def sassParamSiteToJson (p : SassParamSiteResult) : String :=
  let kindStr := match p.kind with | .load => "load" | .store => "store" | .atomic => "atomic"
  jsonParamSite p.pc p.opcode kindStr
    [ s!"\"access_bytes\":{p.accessBytes}", s!"\"is_store\":{p.isStore}" ]
    p.activeMask p.activeLanes p.inLoop p.paramName none
    p.modulus p.alignStep p.periodicityProved p.proofMethod p.verdict.toStr p.precondition
    p.goodResidues p.badResidues p.worstWay p.worstWitness p.sourceFile p.sourceLine

def sassKernelToJson (k : SassKernelResult) : String := Id.run do
  let siteJsons := k.sites.toList.map fun s =>
    let isSt := s.kind == .store
    "{" ++
    s!"\"pc\":{s.pc}," ++
    s!"\"opcode\":{jsonStr s.opcode}," ++
    s!"\"kind\":\"{reprStr s.kind}\"," ++
    s!"\"is_store\":{isSt}," ++
    s!"\"width\":\"{reprStr s.accessWidth}\"," ++
    s!"\"active_lanes\":{s.activeLanes}," ++
    s!"\"in_loop\":{s.inLoop}," ++
    s!"\"resolved\":{s.resolved}," ++
    s!"\"bank_conflict_free\":{s.bankConflictFree}," ++
    s!"\"max_way\":{s.maxWay}," ++
    s!"\"excess_wavefronts\":{s.excessWavefronts}," ++
    s!"\"misaligned\":{s.misaligned}," ++
    s!"\"write_race\":{s.writeRace}," ++
    s!"\"source_file\":{jsonOptStr s.sourceFile}," ++
    s!"\"source_line\":{jsonOptNat s.sourceLine}," ++
    "\"evaluator\":\"tilecert_lean_native\"," ++
    "\"cert_replayed\":false" ++
    "}"
  let paramJsons := k.parametricSites.toList.map sassParamSiteToJson
  let mut errArr : Array String := #[]
  let mut hotConflicts : Nat := 0
  for s in k.sites do
    let pcHex := String.ofList (Nat.toDigits 16 s.pc)
    if !s.bankConflictFree && s.inLoop then
      hotConflicts := hotConflicts + 1
    if s.misaligned then
      errArr := errArr.push s!"pc=0x{pcHex} {s.opcode}: misaligned shared-memory access"
    if s.writeRace then
      errArr := errArr.push s!"pc=0x{pcHex} {s.opcode}: intra-warp shared-memory write race"
  for t in k.tmaSites do
    let pcHex := String.ofList (Nat.toDigits 16 t.pc)
    for e in t.errors do
      errArr := errArr.push s!"pc=0x{pcHex} {e}"
  for d in k.descSites do
    let pcHex := String.ofList (Nat.toDigits 16 d.pc)
    for e in d.errors do
      errArr := errArr.push s!"pc=0x{pcHex} {e}"
  for tm in k.tmemSites do
    let pcHex := String.ofList (Nat.toDigits 16 tm.pc)
    for e in tm.errors do
      errArr := errArr.push s!"pc=0x{pcHex} {e}"
  for ov in k.overflowFindings do
    if ov.proved then
      let pcHex := String.ofList (Nat.toDigits 16 ov.pc)
      errArr := errArr.push s!"{ov.kind.tag} pc=0x{pcHex}: {ov.detail}"
  let errList : List String := errArr.toList
  let tmaJsons := k.tmaSites.toList.map fun t =>
    "{" ++
    s!"\"pc\":{t.pc}," ++
    s!"\"opcode\":{jsonStr t.opcode}," ++
    s!"\"direction\":{jsonStr t.direction}," ++
    s!"\"smem_addr\":{jsonOptNat t.smemAddr}," ++
    s!"\"aligned_16\":{jsonOptBool t.aligned16}," ++
    s!"\"ok\":{t.ok}," ++
    s!"\"errors\":{jsonStrList t.errors.toList}," ++
    s!"\"source_file\":{jsonOptStr t.sourceFile}," ++
    s!"\"source_line\":{jsonOptNat t.sourceLine}" ++
    "}"
  let descJsons := k.descSites.toList.map fun d =>
    "{" ++
    s!"\"pc\":{d.pc}," ++
    s!"\"opcode\":{jsonStr d.opcode}," ++
    s!"\"kind\":{jsonStr d.kind}," ++
    s!"\"reg\":{jsonStr d.regName}," ++
    s!"\"swizzle_mode\":{jsonStr d.swizzleMode}," ++
    s!"\"lbo_bytes\":{jsonOptNat d.lboBytes}," ++
    s!"\"sbo_bytes\":{jsonOptNat d.sboBytes}," ++
    s!"\"base_offset\":{jsonOptNat d.baseOffset}," ++
    s!"\"start_addr_bytes\":{jsonOptNat d.startAddrBytes}," ++
    s!"\"status\":{jsonStr d.status}," ++
    s!"\"ok\":{d.ok}," ++
    s!"\"errors\":{jsonStrList d.errors.toList}," ++
    s!"\"source_file\":{jsonOptStr d.sourceFile}," ++
    s!"\"source_line\":{jsonOptNat d.sourceLine}" ++
    "}"
  let tmemJsons := k.tmemSites.toList.map fun tm =>
    "{" ++
    s!"\"pc\":{tm.pc}," ++
    s!"\"opcode\":{jsonStr tm.opcode}," ++
    s!"\"kind\":{jsonStr tm.kind}," ++
    s!"\"row\":{jsonOptNat tm.row}," ++
    s!"\"col\":{jsonOptNat tm.col}," ++
    s!"\"cols\":{tm.cols}," ++
    s!"\"in_bounds\":{jsonOptBool tm.inBounds}," ++
    s!"\"wait_hazard\":{tm.waitHazard}," ++
    s!"\"ok\":{tm.ok}," ++
    s!"\"errors\":{jsonStrList tm.errors.toList}," ++
    s!"\"source_file\":{jsonOptStr tm.sourceFile}," ++
    s!"\"source_line\":{jsonOptNat tm.sourceLine}" ++
    "}"
  let gJsons := k.globalSites.toList.map fun g =>
    "{" ++
    s!"\"pc\":{g.pc}," ++
    s!"\"opcode\":{jsonStr g.opcode}," ++
    s!"\"is_store\":{g.isStore}," ++
    s!"\"bytes_per_lane\":{g.bytesPerLane}," ++
    s!"\"in_loop\":{g.inLoop}," ++
    s!"\"resolved\":{g.resolved}," ++
    s!"\"distinct_sectors\":{g.distinctSectors}," ++
    s!"\"optimal_sectors\":{g.optimalSectors}," ++
    s!"\"coalesced\":{g.coalesced}," ++
    s!"\"source_file\":{jsonOptStr g.sourceFile}," ++
    s!"\"source_line\":{jsonOptNat g.sourceLine}" ++
    "}"
  let st := k.stats
  let opsB32 := st.lds32 + st.sts32
  let opsB64 := st.lds64 + st.sts64
  let opsB128 := st.lds128 + st.sts128 + st.ldsm + st.stsm + st.ldgsts
  let spillOps := st.ldlSpills + st.stlSpills
  let resolvedConcrete := k.sites.size - k.unresolvedSites
  let totalSmemSites := k.sites.size + k.parametricSites.size
  let resolvedTotal := resolvedConcrete + k.parametricSites.size
  let covJson := ({
    sitesTotal := totalSmemSites,
    sitesModeled := resolvedTotal,
    sitesUnresolved := k.unresolvedSites,
    unmodeledOps := 0,
    addrIrCertStatus := k.addrIrCertStatus,
    barrierCertStatus := k.barrierCertStatus
  } : CertCoverage).toJson
  let boundaryJson := jsonVerificationBoundary
    ["layout_bank_conflicts", "alignment", "write_race_idempotence", "known_bits_predicates", "tma_alignment", "wgmma_umma_descriptors", "tmem_bounds", "parametric_periodicity", "int_range_address_overflow_shift_ub", "loop_war_races"]
    ["hot_loop_ldl_stl_spills", "lds64_split_detection", "global_devectorization", "numeric_slowpath", "accidental_fp64", "hot_int_div", "fp16_devectorization", "opcode_histograms", "parametric_int32_offset_overflow"]
  let statsJson :=
    "{" ++
    s!"\"lds_32\":{st.lds32},\"lds_64\":{st.lds64},\"lds_128\":{st.lds128}," ++
    s!"\"sts_32\":{st.sts32},\"sts_64\":{st.sts64},\"sts_128\":{st.sts128}," ++
    s!"\"ldsm\":{st.ldsm},\"stsm\":{st.stsm},\"ldgsts\":{st.ldgsts},\"atoms\":{st.atoms}," ++
    s!"\"ldg_narrow\":{st.ldgNarrow},\"ldg_32\":{st.ldg32},\"ldg_64\":{st.ldg64},\"ldg_128\":{st.ldg128}," ++
    s!"\"stg_narrow\":{st.stgNarrow},\"stg_32\":{st.stg32},\"stg_64\":{st.stg64},\"stg_128\":{st.stg128}," ++
    s!"\"global_devec_bursts\":{st.globalDevecBursts},\"global_devec_hot_bursts\":{st.globalDevecHotBursts}," ++
    s!"\"ldl_spills\":{st.ldlSpills},\"stl_spills\":{st.stlSpills},\"hot_spills\":{st.hotSpills}," ++
    s!"\"hot_numeric_slowpaths\":{st.hotNumericSlowpaths},\"hot_accidental_fp64\":{st.hotAccidentalFp64}," ++
    s!"\"hot_int_div\":{st.hotIntDivOps},\"hot_fp16_scalar_ops\":{st.hotFp16ScalarOps}," ++
    s!"\"mufu\":{st.mufuOps},\"local_calls\":{st.localCalls},\"mma\":{st.mmaOps},\"tma\":{st.tmaOps},\"tmem\":{st.tmemOps}" ++
    "}"
  let sitesArr := "[" ++ String.intercalate "," siteJsons ++ "]"
  let paramArr := "[" ++ String.intercalate "," paramJsons ++ "]"
  let overflowArr := "[" ++ String.intercalate "," (k.overflowFindings.toList.map jsonOverflowFinding) ++ "]"
  let loopWarArr := "[" ++ String.intercalate "," (k.loopWarFindings.toList.map jsonLoopWarFinding) ++ "]"
  let loopWarErrs := k.loopWarFindings.toList.map fun lw =>
    s!"LOOP-WAR-RACE pc=0x{toHexStr lw.readPc} ({lw.readLoc}): `{lw.readOp}` at end of loop (hdr pc=0x{toHexStr lw.hdrPc}) races across back-edge with `{lw.writeOp}` at pc=0x{toHexStr lw.writePc} ({lw.writeLoc}) on `{lw.baseSym}` bytes [{lw.overlapLo}, {lw.overlapHi}) without trailing `BAR.SYNC 0x0` (proved by `BarrierSoundness.checkLoopWarRaceFree_false_implies_race`)"
  let allErrs := errList ++ loopWarErrs
  return "{" ++
    s!"\"name\":{jsonStr k.name}," ++
    s!"\"arch\":{jsonStr k.arch}," ++
    s!"\"ok\":{allErrs.isEmpty}," ++
    s!"\"total_instrs\":{k.totalInstrs}," ++
    s!"\"conflicts\":{k.conflictSites}," ++
    s!"\"hot_conflicts\":{hotConflicts}," ++
    s!"\"hot_spills\":{st.hotSpills}," ++
    s!"\"hot_numeric_slowpaths\":{st.hotNumericSlowpaths}," ++
    s!"\"hot_accidental_fp64\":{st.hotAccidentalFp64}," ++
    s!"\"hot_int_div\":{st.hotIntDivOps}," ++
    s!"\"hot_fp16_scalar_ops\":{st.hotFp16ScalarOps}," ++
    s!"\"global_devec_bursts\":{st.globalDevecBursts}," ++
    s!"\"verification_boundary\":{boundaryJson}," ++
    s!"\"cert_coverage\":{covJson}," ++
    s!"\"conflict_sites\":{k.conflictSites}," ++
    s!"\"unresolved_sites\":{k.unresolvedSites}," ++
    s!"\"error_sites\":{k.errorSites}," ++
    s!"\"smem_sites_total\":{totalSmemSites}," ++
    s!"\"smem_sites_sliced\":{resolvedConcrete}," ++
    s!"\"resolved_sites\":{resolvedTotal}," ++
    s!"\"smem_sites_bank_conflicts\":{k.conflictSites}," ++
    s!"\"smem_sites_hot_loop_conflicts\":{hotConflicts}," ++
    s!"\"smem_ops_b32\":{opsB32}," ++
    s!"\"smem_ops_b64\":{opsB64}," ++
    s!"\"smem_ops_b128\":{opsB128}," ++
    s!"\"local_spill_ops\":{spillOps}," ++
    s!"\"errors\":{jsonStrList allErrs}," ++
    s!"\"stats\":{statsJson}," ++
    s!"\"sites\":{sitesArr}," ++
    s!"\"parametric_sites\":{paramArr}," ++
    s!"\"global_sites\":[{String.intercalate "," gJsons}]," ++
    s!"\"tma_sites\":[{String.intercalate "," tmaJsons}]," ++
    s!"\"descriptor_sites\":[{String.intercalate "," descJsons}]," ++
    s!"\"tmem_sites\":[{String.intercalate "," tmemJsons}]," ++
    s!"\"overflow_findings\":{overflowArr}," ++
    s!"\"loop_war_findings\":{loopWarArr}," ++
    s!"\"warnings\":{jsonStrList k.warnings.toList}" ++
    "}"


end TileCert.Isa
