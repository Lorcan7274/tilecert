/-
  TileCert/Isa/Ptx/Audit.lean — Whole-kernel and whole-module NVPTX auditor.
-/
import TileCert.Isa.NumericLint
import TileCert.Isa.BarrierSoundness
import TileCert.Isa.Ptx.Descriptors
import TileCert.Isa.Ptx.Overflow
import TileCert.Isa.Ptx.LoopWar

namespace TileCert.Isa

open TileCert.Hardware

structure PtxParamSiteResult where
  pc              : Nat
  opcode          : String
  accessBytes     : Nat
  accessWidth     : AccessWidth
  isStore         : Bool
  activeMask      : Nat
  activeLanes     : Nat
  inLoop          : Bool
  paramName       : String
  modulus         : Nat
  alignStep       : Nat
  verdict         : ParamVerdict
  precondition    : String
  goodResidues    : List Nat
  badResidues     : List Nat
  worstWay        : Nat
  worstWitness    : Option Nat
  sourceFile      : Option String := none
  sourceLine      : Option Nat := none
  kind            : AccessKind := .load
  affineColBase?    : Option (Nat × Nat) := none
  sampleGoodAddrs?  : Option (Nat × Array Nat) := none
  periodicityProved : Bool := true
  param2Name        : Option String := none
  alignStep2        : Nat := 1
  proofMethod       : String := "periodic_exact"
  bvCertExpr?       : Option String := none
  forceCompacted    : Bool := false
  deriving Repr

/-- Find the largest alignment divisor `s ∈ [16, 8, 4, 2, 1]` that divides EVERY aligned
    residue `r ∈ [0, min 128 period)` (returning `1` if no non-trivial divisor divides all
    aligned residues). Unlike single-witness probing, this can never skip aligned residues
    outside a single subgroup (e.g. `u = 3`). -/
private def findExactAlignStep (period : Nat) (alignedAt : Nat → Bool) : Nat := Id.run do
  let lim := max 1 (min 128 period)
  let mut anyAl := false
  let mut g : Nat := 16
  for r in [0:lim] do
    if alignedAt (period + r) then
      anyAl := true
      if r > 0 then g := Nat.gcd g r
  if !anyAl then return 1
  for s in ([16, 8, 4, 2, 1] : List Nat) do
    if g % s == 0 then return s
  return 1

structure PtxKernelResult where
  name                 : String
  arch                 : String
  ptxLines             : Nat
  staticSmemBytes      : Nat
  localSpillOps        : Nat
  ldmatrixOps          : Nat
  stmatrixOps          : Nat
  wgmmaOps             : Nat
  wgmmaDescsChecked    : Nat := 0
  wgmmaDescsInvalid    : Nat := 0
  wgmmaDescReports     : Array PtxWgmmaDescResult := #[]
  tcgen05MmaOps        : Nat
  ummaDescsChecked     : Nat := 0
  ummaDescsInvalid     : Nat := 0
  ummaDescReports      : Array PtxUmmaDescResult := #[]
  tmaOps               : Nat
  tmemAllocCols        : Option Nat
  smemSitesTotal       : Nat
  smemSitesSliced      : Nat
  smemSitesBcf         : Nat
  smemSitesConf        : Nat
  smemSitesHotConf     : Nat
  maskedSites          : Nat
  sites                : Array PtxSiteResult
  errors               : Array String
  warnings             : Array String
  smemBoundsViolations : Nat := 0
  smemUninitReads      : Nat := 0
  globalMemOps         : Nat := 0
  sharedMemOps         : Nat := 0
  tmemCtaGroups        : Array String := #[]
  tmemMaxRowEnd        : Nat := 0
  tmemMaxColEnd        : Nat := 0
  smemAtomicOps        : Nat := 0
  smemAtomicContention : Nat := 0
  hotAccidentalFp64    : Nat := 0
  hotIntDivOps         : Nat := 0
  hotFp16ScalarOps     : Nat := 0
  smemLayoutConflicts  : Nat := 0
  unresolvedGenericMemOps : Nat := 0
  globalSitesTotal     : Nat := 0
  globalSitesSliced    : Nat := 0
  globalSitesUncoalesced : Nat := 0
  globalSites          : Array PtxGlobalSiteResult := #[]
  assumptions          : Array String := #[]
  constAssumptions     : List (String × Nat) := []
  alignedAssumptions   : List (String × Nat) := []
  totalSmemWavefronts  : Nat := 0
  smemOpsB32           : Nat := 0
  smemOpsB64           : Nat := 0
  smemOpsB128          : Nat := 0
  ptxasFusedGroups     : Nat := 0
  parametricSites      : Array PtxParamSiteResult := #[]
  overflowFindings     : Array IsaOverflowFinding := #[]
  verifiedAddressBounds   : Array VerifiedAddressBound := #[]
  verifiedAddrIr          : List AddrIrInstr := []
  addrIrCertStatus        : String := "none"
  verifiedBarrierNumWarps : Nat := 1
  verifiedBarrierOps      : List BarrierOp := []
  barrierCertStatus       : String := "none"
  loopWarFindings         : Array LoopWarFinding := #[]
  deriving Repr

private def extractContiguousRanges (loBound hiBound : Nat) (touched : Array Bool)
    (maxRanges : Nat := 4) : Array (Nat × Nat) := Id.run do
  let n := min hiBound touched.size
  let mut out : Array (Nat × Nat) := #[]
  let mut i := loBound
  while i < n && out.size < maxRanges do
    if touched[i]! then
      let start := i
      while i < n && touched[i]! do
        i := i + 1
      out := out.push (start, i)
    else
      i := i + 1
  return out

def smemLimitForArch (arch : String) : Nat :=
  let a := arch.toLower
  if hasSub a "90" || hasSub a "100" || hasSub a "101" || hasSub a "103" ||
     hasSub a "107" || hasSub a "110" || hasSub a "thor" then 228 * 1024
  else if hasSub a "86" || hasSub a "87" || hasSub a "89" || hasSub a "120" || hasSub a "121" then 100 * 1024
  else 164 * 1024

/-- Audit one parsed NVPTX `.entry` kernel natively in Lean 4 (zero Python). -/
def auditPtxKernel (k : ParsedPtxKernel) (arch : String := "sm_100a")
    (maxSmemSites : Nat := 512) (alignedArgs : List (String × Nat) := [])
    (constArgs : List (String × Nat) := []) (checkOverflow : Bool := true)
    (checkLint : Bool := false) : PtxKernelResult := Id.run do
  let smemLimit := smemLimitForArch arch
  let aLow := arch.toLower
  let isSm100 := hasSub aLow "100" || hasSub aLow "103"
  let isSm120 := hasSub aLow "120" || hasSub aLow "121"
  let isPreSm90 := hasSub aLow "70" || hasSub aLow "75" || hasSub aLow "80" || hasSub aLow "86" || hasSub aLow "87" || hasSub aLow "89"

  let mut localSpills := 0
  let mut ldmOps := 0
  let mut stmOps := 0
  let mut b256SmemOps := 0
  let mut b256GlobalOps := 0
  let mut wgmmaOps := 0
  let mut tc05MmaOps := 0
  let mut mmaSyncOps := 0
  let mut tmaOps := 0
  let mut globalMemOps := 0
  let mut sharedMemOps := 0
  let mut hasAsyncDma := false
  let mut hasAnySmemStore := false
  let mut tmemAllocs : Array Nat := #[]
  let mut tmemAllocCols1 : Array Nat := #[]
  let mut tmemDeallocCols1 : Array Nat := #[]
  let mut tmemAllocCols2 : Array Nat := #[]
  let mut tmemDeallocCols2 : Array Nat := #[]
  let mut hasAlloc1 := false
  let mut hasDealloc1 := false
  let mut hasOp1 := false
  let mut hasAlloc2 := false
  let mut hasDealloc2 := false
  let mut hasOp2 := false
  let mut regConstVal : Std.HashMap String Nat := {}
  let mut regConstColOff : Std.HashMap String Nat := {}
  let mut regConstRowMax : Std.HashMap String Nat := {}
  let mut regShl16 : Std.HashMap String Bool := {}
  let mut storePacks : Array TmemPacking := #[]
  let mut loadPacks : Array TmemPacking := #[]
  let mut storeCols := 0
  let mut loadCols := 0
  let mut maxEndCol := 0
  let mut maxEndRow := 0
  let mut hasTmemSt := false
  let mut hasTmemLd := false
  let mut syncState : TmemSyncState := {}
  let mut syncErrors : Array String := #[]

  let hasTcgen05 := k.insts.any fun ins => !ins.isLabel && ins.opcode.startsWith "tcgen05."

  let resolveConst? (tok : String) (consts : Std.HashMap String Nat) : Option Nat :=
    let t := trimS tok
    match parseNatHexDec? t with
    | some n => some n
    | none => consts[t]?

  for ins in k.insts do
    if ins.isLabel then
      -- Reset intra-block pendingSt hazard tracking across basic-block boundaries
      -- (warp-specialized PTX kernels place producer/epilogue warps in separate blocks).
      if hasTcgen05 then
        syncState := { syncState with pendingSt := false, pendingLd := false }
      continue
    let op := ins.opcode
    if hasTcgen05 && (op.startsWith "bra" || op == "ret" || op.startsWith "ret." || op == "exit") then
      syncState := { syncState with pendingSt := false, pendingLd := false }
    if op.startsWith "ld.local" || op.startsWith "st.local" then localSpills := localSpills + 1
    if op.startsWith "ldmatrix." then ldmOps := ldmOps + 1
    if op.startsWith "stmatrix." then stmOps := stmOps + 1
    if op.startsWith "ld.global" || op.startsWith "st.global" ||
       op.startsWith "ld.volatile.global" || op.startsWith "st.volatile.global" ||
       op.startsWith "cp.async" then
      globalMemOps := globalMemOps + 1
    if isExplicitSmemLoad op || isExplicitSmemStore op || isExplicitSmemAtomic op || isCpAsyncSmem op then
      sharedMemOps := sharedMemOps + 1
    if isExplicitSmemStore op || isExplicitSmemAtomic op then
      hasAnySmemStore := true
    if op.startsWith "cp.async" || op.startsWith "tcgen05." || op.startsWith "wgmma." ||
       op.startsWith "mbarrier." || op.startsWith "call" then
      hasAsyncDma := true
    if (op.startsWith "ld.shared" || op.startsWith "ld.volatile.shared" ||
        op.startsWith "st.shared" || op.startsWith "st.volatile.shared") && ptxAccessBytes op ≥ 32 then
      b256SmemOps := b256SmemOps + 1
    if (op.startsWith "ld.global" || op.startsWith "ld.volatile.global" ||
        op.startsWith "st.global" || op.startsWith "st.volatile.global") && ptxAccessBytes op ≥ 32 then
      b256GlobalOps := b256GlobalOps + 1
    if op.startsWith "wgmma.mma_async" then wgmmaOps := wgmmaOps + 1
    if hasTcgen05 && op.startsWith "tcgen05.mma." then tc05MmaOps := tc05MmaOps + 1
    if op.startsWith "mma.sync" then mmaSyncOps := mmaSyncOps + 1
    if op.startsWith "cp.async.bulk.tensor" then tmaOps := tmaOps + 1

    -- Track 32-bit integer constants & 2D TMEM `(row << 16 | col)` register bounds (Blackwell `tcgen05` only)
    if !hasTcgen05 then continue
    if let some dRaw := ins.dst then
      let d := trimS dRaw
      if op == "mov.b32" || op == "mov.u32" || op == "mov.s32" then
        if ins.srcs.size ≥ 1 then
          let s0 := trimS ins.srcs[0]!
          if let some cv := resolveConst? s0 regConstVal then
            regConstVal := regConstVal.insert d cv
            regConstColOff := regConstColOff.insert d (tmemAddrCol cv)
            regConstRowMax := regConstRowMax.insert d (tmemAddrRow cv)
            regShl16 := regShl16.erase d
          else
            regConstVal := regConstVal.erase d
            if let some c0 := regConstColOff[s0]? then
              regConstColOff := regConstColOff.insert d c0
            else regConstColOff := regConstColOff.erase d
            if let some r0 := regConstRowMax[s0]? then
              regConstRowMax := regConstRowMax.insert d r0
            else regConstRowMax := regConstRowMax.erase d
            if regShl16.getD s0 false then
              regShl16 := regShl16.insert d true
            else regShl16 := regShl16.erase d
      else if op == "shl.b32" && ins.srcs.size ≥ 2 then
        regConstVal := regConstVal.erase d
        let s0 := trimS ins.srcs[0]!
        if parseNatHexDec? ins.srcs[1]! == some 16 then
          regConstColOff := regConstColOff.insert d 0
          if let some cv := resolveConst? s0 regConstVal then
            regConstRowMax := regConstRowMax.insert d (cv % 65536)
            regShl16 := regShl16.erase d
          else
            regConstRowMax := regConstRowMax.erase d
            regShl16 := regShl16.insert d true
        else
          regConstColOff := regConstColOff.erase d
          regConstRowMax := regConstRowMax.erase d
          regShl16 := regShl16.erase d
      else if op == "and.b32" && ins.srcs.size ≥ 2 then
        regConstVal := regConstVal.erase d
        let s0 := trimS ins.srcs[0]!
        if let some mask := resolveConst? ins.srcs[1]! regConstVal then
          let mRow := tmemAddrRow mask
          let mCol := tmemAddrCol mask
          -- Only narrow a known row bound, or bound a dynamic `shl 16` warp row when
          -- the mask explicitly caps row < 128; ignore wide alignment masks like
          -- `(%tid.x << 16) & 0x03E00000` (mRow=992) emitted by nvcc for `tid.x & ~31`.
          if let some r0 := regConstRowMax[s0]? then
            regConstRowMax := regConstRowMax.insert d (min r0 mRow)
          else if regShl16.getD s0 false && mRow < SM100_MAX_TMEM_ROWS then
            regConstRowMax := regConstRowMax.insert d mRow
          else
            regConstRowMax := regConstRowMax.erase d
          if mCol == 0 then
            regConstColOff := regConstColOff.insert d 0
          else if let some c0 := regConstColOff[s0]? then
            regConstColOff := regConstColOff.insert d (min c0 mCol)
          else
            regConstColOff := regConstColOff.erase d
        else
          regConstRowMax := regConstRowMax.erase d
          regConstColOff := regConstColOff.erase d
        regShl16 := regShl16.erase d
      else if (op == "add.s32" || op == "add.u32" || op == "or.b32") && ins.srcs.size ≥ 2 then
        regConstVal := regConstVal.erase d
        regShl16 := regShl16.erase d
        let s0 := trimS ins.srcs[0]!
        let s1 := trimS ins.srcs[1]!
        if let some iv := resolveConst? s1 regConstVal then
          let isSelf := s0 == d
          if !isSelf then
            let baseC := regConstColOff.getD s0 0
            let addC := tmemAddrCol iv
            let baseR := regConstRowMax.getD s0 0
            let addR := tmemAddrRow iv
            let newC := if op == "or.b32" then baseC ||| addC else baseC + addC
            let newR := if op == "or.b32" then baseR ||| addR else baseR + addR
            if regConstColOff.contains s0 || addC > 0 then
              regConstColOff := regConstColOff.insert d newC
            if regConstRowMax.contains s0 || addR > 0 then
              regConstRowMax := regConstRowMax.insert d newR
          else
            -- Self-incrementing register (e.g. loop IV): do not accumulate unboundedly
            regConstColOff := regConstColOff.erase d
            regConstRowMax := regConstRowMax.erase d
        else if s0 != d && s1 != d then
          -- Combine e.g. `add.s32 %r251, %r669, %r673` where %r673 holds masked warp row `(tid<<16)&0x600000`
          if regConstRowMax.contains s0 || regConstRowMax.contains s1 then
            let r0 := regConstRowMax.getD s0 0
            let r1 := regConstRowMax.getD s1 0
            regConstRowMax := regConstRowMax.insert d (if op == "or.b32" then r0 ||| r1 else r0 + r1)
          else
            regConstRowMax := regConstRowMax.erase d
          if regConstColOff.contains s0 && regConstColOff.contains s1 then
            let c0 := regConstColOff.getD s0 0
            let c1 := regConstColOff.getD s1 0
            regConstColOff := regConstColOff.insert d (if op == "or.b32" then c0 ||| c1 else c0 + c1)
          else
            regConstColOff := regConstColOff.erase d
        else
          regConstColOff := regConstColOff.erase d
          regConstRowMax := regConstRowMax.erase d
      else
        -- Any other write to `d` (e.g. `ld.shared.u32 %r669, [tmem_base]`) clears stale constants
        regConstVal := regConstVal.erase d
        regConstColOff := regConstColOff.erase d
        regConstRowMax := regConstRowMax.erase d
        regShl16 := regShl16.erase d

    -- Track Blackwell `tcgen05` `cta_group::{1,2}` lifecycle & synchronization events
    let isGrp1 := hasSub op ".cta_group::1"
    let isGrp2 := hasSub op ".cta_group::2"
    if op.startsWith "tcgen05.alloc" then
      if isGrp1 then hasAlloc1 := true
      if isGrp2 then hasAlloc2 := true
      let (st', _) := stepTmemSync syncState .alloc
      syncState := st'
      if ins.srcs.size ≥ 2 then
        if let some n := resolveConst? ins.srcs[1]! regConstVal then
          tmemAllocs := tmemAllocs.push n
          if isGrp1 && !tmemAllocCols1.contains n then tmemAllocCols1 := tmemAllocCols1.push n
          if isGrp2 && !tmemAllocCols2.contains n then tmemAllocCols2 := tmemAllocCols2.push n
    if op.startsWith "tcgen05.dealloc" then
      if isGrp1 then hasDealloc1 := true
      if isGrp2 then hasDealloc2 := true
      let (st', err?) := stepTmemSync syncState .dealloc
      syncState := st'
      -- Only flag intra-block unwaited `tcgen05.st` before `dealloc` (missing alloc is checked globally below)
      if let some em := err? then
        if hasSub em "wait::st" then
          syncErrors := syncErrors.push em
      if ins.srcs.size ≥ 2 then
        if let some n := resolveConst? ins.srcs[1]! regConstVal then
          if isGrp1 && !tmemDeallocCols1.contains n then tmemDeallocCols1 := tmemDeallocCols1.push n
          if isGrp2 && !tmemDeallocCols2.contains n then tmemDeallocCols2 := tmemDeallocCols2.push n
    if op.startsWith "tcgen05.mma." || op.startsWith "tcgen05.cp." ||
       op.startsWith "tcgen05.commit." || op.startsWith "tcgen05.relinquish" then
      if isGrp1 then hasOp1 := true
      if isGrp2 then hasOp2 := true
    if op.startsWith "tcgen05.wait::ld" then
      let (st', _) := stepTmemSync syncState .waitLd
      syncState := st'
    if op.startsWith "tcgen05.wait::st" then
      let (st', _) := stepTmemSync syncState .waitSt
      syncState := st'
    if op.startsWith "tcgen05.fence::before_thread_sync" then
      let (st', _) := stepTmemSync syncState .fenceBeforeSync
      syncState := st'
    if op.startsWith "tcgen05.fence::after_thread_sync" then
      let (st', _) := stepTmemSync syncState .fenceAfterSync
      syncState := st'

    if op.startsWith "tcgen05.cp." then
      if let some cpCols := parseTmemCpCols? op then
        let colOff :=
          match ins.srcs.find? (fun s => (trimS s).startsWith "[") with
          | some tok =>
              let (br, bo) := parseAddrBracket tok
              let base := regConstColOff.getD br 0
              let sum : Int := Int.ofNat base + bo
              if sum > 0 then sum.toNat else 0
          | none => 0
        maxEndCol := max maxEndCol (colOff + cpCols)
    if (op.startsWith "tcgen05.ld." || op.startsWith "tcgen05.st.") && hasSub op ".b32" then
      if let (some shp, some mult) := (parseTmemShape? op, parseTmemMult? op) then
        let isSt := op.startsWith "tcgen05.st."
        let (st', _) := stepTmemSync syncState (if isSt then .st else .ld)
        syncState := st'
        let packing : TmemPacking :=
          if hasSub op ".pack::16b" || hasSub op ".unpack::16b" then .sparse16b else .packed
        let cols := tmemColsPerInstr shp mult packing
        let addrSrc? := ins.srcs.find? (fun s => (trimS s).startsWith "[")
        let (rowOff, colOff) :=
          match addrSrc? with
          | some tok =>
              let (br, bo) := parseAddrBracket tok
              let baseC := regConstColOff.getD br 0
              let baseR := regConstRowMax.getD br 0
              let sumC : Int := Int.ofNat baseC + bo
              (baseR, if sumC > 0 then sumC.toNat else 0)
          | none => (0, 0)
        maxEndCol := max maxEndCol (colOff + cols)
        maxEndRow := max maxEndRow (rowOff + shp.datapathRows)
        if isSt then
          hasTmemSt := true
          storeCols := storeCols + cols
          if !storePacks.contains packing then storePacks := storePacks.push packing
        else
          hasTmemLd := true
          loadCols := loadCols + cols
          if !loadPacks.contains packing then loadPacks := loadPacks.push packing

  let allocCols? : Option Nat :=
    if tmemAllocs.isEmpty then none else some (tmemAllocs.foldl max 0)

  let ctaSummary : TmemCtaGroupSummary := {
    hasAlloc1 := hasAlloc1, hasDealloc1 := hasDealloc1, hasOp1 := hasOp1,
    hasAlloc2 := hasAlloc2, hasDealloc2 := hasDealloc2, hasOp2 := hasOp2,
    allocCols1 := tmemAllocCols1.toList, deallocCols1 := tmemDeallocCols1.toList,
    allocCols2 := tmemAllocCols2.toList, deallocCols2 := tmemDeallocCols2.toList
  }
  let mut tmemCtaGroups : Array String := #[]
  if hasAlloc1 || hasDealloc1 || hasOp1 then tmemCtaGroups := tmemCtaGroups.push "cta_group::1"
  if hasAlloc2 || hasDealloc2 || hasOp2 then tmemCtaGroups := tmemCtaGroups.push "cta_group::2"

  let mut errors : Array String := #[]
  let mut warnings : Array String := #[]
  for se in syncErrors do
    errors := errors.push se
  if !checkTmemCtaGroupConsistent ctaSummary then
    if hasOp1 && !hasAlloc1 then
      errors := errors.push "tcgen05 cta_group::1 op without matching tcgen05.alloc.cta_group::1"
    if hasAlloc1 && !hasDealloc1 then
      errors := errors.push "tcgen05.alloc.cta_group::1 without matching tcgen05.dealloc.cta_group::1"
    if hasOp2 && !hasAlloc2 then
      errors := errors.push "tcgen05 cta_group::2 op without matching tcgen05.alloc.cta_group::2"
    if hasAlloc2 && !hasDealloc2 then
      errors := errors.push "tcgen05.alloc.cta_group::2 without matching tcgen05.dealloc.cta_group::2"
    if !tmemAllocCols1.isEmpty then
      for dc in tmemDeallocCols1 do
        if !tmemAllocCols1.contains dc then
          errors := errors.push s!"tcgen05.dealloc.cta_group::1 frees {dc} cols not matching alloc {tmemAllocCols1.toList}"
    if !tmemAllocCols2.isEmpty then
      for dc in tmemDeallocCols2 do
        if !tmemAllocCols2.contains dc then
          errors := errors.push s!"tcgen05.dealloc.cta_group::2 frees {dc} cols not matching alloc {tmemAllocCols2.toList}"
  let perInstrOnly := tc05MmaOps > 0
  let packMismatch := hasTmemSt && hasTmemLd && (storePacks != loadPacks)
  if packMismatch then
    if !perInstrOnly then
      errors := errors.push "tcgen05 st/ld packing mismatch"
    else
      warnings := warnings.push "tcgen05 st/ld packing differs (verify st=A-operand vs ld=FP16-D-accumulator)"
  if hasTmemSt && hasTmemLd && storeCols != loadCols && !perInstrOnly then
    errors := errors.push s!"TMEM column-span mismatch: store spans {storeCols} cols vs load spans {loadCols} cols"
  for ac in tmemAllocs do
    if ac > SM100_MAX_TMEM_COLS then
      errors := errors.push s!"tcgen05.alloc requests {ac} cols > SM100 hardware limit 512"
    else if !validTmemAllocCols ac then
      errors := errors.push s!"tcgen05.alloc requests {ac} cols (must be power-of-2 in 32/64/128/256/512)"
  if maxEndRow > SM100_MAX_TMEM_ROWS then
    errors := errors.push s!"TMEM 2D row OOB: row_end={maxEndRow} exceeds SM100 hardware limit 128"
  if maxEndCol > SM100_MAX_TMEM_COLS then
    errors := errors.push s!"TMEM per-instruction OOB: col_end={maxEndCol} exceeds SM100 hardware limit 512"
  if let some ac := allocCols? then
    if maxEndCol > ac then
      errors := errors.push s!"TMEM per-instruction OOB: col_end={maxEndCol} > alloc_cols={ac}"
    if !perInstrOnly then
      if storeCols > ac then errors := errors.push s!"TMEM store OOB: spans {storeCols} cols > alloc_cols={ac}"
      if loadCols > ac then errors := errors.push s!"TMEM load OOB: spans {loadCols} cols > alloc_cols={ac}"
  if k.staticSmem > smemLimit then
    errors := errors.push s!"static .shared {k.staticSmem}B exceeds {arch} SMEM capacity {smemLimit}B"
  if isSm120 && (tc05MmaOps > 0 || !tmemAllocs.isEmpty || hasTmemSt || hasTmemLd) then
    errors := errors.push s!"tcgen05 / TMEM instructions are unsupported on {arch} (GeForce Blackwell); requires datacenter sm_100a"
  if b256SmemOps > 0 then
    errors := errors.push s!"ld/st.shared.b256 / .v8.b32 instructions are unsupported on {arch} (PTX 8.8 256-bit load/store requires .global state space)"
  if !(isSm100 || isSm120) && b256GlobalOps > 0 then
    errors := errors.push s!"ld/st.global 256-bit (.v8.b32 / .v4.b64) instructions are unsupported on {arch}; requires Blackwell sm_100+/sm_120 (PTX 8.8)"
  if isPreSm90 && (tmaOps > 0 || wgmmaOps > 0 || tc05MmaOps > 0 || !tmemAllocs.isEmpty) then
    errors := errors.push s!"TMA / wgmma / tcgen05 instructions are unsupported on {arch} (requires sm_90a+)"
  if wgmmaOps > 0 && !(arch.toLower.startsWith "sm_90") && !isPreSm90 then
    errors := errors.push s!"wgmma.mma_async instructions are Hopper-only (unsupported on {arch}; requires sm_90a)"
  if wgmmaOps > 0 || tc05MmaOps > 0 then
    if let some ma := k.minLargeAlign then
      if ma < 128 then
        warnings := warnings.push s!"MMA kernel has large static .shared buffer with align={ma}B < 128B (verify swizzle alignment)"
  if localSpills > 0 then
    warnings := warnings.push s!"{localSpills} local-memory spill ops (ld.local/st.local)"

  -- CFG-aware SMEM symbolic slicing + Lean MaskedBankConflictFree + Bounds + Uninit-Read verification
  let cfg := buildPtxCfg k
  -- Opt-in static PTX numeric lowering lints (delegated to TileCert.Isa.NumericLint, `--lint`)
  let mut hotPtxIntDiv : Nat := 0
  let mut ptxAccFp64Cnt : Nat := 0
  let mut ptxFp16DevecCnt : Nat := 0
  if checkLint then
    let mut hasGlobalFp64 := TileCert.Isa.isLegitFp64KernelName k.name
    let mut hotPtxF32ToF64 : Nat := 0
    let mut hotPtxFp64Alu : Nat := 0
    let mut hotPtxF64ToF32 : Nat := 0
    let mut hotPtxFp16Scalar : Nat := 0
    let mut hotPtxFp16Packed : Nat := 0
    for pc in [0:k.insts.size] do
      let ins := k.insts[pc]!
      if ins.isLabel then continue
      let op := ins.opcode
      if (op.startsWith "ld.global" || op.startsWith "st.global") && op.endsWith ".f64" then
        hasGlobalFp64 := true
      let inLp := if pc < cfg.loopPcs.size then cfg.loopPcs[pc]! else false
      if !inLp then continue
      if op.startsWith "cvt." && op.endsWith ".f64.f32" then
        hotPtxF32ToF64 := hotPtxF32ToF64 + 1
      else if op.startsWith "cvt." && op.endsWith ".f32.f64" then
        hotPtxF64ToF32 := hotPtxF64ToF32 + 1
      else if (op.startsWith "add." || op.startsWith "sub." || op.startsWith "mul." ||
               op.startsWith "fma." || op.startsWith "div.") && op.endsWith ".f64" then
        hotPtxFp64Alu := hotPtxFp64Alu + 1
      else if (op.startsWith "div." || op.startsWith "rem.") &&
              (op.endsWith ".s32" || op.endsWith ".u32" || op.endsWith ".s64" || op.endsWith ".u64") then
        hotPtxIntDiv := hotPtxIntDiv + 1
      else if (op.startsWith "add." || op.startsWith "sub." || op.startsWith "mul." || op.startsWith "fma.") &&
              (op.endsWith ".f16" || op.endsWith ".bf16") then
        hotPtxFp16Scalar := hotPtxFp16Scalar + 1
      else if (op.startsWith "add." || op.startsWith "sub." || op.startsWith "mul." || op.startsWith "fma.") &&
              (op.endsWith ".f16x2" || op.endsWith ".bf16x2") then
        hotPtxFp16Packed := hotPtxFp16Packed + 1
    let (ptxNlCounts, ptxNlWarns) := TileCert.Isa.finalizeNumericLint
      hasGlobalFp64 "" 0 hotPtxF32ToF64 hotPtxFp64Alu hotPtxF64ToF32
      hotPtxIntDiv s!"{hotPtxIntDiv}x integer `div`/`rem` instruction(s)"
      hotPtxFp16Scalar hotPtxFp16Packed "FP16/BF16 ALU ops (`.f16`/`.bf16`) with 0 packed `.f16x2`/`.bf16x2` ops"
    warnings := warnings ++ ptxNlWarns
    ptxAccFp64Cnt := ptxNlCounts.hotAccidentalFp64
    ptxFp16DevecCnt := ptxNlCounts.hotFp16ScalarOps
  let loopIvs := detectLoopIvs k cfg
  let mut allDefs : Std.HashMap String (Array Nat) := {}
  for pc in [0:k.insts.size] do
    let ins := k.insts[pc]!
    if !ins.isLabel then
      if let some d0 := ins.dst then
        let d := trimS d0
        if d.contains '|' then
          for part in d.splitOn "|" do
            let p := trimS part
            if !p.isEmpty && p != "_" then
              let cur := allDefs.getD p #[]
              allDefs := allDefs.insert p (cur.push pc)
        else if let some elems := parsePtxRegTuple? d then
          for p in elems do
            if !p.isEmpty && p != "_" then
              let cur := allDefs.getD p #[]
              allDefs := allDefs.insert p (cur.push pc)
        else if !d.isEmpty then
          let cur := allDefs.getD d #[]
          allDefs := allDefs.insert d (cur.push pc)

  -- Target-buffer TMA alignment check: only flag static `.shared` buffers actually referenced by
  -- `cp.async.bulk.tensor` (or, if none resolve statically, only when ALL large `.shared` buffers
  -- in the kernel have `align < 16B`, avoiding false alarms on small `.align 1` scratch buffers).
  if tmaOps > 0 then
    let mut tmaBadAlign? : Option Nat := none
    let mut resolvedAnyTmaBuf := false
    for pcI in [0:k.insts.size] do
      let ins := k.insts[pcI]!
      if !ins.isLabel && ins.opcode.startsWith "cp.async.bulk.tensor" then
        let (sym?, _, _, _) := findSmemSymAndMultiWarp k cfg allDefs pcI
        if let some d := sym? then
          resolvedAnyTmaBuf := true
          if d.alignBytes < 16 then
            tmaBadAlign? := some (match tmaBadAlign? with | some m => min m d.alignBytes | none => d.alignBytes)
    match tmaBadAlign? with
    | some ba =>
        errors := errors.push s!"TMA target static .shared buffer has align={ba}B < 16B"
    | none =>
        if !resolvedAnyTmaBuf then
          let mut maxLargeAlign : Nat := 0
          let mut hasLarge := false
          for (_, d) in k.smemDecls.toList do
            if !d.isExtern && d.totalBytes ≥ 256 then
              hasLarge := true
              maxLargeAlign := max maxLargeAlign d.alignBytes
          if hasLarge && maxLargeAlign < 16 then
            errors := errors.push s!"TMA kernel has large static .shared buffer with align={maxLargeAlign}B < 16B"

  let mut hasExternSmem := false
  let mut totalLayoutBytes := k.staticSmem
  for (_, d) in k.smemDecls.toList do
    if d.isExtern then hasExternSmem := true
    else totalLayoutBytes := max totalLayoutBytes (d.baseOffset + d.totalBytes)

  if !hasAnySmemStore && !hasAsyncDma then
    for pcI in [0:k.insts.size] do
      let ins := k.insts[pcI]!
      if !ins.isLabel && isGenericMemOp ins.opcode then
        let op := ins.opcode
        if op.startsWith "st." || op.startsWith "atom." || op.startsWith "red." then
          if classifyGenericAddrSpace k cfg allDefs pcI == .shared then
            hasAnySmemStore := true
            break

  let explicitWarpsX? : Option Nat :=
    match ((lookupConstArg? constArgs "%ntid.x").orElse (fun _ => k.ntidX?)).orElse (fun _ => k.maxThreadsPerCta?) with
    | some nx => if nx > 0 then some (max 1 (min 32 ((nx + 31) / 32))) else none
    | none => none

  let trackUninit : Bool :=
    (!hasAsyncDma) && hasAnySmemStore && k.staticSmem > 0 &&
    totalLayoutBytes > 0 && totalLayoutBytes ≤ 65536
  -- Per-byte minimum warp index (`0..31`) that writes each SMEM byte (`999` = never written).
  -- Tracking `writtenMinWarp` lets us intersect store warp-bounds with load warp-bounds when
  -- `ntid.x` is unspecified (handling fully unrolled multi-warp stores with zero ad-hoc heuristics).
  let mut writtenMinWarp : Array Nat :=
    if trackUninit then Array.replicate totalLayoutBytes 999 else #[]
  let mut maxLegalWarps : Nat := explicitWarpsX?.getD 32
  let mut unknownStoreSeen := false
  let mut seenStore := false
  let mut seenBarrierAfterStore := false
  let mut barrierOps : Array BarrierOp := #[]
  let mut barrierTruncated := false

  let mmaOps := wgmmaOps + tc05MmaOps + mmaSyncOps
  let mut sitesTotal := 0
  let mut sitesSliced := 0
  let mut sitesBcf := 0
  let mut sitesConf := 0
  let mut sitesHotConf := 0
  let mut maskedSites := 0
  let mut smemBoundsViolations := 0
  let mut smemUninitReads := 0
  let mut smemAtomicOps := 0
  let mut smemAtomicContention := 0
  let mut smemLayoutConflicts := 0
  let mut unresolvedGenericMemOps := 0
  let mut globalSitesTotal := 0
  let mut globalSitesSliced := 0
  let mut globalSitesUncoalesced := 0
  let mut globalSites : Array PtxGlobalSiteResult := #[]
  let mut sites : Array PtxSiteResult := #[]
  let mut parametricSites : Array PtxParamSiteResult := #[]
  let mut bbMaskCache : Std.HashMap (Nat × Nat) Nat := {}
  let mut sliceDefMemo : Std.HashMap Nat (Array SymPtxExpr) := {}
  let mut lastSliceKey : Array Nat × Nat := (#[], 0)

  -- Precompute CFG skip-risk info for barrier certification:
  -- A `bar.sync 0` at `barPc` is control-dependent / skippable if any indirect branch (`brx.*`)
  -- exists, any early `ret`/`exit` occurs before `barPc`, or any `bra` before `barPc` jumps
  -- past `barPc` (or has an unresolved target).
  let mut hasAnyIndirectBranch := false
  let mut branchTargetsBeforeBar : Array (Nat × Option Nat) := #[]
  let mut exitPcs : Array Nat := #[]
  for bpc in [0:k.insts.size] do
    let bi := k.insts[bpc]!
    if !bi.isLabel then
      let bop := bi.opcode
      if bop.startsWith "brx" then
        hasAnyIndirectBranch := true
      else if bop == "ret" || bop.startsWith "ret." || bop == "exit" || bop.startsWith "exit." then
        exitPcs := exitPcs.push bpc
      else if bop.startsWith "bra" then
        let tgt? :=
          if bi.srcs.size ≥ 1 then resolvePtxLabel? k bpc (trimS bi.srcs[0]!)
          else none
        branchTargetsBeforeBar := branchTargetsBeforeBar.push (bpc, tgt?)

  let isBarrierSkippable (barPc : Nat) : Bool :=
    hasAnyIndirectBranch ||
    exitPcs.any (fun epc => epc < barPc) ||
    branchTargetsBeforeBar.any fun (bpc, tgt?) =>
      bpc < barPc &&
      match tgt? with
      | some tpc => tpc > barPc
      | none     => true

  for pcI in [0:k.insts.size] do
    let ins := k.insts[pcI]!
    if ins.isLabel then continue
    let op := ins.opcode
    if isFullCtaBarrierInst ins then
      if isBarrierSkippable pcI then
        -- A forward branch jumps over this `bar.sync 0` or an early exit precedes it:
        -- fail closed on the CTA barrier certificate.
        barrierTruncated := true
      if seenStore then
        seenBarrierAfterStore := true
        if barrierOps.size ≥ 64 then
          barrierTruncated := true
        else if barrierOps.back? != some .barrier then
          barrierOps := barrierOps.push .barrier
      continue
    if isCtaBarrierOpcode op then
      -- Counted (`bar.sync a, b`), named (`bar.sync 1`), or predicated (`@%p bar.sync 0`)
      -- barriers do NOT synchronize the full CTA; fail closed on the barrier certificate.
      barrierTruncated := true
      continue
    if isBarrierOpcode op then
      -- Non-CTA waits (`bar.arrive`, `cp.async.wait_group`/`wait_all`) do NOT synchronize
      -- other warps in the CTA, so never treat them as CTA-wide barriers.
      continue
    let mut siteKind? : Option AccessKind := none
    let mut isCpAsync := false
    if isExplicitSmemAtomic op then
      siteKind? := some .atomic
    else if isCpAsyncSmem op then
      siteKind? := some .store
      isCpAsync := true
      -- `cp.async` writes are asynchronous until `cp.async.wait_*` + `bar.sync`; do not
      -- certify synchronous barrier-init traces when asynchronous copies are present.
      barrierTruncated := true
    else if isExplicitSmemStore op then
      siteKind? := some .store
    else if isExplicitSmemLoad op then
      siteKind? := some .load
    else if isGenericMemOp op then
      match classifyGenericAddrSpace k cfg allDefs pcI with
      | .shared =>
          sharedMemOps := sharedMemOps + 1
          if op.startsWith "atom." || op.startsWith "red." then
            siteKind? := some .atomic
          else if op.startsWith "st." then
            siteKind? := some .store
          else
            siteKind? := some .load
      | .nonShared => pure ()
      | .unresolved =>
          unresolvedGenericMemOps := unresolvedGenericMemOps + 1
          if trackUninit && (op.startsWith "st." || op.startsWith "atom." || op.startsWith "red.") then
            seenStore := true
            unknownStoreSeen := true
    let some kind := siteKind? | continue
    if kind == .atomic then
      smemAtomicOps := smemAtomicOps + 1
    let isSt := kind == .store
    let writesSmem := kind == .store || kind == .atomic
    sitesTotal := sitesTotal + 1
    if sites.size ≥ maxSmemSites then
      if writesSmem && trackUninit then
        seenStore := true
        unknownStoreSeen := true
      continue
    -- Warp-specialization-aware active mask (with kernel-wide per-BB dominator cache):
    let mut siteWarpIdx : Nat := 0
    let (m0, bbc0) := computePtxActiveMaskCached k cfg allDefs bbMaskCache pcI constArgs 0
    bbMaskCache := bbc0
    let mut activeMask := m0
    if activeMask == 0 then
      for wi in [1:16] do
        let (mw, bbcW) := computePtxActiveMaskCached k cfg allDefs bbMaskCache pcI constArgs wi
        bbMaskCache := bbcW
        if mw != 0 then
          siteWarpIdx := wi
          activeMask := mw
          break
    let siteLoopOrder := enclosingLoopHeaders cfg pcI
    let curSliceKey := (siteLoopOrder, siteWarpIdx)
    if curSliceKey != lastSliceKey then
      sliceDefMemo := {}
      lastSliceKey := curSliceKey
    let (paths, nextDefMemo) :=
      extractPtxSymPathsCached k cfg allDefs loopIvs alignedArgs constArgs siteLoopOrder sliceDefMemo pcI 4 2048 siteWarpIdx
    sliceDefMemo := nextDefMemo
    let (symDecl?, usesMultiWarp, usesTidXWarp, usesUnmaskedTidX) :=
      findSmemSymAndMultiWarp k cfg allDefs pcI
    let (ab, w) : (Nat × AccessWidth) :=
      if isCpAsync then cpAsyncAccessInfo op ins.srcs
      else (ptxAccessBytes op, ptxAccessWidth op)
    let activeLanes := popcount32 activeMask
    let unresolvedGuard :=
      hasAnyUnresolvedPtxGuard k cfg allDefs pcI constArgs siteWarpIdx
    let useCompacted :=
      w.loadCompacts kind activeMask || (unresolvedGuard && w.canCompact kind)
    let laneLimit := min 32 (w.numPhases * w.lanesPerPhase)
    let inLp := if pcI < cfg.loopPcs.size then cfg.loopPcs[pcI]! else false
    let bbId := if pcI < cfg.pcToBb.size then cfg.pcToBb[pcI]! else 0
    let loopDepth :=
      if bbId < cfg.bbLoopDepth.size then cfg.bbLoopDepth[bbId]!
      else if inLp then 1 else 0
    let mut didSlice := false
    let mut normPaths : Array SymPtxExpr := #[]
    for exprRaw in paths do
      let exprNorm := normalizeRingStage exprRaw
      let expr := exprNorm.stripAligned128
      normPaths := normPaths.push expr
      if !expr.onlyLK then continue
      didSlice := true
      sitesSliced := sitesSliced + 1
      if activeLanes < 32 then maskedSites := maskedSites + 1
      let hadAlignedBase := (!exprNorm.onlyLK) && expr.onlyLK
      let hasK := expr.hasK
      let hasK2 := expr.hasK2
      let hasSt := expr.hasStage
      let hasExtraIv := expr.hasExtraIv
      let hasAnyIv := hasK || hasK2 || hasSt || hasExtraIv
      let affK? := if hasK then (if hasExtraIv then expr.affineIvStride? 0 else expr.affineKStride?) else none
      let affK2? := if hasK2 then (if hasExtraIv then expr.affineIvStride? 1 else expr.affineK2Stride?) else none
      let affSt? := if hasSt then expr.affineStageStride? else none
      let stageMod? := expr.detectStageMod?

      let nStage :=
        if !hasSt then 1
        else match expr.stageMod? with
          | some m => if m > 0 then min m 16 else 1
          | none   => 1

      let mut ivStrides : List Nat := []
      let mut worstWay := 1
      let mut worstExcess := 0
      let mut worstUncompWay := 1
      let mut misaligned := false
      let mut writeRace := false

      if !hasExtraIv then
        let mut p1 :=
          if !hasK then 1
          else match affK? with
            | some st => ptxPeriod128 st
            | none    => if hasK2 || hasSt then 32 else 128
        let mut p2 :=
          if !hasK2 then 1
          else match affK2? with
            | some st => ptxPeriod128 st
            | none    => 16
        if p1 * p2 * nStage > 512 then
          if p2 > 8 then p2 := 8
          if p1 * p2 * nStage > 512 then
            p1 := max 1 (512 / max 1 (p2 * nStage))

        ivStrides :=
          (match affK? with | some s => [s] | none => []) ++
          (match affK2? with | some s => [s] | none => [])

        for kv in [0:p1] do
          for k2v in [0:p2] do
            for stv in [0:nStage] do
              let mut addrs := Array.replicate 32 0
              for li in [0:laneLimit] do
                if activeMask.testBit li then
                  let a := expr.eval li kv k2v stv
                  addrs := addrs.set! li a
                  if ab > 1 && !misaligned && (a % ab != 0) then
                    misaligned := true
              let (_, mw, ex) := fastMaskedBankStatsArrC kind w useCompacted activeMask addrs
              if mw > worstWay then worstWay := mw
              if ex > worstExcess then worstExcess := ex
              if useCompacted && mw > 1 then
                let (_, mwU, _) := fastMaskedBankStatsArrC kind w false activeMask addrs
                if mwU > worstUncompWay then worstUncompWay := mwU
              if isSt && !writeRace then
                if !fastCheckMaskedWarpByteWriteRaceFreeArr w activeMask addrs then
                  writeRace := true
      else
        let slots := expr.ivSlots
        let slotInfos : Array (Nat × Option Nat × Nat) := slots.toArray.map fun sl =>
          let a? := expr.affineIvStride? sl
          let per := match a? with | some st => ptxPeriod128 st | none => 8
          (sl, a?, per)
        ivStrides := slotInfos.toList.filterMap (fun (_, a?, _) => a?)
        let prodOf (ps : Array Nat) : Nat := ps.foldl (· * ·) nStage
        let mut periods : Array Nat := slotInfos.map (fun (_, _, per) => max 1 per)
        if prodOf periods > 512 then
          for cap in ([8, 4, 2, 1] : List Nat) do
            let mut idx := periods.size
            while idx > 0 && prodOf periods > 512 do
              idx := idx - 1
              if periods[idx]! > cap then
                periods := periods.set! idx cap
        let tupleCount := periods.foldl (· * ·) 1
        let slotArr := slotInfos.map (fun (sl, _, _) => sl)
        let arrLen := (slotArr.foldl max 0) + 1
        for t in [0:tupleCount] do
          let mut ivArr := Array.replicate arrLen 0
          let mut rem := t
          for si in [0:slotArr.size] do
            let p := periods[si]!
            ivArr := ivArr.set! slotArr[si]! (rem % p)
            rem := rem / p
          for stv in [0:nStage] do
            let mut addrs := Array.replicate 32 0
            for li in [0:laneLimit] do
              if activeMask.testBit li then
                let a := expr.evalMulti li ivArr stv
                addrs := addrs.set! li a
                if ab > 1 && !misaligned && (a % ab != 0) then
                  misaligned := true
            let (_, mw, ex) := fastMaskedBankStatsArrC kind w useCompacted activeMask addrs
            if mw > worstWay then worstWay := mw
            if ex > worstExcess then worstExcess := ex
            if useCompacted && mw > 1 then
              let (_, mwU, _) := fastMaskedBankStatsArrC kind w false activeMask addrs
              if mwU > worstUncompWay then worstUncompWay := mwU
            if isSt && !writeRace then
              if !fastCheckMaskedWarpByteWriteRaceFreeArr w activeMask addrs then
                writeRace := true

      -- Multi-warp `%tid.x` / `%warpid` soundness check: when a kernel is not proven single-warp
      -- (`explicitWarpsX? != some 1`) and this site depends on `%tid.x` without `& 31` or on `%warpid`,
      -- evaluate additional warps so warp-varying bank conflicts (e.g., `warp.ptx` under `.reqntid 64`)
      -- cannot escape detection by only slicing Warp 0.
      if (usesTidXWarp || usesMultiWarp || usesUnmaskedTidX) && explicitWarpsX? != some 1 then
        let checkWarps : Nat :=
          match explicitWarpsX? with
          | some nw => min nw 8
          | none    => if usesTidXWarp || usesMultiWarp then 4 else 2
        for wi in [0:checkWarps] do
          if wi == siteWarpIdx then continue
          let (wMask, bbcW) := computePtxActiveMaskCached k cfg allDefs bbMaskCache pcI constArgs wi
          bbMaskCache := bbcW
          if wMask == 0 then continue
          let wUnres := hasAnyUnresolvedPtxGuard k cfg allDefs pcI constArgs wi
          let wComp := w.loadCompacts kind wMask || (wUnres && w.canCompact kind)
          let (wPaths, _) :=
            extractPtxSymPathsCached k cfg allDefs loopIvs alignedArgs constArgs siteLoopOrder {} pcI 4 2048 wi
          for wExprRaw in wPaths do
            let wExpr := (normalizeRingStage wExprRaw).stripAligned128
            if !wExpr.onlyLK then continue
            let wp1 :=
              if !wExpr.hasK then 1
              else match wExpr.affineKStride? with
                | some st => min 16 (ptxPeriod128 st)
                | none    => 8
            for kv in [0:wp1] do
              let mut wAddrs := Array.replicate 32 0
              for li in [0:laneLimit] do
                if wMask.testBit li then
                  let a := wExpr.eval li kv 0 0
                  wAddrs := wAddrs.set! li a
                  if ab > 1 && !misaligned && (a % ab != 0) then
                    misaligned := true
              let (_, mw, ex) := fastMaskedBankStatsArrC kind w wComp wMask wAddrs
              if mw > worstWay then worstWay := mw
              if ex > worstExcess then worstExcess := ex
              if wComp && mw > 1 then
                let (_, mwU, _) := fastMaskedBankStatsArrC kind w false wMask wAddrs
                if mwU > worstUncompWay then worstUncompWay := mwU
              if isSt && !writeRace then
                if !fastCheckMaskedWarpByteWriteRaceFreeArr w wMask wAddrs then
                  writeRace := true

      -- Static SMEM bounds verification (concrete / symbol-relative addresses only)
      let mut boundsOk := true
      let mut boundsViolationMaxEnd : Option Nat := none
      let mut wrapOob := false
      let (loBound, hiBound, allocBytes?) : (Nat × Nat × Option Nat) :=
        if exprNorm.onlyLK && !usesMultiWarp then
          match symDecl? with
          | some d => (d.baseOffset, d.baseOffset + d.totalBytes, some d.totalBytes)
          | none =>
              if !hasExternSmem && k.staticSmem > 0 then (0, k.staticSmem, some k.staticSmem)
              else (0, 0, none)
        else (0, 0, none)
      if let some allocSz := allocBytes? then
        let bK :=
          if !hasK then 1
          else match loopTripBoundForSlot? cfg loopIvs pcI 0 with
            | some tb => min tb 64
            | none    => 1
        let bK2 :=
          if !hasK2 then 1
          else match loopTripBoundForSlot? cfg loopIvs pcI 1 with
            | some tb => min tb 64
            | none    => 1
        let mut maxEndSeen := 0
        for kv in [0:bK] do
          for k2v in [0:bK2] do
            for stv in [0:nStage] do
              for li in [0:laneLimit] do
                if hli : li < 32 then
                  let l : Fin 32 := ⟨li, hli⟩
                  if laneActive32 activeMask l then
                    let a := exprNorm.eval li kv k2v stv
                    if a ≥ 0x80000000 && hiBound < 0x10000000 then
                      boundsOk := false
                      wrapOob := true
                    else if a < loBound then
                      boundsOk := false
                      maxEndSeen := max maxEndSeen (loBound - a)
                    else if a + ab > hiBound then
                      boundsOk := false
                      maxEndSeen := max maxEndSeen (a + ab - loBound)
        if !boundsOk then
          if hasUnresolvedPtxGuard k cfg pcI activeMask then
            boundsOk := true
            boundsViolationMaxEnd := none
            if wrapOob then
              warnings := warnings.push s!"Potential SMEM out-of-bounds wraparound (predicate-guarded) at pc={pcI} ({op}) in {allocSz}B buffer"
            else
              warnings := warnings.push s!"Potential SMEM out-of-bounds (predicate-guarded; verify lane bound) at pc={pcI} ({op}): max_end={maxEndSeen}B > alloc={allocSz}B"
          else
            smemBoundsViolations := smemBoundsViolations + 1
            if wrapOob then
              errors := errors.push s!"SMEM out-of-bounds wraparound/negative offset at pc={pcI} ({op}) in {allocSz}B buffer"
            else
              boundsViolationMaxEnd := some maxEndSeen
              errors := errors.push s!"SMEM out-of-bounds at pc={pcI} ({op}): max_end={maxEndSeen}B > alloc={allocSz}B"

      -- Cross-barrier read-before-write (uninitialized SMEM) verification
      let mut uninitRead := false
      if trackUninit then
        if writesSmem then
          seenStore := true
          if !exprNorm.onlyLK || usesMultiWarp || usesTidXWarp then
            unknownStoreSeen := true
          else
            let stK? := if !hasK then some 1 else loopTripBoundForSlot? cfg loopIvs pcI 0
            let stK2? := if !hasK2 then some 1 else loopTripBoundForSlot? cfg loopIvs pcI 1
            match stK?, stK2? with
            | some tk, some tk2 =>
                let tkLim := min tk 256
                let tk2Lim := min tk2 64
                let mut siteTouched : Array Bool :=
                  if !barrierTruncated && writtenMinWarp.size ≤ 65536 then Array.replicate writtenMinWarp.size false else #[]
                if writtenMinWarp.size > 65536 then barrierTruncated := true
                for kv in [0:tkLim] do
                  for k2v in [0:tk2Lim] do
                    for stv in [0:nStage] do
                      for li in [0:laneLimit] do
                        if hli : li < 32 then
                          let l : Fin 32 := ⟨li, hli⟩
                          if laneActive32 activeMask l then
                            let a := exprNorm.eval li kv k2v stv
                            if a < writtenMinWarp.size then
                              let hi := min (a + ab) writtenMinWarp.size
                              for bi in [a:hi] do
                                if siteWarpIdx < writtenMinWarp[bi]! then
                                  writtenMinWarp := writtenMinWarp.set! bi siteWarpIdx
                                if bi < siteTouched.size then
                                  siteTouched := siteTouched.set! bi true
                if !siteTouched.isEmpty then
                  let rgs := extractContiguousRanges 0 siteTouched.size siteTouched 5
                  if rgs.size > 4 then barrierTruncated := true
                  else
                    for (rLo, rHi) in rgs do
                      if barrierOps.size < 64 then
                        barrierOps := barrierOps.push (.writeRange siteWarpIdx rLo rHi)
                      else
                        barrierTruncated := true
                -- Multi-warp SMEM write union across warps `wi ∈ [0, maxLegalWarps)`:
                -- when `st.shared` indexes by unmasked `%tid.x`, warps 1..N-1 also populate
                -- `writtenMinWarp` before `bar.sync`, stopping at the declared buffer boundary.
                if usesUnmaskedTidX && maxLegalWarps > 1 then
                  let boundedByDecl := explicitWarpsX?.isNone
                  let wLo := loBound
                  let wHi := if hiBound > loBound then hiBound else writtenMinWarp.size
                  let mut inBoundsWarps : Nat := max (siteWarpIdx + 1) 1
                  for wi in [0:maxLegalWarps] do
                    if wi == siteWarpIdx then continue
                    let (wMask, bbcW) := computePtxActiveMaskCached k cfg allDefs bbMaskCache pcI constArgs wi
                    bbMaskCache := bbcW
                    if wMask == 0 then
                      if boundedByDecl then break else continue
                    let (wPaths, _) :=
                      extractPtxSymPathsCached k cfg allDefs loopIvs alignedArgs constArgs siteLoopOrder {} pcI 4 2048 wi
                    let mut stopWarps := false
                    for wExprRaw in wPaths do
                      let wExprNorm := normalizeRingStage wExprRaw
                      if !wExprNorm.onlyLK then continue
                      if boundedByDecl then
                        let maxKv := if tkLim > 0 then tkLim - 1 else 0
                        let maxK2v := if tk2Lim > 0 then tk2Lim - 1 else 0
                        let mut anyInBounds := false
                        let mut anyOob := false
                        for li in [0:laneLimit] do
                          if hli : li < 32 then
                            let l : Fin 32 := ⟨li, hli⟩
                            if laneActive32 wMask l then
                              let a0 := wExprNorm.eval li 0 0 0
                              let aMax := wExprNorm.eval li maxKv maxK2v 0
                              if a0 ≥ wLo && a0 + ab ≤ wHi && aMax ≥ wLo && aMax + ab ≤ wHi then
                                anyInBounds := true
                              else
                                anyOob := true
                        if !anyInBounds || anyOob then
                          stopWarps := true
                          break
                      inBoundsWarps := max inBoundsWarps (wi + 1)
                      let mut wTouched : Array Bool :=
                        if !barrierTruncated && writtenMinWarp.size ≤ 65536 then Array.replicate writtenMinWarp.size false else #[]
                      for kv in [0:tkLim] do
                        for k2v in [0:tk2Lim] do
                          for stv in [0:nStage] do
                            for li in [0:laneLimit] do
                              if hli : li < 32 then
                                let l : Fin 32 := ⟨li, hli⟩
                                if laneActive32 wMask l then
                                  let a := wExprNorm.eval li kv k2v stv
                                  if a < writtenMinWarp.size then
                                    let hi := min (a + ab) writtenMinWarp.size
                                    for bi in [a:hi] do
                                      if wi < writtenMinWarp[bi]! then
                                        writtenMinWarp := writtenMinWarp.set! bi wi
                                      if bi < wTouched.size then
                                        wTouched := wTouched.set! bi true
                      if !wTouched.isEmpty then
                        let rgs := extractContiguousRanges 0 wTouched.size wTouched 5
                        if rgs.size > 4 then barrierTruncated := true
                        else
                          for (rLo, rHi) in rgs do
                            if barrierOps.size < 64 then
                              barrierOps := barrierOps.push (.writeRange wi rLo rHi)
                            else
                              barrierTruncated := true
                    if stopWarps then break
                  if boundedByDecl then
                    maxLegalWarps := min maxLegalWarps inBoundsWarps
            | _, _ =>
                unknownStoreSeen := true
        else
          if !unknownStoreSeen && exprNorm.onlyLK && !usesMultiWarp && (seenBarrierAfterStore || !seenStore) then
            -- Tighten `maxLegalWarps` using this load's own declared buffer bounds when `ntid.x` is unspecified
            -- and the load is unguarded (guarded loads like `if (j < i)` only execute on a subset of lanes).
            if explicitWarpsX?.isNone && usesUnmaskedTidX && maxLegalWarps > 1 &&
               !hasUnresolvedPtxGuard k cfg pcI activeMask then
              let wLo := loBound
              let wHi := if hiBound > loBound then hiBound else writtenMinWarp.size
              let mut loadOkWarps : Nat := max (siteWarpIdx + 1) 1
              for wi in [1:maxLegalWarps] do
                let (wMask, bbcW) := computePtxActiveMaskCached k cfg allDefs bbMaskCache pcI constArgs wi
                bbMaskCache := bbcW
                if wMask == 0 then
                  -- Inactive warps never go OOB on this load; keep checking larger warps only if needed
                  loadOkWarps := max loadOkWarps (wi + 1)
                  continue
                let (wPaths, _) :=
                  extractPtxSymPathsCached k cfg allDefs loopIvs alignedArgs constArgs siteLoopOrder {} pcI 4 2048 wi
                let mut oobHere := false
                for wExprRaw in wPaths do
                  let wExprNorm := normalizeRingStage wExprRaw
                  if !wExprNorm.onlyLK then continue
                  for li in [0:laneLimit] do
                    if hli : li < 32 then
                      let l : Fin 32 := ⟨li, hli⟩
                      if laneActive32 wMask l then
                        let a0 := wExprNorm.eval li 0 0 0
                        if a0 < wLo || a0 + ab > wHi then
                          oobHere := true
                if oobHere then break
                loadOkWarps := max loadOkWarps (wi + 1)
              maxLegalWarps := min maxLegalWarps loadOkWarps
            let mut firstUninit? : Option Nat := none
            let mut readTouched : Array Bool :=
              if !barrierTruncated && writtenMinWarp.size ≤ 65536 then Array.replicate writtenMinWarp.size false else #[]
            if writtenMinWarp.size > 65536 then barrierTruncated := true
            for stv in [0:nStage] do
              for li in [0:laneLimit] do
                if hli : li < 32 then
                  let l : Fin 32 := ⟨li, hli⟩
                  if laneActive32 activeMask l then
                    let a := exprNorm.eval li 0 0 stv
                    if a < writtenMinWarp.size && a + ab ≤ writtenMinWarp.size then
                      for bi in [a : a + ab] do
                        if bi < readTouched.size then
                          readTouched := readTouched.set! bi true
                        if writtenMinWarp[bi]! ≥ maxLegalWarps then
                          uninitRead := true
                          if firstUninit?.isNone then firstUninit? := some bi
            if uninitRead then
              smemUninitReads := smemUninitReads + 1
              let uOff := firstUninit?.getD 0
              errors := errors.push s!"Uninitialized SMEM read at pc={pcI} ({op}): byte offset {uOff} not written before load"
            else if !readTouched.isEmpty then
              let rgs := extractContiguousRanges 0 readTouched.size readTouched 5
              if rgs.size > 4 then barrierTruncated := true
              else
                for (rLo, rHi) in rgs do
                  if barrierOps.size < 64 then
                    barrierOps := barrierOps.push (.readRange siteWarpIdx rLo rHi)
                  else
                    barrierTruncated := true

      let bcf := worstWay ≤ 1
      let compTrig := useCompacted && !bcf && worstUncompWay ≤ 1
      if compTrig then
        if unresolvedGuard then
          warnings := warnings.push s!"Sparse-mask LSU compaction hazard at pc={pcI} ({op}): unresolved predicate may trigger allQuadsLe2 phase merging (0 uncompacted conflicts, {worstWay}-way compacted)"
        else
          warnings := warnings.push s!"Sparse-mask LSU compaction conflict at pc={pcI} ({op}): 0 conflicts under fixed phases, {worstWay}-way conflict under allQuadsLe2 phase merging (mask=0x{toHexStr activeMask})"
      let addrs0 : Array Nat :=
        if hasExtraIv then mapLanes32 (fun l => expr.evalMulti l #[] 0)
        else mapLanes32 (fun l => expr.eval l 0 0 0)
      if bcf then sitesBcf := sitesBcf + 1
      else
        sitesConf := sitesConf + 1
        if kind == .atomic then
          smemAtomicContention := smemAtomicContention + 1
        else
          smemLayoutConflicts := smemLayoutConflicts + 1
        if inLp && kind != .atomic then sitesHotConf := sitesHotConf + 1

      let (impactTier, priorityScore) : (String × Nat) :=
        if !boundsOk || uninitRead || misaligned || writeRace then
          ("correctness", 1000)
        else if worstWay ≤ 1 then
          ("clean", 0)
        else if kind == .atomic then
          ("atomic-contention", 5 + worstExcess)
        else if loopDepth == 0 then
          ("epilogue/init", 10 + worstExcess)
        else if globalMemOps ≥ 2 * sharedMemOps && mmaOps == 0 then
          ("likely-hbm-bound", 25 + worstExcess)
        else
          ("hot-loop", 100 * loopDepth + 10 * worstExcess)

      sites := sites.push {
        pc := pcI, opcode := op, accessBytes := ab, isStore := isSt,
        maxWay := worstWay, bankConflictFree := bcf,
        activeMask := activeMask, activeLanes := activeLanes,
        inLoop := inLp, hasLoopIv := hasAnyIv,
        affineKStride? := affK?,
        sampleAddrs := addrs0,
        accessWidth := w,
        affineK2Stride? := affK2?,
        affineStageStride? := affSt?,
        ivStrides := ivStrides,
        stageMod := stageMod?,
        boundsOk := boundsOk,
        boundsViolationMaxEnd := boundsViolationMaxEnd,
        allocBytes := allocBytes?,
        uninitRead := uninitRead,
        misaligned := misaligned,
        writeRace := writeRace,
        sourceFile := ins.sourceFile,
        sourceLine := ins.sourceLine,
        loopDepth := loopDepth,
        excessWavefronts := worstExcess,
        impactTier := impactTier,
        priorityScore := priorityScore,
        hasAlignedBase := hadAlignedBase,
        certExpr? := some expr,
        kind := kind,
        hasUnresolvedGuard := unresolvedGuard,
        compactionTriggered := compTrig
      }
      break
    if !didSlice && parametricSites.size < 64 then
      let multiPath := normPaths.size > 1
      for expr in normPaths do
        -- Hard O(1) DAG-blowup guard: real parametric stride/offset expressions have
        -- tree size << 128; reject huge shared DAGs before running recursive AST passes!
        if symExprSizeBounded 129 expr > 128 then continue
        match expr.paramVars? with
        | some [pv] =>
            -- Skip lane-uniform partial branches from multi-path `selp`/CFG diamonds (e.g. clamping
            -- a data-dependent `ld.global` index against a uniform `ld.param` bound).
            if multiPath && !expr.hasL then continue
            let kIters :=
              if !expr.hasK then 1
              else match expr.affineKStride? with
                | some st => min 8 (ptxPeriod128 st)
                | none => 4
            let alignReq := max 1 w.bytesPerAccess
            let cleanName := if pv.startsWith "param_" then (pv.drop 6).toString else pv
            let bvExpr? :=
              if !expr.hasK && !expr.hasK2 && !expr.hasStage && !expr.hasExtraIv then
                expr.toBv32Lean? [(pv, "p")]
              else none
            -- Check exact full-32-bit periodicity first (preserves both banks AND word-level
            -- broadcasts), then fall back to low-7-bit bank periodicity (valid ONLY when
            -- broadcast-invariant or strictly bank-distinct with zero broadcasts relied upon).
            let fullBits? := expr.reqParamBits 32
            let fullPeriod? : Option Nat :=
              match fullBits? with
              | some b => if b ≤ 10 then some (max 128 (1 <<< b)) else none
              | none => none
            let reqBits? := expr.reqParamBits 7
            let bankPeriod? : Option Nat :=
              match reqBits? with
              | some b => if b ≤ 10 then some (max 128 (1 <<< b)) else none
              | none => none
            let minReqPeriod : Nat :=
              match reqBits? with
              | some b => if b ≤ 10 then max 1 (1 <<< b) else 128
              | none => 128
            let fullWordPeriodic : Bool := fullPeriod?.isSome
            let exactPeriod? : Option Nat :=
              match fullPeriod? with
              | some fp => some fp
              | none => bankPeriod?
            -- If not directly periodic within 2^10, try sound warp-uniform abstraction of lane-independent subtrees.
            let uniformAbs? : Option (SymbolicParamAnalysis × String × Nat) :=
              if exactPeriod?.isSome then none
              else
                let (absExpr, absSubs) := expr.abstractUniformNonPeriodic 7
                if absSubs.isEmpty then none
                else
                  match absExpr.reqParamBits 7, absExpr.paramVars? with
                  | some bAbs, some [uVar] =>
                      let absFullPer? :=
                        match absExpr.reqParamBits 32 with
                        | some b32 => if b32 ≤ 10 then some (max 128 (1 <<< b32)) else none
                        | none => none
                      let absFullWord := absFullPer?.isSome
                      let absBcastInv := !absExpr.hasL || absExpr.isAdditiveUniformInParam uVar
                      if bAbs ≤ 10 then
                        let uPer := absFullPer?.getD (max 128 (1 <<< bAbs))
                        let uMinReq := max 1 (1 <<< bAbs)
                        let uAligned (v : Nat) : Bool := Id.run do
                          for li in [0:32] do
                            if activeMask.testBit li then
                              if (absExpr.evalWithParam uVar v li 0) % alignReq != 0 then return false
                          return true
                        let uStep := findExactAlignStep uPer uAligned
                        let mulG := min uPer (absExpr.paramMulPow2 uVar)
                        let baseP :=
                          if absFullWord && !absBcastInv then max uStep uPer
                          else max uStep (max uMinReq (uPer / max 1 mulG))
                        let effP :=
                          if absExpr.isAdditiveUniformInParam uVar then
                            if mulG ≥ 4 then uStep else min baseP (max uStep 4)
                          else baseP
                        let uSteps := max 1 (effP / max 1 uStep)
                        let uSamp := min 1024 uSteps
                        if uSteps ≤ 1024 && (uSteps ≤ 32 || kIters ≤ 2) then
                          let a := analyzeNvidiaSymbolicParamLoop cleanName kind w activeMask
                            (fun uVal kVal l => absExpr.evalWithParam uVar uVal l.val kVal) uStep kIters effP uSamp useCompacted
                          -- Sound over-approximation: ONLY ALWAYS_BCF (when full-word/broadcast-invariant/bank-distinct)
                          -- or ALWAYS_CONFLICT (when full-word/broadcast-invariant) transfer universally!
                          let soundTransfer :=
                            (a.verdict == .alwaysBcf && (absFullWord || absBcastInv || a.allGoodBankDistinct)) ||
                            (a.verdict == .alwaysConflict && (absFullWord || absBcastInv))
                          if soundTransfer then
                            -- For bv_decide certs over the original param `p`, never inherit `uStep` from the
                            -- abstracted scalar `uVar`; keep `1` (unconstrained `p : BitVec 32`)!
                            some (a, a.precondition ++ " (proved via warp-uniform abstraction)", 1)
                          else none
                        else none
                      else none
                  | some bAbs, some [u1, u2] =>
                      let absFullPer? :=
                        match absExpr.reqParamBits 32 with
                        | some b32 => if b32 ≤ 8 then some (max 128 (1 <<< b32)) else none
                        | none => none
                      let absFullWord := absFullPer?.isSome
                      let absBcastInv := !absExpr.hasL ||
                        (absExpr.isAdditiveUniformInParam u1 && absExpr.isAdditiveUniformInParam u2)
                      if bAbs ≤ 8 then
                        let uPer := absFullPer?.getD (max 128 (1 <<< bAbs))
                        let uMinReq := max 1 (1 <<< bAbs)
                        let al1 (v : Nat) : Bool := Id.run do
                          for li in [0:32] do
                            if activeMask.testBit li then
                              if (absExpr.evalWithParam2 u1 u2 v uPer li 0) % alignReq != 0 then return false
                          return true
                        let al2 (v : Nat) : Bool := Id.run do
                          for li in [0:32] do
                            if activeMask.testBit li then
                              if (absExpr.evalWithParam2 u1 u2 uPer v li 0) % alignReq != 0 then return false
                          return true
                        let s1 := findExactAlignStep uPer al1
                        let s2 := findExactAlignStep uPer al2
                        let g1 := min uPer (absExpr.paramMulPow2 u1)
                        let g2 := min uPer (absExpr.paramMulPow2 u2)
                        let p1 :=
                          if absFullWord && !absBcastInv then max s1 uPer
                          else if absExpr.isAdditiveUniformInParam u1 then (if g1 ≥ 4 then s1 else min (max s1 (max uMinReq (uPer / max 1 g1))) (max s1 4))
                          else max s1 (max uMinReq (uPer / max 1 g1))
                        let p2 :=
                          if absFullWord && !absBcastInv then max s2 uPer
                          else if absExpr.isAdditiveUniformInParam u2 then (if g2 ≥ 4 then s2 else min (max s2 (max uMinReq (uPer / max 1 g2))) (max s2 4))
                          else max s2 (max uMinReq (uPer / max 1 g2))
                        let n1 := max 1 (p1 / max 1 s1)
                        let n2 := max 1 (p2 / max 1 s2)
                        if n1 ≤ 16 && n2 ≤ 16 && (n1 * n2 ≤ 64 || kIters ≤ 1) then
                          let a2 := analyzeNvidiaSymbolicParam2 cleanName cleanName kind w activeMask
                            (fun v1 v2 kVal l => absExpr.evalWithParam2 u1 u2 v1 v2 l.val kVal) s1 s2 kIters p1 p2 16 useCompacted
                          let soundTransfer :=
                            (a2.verdict == .alwaysBcf && (absFullWord || absBcastInv || a2.allGoodBankDistinct)) ||
                            (a2.verdict == .alwaysConflict && (absFullWord || absBcastInv))
                          if soundTransfer then
                            let res1 : SymbolicParamAnalysis := {
                              paramName := cleanName, modulus := a2.modulus, alignStep := s1,
                              verdict := a2.verdict,
                              precondition := if a2.verdict == .alwaysBcf then s!"∀ {cleanName}: always bank-conflict-free" else "unsatisfiable (conflicts for every value)",
                              goodResidues := [], badResidues := [], worstWay := a2.worstWay,
                              worstWitness := a2.worstWitness.map Prod.fst,
                              allGoodBankDistinct := a2.allGoodBankDistinct
                            }
                            some (res1, res1.precondition ++ " (proved via warp-uniform abstraction)", 1)
                          else none
                        else none
                      else none
                  | _, _ => none
            match uniformAbs? with
            | some (analysis, preStr, origAlignStep) =>
                parametricSites := parametricSites.push {
                  pc := pcI, opcode := op, accessBytes := ab, accessWidth := w,
                  isStore := isSt, activeMask := activeMask, activeLanes := activeLanes,
                  inLoop := inLp, paramName := analysis.paramName,
                  modulus := analysis.modulus, alignStep := origAlignStep,
                  verdict := analysis.verdict, precondition := preStr,
                  goodResidues := analysis.goodResidues, badResidues := analysis.badResidues,
                  worstWay := analysis.worstWay, worstWitness := analysis.worstWitness,
                  sourceFile := ins.sourceFile, sourceLine := ins.sourceLine,
                  kind := kind, affineColBase? := none, sampleGoodAddrs? := none,
                  periodicityProved := true, param2Name := none,
                  proofMethod := "uniform_abstracted", bvCertExpr? := bvExpr?,
                  forceCompacted := useCompacted
                }
            | none =>
                let basePeriod := exactPeriod?.getD 128
                let broadcastInvariant : Bool := !expr.hasL || expr.isAdditiveUniformInParam pv
                let allAlignedAt (pVal : Nat) : Bool := Id.run do
                  for li in [0:32] do
                    if activeMask.testBit li then
                      if (expr.evalWithParam pv pVal li 0) % alignReq != 0 then return false
                  return true
                let paramStep := findExactAlignStep basePeriod allAlignedAt
                let effPeriod : Nat :=
                  match exactPeriod? with
                  | none => 128
                  | some bp =>
                      if fullWordPeriodic && !broadcastInvariant then
                        max paramStep bp
                      else if bp > 128 then
                        max paramStep bp
                      else
                        let mulG := min 128 (expr.paramMulPow2 pv)
                        let p0 := max paramStep (max minReqPeriod (128 / max 1 mulG))
                        if expr.isAdditiveUniformInParam pv then
                          if mulG ≥ 4 then paramStep else min p0 (max paramStep 4)
                        else p0
                let neededSamples := max 1 (effPeriod / max 1 paramStep)
                let fullGridTested := exactPeriod?.isSome && neededSamples ≤ 1024 && (neededSamples ≤ 32 || kIters ≤ 2)
                let maxSamp := if fullGridTested then max 128 neededSamples else 16
                let analysis := analyzeNvidiaSymbolicParamLoop cleanName kind w activeMask
                  (fun pVal kVal l => expr.evalWithParam pv pVal l.val kVal) paramStep kIters effPeriod maxSamp useCompacted
                let exactAff? : Option (Nat × Nat) :=
                  if !useCompacted && !expr.hasK && !expr.hasK2 && !expr.hasStage && !expr.hasExtraIv && expr.hasL then
                    expr.matchExactAffineCol? pv
                  else none
                let isPer :=
                  fullGridTested &&
                  (fullWordPeriodic || broadcastInvariant ||
                   (analysis.verdict != .alwaysConflict && analysis.allGoodBankDistinct) ||
                   (analysis.verdict == .alwaysConflict && exactAff?.isSome))
                let proofMeth := if isPer then "periodic_exact" else "bounded_sample"
                let preStr :=
                  if !isPer then
                    analysis.precondition ++ " (bounded sample: non-periodic or broadcast-dependent op on param)"
                  else if analysis.verdict == .alwaysConflict && !fullWordPeriodic && !broadcastInvariant && exactAff?.isSome then
                    "unsatisfiable in Nat without overflow (conflicts for every non-zero stride)"
                  else
                    analysis.precondition
                -- Structurally recognize exact affine column-stride form `base + l * (p * scale)`
                -- without finite sampling, so emitted universal `∀ p` theorems match the AST identically.
                let affCol? : Option (Nat × Nat) :=
                  if isPer && effPeriod ≤ 128 then exactAff? else none
                let goodSample? : Option (Nat × Array Nat) :=
                  match analysis.goodResidues.head? with
                  | some r0 =>
                      let p0 := r0 + analysis.modulus
                      some (p0, mapLanes32 fun l => expr.evalWithParam pv p0 l 0)
                  | none => none
                parametricSites := parametricSites.push {
                  pc := pcI, opcode := op, accessBytes := ab, accessWidth := w,
                  isStore := isSt, activeMask := activeMask, activeLanes := activeLanes,
                  inLoop := inLp, paramName := analysis.paramName,
                  modulus := analysis.modulus, alignStep := analysis.alignStep,
                  verdict := analysis.verdict, precondition := preStr,
                  goodResidues := analysis.goodResidues, badResidues := analysis.badResidues,
                  worstWay := analysis.worstWay, worstWitness := analysis.worstWitness,
                  sourceFile := ins.sourceFile, sourceLine := ins.sourceLine,
                  kind := kind, affineColBase? := affCol?, sampleGoodAddrs? := goodSample?,
                  periodicityProved := isPer, param2Name := none,
                  proofMethod := proofMeth, bvCertExpr? := bvExpr?,
                  forceCompacted := useCompacted
                }
            break
        | some [pv1, pv2] =>
            if multiPath && !expr.hasL then continue
            let kIters :=
              if !expr.hasK then 1
              else match expr.affineKStride? with
                | some st => min 4 (ptxPeriod128 st)
                | none => 4
            let alignReq := max 1 w.bytesPerAccess
            let clean1 := if pv1.startsWith "param_" then (pv1.drop 6).toString else pv1
            let clean2 := if pv2.startsWith "param_" then (pv2.drop 6).toString else pv2
            let bvExpr2? :=
              if !expr.hasK && !expr.hasK2 && !expr.hasStage && !expr.hasExtraIv then
                expr.toBv32Lean? [(pv1, "p1"), (pv2, "p2")]
              else none
            let fullBits? := expr.reqParamBits 32
            let fullPeriod? : Option Nat :=
              match fullBits? with
              | some b => if b ≤ 8 then some (max 128 (1 <<< b)) else none
              | none => none
            let reqBits? := expr.reqParamBits 7
            let bankPeriod? : Option Nat :=
              match reqBits? with
              | some b => if b ≤ 8 then some (max 128 (1 <<< b)) else none
              | none => none
            let minReqPeriod : Nat :=
              match reqBits? with
              | some b => if b ≤ 8 then max 1 (1 <<< b) else 128
              | none => 128
            let fullWordPeriodic : Bool := fullPeriod?.isSome
            let exactPeriod? : Option Nat :=
              match fullPeriod? with
              | some fp => some fp
              | none => bankPeriod?
            -- Try sound warp-uniform abstraction first for non-periodic 2-param sites (e.g. TensorRT-LLM moeRebalanceTma)
            let uniformAbs2? : Option (ParamVerdict × Nat × Nat × Nat × Option Nat × String) :=
              if exactPeriod?.isSome then none
              else
                let (absExpr, absSubs) := expr.abstractUniformNonPeriodic 7
                if absSubs.isEmpty then none
                else
                  match absExpr.reqParamBits 7, absExpr.paramVars? with
                  | some bAbs, some [uVar] =>
                      let absFullPer? :=
                        match absExpr.reqParamBits 32 with
                        | some b32 => if b32 ≤ 10 then some (max 128 (1 <<< b32)) else none
                        | none => none
                      let absFullWord := absFullPer?.isSome
                      let absBcastInv := !absExpr.hasL || absExpr.isAdditiveUniformInParam uVar
                      if bAbs ≤ 10 then
                        let uPer := absFullPer?.getD (max 128 (1 <<< bAbs))
                        let uMinReq := max 1 (1 <<< bAbs)
                        let uAligned (v : Nat) : Bool := Id.run do
                          for li in [0:32] do
                            if activeMask.testBit li then
                              if (absExpr.evalWithParam uVar v li 0) % alignReq != 0 then return false
                          return true
                        let uStep := findExactAlignStep uPer uAligned
                        let mulG := min uPer (absExpr.paramMulPow2 uVar)
                        let baseP :=
                          if absFullWord && !absBcastInv then max uStep uPer
                          else max uStep (max uMinReq (uPer / max 1 mulG))
                        let effP :=
                          if absExpr.isAdditiveUniformInParam uVar then
                            if mulG ≥ 4 then uStep else min baseP (max uStep 4)
                          else baseP
                        let uSteps := max 1 (effP / max 1 uStep)
                        if uSteps ≤ 1024 && (uSteps ≤ 32 || kIters ≤ 2) then
                          let a := analyzeNvidiaSymbolicParamLoop clean1 kind w activeMask
                            (fun uVal kVal l => absExpr.evalWithParam uVar uVal l.val kVal) uStep kIters effP (max 128 uSteps) useCompacted
                          let soundTransfer :=
                            (a.verdict == .alwaysBcf && (absFullWord || absBcastInv || a.allGoodBankDistinct)) ||
                            (a.verdict == .alwaysConflict && (absFullWord || absBcastInv))
                          if soundTransfer then
                            let pre :=
                              if a.verdict == .alwaysBcf then
                                s!"∀ ({clean1}, {clean2}): always bank-conflict-free (proved via warp-uniform abstraction)"
                              else
                                "unsatisfiable (conflicts for every value; proved via warp-uniform abstraction)"
                            some (a.verdict, a.modulus, 1, a.worstWay, a.worstWitness, pre)
                          else none
                        else none
                      else none
                  | some bAbs, some [u1, u2] =>
                      let absFullPer? :=
                        match absExpr.reqParamBits 32 with
                        | some b32 => if b32 ≤ 8 then some (max 128 (1 <<< b32)) else none
                        | none => none
                      let absFullWord := absFullPer?.isSome
                      let absBcastInv := !absExpr.hasL ||
                        (absExpr.isAdditiveUniformInParam u1 && absExpr.isAdditiveUniformInParam u2)
                      if bAbs ≤ 8 then
                        let uPer := absFullPer?.getD (max 128 (1 <<< bAbs))
                        let uMinReq := max 1 (1 <<< bAbs)
                        let al1 (v : Nat) : Bool := Id.run do
                          for li in [0:32] do
                            if activeMask.testBit li then
                              if (absExpr.evalWithParam2 u1 u2 v uPer li 0) % alignReq != 0 then return false
                          return true
                        let al2 (v : Nat) : Bool := Id.run do
                          for li in [0:32] do
                            if activeMask.testBit li then
                              if (absExpr.evalWithParam2 u1 u2 uPer v li 0) % alignReq != 0 then return false
                          return true
                        let s1 := findExactAlignStep uPer al1
                        let s2 := findExactAlignStep uPer al2
                        let g1 := min uPer (absExpr.paramMulPow2 u1)
                        let g2 := min uPer (absExpr.paramMulPow2 u2)
                        let p1 :=
                          if absFullWord && !absBcastInv then max s1 uPer
                          else if absExpr.isAdditiveUniformInParam u1 then (if g1 ≥ 4 then s1 else min (max s1 (max uMinReq (uPer / max 1 g1))) (max s1 4))
                          else max s1 (max uMinReq (uPer / max 1 g1))
                        let p2 :=
                          if absFullWord && !absBcastInv then max s2 uPer
                          else if absExpr.isAdditiveUniformInParam u2 then (if g2 ≥ 4 then s2 else min (max s2 (max uMinReq (uPer / max 1 g2))) (max s2 4))
                          else max s2 (max uMinReq (uPer / max 1 g2))
                        let n1 := max 1 (p1 / max 1 s1)
                        let n2 := max 1 (p2 / max 1 s2)
                        if n1 ≤ 32 && n2 ≤ 32 && n1 * n2 ≤ 256 && (n1 * n2 ≤ 64 || kIters ≤ 1) then
                          let a2 := analyzeNvidiaSymbolicParam2 clean1 clean2 kind w activeMask
                            (fun v1 v2 kVal l => absExpr.evalWithParam2 u1 u2 v1 v2 l.val kVal) s1 s2 kIters p1 p2 32 useCompacted
                          let soundTransfer :=
                            (a2.verdict == .alwaysBcf && (absFullWord || absBcastInv || a2.allGoodBankDistinct)) ||
                            (a2.verdict == .alwaysConflict && (absFullWord || absBcastInv))
                          if soundTransfer then
                            let pre :=
                              if a2.verdict == .alwaysBcf then
                                s!"∀ ({clean1}, {clean2}): always bank-conflict-free (proved via warp-uniform abstraction)"
                              else
                                "unsatisfiable (conflicts for every value; proved via warp-uniform abstraction)"
                            some (a2.verdict, a2.modulus, 1, a2.worstWay, a2.worstWitness.map Prod.fst, pre)
                          else none
                        else none
                      else none
                  | _, _ => none
            match uniformAbs2? with
            | some (verd, modV, st1, wWay, wWit, preStr) =>
                parametricSites := parametricSites.push {
                  pc := pcI, opcode := op, accessBytes := ab, accessWidth := w,
                  isStore := isSt, activeMask := activeMask, activeLanes := activeLanes,
                  inLoop := inLp, paramName := clean1,
                  modulus := modV, alignStep := st1,
                  verdict := verd, precondition := preStr,
                  goodResidues := [], badResidues := [],
                  worstWay := wWay, worstWitness := wWit,
                  sourceFile := ins.sourceFile, sourceLine := ins.sourceLine,
                  kind := kind, affineColBase? := none, sampleGoodAddrs? := none,
                  periodicityProved := true, param2Name := some clean2,
                  proofMethod := "uniform_abstracted", bvCertExpr? := bvExpr2?,
                  forceCompacted := useCompacted
                }
            | none =>
                let basePeriod := exactPeriod?.getD 128
                let broadcastInvariant : Bool :=
                  !expr.hasL || (expr.isAdditiveUniformInParam pv1 && expr.isAdditiveUniformInParam pv2)
                let aligned1 (v : Nat) : Bool := Id.run do
                  for li in [0:32] do
                    if activeMask.testBit li then
                      if (expr.evalWithParam2 pv1 pv2 v basePeriod li 0) % alignReq != 0 then return false
                  return true
                let aligned2 (v : Nat) : Bool := Id.run do
                  for li in [0:32] do
                    if activeMask.testBit li then
                      if (expr.evalWithParam2 pv1 pv2 basePeriod v li 0) % alignReq != 0 then return false
                  return true
                let step1 := findExactAlignStep basePeriod aligned1
                let step2 := findExactAlignStep basePeriod aligned2
                let effP1 : Nat :=
                  match exactPeriod? with
                  | none => 128
                  | some bp =>
                      if fullWordPeriodic && !broadcastInvariant then max step1 bp
                      else if bp > 128 then max step1 bp
                      else
                        let g1 := min 128 (expr.paramMulPow2 pv1)
                        let p0 := max step1 (max minReqPeriod (128 / max 1 g1))
                        if expr.isAdditiveUniformInParam pv1 then (if g1 ≥ 4 then step1 else min p0 (max step1 4))
                        else p0
                let effP2 : Nat :=
                  match exactPeriod? with
                  | none => 128
                  | some bp =>
                      if fullWordPeriodic && !broadcastInvariant then max step2 bp
                      else if bp > 128 then max step2 bp
                      else
                        let g2 := min 128 (expr.paramMulPow2 pv2)
                        let p0 := max step2 (max minReqPeriod (128 / max 1 g2))
                        if expr.isAdditiveUniformInParam pv2 then (if g2 ≥ 4 then step2 else min p0 (max step2 4))
                        else p0
                let n1 := max 1 (effP1 / max 1 step1)
                let n2 := max 1 (effP2 / max 1 step2)
                let fullGridTested := exactPeriod?.isSome && n1 ≤ 32 && n2 ≤ 32 && n1 * n2 ≤ 256 && (n1 * n2 ≤ 64 || kIters ≤ 1)
                let maxAx := if fullGridTested then 32 else 4
                let a2 := analyzeNvidiaSymbolicParam2 clean1 clean2 kind w activeMask
                  (fun v1 v2 kVal l => expr.evalWithParam2 pv1 pv2 v1 v2 l.val kVal) step1 step2 kIters effP1 effP2 maxAx useCompacted
                let isPer :=
                  fullGridTested &&
                  (fullWordPeriodic || broadcastInvariant ||
                   (a2.verdict != .alwaysConflict && a2.allGoodBankDistinct))
                let proofMeth := if isPer then "periodic_exact" else "bounded_sample"
                let preStr :=
                  if isPer then a2.precondition
                  else a2.precondition ++ " (bounded sample: non-periodic or broadcast-dependent op on param)"
                parametricSites := parametricSites.push {
                  pc := pcI, opcode := op, accessBytes := ab, accessWidth := w,
                  isStore := isSt, activeMask := activeMask, activeLanes := activeLanes,
                  inLoop := inLp, paramName := clean1,
                  modulus := a2.modulus, alignStep := a2.step1,
                  verdict := a2.verdict, precondition := preStr,
                  goodResidues := [], badResidues := [],
                  worstWay := a2.worstWay, worstWitness := a2.worstWitness.map Prod.fst,
                  sourceFile := ins.sourceFile, sourceLine := ins.sourceLine,
                  kind := kind, affineColBase? := none, sampleGoodAddrs? := none,
                  periodicityProved := isPer, param2Name := some clean2,
                  alignStep2 := a2.step2,
                  proofMethod := proofMeth, bvCertExpr? := bvExpr2?,
                  forceCompacted := useCompacted
                }
            break
        | _ => pure ()
    if !didSlice && writesSmem && trackUninit then
      seenStore := true
      unknownStoreSeen := true

  -- Global-memory 32-byte L2 sector coalescing analysis (non-failing; surfaced via `--check-global` / JSON)
  for pcI in [0:k.insts.size] do
    let ins := k.insts[pcI]!
    if ins.isLabel then continue
    let op := ins.opcode
    let isGlobLd := op.startsWith "ld.global" || op.startsWith "ld.volatile.global"
    let isGlobSt := op.startsWith "st.global" || op.startsWith "st.volatile.global"
    if !isGlobLd && !isGlobSt then continue
    globalSitesTotal := globalSitesTotal + 1
    if globalSites.size ≥ 32 then continue
    let gLoopOrder := enclosingLoopHeaders cfg pcI
    let gSliceKey := (gLoopOrder, 0)
    if gSliceKey != lastSliceKey then
      sliceDefMemo := {}
      lastSliceKey := gSliceKey
    let (paths, nextDefMemo) :=
      extractPtxSymPathsCached k cfg allDefs loopIvs alignedArgs constArgs gLoopOrder sliceDefMemo pcI 2 512 0
    sliceDefMemo := nextDefMemo
    let ab := ptxAccessBytes op
    let inLp := if pcI < cfg.loopPcs.size then cfg.loopPcs[pcI]! else false
    for exprRaw in paths do
      let expr := (normalizeRingStage exprRaw).stripAligned128
      if !expr.onlyLK then continue
      let (activeMask, bbcG) := computePtxActiveMaskCached k cfg allDefs bbMaskCache pcI constArgs 0
      bbMaskCache := bbcG
      let activeLanes := popcount32 activeMask
      globalSitesSliced := globalSitesSliced + 1
      let mut sectors : Std.HashSet Nat := {}
      for li in [0:32] do
        if hli : li < 32 then
          let l : Fin 32 := ⟨li, hli⟩
          if laneActive32 activeMask l then
            let a := expr.eval li 0 0 0
            let s0 := a / 32
            let s1 := (a + max 1 ab - 1) / 32
            for sec in [s0 : s1 + 1] do
              sectors := sectors.insert sec
      let distinct := sectors.size
      let ideal := max 1 ((max 1 activeLanes * max 1 ab + 31) / 32)
      let coal := distinct ≤ ideal
      if !coal then globalSitesUncoalesced := globalSitesUncoalesced + 1
      globalSites := globalSites.push {
        pc := pcI, opcode := op, accessBytes := ab, isStore := isGlobSt,
        distinctSectors32 := distinct, idealSectors32 := ideal, coalesced := coal,
        inLoop := inLp, sourceFile := ins.sourceFile, sourceLine := ins.sourceLine
      }
      break

  -- Hopper `wgmma.mma_async` 64-bit matrix descriptor verification (A/B SMEM descriptors)
  let mut wgmmaDescReports : Array PtxWgmmaDescResult := #[]
  let mut wgmmaDescsChecked : Nat := 0
  let mut wgmmaDescsInvalid : Nat := 0
  let mut kbMemo : Std.HashMap Nat KnownBits64 := {}
  if wgmmaOps > 0 then
    let gArch := gpuArchFromPtxStr arch
    for pcI in [0:k.insts.size] do
      let ins := k.insts[pcI]!
      if !ins.isLabel && ins.opcode.startsWith "wgmma.mma_async" then
        if ins.srcs.size ≥ 2 then
          let t := trimS ins.srcs[1]!
          if !t.isEmpty && !t.startsWith "{" then
            let ((kb, _), memo') := (slicePtxKnownBits64M k cfg allDefs t pcI 0 []).run kbMemo
            kbMemo := memo'
            if let some rep := evaluateWgmmaDescKb gArch pcI ins.opcode "A" kb ins.sourceFile ins.sourceLine then
              wgmmaDescsChecked := wgmmaDescsChecked + 1
              if !rep.ok then
                wgmmaDescsInvalid := wgmmaDescsInvalid + 1
                for e in rep.errors do
                  errors := errors.push s!"pc={pcI}: {e}"
              wgmmaDescReports := wgmmaDescReports.push rep
        if ins.srcs.size ≥ 3 then
          let t := trimS ins.srcs[2]!
          if !t.isEmpty && !t.startsWith "{" then
            let ((kb, _), memo') := (slicePtxKnownBits64M k cfg allDefs t pcI 0 []).run kbMemo
            kbMemo := memo'
            if let some rep := evaluateWgmmaDescKb gArch pcI ins.opcode "B" kb ins.sourceFile ins.sourceLine then
              wgmmaDescsChecked := wgmmaDescsChecked + 1
              if !rep.ok then
                wgmmaDescsInvalid := wgmmaDescsInvalid + 1
                for e in rep.errors do
                  errors := errors.push s!"pc={pcI}: {e}"
              wgmmaDescReports := wgmmaDescReports.push rep

  -- Blackwell `tcgen05.mma` 64-bit `UMMA::SmemDescriptor` verification (A/B SMEM descriptors)
  let mut ummaDescReports : Array PtxUmmaDescResult := #[]
  let mut ummaDescsChecked : Nat := 0
  let mut ummaDescsInvalid : Nat := 0
  if tc05MmaOps > 0 then
    let gArch := gpuArchFromPtxStr arch
    for pcI in [0:k.insts.size] do
      let ins := k.insts[pcI]!
      if !ins.isLabel && ins.opcode.startsWith "tcgen05.mma" then
        if ins.srcs.size ≥ 2 then
          let t := trimS ins.srcs[1]!
          if !t.isEmpty && !t.startsWith "[" && !t.startsWith "{" then
            let ((kb, _), memo') := (slicePtxKnownBits64M k cfg allDefs t pcI 0 []).run kbMemo
            kbMemo := memo'
            if let some rep := evaluateUmmaDescKb gArch pcI ins.opcode "A" kb ins.sourceFile ins.sourceLine then
              ummaDescsChecked := ummaDescsChecked + 1
              if !rep.ok then
                ummaDescsInvalid := ummaDescsInvalid + 1
                for e in rep.errors do
                  errors := errors.push s!"pc={pcI}: {e}"
              ummaDescReports := ummaDescReports.push rep
        if ins.srcs.size ≥ 3 then
          let t := trimS ins.srcs[2]!
          if !t.isEmpty && !t.startsWith "[" && !t.startsWith "{" then
            let ((kb, _), memo') := (slicePtxKnownBits64M k cfg allDefs t pcI 0 []).run kbMemo
            kbMemo := memo'
            if let some rep := evaluateUmmaDescKb gArch pcI ins.opcode "B" kb ins.sourceFile ins.sourceLine then
              ummaDescsChecked := ummaDescsChecked + 1
              if !rep.ok then
                ummaDescsInvalid := ummaDescsInvalid + 1
                for e in rep.errors do
                  errors := errors.push s!"pc={pcI}: {e}"
              ummaDescReports := ummaDescReports.push rep

  -- Post-pass: detect contiguous same-BB `ld/st.shared.b32` groups that `ptxas` fuses into
  -- `LDS.64`/`STS.64` (2-wide, 8B-aligned) or `LDS.128`/`STS.128` (4-wide, 16B-aligned),
  -- evaluate bank conflicts at the fused vector width, and compute exact effective SMEM wavefronts.
  let noBarrierOrAliasBetween (pcA pcB : Nat) (kind : AccessKind) : Bool := Id.run do
    let lo := min pcA pcB
    let hi := max pcA pcB
    for p in [lo + 1 : hi] do
      let pi := k.insts[p]!
      if pi.isLabel then return false
      if isBarrierOpcode pi.opcode then return false
      if isExplicitSmemAtomic pi.opcode then return false
      if kind == .load && isExplicitSmemStore pi.opcode then return false
      if kind == .store && isExplicitSmemLoad pi.opcode then return false
    return true
  let addrsShiftedBy (baseA candA : Array Nat) (mask : Nat) (delta : Nat) : Bool := Id.run do
    if baseA.size < 32 || candA.size < 32 then return false
    for l in [0:32] do
      if mask.testBit l then
        if (baseA[l]! + delta) % 0x100000000 != candA[l]! % 0x100000000 then
          return false
    return true
  let addrsAlignedTo (addrs : Array Nat) (mask : Nat) (al : Nat) : Bool := Id.run do
    if addrs.size < 32 || al == 0 then return false
    for l in [0:32] do
      if mask.testBit l then
        if addrs[l]! % al != 0 then return false
    return true
  let mut fusedMember : Array Bool := Array.replicate sites.size false
  let mut ptxasFusedGroups : Nat := 0
  let mut totalSmemWavefronts : Nat := 0
  let mut smemOpsB32 : Nat := 0
  let mut smemOpsB64 : Nat := 0
  let mut smemOpsB128 : Nat := 0
  for i in [0:sites.size] do
    if fusedMember[i]! then continue
    let si := sites[i]!
    if si.accessWidth == .b32 && (si.kind == .load || si.kind == .store) &&
       si.sampleAddrs.size == 32 && si.pc < cfg.pcToBb.size then
      let bb0 := cfg.pcToBb[si.pc]!
      let findOffsetIdx (delta : Nat) : Option Nat := Id.run do
        for j in [i + 1 : sites.size] do
          if fusedMember[j]! then continue
          let sj := sites[j]!
          if sj.pc ≥ cfg.pcToBb.size || cfg.pcToBb[sj.pc]! != bb0 then continue
          if sj.kind != si.kind || sj.accessWidth != .b32 || sj.activeMask != si.activeMask then continue
          if sj.sampleAddrs.size != 32 then continue
          if addrsShiftedBy si.sampleAddrs sj.sampleAddrs si.activeMask delta &&
             noBarrierOrAliasBetween si.pc sj.pc si.kind then
            return some j
        return none
      let try4? : Option (Array Nat) :=
        if addrsAlignedTo si.sampleAddrs si.activeMask 16 then
          match findOffsetIdx 4, findOffsetIdx 8, findOffsetIdx 12 with
          | some j1, some j2, some j3 => some #[i, j1, j2, j3]
          | _, _, _ => none
        else none
      let try2? : Option (Array Nat) :=
        if addrsAlignedTo si.sampleAddrs si.activeMask 8 then
          match findOffsetIdx 4 with
          | some j1 => some #[i, j1]
          | none => none
        else none
      let fusedSpec? : Option (AccessWidth × Array Nat × Nat × String) :=
        match try4?, try2? with
        | some idxs, _ => some (.b128, idxs, 4, "128-bit (STS.128/LDS.128)")
        | none, some idxs => some (.b64, idxs, 2, "64-bit (STS.64/LDS.64)")
        | none, none => none
      if let some (fusedW, idxs, grpCount, label) := fusedSpec? then
        let (fBcf, fMw, fEx) := fastMaskedBankStats si.kind fusedW si.activeMask (fun l => si.sampleAddrs[l.val]!)
        ptxasFusedGroups := ptxasFusedGroups + 1
        if fusedW == .b128 then smemOpsB128 := smemOpsB128 + 1 else smemOpsB64 := smemOpsB64 + 1
        totalSmemWavefronts := totalSmemWavefronts + (fusedW.numPhases + fEx)
        let mut anyConfScalar := false
        for idx in idxs do
          fusedMember := fusedMember.set! idx true
          let sm := sites[idx]!
          if !sm.bankConflictFree then anyConfScalar := true
          let (newTier, newScore) :=
            if !sm.bankConflictFree && fBcf then ("likely-ptxas-fused", 5)
            else (sm.impactTier, sm.priorityScore)
          sites := sites.set! idx {
            sm with
            ptxasFusedWidth? := some fusedW,
            ptxasFusedMaxWay? := some fMw,
            impactTier := newTier,
            priorityScore := newScore
          }
        if anyConfScalar && fBcf then
          warnings := warnings.push s!"{grpCount} contiguous `{si.opcode}` sites starting at pc={si.pc} are 1-way conflict-free if ptxas fuses to {label}; verify in SASS/ncu"
        continue
    -- Unfused site: count directly by native width
    totalSmemWavefronts := totalSmemWavefronts + si.totalWavefronts
    match si.accessWidth with
    | .b8 | .b16 | .b32 => smemOpsB32 := smemOpsB32 + 1
    | .b64 => smemOpsB64 := smemOpsB64 + 1
    | .b128 | .b256 | .ldmatrix_x1 | .ldmatrix_x2 | .ldmatrix_x4 => smemOpsB128 := smemOpsB128 + 1

  let ovRes : OvAuditResult :=
    if checkOverflow then auditPtxAddressOverflowFull k constArgs else {}
  let overflowFindings := ovRes.findings
  let verifiedAddressBounds := ovRes.verifiedBounds
  let verifiedAddrIr := ovRes.verifiedAddrIr
  for ov in overflowFindings do
    let loc := match ov.sourceFile, ov.sourceLine with
      | some sf, some sl => s!" ({sf}:{sl})"
      | _, _ => ""
    let msg := s!"{ov.kind.tag} pc={ov.pc}{loc}: {ov.detail}"
    if ov.proved then
      errors := errors.push msg
    else
      warnings := warnings.push msg

  let loopWarFindings := auditPtxLoopWarRaces k cfg allDefs maxLegalWarps constArgs
  for lw in loopWarFindings do
    errors := errors.push s!"LOOP-WAR-RACE ({lw.readLoc} `{lw.readOp}` vs {lw.writeLoc} `{lw.writeOp}`, loop hdr pc={lw.hdrPc}, `{lw.baseSym}` bytes [{lw.overlapLo}, {lw.overlapHi})): cross-warp SMEM write-after-read race across loop back-edge; add `__syncthreads()` (`bar.sync 0`) before loop end"

  let assumptions : Array String :=
    (constArgs.map (fun p => s!"{p.1}={p.2}") ++
     alignedArgs.map (fun p => s!"{p.1}%{p.2}=0")).toArray

  let (verifiedBarrierOps, barrierCertStatus) : List BarrierOp × String :=
    let opsL := barrierOps.toList
    let hasRead := opsL.any (fun o => match o with | .readRange _ _ _ => true | _ => false)
    if !barrierTruncated && !unknownStoreSeen && smemUninitReads == 0 && hasRead && checkBarrierProgSafe maxLegalWarps opsL then
      (opsL, "certified")
    else if barrierTruncated && (seenStore || hasRead) then
      ([], "refused_truncated_or_cfg")
    else
      ([], "none")

  return {
    name := k.name, arch := arch, ptxLines := k.rawLines.size,
    staticSmemBytes := k.staticSmem, localSpillOps := localSpills,
    ldmatrixOps := ldmOps, stmatrixOps := stmOps, wgmmaOps := wgmmaOps,
    wgmmaDescsChecked := wgmmaDescsChecked, wgmmaDescsInvalid := wgmmaDescsInvalid,
    wgmmaDescReports := wgmmaDescReports,
    tcgen05MmaOps := tc05MmaOps,
    ummaDescsChecked := ummaDescsChecked, ummaDescsInvalid := ummaDescsInvalid,
    ummaDescReports := ummaDescReports,
    tmaOps := tmaOps, tmemAllocCols := allocCols?,
    smemSitesTotal := sitesTotal, smemSitesSliced := sitesSliced,
    smemSitesBcf := sitesBcf, smemSitesConf := sitesConf,
    smemSitesHotConf := sitesHotConf, maskedSites := maskedSites,
    sites := sites, errors := errors, warnings := warnings,
    smemBoundsViolations := smemBoundsViolations,
    smemUninitReads := smemUninitReads,
    globalMemOps := globalMemOps,
    sharedMemOps := sharedMemOps,
    tmemCtaGroups := tmemCtaGroups,
    tmemMaxRowEnd := maxEndRow,
    tmemMaxColEnd := maxEndCol,
    smemAtomicOps := smemAtomicOps,
    smemAtomicContention := smemAtomicContention,
    hotAccidentalFp64 := ptxAccFp64Cnt,
    hotIntDivOps := hotPtxIntDiv,
    hotFp16ScalarOps := ptxFp16DevecCnt,
    smemLayoutConflicts := smemLayoutConflicts,
    unresolvedGenericMemOps := unresolvedGenericMemOps,
    globalSitesTotal := globalSitesTotal,
    globalSitesSliced := globalSitesSliced,
    globalSitesUncoalesced := globalSitesUncoalesced,
    globalSites := globalSites,
    assumptions := assumptions,
    constAssumptions := constArgs,
    alignedAssumptions := alignedArgs,
    totalSmemWavefronts := totalSmemWavefronts,
    smemOpsB32 := smemOpsB32,
    smemOpsB64 := smemOpsB64,
    smemOpsB128 := smemOpsB128,
    ptxasFusedGroups := ptxasFusedGroups,
    parametricSites := parametricSites,
    overflowFindings := overflowFindings,
    verifiedAddressBounds := verifiedAddressBounds,
    verifiedAddrIr := verifiedAddrIr,
    addrIrCertStatus := ovRes.addrIrCertStatus,
    verifiedBarrierNumWarps := maxLegalWarps,
    verifiedBarrierOps := verifiedBarrierOps,
    barrierCertStatus := barrierCertStatus,
    loopWarFindings := loopWarFindings
  }

/-- Audit an entire NVPTX module natively in Lean 4 (parallelized across kernels, with optional
    pre-audit vendor-kernel filtering to skip CUB/Thrust templates before slicing). -/
def auditPtxTextFiltered (ptx : String) (arch : String := "sm_100a") (maxSmemSites : Nat := 512)
    (alignedArgs : List (String × Nat) := [])
    (constArgs : List (String × Nat) := [])
    (firstPartyOnly : Bool := false)
    (checkOverflow : Bool := true)
    (maxWorkers : Nat := 8)
    (checkLint : Bool := false) :
    Array PtxKernelResult × Nat :=
  let (rawEntries, globalSmem, fileTable) := scanPtxRawEntries ptx
  let selected :=
    if firstPartyOnly then rawEntries.filter (fun (nm, _) => !isVendorMangledKernel nm)
    else rawEntries
  let omitted := rawEntries.size - selected.size
  let res := parallelMapBalanced selected (fun (_, body) => body.size) (fun (nm, body) =>
    let k := parsePtxKernelBody nm body globalSmem fileTable
    auditPtxKernel k arch maxSmemSites alignedArgs constArgs checkOverflow checkLint) maxWorkers
  (res, omitted)

/-- Audit an entire NVPTX module natively in Lean 4 (zero Python). -/
def auditPtxText (ptx : String) (arch : String := "sm_100a") (maxSmemSites : Nat := 512)
    (alignedArgs : List (String × Nat) := [])
    (constArgs : List (String × Nat) := []) :
    Array PtxKernelResult :=
  (auditPtxTextFiltered ptx arch maxSmemSites alignedArgs constArgs false).1


end TileCert.Isa
