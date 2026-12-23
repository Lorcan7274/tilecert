/-
  TileCert/Isa/Sass/Audit.lean — Main NVIDIA SASS kernel & module auditor.
-/
import TileCert.Isa.NumericLint
import TileCert.Isa.Sass.Cfg
import TileCert.Isa.Sass.Overflow
import TileCert.Isa.Sass.LoopWar

namespace TileCert.Isa

open TileCert.Hardware

/-! ### 6. Main SASS Kernel & File Auditor -/

/-- Audit one parsed SASS function and produce bank-conflict, parametric, coalescing, and anti-pattern findings. -/
def auditSassFunction (arch name : String) (lines : Array String) (checkGlobal : Bool := false)
    (checkOverflow : Bool := true) (checkLint : Bool := false) :
    SassKernelResult := Id.run do
  let mut instrs : Array SassInstr := #[]
  let mut labelToPc : Std.HashMap String Nat := {}
  let mut pendingLabels : Array String := #[]
  let mut curFile : Option String := none
  let mut curLine : Option Nat := none
  let mut hasTidY := false
  let mut hasWarpId := false
  for ln in lines do
    let tl := trimStr ln
    if let some (sf, sl) := parseLineInfoComment tl then
      curFile := some sf
      curLine := some sl
    else if tl.startsWith ".L" && tl.endsWith ":" && !fastHasSub tl " " then
      pendingLabels := pendingLabels.push (fastSlice tl 0 (tl.utf8ByteSize - 1))
    else if let some ins := parseSassLine tl curFile curLine then
      if !pendingLabels.isEmpty then
        for lbl in pendingLabels do
          labelToPc := labelToPc.insert lbl ins.pc
        pendingLabels := #[]
      if (ins.baseOp == "S2R" || ins.baseOp == "S2UR") && ins.operands.size ≥ 2 then
        let sr := trimStr ins.operands[1]!
        if sr == "SR_TID.Y" then hasTidY := true
        else if sr == "SR_WARPID" then hasWarpId := true
      instrs := instrs.push ins
  let (blocks, pcToBlk) := buildSassBlocks instrs labelToPc
  let numBlks := blocks.size
  let blkInLoop := computeSassLoopBlocks blocks pcToBlk labelToPc
  -- Forward DAG dataflow tables: feasible incoming states + structural fallback + BRX switch join.
  let mut feasIn   : Array (Option SassState) := Array.replicate numBlks none
  let mut structIn : Array (Option SassState) := Array.replicate numBlks none
  let mut blkEntry : Array SassState          := Array.replicate numBlks {}
  let mut brxJoin  : Option SassState := none
  if numBlks > 0 then
    feasIn := feasIn.set! 0 (some {})
    structIn := structIn.set! 0 (some {})

  let gpuArch? := parseSassGpuArch arch
  let mut sites : Array SassSiteResult := #[]
  let mut siteIdxByPc : Std.HashMap Nat Nat := {}
  let mut parametricSites : Array SassParamSiteResult := #[]
  let mut globalSites : Array SassGlobalSiteResult := #[]
  let mut tmaSites : Array SassTmaSiteResult := #[]
  let mut descSites : Array SassDescSiteResult := #[]
  let mut tmemSites : Array SassTmemSiteResult := #[]
  let mut stats : SassPatternStats := {}
  let mut conflictSites : Nat := 0
  let mut unresolvedSites : Nat := 0
  let mut errorSites : Nat := 0
  let mut warnings : Array String := #[]

  for bi in [0:numBlks] do
    let blk := blocks[bi]!
    let (st0, enteredViaStatic) : SassState × Bool :=
      match feasIn[bi]! with
      | some s => (s, true)
      | none   =>
          match structIn[bi]! with
          | some s => (s, true)
          | none   => (brxJoin.getD {}, false)
    blkEntry := blkEntry.set! bi st0
    let mut st : SassState := st0
    -- Track previous LDS/STS `(pc, sampleAddrs)` within a basic block to flag `ptxas` split-load patterns.
    let mut prevLds32 : Option (Nat × Array Nat) := none

    for ins in blk do
      -- Skip statically dead `@!PT` / `@!UPT` hardware delay/padding ops (e.g. `@!PT LDS RZ, [RZ]`)
      let deadGuard :=
        match ins.guard with
        | some (true, _, 7) => true
        | _ => false
      if deadGuard then continue
      let inLoop := blkInLoop.getD bi false
      let b := ins.baseOp
      let op := ins.opcode
      if b == "BRA" || b == "ELECT" || b == "BSSY" || b == "BSYNC" then
        st := { st with seenCondBranch := true }

      -- Update `sass-king` pattern counters
      if b == "LDS" then
        match sassLdsStsWidth op with
        | .b128 => stats := { stats with lds128 := stats.lds128 + 1 }
        | .b64  => stats := { stats with lds64 := stats.lds64 + 1 }
        | .b16  => stats := { stats with lds16 := stats.lds16 + 1 }
        | .b8   => stats := { stats with lds8 := stats.lds8 + 1 }
        | _     => stats := { stats with lds32 := stats.lds32 + 1 }
      else if b == "STS" then
        match sassLdsStsWidth op with
        | .b128 => stats := { stats with sts128 := stats.sts128 + 1 }
        | .b64  => stats := { stats with sts64 := stats.sts64 + 1 }
        | .b16  => stats := { stats with sts16 := stats.sts16 + 1 }
        | .b8   => stats := { stats with sts8 := stats.sts8 + 1 }
        | _     => stats := { stats with sts32 := stats.sts32 + 1 }
      else if b == "LDSM" then stats := { stats with ldsm := stats.ldsm + 1 }
      else if b == "STSM" then stats := { stats with stsm := stats.stsm + 1 }
      else if b == "LDGSTS" then stats := { stats with ldgsts := stats.ldgsts + 1 }
      else if b == "ATOMS" || b == "REDS" then stats := { stats with atoms := stats.atoms + 1 }
      else if b == "LDG" then
        if fastHasSub op ".128" || fastHasSub op ".256" then stats := { stats with ldg128 := stats.ldg128 + 1 }
        else if fastHasSub op ".64" then stats := { stats with ldg64 := stats.ldg64 + 1 }
        else if fastHasSub op ".U8" || fastHasSub op ".S8" || fastHasSub op ".8" ||
                fastHasSub op ".U16" || fastHasSub op ".S16" || fastHasSub op ".16" then
          stats := { stats with ldgNarrow := stats.ldgNarrow + 1 }
        else stats := { stats with ldg32 := stats.ldg32 + 1 }
      else if b == "STG" then
        if fastHasSub op ".128" || fastHasSub op ".256" then stats := { stats with stg128 := stats.stg128 + 1 }
        else if fastHasSub op ".64" then stats := { stats with stg64 := stats.stg64 + 1 }
        else if fastHasSub op ".U8" || fastHasSub op ".S8" || fastHasSub op ".8" ||
                fastHasSub op ".U16" || fastHasSub op ".S16" || fastHasSub op ".16" then
          stats := { stats with stgNarrow := stats.stgNarrow + 1 }
        else stats := { stats with stg32 := stats.stg32 + 1 }
      else if b == "LDL" then
        stats := { stats with ldlSpills := stats.ldlSpills + 1,
                              hotSpills := stats.hotSpills + (if inLoop then 1 else 0) }
      else if b == "STL" then
        stats := { stats with stlSpills := stats.stlSpills + 1,
                              hotSpills := stats.hotSpills + (if inLoop then 1 else 0) }
      else if b == "MUFU" then stats := { stats with mufuOps := stats.mufuOps + 1 }
      else if b == "CALL" then stats := { stats with localCalls := stats.localCalls + 1 }
      else if b == "HMMA" || b == "QMMA" || b == "OMMA" || b == "IMMA" || b == "DMMA" ||
              b == "BMMA" || isSassWgmmaOp b || (isSassUmmaDescOp b && b != "UTCCP") then
        stats := { stats with mmaOps := stats.mmaOps + 1 }
      if (classifySassTmaOp op b).isSome then
        stats := { stats with tmaOps := stats.tmaOps + 1 }
      if b == "LDTM" || b == "STTM" || b == "LDT" || b == "STT" ||
         b == "UTCCP" || b == "UTCSHIFT" then
        stats := { stats with tmemOps := stats.tmemOps + 1 }

      -- Audit TMA / bulk-copy SMEM alignment & architecture conformance
      if let some (tmaDir, smemIdx) := classifySassTmaOp op b then
        let ts := auditSassTmaSite gpuArch? st ins tmaDir smemIdx
        if !ts.ok then errorSites := errorSites + 1
        tmaSites := tmaSites.push ts

      -- Audit 64-bit Hopper WGMMA & Blackwell UMMA/UTCCP matrix descriptors (`gdesc[URn]`)
      if isSassWgmmaOp b || isSassUmmaDescOp b then
        let dss := auditSassDescSites gpuArch? st ins
        for ds in dss do
          if !ds.ok then errorSites := errorSites + 1
          descSites := descSites.push ds

      -- Audit Blackwell SM100 TMEM bounds (`LDTM`/`STTM`/`LDT`/`STT`/`UTCCP`/`UTC*MMA`) & `STTM` -> `UTC*MMA` fence hazards
      if b == "LDTM" || b == "STTM" || b == "LDT" || b == "STT" ||
         b == "UTCSHIFT" || isSassUmmaDescOp b then
        let tmss := auditSassTmemSites gpuArch? st ins
        for tms in tmss do
          if !tms.ok then errorSites := errorSites + 1
          tmemSites := tmemSites.push tms

      -- Audit shared-memory access sites
      if let some (kind, width) := classifySassSmemOp op b then
        let pushUnresolved (mask actLanes : Nat) : SassSiteResult := {
          pc := ins.pc, opcode := op, kind, accessWidth := width,
          activeMask := mask, activeLanes := actLanes, inLoop,
          sampleAddrs := #[], bankConflictFree := true,
          maxWay := 1, excessWavefronts := 0,
          misaligned := false, writeRace := false,
          hasParamBase := false, resolved := false,
          sourceFile := ins.sourceFile, sourceLine := ins.sourceLine
        }
        match evalSmemSiteConcrete st ins kind width with
        | some ev =>
            if !ev.bankConflictFree then conflictSites := conflictSites + 1
            if ev.misaligned || ev.writeRace then errorSites := errorSites + 1
            -- Detect split `LDS.32` pairs (e.g. `FBGEMM#6979` broken `LDS.64` alignment)
            if b == "LDS" && width == .b32 then
              match prevLds32 with
              | some (prevPc, prevAddrs) =>
                  let mut allAdj4 := true
                  for i in [0:32] do
                    if ev.addrsNat[i]! != prevAddrs[i]! + 4 then allAdj4 := false
                  if allAdj4 && ins.pc ≤ prevPc + 0x40 then
                    warnings := warnings.push s!"pc=0x{Nat.toDigits 16 prevPc |> String.ofList}/0x{Nat.toDigits 16 ins.pc |> String.ofList}: consecutive 32-bit `LDS` at +4B offset (possible `ptxas` `LDS.64` de-vectorization)"
              | none => pure ()
              prevLds32 := some (ins.pc, ev.addrsNat)
            else
              prevLds32 := none
            siteIdxByPc := siteIdxByPc.insert ins.pc sites.size
            sites := sites.push {
              pc := ins.pc, opcode := op, kind, accessWidth := width,
              activeMask := ev.activeMask, activeLanes := ev.activeLanes, inLoop,
              sampleAddrs := ev.addrsNat, bankConflictFree := ev.bankConflictFree,
              maxWay := ev.maxWay, excessWavefronts := ev.excessWavefronts,
              misaligned := ev.misaligned, writeRace := ev.writeRace,
              idempotentRedMask := ev.idempotentRedMask,
              hasParamBase := ev.hasParamBase, resolved := true,
              sourceFile := ins.sourceFile, sourceLine := ins.sourceLine
            }
        | none =>
            let mask := effectiveSmemMask st ins width
            let actLanes := popcount32 mask
            match ins.operands.find? (fun tok => fastHasSub tok "[") with
            | none => unresolvedSites := unresolvedSites + 1
            | some addrTok =>
                -- Check if `aval` is a 1-parameter strided affine `c[0x0][off]` expression;
                -- verify universally over all `P : Nat` via mod-128B periodicity (`Parametric.lean`).
                match evalMemAddr st addrTok with
                | .affine pname baseA coeffA _ =>
                    if baseA.size == 32 && coeffA.size == 32 then
                      let alignReq := width.bytesPerAccess
                      let evalAt (pVal : Nat) (l : Fin 32) : Nat :=
                        (baseA[l.val]! + coeffA[l.val]! * UInt32.ofNat pVal).toNat
                      let allAlignedAt (pVal : Nat) : Bool := Id.run do
                        for li in [0:32] do
                          if mask.testBit li then
                            if (baseA[li]! + coeffA[li]! * UInt32.ofNat pVal).toNat % alignReq != 0 then
                              return false
                        return true
                      let paramStep :=
                        (([1, 2, 4, 8, 16] : List Nat).find? (fun s => allAlignedAt (128 + s))).getD (max 4 alignReq)
                      let coeffGcd := Id.run do
                        let mut g : Nat := 128
                        for li in [0:32] do
                          if mask.testBit li then g := Nat.gcd g coeffA[li]!.toNat
                        return max 1 g
                      let allCoeffUniform : Bool := Id.run do
                        let mut first? : Option UInt32 := none
                        for li in [0:32] do
                          if mask.testBit li then
                            match first? with
                            | none => first? := some coeffA[li]!
                            | some c0 => if coeffA[li]! != c0 then return false
                        return true
                      let effPeriod :=
                        if allCoeffUniform then max paramStep (128 / coeffGcd)
                        else max paramStep (128 / coeffGcd)
                      let analysis := analyzeNvidiaSymbolicParam pname kind width mask evalAt paramStep effPeriod
                      let isPer :=
                        allCoeffUniform ||
                        (analysis.verdict != .alwaysConflict && analysis.allGoodBankDistinct)
                      let proofMeth := if isPer then "periodic_exact" else "bounded_sample"
                      let preStr :=
                        if isPer then analysis.precondition
                        else analysis.precondition ++ " (bounded sample: broadcast-dependent op on param)"
                      parametricSites := parametricSites.push {
                        pc := ins.pc, opcode := op, kind, accessWidth := width,
                        accessBytes := alignReq, isStore := kind == .store,
                        activeMask := mask, activeLanes := actLanes, inLoop,
                        paramName := analysis.paramName, modulus := analysis.modulus,
                        alignStep := analysis.alignStep, verdict := analysis.verdict,
                        precondition := preStr,
                        goodResidues := analysis.goodResidues, badResidues := analysis.badResidues,
                        worstWay := analysis.worstWay, worstWitness := analysis.worstWitness,
                        periodicityProved := isPer, proofMethod := proofMeth,
                        sourceFile := ins.sourceFile, sourceLine := ins.sourceLine
                      }
                    else
                      unresolvedSites := unresolvedSites + 1
                      siteIdxByPc := siteIdxByPc.insert ins.pc sites.size
                      sites := sites.push (pushUnresolved mask actLanes)
                | _ =>
                    unresolvedSites := unresolvedSites + 1
                    siteIdxByPc := siteIdxByPc.insert ins.pc sites.size
                    sites := sites.push (pushUnresolved mask actLanes)

      -- Optional global-memory 32B sector coalescing audit
      if checkGlobal then
        if let some (isSt, bpl) := classifySassGlobalOp op b then
          let addrOp? := ins.operands.find? (fun tok => fastHasSub tok "[")
          match addrOp? with
          | some addrTok =>
              let aval := evalMemAddr st addrTok
              match resolveConcreteAddr? fullWarpMask32 aval with
              | some (addrsU32, _) =>
                  let addrsNat := addrsU32.map UInt32.toNat
                  let fn : Fin 32 → Nat := fun l => addrsNat[l.val]!
                  let secs := (touchedSectors bpl fn).length
                  let opt := optimalSectorCount bpl
                  globalSites := globalSites.push {
                    pc := ins.pc, opcode := op, isStore := isSt,
                    bytesPerLane := bpl, inLoop,
                    distinctSectors := secs, optimalSectors := opt,
                    coalesced := secs ≤ opt, resolved := true,
                    sourceFile := ins.sourceFile, sourceLine := ins.sourceLine
                  }
              | none =>
                  globalSites := globalSites.push {
                    pc := ins.pc, opcode := op, isStore := isSt,
                    bytesPerLane := bpl, inLoop,
                    distinctSectors := 0, optimalSectors := optimalSectorCount bpl,
                    coalesced := true, resolved := false,
                    sourceFile := ins.sourceFile, sourceLine := ins.sourceLine
                  }
          | none => pure ()

      -- Advance register / predicate state
      st := stepSassState st ins

    -- Propagate block-exit state along forward CFG edges (ignoring back-edges to preserve loop-entry state).
    let term? := if blk.isEmpty then none else analyzeTerminator labelToPc blk[blk.size - 1]!
    match term? with
    | none =>
        if bi + 1 < numBlks then
          feasIn := feasIn.set! (bi + 1) (mergeIntoOpt feasIn[bi + 1]! st)
          structIn := structIn.set! (bi + 1) (mergeIntoOpt structIn[bi + 1]! st)
    | some (tgt?, falls, cond?, isIndirect) =>
        let stTaken := refineBranchEdge st cond? true
        let stFall := refineBranchEdge st cond? false
        let takenFeasible := stTaken.activeWarpMask != 0
        let fallFeasible := falls && stFall.activeWarpMask != 0
        if isIndirect && takenFeasible then
          let stBrx := { stTaken with seenCondBranch := true }
          brxJoin := if enteredViaStatic then some stBrx else mergeIntoOpt brxJoin stBrx
        if let some tpc := tgt? then
          if let some dstBlk := pcToBlk.get? tpc then
            if dstBlk > bi then
              structIn := structIn.set! dstBlk
                (mergeIntoOpt structIn[dstBlk]! (preserveNonZeroMask st.activeWarpMask stTaken))
              if takenFeasible then
                feasIn := feasIn.set! dstBlk (mergeIntoOpt feasIn[dstBlk]! stTaken)
            else if takenFeasible && bi - dstBlk ≤ 16 then
              -- Multi-iteration loop IV verification (`k = 1, 2, 3`) on inner loops:
              -- catches odd-stride bank conflicts or misalignments that only appear on `k ≥ 1`.
              if let some nextSt0 := advanceLoopHeaderState blkEntry[dstBlk]! stTaken then
                let mut curHdr := nextSt0
                let span := bi - dstBlk + 1
                for _iter in [0:3] do
                  let mut lFeas : Array (Option SassState) := Array.replicate span none
                  lFeas := lFeas.set! 0 (some curHdr)
                  let mut latchExit? : Option SassState := none
                  for offB in [0:span] do
                    let lj := dstBlk + offB
                    if let some ls0 := lFeas[offB]! then
                      let mut lst := ls0
                      let lblk := blocks[lj]!
                      for lins in lblk do
                        let deadG := match lins.guard with | some (true, _, 7) => true | _ => false
                        if deadG then continue
                        if lins.baseOp == "BRA" || lins.baseOp == "ELECT" ||
                           lins.baseOp == "BSSY" || lins.baseOp == "BSYNC" then
                          lst := { lst with seenCondBranch := true }
                        if let some (lkind, lwidth) := classifySassSmemOp lins.opcode lins.baseOp then
                          if let some ev := evalSmemSiteConcrete lst lins lkind lwidth then
                            let (s', c', u', e') :=
                              mergeSecondarySiteEval sites siteIdxByPc lins.pc ev conflictSites unresolvedSites errorSites
                            sites := s'; conflictSites := c'; unresolvedSites := u'; errorSites := e'
                        lst := stepSassState lst lins
                      if lj == bi then
                        latchExit? := some lst
                      else
                        let lterm? := if lblk.isEmpty then none else analyzeTerminator labelToPc lblk[lblk.size - 1]!
                        match lterm? with
                        | none =>
                            if offB + 1 < span then
                              lFeas := lFeas.set! (offB + 1) (mergeIntoOpt lFeas[offB + 1]! lst)
                        | some (ltgt?, lfalls, lcond?, _) =>
                            let lTaken := refineBranchEdge lst lcond? true
                            let lFall := refineBranchEdge lst lcond? false
                            if let some ltpc := ltgt? then
                              if let some ldst := pcToBlk.get? ltpc then
                                if ldst > lj && ldst ≤ bi && lTaken.activeWarpMask != 0 then
                                  let lOff := ldst - dstBlk
                                  lFeas := lFeas.set! lOff (mergeIntoOpt lFeas[lOff]! lTaken)
                            if lfalls && lFall.activeWarpMask != 0 && offB + 1 < span then
                              lFeas := lFeas.set! (offB + 1) (mergeIntoOpt lFeas[offB + 1]! lFall)
                  match latchExit? with
                  | none => break
                  | some lstEnd =>
                      let endTaken := refineBranchEdge lstEnd cond? true
                      if endTaken.activeWarpMask == 0 then break
                      match advanceLoopHeaderState curHdr endTaken with
                      | some nextHdr => curHdr := nextHdr
                      | none => break
        if falls && bi + 1 < numBlks then
          structIn := structIn.set! (bi + 1)
            (mergeIntoOpt structIn[bi + 1]! (preserveNonZeroMask st.activeWarpMask stFall))
          if fallFeasible then
            feasIn := feasIn.set! (bi + 1) (mergeIntoOpt feasIn[bi + 1]! stFall)

  -- Non-zero `(tid.y, warpid)` feasible-path probing when the kernel reads `SR_TID.Y` or `SR_WARPID`:
  -- catches unpadded row/warp strides and resolves warpspecialized consumer blocks (`warpid ≥ 1`).
  let probes : List (UInt32 × UInt32) :=
    (if hasTidY then [(1, 0)] else []) ++ (if hasWarpId then [(0, 1)] else [])
  for (pTidY, pWarpId) in probes do
    if numBlks == 0 then break
    let mut pFeas : Array (Option SassState) := Array.replicate numBlks none
    pFeas := pFeas.set! 0 (some {})
    for bi in [0:numBlks] do
      let some pst0 := pFeas[bi]! | continue
      let mut pst := pst0
      let blk := blocks[bi]!
      for ins in blk do
        let deadG := match ins.guard with | some (true, _, 7) => true | _ => false
        if deadG then continue
        if ins.baseOp == "BRA" || ins.baseOp == "ELECT" ||
           ins.baseOp == "BSSY" || ins.baseOp == "BSYNC" then
          pst := { pst with seenCondBranch := true }
        if let some (kind, width) := classifySassSmemOp ins.opcode ins.baseOp then
          if let some ev := evalSmemSiteConcrete pst ins kind width then
            let (s', c', u', e') :=
              mergeSecondarySiteEval sites siteIdxByPc ins.pc ev conflictSites unresolvedSites errorSites
            sites := s'; conflictSites := c'; unresolvedSites := u'; errorSites := e'
        pst := stepSassState pst ins pTidY pWarpId
      let term? := if blk.isEmpty then none else analyzeTerminator labelToPc blk[blk.size - 1]!
      match term? with
      | none =>
          if bi + 1 < numBlks then
            pFeas := pFeas.set! (bi + 1) (mergeIntoOpt pFeas[bi + 1]! pst)
      | some (tgt?, falls, cond?, _) =>
          let pTaken := refineBranchEdge pst cond? true
          let pFall := refineBranchEdge pst cond? false
          if let some tpc := tgt? then
            if let some dstBlk := pcToBlk.get? tpc then
              if dstBlk > bi && pTaken.activeWarpMask != 0 then
                pFeas := pFeas.set! dstBlk (mergeIntoOpt pFeas[dstBlk]! pTaken)
          if falls && pFall.activeWarpMask != 0 && bi + 1 < numBlks then
            pFeas := pFeas.set! (bi + 1) (mergeIntoOpt pFeas[bi + 1]! pFall)

  -- Detect same-base contiguous narrow global load/store bursts (`LDG`/`STG` <= 4B, >=4 adjacent offsets)
  let parseGlobalBaseOff? (raw : String) : Option (Nat × Int) := Id.run do
    let s := trimStr raw
    let n := s.utf8ByteSize
    let mut lb : Option Nat := none
    let mut rb : Option Nat := none
    for i in [0:n] do
      let ch := fastByteAt s i
      if ch == 91 then lb := some i
      else if ch == 93 then rb := some i
    let (some l, some r) := (lb, rb) | return none
    if r ≤ l + 1 then return none
    let inner := fastTrimSlice s (l + 1) r
    let m := inner.utf8ByteSize
    let mut baseReg? : Option Nat := none
    let mut offAcc : Int := 0
    let mut termStart := 0
    let mut termNeg := false
    let mut i := 0
    while i ≤ m do
      let isEnd := i == m
      let ch := if isEnd then 0 else fastByteAt inner i
      if isEnd || (i > termStart && (ch == 43 || ch == 45)) then
        let tok := fastTrimSlice inner termStart i
        if !tok.isEmpty then
          match parseSassReg tok with
          | some (.r rIdx) =>
              if termNeg || baseReg?.isSome then return none
              baseReg? := some rIdx
          | some .rz | some .urz => pure ()
          | some (.ur _) => return none
          | none =>
              match parseSassInt tok with
              | some k => offAcc := offAcc + (if termNeg then -k else k)
              | none => return none
        termStart := i + 1
        termNeg := (ch == 45)
      i := i + 1
    match baseReg? with
    | some rIdx => some (rIdx, offAcc)
    | none => none
  let mut gDevecBursts : Nat := 0
  let mut gDevecHotBursts : Nat := 0
  for bi in [0:numBlks] do
    let blk := blocks[bi]!
    let bHot := blkInLoop.getD bi false
    let mut gBursts : Std.HashMap (Bool × Nat × Nat) (Array (Int × Bool)) := {}
    let flushEntries (entries : Array (Bool × Nat × Nat × Array (Int × Bool)))
        (bCnt hCnt : Nat) (warns : Array String) : Nat × Nat × Array String := Id.run do
      let mut bc := bCnt
      let mut hc := hCnt
      let mut ws := warns
      for (isSt, bpl, rIdx, arr) in entries do
        for (runLen, o0, oLast, isHot) in findContiguousAccessBursts bpl arr do
          bc := bc + 1
          if isHot then hc := hc + 1
          let span := runLen * bpl
          let tgtW := if span ≥ 16 then "b128" else if span ≥ 8 then "b64" else "b32"
          let opNm := if isSt then "STG" else "LDG"
          let hotTag := if isHot then " (hot loop)" else ""
          ws := ws.push s!"GLOBAL-DEVEC{hotTag}: {runLen}x contiguous {bpl}B `{opNm}` on [R{rIdx}+{o0}..+{oLast}] ({span}B span; vectorizable to {tgtW})"
      return (bc, hc, ws)
    for ins in blk do
      let deadG := match ins.guard with | some (true, _, 7) => true | _ => false
      if deadG then continue
      let b := ins.baseOp
      let op := ins.opcode
      if let some (isSt, bpl) := classifySassGlobalOp op b then
        if bpl ≤ 4 then
          if let some addrTok := ins.operands.find? (fun tok => fastHasSub tok "[") then
            if let some (rIdx, off) := parseGlobalBaseOff? addrTok then
              let key := (isSt, bpl, rIdx)
              let prev := gBursts.getD key #[]
              gBursts := gBursts.insert key (prev.push (off, bHot))
      -- Flush any burst whose base register (or 64-bit pair high register) is overwritten
      if !isNonRegWriteOp b && !isPredOnlyWriteOp b &&
         b != "ISETP" && b != "UISETP" && b != "PLOP3" && b != "UPLOP3" then
        let offP := skipPredPrefix ins.operands 0
        if ins.operands.size > offP then
          if let some (.r dstIdx) := parseSassReg ins.operands[offP]! then
            let widthRegs : Nat :=
              if fastHasSub op ".128" then 4
              else if fastHasSub op ".64" || fastHasSub op ".WIDE" || b == "CS2R" || b == "MOV64IUR" then 2
              else 1
            let mut toFlush : Array (Bool × Nat × Nat × Array (Int × Bool)) := #[]
            let mut nextMap : Std.HashMap (Bool × Nat × Nat) (Array (Int × Bool)) := {}
            for ((isSt, bpl, br), arr) in gBursts.toList do
              let overlaps := (br ≥ dstIdx && br < dstIdx + widthRegs) ||
                              (br + 1 ≥ dstIdx && br + 1 < dstIdx + widthRegs)
              if overlaps then toFlush := toFlush.push (isSt, bpl, br, arr)
              else nextMap := nextMap.insert (isSt, bpl, br) arr
            if !toFlush.isEmpty then
              let (bc', hc', ws') := flushEntries toFlush gDevecBursts gDevecHotBursts warnings
              gDevecBursts := bc'; gDevecHotBursts := hc'; warnings := ws'
              gBursts := nextMap
    if !gBursts.isEmpty then
      let allEntries := gBursts.toList.toArray.map (fun ((isSt, bpl, br), arr) => (isSt, bpl, br, arr))
      let (bc', hc', ws') := flushEntries allEntries gDevecBursts gDevecHotBursts warnings
      gDevecBursts := bc'; gDevecHotBursts := hc'; warnings := ws'
  stats := { stats with globalDevecBursts := gDevecBursts, globalDevecHotBursts := gDevecHotBursts }

  if stats.hotSpills > 0 then
    warnings := warnings.push s!"PATTERN-09: {stats.hotSpills} local-memory register spill op(s) (`LDL`/`STL`) inside detected loop(s)"
  else if stats.ldlSpills + stats.stlSpills > 0 then
    warnings := warnings.push s!"PATTERN-09: {stats.ldlSpills} `LDL` + {stats.stlSpills} `STL` local-memory register spill op(s)"

  -- Static ISA numeric lowering guardrails (delegated to TileCert.Isa.NumericLint)
  let isLegitFp64Name := TileCert.Isa.isLegitFp64KernelName name
  let mut hotCalls : Nat := 0
  let mut hotF32ToF64 : Nat := 0
  let mut hotFp64Alu : Nat := 0
  let mut hotF64ToF32 : Nat := 0
  let mut hotI2F : Nat := 0
  let mut hotMufuRcp : Nat := 0
  let mut hotMufuRcp64h : Nat := 0
  let mut hotF2I : Nat := 0
  let mut hotFp16Scalar : Nat := 0
  let mut hotFp16Packed : Nat := 0
  for bi in [0:numBlks] do
    if !blkInLoop.getD bi false then continue
    let blk := blocks[bi]!
    for ins in blk do
      let deadG := match ins.guard with | some (true, _, 7) => true | _ => false
      if deadG then continue
      let b := ins.baseOp
      let op := ins.opcode
      if b == "CALL" then
        hotCalls := hotCalls + 1
      else if b == "F2F" then
        if fastHasSub op ".F64.F32" then hotF32ToF64 := hotF32ToF64 + 1
        else if fastHasSub op ".F32.F64" then hotF64ToF32 := hotF64ToF32 + 1
      else if b == "DADD" || b == "DMUL" || b == "DFMA" || b == "DSETP" || b == "DMNMX" then
        hotFp64Alu := hotFp64Alu + 1
      else if b == "I2F" && (fastHasSub op ".RP" || fastHasSub op ".F64") then
        hotI2F := hotI2F + 1
      else if b == "MUFU" && fastHasSub op ".RCP64H" then
        hotMufuRcp64h := hotMufuRcp64h + 1
      else if b == "MUFU" && fastHasSub op ".RCP" then
        hotMufuRcp := hotMufuRcp + 1
      else if b == "F2I" && (fastHasSub op ".TRUNC" || fastHasSub op ".F64") then
        hotF2I := hotF2I + 1
      else if b == "HADD" || b == "HMUL" || b == "HFMA" then
        hotFp16Scalar := hotFp16Scalar + 1
      else if b == "HADD2" || b == "HMUL2" || b == "HFMA2" then
        -- On SM70+ SASS, both scalar FP16/BF16 and packed FP16x2/BF16x2 use HADD2/HMUL2/HFMA2.
        -- Scalar ops broadcast every non-RZ register source with `.H0_H0`/`.H1_H1` (e.g. `R18.H0_H0`);
        -- zeroing idioms (`-RZ, RZ, 0, 0`) have no `R<digit>` sources and are ignored.
        let mut hasRegSrc := false
        let mut allRegBroadcast := true
        for oi in [1:ins.operands.size] do
          let tok := (trimStr ins.operands[oi]!).replace "-" "" |>.replace "|" ""
          if tok.startsWith "R" && tok.length ≥ 2 && !tok.startsWith "RZ" then
            let c1 := (tok.toList.getD 1 ' ')
            if c1.isDigit then
              hasRegSrc := true
              if !(fastHasSub tok ".H0_H0" || fastHasSub tok ".H1_H1") then
                allRegBroadcast := false
        if hasRegSrc then
          if allRegBroadcast then hotFp16Scalar := hotFp16Scalar + 1
          else hotFp16Packed := hotFp16Packed + 1
  let hotIntDivCnt :=
    if hotMufuRcp64h > 0 && hotI2F > 0 && hotF2I > 0 then hotMufuRcp64h
    else if hotI2F > 0 && hotMufuRcp > 0 && hotF2I > 0 then hotMufuRcp
    else 0
  if checkLint then
    let (nlCounts, nlWarns) := TileCert.Isa.finalizeNumericLint
      isLegitFp64Name "`CALL`" hotCalls hotF32ToF64 hotFp64Alu hotF64ToF32
      hotIntDivCnt s!"emulated integer div/rem sequence ({hotI2F} I2F, {hotMufuRcp64h + hotMufuRcp} MUFU.RCP*, {hotF2I} F2I)"
      hotFp16Scalar hotFp16Packed "FP16/BF16 ALU ops (`HADD`/`HMUL`/`HFMA` or `.H0_H0` `H*2`) with 0 packed `H*2` ops"
    warnings := warnings ++ nlWarns
    stats := { stats with
      hotNumericSlowpaths := nlCounts.hotNumericSlowpaths,
      hotAccidentalFp64 := nlCounts.hotAccidentalFp64,
      hotIntDivOps := nlCounts.hotIntDivOps,
      hotFp16ScalarOps := nlCounts.hotFp16ScalarOps
    }

  let ovRes : OvAuditResult :=
    if checkOverflow then auditSassAddressOverflowFull instrs labelToPc else {}
  let overflowFindings := ovRes.findings
  let verifiedAddressBounds := ovRes.verifiedBounds
  let verifiedAddrIr := ovRes.verifiedAddrIr
  for ov in overflowFindings do
    let loc := match ov.sourceFile, ov.sourceLine with
      | some sf, some sl => s!" ({sf}:{sl})"
      | _, _ => ""
    if ov.proved then
      errorSites := errorSites + 1
    else
      warnings := warnings.push s!"{ov.kind.tag} pc=0x{toHexStr ov.pc}{loc}: {ov.detail}"

  let loopWarFindings := auditSassLoopWarRaces blocks pcToBlk labelToPc hasTidY hasWarpId
  for lw in loopWarFindings do
    errorSites := errorSites + 1
    let _ := lw
  let barrierCertStatus :=
    if loopWarFindings.isEmpty then "none" else "counterexample_proved"

  return {
    name, arch, totalInstrs := instrs.size,
    sites, parametricSites, globalSites,
    tmaSites, descSites, tmemSites, stats,
    conflictSites, unresolvedSites, errorSites, warnings,
    overflowFindings, verifiedAddressBounds, verifiedAddrIr,
    addrIrCertStatus := ovRes.addrIrCertStatus,
    loopWarFindings, barrierCertStatus
  }

/-- Audit all functions in a `cuobjdump --dump-sass` / `nvdisasm` text dump in parallel. -/
def auditSassText (text : String) (archOverride : Option String := none)
    (checkGlobal : Bool := false) (checkOverflow : Bool := true)
    (maxWorkers : Nat := 8) (checkLint : Bool := false) : Array SassKernelResult :=
  let funcs := splitSassFunctions text
  parallelMapBalanced funcs (fun (_, _, bodyLines) => bodyLines.size + 1) (fun (detectedArch, fnName, bodyLines) =>
    let arch := archOverride.getD detectedArch
    auditSassFunction arch fnName bodyLines checkGlobal checkOverflow checkLint) maxWorkers


end TileCert.Isa
