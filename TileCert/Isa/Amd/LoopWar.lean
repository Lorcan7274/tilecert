/-
  TileCert/Isa/Amd/LoopWar.lean
  =============================
  CFG-aware loop-carried LDS Write-After-Read (WAR) data-race detector for
  AMDGPU CDNA3 (gfx942) & CDNA4 (gfx950) kernels, backed by the formally proved
  soundness & completeness theorems in `TileCert.Isa.BarrierSoundness`
  (`checkLoopWarRaceFree_sound`, `checkLoopWarRaceFree_false_implies_race`,
  `loop_tail_barrier_sound`).

  Detects the classic multi-wavefront GPU bug pattern:
    .LBB_loop:
        ds_write_* / buffer_load_* lds   // iter i+1 overwrites LDS
        s_barrier
        ...
        ds_read_*                         // iter i still reading LDS!
        // MISSING s_barrier before loop back-edge!
        s_cbranch_* .LBB_loop
  while filtering out:
    - single-wavefront workgroups (`max_flat_workgroup_size ≤ wavefront_size`)
    - loops without workgroup barriers (`s_barrier` / `s_barrier_wait*`) or using
      split barriers / ordered messages (`s_barrier_signal*` / `s_sendmsg*`)
    - double-buffered / ring-staged loops (`ivStrides`, `stageMod`, `hasAlignedBase`,
      or loop-carried VGPR/SGPR/`m0` address pointers)
    - disjoint LDS regions and wave-private LDS slices (exact 64-lane overlap check
      between Wave 0 and Wave 1, supporting both 1D and 2D workgroups).
-/
import TileCert.Isa.Amd.Symbolic

namespace TileCert.Isa

/-- Exact natural-loop basic-block set for header `hdrBb` with back-edge sources `backBbs`. -/
private def computeAmdLoopBodyBbs (preds : Array (Array Nat)) (hdrBb : Nat)
    (backBbs : Array Nat) : Std.HashSet Nat := Id.run do
  let mut inLoop : Std.HashSet Nat := ({} : Std.HashSet Nat).insert hdrBb
  let mut work : Array Nat := #[]
  for u in backBbs do
    if !inLoop.contains u then
      inLoop := inLoop.insert u
      work := work.push u
  while !work.isEmpty do
    let cur := work[work.size - 1]!
    work := work.pop
    if cur < preds.size then
      for p in preds[cur]! do
        if !inLoop.contains p then
          inLoop := inLoop.insert p
          work := work.push p
  return inLoop

/-- True iff the AMDGPU kernel uses 2D/3D workitem IDs (`tid.y` via `.amdhsa_system_vgpr_workitem_id`,
    packed `v0` bits `[19:10]`, or reading `v1` before defining `v1`). -/
def amdUsesTidY (lines : Array String) (instrs : Array AmdInstr) : Bool := Id.run do
  for raw in lines do
    if fastHasSub raw ".amdhsa_system_vgpr_workitem_id" then
      let ln := trimStr (stripInlineComment raw)
      if ln.startsWith ".amdhsa_system_vgpr_workitem_id" then
        let (_, rest) := splitFirstWs ln
        let (vTok, _) := splitFirstWs rest
        if let some d := parseNatHexOrDec? vTok then
          if d ≥ 1 then return true
    let low := raw.toLower
    if (fastHasSub low "v_bfe_u32" || fastHasSub low "v_lshrrev_b32") &&
       fastHasSub low "v0" && fastHasSub low "10" then
      return true
  -- Also detect cov4-style `v1` used before any write to `v1`
  let v1Key : Nat := 1
  for pc in [0:instrs.size] do
    let ins := instrs[pc]!
    let opUsesV1 (o : AmdOperand) : Bool :=
      match o with
      | .reg r => amdRegKey r == v1Key
      | _ => false
    let usesV1 : Bool :=
      match ins with
      | .mov _ s | .readfirstlane _ s => opUsesV1 s
      | .binOp _ _ a b => opUsesV1 a || opUsesV1 b
      | .triOp _ _ a b c => opUsesV1 a || opUsesV1 b || opUsesV1 c
      | .cmp _ _ _ _ a b => opUsesV1 a || opUsesV1 b
      | .dsMem _ _ _ a _ _ => opUsesV1 a
      | .laneShuffle _ _ s idx idx2 => opUsesV1 s || opUsesV1 idx || opUsesV1 idx2
      | .permlaneSwap _ _ s => amdRegKey s == v1Key
      | _ => false
    if usesV1 then return true
    let writesV1 : Bool :=
      match ins with
      | .mov d _ | .readfirstlane d _ | .binOp _ d _ _ | .triOp _ d _ _ _
      | .mbcntLo d | .mbcntHi d _ | .laneShuffle _ d _ _ _ | .permlaneSwap _ d _ =>
          amdRegKey d == v1Key
      | .dsMem _ _ _ _ _ (some rng) | .globalMem _ _ _ _ _ (some rng)
      | .scratch _ (some rng) | .invalidate rng =>
          rng.kind == .vgpr && rng.lo ≤ 1 && 1 ≤ rng.hi
      | _ => false
    if writesV1 then return false
  return false

private def isCustomSyncLine (raw : String) : Bool :=
  let clean := stripCommentsAndObjdump raw
  if clean.isEmpty || clean.endsWith ":" || clean.startsWith "." then false
  else
    let (opRaw, _) := splitFirstWs clean
    let op := stripEncSuffix opRaw.toLower
    op.startsWith "s_barrier_signal" || op.startsWith "s_sendmsg"

/-- Collect destination register key(s) written by an AMDGPU instruction. -/
private def amdDefRegKeys (ins : AmdInstr) : Array Nat :=
  match ins with
  | .mov d _ | .readfirstlane d _ | .binOp _ d _ _ | .triOp _ d _ _ _
  | .mbcntLo d | .mbcntHi d _ | .laneShuffle _ d _ _ _ | .permlaneSwap _ d _ =>
      #[amdRegKey d]
  | .dsMem _ _ _ _ _ (some rng) | .globalMem _ _ _ _ _ (some rng)
  | .scratch _ (some rng) | .invalidate rng => Id.run do
      let mut out : Array Nat := #[]
      let hi := min rng.hi (rng.lo + 15)
      for idx in [rng.lo : hi + 1] do
        out := out.push (amdRegKey { kind := rng.kind, idx := idx })
      return out
  | _ => #[]

/-- Collect source register keys read by an AMDGPU instruction. -/
private def amdSrcRegKeys (ins : AmdInstr) : Array Nat :=
  let pushOp (acc : Array Nat) (o : AmdOperand) : Array Nat :=
    match o with
    | .reg r => acc.push (amdRegKey r)
    | _ => acc
  match ins with
  | .mov _ s | .readfirstlane _ s => pushOp #[] s
  | .binOp _ _ a b => pushOp (pushOp #[] a) b
  | .triOp _ _ a b c => pushOp (pushOp (pushOp #[] a) b) c
  | .cmp _ _ _ _ a b => pushOp (pushOp #[] a) b
  | .dsMem _ _ _ a _ _ => pushOp #[] a
  | .globalMem _ _ _ a _ _ => pushOp #[] a
  | .laneShuffle _ _ s idx idx2 => pushOp (pushOp (pushOp #[] s) idx) idx2
  | .permlaneSwap _ _ s => #[amdRegKey s]
  | _ => #[]

/-- Compute registers that are loop-carried across header `hdrBb` of loop `loopBbs`:
    defined both strictly outside `loopBbs` and inside `loopBbs` (indicates double-buffering
    or ring-staging across loop iterations). Also checks whether `m0` is loop-carried. -/
private def computeAmdLoopCarried (instrs : Array AmdInstr) (lines : Array String)
    (loopInfo : LoopAnalysis) (loopBbs : Std.HashSet Nat) : (Std.HashSet Nat × Bool) := Id.run do
  let mut defOut : Std.HashSet Nat := {}
  let mut defIn : Std.HashSet Nat := {}
  let mut m0Out := false
  let mut m0In := false
  let mut m0SelfIn := false
  for pc in [0:instrs.size] do
    let bb := if pc < loopInfo.pcToBb.size then loopInfo.pcToBb[pc]! else 0
    let inside := loopBbs.contains bb
    for rk in amdDefRegKeys instrs[pc]! do
      if inside then defIn := defIn.insert rk
      else defOut := defOut.insert rk
    if pc < lines.size && fastHasSub lines[pc]! "m0" then
      if let some upd := parseM0Update? lines[pc]! then
        if inside then
          m0In := true
          match upd with
          | .bin _ a b =>
              if a == "m0" || b == "m0" then m0SelfIn := true
          | _ => pure ()
        else
          m0Out := true
  let mut carried : Std.HashSet Nat := {}
  for rk in defIn.toList do
    if defOut.contains rk then
      carried := carried.insert rk
  return (carried, m0SelfIn || (m0In && m0Out))

/-- Check whether an AMDGPU LDS site's address register depends on any register in `loopCarried`
    (by bounded backward trace through the latest definitions prior to `sitePc`). -/
private def amdSiteDependsOnCarried (instrs : Array AmdInstr)
    (allDefs : Std.HashMap Nat (Array Nat)) (loopCarried : Std.HashSet Nat)
    (m0Carried : Bool) (s : AmdSiteResult) : Bool := Id.run do
  if !s.ivStrides.isEmpty || s.stageMod.isSome || s.hasAlignedBase then
    return true
  if s.isDirectLds then
    return m0Carried
  if s.pc ≥ instrs.size then return true
  let initKey? : Option Nat :=
    match instrs[s.pc]! with
    | .dsMem _ _ _ (.reg r) _ _ => some (amdRegKey r)
    | _ => none
  let some rk0 := initKey? | return false
  let mut work : Array (Nat × Nat) := #[(rk0, s.pc)]
  let mut visited : Std.HashSet Nat := {}
  let mut steps := 0
  while !work.isEmpty && steps < 64 do
    steps := steps + 1
    let (rk, atPc) := work[work.size - 1]!
    work := work.pop
    if loopCarried.contains rk then return true
    -- Find nearest preceding definition of `rk` (and any in-loop defs if `atPc` is past them)
    if let some pcs := allDefs[rk]? then
      let mut best? : Option Nat := none
      for dPc in pcs do
        if dPc < atPc then
          best? := match best? with | none => some dPc | some b => some (max b dPc)
      if let some dPc := best? then
        if !visited.contains dPc then
          visited := visited.insert dPc
          for srk in amdSrcRegKeys instrs[dPc]! do
            work := work.push (srk, dPc)
  return false

/-- Exact active-lane byte intervals `[a, a + accessBytes)` for an `AmdSiteResult`
    (covering both primary `sampleAddrs` and dual-offset `sampleAddrs1`). -/
private def siteActiveIntervals (s : AmdSiteResult) : Array (Nat × Nat) := Id.run do
  let bytes := max 1 s.accessBytes
  let mut out : Array (Nat × Nat) := #[]
  if s.sampleAddrs.size == 64 then
    for l in [0:64] do
      if ((s.activeMask >>> l) &&& 1) == 1 then
        let a := s.sampleAddrs[l]!
        out := out.push (a, a + bytes)
  if s.sampleAddrs1.size == 64 then
    for l in [0:64] do
      if ((s.activeMask >>> l) &&& 1) == 1 then
        let a := s.sampleAddrs1[l]!
        out := out.push (a, a + bytes)
  return out

/-- Find an exact overlapping lane-pair `(wLo, wHi, rLo, rHi, ovLo, ovHi)` between a write site
    (in wave `wW`) and a read site (in wave `wR`). Zero bounding-box over-approximation! -/
private def findExactLaneOverlap? (wSite rSite : AmdSiteResult) :
    Option (Nat × Nat × Nat × Nat × Nat × Nat) := Id.run do
  let wInts := siteActiveIntervals wSite
  let rInts := siteActiveIntervals rSite
  if wInts.isEmpty || rInts.isEmpty then return none
  -- Quick bounding-box reject in O(n) before exact pair scan
  let mut wMin := wInts[0]!.1
  let mut wMax := wInts[0]!.2
  for (a, b) in wInts do
    if a < wMin then wMin := a
    if b > wMax then wMax := b
  let mut rMin := rInts[0]!.1
  let mut rMax := rInts[0]!.2
  for (a, b) in rInts do
    if a < rMin then rMin := a
    if b > rMax then rMax := b
  if wMax ≤ rMin || rMax ≤ wMin then return none
  for (wa, wb) in wInts do
    for (ra, rb) in rInts do
      let ovLo := max wa ra
      let ovHi := min wb rb
      if ovLo < ovHi then
        return some (wa, wb, ra, rb, ovLo, ovHi)
  return none

private def fmtAmdSiteLoc (s : AmdSiteResult) : String :=
  match s.sourceFile, s.sourceLine with
  | some sf, some sl => s!"{sf}:{sl}"
  | _, _ => s!"pc={s.pc}"

/-- Fast static CFG pre-check: returns `true` iff at least one natural loop in `loopInfo`
    contains an `s_barrier` (without split-barrier `s_barrier_signal`/`s_sendmsg`) AND has
    at least one unbarriered header LDS write (`ds_write*`/`buffer_load_* lds`) AND at least
    one unbarriered tail LDS read (`ds_read*`). Avoids running a Wave-1 simulation on kernels
    whose loops already have trailing/guarded barriers. -/
def hasAmdLoopWarCandidate (metaInfo : AmdKernelMeta) (lines : Array String)
    (instrs : Array AmdInstr) (loopInfo : LoopAnalysis) : Bool := Id.run do
  if let some maxWg := metaInfo.maxFlatWorkgroupSize then
    if maxWg ≤ metaInfo.wavefrontSize then return false
  if loopInfo.loopHdrs.isEmpty || loopInfo.blkStart.isEmpty then return false
  let numBbs := loopInfo.blkStart.size
  for (hdrBb, backBbs) in loopInfo.loopHdrs.toList do
    if hdrBb ≥ numBbs then continue
    let loopBbs := computeAmdLoopBodyBbs loopInfo.preds hdrBb backBbs
    let mut barBbs : Array Nat := #[]
    let mut hasCustomSync := false
    for bb in loopBbs.toList do
      if bb < numBbs then
        let mut bbHasBar := false
        for pc in [loopInfo.blkStart[bb]! : loopInfo.blkEnd[bb]!] do
          if pc < lines.size then
            if isBarrierLine lines[pc]! then bbHasBar := true
            if isCustomSyncLine lines[pc]! then hasCustomSync := true
        if bbHasBar then barBbs := barBbs.push bb
    if barBbs.isEmpty || hasCustomSync then continue

    let mut afterBarBbs : Std.HashSet Nat := {}
    let mut qAb : Array Nat := #[]
    for b in barBbs do
      for su in loopInfo.succs[b]! do
        if loopBbs.contains su && su != hdrBb && !afterBarBbs.contains su then
          afterBarBbs := afterBarBbs.insert su; qAb := qAb.push su
    while !qAb.isEmpty do
      let u := qAb[qAb.size - 1]!; qAb := qAb.pop
      if u < numBbs then
        for su in loopInfo.succs[u]! do
          if loopBbs.contains su && su != hdrBb && !afterBarBbs.contains su then
            afterBarBbs := afterBarBbs.insert su; qAb := qAb.push su

    let mut hasPreW := false
    let mut fwdVis : Std.HashSet Nat := ({} : Std.HashSet Nat).insert hdrBb
    let mut fwdQ : Array Nat := #[hdrBb]
    while !fwdQ.isEmpty && !hasPreW do
      let bb := fwdQ[fwdQ.size - 1]!; fwdQ := fwdQ.pop
      if bb ≥ numBbs then continue
      let mut hitBar := false
      for pc in [loopInfo.blkStart[bb]! : loopInfo.blkEnd[bb]!] do
        if pc < lines.size && isBarrierLine lines[pc]! then hitBar := true; break
        if !afterBarBbs.contains bb && pc < instrs.size then
          match instrs[pc]! with
          | .dsMem _ _ .store _ _ _ | .bufferLoadLds => hasPreW := true; break
          | _ => pure ()
      if !hitBar && !hasPreW then
        for su in loopInfo.succs[bb]! do
          if loopBbs.contains su && su != hdrBb && !fwdVis.contains su then
            fwdVis := fwdVis.insert su; fwdQ := fwdQ.push su
    if !hasPreW then continue

    let mut beforeBarBbs : Std.HashSet Nat := {}
    let mut qBb : Array Nat := #[]
    for b in barBbs do
      if b != hdrBb then
        for pr in loopInfo.preds[b]! do
          if loopBbs.contains pr && !beforeBarBbs.contains pr then
            beforeBarBbs := beforeBarBbs.insert pr; qBb := qBb.push pr
    while !qBb.isEmpty do
      let u := qBb[qBb.size - 1]!; qBb := qBb.pop
      if u != hdrBb && u < numBbs then
        for pr in loopInfo.preds[u]! do
          if loopBbs.contains pr && !beforeBarBbs.contains pr then
            beforeBarBbs := beforeBarBbs.insert pr; qBb := qBb.push pr

    let mut bwdVis : Std.HashSet Nat := {}
    let mut bwdQ : Array Nat := #[]
    for u in backBbs do
      if loopBbs.contains u && !bwdVis.contains u then
        bwdVis := bwdVis.insert u; bwdQ := bwdQ.push u
    while !bwdQ.isEmpty do
      let bb := bwdQ[bwdQ.size - 1]!; bwdQ := bwdQ.pop
      if bb ≥ numBbs then continue
      let st := loopInfo.blkStart[bb]!
      let en := loopInfo.blkEnd[bb]!
      let mut hitBar := false
      let mut k := en
      while k > st do
        k := k - 1
        if k < lines.size && isBarrierLine lines[k]! then hitBar := true; break
        if !beforeBarBbs.contains bb && k < instrs.size then
          match instrs[k]! with
          | .dsMem _ _ .load _ _ _ => return true
          | _ => pure ()
      if !hitBar && bb != hdrBb then
        for pr in loopInfo.preds[bb]! do
          if loopBbs.contains pr && !bwdVis.contains pr then
            bwdVis := bwdVis.insert pr; bwdQ := bwdQ.push pr
  return false

/-- Detect formally verified loop-carried cross-wavefront LDS WAR races across all natural
    loops in an AMDGPU kernel, using concrete 64-lane LDS site results for Wave 0 and Wave 1. -/
def auditAmdLoopWarRaces (metaInfo : AmdKernelMeta) (lines : Array String)
    (instrs : Array AmdInstr) (loopInfo : LoopAnalysis)
    (sitesW0 sitesW1 : Array AmdSiteResult) : Array LoopWarFinding := Id.run do
  -- Skip provably single-wavefront workgroups (e.g., max_flat_workgroup_size <= 64 on wave64)
  if let some maxWg := metaInfo.maxFlatWorkgroupSize then
    if maxWg ≤ metaInfo.wavefrontSize then return #[]
  if loopInfo.loopHdrs.isEmpty || loopInfo.blkStart.isEmpty then return #[]
  let numBbs := loopInfo.blkStart.size
  -- Index sites by PC for Wave 0 and Wave 1
  let mut w0ByPc : Std.HashMap Nat (Array AmdSiteResult) := {}
  for s in sitesW0 do
    w0ByPc := w0ByPc.insert s.pc ((w0ByPc[s.pc]?.getD #[]).push s)
  let mut w1ByPc : Std.HashMap Nat (Array AmdSiteResult) := {}
  for s in sitesW1 do
    w1ByPc := w1ByPc.insert s.pc ((w1ByPc[s.pc]?.getD #[]).push s)
  -- Lazy def-index (only built if a loop actually has both `preWrites` and `postReads`)
  let mut allDefsOpt : Option (Std.HashMap Nat (Array Nat)) := none

  let mut findings : Array LoopWarFinding := #[]
  let mut seenHdrs : Std.HashSet Nat := {}
  let hdrList := loopInfo.loopHdrs.toList.mergeSort (fun a b => a.1 < b.1)
  for (hdrBb, backBbs) in hdrList do
    if hdrBb ≥ numBbs || seenHdrs.contains hdrBb then continue
    let loopBbs := computeAmdLoopBodyBbs loopInfo.preds hdrBb backBbs
    -- Require at least one workgroup barrier inside the loop; skip split-barrier / sendmsg loops
    let mut barBbs : Array Nat := #[]
    let mut hasCustomSync := false
    for bb in loopBbs.toList do
      if bb < numBbs then
        let mut bbHasBar := false
        for pc in [loopInfo.blkStart[bb]! : loopInfo.blkEnd[bb]!] do
          if pc < lines.size then
            if isBarrierLine lines[pc]! then bbHasBar := true
            if isCustomSyncLine lines[pc]! then hasCustomSync := true
        if bbHasBar then barBbs := barBbs.push bb
    if barBbs.isEmpty || hasCustomSync then continue

    -- Guarded-barrier filter (e.g. `if (iter > 0) __syncthreads();` before writes, or
    -- `if (iter + 1 < N) __syncthreads();` after reads):
    -- `afterBarBbs` = BBs in `loopBbs` reachable from a barrier in `loopBbs` without looping via `hdrBb`.
    -- `beforeBarBbs` = BBs in `loopBbs` that can reach a barrier in `loopBbs` without looping via `hdrBb`.
    let mut afterBarBbs : Std.HashSet Nat := {}
    let mut qAb : Array Nat := #[]
    for b in barBbs do
      for su in loopInfo.succs[b]! do
        if loopBbs.contains su && su != hdrBb && !afterBarBbs.contains su then
          afterBarBbs := afterBarBbs.insert su
          qAb := qAb.push su
    while !qAb.isEmpty do
      let u := qAb[qAb.size - 1]!
      qAb := qAb.pop
      if u < numBbs then
        for su in loopInfo.succs[u]! do
          if loopBbs.contains su && su != hdrBb && !afterBarBbs.contains su then
            afterBarBbs := afterBarBbs.insert su
            qAb := qAb.push su

    let mut beforeBarBbs : Std.HashSet Nat := {}
    let mut qBb : Array Nat := #[]
    for b in barBbs do
      if b != hdrBb then
        for pr in loopInfo.preds[b]! do
          if loopBbs.contains pr && !beforeBarBbs.contains pr then
            beforeBarBbs := beforeBarBbs.insert pr
            qBb := qBb.push pr
    while !qBb.isEmpty do
      let u := qBb[qBb.size - 1]!
      qBb := qBb.pop
      if u != hdrBb && u < numBbs then
        for pr in loopInfo.preds[u]! do
          if loopBbs.contains pr && !beforeBarBbs.contains pr then
            beforeBarBbs := beforeBarBbs.insert pr
            qBb := qBb.push pr

    -- Forward BFS from `hdrBb` inside `loopBbs` without crossing `s_barrier`: collect `preWrites`
    let mut preWrites : Array Nat := #[]
    let mut fwdVisited : Std.HashSet Nat := ({} : Std.HashSet Nat).insert hdrBb
    let mut fwdQueue : Array Nat := #[hdrBb]
    while !fwdQueue.isEmpty do
      let bb := fwdQueue[fwdQueue.size - 1]!
      fwdQueue := fwdQueue.pop
      if bb ≥ numBbs then continue
      let mut hitBar := false
      for pc in [loopInfo.blkStart[bb]! : loopInfo.blkEnd[bb]!] do
        if pc < lines.size && isBarrierLine lines[pc]! then
          hitBar := true
          break
        if !afterBarBbs.contains bb then
          let hasWrite0 := (w0ByPc[pc]?.getD #[]).any (fun s => (s.isStore && s.kind == .store) || s.isDirectLds)
          let hasWrite1 := (w1ByPc[pc]?.getD #[]).any (fun s => (s.isStore && s.kind == .store) || s.isDirectLds)
          if hasWrite0 || hasWrite1 then
            if !preWrites.contains pc then preWrites := preWrites.push pc
      if !hitBar then
        for su in loopInfo.succs[bb]! do
          if loopBbs.contains su && su != hdrBb && !fwdVisited.contains su then
            fwdVisited := fwdVisited.insert su
            fwdQueue := fwdQueue.push su

    if preWrites.isEmpty then continue

    -- Backward BFS from `backBbs` inside `loopBbs` without crossing `s_barrier`: collect `postReads`
    let mut postReads : Array Nat := #[]
    let mut bwdVisited : Std.HashSet Nat := {}
    let mut bwdQueue : Array Nat := #[]
    for u in backBbs do
      if loopBbs.contains u && !bwdVisited.contains u then
        bwdVisited := bwdVisited.insert u
        bwdQueue := bwdQueue.push u
    while !bwdQueue.isEmpty do
      let bb := bwdQueue[bwdQueue.size - 1]!
      bwdQueue := bwdQueue.pop
      if bb ≥ numBbs then continue
      let st := loopInfo.blkStart[bb]!
      let en := loopInfo.blkEnd[bb]!
      let mut hitBar := false
      let mut k := en
      while k > st do
        k := k - 1
        if k < lines.size && isBarrierLine lines[k]! then
          hitBar := true
          break
        if !beforeBarBbs.contains bb then
          let hasRead0 := (w0ByPc[k]?.getD #[]).any (fun s => !s.isStore && s.kind == .load && !s.isDirectLds)
          let hasRead1 := (w1ByPc[k]?.getD #[]).any (fun s => !s.isStore && s.kind == .load && !s.isDirectLds)
          if hasRead0 || hasRead1 then
            if !postReads.contains k then postReads := postReads.push k
      if !hitBar && bb != hdrBb then
        for pr in loopInfo.preds[bb]! do
          if loopBbs.contains pr && !bwdVisited.contains pr then
            bwdVisited := bwdVisited.insert pr
            bwdQueue := bwdQueue.push pr

    if postReads.isEmpty then continue

    let allDefs : Std.HashMap Nat (Array Nat) :=
      match allDefsOpt with
      | some m => m
      | none => Id.run do
          let mut m : Std.HashMap Nat (Array Nat) := {}
          for pc in [0:instrs.size] do
            for rk in amdDefRegKeys instrs[pc]! do
              m := m.insert rk ((m[rk]?.getD #[]).push pc)
          return m
    allDefsOpt := some allDefs

    let (loopCarried, m0Carried) := computeAmdLoopCarried instrs lines loopInfo loopBbs
    let hdrPc := loopInfo.blkStart[hdrBb]!
    let mut foundForLoop := false
    let maxPre := min preWrites.size 24
    let maxPost := min postReads.size 24

    -- Pre-filter non-staged writes and reads once (O(W + R) instead of O(W * R))
    let mut w0Clean : Array (Nat × AmdSiteResult) := #[]
    let mut w1Clean : Array (Nat × AmdSiteResult) := #[]
    for wi in [0:maxPre] do
      let wPc := preWrites[wi]!
      for ws in (w0ByPc[wPc]?.getD #[]) do
        if ((ws.isStore && ws.kind == .store) || ws.isDirectLds) &&
           !amdSiteDependsOnCarried instrs allDefs loopCarried m0Carried ws then
          w0Clean := w0Clean.push (wPc, ws)
      for ws in (w1ByPc[wPc]?.getD #[]) do
        if ((ws.isStore && ws.kind == .store) || ws.isDirectLds) &&
           !amdSiteDependsOnCarried instrs allDefs loopCarried m0Carried ws then
          w1Clean := w1Clean.push (wPc, ws)

    let mut r0Clean : Array (Nat × AmdSiteResult) := #[]
    let mut r1Clean : Array (Nat × AmdSiteResult) := #[]
    for ri in [0:maxPost] do
      let rPc := postReads[ri]!
      for rs in (w0ByPc[rPc]?.getD #[]) do
        if !rs.isStore && rs.kind == .load && !rs.isDirectLds &&
           !amdSiteDependsOnCarried instrs allDefs loopCarried m0Carried rs then
          r0Clean := r0Clean.push (rPc, rs)
      for rs in (w1ByPc[rPc]?.getD #[]) do
        if !rs.isStore && rs.kind == .load && !rs.isDirectLds &&
           !amdSiteDependsOnCarried instrs allDefs loopCarried m0Carried rs then
          r1Clean := r1Clean.push (rPc, rs)

    -- Direction A: Wave 0 writes in `preWrites`, Wave 1 reads in `postReads`
    for (wPc, ws) in w0Clean do
      if foundForLoop then break
      for (rPc, rs) in r1Clean do
        if foundForLoop then break
        if let some (wLo, wHi, rLo, rHi, ovLo, ovHi) := findExactLaneOverlap? ws rs then
          let witness : List BarrierOp := [.writeRange 0 wLo wHi, .barrier, .readRange 1 rLo rHi]
          if !checkLoopWarRaceFree 2 witness then
            findings := findings.push {
              hdrPc := hdrPc, readPc := rPc, writePc := wPc,
              baseSym := "lds",
              readLoc := fmtAmdSiteLoc rs, writeLoc := fmtAmdSiteLoc ws,
              readOp := rs.opcode, writeOp := ws.opcode,
              overlapLo := ovLo, overlapHi := ovHi,
              witnessOps := witness
            }
            seenHdrs := seenHdrs.insert hdrBb
            foundForLoop := true

    -- Direction B: Wave 1 writes in `preWrites`, Wave 0 reads in `postReads`
    if !foundForLoop then
      for (wPc, ws) in w1Clean do
        if foundForLoop then break
        for (rPc, rs) in r0Clean do
          if foundForLoop then break
          if let some (wLo, wHi, rLo, rHi, ovLo, ovHi) := findExactLaneOverlap? ws rs then
            let witness : List BarrierOp := [.writeRange 1 wLo wHi, .barrier, .readRange 0 rLo rHi]
            if !checkLoopWarRaceFree 2 witness then
              findings := findings.push {
                hdrPc := hdrPc, readPc := rPc, writePc := wPc,
                baseSym := "lds",
                readLoc := fmtAmdSiteLoc rs, writeLoc := fmtAmdSiteLoc ws,
                readOp := rs.opcode, writeOp := ws.opcode,
                overlapLo := ovLo, overlapHi := ovHi,
                witnessOps := witness
              }
              seenHdrs := seenHdrs.insert hdrBb
              foundForLoop := true

  return findings

end TileCert.Isa
