/-
  TileCert/Isa/LoopWarCommon.lean
  ===============================
  ISA-agnostic CFG natural-loop & barrier-free boundary reachability engine for
  formally verified loop-carried shared-memory Write-After-Read (WAR) data-race
  detection across NVPTX, AMDGPU, NVIDIA SASS, and SPIR-V.

  All findings are backed by the formally proved soundness & completeness theorems
  in `TileCert.Isa.BarrierSoundness` (`checkLoopWarRaceFree_sound`,
  `checkLoopWarRaceFree_false_implies_race`, `loop_tail_barrier_sound`).
-/
import TileCert.Isa.Common
import TileCert.Isa.BarrierSoundness

namespace TileCert.Isa

/-- Exact natural-loop basic-block set for header `hdrBb` with back-edge sources `backBbs`. -/
def computeLoopBodyBbsCommon (preds : Array (Array Nat)) (hdrBb : Nat)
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

/-- Guarded-barrier reachability sets inside natural loop `loopBbs` with header `hdrBb`:
    - `afterBarBbs`: blocks reachable from a barrier block in `loopBbs` without looping via `hdrBb`.
    - `beforeBarBbs`: blocks in `loopBbs` that can reach a barrier block without looping via `hdrBb`.
    Filters out guarded barriers such as `if (iter > 0) __syncthreads();` before writes or
    `if (iter + 1 < N) __syncthreads();` after reads. -/
def computeGuardedBarrierBbs (preds succs : Array (Array Nat))
    (loopBbs : Std.HashSet Nat) (hdrBb : Nat) (barBbs : Array Nat) :
    Std.HashSet Nat × Std.HashSet Nat := Id.run do
  let numBbs := succs.size
  let mut afterBarBbs : Std.HashSet Nat := {}
  let mut qAb : Array Nat := #[]
  for b in barBbs do
    if b < numBbs then
      for su in succs[b]! do
        if loopBbs.contains su && su != hdrBb && !afterBarBbs.contains su then
          afterBarBbs := afterBarBbs.insert su
          qAb := qAb.push su
  while !qAb.isEmpty do
    let u := qAb[qAb.size - 1]!
    qAb := qAb.pop
    if u < numBbs then
      for su in succs[u]! do
        if loopBbs.contains su && su != hdrBb && !afterBarBbs.contains su then
          afterBarBbs := afterBarBbs.insert su
          qAb := qAb.push su

  let mut beforeBarBbs : Std.HashSet Nat := {}
  let mut qBb : Array Nat := #[]
  for b in barBbs do
    if b != hdrBb && b < preds.size then
      for pr in preds[b]! do
        if loopBbs.contains pr && !beforeBarBbs.contains pr then
          beforeBarBbs := beforeBarBbs.insert pr
          qBb := qBb.push pr
  while !qBb.isEmpty do
    let u := qBb[qBb.size - 1]!
    qBb := qBb.pop
    if u != hdrBb && u < preds.size then
      for pr in preds[u]! do
        if loopBbs.contains pr && !beforeBarBbs.contains pr then
          beforeBarBbs := beforeBarBbs.insert pr
          qBb := qBb.push pr

  return (afterBarBbs, beforeBarBbs)

/-- Collect barrier-free loop-entry writes (`preWrites`) and loop-tail reads (`postReads`)
    across any CFG represented by `(numBbs, preds, succs, blkRange)`.
    - Forward BFS from `hdrBb` stops at any `isBarrier`, skipping blocks in `afterBarBbs`.
    - Backward BFS from `backBbs` stops at any `isBarrier`, skipping blocks in `beforeBarBbs`. -/
def collectLoopBoundaryMemOps (numBbs : Nat) (preds succs : Array (Array Nat))
    (blkRange : Nat → Nat × Nat) (loopBbs : Std.HashSet Nat)
    (hdrBb : Nat) (backBbs : Array Nat)
    (afterBarBbs beforeBarBbs : Std.HashSet Nat)
    (isBarrier isWrite isRead : Nat → Bool) : Array Nat × Array Nat := Id.run do
  -- 1. Forward BFS from `hdrBb` inside `loopBbs` without crossing a full CTA barrier
  let mut preWrites : Array Nat := #[]
  let mut visFwd : Std.HashSet Nat := ({} : Std.HashSet Nat).insert hdrBb
  let mut qFwd : Array Nat := #[hdrBb]
  while !qFwd.isEmpty do
    let bb := qFwd[qFwd.size - 1]!
    qFwd := qFwd.pop
    if bb ≥ numBbs then continue
    let (st, en) := blkRange bb
    let mut hitBar := false
    for pc in [st : en] do
      if isBarrier pc then
        hitBar := true
        break
      if !afterBarBbs.contains bb && isWrite pc then
        if !preWrites.contains pc then
          preWrites := preWrites.push pc
    if !hitBar && bb < succs.size then
      for su in succs[bb]! do
        if loopBbs.contains su && su != hdrBb && !visFwd.contains su then
          visFwd := visFwd.insert su
          qFwd := qFwd.push su

  if preWrites.isEmpty then return (#[], #[])

  -- 2. Backward BFS from `backBbs` inside `loopBbs` without crossing a full CTA barrier
  let mut postReads : Array Nat := #[]
  let mut visBwd : Std.HashSet Nat := {}
  let mut qBwd : Array Nat := #[]
  for u in backBbs do
    if loopBbs.contains u && !visBwd.contains u then
      visBwd := visBwd.insert u
      qBwd := qBwd.push u
  while !qBwd.isEmpty do
    let bb := qBwd[qBwd.size - 1]!
    qBwd := qBwd.pop
    if bb ≥ numBbs then continue
    let (st, en) := blkRange bb
    let mut hitBar := false
    let mut pc := en
    while pc > st && !hitBar do
      pc := pc - 1
      if isBarrier pc then
        hitBar := true
        break
      if !beforeBarBbs.contains bb && isRead pc then
        if !postReads.contains pc then
          postReads := postReads.push pc
    if !hitBar && bb != hdrBb && bb < preds.size then
      for pr in preds[bb]! do
        if loopBbs.contains pr && !visBwd.contains pr then
          visBwd := visBwd.insert pr
          qBwd := qBwd.push pr

  return (preWrites, postReads)

/-- Verify a symmetric 2-warp `(write0, write1, barrier, read0, read1)` candidate via
    `BarrierSoundness.checkLoopWarRaceFree 2` and construct a witnessed `LoopWarFinding`
    whenever a cross-warp byte overlap is proved. -/
def checkLoopWarTwoWarp? (hdrPc writePc readPc : Nat)
    (baseSym readLoc writeLoc readOp writeOp : String)
    (wr0 wr1 rr0 rr1 : Nat × Nat) : Option LoopWarFinding :=
  let witness : List BarrierOp := [
    .writeRange 0 wr0.1 wr0.2,
    .writeRange 1 wr1.1 wr1.2,
    .barrier,
    .readRange 0 rr0.1 rr0.2,
    .readRange 1 rr1.1 rr1.2
  ]
  if !checkLoopWarRaceFree 2 witness then
    let (ovLo, ovHi) :=
      if rangesOverlap rr0.1 rr0.2 wr1.1 wr1.2 then
        (max rr0.1 wr1.1, min rr0.2 wr1.2)
      else
        (max rr1.1 wr0.1, min rr1.2 wr0.2)
    some {
      hdrPc, readPc, writePc, baseSym, readLoc, writeLoc,
      readOp, writeOp, overlapLo := ovLo, overlapHi := ovHi,
      witnessOps := witness
    }
  else
    none

/-- Verify a directed 2-warp `(write wWarp [wLo,wHi), barrier, read rWarp [rLo,rHi))`
    candidate via `BarrierSoundness.checkLoopWarRaceFree 2`. -/
def checkLoopWarDirected? (hdrPc writePc readPc : Nat)
    (baseSym readLoc writeLoc readOp writeOp : String)
    (wWarp rWarp wLo wHi rLo rHi ovLo ovHi : Nat) : Option LoopWarFinding :=
  let witness : List BarrierOp := [.writeRange wWarp wLo wHi, .barrier, .readRange rWarp rLo rHi]
  if !checkLoopWarRaceFree 2 witness then
    some {
      hdrPc, readPc, writePc, baseSym, readLoc, writeLoc,
      readOp, writeOp, overlapLo := ovLo, overlapHi := ovHi,
      witnessOps := witness
    }
  else
    none

/-- Serialize a `LoopWarFinding` to JSON (shared across PTX, AMDGPU, SASS, and SPIR-V). -/
def jsonLoopWarFinding (lw : LoopWarFinding) : String :=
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
    "\"evaluator\":\"tilecert_lean_native\"",
    "\"cert_replayed\":false"
  ] ++ "}"

/-- Emit kernel-checkable Lean 4 counterexample theorems (`checkLoopWarRaceFree_false_implies_race`)
    for all extracted `LoopWarFinding`s of a kernel. -/
def emitLoopWarCertLines (kIdx : Nat) (kTag memLabel : String)
    (findings : Array LoopWarFinding) : Array String := Id.run do
  let mut lines : Array String := #[]
  let mut lwIdx := 0
  for lw in findings do
    if !checkLoopWarRaceFree 2 lw.witnessOps then
      let defNm := s!"k{kIdx}_{kTag}_loop_war_body_{lwIdx}"
      let thmNm := s!"k{kIdx}_{kTag}_loop_war_race_{lwIdx}"
      let body := String.intercalate ", " (lw.witnessOps.map fmtBarrierOp)
      lines := lines.push s!"/-- Extracted loop-carried {memLabel} WAR race witness at loop hdr pc={lw.hdrPc} (`{sanitizeCommentStr lw.readOp}` vs `{sanitizeCommentStr lw.writeOp}`, `{sanitizeCommentStr lw.baseSym}` bytes [{lw.overlapLo}, {lw.overlapHi})). -/"
      lines := lines.push s!"def {defNm} : List BarrierOp := [ {body} ]"
      lines := lines.push ""
      lines := lines.push s!"theorem {thmNm} :"
      lines := lines.push s!"    ¬ TraceWarRaceFree 2 (unrollLoop {defNm} 2) :="
      lines := lines.push s!"  checkLoopWarRaceFree_false_implies_race 2 {defNm} (by decide)"
      lines := lines.push ""
      lwIdx := lwIdx + 1
  return lines

end TileCert.Isa
