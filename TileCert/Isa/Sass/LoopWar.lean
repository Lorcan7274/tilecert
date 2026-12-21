/-
  TileCert/Isa/Sass/LoopWar.lean
  ==============================
  CFG-aware loop-carried shared-memory Write-After-Read (WAR) data-race detector
  for compiled NVIDIA SASS (`sm_80`–`sm_121a`), reusing the shared CFG engine in
  `TileCert.Isa.LoopWarCommon` and backed by `TileCert.Isa.BarrierSoundness`.
-/
import TileCert.Isa.LoopWarCommon
import TileCert.Isa.Sass.Cfg

namespace TileCert.Isa

open TileCert.Hardware

/-- True for an unconditional CTA-wide barrier `BAR.SYNC 0x0` in SASS. -/
def isSassFullBar (ins : SassInstr) : Bool :=
  ins.baseOp == "BAR" &&
  (ins.opcode == "BAR.SYNC" || ins.opcode.startsWith "BAR.SYNC.") &&
  ins.guard.isNone &&
  (ins.operands.isEmpty || trimStr ins.operands[0]! == "0x0" || trimStr ins.operands[0]! == "0")

/-- True for async split-barrier / mbarrier / TMA / warpgroup pipeline syncs in SASS. -/
def isSassCustomSync (ins : SassInstr) : Bool :=
  let b := ins.baseOp
  let op := ins.opcode
  (b == "BAR" && (fastHasSub op ".ARV" || fastHasSub op ".RED" || fastHasSub op ".DEFER")) ||
  b == "UTCBAR" || b == "WARPGROUP" || b == "WARPGROUPSET" || b == "SYNCS" || b == "ARRIVES" ||
  b == "UCGABAR_ARV" || b == "UCGABAR_WAIT" || b == "UTMALDG" || b == "UTMASTG" ||
  b == "UTMAREDG" || b == "UBLKCP" || b == "UBLKRED"

/-- Extract the register key written by a SASS instruction (`0..255` for `R<n>`, `1000..1063` for `UR<n>`). -/
private def sassWrittenRegKey? (ins : SassInstr) : Option Nat :=
  let b := ins.baseOp
  if isNonRegWriteOp b || isPredOnlyWriteOp b ||
     b == "ISETP" || b == "UISETP" || b == "PLOP3" || b == "UPLOP3" ||
     b == "UR2UP" || b == "R2P" then none
  else
    let offP := skipPredPrefix ins.operands 0
    if ins.operands.size > offP then
      match parseSassReg ins.operands[offP]! with
      | some (.r i)  => some i
      | some (.ur i) => some (1000 + i)
      | _            => none
    else none

/-- Extract register keys read by a SASS instruction (including `[R<n>+off]` / `[UR<n>+off]`). -/
private def sassReadRegKeys (ins : SassInstr) : Array Nat := Id.run do
  let mut out : Array Nat := #[]
  let b := ins.baseOp
  let startIdx :=
    if isNonRegWriteOp b || b == "UR2UP" || b == "R2P" then 0
    else if isPredOnlyWriteOp b || b == "ISETP" || b == "UISETP" || b == "PLOP3" || b == "UPLOP3" then
      skipPredPrefix ins.operands 0
    else skipPredPrefix ins.operands 0 + 1
  for oi in [startIdx : ins.operands.size] do
    let tok := ins.operands[oi]!
    if fastHasSub tok "[" then
      if let some terms := parseSassMemTerms? tok then
        for (_, t) in terms do
          match parseSassReg t with
          | some (.r i)  => if !out.contains i then out := out.push i
          | some (.ur i) => let k := 1000 + i; if !out.contains k then out := out.push k
          | _ => pure ()
    else
      match parseSassReg tok with
      | some (.r i)  => if !out.contains i then out := out.push i
      | some (.ur i) => let k := 1000 + i; if !out.contains k then out := out.push k
      | _ => pure ()
  return out

/-- Compute registers that are loop-carried across header `hdrBb` (defined both outside and inside `loopBbs`). -/
private def computeSassLoopCarried (instrs : Array SassInstr) (blkRange : Nat → Nat × Nat)
    (numBbs : Nat) (loopBbs : Std.HashSet Nat) : Std.HashSet Nat := Id.run do
  let mut defOut : Std.HashSet Nat := {}
  let mut defIn : Std.HashSet Nat := {}
  for bi in [0:numBbs] do
    let (st, en) := blkRange bi
    let inside := loopBbs.contains bi
    for idx in [st:en] do
      if let some rk := sassWrittenRegKey? instrs[idx]! then
        if inside then defIn := defIn.insert rk
        else defOut := defOut.insert rk
  let mut carried : Std.HashSet Nat := {}
  for rk in defIn.toList do
    if defOut.contains rk then carried := carried.insert rk
  return carried

/-- True iff the SMEM address operand of `instrs[idx]` depends on any loop-carried register
    (indicating double-buffering / ring-staging). -/
private def sassAddrDependsOnCarried (instrs : Array SassInstr)
    (inLoopDefs : Std.HashMap Nat (Array Nat)) (loopCarried : Std.HashSet Nat)
    (idx : Nat) : Bool := Id.run do
  let ins := instrs[idx]!
  let some addrTok := ins.operands.find? (fun tok => fastHasSub tok "[") | return false
  let some terms := parseSassMemTerms? addrTok | return false
  let mut work : Array Nat := #[]
  let mut seen : Std.HashSet Nat := {}
  for (_, t) in terms do
    let k? : Option Nat := match parseSassReg t with
      | some (.r i) => some i
      | some (.ur i) => some (1000 + i)
      | _ => none
    if let some k := k? then
      if loopCarried.contains k then return true
      if !seen.contains k then
        seen := seen.insert k
        work := work.push k
  let mut steps := 0
  while !work.isEmpty && steps < 48 do
    steps := steps + 1
    let rk := work[work.size - 1]!
    work := work.pop
    for dIdx in (inLoopDefs[rk]?.getD #[]) do
      for srcK in sassReadRegKeys instrs[dIdx]! do
        if loopCarried.contains srcK then return true
        if !seen.contains srcK then
          seen := seen.insert srcK
          work := work.push srcK
  return false

/-- Compute the tight `[lo, hi)` byte span touched by active lanes of a concrete SASS SMEM eval. -/
private def evalConcreteByteSpan? (ev : ConcreteSmemEval) (w : AccessWidth) : Option (Nat × Nat) := Id.run do
  let bw := w.bytesPerAccess
  if bw == 0 || ev.addrsNat.size < 32 then return none
  let mut lo : Option Nat := none
  let mut hi : Nat := 0
  for l in [0:32] do
    if ((ev.activeMask >>> l) &&& 1) == 1 then
      let a := ev.addrsNat[l]!
      let bHi := a + bw
      lo := some (match lo with | none => a | some cur => min cur a)
      hi := max hi bHi
  match lo with
  | some l => if l < hi then some (l, hi) else none
  | none => none

private def fmtSassLoc (ins : SassInstr) : String :=
  match ins.sourceFile, ins.sourceLine with
  | some sf, some sl => s!"{sf}:{sl}"
  | _, _ => s!"0x{toHexStr ins.pc}"

/-- Forward-propagate abstract `SassState` across all blocks for a specific warp probe
    `(tidXBase, tidY, warpId)` and collect per-instruction concrete SMEM evaluations. -/
private def evalSassWarpSmemRanges (blocks : Array (Array SassInstr)) (pcToBlk : Std.HashMap Nat Nat)
    (labelToPc : Std.HashMap String Nat) (tidXBase tidY warpId : UInt32) :
    Std.HashMap Nat (Nat × Nat) := Id.run do
  let numBlks := blocks.size
  if numBlks == 0 then return {}
  let mut feas : Array (Option SassState) := Array.replicate numBlks none
  feas := feas.set! 0 (some {})
  let mut out : Std.HashMap Nat (Nat × Nat) := {}
  let mut flatIdx := 0
  for bi in [0:numBlks] do
    let blk := blocks[bi]!
    match feas[bi]! with
    | none =>
        flatIdx := flatIdx + blk.size
    | some st0 =>
        let mut st := st0
        for ins in blk do
          let deadG := match ins.guard with | some (true, _, 7) => true | _ => false
          if !deadG then
            if ins.baseOp == "BRA" || ins.baseOp == "ELECT" ||
               ins.baseOp == "BSSY" || ins.baseOp == "BSYNC" then
              st := { st with seenCondBranch := true }
            if let some (kind, width) := classifySassSmemOp ins.opcode ins.baseOp then
              if let some ev := evalSmemSiteConcrete st ins kind width then
                if let some span := evalConcreteByteSpan? ev width then
                  out := out.insert flatIdx span
            st := stepSassState st ins tidY warpId tidXBase
          flatIdx := flatIdx + 1
        let term? := if blk.isEmpty then none else analyzeTerminator labelToPc blk[blk.size - 1]!
        match term? with
        | none =>
            if bi + 1 < numBlks then
              feas := feas.set! (bi + 1) (mergeIntoOpt feas[bi + 1]! st)
        | some (tgt?, falls, cond?, _) =>
            let stTaken := refineBranchEdge st cond? true
            let stFall := refineBranchEdge st cond? false
            if let some tpc := tgt? then
              if let some dstBlk := pcToBlk.get? tpc then
                if dstBlk > bi && stTaken.activeWarpMask != 0 then
                  feas := feas.set! dstBlk (mergeIntoOpt feas[dstBlk]! stTaken)
            if falls && stFall.activeWarpMask != 0 && bi + 1 < numBlks then
              feas := feas.set! (bi + 1) (mergeIntoOpt feas[bi + 1]! stFall)
  return out

/-- Detect formally verified loop-carried cross-warp SMEM WAR data races in a SASS function,
    reusing `TileCert.Isa.LoopWarCommon` and `TileCert.Isa.BarrierSoundness`. -/
def auditSassLoopWarRaces (blocks : Array (Array SassInstr)) (pcToBlk : Std.HashMap Nat Nat)
    (labelToPc : Std.HashMap String Nat) (hasTidY hasWarpId : Bool) :
    Array LoopWarFinding := Id.run do
  let numBlks := blocks.size
  if numBlks == 0 then return #[]
  -- Build flat instruction array + per-block `[start, end)` ranges
  let mut instrs : Array SassInstr := #[]
  let mut blkStart : Array Nat := Array.replicate numBlks 0
  let mut blkEnd : Array Nat := Array.replicate numBlks 0
  for bi in [0:numBlks] do
    blkStart := blkStart.set! bi instrs.size
    for ins in blocks[bi]! do
      instrs := instrs.push ins
    blkEnd := blkEnd.set! bi instrs.size
  let blkRange (bi : Nat) : Nat × Nat :=
    if bi < numBlks then (blkStart[bi]!, blkEnd[bi]!) else (0, 0)

  let (preds, succs, loopHdrs, _) := computeSassLoopInfo blocks pcToBlk labelToPc
  if loopHdrs.isEmpty then return #[]

  -- Lazy Warp 0 / Warp 1 concrete SMEM range maps (computed only if a loop has candidate ops)
  let mut w0MapOpt : Option (Std.HashMap Nat (Nat × Nat)) := none
  let mut w1MapOpt : Option (Std.HashMap Nat (Nat × Nat)) := none
  let mut findings : Array LoopWarFinding := #[]
  let mut seenHdrs : Std.HashSet Nat := {}

  let hdrList := loopHdrs.toList.mergeSort (fun a b => a.1 < b.1)
  for (hdrBb, backBbs) in hdrList do
    if hdrBb ≥ numBlks || seenHdrs.contains hdrBb then continue
    let loopBbs := computeLoopBodyBbsCommon preds hdrBb backBbs
    -- Require at least one unconditional `BAR.SYNC 0`, skip async/mbarrier loops
    let mut barBbs : Array Nat := #[]
    let mut hasCustomSync := false
    for bb in loopBbs.toList do
      if bb < numBlks then
        let (st, en) := blkRange bb
        let mut bbHasBar := false
        for idx in [st:en] do
          let ins := instrs[idx]!
          let deadG := match ins.guard with | some (true, _, 7) => true | _ => false
          if deadG then continue
          if isSassFullBar ins then bbHasBar := true
          else if isSassCustomSync ins then hasCustomSync := true
        if bbHasBar then barBbs := barBbs.push bb
    if barBbs.isEmpty || hasCustomSync then continue

    let (afterBarBbs, beforeBarBbs) :=
      computeGuardedBarrierBbs preds succs loopBbs hdrBb barBbs
    let isBarFn (idx : Nat) : Bool :=
      idx < instrs.size && isSassFullBar instrs[idx]!
    let isWriteFn (idx : Nat) : Bool :=
      if idx ≥ instrs.size then false
      else
        let ins := instrs[idx]!
        let deadG := match ins.guard with | some (true, _, 7) => true | _ => false
        if deadG then false
        else match classifySassSmemOp ins.opcode ins.baseOp with
          | some (.store, _) => true
          | _ => false
    let isReadFn (idx : Nat) : Bool :=
      if idx ≥ instrs.size then false
      else
        let ins := instrs[idx]!
        let deadG := match ins.guard with | some (true, _, 7) => true | _ => false
        if deadG then false
        else match classifySassSmemOp ins.opcode ins.baseOp with
          | some (.load, _) => true
          | _ => false

    let (preWrites, postReads) :=
      collectLoopBoundaryMemOps numBlks preds succs blkRange loopBbs hdrBb backBbs
        afterBarBbs beforeBarBbs isBarFn isWriteFn isReadFn
    if preWrites.isEmpty || postReads.isEmpty then continue

    -- Lazily evaluate Warp 0 and Warp 1 concrete SMEM ranges
    let w0Map := match w0MapOpt with
      | some m => m
      | none => evalSassWarpSmemRanges blocks pcToBlk labelToPc 0 0 0
    w0MapOpt := some w0Map
    let w1Map := match w1MapOpt with
      | some m => m
      | none =>
          if hasTidY then evalSassWarpSmemRanges blocks pcToBlk labelToPc 0 1 0
          else if hasWarpId then evalSassWarpSmemRanges blocks pcToBlk labelToPc 0 0 1
          else evalSassWarpSmemRanges blocks pcToBlk labelToPc 32 0 1
    w1MapOpt := some w1Map

    let loopCarried := computeSassLoopCarried instrs blkRange numBlks loopBbs
    let mut inLoopDefs : Std.HashMap Nat (Array Nat) := {}
    for bb in loopBbs.toList do
      if bb < numBlks then
        let (st, en) := blkRange bb
        for idx in [st:en] do
          if let some rk := sassWrittenRegKey? instrs[idx]! then
            inLoopDefs := inLoopDefs.insert rk ((inLoopDefs[rk]?.getD #[]).push idx)

    let hdrPc := if blkStart[hdrBb]! < instrs.size then instrs[blkStart[hdrBb]!]!.pc else 0
    let maxPre := min preWrites.size 24
    let maxPost := min postReads.size 24

    let mut wInfos : Array (Nat × (Nat × Nat) × (Nat × Nat)) := #[]
    for wi in [0:maxPre] do
      let wIdx := preWrites[wi]!
      if sassAddrDependsOnCarried instrs inLoopDefs loopCarried wIdx then continue
      if let (some wr0, some wr1) := (w0Map[wIdx]?, w1Map[wIdx]?) then
        wInfos := wInfos.push (wIdx, wr0, wr1)
    if wInfos.isEmpty then continue

    let mut foundForLoop := false
    for ri in [0:maxPost] do
      if foundForLoop then break
      let rIdx := postReads[ri]!
      if sassAddrDependsOnCarried instrs inLoopDefs loopCarried rIdx then continue
      let (some rr0, some rr1) := (w0Map[rIdx]?, w1Map[rIdx]?) | continue
      let rIns := instrs[rIdx]!
      for (wIdx, wr0, wr1) in wInfos do
        let wIns := instrs[wIdx]!
        if let some finding :=
            checkLoopWarTwoWarp? hdrPc wIns.pc rIns.pc "smem"
              (fmtSassLoc rIns) (fmtSassLoc wIns) rIns.opcode wIns.opcode
              wr0 wr1 rr0 rr1 then
          findings := findings.push finding
          seenHdrs := seenHdrs.insert hdrBb
          foundForLoop := true
          break

  return findings

end TileCert.Isa
