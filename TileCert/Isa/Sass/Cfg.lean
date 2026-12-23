/-
  TileCert/Isa/Sass/Cfg.lean — SASS function splitter, basic-block CFG,
  loop detector, and TMA/WGMMA/UMMA/TMEM descriptor auditors.
-/
import TileCert.Isa.Sass.Eval
import TileCert.Isa.Ptx.Descriptors

namespace TileCert.Isa

open TileCert.Hardware

/-! ### 5. Function Splitter & Loop Detector -/

/-- Parse `EF_CUDA_SM<N>` architecture tag from an `nvdisasm` `.headerflags` line. -/
def parseNvdisasmArch? (line : String) : Option String := Id.run do
  if !fastHasSub line "EF_CUDA_SM" then return none
  let parts := line.splitOn "EF_CUDA_SM"
  if parts.length < 2 then return none
  let tail := parts[1]!
  let n := tail.utf8ByteSize
  let mut k := 0
  while k < n do
    let b := fastByteAt tail k
    if 48 ≤ b && b ≤ 57 then k := k + 1 else break
  if k == 0 then return none
  return some s!"sm_{fastSlice tail 0 k}"

/-- Parse an `nvdisasm` `.section` directive:
    - `.section .text.<name>,...` → `some (some name)` (starts a new kernel)
    - `.section <other>,...`      → `some none` (ends current kernel; skips `.nv.info`/`.rodata`/etc.) -/
def parseNvdisasmSection? (t : String) : Option (Option String) := Id.run do
  if !t.startsWith ".section" then return none
  -- Must be `.section` followed by whitespace (not `.sectioninfo`)
  if t.utf8ByteSize ≤ 8 then return none
  let b8 := fastByteAt t 8
  if b8 != 32 && b8 != 9 then return none
  let (_, rest0) := fastSplitFirstWs t
  let rest := trimStr rest0
  if rest.startsWith ".text." then
    let after := fastSlice rest 6 rest.utf8ByteSize
    let n := after.utf8ByteSize
    let mut k := 0
    while k < n do
      let b := fastByteAt after k
      if b == 44 || b == 32 || b == 9 || b == 34 then break
      k := k + 1
    if k > 0 then return some (some (fastSlice after 0 k))
  return some none

/-- True if the payload after a leading `/*pc*/` comment is an assembler data/metadata directive
    (e.g. `.byte`, `.word`, `.short`, `.zero`, `.align`) rather than a SASS instruction. -/
private def isLeadingPcDirective (t : String) : Bool :=
  match t.splitOn "*/" with
  | _ :: rest :: _ => (trimStr rest).startsWith "."
  | _ => false

/-- Fast zero-allocation check for a leading `/*` (SASS `/*pc*/` instruction line) after whitespace. -/
@[inline] private def isSassPcCommentLine (s : String) : Bool := Id.run do
  let n := s.utf8ByteSize
  let mut i := 0
  while i < n && isAsciiWs (fastByteAt s i) do i := i + 1
  return i + 1 < n && fastByteAt s i == 47 && fastByteAt s (i + 1) == 42

/-- Split a `cuobjdump --dump-sass` / `nvdisasm` dump into `(arch, funcName, lines)`. -/
def splitSassFunctions (text : String) : Array (String × String × Array String) := Id.run do
  let rawLines := fastSplitLines text
  let mut curArch := "sm_90a"
  let mut fnArch := "sm_90a"
  let mut curName : Option String := none
  let mut inNonTextSection := false
  let mut curBody : Array String := #[]
  let mut out : Array (String × String × Array String) := #[]
  for ln in rawLines do
    if curName.isSome && isSassPcCommentLine ln then
      curBody := curBody.push ln
      continue
    let b0 := firstNonWsByte ln
    if b0 == 0 then
      if curName.isSome then curBody := curBody.push ln
      continue
    let t := trimStr ln
    if fastHasSub t "arch = sm_" then
      let parts := t.splitOn "arch = "
      if parts.length ≥ 2 then
        curArch := trimStr parts[1]!
    else if fastHasSub t "code for sm_" then
      let parts := t.splitOn "code for "
      if parts.length ≥ 2 then
        curArch := trimStr parts[1]!
    else if let some a := parseNvdisasmArch? t then
      curArch := a
    else if t.startsWith ".target" then
      let (_, rest) := fastSplitFirstWs t
      let a := trimStr rest
      if a.startsWith "sm_" then curArch := a
    else if fastHasSub t "Function : " then
      if let some nm := curName then
        if !curBody.isEmpty then out := out.push (fnArch, nm, curBody)
      let parts := t.splitOn "Function : "
      fnArch := curArch
      curName := some (if parts.length ≥ 2 then trimStr parts[1]! else "sass_kernel")
      inNonTextSection := false
      curBody := #[]
    else if let some secName? := parseNvdisasmSection? t then
      if let some nm := curName then
        if !curBody.isEmpty then out := out.push (fnArch, nm, curBody)
      fnArch := curArch
      curName := secName?
      inNonTextSection := secName?.isNone
      curBody := #[]
    else if curName.isSome then
      curBody := curBody.push ln
    else if !inNonTextSection && (parseLeadingPc t).isSome && !isLeadingPcDirective t then
      -- Bare nvdisasm snippet without `Function :` or `.section .text.` header
      fnArch := curArch
      curName := some "sass_kernel"
      curBody := #[ln]
  if let some nm := curName then
    if !curBody.isEmpty then out := out.push (fnArch, nm, curBody)
  return out

/-- Resolve a SASS `BRA` target token: either a hex/decimal PC (`0x1a0`) from `cuobjdump`,
    or a symbolic label (`.L_x_12` / `` `(.L_x_12) ``) from `nvdisasm`. -/
def resolveBranchTarget? (labelToPc : Std.HashMap String Nat) (rawTok : String) : Option Nat := Id.run do
  if let some k := parseSassInt rawTok then
    return if k ≥ 0 then some k.toNat else none
  let s0 := trimStr rawTok
  let n := s0.utf8ByteSize
  let mut lo := 0
  let mut hi := n
  while lo < hi && (fastByteAt s0 lo == 96 || fastByteAt s0 lo == 40) do -- '`' or '('
    lo := lo + 1
  while hi > lo && fastByteAt s0 (hi - 1) == 41 do -- ')'
    hi := hi - 1
  if lo < hi then
    return labelToPc.get? (fastSlice s0 lo hi)
  return none

/-- Detect backward `BRA` loop intervals `(targetPc, branchPc)` in a SASS instruction list. -/
def detectSassLoops (instrs : Array SassInstr) (labelToPc : Std.HashMap String Nat := {}) :
    Array (Nat × Nat) := Id.run do
  let mut loops : Array (Nat × Nat) := #[]
  for ins in instrs do
    if ins.baseOp == "BRA" && ins.operands.size ≥ 1 then
      let targetTok := ins.operands[ins.operands.size - 1]!
      if let some tgt := resolveBranchTarget? labelToPc targetTok then
        if tgt ≤ ins.pc then
          loops := loops.push (tgt, ins.pc)
  return loops

def pcInLoop (loops : Array (Nat × Nat)) (pc : Nat) : Bool :=
  loops.any fun (lo, hi) => lo ≤ pc && pc ≤ hi

/-! ### 5.5. Basic-Block CFG, Sound Join & Dead-Branch Pruning -/

/-- Sound lattice join of two abstract `SassState`s at a CFG merge point:
    entries agreeing across both predecessors survive; differing or missing entries drop to `.unknown`. -/
def joinSassState (s1 s2 : SassState) : SassState := Id.run do
  let mut rRegs : Std.HashMap Nat SassVal := {}
  for (k, v1) in s1.rRegs.toList do
    if let some v2 := s2.rRegs.get? k then
      if v1 == v2 then rRegs := rRegs.insert k v1
  let mut urRegs : Std.HashMap Nat SassVal := {}
  for (k, v1) in s1.urRegs.toList do
    if let some v2 := s2.urRegs.get? k then
      if v1 == v2 then urRegs := urRegs.insert k v1
  let mut urKb : Std.HashMap Nat KnownBits32 := {}
  for (k, kb1) in s1.urKb.toList do
    if let some kb2 := s2.urKb.get? k then
      let j := kb32Join kb1 kb2
      if j.mask != 0 then urKb := urKb.insert k j
  let mut bflySym : Std.HashMap Nat Nat := {}
  for (k, m1) in s1.bflySym.toList do
    if let some m2 := s2.bflySym.get? k then
      let m := m1 &&& m2
      if m != 0 then bflySym := bflySym.insert k m
  let mut bflyPartner : Std.HashMap Nat (Nat × Nat) := {}
  for (k, p1) in s1.bflyPartner.toList do
    if let some p2 := s2.bflyPartner.get? k then
      if p1 == p2 then bflyPartner := bflyPartner.insert k p1
  let mut pMasks : Std.HashMap Nat KnownBits32 := {}
  for (k, kb1) in s1.pMasks.toList do
    if let some kb2 := s2.pMasks.get? k then
      let j := kb32Join kb1 kb2
      if j.mask != 0 then pMasks := pMasks.insert k j
  let mut upVals : Std.HashMap Nat Bool := {}
  for (k, b1) in s1.upVals.toList do
    if let some b2 := s2.upVals.get? k then
      if b1 == b2 then upVals := upVals.insert k b1
  let mut localMem : Std.HashMap Nat SassVal := {}
  for (k, v1) in s1.localMem.toList do
    if let some v2 := s2.localMem.get? k then
      if v1 == v2 then localMem := localMem.insert k v1
  return {
    rRegs, urRegs, urKb, bflySym, bflyPartner, pMasks, upVals, localMem,
    activeWarpMask := s1.activeWarpMask ||| s2.activeWarpMask,
    seenCondBranch := s1.seenCondBranch || s2.seenCondBranch,
    sttmPending := s1.sttmPending || s2.sttmPending
  }

/-- Merge `incoming` into an optional accumulated block-entry state. -/
def mergeIntoOpt (cur : Option SassState) (inc : SassState) : Option SassState :=
  match cur with
  | none    => some inc
  | some s0 => some (joinSassState s0 inc)

/-- Extract `(targetPc?, hasFallthrough, condPred?, isIndirect)` for a block terminator
    (`BRA`/`BRX`/`BRXU`/`EXIT`/`RET`). -/
def analyzeTerminator (labelToPc : Std.HashMap String Nat) (ins : SassInstr) :
    Option (Option Nat × Bool × Option (Bool × Bool × Nat) × Bool) :=
  let b := ins.baseOp
  if b == "EXIT" || b == "RET" then
    let cond? := ins.guard
    some (none, cond?.isSome, cond?, false)
  else if b == "BRX" || b == "BRXU" || b == "JMX" || b == "JMXU" then
    -- Indirect switch / uniform jump table (`BRX R10 ...` / `BRXU UR4 ...` / `JMX` / `JMXU`).
    let cond? := ins.guard
    some (none, cond?.isSome, cond?, true)
  else if b == "BRA" then
    let tgt? : Option Nat :=
      if ins.operands.size ≥ 1 then
        resolveBranchTarget? labelToPc ins.operands[ins.operands.size - 1]!
      else none
    -- `BRA.U [!]UP0, 0x...` carries its uniform predicate in operand 0; `@P0 BRA 0x...` in `ins.guard`.
    let cond? : Option (Bool × Bool × Nat) :=
      match ins.guard with
      | some g => some g
      | none   => if ins.operands.size ≥ 2 then parsePredToken ins.operands[0]! else none
    let falls := cond?.isSome || fastHasSub ins.opcode ".DIV"
    some (tgt?, falls, cond?, false)
  else if b == "CALL" then
    -- In-function relative subroutine call (`CALL.REL.NOINC 0xcc70`): propagate caller state into callee entry.
    if ins.operands.size ≥ 1 then
      match resolveBranchTarget? labelToPc ins.operands[ins.operands.size - 1]! with
      | some tgt => some (some tgt, true, none, false)
      | none     => none
    else none
  else
    none

/-- Refine uniform predicates (`UP0..UP6`) and the SIMT active-lane mask along the taken
    or fallthrough edge of a conditional terminator (`@P EXIT`, `@P BRA`, `BRA.U`) using
    3-valued `KnownBits32` predicate upper-bound pruning (`kb32MayBeTrue` / `kb32MayBeFalse`). -/
def refineBranchEdge (st : SassState) (pred? : Option (Bool × Bool × Nat))
    (taken : Bool) : SassState :=
  match pred? with
  | none => st
  | some p =>
      let s1 :=
        match p with
        | (neg, true, idx) =>
            if idx < 7 then
              let val := if taken then !neg else neg
              { st with upVals := st.upVals.insert idx val }
            else st
        | _ => st
      let kb := st.evalPredKb (some p)
      let laneMask := (if taken then kb32MayBeTrue kb else kb32MayBeFalse kb).toNat
      { s1 with activeWarpMask := st.activeWarpMask &&& laneMask }

def preserveNonZeroMask (baseMask : Nat) (s : SassState) : SassState :=
  if s.activeWarpMask == 0 then { s with activeWarpMask := baseMask } else s

/-- Split a SASS instruction array into basic blocks `(blocks, pcToBlockIdx)` at `BRA` targets
    and immediately after `BRA`/`EXIT`/`RET` terminators. -/
def buildSassBlocks (instrs : Array SassInstr) (labelToPc : Std.HashMap String Nat := {}) :
    Array (Array SassInstr) × Std.HashMap Nat Nat := Id.run do
  if instrs.isEmpty then return (#[], {})
  let mut pcToIdx : Std.HashMap Nat Nat := {}
  for i in [0:instrs.size] do
    pcToIdx := pcToIdx.insert instrs[i]!.pc i
  let mut isLeader : Array Bool := Array.replicate instrs.size false
  isLeader := isLeader.set! 0 true
  for i in [0:instrs.size] do
    let ins := instrs[i]!
    if let some (tgt?, _, _, _) := analyzeTerminator labelToPc ins then
      if let some tpc := tgt? then
        if let some tidx := pcToIdx.get? tpc then
          isLeader := isLeader.set! tidx true
      if i + 1 < instrs.size then
        isLeader := isLeader.set! (i + 1) true
  let mut blocks : Array (Array SassInstr) := #[]
  let mut pcToBlk : Std.HashMap Nat Nat := {}
  let mut cur : Array SassInstr := #[]
  for i in [0:instrs.size] do
    if i > 0 && isLeader[i]! && !cur.isEmpty then
      let bIdx := blocks.size
      pcToBlk := pcToBlk.insert cur[0]!.pc bIdx
      blocks := blocks.push cur
      cur := #[]
    cur := cur.push instrs[i]!
  if !cur.isEmpty then
    let bIdx := blocks.size
    pcToBlk := pcToBlk.insert cur[0]!.pc bIdx
    blocks := blocks.push cur
  return (blocks, pcToBlk)

/-- Compute CFG `(preds, succs, loopHdrs, bbDepth)` for SASS basic blocks using dominator back-edges. -/
def computeSassLoopInfo (blocks : Array (Array SassInstr)) (pcToBlk : Std.HashMap Nat Nat)
    (labelToPc : Std.HashMap String Nat := {}) :
    Array (Array Nat) × Array (Array Nat) × Std.HashMap Nat (Array Nat) × Array Nat := Id.run do
  let numBlks := blocks.size
  if numBlks == 0 then return (#[], #[], {}, #[])
  let mut succs : Array (Array Nat) := Array.replicate numBlks #[]
  let mut preds : Array (Array Nat) := Array.replicate numBlks #[]
  for bi in [0:numBlks] do
    let blk := blocks[bi]!
    let mut s : Array Nat := #[]
    let term? := if blk.isEmpty then none else analyzeTerminator labelToPc blk[blk.size - 1]!
    match term? with
    | none =>
        if bi + 1 < numBlks then s := s.push (bi + 1)
    | some (tgt?, falls, _, _) =>
        if let some tpc := tgt? then
          if let some dst := pcToBlk.get? tpc then
            if !s.contains dst then s := s.push dst
        if falls && bi + 1 < numBlks then
          if !s.contains (bi + 1) then s := s.push (bi + 1)
    succs := succs.set! bi s
    for dst in s do
      if dst < numBlks && !(preds[dst]!.contains bi) then
        preds := preds.set! dst (preds[dst]!.push bi)
  let (_, loopHdrs, bbDepth) := computeNaturalLoops succs
  return (preds, succs, loopHdrs, bbDepth)

/-- Compute exact per-basic-block CFG natural-loop membership for SASS using dominator back-edges
    (`h` dominates `u`), avoiding false positives from cold upward jumps to shared merge blocks. -/
def computeSassLoopBlocks (blocks : Array (Array SassInstr)) (pcToBlk : Std.HashMap Nat Nat)
    (labelToPc : Std.HashMap String Nat := {}) : Array Bool :=
  let (_, _, _, bbDepth) := computeSassLoopInfo blocks pcToBlk labelToPc
  bbDepth.map (· > 0)

/-- Resolve a `SassVal` to concrete 32-lane addresses `(addrsU32, isUniformAddr)` when either
    concrete or uniform-coefficient affine (uniform constant-bank base offset). -/
def resolveConcreteAddr? (mask : Nat) (aval : SassVal) : Option (Array UInt32 × Bool) :=
  match aval with
  | .unif v _ => some (Array.replicate 32 v, true)
  | .vec a _ dm =>
      if a.size == 32 && (mask &&& dm) == mask then some (a, SassVal.uniformOnMask mask a) else none
  | .affine _ base coeff _ =>
      if base.size == 32 && coeff.size == 32 && SassVal.uniformOnMask mask coeff then
        some (base, SassVal.uniformOnMask mask base)
      else none
  | .unknown => none

/-- Concrete SMEM site evaluation shared across Pass 0, multi-iteration loop IV checks,
    and non-zero `(tid.y, warpid)` probes. -/
structure ConcreteSmemEval where
  addrsNat          : Array Nat
  bankConflictFree  : Bool
  maxWay            : Nat
  excessWavefronts  : Nat
  misaligned        : Bool
  writeRace         : Bool
  idempotentRedMask : Option Nat := none
  activeMask        : Nat
  activeLanes       : Nat
  hasParamBase      : Bool

@[inline] def effectiveSmemMask (st : SassState) (ins : SassInstr) (width : AccessWidth) : Nat :=
  let rawMask := st.guardMask ins.guard &&& st.activeWarpMask
  match width with
  | .ldmatrix_x1 => rawMask &&& 0xff
  | .ldmatrix_x2 => rawMask &&& 0xffff
  | _ => rawMask

def evalSmemSiteConcrete (st : SassState) (ins : SassInstr)
    (kind : AccessKind) (width : AccessWidth) : Option ConcreteSmemEval := Id.run do
  let some addrTok := ins.operands.find? (fun tok => fastHasSub tok "[") | return none
  let mask := effectiveSmemMask st ins width
  let actLanes := popcount32 mask
  let aval := evalMemAddr st addrTok
  let some (addrsU32, isUnifAddr) := resolveConcreteAddr? mask aval | return none
  let addrsNat := addrsU32.map UInt32.toNat
  let hasUnknownGuard := ins.guard.isSome && (st.evalGuardMask ins.guard).isNone
  let useCompacted := width.loadCompacts kind mask || (hasUnknownGuard && width.canCompact kind)
  let (bcf0, mw0, ex0) := fastMaskedBankStatsArrC kind width useCompacted mask addrsNat
  let electedUnif := isUnifAddr && (st.seenCondBranch || ins.guard.isSome)
  let (bcf, mw, ex) :=
    if kind == .atomic && (electedUnif || hasUnknownGuard) then (true, 1, 0)
    else (bcf0, mw0, ex0)
  let alignBytes := width.bytesPerAccess
  let mut mis := false
  for i in [0:32] do
    if mask.testBit i && alignBytes > 1 && addrsNat[i]! % alignBytes != 0 then
      mis := true
  let evalStoreValSym (valTok : String) (w : AccessWidth) : Nat :=
    match parseSassReg valTok with
    | some .rz | some .urz | some (.ur _) => 0x1f
    | some (.r idx) =>
        let words := match w with | .b128 => 4 | .b64 => 2 | _ => 1
        Id.run do
          let mut m := 0x1f
          for k in [0:words] do m := m &&& getRegBflySym st (idx + k)
          return m
    | none => 0
  let isIdempotentBroadcastStore (redMask : Nat) : Bool :=
    if redMask == 0 then false
    else Id.run do
      let bytes := width.bytesPerAccess
      let nonRed := 0x1f ^^^ redMask
      for i in [0:32] do
        if mask.testBit i then
          let ai := addrsNat[i]!
          for j in [i + 1:32] do
            if mask.testBit j then
              let aj := addrsNat[j]!
              -- Check byte-range overlap `[ai, ai+bytes)` vs `[aj, aj+bytes)`
              if ai < aj + bytes && aj < ai + bytes then
                if ai != aj || ((i ^^^ j) &&& nonRed) != 0 then
                  return false
      return true
  let (wr, idemMask) : Bool × Option Nat :=
    if kind == .store then
      if hasUnknownGuard || electedUnif then (false, none)
      else if fastCheckMaskedWarpByteWriteRaceFreeArr width mask addrsNat then (false, none)
      else if ins.baseOp == "STS" && ins.operands.size ≥ 2 then
        let rm := evalStoreValSym ins.operands[1]! width
        if isIdempotentBroadcastStore rm then (false, some rm)
        else (true, none)
      else (true, none)
    else (false, none)
  return some {
    addrsNat, bankConflictFree := bcf, maxWay := mw, excessWavefronts := ex,
    misaligned := mis, writeRace := wr, idempotentRedMask := idemMask,
    activeMask := mask, activeLanes := actLanes,
    hasParamBase := aval.isParamBase
  }

/-- Build the next-iteration loop-header state from `hdrSt` and `latchSt`:
    preserves loop-invariant registers from `hdrSt` while advancing concrete loop-carried registers. -/
def advanceLoopHeaderState (hdrSt latchSt : SassState) : Option SassState := Id.run do
  let mut changed := false
  let mut rRegs := hdrSt.rRegs
  for (k, vLatch) in latchSt.rRegs.toList do
    if vLatch != .unknown then
      if let some vHdr := hdrSt.rRegs.get? k then
        if vHdr != .unknown && vLatch != vHdr then
          rRegs := rRegs.insert k vLatch
          changed := true
  let mut urRegs := hdrSt.urRegs
  for (k, vLatch) in latchSt.urRegs.toList do
    if vLatch != .unknown then
      if let some vHdr := hdrSt.urRegs.get? k then
        if vHdr != .unknown && vLatch != vHdr then
          urRegs := urRegs.insert k vLatch
          changed := true
  if !changed then return none
  return some {
    rRegs, urRegs,
    pMasks := latchSt.pMasks,
    upVals := latchSt.upVals,
    localMem := latchSt.localMem,
    activeWarpMask := hdrSt.activeWarpMask,
    seenCondBranch := hdrSt.seenCondBranch || latchSt.seenCondBranch
  }

/-- Merge a secondary concrete evaluation (from loop iteration `k ≥ 1` or non-zero `tid.y`/`warpid`)
    into the recorded `sites` array, keeping worst-case conflict/alignment/write-race findings. -/
def mergeSecondarySiteEval (sites : Array SassSiteResult)
    (siteIdxByPc : Std.HashMap Nat Nat) (pc : Nat) (ev : ConcreteSmemEval)
    (conflictSites unresolvedSites errorSites : Nat) :
    Array SassSiteResult × Nat × Nat × Nat :=
  match siteIdxByPc.get? pc with
  | none => (sites, conflictSites, unresolvedSites, errorSites)
  | some sIdx =>
      match sites[sIdx]? with
      | none => (sites, conflictSites, unresolvedSites, errorSites)
      | some prev =>
          if !prev.resolved then
            let updated : SassSiteResult := {
              prev with
              activeMask := ev.activeMask, activeLanes := ev.activeLanes,
              sampleAddrs := ev.addrsNat, bankConflictFree := ev.bankConflictFree,
              maxWay := ev.maxWay, excessWavefronts := ev.excessWavefronts,
              misaligned := ev.misaligned, writeRace := ev.writeRace,
              idempotentRedMask := ev.idempotentRedMask,
              hasParamBase := ev.hasParamBase, resolved := true
            }
            let c' := if !ev.bankConflictFree then conflictSites + 1 else conflictSites
            let u' := if unresolvedSites > 0 then unresolvedSites - 1 else 0
            let e' := if ev.misaligned || ev.writeRace then errorSites + 1 else errorSites
            (sites.set! sIdx updated, c', u', e')
          else
            let worseConf := (!ev.bankConflictFree && prev.bankConflictFree) ||
              ev.maxWay > prev.maxWay || ev.excessWavefronts > prev.excessWavefronts
            let newMis := prev.misaligned || ev.misaligned
            let newWr := prev.writeRace || ev.writeRace
            let prevErr := prev.misaligned || prev.writeRace
            let newErr := newMis || newWr
            if !worseConf && newErr == prevErr then
              (sites, conflictSites, unresolvedSites, errorSites)
            else
              let updated : SassSiteResult := {
                prev with
                sampleAddrs := if worseConf || (!prevErr && newErr) then ev.addrsNat else prev.sampleAddrs,
                bankConflictFree := prev.bankConflictFree && ev.bankConflictFree,
                maxWay := max prev.maxWay ev.maxWay,
                excessWavefronts := max prev.excessWavefronts ev.excessWavefronts,
                misaligned := newMis, writeRace := newWr,
                idempotentRedMask := if newWr then none
                  else if worseConf || (!prevErr && newErr) then ev.idempotentRedMask
                  else prev.idempotentRedMask
              }
              let c' := if prev.bankConflictFree && !ev.bankConflictFree then conflictSites + 1 else conflictSites
              let e' := if !prevErr && newErr then errorSites + 1 else errorSites
              (sites.set! sIdx updated, c', unresolvedSites, e')

/-! ### 5.8. SASS TMA, 64-Bit WGMMA/UMMA Descriptor & Blackwell TMEM Auditors -/

/-- Parse a SASS architecture string (`sm_80`..`sm_121a`) into `TileCert.Hardware.GpuArch`. -/
def parseSassGpuArch (s : String) : Option GpuArch :=
  let lo := s.toLower
  if fastHasSub lo "sm_80" || lo == "sm80" then some .sm80
  else if fastHasSub lo "sm_86" || fastHasSub lo "sm_87" || lo == "sm86" then some .sm86
  else if fastHasSub lo "sm_89" || lo == "sm89" then some .sm89
  else if fastHasSub lo "sm_90" || lo == "sm90" then some .sm90
  else if fastHasSub lo "sm_103" || lo == "sm103" then some .sm103
  else if fastHasSub lo "sm_107" || lo == "sm107" then some .sm107
  else if fastHasSub lo "sm_101" || fastHasSub lo "sm_110" || lo == "sm101" || lo == "sm110" then some .sm110
  else if fastHasSub lo "sm_100" || lo == "sm100" then some .sm100
  else if fastHasSub lo "sm_120" || fastHasSub lo "sm_121" || lo == "sm120" then some .sm120
  else none

/-- Evaluate known-bits of a SASS `[...]` uniform address expression (`[UR4]`, `[UR4+0x100]`, `tmem[UR4+0x40]`). -/
def evalMemAddrKb32 (st : SassState) (raw : String) : KnownBits32 := Id.run do
  let some terms := parseSassMemTerms? raw | return KnownBits32.top
  let mut acc : KnownBits32 := KnownBits32.const 0
  for (isNeg, tok) in terms do
    let tv := st.evalUrKbOperand tok
    if isNeg then
      if tv.mask == 0xffffffff then acc := kb32Add acc (KnownBits32.const (0 - tv.val))
      else return KnownBits32.top
    else
      acc := kb32Add acc tv
  return acc

/-- Extract uniform register index `n` from a `gdesc[UR<n>]` operand (ignoring `.tnspA`/`.tnspB` suffixes). -/
def parseGdescUrIdx? (raw : String) : Option Nat := Id.run do
  let s := trimStr raw
  if !fastHasSub s "gdesc[" then return none
  let n := s.utf8ByteSize
  let mut lb : Option Nat := none
  let mut rb : Option Nat := none
  for i in [0:n] do
    let b := fastByteAt s i
    if b == 91 && lb.isNone then lb := some i
    else if b == 93 && lb.isSome && rb.isNone then rb := some i
  let (some l, some r) := (lb, rb) | return none
  if r ≤ l + 1 then return none
  let inner := fastTrimSlice s (l + 1) r
  match parseSassReg inner with
  | some (.ur idx) => some idx
  | _ => none

/-- Classify TMA / bulk-copy SASS ops into `(direction, smemOperandIdx)`.
    Verified against CUTLASS SM90/SM100, FlashMLA, and `cudaexplorer/sass-isa` `rw_annotations.json`:
    - `UTMALDG.* [UR_smem], [UR_tmap], ...` -> `("load", 0)`
    - `UTMASTG.* [UR_smem], [UR_tmap]`      -> `("store", 0)`
    - `UTMAREDG.* [UR_smem], [UR_tmap]`     -> `("store", 0)`
    - `UBLKCP.S.G [UR_smem], [UR_gmem], sz` -> `("load", 0)`
    - `UBLKCP.G.S [UR_gmem], [UR_smem], sz` -> `("store", 1)`
    - `UBLKRED.G.S.* [UR_gmem], [UR_smem], sz` -> `("store", 1)` -/
def classifySassTmaOp (opcode baseOp : String) : Option (String × Nat) :=
  if baseOp == "UTMALDG" then some ("load", 0)
  else if baseOp == "UTMASTG" || baseOp == "UTMAREDG" then some ("store", 0)
  else if baseOp == "UBLKCP" then
    if fastHasSub opcode ".S.G" then some ("load", 0)
    else if fastHasSub opcode ".G.S" then some ("store", 1)
    else none
  else if baseOp == "UBLKRED" then
    if fastHasSub opcode ".G.S" then some ("store", 1)
    else none
  else none

/-- Audit a SASS TMA / bulk-copy instruction for architecture support and 16B SMEM alignment. -/
def auditSassTmaSite (gpuArch? : Option GpuArch) (st : SassState) (ins : SassInstr)
    (dir : String) (smemIdx : Nat) : SassTmaSiteResult := Id.run do
  let mut errs : Array String := #[]
  if let some g := gpuArch? then
    if !g.supportsTma then
      errs := errs.push s!"{ins.opcode} unsupported on {repr g} (requires Hopper sm_90+)"
  let mut smemAddr? : Option Nat := none
  let mut aligned16? : Option Bool := none
  let mut kbMask : UInt32 := 0
  let mut kbVal : UInt32 := 0
  if smemIdx < ins.operands.size then
    let tok := ins.operands[smemIdx]!
    let aval := evalMemAddr st tok
    match aval with
    | .unif v false =>
        let addr := v.toNat
        smemAddr? := some addr
        kbMask := 0xffffffff
        kbVal := v
        let al := addr % 16 == 0
        aligned16? := some al
        if !al then
          errs := errs.push s!"{ins.opcode} misaligned shared-memory base 0x{Nat.toDigits 16 addr |> String.ofList} (mod 16 = {addr % 16}, requires 16B alignment)"
    | _ =>
        let kb := evalMemAddrKb32 st tok
        kbMask := kb.mask
        kbVal := kb.val
        if (kb.mask &&& 0xf) == 0xf then
          let al := (kb.val &&& 0xf) == 0
          aligned16? := some al
          if !al then
            errs := errs.push s!"{ins.opcode} provably misaligned shared-memory base (mod 16 = {(kb.val &&& 0xf).toNat}, requires 16B alignment)"
        else if (kb.val &&& kb.mask &&& 0xf) != 0 then
          aligned16? := some false
          errs := errs.push s!"{ins.opcode} provably misaligned shared-memory base (non-zero low 4 bits, requires 16B alignment)"
  return {
    pc := ins.pc, opcode := ins.opcode, direction := dir,
    smemAddr := smemAddr?, aligned16 := aligned16?,
    kbMask, kbVal,
    ok := errs.isEmpty, errors := errs,
    sourceFile := ins.sourceFile, sourceLine := ins.sourceLine
  }

/-- Whether `baseOp` is a Hopper WGMMA instruction consuming 64-bit `GmmaDescriptor` via `gdesc[URn]`. -/
def isSassWgmmaOp (baseOp : String) : Bool :=
  baseOp == "HGMMA" || baseOp == "QGMMA" || baseOp == "IGMMA" || baseOp == "BGMMA" || baseOp == "WGMMA"

/-- Whether `baseOp` is a Blackwell `tcgen05` UMMA / `UTCCP` op consuming 64-bit `UMMA::SmemDescriptor`. -/
def isSassUmmaDescOp (baseOp : String) : Bool :=
  baseOp == "UTCHMMA" || baseOp == "UTCQMMA" || baseOp == "UTCMXQMMA" ||
  baseOp == "UTCOMMA" || baseOp == "UTCIMMA" || baseOp == "UTCDMMA" ||
  baseOp == "UTCMMA" || baseOp == "UTCCP"

/-- Audit all `gdesc[UR<n>]` 64-bit matrix descriptors referenced by a Hopper WGMMA or Blackwell UMMA/UTCCP SASS op. -/
def auditSassDescSites (gpuArch? : Option GpuArch) (st : SassState) (ins : SassInstr) :
    Array SassDescSiteResult := Id.run do
  let isWgmma := isSassWgmmaOp ins.baseOp
  let isUmma := isSassUmmaDescOp ins.baseOp
  if !isWgmma && !isUmma then return #[]
  let kind := if isWgmma then "wgmma" else "umma"
  let effArch : GpuArch := gpuArch?.getD (if isWgmma then .sm90 else .sm100)
  let mut out : Array SassDescSiteResult := #[]
  for tok in ins.operands do
    let some urIdx := parseGdescUrIdx? tok | continue
    let regName := s!"UR{urIdx}"
    let loKb := st.getUrKb urIdx
    let hiKb := st.getUrKb (urIdx + 1)
    let kb64 : KnownBits64 := {
      mask := (hiKb.mask.toUInt64 <<< 32) ||| loKb.mask.toUInt64,
      val  := (hiKb.val.toUInt64 <<< 32) ||| loKb.val.toUInt64
    }
    let mut errs : Array String := #[]
    let mut swName := "UNKNOWN"
    let mut lbo? : Option Nat := none
    let mut sbo? : Option Nat := none
    let mut bo? : Option Nat := none
    let mut start? : Option Nat := none
    let mut status := "unresolved"
    -- Architecture legality check (independent of known-bits)
    if let some g := gpuArch? then
      if isWgmma && !g.supportsWgmma then
        errs := errs.push s!"{ins.opcode} wgmma descriptor unsupported on {repr g} (requires Hopper sm_90a)"
      if isUmma && !g.supportsTcgen05 then
        errs := errs.push s!"{ins.opcode} tcgen05 UMMA descriptor unsupported on {repr g} (requires Blackwell sm_100a/sm_103a/sm_110a)"
    let resMask := if isWgmma then wgmmaReservedMask64 else ummaReservedMask64
    let certMask := if isWgmma then wgmmaCertMask64 else ummaCertMask64
    let hiFull := hiKb.mask == 0xffffffff
    if (kb64.mask &&& certMask) == certMask then
      let canon := kb64.val &&& kb64.mask
      if isWgmma then
        let d := decodeWgmmaDesc64 canon
        swName := wgmmaSwizzleModeName d.swizzleMode
        sbo? := some d.sboBytes
        bo? := some d.baseOffset
        if (loKb.mask &&& 0x3fff0000) == 0x3fff0000 then lbo? := some d.lboBytes
        if (loKb.mask &&& 0x3fff) == 0x3fff then start? := some d.startAddrBytes
        match checkWgmmaDesc64 effArch canon with
        | .ok _ => status := if errs.isEmpty then "certified" else "invalid"
        | .error e =>
            if errs.isEmpty || !fastHasSub e "unsupported on" then errs := errs.push e
            status := "invalid"
      else
        let d := decodeUmmaDesc64 canon
        swName := match d.swizzleMode? with | some m => wgmmaSwizzleModeName m | none => s!"ILLEGAL({d.layoutTypeRaw})"
        sbo? := some d.sboBytes
        bo? := some d.baseOffset
        if (loKb.mask &&& 0x3fff0000) == 0x3fff0000 then lbo? := some d.lboBytes
        if (loKb.mask &&& 0x3fff) == 0x3fff then start? := some d.startAddrBytes
        match checkUmmaDesc64 effArch canon with
        | .ok _ => status := if errs.isEmpty then "certified" else "invalid"
        | .error e =>
            if errs.isEmpty || !fastHasSub e "unsupported on" then errs := errs.push e
            status := "invalid"
    else if hiFull then
      -- High 32 bits (`UR(n+1)`) are concrete: validate SBO, version, layout_type, base_offset, high reserved bits
      -- plus any known-bad reserved bits in the low 32 bits (`URn`).
      if (loKb.val &&& loKb.mask &&& 0xc000c000) != 0 then
        errs := errs.push s!"{ins.opcode} {regName} has non-zero low reserved bits [15:14]/[31:30]"
      let hiCanon : UInt64 := hiKb.val.toUInt64 <<< 32
      if isWgmma then
        let d := decodeWgmmaDesc64 hiCanon
        swName := wgmmaSwizzleModeName d.swizzleMode
        sbo? := some d.sboBytes
        bo? := some d.baseOffset
        match checkWgmmaDesc64 effArch hiCanon with
        | .ok _ => status := if errs.isEmpty then "verified_hi32" else "invalid"
        | .error e =>
            if errs.isEmpty || !fastHasSub e "unsupported on" then errs := errs.push e
            status := "invalid"
      else
        let d := decodeUmmaDesc64 hiCanon
        swName := match d.swizzleMode? with | some m => wgmmaSwizzleModeName m | none => s!"ILLEGAL({d.layoutTypeRaw})"
        sbo? := some d.sboBytes
        bo? := some d.baseOffset
        match checkUmmaDesc64 effArch hiCanon with
        | .ok _ => status := if errs.isEmpty then "verified_hi32" else "invalid"
        | .error e =>
            if errs.isEmpty || !fastHasSub e "unsupported on" then errs := errs.push e
            status := "invalid"
    else
      -- Partial known-bits: still fail closed if any known reserved bit is provably 1
      if (kb64.val &&& kb64.mask &&& resMask) != 0 then
        errs := errs.push s!"{ins.opcode} {regName} descriptor has provably non-zero reserved bits"
        status := "invalid"
      else if !errs.isEmpty then
        status := "invalid"
    out := out.push {
      pc := ins.pc, opcode := ins.opcode, kind, regName, swizzleMode := swName,
      lboBytes := lbo?, sboBytes := sbo?, baseOffset := bo?, startAddrBytes := start?,
      kbMask := kb64.mask, kbVal := kb64.val,
      status, ok := errs.isEmpty, errors := errs,
      sourceFile := ins.sourceFile, sourceLine := ins.sourceLine
    }
  return out

/-- Parse TMEM shape, multiplier, and packing for a Blackwell `LDTM` / `STTM` instruction. -/
def parseSassTmemSpec (opcode : String) : TmemShape × Nat × TmemPacking :=
  let shape : TmemShape :=
    if fastHasSub opcode ".16dp256" || fastHasSub opcode ".16x256" then .dp16x256b
    else if fastHasSub opcode ".16dp128" || fastHasSub opcode ".16x128" then .dp16x128b
    else if fastHasSub opcode ".16dp64" || fastHasSub opcode ".16x64" then .dp16x64b
    else if fastHasSub opcode ".16dp32bx2" || fastHasSub opcode ".16x32bx2" then .dp16x32bx2
    else .dp32x32b
  let packing : TmemPacking :=
    if fastHasSub opcode "PACK16B" || fastHasSub opcode "pack16b" ||
       fastHasSub opcode "UNPACK16B" || fastHasSub opcode "unpack16b" then .sparse16b
    else .packed
  let mult : Nat :=
    if fastHasSub opcode ".x128" || fastHasSub opcode ".X128" then 128
    else if fastHasSub opcode ".x64" || fastHasSub opcode ".X64" then 64
    else if fastHasSub opcode ".x32" || fastHasSub opcode ".X32" then 32
    else if fastHasSub opcode ".x16" || fastHasSub opcode ".X16" then 16
    else if fastHasSub opcode ".x8" || fastHasSub opcode ".X8" then 8
    else if fastHasSub opcode ".x4" || fastHasSub opcode ".X4" then 4
    else if fastHasSub opcode ".x2" || fastHasSub opcode ".X2" then 2
    else 1
  (shape, mult, packing)

/-- Audit Blackwell SM100 Tensor Memory instructions (`LDTM`, `STTM`, `UTCCP`, `UTC*MMA`) for
    architecture legality, TMEM row (`< 128`) & column (`col + cols ≤ 512`) bounds, and `STTM` -> `UTC*MMA` fence hazards. -/
def auditSassTmemSites (gpuArch? : Option GpuArch) (st : SassState) (ins : SassInstr) :
    Array SassTmemSiteResult := Id.run do
  let b := ins.baseOp
  let isLdtm := b == "LDTM" || b == "LDT"
  let isSttm := b == "STTM" || b == "STT"
  let isUtccp := b == "UTCCP" || b == "UTCSHIFT"
  let isUtcMma := isSassUmmaDescOp b && !isUtccp
  if !isLdtm && !isSttm && !isUtccp && !isUtcMma then return #[]
  let kind :=
    if isLdtm then "ldtm"
    else if isSttm then "sttm"
    else if isUtccp then "utccp"
    else "mma"
  let (shape?, mult, packing, cols) : Option TmemShape × Nat × TmemPacking × Nat :=
    if isLdtm || isSttm then
      let (sh, m, pk) := parseSassTmemSpec ins.opcode
      (some sh, m, pk, tmemColsPerInstr sh m pk)
    else if isUtccp then (none, 1, .packed, 4)
    else (none, 1, .packed, 1)
  let tmemOps := ins.operands.filter (fun tok => fastHasSub tok "tmem[")
  let waitHaz := isUtcMma && st.sttmPending
  if tmemOps.isEmpty then
    if waitHaz then
      return #[{
        pc := ins.pc, opcode := ins.opcode, kind, cols := 0,
        waitHazard := true, ok := false,
        errors := #[s!"{ins.opcode}: STTM followed by UTC*MMA without intervening FENCE.VIEW.ASYNC.T / sync"],
        sourceFile := ins.sourceFile, sourceLine := ins.sourceLine
      }]
    return #[]
  let mut out : Array SassTmemSiteResult := #[]
  let mut reportedHazard := false
  for tok in tmemOps do
    let mut errs : Array String := #[]
    if let some g := gpuArch? then
      if !g.supportsTcgen05 then
        errs := errs.push s!"{ins.opcode} TMEM op unsupported on {repr g} (requires Blackwell sm_100a/sm_103a/sm_110a)"
    let hazHere := waitHaz && !reportedHazard
    if hazHere then
      reportedHazard := true
      errs := errs.push s!"{ins.opcode}: STTM followed by UTC*MMA without intervening FENCE.VIEW.ASYNC.T / sync"
    let mut row? : Option Nat := none
    let mut col? : Option Nat := none
    let mut rawAddr? : Option UInt32 := none
    let mut inB? : Option Bool := none
    match evalMemAddr st tok with
    | .unif v false =>
        let r := (v.toNat >>> 16) &&& 0xffff
        let c := v.toNat &&& 0xffff
        row? := some r
        col? := some c
        rawAddr? := some v
        let okRow := r < SM100_MAX_TMEM_ROWS
        let okCol := c + cols ≤ SM100_MAX_TMEM_COLS
        inB? := some (okRow && okCol)
        if !okRow then
          errs := errs.push s!"{ins.opcode} TMEM row={r} out of bounds (max {SM100_MAX_TMEM_ROWS - 1})"
        if !okCol then
          errs := errs.push s!"{ins.opcode} TMEM cols [{c}, {c + cols}) out of bounds (max {SM100_MAX_TMEM_COLS})"
    | _ => pure ()
    out := out.push {
      pc := ins.pc, opcode := ins.opcode, kind,
      row := row?, col := col?, cols,
      rawAddr := rawAddr?, shape := shape?, mult, packing,
      inBounds := inB?, waitHazard := hazHere,
      ok := errs.isEmpty, errors := errs,
      sourceFile := ins.sourceFile, sourceLine := ins.sourceLine
    }
  return out


end TileCert.Isa
