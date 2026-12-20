/-
  TileCert/Isa/Ptx/LoopWar.lean
  =============================
  CFG-aware loop-carried shared-memory Write-After-Read (WAR) data-race detector
  for NVPTX kernels, backed by the formally proved soundness & completeness theorems
  in `TileCert.Isa.BarrierSoundness` (`checkLoopWarRaceFree_sound`,
  `checkLoopWarRaceFree_false_implies_race`, `loop_tail_barrier_sound`).

  Detects the classic GPU bug pattern:
    for (k = 0; k < K; k += TK) {
        st.shared  [A_sh];      // iter i+1 overwrites A_sh
        bar.sync 0;
        ...
        ld.shared / wmma.load [A_sh];   // iter i still reading A_sh!
        // MISSING bar.sync 0 before loop back-edge!
    }
  while filtering out:
    - single-warp kernels (`maxLegalWarps ≤ 1`)
    - loops without CTA synchronization (or using `mbarrier.*` / `cp.async.wait_*` pipelines)
    - double-buffered / ring-staged loops whose SMEM pointers are loop-carried across `hdrBb`
    - disjoint SMEM buffers / sub-buffers (e.g. `A_sh` vs `C_sh`)
    - warp-private SMEM slices (`s[warpId * stride + lane]`) where distinct warps never overlap.
-/
import TileCert.Isa.Ptx.Slicer
import TileCert.Isa.BarrierSoundness

namespace TileCert.Isa

/-- True for PTX `wmma.load.*` instructions that may read a shared-memory matrix tile
    (both explicit `.shared` state-space forms like `.f16` and generic-pointer forms like `.bf16`
    whose address traces back to a `.shared` symbol via `cvta.shared`). -/
def isWmmaSmemLoad (op : String) : Bool :=
  op.startsWith "wmma.load." && !hasSub op ".global"

/-- True for PTX `wmma.store.*` instructions that may write a shared-memory matrix tile. -/
def isWmmaSmemStore (op : String) : Bool :=
  op.startsWith "wmma.store." && !hasSub op ".global"

/-- Conservative contiguous byte span lower bound for a `wmma.load` / `wmma.store` shared tile.
    For `m16n16k16` `.f16`/`.bf16`, a 16x16 tile occupies at least 512 bytes starting at base;
    for `.f32`/`.tf32`, 16x16x4 = 1024 bytes (or 16x8x4 = 512 bytes). -/
def wmmaTileMinBytes (op : String) : Nat :=
  if hasSub op ".f32" || hasSub op ".s32" then 1024
  else 512

/-- Exact natural-loop basic-block set for header `hdrBb` with back-edge sources `backBbs`. -/
private def computeLoopBodyBbs (cfg : PtxCfg) (hdrBb : Nat) (backBbs : Array Nat) :
    Std.HashSet Nat := Id.run do
  let mut inLoop : Std.HashSet Nat := ({} : Std.HashSet Nat).insert hdrBb
  let mut work : Array Nat := #[]
  for u in backBbs do
    if !inLoop.contains u then
      inLoop := inLoop.insert u
      work := work.push u
  while !work.isEmpty do
    let cur := work[work.size - 1]!
    work := work.pop
    if cur < cfg.blocks.size then
      for p in cfg.blocks[cur]!.preds do
        if !inLoop.contains p then
          inLoop := inLoop.insert p
          work := work.push p
  return inLoop

private def ptxIsFullBar (ins : RawPtxInst) : Bool :=
  let op := ins.opcode
  (op == "bar.sync" || op == "barrier.sync") &&
  ins.pred.isNone &&
  ins.srcs.size == 1 &&
  trimS ins.srcs[0]! == "0"

private def ptxUsesTidY (k : ParsedPtxKernel) : Bool :=
  k.insts.any fun ins =>
    !ins.isLabel && ins.srcs.any (fun s => trimS s == "%tid.y")

/-- Extract the address operand token (`[reg+off]` or `[reg]`) of an SMEM load/store/wmma op. -/
private def smemAddrTok? (ins : RawPtxInst) : Option String :=
  if ins.srcs.isEmpty then none
  else
    match ins.srcs.find? (fun s => let t := trimS s; t.startsWith "[" && t.endsWith "]") with
    | some bracket => some bracket
    | none => some ins.srcs[0]!

/-- Compute registers that are loop-carried across header `hdrBb` of loop `loopBbs`:
    a register defined both strictly outside `loopBbs` and inside `loopBbs`. -/
private def computeLoopCarriedRegs (k : ParsedPtxKernel) (cfg : PtxCfg)
    (loopBbs : Std.HashSet Nat) : Std.HashSet String := Id.run do
  let mut defOut : Std.HashSet String := {}
  let mut defIn : Std.HashSet String := {}
  for pc in [0:k.insts.size] do
    let ins := k.insts[pc]!
    if ins.isLabel then continue
    if let some dRaw := ins.dst then
      let bb := if pc < cfg.pcToBb.size then cfg.pcToBb[pc]! else 0
      let inside := loopBbs.contains bb
      let reg := trimS dRaw
      if !reg.isEmpty && !reg.contains '|' then
        if inside then defIn := defIn.insert reg
        else defOut := defOut.insert reg
  let mut carried : Std.HashSet String := {}
  for r in defIn.toList do
    if defOut.contains r then
      carried := carried.insert r
  return carried

/-- Trace an SMEM instruction's address operand backward to find:
    1. Its unique `.shared` base symbol `(name, isExtern)` (if unambiguous),
    2. Whether it depends on any register in `loopCarried` (indicating double-buffering/staging). -/
private def traceSmemBaseAndStaging (k : ParsedPtxKernel) (cfg : PtxCfg)
    (allDefs : Std.HashMap String (Array Nat)) (loopCarried : Std.HashSet String)
    (instPc : Nat) : (Option (String × Bool) × Bool) := Id.run do
  let ins0 := k.insts[instPc]!
  let some addrTok := smemAddrTok? ins0 | return (none, false)
  let (reg0, _) := parseAddrBracket addrTok
  let mut work : Array (String × Nat) := #[(reg0, instPc)]
  let mut visited : Std.HashSet Nat := {}
  let mut sym? : Option (String × Bool) := none
  let mut ambiguous := false
  let mut isStaged := false
  let mut steps := 0
  while !work.isEmpty && steps < 96 do
    steps := steps + 1
    let (raw, atPc) := work[work.size - 1]!
    work := work.pop
    let tok := trimS raw
    if tok.isEmpty || (parseIntConst? tok).isSome then continue
    if tok.startsWith "%" && (tok == "%tid.x" || tok == "%tid.y" || tok == "%tid.z" ||
        tok == "%laneid" || tok == "%warpid" || tok.startsWith "%ntid" || tok.startsWith "%ctaid") then
      continue
    if let some decl := k.smemDecls[tok]? then
      match sym? with
      | none => sym? := some (decl.name, decl.isExtern)
      | some (prev, _) => if prev != decl.name then ambiguous := true
      continue
    if tok.startsWith "[" && tok.endsWith "]" then
      let (r2, _) := parseAddrBracket tok
      work := work.push (r2, atPc)
      continue
    if loopCarried.contains tok then
      isStaged := true
    for dPc in reachingDefs allDefs cfg tok atPc do
      if visited.contains dPc then continue
      visited := visited.insert dPc
      let d := k.insts[dPc]!
      let dop := d.opcode
      let bop := fastBeforeDot dop
      if bop == "mov" || bop == "cvt" || bop == "cvta" || bop == "selp" ||
         bop == "mad" || bop == "bfe" || bop == "bfi" || bop == "lop3" || bop == "shf" ||
         (ptxBinOpOf? dop).isSome || (ptxUnOpOf? dop).isSome then
        let lim := if bop == "selp" then min 2 d.srcs.size
                   else if bop == "lop3" then min 3 d.srcs.size
                   else if bop == "mad" then min 3 d.srcs.size
                   else if (ptxBinOpOf? dop).isSome then min 2 d.srcs.size
                   else min 1 d.srcs.size
        for si in [0:lim] do
          work := work.push (d.srcs[si]!, dPc)
  if ambiguous then return (none, isStaged)
  return (sym?, isStaged)

/-- Lightweight concrete 32-lane offset evaluator relative to `baseSym = 0` for a specific
    warp coordinate `(tidXBase, tidY, warpId)` (supporting both 1D and 2D CTA blocks).
    For inner-subloop IVs (defined strictly inside `loopBbs`, not in `loopCarried`),
    evaluates the initial (iter-0) definition entering the inner sub-loop! -/
private partial def evalSmemOff32 (k : ParsedPtxKernel) (cfg : PtxCfg)
    (allDefs : Std.HashMap String (Array Nat)) (baseSym : String)
    (constArgs : List (String × Nat)) (tidXBase tidY warpId : Nat)
    (tokRaw : String) (atPc : Nat) (depth : Nat := 0) : Option (Array Int) := Id.run do
  if depth > 28 then return none
  let tok := trimS tokRaw
  if tok == baseSym then
    return some (Array.replicate 32 0)
  if let some decl := k.smemDecls[tok]? then
    if decl.name == baseSym then return some (Array.replicate 32 0)
    else return none
  if let some iv := parseIntConst? tok then
    return some (Array.replicate 32 iv)
  if let some cv := lookupConstArg? constArgs tok then
    return some (Array.replicate 32 (Int.ofNat cv))
  if tok == "%tid.x" then
    return some ((Array.range 32).map fun l => Int.ofNat (tidXBase + l))
  if tok == "%laneid" then
    return some ((Array.range 32).map fun l => Int.ofNat l)
  if tok == "%tid.y" then
    return some (Array.replicate 32 (Int.ofNat tidY))
  if tok == "%tid.z" then
    return some (Array.replicate 32 0)
  if tok == "%warpid" then
    return some (Array.replicate 32 (Int.ofNat warpId))
  if tok.startsWith "[" && tok.endsWith "]" then
    let (r2, off2) := parseAddrBracket tok
    match evalSmemOff32 k cfg allDefs baseSym constArgs tidXBase tidY warpId r2 atPc (depth + 1) with
    | some arr => return some (arr.map (· + off2))
    | none => return none
  let rdefs := reachingDefs allDefs cfg tok atPc
  -- Pick the unique reaching def, OR if an inner-loop IV has a preheader def + back-edge
  -- self-update, pick the earliest (iter-0 preheader) def strictly before `atPc`.
  let dPc? : Option Nat :=
    if rdefs.size == 1 then some rdefs[0]!
    else if rdefs.size == 2 then
      let p0 := rdefs[0]!
      let p1 := rdefs[1]!
      let i0 := k.insts[p0]!
      let i1 := k.insts[p1]!
      let self0 := i0.srcs.any (fun s => trimS s == tok)
      let self1 := i1.srcs.any (fun s => trimS s == tok)
      if self1 && !self0 then some p0
      else if self0 && !self1 then some p1
      else none
    else none
  let some dPc := dPc? | return none
  let d := k.insts[dPc]!
  if d.isLabel then return none
  let dop := d.opcode
  let bop := fastBeforeDot dop
  let ev (x : String) := evalSmemOff32 k cfg allDefs baseSym constArgs tidXBase tidY warpId x dPc (depth + 1)
  if (bop == "mov" || bop == "cvt" || bop == "cvta") && d.srcs.size ≥ 1 then
    return ev d.srcs[0]!
  else if bop == "mad" && d.srcs.size ≥ 3 then
    match ev d.srcs[0]!, ev d.srcs[1]!, ev d.srcs[2]! with
    | some va, some vb, some vc =>
        return some ((Array.range 32).map fun i => va[i]! * vb[i]! + vc[i]!)
    | _, _, _ => return none
  else if bop == "bfe" && d.srcs.size ≥ 3 then
    match ev d.srcs[0]!, ev d.srcs[1]!, ev d.srcs[2]! with
    | some vs, some vp, some vl =>
        return some ((Array.range 32).map fun i =>
          let s := vs[i]!.toNat
          let p := vp[i]!.toNat
          let l := vl[i]!.toNat
          if l == 0 || l ≥ 32 then Int.ofNat (s >>> p)
          else Int.ofNat ((s >>> p) &&& ((1 <<< l) - 1)))
    | _, _, _ => return none
  else if let some bin := ptxBinOpOf? dop then
    if d.srcs.size < 2 then return none
    match ev d.srcs[0]!, ev d.srcs[1]! with
    | some va, some vb =>
        return some ((Array.range 32).map fun i =>
          let a := va[i]!
          let b := vb[i]!
          match bin with
          | .add => a + b
          | .sub => a - b
          | .mul | .mulWideS16 | .mulWideU16 => a * b
          | .div => if b == 0 then 0 else a / b
          | .rem => if b == 0 then 0 else a % b
          | .shl | .shl16 => Int.ofNat (a.toNat <<< (b.toNat &&& 31))
          | .shr | .shr16 => Int.ofNat (a.toNat >>> (b.toNat &&& 31))
          | .ashr | .ashr16 => a / Int.ofNat (1 <<< (b.toNat &&& 31))
          | .band => Int.ofNat (a.toNat &&& b.toNat)
          | .bor  => Int.ofNat (a.toNat ||| b.toNat)
          | .bxor => Int.ofNat (a.toNat ^^^ b.toNat)
          | .minS | .minU => min a b
          | .maxS | .maxU => max a b
          | .mulHiS | .mulHiU => 0)
    | _, _ => return none
  return none

/-- Compute conservative `[lo, hi)` byte range touched by instruction `pc` for a single warp. -/
private def evalWarpRange? (k : ParsedPtxKernel) (cfg : PtxCfg)
    (allDefs : Std.HashMap String (Array Nat)) (baseSym : String)
    (constArgs : List (String × Nat)) (tidXBase tidY warpId : Nat) (pc : Nat) :
    Option (Nat × Nat) := do
  let ins := k.insts[pc]!
  let addrTok ← smemAddrTok? ins
  let offs ← evalSmemOff32 k cfg allDefs baseSym constArgs tidXBase tidY warpId addrTok pc
  let spanBytes : Nat :=
    if isWmmaSmemLoad ins.opcode || isWmmaSmemStore ins.opcode then
      wmmaTileMinBytes ins.opcode
    else if isCpAsyncSmem ins.opcode then
      (cpAsyncAccessInfo ins.opcode ins.srcs).1
    else
      max 1 (ptxAccessBytes ins.opcode)
  -- Require non-negative concrete offsets within a sensible SMEM window (< 256 KiB)
  let mut lo : Nat := 1000000000
  let mut hi : Nat := 0
  let mut valid := true
  for o in offs do
    if o < 0 || o > 262144 then
      valid := false
    else
      let u := o.toNat
      if u < lo then lo := u
      if u + spanBytes > hi then hi := u + spanBytes
  if valid && lo < hi then some (lo, hi) else none

private def fmtLoc (k : ParsedPtxKernel) (pc : Nat) : String :=
  let ins := k.insts[pc]!
  match ins.sourceFile, ins.sourceLine with
  | some sf, some sl => s!"{sf}:{sl}"
  | _, _ => s!"pc={pc}"

/-- Detect formally proved loop-carried cross-warp SMEM WAR data races across all
    natural loops of a PTX kernel `k`. Every reported `LoopWarFinding` carries a
    concrete `witnessOps : List BarrierOp` verified to fail
    `BarrierSoundness.checkLoopWarRaceFree 2 witnessOps == false` (which by
    `checkLoopWarRaceFree_false_implies_race` formally proves a cross-warp WAR race
    across iteration 0 -> iteration 1). -/
def auditPtxLoopWarRaces (k : ParsedPtxKernel) (cfg : PtxCfg)
    (allDefs : Std.HashMap String (Array Nat)) (maxLegalWarps : Nat)
    (constArgs : List (String × Nat) := []) : Array LoopWarFinding := Id.run do
  if maxLegalWarps ≤ 1 || cfg.loopHeaders.isEmpty then
    return #[]

  let use2D := ptxUsesTidY k
  let mut findings : Array LoopWarFinding := #[]
  let mut reportedKeys : Std.HashSet (Nat × String) := {}

  for (hdrBb, backBbs) in cfg.loopHeaders.toList do
    if hdrBb ≥ cfg.blocks.size || backBbs.isEmpty then continue
    let loopBbs := computeLoopBodyBbs cfg hdrBb backBbs

    -- Scan loop body for eligibility: must contain a full CTA barrier (`bar.sync 0`),
    -- and skip async mbarrier / cp.async.wait pipelines.
    let mut barBbs : Array Nat := #[]
    let mut hasAsyncPipe := false
    for bbId in loopBbs.toList do
      if bbId ≥ cfg.blocks.size then continue
      let bb := cfg.blocks[bbId]!
      let mut bbHasBar := false
      for pc in [bb.startPc : bb.endPc] do
        let ins := k.insts[pc]!
        if ins.isLabel then continue
        let op := ins.opcode
        if ptxIsFullBar ins then
          bbHasBar := true
        else if op.startsWith "mbarrier." || op.startsWith "cp.async.wait" ||
                op == "bar.arrive" || op.startsWith "bar.arrive." then
          hasAsyncPipe := true
      if bbHasBar then barBbs := barBbs.push bbId
    if barBbs.isEmpty || hasAsyncPipe then continue

    -- Guarded-barrier filter (e.g. `if (iter > 0) __syncthreads();` before writes, or
    -- `if (iter + 1 < N) __syncthreads();` after reads).
    let mut afterBarBbs : Std.HashSet Nat := {}
    let mut qAb : Array Nat := #[]
    for b in barBbs do
      if b < cfg.blocks.size then
        for su in cfg.blocks[b]!.succs do
          if loopBbs.contains su && su != hdrBb && !afterBarBbs.contains su then
            afterBarBbs := afterBarBbs.insert su
            qAb := qAb.push su
    while !qAb.isEmpty do
      let u := qAb[qAb.size - 1]!
      qAb := qAb.pop
      if u < cfg.blocks.size then
        for su in cfg.blocks[u]!.succs do
          if loopBbs.contains su && su != hdrBb && !afterBarBbs.contains su then
            afterBarBbs := afterBarBbs.insert su
            qAb := qAb.push su

    let mut beforeBarBbs : Std.HashSet Nat := {}
    let mut qBb : Array Nat := #[]
    for b in barBbs do
      if b != hdrBb && b < cfg.blocks.size then
        for pr in cfg.blocks[b]!.preds do
          if loopBbs.contains pr && !beforeBarBbs.contains pr then
            beforeBarBbs := beforeBarBbs.insert pr
            qBb := qBb.push pr
    while !qBb.isEmpty do
      let u := qBb[qBb.size - 1]!
      qBb := qBb.pop
      if u != hdrBb && u < cfg.blocks.size then
        for pr in cfg.blocks[u]!.preds do
          if loopBbs.contains pr && !beforeBarBbs.contains pr then
            beforeBarBbs := beforeBarBbs.insert pr
            qBb := qBb.push pr

    -- 1. Forward CFG BFS from `hdrBb` inside `loopBbs`, stopping at any full CTA barrier.
    let mut preWrites : Array Nat := #[]
    let mut visFwd : Std.HashSet Nat := ({} : Std.HashSet Nat).insert hdrBb
    let mut qFwd : Array Nat := #[hdrBb]
    while !qFwd.isEmpty do
      let bbId := qFwd[qFwd.size - 1]!
      qFwd := qFwd.pop
      if bbId ≥ cfg.blocks.size then continue
      let bb := cfg.blocks[bbId]!
      let mut hitBar := false
      for pc in [bb.startPc : bb.endPc] do
        if hitBar then break
        let ins := k.insts[pc]!
        if ins.isLabel then continue
        if ptxIsFullBar ins then
          hitBar := true
          break
        if !afterBarBbs.contains bbId then
          let op := ins.opcode
          let isW :=
            isExplicitSmemStore op || isWmmaSmemStore op || isCpAsyncSmem op ||
            (isGenericMemOp op && op.startsWith "st." &&
              classifyGenericAddrSpace k cfg allDefs pc == .shared)
          if isW then
            preWrites := preWrites.push pc
      if !hitBar then
        for s in bb.succs do
          if loopBbs.contains s && s != hdrBb && !visFwd.contains s then
            visFwd := visFwd.insert s
            qFwd := qFwd.push s

    if preWrites.isEmpty then continue

    -- 2. Backward CFG BFS from back-edge blocks `backBbs` inside `loopBbs`, stopping at `bar.sync 0`.
    let mut postReads : Array Nat := #[]
    let mut visBwd : Std.HashSet Nat := {}
    let mut qBwd : Array Nat := #[]
    for u in backBbs do
      if !visBwd.contains u then
        visBwd := visBwd.insert u
        qBwd := qBwd.push u
    while !qBwd.isEmpty do
      let bbId := qBwd[qBwd.size - 1]!
      qBwd := qBwd.pop
      if bbId ≥ cfg.blocks.size then continue
      let bb := cfg.blocks[bbId]!
      let mut hitBar := false
      let mut pc := bb.endPc
      while pc > bb.startPc && !hitBar do
        pc := pc - 1
        let ins := k.insts[pc]!
        if ins.isLabel then continue
        if ptxIsFullBar ins then
          hitBar := true
          break
        if !beforeBarBbs.contains bbId then
          let op := ins.opcode
          let isR :=
            isExplicitSmemLoad op || isWmmaSmemLoad op ||
            (isGenericMemOp op && op.startsWith "ld." &&
              classifyGenericAddrSpace k cfg allDefs pc == .shared)
          if isR then
            postReads := postReads.push pc
      if !hitBar && bbId != hdrBb then
        for p in bb.preds do
          if loopBbs.contains p && !visBwd.contains p then
            visBwd := visBwd.insert p
            qBwd := qBwd.push p

    if postReads.isEmpty then continue

    -- 3. Compute loop-carried registers (for double-buffer/staging exclusion).
    let loopCarried := computeLoopCarriedRegs k cfg loopBbs
    let hdrPc := cfg.blocks[hdrBb]!.startPc

    -- Cap pair scanning so giant unrolled kernels stay sub-millisecond.
    let maxPre := min preWrites.size 24
    let maxPost := min postReads.size 24

    -- Pre-resolve bases & staging flags for preWrites and postReads
    let mut wInfos : Array (Nat × String × (Nat × Nat) × (Nat × Nat)) := #[]
    for wi in [0:maxPre] do
      let wPc := preWrites[wi]!
      let (sym?, staged) := traceSmemBaseAndStaging k cfg allDefs loopCarried wPc
      if staged then continue
      let some (symName, _) := sym? | continue
      let (w0?, w1?) :=
        if use2D then
          (evalWarpRange? k cfg allDefs symName constArgs 0 0 0 wPc,
           evalWarpRange? k cfg allDefs symName constArgs 0 1 1 wPc)
        else
          (evalWarpRange? k cfg allDefs symName constArgs 0 0 0 wPc,
           evalWarpRange? k cfg allDefs symName constArgs 32 0 1 wPc)
      if let (some r0, some r1) := (w0?, w1?) then
        wInfos := wInfos.push (wPc, symName, r0, r1)

    if wInfos.isEmpty then continue

    for ri in [0:maxPost] do
      let rPc := postReads[ri]!
      let (sym?, staged) := traceSmemBaseAndStaging k cfg allDefs loopCarried rPc
      if staged then continue
      let some (symName, _) := sym? | continue
      if reportedKeys.contains (hdrBb, symName) then continue
      let (r0?, r1?) :=
        if use2D then
          (evalWarpRange? k cfg allDefs symName constArgs 0 0 0 rPc,
           evalWarpRange? k cfg allDefs symName constArgs 0 1 1 rPc)
        else
          (evalWarpRange? k cfg allDefs symName constArgs 0 0 0 rPc,
           evalWarpRange? k cfg allDefs symName constArgs 32 0 1 rPc)
      let (some rr0, some rr1) := (r0?, r1?) | continue
      for (wPc, wSym, wr0, wr1) in wInfos do
        if wSym != symName then continue
        let witness : List BarrierOp := [
          .writeRange 0 wr0.1 wr0.2,
          .writeRange 1 wr1.1 wr1.2,
          .barrier,
          .readRange 0 rr0.1 rr0.2,
          .readRange 1 rr1.1 rr1.2
        ]
        -- Formally check 2-iteration unrolling via `BarrierSoundness.checkLoopWarRaceFree`:
        -- returns `false` iff a cross-warp (w0 vs w1) overlapping byte exists across the back-edge!
        if !checkLoopWarRaceFree 2 witness then
          let (ovLo, ovHi) :=
            if rangesOverlap rr0.1 rr0.2 wr1.1 wr1.2 then
              (max rr0.1 wr1.1, min rr0.2 wr1.2)
            else
              (max rr1.1 wr0.1, min rr1.2 wr0.2)
          reportedKeys := reportedKeys.insert (hdrBb, symName)
          findings := findings.push {
            hdrPc := hdrPc,
            readPc := rPc,
            writePc := wPc,
            baseSym := symName,
            readLoc := fmtLoc k rPc,
            writeLoc := fmtLoc k wPc,
            readOp := k.insts[rPc]!.opcode,
            writeOp := k.insts[wPc]!.opcode,
            overlapLo := ovLo,
            overlapHi := ovHi,
            witnessOps := witness
          }
          break

  return findings

end TileCert.Isa
