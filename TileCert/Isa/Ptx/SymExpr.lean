/-
  TileCert/Isa/Ptx/SymExpr.lean — PTX basic-block CFG construction, affine loop-IV
  detection, `SymPtxExpr` symbolic address algebra, and simplification soundness theorems.
-/
import Std.Data.HashSet
import TileCert.Hardware.Parametric
import TileCert.Isa.Ptx.Parse

namespace TileCert.Isa

open TileCert.Hardware

/-! ### 4. CFG Construction, Affine Loop-IV Detection & Symbolic Address Slicer -/

structure PtxBasicBlock where
  id      : Nat
  startPc : Nat
  endPc   : Nat
  succs   : Array Nat := #[]
  preds   : Array Nat := #[]
  deriving Repr, Inhabited

structure PtxCfg where
  blocks      : Array PtxBasicBlock
  pcToBb      : Array Nat
  loopHeaders : Std.HashMap Nat (Array Nat)
  loopPcs     : Array Bool
  bbLoopDepth : Array Nat := #[]
  bbIdom      : Array Int := #[]
  loopSpans   : Array (Nat × Nat × Nat × Nat) := #[]  -- sorted by spanLen: (spanLen, hdrStart, maxEnd, hdrBb)

def buildPtxCfg (k : ParsedPtxKernel) : PtxCfg := Id.run do
  let n := k.insts.size
  if n == 0 then
    return { blocks := #[], pcToBb := #[], loopHeaders := {}, loopPcs := #[], bbLoopDepth := #[] }
  let mut isLeader := Array.replicate n false
  isLeader := isLeader.set! 0 true
  for pc in [0:n] do
    let ins := k.insts[pc]!
    if ins.isLabel then
      isLeader := isLeader.set! pc true
    else if ins.opcode.startsWith "bra" || ins.opcode == "ret" || ins.opcode == "exit" then
      if pc + 1 < n then isLeader := isLeader.set! (pc + 1) true
      if ins.opcode.startsWith "bra" && ins.srcs.size > 0 then
        if let some tpc := resolvePtxLabel? k pc (trimS ins.srcs[0]!) then
          if tpc < n then isLeader := isLeader.set! tpc true
  let mut leaders : Array Nat := #[]
  for pc in [0:n] do
    if isLeader[pc]! then leaders := leaders.push pc

  let mut blocks : Array PtxBasicBlock := #[]
  let mut pcToBb := Array.replicate n 0
  for idx in [0:leaders.size] do
    let st := leaders[idx]!
    let en := if idx + 1 < leaders.size then leaders[idx + 1]! else n
    blocks := blocks.push { id := idx, startPc := st, endPc := en }
    for pc in [st:en] do
      pcToBb := pcToBb.set! pc idx

  let mut loopHdrs : Std.HashMap Nat (Array Nat) := {}
  let mut loopPcs := Array.replicate n false
  for idx in [0:blocks.size] do
    let bb := blocks[idx]!
    if bb.startPc < bb.endPc then
      let lastPc := bb.endPc - 1
      let last := k.insts[lastPc]!
      let mut succs : Array Nat := #[]
      if last.opcode == "ret" || last.opcode == "exit" then
        pure ()
      else if last.opcode.startsWith "bra" then
        if last.srcs.size > 0 then
          if let some tpc := resolvePtxLabel? k lastPc (trimS last.srcs[0]!) then
            if tpc < n then
              let tbb := pcToBb[tpc]!
              succs := succs.push tbb
              if tbb ≤ idx then
                let cur := loopHdrs.getD tbb #[]
                loopHdrs := loopHdrs.insert tbb (cur.push idx)
              if tpc ≤ lastPc then
                for p in [tpc : lastPc + 1] do
                  loopPcs := loopPcs.set! p true
        if last.pred.isSome && idx + 1 < blocks.size then
          if !succs.contains (idx + 1) then succs := succs.push (idx + 1)
      else if idx + 1 < blocks.size then
        succs := succs.push (idx + 1)
      blocks := blocks.set! idx { bb with succs := succs }

  -- Populate preds
  for idx in [0:blocks.size] do
    for s in blocks[idx]!.succs do
      if s < blocks.size then
        let sb := blocks[s]!
        if !sb.preds.contains idx then
          blocks := blocks.set! s { sb with preds := sb.preds.push idx }

  -- Compute per-basic-block natural loop nesting depth (0 = straight-line, 1 = single loop, 2+ = nested)
  let mut bbLoopDepth := Array.replicate blocks.size 0
  for (hdrBb, backBbs) in loopHdrs.toList do
    let mut inLoop : Std.HashSet Nat := ({} : Std.HashSet Nat).insert hdrBb
    let mut bodyBbs : Array Nat := #[hdrBb]
    let mut work : Array Nat := #[]
    for b in backBbs do
      if !inLoop.contains b then
        inLoop := inLoop.insert b
        bodyBbs := bodyBbs.push b
        work := work.push b
    while !work.isEmpty do
      let cur := work[work.size - 1]!
      work := work.pop
      if cur < blocks.size then
        for p in blocks[cur]!.preds do
          if !inLoop.contains p && p ≥ hdrBb then
            inLoop := inLoop.insert p
            bodyBbs := bodyBbs.push p
            work := work.push p
    for b in bodyBbs do
      if b < bbLoopDepth.size then
        bbLoopDepth := bbLoopDepth.set! b (bbLoopDepth[b]! + 1)

  for pc in [0:n] do
    let bb := pcToBb[pc]!
    if bb < bbLoopDepth.size && bbLoopDepth[bb]! > 0 then
      loopPcs := loopPcs.set! pc true

  -- Compute immediate dominators (`bbIdom : Array Int`, `-1` unreachable, `0` entry)
  -- via Cooper-Harvey-Kennedy over reverse-postorder from entry block 0.
  let numBbs := blocks.size
  let mut bbIdom : Array Int := Array.replicate numBbs (-1)
  if numBbs > 0 then
    let mut visitedRpo := Array.replicate numBbs false
    let mut postorder : Array Nat := #[]
    let mut dfsStack : Array (Nat × Nat) := #[(0, 0)]
    visitedRpo := visitedRpo.set! 0 true
    while !dfsStack.isEmpty do
      let (u, sIdx) := dfsStack[dfsStack.size - 1]!
      let uSuccs := blocks[u]!.succs
      if sIdx < uSuccs.size then
        dfsStack := dfsStack.set! (dfsStack.size - 1) (u, sIdx + 1)
        let v := uSuccs[sIdx]!
        if v < numBbs && !visitedRpo[v]! then
          visitedRpo := visitedRpo.set! v true
          dfsStack := dfsStack.push (v, 0)
      else
        dfsStack := dfsStack.pop
        postorder := postorder.push u
    let rpo := postorder.reverse
    let mut rpoRank := Array.replicate numBbs numBbs
    for idx in [0:rpo.size] do
      rpoRank := rpoRank.set! rpo[idx]! idx
    bbIdom := bbIdom.set! 0 0
    let intersect (idom : Array Int) (b1 b2 : Nat) : Nat := Id.run do
      let mut f1 := b1
      let mut f2 := b2
      let mut guard := 0
      while f1 != f2 && guard < numBbs + 2 do
        guard := guard + 1
        while rpoRank[f1]! > rpoRank[f2]! && guard < numBbs + 2 do
          guard := guard + 1
          let d1 := idom[f1]!
          if d1 < 0 then break
          f1 := d1.toNat
        while rpoRank[f2]! > rpoRank[f1]! && guard < numBbs + 2 do
          guard := guard + 1
          let d2 := idom[f2]!
          if d2 < 0 then break
          f2 := d2.toNat
      return f1
    let mut changed := true
    let mut domIter := 0
    while changed && domIter < 64 do
      changed := false
      domIter := domIter + 1
      for idx in [1:rpo.size] do
        let b := rpo[idx]!
        let mut newIdom : Int := -1
        for p in blocks[b]!.preds do
          if p < numBbs && bbIdom[p]! ≥ 0 then
            if newIdom < 0 then
              newIdom := Int.ofNat p
            else
              newIdom := Int.ofNat (intersect bbIdom p newIdom.toNat)
        if newIdom ≥ 0 && bbIdom[b]! != newIdom then
          bbIdom := bbIdom.set! b newIdom
          changed := true

  let mut loopSpans : Array (Nat × Nat × Nat × Nat) := #[]
  for (hdrBb, backBbs) in loopHdrs.toList do
    if hdrBb < blocks.size then
      let hdrStart := blocks[hdrBb]!.startPc
      let mut maxEnd := hdrStart
      for bb in backBbs do
        if bb < blocks.size then maxEnd := max maxEnd blocks[bb]!.endPc
      loopSpans := loopSpans.push (maxEnd - hdrStart, hdrStart, maxEnd, hdrBb)
  let loopSpansSorted := loopSpans.qsort (fun a b => a.1 < b.1)

  return {
    blocks := blocks, pcToBb := pcToBb, loopHeaders := loopHdrs,
    loopPcs := loopPcs, bbLoopDepth := bbLoopDepth, bbIdom := bbIdom,
    loopSpans := loopSpansSorted
  }

structure PtxLoopIvInfo where
  initPc    : Nat
  stride    : Int
  hdrBb     : Nat
  hdrStart  : Nat
  maxEnd    : Nat
  tripBound : Option Nat := none
  deriving Repr

def detectLoopIvs (k : ParsedPtxKernel) (cfg : PtxCfg) :
    Std.HashMap String PtxLoopIvInfo := Id.run do
  let mut ivs : Std.HashMap String PtxLoopIvInfo := {}
  for (hdrBb, backBbs) in cfg.loopHeaders.toList do
    if hdrBb ≥ cfg.blocks.size then continue
    let hdrStart := cfg.blocks[hdrBb]!.startPc
    let mut maxEnd := hdrStart
    for bb in backBbs do
      if bb < cfg.blocks.size then maxEnd := max maxEnd cfg.blocks[bb]!.endPc
    let mut updates : Std.HashMap String Int := {}
    let mut nonAffine : Std.HashSet String := {}
    let endPcClamped := min maxEnd k.insts.size
    for pc in [hdrStart : endPcClamped] do
      let ins := k.insts[pc]!
      if ins.isLabel then continue
      if let some dst := ins.dst then
        let bop := fastBeforeDot ins.opcode
        if (bop == "add" || bop == "sub") && ins.srcs.size ≥ 2 then
          let s0 := trimS ins.srcs[0]!
          let s1 := trimS ins.srcs[1]!
          if s0 == dst then
            if let some c := parseIntConst? s1 then
              let delta := if bop == "add" then c else -c
              updates := updates.insert dst (updates.getD dst 0 + delta)
              continue
          else if bop == "add" && s1 == dst then
            if let some c := parseIntConst? s0 then
              updates := updates.insert dst (updates.getD dst 0 + c)
              continue
        if dst.contains '|' then
          for part in dst.splitOn "|" do
            let p := trimS part
            if !p.isEmpty then nonAffine := nonAffine.insert p
        else
          nonAffine := nonAffine.insert dst
    for (reg, stride) in updates.toList do
      if nonAffine.contains reg || stride == 0 then continue
      let mut initPc? : Option Nat := none
      let mut p := hdrStart
      while p > 0 do
        p := p - 1
        let ins := k.insts[p]!
        if !ins.isLabel && ins.dst == some reg then
          initPc? := some p
          break
      if let some ipc := initPc? then
        -- Detect optional constant trip bound for positive affine IVs initialized to 0
        let mut tripB? : Option Nat := none
        if stride > 0 then
          let initIns := k.insts[ipc]!
          let initIsZero :=
            initIns.opcode.startsWith "mov" && initIns.srcs.size > 0 &&
            (parseIntConst? initIns.srcs[0]! == some 0)
          if initIsZero then
            for pc in [hdrStart : endPcClamped] do
              let ci := k.insts[pc]!
              if (ci.opcode.startsWith "setp.lt." || ci.opcode.startsWith "setp.lo." ||
                  ci.opcode.startsWith "setp.ne.") && ci.srcs.size ≥ 2 then
                if trimS ci.srcs[0]! == reg then
                  if let some lim := parseNatHexDec? ci.srcs[1]! then
                    if lim > 0 then
                      let stN := stride.natAbs
                      tripB? := some ((lim + stN - 1) / stN)
                      break
        let info : PtxLoopIvInfo := {
          initPc := ipc, stride := stride, hdrBb := hdrBb,
          hdrStart := hdrStart, maxEnd := maxEnd, tripBound := tripB?
        }
        match ivs[reg]? with
        | some prev =>
            if maxEnd - hdrStart < prev.maxEnd - prev.hdrStart then
              ivs := ivs.insert reg info
        | none =>
            ivs := ivs.insert reg info
  return ivs

def enclosingLoopHeaders (cfg : PtxCfg) (atPc : Nat) : Array Nat := Id.run do
  let mut out : Array Nat := #[]
  for (_, hdrStart, maxEnd, hdrBb) in cfg.loopSpans do
    if hdrStart ≤ atPc && atPc < maxEnd then
      out := out.push hdrBb
  return out

def findArrayIdx (xs : Array Nat) (x : Nat) : Option Nat := Id.run do
  for i in [0:xs.size] do
    if xs[i]! == x then return some i
  return none

/-- Symbolic expression AST matching `TileCert/Hardware/ConsistencyModel.lean:PtxExpr` plus
    `bfe`/`bfi`, arbitrary-depth nested loop IVs (`k`, `k2`, `iv slot`), ring-buffer `stage`,
    and aligned kernel args. -/
inductive SymPtxExpr where
  | const (v : Nat)
  | var (name : String)
  | k2
  | iv (slot : Nat)
  | stage (modulus : Nat)
  | argAligned (name : String) (alignBytes : Nat)
  | bin (op : PtxBinOp) (a b : SymPtxExpr)
  | lop3 (a b c : SymPtxExpr) (imm : Nat)
  | bfe (a pos len : SymPtxExpr)
  | bfi (f a pos len : SymPtxExpr)
  | unOp (op : PtxUnOp) (a : SymPtxExpr)
  | prmt (a b sel : SymPtxExpr)
  | shfl (mode : PtxShflMode) (src : SymPtxExpr) (off clamp : Nat)
  deriving Repr, BEq, Inhabited

def SymPtxExpr.eval (e : SymPtxExpr) (lane kVal : Nat) (k2Val : Nat := 0) (stageVal : Nat := 0) : Nat :=
  let m32 := 0x100000000
  match e with
  | .const v => v % m32
  | .var nm =>
      if nm == "l" then lane % m32
      else if nm == "k" then kVal % m32
      else 0
  | .k2 => k2Val % m32
  | .iv _ => 0
  | .stage m => (if m == 0 then 0 else stageVal % m) % m32
  | .argAligned _ _ => 0
  | .bin op a b =>
      let av := UInt32.ofNat (a.eval lane kVal k2Val stageVal)
      let bv := UInt32.ofNat (b.eval lane kVal k2Val stageVal)
      (evalPtxBinOp op av bv).toNat
  | .lop3 a b c imm =>
      (evalPtxLop3U32 (UInt32.ofNat (a.eval lane kVal k2Val stageVal))
        (UInt32.ofNat (b.eval lane kVal k2Val stageVal))
        (UInt32.ofNat (c.eval lane kVal k2Val stageVal)) imm).toNat
  | .bfe a pos len =>
      let av := a.eval lane kVal k2Val stageVal
      let p := pos.eval lane kVal k2Val stageVal &&& 31
      let l := len.eval lane kVal k2Val stageVal &&& 31
      let mask := if l ≥ 32 then 0xFFFFFFFF else (1 <<< l) - 1
      ((av >>> p) &&& mask) % m32
  | .bfi f a pos len =>
      let fv := f.eval lane kVal k2Val stageVal
      let av := a.eval lane kVal k2Val stageVal
      let p := pos.eval lane kVal k2Val stageVal &&& 31
      let l := len.eval lane kVal k2Val stageVal &&& 31
      let m := if l ≥ 32 then 0xFFFFFFFF else (1 <<< l) - 1
      let insMask := (m <<< p) &&& 0xFFFFFFFF
      (((av &&& (0xFFFFFFFF ^^^ insMask)) ||| (((fv &&& m) <<< p) &&& insMask)) &&& 0xFFFFFFFF) % m32
  | .unOp op a =>
      (evalPtxUnOp op (UInt32.ofNat (a.eval lane kVal k2Val stageVal))).toNat
  | .prmt a b sel =>
      (evalPtxPrmt (UInt32.ofNat (a.eval lane kVal k2Val stageVal))
        (UInt32.ofNat (b.eval lane kVal k2Val stageVal))
        (UInt32.ofNat (sel.eval lane kVal k2Val stageVal))).toNat
  | .shfl mode src off clamp =>
      src.eval (evalPtxShflLane mode (lane % 32) off clamp) kVal k2Val stageVal

theorem SymPtxExpr.eval_lt (e : SymPtxExpr) (lane kVal : Nat) (k2Val : Nat := 0) (stageVal : Nat := 0) :
    e.eval lane kVal k2Val stageVal < 2 ^ 32 := by
  induction e generalizing lane with
  | const _ => exact Nat.mod_lt _ (by decide)
  | var nm =>
      unfold SymPtxExpr.eval
      by_cases h1 : nm == "l"
      · simp only [h1, ite_true]; exact Nat.mod_lt _ (by decide)
      · simp only [h1, Bool.false_eq_true, ite_false]
        by_cases h2 : nm == "k"
        · simp only [h2, ite_true]; exact Nat.mod_lt _ (by decide)
        · simp only [h2, Bool.false_eq_true, ite_false]; decide
  | k2 => exact Nat.mod_lt _ (by decide)
  | iv _ => simp [SymPtxExpr.eval]
  | stage _ => exact Nat.mod_lt _ (by decide)
  | argAligned _ _ => simp [SymPtxExpr.eval]
  | bin _ _ _ _ _ => exact UInt32.toNat_lt _
  | lop3 _ _ _ _ _ _ _ => exact UInt32.toNat_lt _
  | bfe _ _ _ _ _ _ => exact Nat.mod_lt _ (by decide)
  | bfi _ _ _ _ _ _ _ _ => exact Nat.mod_lt _ (by decide)
  | unOp _ _ _ => exact UInt32.toNat_lt _
  | prmt _ _ _ _ _ _ => exact UInt32.toNat_lt _
  | shfl mode _ off clamp ih => exact ih (evalPtxShflLane mode (lane % 32) off clamp)

def SymPtxExpr.onlyLK : SymPtxExpr → Bool
  | .const _ => true
  | .var nm => nm == "l" || nm == "k"
  | .k2 => true
  | .iv _ => true
  | .stage m => m > 0
  | .argAligned _ _ => false
  | .bin _ a b => a.onlyLK && b.onlyLK
  | .lop3 a b c _ => a.onlyLK && b.onlyLK && c.onlyLK
  | .bfe a p l => a.onlyLK && p.onlyLK && l.onlyLK
  | .bfi f a p l => f.onlyLK && a.onlyLK && p.onlyLK && l.onlyLK
  | .unOp _ a => a.onlyLK
  | .prmt a b sel => a.onlyLK && b.onlyLK && sel.onlyLK
  | .shfl _ src _ _ => src.onlyLK

/-- True iff `e` references any unconstrained runtime `ld.param` variable (`param_*`). -/
def SymPtxExpr.usesParam : SymPtxExpr → Bool
  | .const _ | .k2 | .iv _ | .stage _ | .argAligned _ _ => false
  | .var nm => nm.startsWith "param_"
  | .bin _ a b => a.usesParam || b.usesParam
  | .lop3 a b c _ => a.usesParam || b.usesParam || c.usesParam
  | .bfe a pos len => a.usesParam || pos.usesParam || len.usesParam
  | .bfi f a pos len => f.usesParam || a.usesParam || pos.usesParam || len.usesParam
  | .unOp _ a => a.usesParam
  | .prmt a b sel => a.usesParam || b.usesParam || sel.usesParam
  | .shfl _ src _ _ => src.usesParam

def ptxPow2Log? (c : Nat) : Option Nat := Id.run do
  if c == 0 || (c &&& (c - 1)) != 0 then return none
  let mut x := c
  for k in [0:32] do
    if x ≤ 1 then return some k
    x := x >>> 1
  return some 32

@[inline] def ptxTrailingZeros32 (c : Nat) : Nat := trailingZeros32 c
@[inline] def ptxBitWidth32 (m : Nat) : Nat := bitWidth32 (m &&& 0xFFFFFFFF)

/-- Exact bottom-up bit-window periodicity: returns `some B` when bits `0..(needBits-1)` of `e`
    depend ONLY on bits `0..(B-1)` of any `param_*` variables (so `e` is strictly periodic in
    every `param_*` with period `2^B`), or `none` if truly non-periodic (e.g. non-power-of-2
    division, `min`/`max`, `mulHi`, `ashr`, variable shifts). Handles constant `shr`, `bfe`,
    `bfi`, power-of-2 `div`/`rem`, constant `band` masks, and trailing zeros in `mul`/`shl`. -/
def SymPtxExpr.reqParamBits : SymPtxExpr → Nat → Option Nat
  | .const _, _ | .k2, _ | .iv _, _ | .stage _, _ | .argAligned _ _, _ => some 0
  | .var nm, needBits =>
      if needBits == 0 then some 0
      else if nm.startsWith "param_" then some needBits else some 0
  | .bin op a b, needBits =>
      if needBits == 0 then some 0
      else
        let comb (ra rb : Option Nat) : Option Nat :=
          match ra, rb with
          | some x, some y => some (max x y)
          | _, _ => none
        match op with
        | .add | .sub | .bor | .bxor => comb (a.reqParamBits needBits) (b.reqParamBits needBits)
        | .band =>
            match a, b with
            | _, .const m => a.reqParamBits (min needBits (ptxBitWidth32 m))
            | .const m, _ => b.reqParamBits (min needBits (ptxBitWidth32 m))
            | _, _ => comb (a.reqParamBits needBits) (b.reqParamBits needBits)
        | .mul | .mulWideU16 | .mulWideS16 =>
            match a, b with
            | _, .const c =>
                let tz := ptxTrailingZeros32 c
                if tz ≥ needBits then some 0 else a.reqParamBits (needBits - tz)
            | .const c, _ =>
                let tz := ptxTrailingZeros32 c
                if tz ≥ needBits then some 0 else b.reqParamBits (needBits - tz)
            | _, _ => comb (a.reqParamBits needBits) (b.reqParamBits needBits)
        | .shl | .shl16 =>
            match b with
            | .const s =>
                let sh := s &&& 31
                if sh ≥ needBits then some 0 else a.reqParamBits (needBits - sh)
            | _ => if !b.usesParam then a.reqParamBits needBits else none
        | .shr | .shr16 =>
            match b with
            | .const s =>
                let sh := s &&& 31
                if needBits + sh ≤ 32 then a.reqParamBits (needBits + sh) else none
            | _ => if !a.usesParam && !b.usesParam then some 0 else none
        | .div =>
            match b with
            | .const c =>
                match ptxPow2Log? c with
                | some sh => if needBits + sh ≤ 32 then a.reqParamBits (needBits + sh) else none
                | none => if !a.usesParam then some 0 else none
            | _ => if !a.usesParam && !b.usesParam then some 0 else none
        | .rem =>
            match b with
            | .const c =>
                match ptxPow2Log? c with
                | some k => a.reqParamBits (min needBits k)
                | none => if !a.usesParam then some 0 else none
            | _ => if !a.usesParam && !b.usesParam then some 0 else none
        | .ashr | .ashr16 | .minU | .minS | .maxU | .maxS | .mulHiU | .mulHiS =>
            if !a.usesParam && !b.usesParam then some 0 else none
  | .lop3 a b c _, needBits =>
      if needBits == 0 then some 0
      else match a.reqParamBits needBits, b.reqParamBits needBits, c.reqParamBits needBits with
        | some x, some y, some z => some (max x (max y z))
        | _, _, _ => none
  | .unOp op a, needBits =>
      if needBits == 0 || !a.usesParam then some 0
      else match op with
        | .bnot | .neg => a.reqParamBits needBits
        | .zext8 | .sext8 => a.reqParamBits (min needBits 8)
        | .zext16 | .sext16 => a.reqParamBits (min needBits 16)
        | .brev | .clz | .popc | .absS => none
  | .shfl _ src _ _, needBits =>
      if needBits == 0 then some 0 else src.reqParamBits needBits
  | .bfe a pos len, needBits =>
      if needBits == 0 then some 0
      else match pos, len with
        | .const p, .const l =>
            let sh := p &&& 31
            let effL := min needBits (min 32 l)
            if effL == 0 then some 0
            else if effL + sh ≤ 32 then a.reqParamBits (effL + sh)
            else none
        | _, _ => if !a.usesParam && !pos.usesParam && !len.usesParam then some 0 else none
  | .bfi f a pos len, needBits =>
      if needBits == 0 then some 0
      else match pos, len with
        | .const p, .const l =>
            let sh := p &&& 31
            let fNeed := if sh ≥ needBits then 0 else min (needBits - sh) l
            match f.reqParamBits fNeed, a.reqParamBits needBits with
            | some x, some y => some (max x y)
            | _, _ => none
        | _, _ => if !f.usesParam && !a.usesParam && !pos.usesParam && !len.usesParam then some 0 else none
  | .prmt a b sel, needBits =>
      if needBits == 0 || (!a.usesParam && !b.usesParam && !sel.usesParam) then some 0 else none

/-- Single-pass check that `e` does not depend on lane `l` (warp-uniform across all 32 lanes,
    even if it depends on runtime params or uniform loop/stage indices). -/
def SymPtxExpr.isLaneAndLoopFree : SymPtxExpr → Bool
  | .const _ | .argAligned _ _ | .k2 | .iv _ | .stage _ => true
  | .var nm => nm != "l"
  | .bin _ a b => a.isLaneAndLoopFree && b.isLaneAndLoopFree
  | .lop3 a b c _ => a.isLaneAndLoopFree && b.isLaneAndLoopFree && c.isLaneAndLoopFree
  | .unOp _ a => a.isLaneAndLoopFree
  | .shfl _ _ _ _ => false
  | .bfe a p l => a.isLaneAndLoopFree && p.isLaneAndLoopFree && l.isLaneAndLoopFree
  | .bfi f a p l => f.isLaneAndLoopFree && a.isLaneAndLoopFree && p.isLaneAndLoopFree && l.isLaneAndLoopFree
  | .prmt a b s => a.isLaneAndLoopFree && b.isLaneAndLoopFree && s.isLaneAndLoopFree

/-- Replace maximal innermost lane/loop-independent non-periodic subtrees (containing a runtime
    `param_*`) with fresh periodic scalar variables `param___u{i}`, preserving outer periodic
    wrappers (`+`, `-`, `*`, `<<`, `&`, `|`, `^`) so alignment/multipliers remain visible. -/
def SymPtxExpr.abstractUniformNonPeriodic (needBits : Nat) (e : SymPtxExpr) :
    SymPtxExpr × Array SymPtxExpr :=
  let rec go (cur : SymPtxExpr) (seen : Array SymPtxExpr) : SymPtxExpr × Array SymPtxExpr :=
    if !cur.usesParam then (cur, seen)
    else if (cur.reqParamBits needBits).isSome then (cur, seen)
    else
      let abstractThis : SymPtxExpr × Array SymPtxExpr :=
        match seen.findIdx? (fun s => s == cur) with
        | some idx => (.var s!"param___u{idx}", seen)
        | none => (.var s!"param___u{seen.size}", seen.push cur)
      match cur with
      | .bin op a b =>
          let isWrap := match op with
            | .add | .sub | .mul | .mulWideU16 | .mulWideS16 | .band | .bor | .bxor => true
            | .shl | .shl16 => !b.usesParam
            | _ => false
          if isWrap then
            let (a', s1) := go a seen
            let (b', s2) := go b s1
            (.bin op a' b', s2)
          else if cur.isLaneAndLoopFree then abstractThis
          else (cur, seen)
      | .lop3 a b c imm =>
          let (a', s1) := go a seen
          let (b', s2) := go b s1
          let (c', s3) := go c s2
          (.lop3 a' b' c' imm, s3)
      | .unOp op a =>
          let isWrap := match op with
            | .bnot | .neg | .zext8 | .zext16 | .sext8 | .sext16 => true
            | _ => false
          if isWrap then
            let (a', s1) := go a seen
            (.unOp op a', s1)
          else if cur.isLaneAndLoopFree then abstractThis
          else (cur, seen)
      | _ =>
          if cur.isLaneAndLoopFree then abstractThis
          else (cur, seen)
  go e #[]

/-- Translate a `k`-free `SymPtxExpr` into a pure Lean 4 `BitVec 32` expression string for
    `bv_decide` certificate emission over all `2^32` runtime parameter values. -/
def SymPtxExpr.toBv32Lean? (pMap : List (String × String)) : SymPtxExpr → Option String
  | .const c => some s!"({c % 0x100000000}#32)"
  | .var nm =>
      if nm == "l" then some "l"
      else pMap.lookup nm
  | .bin op a b => do
      let sa ← a.toBv32Lean? pMap
      let sb ← b.toBv32Lean? pMap
      match op with
      | .add => some s!"({sa} + {sb})"
      | .sub => some s!"({sa} - {sb})"
      | .mul => some s!"({sa} * {sb})"
      | .band => some s!"({sa} &&& {sb})"
      | .bor => some s!"({sa} ||| {sb})"
      | .bxor => some s!"({sa} ^^^ {sb})"
      | .shl => some s!"({sa} <<< ({sb} &&& 31#32))"
      | .shr => some s!"({sa} >>> ({sb} &&& 31#32))"
      | .ashr =>
          match b with
          | .const s => some s!"(BitVec.sshiftRight {sa} {s &&& 31})"
          | _ => none
      | .shl16 => some s!"((({sa} &&& 65535#32) <<< ({sb} &&& 15#32)) &&& 65535#32)"
      | .shr16 => some s!"(({sa} &&& 65535#32) >>> ({sb} &&& 15#32))"
      | .mulWideU16 => some s!"(({sa} &&& 65535#32) * ({sb} &&& 65535#32))"
      | .minU => some s!"(if {sa} < {sb} then {sa} else {sb})"
      | .maxU => some s!"(if {sa} < {sb} then {sb} else {sa})"
      | .minS => some s!"(if BitVec.slt {sa} {sb} then {sa} else {sb})"
      | .maxS => some s!"(if BitVec.slt {sa} {sb} then {sb} else {sa})"
      | .div =>
          match b with
          | .const c => if c > 0 then some s!"({sa} / {c % 0x100000000}#32)" else some "0#32"
          | _ => some s!"(if {sb} == 0#32 then 0#32 else {sa} / {sb})"
      | .rem =>
          match b with
          | .const c => if c > 0 then some s!"({sa} % {c % 0x100000000}#32)" else some "0#32"
          | _ => some s!"(if {sb} == 0#32 then 0#32 else {sa} % {sb})"
      | .mulHiU => some s!"(((BitVec.zeroExtend 64 {sa} * BitVec.zeroExtend 64 {sb}) >>> 32#64).truncate 32)"
      | .ashr16 | .mulWideS16 | .mulHiS => none
  | .unOp op a => do
      let sa ← a.toBv32Lean? pMap
      match op with
      | .bnot => some s!"(~~~{sa})"
      | .neg => some s!"(-{sa})"
      | .zext8 => some s!"({sa} &&& 255#32)"
      | .zext16 => some s!"({sa} &&& 65535#32)"
      | .sext8 => some s!"(BitVec.signExtend 32 ({sa}.truncate 8))"
      | .sext16 => some s!"(BitVec.signExtend 32 ({sa}.truncate 16))"
      | .brev | .clz | .popc | .absS => none
  | .bfe a (.const pos) (.const len) => do
      let sa ← a.toBv32Lean? pMap
      let p := pos &&& 31
      let l := min 32 len
      let m := if l ≥ 32 then 0xFFFFFFFF else (1 <<< l) - 1
      some s!"(({sa} >>> {p}#32) &&& {m}#32)"
  | .bfi f a (.const pos) (.const len) => do
      let sf ← f.toBv32Lean? pMap
      let sa ← a.toBv32Lean? pMap
      let p := pos &&& 31
      let l := min 32 len
      let m := if l ≥ 32 then 0xFFFFFFFF else (1 <<< l) - 1
      let sm := (m <<< p) &&& 0xFFFFFFFF
      some s!"(({sa} &&& (~~~{sm}#32)) ||| ((({sf} &&& {m}#32) <<< {p}#32)))"
  | _ => none

@[inline] def natPow2Factor256 (c : Nat) : Nat := pow2Factor256 c

/-- Syntactically compute a guaranteed power-of-2 multiplier `g ∈ {1, 2, 4, 8, 16, 32, 64, 128, 256}`
    such that shifting `pv` by `256 / g` leaves `e` invariant modulo `256` (when periodic mod 256).
    Returns `256` when `pv` does not appear in `e`. -/
def SymPtxExpr.paramMulPow2 (pv : String) : SymPtxExpr → Nat
  | .const _ | .k2 | .iv _ | .stage _ | .argAligned _ _ => 256
  | .var nm => if nm == pv then 1 else 256
  | .bin op a b =>
      match op with
      | .add | .sub | .band | .bor | .bxor => min (a.paramMulPow2 pv) (b.paramMulPow2 pv)
      | .mul | .mulWideS16 | .mulWideU16 =>
          match a, b with
          | _, .const c => min 256 (a.paramMulPow2 pv * natPow2Factor256 c)
          | .const c, _ => min 256 (b.paramMulPow2 pv * natPow2Factor256 c)
          | _, _ => min (a.paramMulPow2 pv) (b.paramMulPow2 pv)
      | .shl | .shl16 =>
          match b with
          | .const s => min 256 (a.paramMulPow2 pv * (1 <<< min 8 (s &&& 31)))
          | _ => 1
      | _ => 1
  | .lop3 a b c _ => min (a.paramMulPow2 pv) (min (b.paramMulPow2 pv) (c.paramMulPow2 pv))
  | .unOp op a =>
      match op with
      | .bnot | .neg | .sext8 | .sext16 | .zext8 | .zext16 => a.paramMulPow2 pv
      | _ => 1
  | .shfl _ src _ _ => src.paramMulPow2 pv
  | .bfe _ _ _ | .bfi _ _ _ _ | .prmt _ _ _ => 1

/-- Single-pass check returning `(usesPv, hasLane, additiveUniformInPv)`:
    `additiveUniformInPv = true` means every occurrence of `pv` enters only as a lane-uniform
    additive/subtractive offset (e.g. `base(l, k) + uniform(pv)`), so any 4B-aligned change in
    `pv` shifts all 32 lanes' banks cyclically by the same constant and preserves bank conflicts! -/
def SymPtxExpr.additiveUniformInfo (pv : String) : SymPtxExpr → Bool × Bool × Bool
  | .const _ | .k2 | .iv _ | .stage _ | .argAligned _ _ => (false, false, true)
  | .var nm =>
      if nm == pv then (true, false, true)
      else if nm == "l" then (false, true, true)
      else (false, false, true)
  | .bin op a b =>
      let (ua, la, okA) := a.additiveUniformInfo pv
      let (ub, lb, okB) := b.additiveUniformInfo pv
      let u := ua || ub
      let l := la || lb
      let ok :=
        if !u then true
        else if !l then true
        else match op with
          | .add | .sub => okA && okB
          | .mul =>
              if !ub && !lb then okA
              else if !ua && !la then okB
              else false
          | .shl =>
              if !ub && !lb then okA else false
          | _ => false
      (u, l, ok)
  | .lop3 a b c _ =>
      let (ua, la, _) := a.additiveUniformInfo pv
      let (ub, lb, _) := b.additiveUniformInfo pv
      let (uc, lc, _) := c.additiveUniformInfo pv
      let u := ua || ub || uc
      let l := la || lb || lc
      (u, l, !u || !l)
  | .unOp op a =>
      let (ua, la, okA) := a.additiveUniformInfo pv
      let ok := if !ua || !la then true else (op == .neg && okA)
      (ua, la, ok)
  | .shfl _ src _ _ =>
      let (us, ls, _) := src.additiveUniformInfo pv
      (us, ls, !us || !ls)
  | .bfe a p l =>
      let (ua, la, _) := a.additiveUniformInfo pv
      let (up, lp, _) := p.additiveUniformInfo pv
      let (ul, ll, _) := l.additiveUniformInfo pv
      let u := ua || up || ul
      let ln := la || lp || ll
      (u, ln, !u || !ln)
  | .bfi f a p l =>
      let (uf, lf, _) := f.additiveUniformInfo pv
      let (ua, la, _) := a.additiveUniformInfo pv
      let (up, lp, _) := p.additiveUniformInfo pv
      let (ul, ll, _) := l.additiveUniformInfo pv
      let u := uf || ua || up || ul
      let ln := lf || la || lp || ll
      (u, ln, !u || !ln)
  | .prmt a b sel =>
      let (ua, la, _) := a.additiveUniformInfo pv
      let (ub, lb, _) := b.additiveUniformInfo pv
      let (us, ls, _) := sel.additiveUniformInfo pv
      let u := ua || ub || us
      let ln := la || lb || ls
      (u, ln, !u || !ln)

def SymPtxExpr.isAdditiveUniformInParam (pv : String) (e : SymPtxExpr) : Bool :=
  (e.additiveUniformInfo pv).2.2

/-- Collect up to 2 distinct unconstrained runtime `ld.param` variables (`param_*`) when `e`
    contains no other unresolved symbols. Returns `none` if 0 params, > 2 params, or any
    non-`l`/`k`/`param_*` opaque symbol appears. -/
def SymPtxExpr.paramVars? (e : SymPtxExpr) : Option (List String) :=
  let rec go (x : SymPtxExpr) (acc : List String) : Option (List String) :=
    match x with
    | .const _ | .k2 | .iv _ | .stage _ => some acc
    | .argAligned _ _ => none
    | .var nm =>
        if nm == "l" || nm == "k" then some acc
        else if nm.startsWith "param_" then
          if acc.contains nm then some acc
          else if acc.length < 2 then some (acc ++ [nm])
          else none
        else none
    | .bin _ a b => (go a acc).bind (go b)
    | .lop3 a b c _ => ((go a acc).bind (go b)).bind (go c)
    | .bfe a pos len => ((go a acc).bind (go pos)).bind (go len)
    | .bfi f a pos len => (((go f acc).bind (go a)).bind (go pos)).bind (go len)
    | .unOp _ a => go a acc
    | .prmt a b sel => ((go a acc).bind (go b)).bind (go sel)
    | .shfl _ src _ _ => go src acc
  match go e [] with
  | some vs => if vs.isEmpty then none else some vs
  | none => none

/-- If `e` depends on a single unconstrained runtime `ld.param` variable (`param_*`) plus
    `l`/`k`/loop IVs (and no other unresolved symbols), return `some paramVar`. -/
def SymPtxExpr.singleParamVar? (e : SymPtxExpr) : Option String :=
  match e.paramVars? with
  | some [pv] => some pv
  | _ => none

/-- Evaluate a `SymPtxExpr` substituting concrete values for up to 2 runtime parameters. -/
def SymPtxExpr.evalWithParam2 (e : SymPtxExpr) (pv1 pv2 : String) (p1Val p2Val lane kVal : Nat)
    (k2Val : Nat := 0) (stageVal : Nat := 0) : Nat :=
  let m32 := 0x100000000
  match e with
  | .const v => v % m32
  | .var nm =>
      if nm == "l" then lane % m32
      else if nm == "k" then kVal % m32
      else if nm == pv1 then p1Val % m32
      else if nm == pv2 then p2Val % m32
      else 0
  | .k2 => k2Val % m32
  | .iv _ => 0
  | .stage m => (if m == 0 then 0 else stageVal % m) % m32
  | .argAligned _ _ => 0
  | .bin op a b =>
      let av := UInt32.ofNat (a.evalWithParam2 pv1 pv2 p1Val p2Val lane kVal k2Val stageVal)
      let bv := UInt32.ofNat (b.evalWithParam2 pv1 pv2 p1Val p2Val lane kVal k2Val stageVal)
      (evalPtxBinOp op av bv).toNat
  | .lop3 a b c imm =>
      (evalPtxLop3U32
        (UInt32.ofNat (a.evalWithParam2 pv1 pv2 p1Val p2Val lane kVal k2Val stageVal))
        (UInt32.ofNat (b.evalWithParam2 pv1 pv2 p1Val p2Val lane kVal k2Val stageVal))
        (UInt32.ofNat (c.evalWithParam2 pv1 pv2 p1Val p2Val lane kVal k2Val stageVal)) imm).toNat
  | .bfe a pos len =>
      let av := a.evalWithParam2 pv1 pv2 p1Val p2Val lane kVal k2Val stageVal
      let p := pos.evalWithParam2 pv1 pv2 p1Val p2Val lane kVal k2Val stageVal &&& 31
      let l := len.evalWithParam2 pv1 pv2 p1Val p2Val lane kVal k2Val stageVal &&& 31
      let mask := if l ≥ 32 then 0xFFFFFFFF else (1 <<< l) - 1
      ((av >>> p) &&& mask) % m32
  | .bfi f a pos len =>
      let fv := f.evalWithParam2 pv1 pv2 p1Val p2Val lane kVal k2Val stageVal
      let av := a.evalWithParam2 pv1 pv2 p1Val p2Val lane kVal k2Val stageVal
      let p := pos.evalWithParam2 pv1 pv2 p1Val p2Val lane kVal k2Val stageVal &&& 31
      let l := len.evalWithParam2 pv1 pv2 p1Val p2Val lane kVal k2Val stageVal &&& 31
      let m := if l ≥ 32 then 0xFFFFFFFF else (1 <<< l) - 1
      let insMask := (m <<< p) &&& 0xFFFFFFFF
      (((av &&& (0xFFFFFFFF ^^^ insMask)) ||| (((fv &&& m) <<< p) &&& insMask)) &&& 0xFFFFFFFF) % m32
  | .unOp op a =>
      (evalPtxUnOp op (UInt32.ofNat (a.evalWithParam2 pv1 pv2 p1Val p2Val lane kVal k2Val stageVal))).toNat
  | .prmt a b sel =>
      (evalPtxPrmt
        (UInt32.ofNat (a.evalWithParam2 pv1 pv2 p1Val p2Val lane kVal k2Val stageVal))
        (UInt32.ofNat (b.evalWithParam2 pv1 pv2 p1Val p2Val lane kVal k2Val stageVal))
        (UInt32.ofNat (sel.evalWithParam2 pv1 pv2 p1Val p2Val lane kVal k2Val stageVal))).toNat
  | .shfl mode src off clamp =>
      src.evalWithParam2 pv1 pv2 p1Val p2Val (evalPtxShflLane mode (lane % 32) off clamp) kVal k2Val stageVal

/-- Evaluate a `SymPtxExpr` substituting a concrete value `pVal` for runtime parameter `paramVar`. -/
def SymPtxExpr.evalWithParam (e : SymPtxExpr) (paramVar : String) (pVal lane kVal : Nat)
    (k2Val : Nat := 0) (stageVal : Nat := 0) : Nat :=
  e.evalWithParam2 paramVar paramVar pVal pVal lane kVal k2Val stageVal

def SymPtxExpr.hasK : SymPtxExpr → Bool
  | .const _ | .k2 | .iv _ | .stage _ | .argAligned _ _ => false
  | .var nm => nm == "k"
  | .bin _ a b => a.hasK || b.hasK
  | .lop3 a b c _ => a.hasK || b.hasK || c.hasK
  | .bfe a p l => a.hasK || p.hasK || l.hasK
  | .bfi f a p l => f.hasK || a.hasK || p.hasK || l.hasK
  | .unOp _ a => a.hasK
  | .prmt a b sel => a.hasK || b.hasK || sel.hasK
  | .shfl _ src _ _ => src.hasK

def SymPtxExpr.hasK2 : SymPtxExpr → Bool
  | .k2 => true
  | .const _ | .var _ | .iv _ | .stage _ | .argAligned _ _ => false
  | .bin _ a b => a.hasK2 || b.hasK2
  | .lop3 a b c _ => a.hasK2 || b.hasK2 || c.hasK2
  | .bfe a p l => a.hasK2 || p.hasK2 || l.hasK2
  | .bfi f a p l => f.hasK2 || a.hasK2 || p.hasK2 || l.hasK2
  | .unOp _ a => a.hasK2
  | .prmt a b sel => a.hasK2 || b.hasK2 || sel.hasK2
  | .shfl _ src _ _ => src.hasK2

def SymPtxExpr.hasExtraIv : SymPtxExpr → Bool
  | .iv _ => true
  | .const _ | .var _ | .k2 | .stage _ | .argAligned _ _ => false
  | .bin _ a b => a.hasExtraIv || b.hasExtraIv
  | .lop3 a b c _ => a.hasExtraIv || b.hasExtraIv || c.hasExtraIv
  | .bfe a p l => a.hasExtraIv || p.hasExtraIv || l.hasExtraIv
  | .bfi f a p l => f.hasExtraIv || a.hasExtraIv || p.hasExtraIv || l.hasExtraIv
  | .unOp _ a => a.hasExtraIv
  | .prmt a b sel => a.hasExtraIv || b.hasExtraIv || sel.hasExtraIv
  | .shfl _ src _ _ => src.hasExtraIv

def SymPtxExpr.hasIvSlot (slot : Nat) : SymPtxExpr → Bool
  | .var nm => slot == 0 && nm == "k"
  | .k2 => slot == 1
  | .iv s => slot == s
  | .const _ | .stage _ | .argAligned _ _ => false
  | .bin _ a b => a.hasIvSlot slot || b.hasIvSlot slot
  | .lop3 a b c _ => a.hasIvSlot slot || b.hasIvSlot slot || c.hasIvSlot slot
  | .bfe a p l => a.hasIvSlot slot || p.hasIvSlot slot || l.hasIvSlot slot
  | .bfi f a p l => f.hasIvSlot slot || a.hasIvSlot slot || p.hasIvSlot slot || l.hasIvSlot slot
  | .unOp _ a => a.hasIvSlot slot
  | .prmt a b sel => a.hasIvSlot slot || b.hasIvSlot slot || sel.hasIvSlot slot
  | .shfl _ src _ _ => src.hasIvSlot slot

def insertSortedUniqueNat (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys =>
      if x < y then x :: y :: ys
      else if x == y then y :: ys
      else y :: insertSortedUniqueNat x ys

def mergeSortedUniqueNat : List Nat → List Nat → List Nat
  | [], ys => ys
  | x :: xs, ys => mergeSortedUniqueNat xs (insertSortedUniqueNat x ys)

def SymPtxExpr.ivSlots : SymPtxExpr → List Nat
  | .var nm => if nm == "k" then [0] else []
  | .k2 => [1]
  | .iv s => [s]
  | .const _ | .stage _ | .argAligned _ _ => []
  | .bin _ a b => mergeSortedUniqueNat a.ivSlots b.ivSlots
  | .lop3 a b c _ => mergeSortedUniqueNat a.ivSlots (mergeSortedUniqueNat b.ivSlots c.ivSlots)
  | .bfe a p l => mergeSortedUniqueNat a.ivSlots (mergeSortedUniqueNat p.ivSlots l.ivSlots)
  | .bfi f a p l => mergeSortedUniqueNat f.ivSlots (mergeSortedUniqueNat a.ivSlots (mergeSortedUniqueNat p.ivSlots l.ivSlots))
  | .unOp _ a => a.ivSlots
  | .prmt a b sel => mergeSortedUniqueNat a.ivSlots (mergeSortedUniqueNat b.ivSlots sel.ivSlots)
  | .shfl _ src _ _ => src.ivSlots

def SymPtxExpr.evalMulti (e : SymPtxExpr) (lane : Nat) (ivVals : Array Nat) (stVal : Nat) : Nat :=
  let m32 := 0x100000000
  match e with
  | .const v => v % m32
  | .var nm =>
      if nm == "l" then lane % 32
      else if nm == "k" then (ivVals.getD 0 0) % m32
      else 0
  | .k2 => (ivVals.getD 1 0) % m32
  | .iv s => (ivVals.getD s 0) % m32
  | .stage m => (if m == 0 then 0 else stVal % m) % m32
  | .argAligned _ _ => 0
  | .bin op a b =>
      let av := UInt32.ofNat (a.evalMulti lane ivVals stVal)
      let bv := UInt32.ofNat (b.evalMulti lane ivVals stVal)
      (evalPtxBinOp op av bv).toNat
  | .lop3 a b c imm =>
      (evalPtxLop3U32 (UInt32.ofNat (a.evalMulti lane ivVals stVal))
        (UInt32.ofNat (b.evalMulti lane ivVals stVal))
        (UInt32.ofNat (c.evalMulti lane ivVals stVal)) imm).toNat
  | .bfe a pos len =>
      let av := a.evalMulti lane ivVals stVal
      let p := pos.evalMulti lane ivVals stVal &&& 31
      let l := len.evalMulti lane ivVals stVal &&& 31
      let mask := if l ≥ 32 then 0xFFFFFFFF else (1 <<< l) - 1
      ((av >>> p) &&& mask) % m32
  | .bfi f a pos len =>
      let fv := f.evalMulti lane ivVals stVal
      let av := a.evalMulti lane ivVals stVal
      let p := pos.evalMulti lane ivVals stVal &&& 31
      let l := len.evalMulti lane ivVals stVal &&& 31
      let m := if l ≥ 32 then 0xFFFFFFFF else (1 <<< l) - 1
      let insMask := (m <<< p) &&& 0xFFFFFFFF
      (((av &&& (0xFFFFFFFF ^^^ insMask)) ||| (((fv &&& m) <<< p) &&& insMask)) &&& 0xFFFFFFFF) % m32
  | .unOp op a =>
      (evalPtxUnOp op (UInt32.ofNat (a.evalMulti lane ivVals stVal))).toNat
  | .prmt a b sel =>
      (evalPtxPrmt (UInt32.ofNat (a.evalMulti lane ivVals stVal))
        (UInt32.ofNat (b.evalMulti lane ivVals stVal))
        (UInt32.ofNat (sel.evalMulti lane ivVals stVal))).toNat
  | .shfl mode src off clamp =>
      src.evalMulti (evalPtxShflLane mode (lane % 32) off clamp) ivVals stVal

def SymPtxExpr.hasStage : SymPtxExpr → Bool
  | .stage _ => true
  | .const _ | .var _ | .k2 | .iv _ | .argAligned _ _ => false
  | .bin _ a b => a.hasStage || b.hasStage
  | .lop3 a b c _ => a.hasStage || b.hasStage || c.hasStage
  | .bfe a p l => a.hasStage || p.hasStage || l.hasStage
  | .bfi f a p l => f.hasStage || a.hasStage || p.hasStage || l.hasStage
  | .unOp _ a => a.hasStage
  | .prmt a b sel => a.hasStage || b.hasStage || sel.hasStage
  | .shfl _ src _ _ => src.hasStage

def SymPtxExpr.hasL : SymPtxExpr → Bool
  | .const _ | .k2 | .iv _ | .stage _ | .argAligned _ _ => false
  | .var nm => nm == "l"
  | .bin _ a b => a.hasL || b.hasL
  | .lop3 a b c _ => a.hasL || b.hasL || c.hasL
  | .bfe a p l => a.hasL || p.hasL || l.hasL
  | .bfi f a p l => f.hasL || a.hasL || p.hasL || l.hasL
  | .unOp _ a => a.hasL
  | .prmt a b sel => a.hasL || b.hasL || sel.hasL
  | .shfl _ src _ _ => src.hasL

def SymPtxExpr.stageMod? : SymPtxExpr → Option Nat
  | .stage m => if m > 0 then some m else none
  | .const _ | .var _ | .k2 | .iv _ | .argAligned _ _ => none
  | .bin _ a b => a.stageMod?.orElse (fun _ => b.stageMod?)
  | .lop3 a b c _ => a.stageMod?.orElse (fun _ => b.stageMod?.orElse (fun _ => c.stageMod?))
  | .bfe a p l => a.stageMod?.orElse (fun _ => p.stageMod?.orElse (fun _ => l.stageMod?))
  | .bfi f a p l => f.stageMod?.orElse (fun _ => a.stageMod?.orElse (fun _ => p.stageMod?.orElse (fun _ => l.stageMod?)))
  | .unOp _ a => a.stageMod?
  | .prmt a b sel => a.stageMod?.orElse (fun _ => b.stageMod?.orElse (fun _ => sel.stageMod?))
  | .shfl _ src _ _ => src.stageMod?

def SymPtxExpr.detectStageMod? : SymPtxExpr → Option Nat
  | .stage m => if m > 0 then some m else none
  | .bin .rem x (.const m) =>
      if !x.hasL && (m == 2 || m == 3 || m == 4 || m == 8) then some m
      else x.detectStageMod?
  | .bin .band x (.const m) =>
      if !x.hasL && (m == 1 || m == 3 || m == 7) then some (m + 1)
      else x.detectStageMod?
  | .bin .band (.const m) x =>
      if !x.hasL && (m == 1 || m == 3 || m == 7) then some (m + 1)
      else x.detectStageMod?
  | .bin _ a b => a.detectStageMod?.orElse (fun _ => b.detectStageMod?)
  | .lop3 a b c _ => a.detectStageMod?.orElse (fun _ => b.detectStageMod?.orElse (fun _ => c.detectStageMod?))
  | .bfe a p l => a.detectStageMod?.orElse (fun _ => p.detectStageMod?.orElse (fun _ => l.detectStageMod?))
  | .bfi f a p l => f.detectStageMod?.orElse (fun _ => a.detectStageMod?.orElse (fun _ => p.detectStageMod?.orElse (fun _ => l.detectStageMod?)))
  | .unOp _ a => a.detectStageMod?
  | .prmt a b sel => a.detectStageMod?.orElse (fun _ => b.detectStageMod?.orElse (fun _ => sel.detectStageMod?))
  | .shfl _ src _ _ => src.detectStageMod?
  | _ => none

/-- Detect a lane-uniform expression whose value is guaranteed to be a multiple of `minAlign`
    (a positive power of 2, e.g. `128` for bank-period stripping or `1024` for `SW128` swizzles). -/
def SymPtxExpr.isUniformAligned (minAlign : Nat) : SymPtxExpr → Bool
  | .const c => minAlign > 0 && c % minAlign == 0
  | .argAligned _ al => minAlign > 0 && al > 0 && al % minAlign == 0
  | .var _ | .k2 | .iv _ | .stage _ => false
  | .bin .shl x (.const s) =>
      let sh := s &&& 31
      minAlign > 0 &&
      (!x.hasL) && (!x.hasK) && (!x.hasK2) && (!x.hasExtraIv) && (!x.hasStage) &&
      ((1 <<< sh) % minAlign == 0 || x.isUniformAligned minAlign ||
        match x with | .argAligned _ al => al > 0 && (al <<< sh) % minAlign == 0 | _ => false)
  | .bin .mul x y =>
      let xUnif := (!x.hasL) && (!x.hasK) && (!x.hasK2) && (!x.hasExtraIv) && (!x.hasStage)
      let yUnif := (!y.hasL) && (!y.hasK) && (!y.hasK2) && (!y.hasExtraIv) && (!y.hasStage)
      minAlign > 0 && (
        (x.isUniformAligned minAlign && yUnif) ||
        (y.isUniformAligned minAlign && xUnif) ||
        match x, y with
        | .argAligned _ al, .const c => al > 0 && (al * c) % minAlign == 0
        | .const c, .argAligned _ al => al > 0 && (c * al) % minAlign == 0
        | _, _ => false)
  | .bin .add x y => x.isUniformAligned minAlign && y.isUniformAligned minAlign
  | .bin .sub x y => x.isUniformAligned minAlign && y.isUniformAligned minAlign
  | .unOp .neg x => x.isUniformAligned minAlign
  | .shfl _ src _ _ => src.isUniformAligned minAlign
  | _ => false

/-- Detect a lane-uniform expression whose value is guaranteed to be a multiple of 128 bytes
    (e.g., `stage_idx << 14`, `tile_id * 1024`, `128`-aligned runtime base pointers / kernel args).
    By `maskedBankConflictFree_add_const_mul_128`, adding such a term never affects bank conflicts. -/
def SymPtxExpr.isUniformAligned128 (e : SymPtxExpr) : Bool :=
  e.isUniformAligned 128

def nextPow2Gt (n : Nat) : Nat := Id.run do
  let mut p : Nat := 1
  for _ in [0:31] do
    if p > n then return p
    p := p * 2
  return p

def constMaskBound? : SymPtxExpr → Option Nat
  | .const m => some m
  | .bin .band _ (.const m) => some m
  | .bin .band (.const m) _ => some m
  | _ => none

/-- **Algebraic Soundness Lemma 1 (`u32_add_pow2_shr_and`):**
    If `base` is aligned to `2^k` (`(base &&& ((1 <<< k) - 1)) = 0`) and every bit selected by
    `m` shifted left by `sh` lies strictly below `2^k`, then adding `base` before `(· >>> sh) &&& m`
    has zero effect on the extracted swizzle bits (e.g. `.align 1024` `__dynamic_shmem__0` under
    CuTe `SW128` `(addr >>> 3) & 112`). -/
theorem u32_add_pow2_shr_and (base x : UInt32) (k sh : Nat) (m : UInt32)
    (hk : k < 32) (hsh : sh < 32)
    (hBase : ∀ i : Nat, i < k → base.toBitVec.getLsbD i = false)
    (hMask : ∀ i : Nat, i < 32 → m.toBitVec.getLsbD i = true → sh + i < k) :
    (((base + x) >>> UInt32.ofNat sh) &&& m) = ((x >>> UInt32.ofNat sh) &&& m) := by
  have hMod : (base.toNat + x.toNat) % 2 ^ k = x.toNat % 2 ^ k := by
    have hDiv : 2 ^ k ∣ base.toNat := by
      have hModZ : base.toNat % 2 ^ k = 0 := by
        have hlt : ∀ i, i < k → base.toNat.testBit i = false := by
          intro i hi
          have := hBase i hi
          simpa [UInt32.toBitVec, BitVec.getLsbD] using this
        apply Nat.eq_of_testBit_eq
        intro i
        rw [Nat.testBit_mod_two_pow]
        by_cases hik : i < k
        · simp [hik, hlt i hik]
        · simp [hik]
      exact Nat.dvd_of_mod_eq_zero hModZ
    rcases hDiv with ⟨q, hq⟩
    rw [hq, Nat.mul_add_mod]
  have hAddBits : ∀ j : Nat, j < k → (base + x).toBitVec.getLsbD j = x.toBitVec.getLsbD j := by
    intro j hj
    have hjk : j < 32 := Nat.lt_trans hj hk
    have hToNat : (base + x).toNat % 2 ^ k = x.toNat % 2 ^ k := by
      have h1 : (base + x).toNat = (base.toNat + x.toNat) % 2 ^ 32 := rfl
      rw [h1]
      have hPow : 2 ^ k ∣ 2 ^ 32 := Nat.pow_dvd_pow 2 (Nat.le_of_lt hk)
      rw [Nat.mod_mod_of_dvd _ hPow, hMod]
    have htb : (base + x).toNat.testBit j = x.toNat.testBit j := by
      have hL := congrArg (fun n => n.testBit j) hToNat
      simpa [Nat.testBit_mod_two_pow, hj] using hL
    simpa [UInt32.toBitVec, BitVec.getLsbD, hjk] using htb
  apply UInt32.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [UInt32.toBitVec_and, UInt32.toBitVec_shiftRight, BitVec.getLsbD_and]
  cases hm : m.toBitVec.getLsbD i
  · simp
  · have hsi : sh + i < k := hMask i hi hm
    have hshNat : (UInt32.ofNat sh).toNat = sh := by
      rw [UInt32.toNat_ofNat']
      exact Nat.mod_eq_of_lt (Nat.lt_trans hsh (by decide))
    simpa [hshNat, Nat.mod_eq_of_lt hsh] using hAddBits (sh + i) hsi

/-- **Algebraic Soundness Lemma 2 (`u32_add_pow2_xor`):**
    If `base` is aligned to `2^k` and `m < 2^k` (e.g. `base % 128 = 0` and swizzle mask `m ≤ 112`),
    then XORing `m` commutes with adding `base`: `(base + x) ^^^ m = base + (x ^^^ m)`. -/
theorem u32_add_pow2_xor (base x m : UInt32) (k : Nat) (hk : k < 32)
    (hBase : base.toNat % 2 ^ k = 0) (hM : m.toNat < 2 ^ k) :
    ((base + x) ^^^ m) = base + (x ^^^ m) := by
  have h2kPos : 0 < 2 ^ k := Nat.two_pow_pos k
  have hB : base.toNat = 2 ^ k * (base.toNat / 2 ^ k) := by
    have := Nat.div_add_mod base.toNat (2 ^ k)
    omega
  have hX : x.toNat = 2 ^ k * (x.toNat / 2 ^ k) + x.toNat % 2 ^ k := by
    have := Nat.div_add_mod x.toNat (2 ^ k)
    omega
  have hRlt : x.toNat % 2 ^ k < 2 ^ k := Nat.mod_lt _ h2kPos
  have hDisj : ∀ q r : Nat, r < 2 ^ k → 2 ^ k * q + r = (2 ^ k * q) ||| r := by
    intro q r hr
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_or]
    by_cases hi : i < k
    · have hq0 : (2 ^ k * q).testBit i = false := by
        rw [Nat.testBit_two_pow_mul]; simp [Nat.not_le.mpr hi]
      have hsum : (2 ^ k * q + r).testBit i = r.testBit i := by
        have hm : (2 ^ k * q + r) % 2 ^ k = r := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
        have htb := congrArg (fun n => n.testBit i) hm
        rw [Nat.testBit_mod_two_pow] at htb
        simpa [hi] using htb
      simp [hq0, hsum]
    · have hr0 : r.testBit i = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hr (Nat.pow_le_pow_right (by omega) (Nat.le_of_not_lt hi)))
      have hsum : (2 ^ k * q + r).testBit i = (2 ^ k * q).testBit i := by
        rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
        have hki : k ≤ i := Nat.le_of_not_lt hi
        have hd : 2 ^ i = 2 ^ k * 2 ^ (i - k) := by rw [← Nat.pow_add, Nat.add_sub_cancel' hki]
        rw [hd, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
        rw [Nat.mul_add_div h2kPos, Nat.div_eq_of_lt hr, Nat.add_zero, Nat.mul_div_right _ h2kPos]
      simp [hr0, hsum]
  have hAddXor : ∀ q r : Nat, r < 2 ^ k → (2 ^ k * q + r) ^^^ m.toNat = 2 ^ k * q + (r ^^^ m.toNat) := by
    intro q r hr
    have hrX : r ^^^ m.toNat < 2 ^ k := Nat.xor_lt_two_pow hr hM
    rw [hDisj q r hr, hDisj q (r ^^^ m.toNat) hrX]
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_xor, Nat.testBit_or]
    by_cases hi : i < k
    · have hq0 : (2 ^ k * q).testBit i = false := by
        rw [Nat.testBit_two_pow_mul]; simp [Nat.not_le.mpr hi]
      simp [hq0]
    · have hm0 : m.toNat.testBit i = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hM (Nat.pow_le_pow_right (by omega) (Nat.le_of_not_lt hi)))
      simp [hm0]
  apply UInt32.eq_of_toBitVec_eq
  apply BitVec.eq_of_toNat_eq
  change (((base.toNat + x.toNat) % 2 ^ 32) ^^^ m.toNat) = (base.toNat + (x.toNat ^^^ m.toNat)) % 2 ^ 32
  have hModXor : ∀ a : Nat, (a % 2 ^ 32) ^^^ m.toNat = (a ^^^ m.toNat) % 2 ^ 32 := by
    intro a
    have hmlt32 : m.toNat < 2 ^ 32 := Nat.lt_trans hM (Nat.pow_lt_pow_right (by omega) hk)
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_xor, Nat.testBit_mod_two_pow]
    by_cases hi : i < 32
    · simp [hi]
    · have hm0 : m.toNat.testBit i = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hmlt32 (Nat.pow_le_pow_right (by omega) (Nat.le_of_not_lt hi)))
      simp [hi, hm0]
  rw [hModXor]
  have hLHS : base.toNat + x.toNat = 2 ^ k * (base.toNat / 2 ^ k + x.toNat / 2 ^ k) + x.toNat % 2 ^ k := by
    rw [Nat.mul_add, ← hB, Nat.add_assoc, ← hX]
  rw [hLHS, hAddXor _ _ hRlt]
  have hXxor : x.toNat ^^^ m.toNat = 2 ^ k * (x.toNat / 2 ^ k) + (x.toNat % 2 ^ k ^^^ m.toNat) := by
    conv => lhs; rw [hX]
    exact hAddXor _ _ hRlt
  rw [hXxor, Nat.mul_add, ← hB, Nat.add_assoc]

/-- Strip lane-uniform `minAlign`-aligned additive base terms (sound by
    `maskedBankConflictFree_add_const_mul_128`, `u32_add_pow2_shr_and`, and `u32_add_pow2_xor`). -/
def SymPtxExpr.stripAlignedMod : SymPtxExpr → Nat → SymPtxExpr
  | .argAligned nm al, minAlign =>
      if minAlign > 0 && al > 0 && al % minAlign == 0 then .const 0 else .argAligned nm al
  | .bin .add a b, minAlign =>
      let a' := a.stripAlignedMod minAlign
      let b' := b.stripAlignedMod minAlign
      if a'.isUniformAligned minAlign && !a'.onlyLK then b'
      else if b'.isUniformAligned minAlign && !b'.onlyLK then a'
      else if a' == .const 0 && a != .const 0 then b'
      else if b' == .const 0 && b != .const 0 then a'
      else .bin .add a' b'
  | .bin .sub a b, minAlign =>
      let a' := a.stripAlignedMod minAlign
      let b' := b.stripAlignedMod minAlign
      if b'.isUniformAligned minAlign && !b'.onlyLK then a'
      else if b' == .const 0 && b != .const 0 then a'
      else .bin .sub a' b'
  | .bin .band (.bin .shr inner (.const s)) (.const m), minAlign =>
      let sh := s &&& 31
      if m < 0x100000 && sh < 20 then
        let req := max minAlign (nextPow2Gt (m <<< sh))
        .bin .band (.bin .shr (inner.stripAlignedMod req) (.const s)) (.const m)
      else .bin .band (.bin .shr inner (.const s)) (.const m)
  | .bin .band (.const m) (.bin .shr inner (.const s)), minAlign =>
      let sh := s &&& 31
      if m < 0x100000 && sh < 20 then
        let req := max minAlign (nextPow2Gt (m <<< sh))
        .bin .band (.const m) (.bin .shr (inner.stripAlignedMod req) (.const s))
      else .bin .band (.const m) (.bin .shr inner (.const s))
  | .bin .band a (.const m), minAlign =>
      if m < 0x100000 then
        let req := max minAlign (nextPow2Gt m)
        .bin .band (a.stripAlignedMod req) (.const m)
      else .bin .band a (.const m)
  | .bin .band (.const m) a, minAlign =>
      if m < 0x100000 then
        let req := max minAlign (nextPow2Gt m)
        .bin .band (.const m) (a.stripAlignedMod req)
      else .bin .band (.const m) a
  | .bin .bxor a b, minAlign =>
      let aOk := match constMaskBound? a with | some m => m < minAlign | none => false
      let bOk := match constMaskBound? b with | some m => m < minAlign | none => false
      if aOk || bOk then
        .bin .bxor (a.stripAlignedMod minAlign) (b.stripAlignedMod minAlign)
      else .bin .bxor a b
  | .shfl mode src off clamp, minAlign =>
      let src' := src.stripAlignedMod minAlign
      if src'.isUniformAligned minAlign && !src'.onlyLK then .const 0
      else .shfl mode src' off clamp
  | e, minAlign =>
      if e.isUniformAligned minAlign && !e.onlyLK then .const 0 else e

/-- Strip lane-uniform 128B-aligned additive base terms (sound by `maskedBankConflictFree_add_const_mul_128`). -/
def SymPtxExpr.stripAligned128 (e : SymPtxExpr) : SymPtxExpr :=
  e.stripAlignedMod 128

/-- Detect pure affine dependence on loop IV `k` (`base(l) + k * stride`, returning `some stride`). -/
def SymPtxExpr.affineKStride? : SymPtxExpr → Option Nat
  | .var nm => if nm == "k" then some 1 else none
  | .bin .mul (.var nm) (.const s) => if nm == "k" then some (s % 0x100000000) else none
  | .bin .mul (.const s) (.var nm) => if nm == "k" then some (s % 0x100000000) else none
  | .bin .shl (.var nm) (.const s) => if nm == "k" then some ((1 <<< (s &&& 31)) % 0x100000000) else none
  | .bin .add a b =>
      if !a.hasK then b.affineKStride?
      else if !b.hasK then a.affineKStride?
      else match a.affineKStride?, b.affineKStride? with
           | some sa, some sb => some ((sa + sb) % 0x100000000)
           | _, _ => none
  | .shfl _ src _ _ => src.affineKStride?
  | _ => none

/-- Detect pure affine dependence on outer loop IV `k2` (`base(l) + k2 * stride`, returning `some stride`). -/
def SymPtxExpr.affineK2Stride? : SymPtxExpr → Option Nat
  | .k2 => some 1
  | .bin .mul .k2 (.const s) => some (s % 0x100000000)
  | .bin .mul (.const s) .k2 => some (s % 0x100000000)
  | .bin .shl .k2 (.const s) => some ((1 <<< (s &&& 31)) % 0x100000000)
  | .bin .add a b =>
      if !a.hasK2 then b.affineK2Stride?
      else if !b.hasK2 then a.affineK2Stride?
      else match a.affineK2Stride?, b.affineK2Stride? with
           | some sa, some sb => some ((sa + sb) % 0x100000000)
           | _, _ => none
  | .shfl _ src _ _ => src.affineK2Stride?
  | _ => none

/-- Detect pure affine dependence on loop IV at `slot`
    (`0` = `.var "k"`, `1` = `.k2`, `s ≥ 2` = `.iv s`). -/
def SymPtxExpr.affineIvStride? (slot : Nat) : SymPtxExpr → Option Nat
  | .var nm => if slot == 0 && nm == "k" then some 1 else none
  | .k2 => if slot == 1 then some 1 else none
  | .iv s => if slot == s then some 1 else none
  | .bin .mul a (.const s) =>
      (a.affineIvStride? slot).map fun st => (st * s) % 0x100000000
  | .bin .mul (.const s) a =>
      (a.affineIvStride? slot).map fun st => (s * st) % 0x100000000
  | .bin .shl a (.const s) =>
      (a.affineIvStride? slot).map fun st => (st * (1 <<< (s &&& 31))) % 0x100000000
  | .bin .add a b =>
      if !a.hasIvSlot slot then b.affineIvStride? slot
      else if !b.hasIvSlot slot then a.affineIvStride? slot
      else match a.affineIvStride? slot, b.affineIvStride? slot with
           | some sa, some sb => some ((sa + sb) % 0x100000000)
           | _, _ => none
  | .bin .sub a b =>
      if !b.hasIvSlot slot then a.affineIvStride? slot
      else if !a.hasIvSlot slot then
        (b.affineIvStride? slot).map fun sb => (0x100000000 - (sb % 0x100000000)) % 0x100000000
      else match a.affineIvStride? slot, b.affineIvStride? slot with
           | some sa, some sb =>
               some ((sa + (0x100000000 - (sb % 0x100000000))) % 0x100000000)
           | _, _ => none
  | .shfl _ src _ _ => src.affineIvStride? slot
  | _ => none

/-- Detect pure affine dependence on ring-buffer `stage` (`(stage % N) * stride`, returning `some (N, stride)`). -/
def SymPtxExpr.affineStageStride? : SymPtxExpr → Option (Nat × Nat)
  | .stage m => if m > 0 then some (m, 1) else none
  | .bin .mul (.stage m) (.const s) => if m > 0 then some (m, s % 0x100000000) else none
  | .bin .mul (.const s) (.stage m) => if m > 0 then some (m, s % 0x100000000) else none
  | .bin .shl (.stage m) (.const s) => if m > 0 then some (m, (1 <<< (s &&& 31)) % 0x100000000) else none
  | .bin .add a b =>
      if !a.hasStage then b.affineStageStride?
      else if !b.hasStage then a.affineStageStride?
      else match a.affineStageStride?, b.affineStageStride? with
           | some (ma, sa), some (mb, sb) =>
               if ma == mb then some (ma, (sa + sb) % 0x100000000) else none
           | _, _ => none
  | .shfl _ src _ _ => src.affineStageStride?
  | _ => none

def replaceKModWithStage (useK2 : Bool) : SymPtxExpr → SymPtxExpr
  | .bin .rem x (.const m) =>
      let isTarget := if useK2 then x == .k2 else x == .var "k"
      if isTarget && (m == 2 || m == 3 || m == 4 || m == 8) then .stage m
      else .bin .rem (replaceKModWithStage useK2 x) (.const m)
  | .bin .band x (.const m) =>
      let isTarget := if useK2 then x == .k2 else x == .var "k"
      if isTarget && (m == 1 || m == 3 || m == 7) then .stage (m + 1)
      else .bin .band (replaceKModWithStage useK2 x) (.const m)
  | .bin .band (.const m) x =>
      let isTarget := if useK2 then x == .k2 else x == .var "k"
      if isTarget && (m == 1 || m == 3 || m == 7) then .stage (m + 1)
      else .bin .band (.const m) (replaceKModWithStage useK2 x)
  | .bin op a b => .bin op (replaceKModWithStage useK2 a) (replaceKModWithStage useK2 b)
  | .lop3 a b c imm =>
      .lop3 (replaceKModWithStage useK2 a) (replaceKModWithStage useK2 b) (replaceKModWithStage useK2 c) imm
  | .bfe a p l =>
      .bfe (replaceKModWithStage useK2 a) (replaceKModWithStage useK2 p) (replaceKModWithStage useK2 l)
  | .bfi f a p l =>
      .bfi (replaceKModWithStage useK2 f) (replaceKModWithStage useK2 a)
        (replaceKModWithStage useK2 p) (replaceKModWithStage useK2 l)
  | .unOp op a => .unOp op (replaceKModWithStage useK2 a)
  | .prmt a b sel =>
      .prmt (replaceKModWithStage useK2 a) (replaceKModWithStage useK2 b) (replaceKModWithStage useK2 sel)
  | .shfl mode src off clamp =>
      .shfl mode (replaceKModWithStage useK2 src) off clamp
  | e => e

/-- Promote a ring-buffer IV (`k % N` or `k & (N - 1)`) to `.stage N` when the IV is used
    exclusively as a ring-buffer stage index (preserving exact correlation when also used linearly). -/
def normalizeRingStage (e : SymPtxExpr) : SymPtxExpr :=
  if e.hasStage then e
  else
    let e1 := replaceKModWithStage false e
    if e.hasK && !e1.hasK && e1.hasStage then e1
    else
      let e2 := replaceKModWithStage true e
      if e.hasK2 && !e2.hasK2 && e2.hasStage then e2
      else e

def simplifyBin (op : PtxBinOp) (a b : SymPtxExpr) : SymPtxExpr :=
  match a, b with
  | .const va, .const vb => .const (evalPtxBinOp op (UInt32.ofNat va) (UInt32.ofNat vb)).toNat
  | _, _ =>
      match op, a, b with
      | .add, x, .const 0 => x
      | .add, .const 0, y => y
      | .sub, x, .const 0 => x
      | .mul, _, .const 0 => .const 0
      | .mul, .const 0, _ => .const 0
      | .mul, x, .const 1 => x
      | .mul, .const 1, y => y
      | .shl, x, .const 0 => x
      | .shr, x, .const 0 => x
      | .bor, x, .const 0 => x
      | .bor, .const 0, y => y
      | .bxor, x, .const 0 => x
      | .bxor, .const 0, y => y
      | .band, _, .const 0 => .const 0
      | .band, .const 0, _ => .const 0
      | _, _, _ => .bin op a b

private theorem u32_ofNat_toNat_eq (n : Nat) (h : n < 2 ^ 32) :
    (UInt32.ofNat n).toNat = n := by
  rw [UInt32.toNat_ofNat']
  exact Nat.mod_eq_of_lt h

private theorem u32_ofNat_mod (n : Nat) :
    UInt32.ofNat (n % 0x100000000) = UInt32.ofNat n := by
  apply UInt32.eq_of_toBitVec_eq
  apply BitVec.eq_of_toNat_eq
  simp [UInt32.toNat_ofNat']

/-- **Soundness of the PTX Algebraic Simplifier (`simplifyBin_sound`):**
    Every constant-folding and identity rewrite in `simplifyBin` preserves exact 32-bit
    `UInt32` evaluation semantics for all lanes `lane` and loop/stage values. -/
theorem simplifyBin_sound (op : PtxBinOp) (a b : SymPtxExpr) (lane kVal : Nat)
    (k2Val : Nat := 0) (stageVal : Nat := 0) :
    (simplifyBin op a b).eval lane kVal k2Val stageVal =
      (SymPtxExpr.bin op a b).eval lane kVal k2Val stageVal := by
  have ha : (UInt32.ofNat (a.eval lane kVal k2Val stageVal)).toNat = a.eval lane kVal k2Val stageVal :=
    u32_ofNat_toNat_eq _ (a.eval_lt lane kVal k2Val stageVal)
  have hb : (UInt32.ofNat (b.eval lane kVal k2Val stageVal)).toNat = b.eval lane kVal k2Val stageVal :=
    u32_ofNat_toNat_eq _ (b.eval_lt lane kVal k2Val stageVal)
  unfold simplifyBin
  split
  · simp only [SymPtxExpr.eval, u32_ofNat_mod]
    exact Nat.mod_eq_of_lt (UInt32.toNat_lt _)
  · split
    all_goals simp [SymPtxExpr.eval, evalPtxBinOp, ha, hb]


end TileCert.Isa
