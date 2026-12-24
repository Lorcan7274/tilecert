/-
  TileCert/Isa/Ptx/Semantics.lean — Typed NVPTX ISA AST, exact 32-lane warp
  operational semantics, and mechanized soundness theorems.
-/
import Std.Data.HashMap
import TileCert.Hardware.BankModel
import TileCert.Hardware.TmemModel
import TileCert.Isa.Common

namespace TileCert.Isa

open TileCert.Hardware

/-! ### 1. Typed NVPTX ISA AST & Exact 32-Lane Operational Semantics -/

inductive PtxBinOp where
  | add | sub | mul | div | rem | shl | shr | band | bor | bxor
  | minU | minS | maxU | maxS | mulHiU | mulHiS
  | ashr | ashr16 | shr16 | shl16 | mulWideS16 | mulWideU16
  deriving Repr, BEq, DecidableEq

inductive PtxUnOp where
  | brev | clz | popc | bnot | neg | absS
  | sext8 | sext16 | zext8 | zext16
  deriving Repr, BEq, DecidableEq

inductive PtxShflMode where
  | bfly | up | down | idx
  deriving Repr, BEq, DecidableEq

inductive PtxCmpOp where
  | eq | ne | lt | le | gt | ge
  deriving Repr, BEq, DecidableEq

inductive PtxPredBinOp where
  | band | bor | bxor
  deriving Repr, BEq, DecidableEq

inductive PtxOperand where
  | reg (name : String)
  | lit (val : UInt32)
  | laneId
  | tidX
  | zero
  | unknown
  deriving Repr, BEq, DecidableEq

inductive PtxPredGuard where
  | none
  | pos (preg : String)
  | neg (preg : String)
  deriving Repr, BEq, DecidableEq

inductive PtxInstr where
  | label (name : String)
  | mov (dst : String) (src : PtxOperand)
  | binOp (op : PtxBinOp) (dst : String) (a b : PtxOperand)
  | mad (dst : String) (a b c : PtxOperand)
  | lop3 (dst : String) (a b c : PtxOperand) (imm : Nat)
  | electSync (dstPred : String)
  | movPred (dst : String) (src : String)
  | notPred (dst : String) (src : String)
  | predBinOp (op : PtxPredBinOp) (dst a b : String)
  | setp (op : PtxCmpOp) (signed : Bool) (dst : String) (dstNeg? : Option String) (a b : PtxOperand)
  | smemMem (opcode : String) (width : AccessWidth) (kind : AccessKind)
            (guard : PtxPredGuard) (addr : PtxOperand) (offset : Int)
  | invalidate (dst : String)
  | nop
  deriving Repr, BEq, Inhabited

abbrev LaneVec32 := Fin 32 → UInt32

def laneVec32Const (v : UInt32) : LaneVec32 := fun _ => v
def laneVec32Id : LaneVec32 := fun l => UInt32.ofNat l.val

structure PtxWarpState where
  regs  : String → Option LaneVec32
  preds : String → Option Nat
  warpX : UInt32 := 0

def PtxWarpState.init (warpX : UInt32 := 0) : PtxWarpState := {
  regs  := fun _ => none
  preds := fun _ => none
  warpX := warpX
}

@[inline] def PtxWarpState.setReg (st : PtxWarpState) (r : String) (v : Option LaneVec32) : PtxWarpState :=
  { st with regs := fun k => if k == r then v else st.regs k }

@[inline] def PtxWarpState.setPred (st : PtxWarpState) (p : String) (m : Option Nat) : PtxWarpState :=
  { st with preds := fun k => if k == p then m else st.preds k }

@[inline] def PtxWarpState.evalOperand (st : PtxWarpState) : PtxOperand → Option LaneVec32
  | .reg r   => st.regs r
  | .lit v   => some (laneVec32Const v)
  | .laneId  => some laneVec32Id
  | .tidX    => some (fun l => UInt32.ofNat l.val + st.warpX * 32)
  | .zero    => some (laneVec32Const 0)
  | .unknown => none

@[inline] def toSigned16 (x : UInt32) : Int :=
  let lo := x.toNat &&& 0xFFFF
  if lo ≥ 0x8000 then Int.ofNat lo - 0x10000 else Int.ofNat lo

@[inline] def evalPtxBinOp (op : PtxBinOp) (a b : UInt32) : UInt32 :=
  match op with
  | .add    => a + b
  | .sub    => a - b
  | .mul    => a * b
  | .div    => if b == 0 then 0 else a / b
  | .rem    => if b == 0 then 0 else a % b
  | .shl    => if b.toNat ≥ 32 then 0 else a <<< b
  | .shr    => if b.toNat ≥ 32 then 0 else a >>> b
  | .band   => a &&& b
  | .bor    => a ||| b
  | .bxor   => a ^^^ b
  | .minU   => if a ≤ b then a else b
  | .minS   => if toSigned32 a ≤ toSigned32 b then a else b
  | .maxU   => if a ≥ b then a else b
  | .maxS   => if toSigned32 a ≥ toSigned32 b then a else b
  | .mulHiU => UInt32.ofNat ((a.toNat * b.toNat) >>> 32)
  | .mulHiS =>
      let prod : Int := toSigned32 a * toSigned32 b
      let p64 : Nat :=
        if prod < 0 then (prod + (0x10000000000000000 : Int)).toNat
        else prod.toNat
      UInt32.ofNat (p64 >>> 32)
  | .ashr =>
      let sh := b.toNat
      if sh ≥ 32 then
        if a.toNat ≥ 0x80000000 then UInt32.ofNat 0xFFFFFFFF else 0
      else if a.toNat ≥ 0x80000000 then
        let mask := if sh == 0 then 0 else (0xFFFFFFFF <<< (32 - sh)) &&& 0xFFFFFFFF
        UInt32.ofNat ((a.toNat >>> sh) ||| mask)
      else
        UInt32.ofNat (a.toNat >>> sh)
  | .ashr16 =>
      let lo := a.toNat &&& 0xFFFF
      let sh := b.toNat
      let res16 :=
        if sh ≥ 16 then
          if lo ≥ 0x8000 then 0xFFFF else 0
        else if lo ≥ 0x8000 then
          let mask := if sh == 0 then 0 else (0xFFFF <<< (16 - sh)) &&& 0xFFFF
          ((lo >>> sh) ||| mask) &&& 0xFFFF
        else
          (lo >>> sh) &&& 0xFFFF
      UInt32.ofNat res16
  | .shr16 =>
      let lo := a.toNat &&& 0xFFFF
      let sh := b.toNat
      UInt32.ofNat (if sh ≥ 16 then 0 else lo >>> sh)
  | .shl16 =>
      let lo := a.toNat &&& 0xFFFF
      let sh := b.toNat
      UInt32.ofNat (if sh ≥ 16 then 0 else (lo <<< sh) &&& 0xFFFF)
  | .mulWideS16 =>
      let prod : Int := toSigned16 a * toSigned16 b
      let u32 : Nat :=
        if prod < 0 then (prod + (0x100000000 : Int)).toNat
        else prod.toNat
      UInt32.ofNat (u32 &&& 0xFFFFFFFF)
  | .mulWideU16 =>
      UInt32.ofNat ((a.toNat &&& 0xFFFF) * (b.toNat &&& 0xFFFF))

@[inline] def evalPtxUnOp (op : PtxUnOp) (x : UInt32) : UInt32 :=
  match op with
  | .brev =>
      let xn := x.toNat
      let res := (List.range 32).foldl (fun acc bit =>
        if xn.testBit bit then acc ||| (1 <<< (31 - bit)) else acc) 0
      UInt32.ofNat res
  | .clz =>
      let xn := x.toNat
      let hi := (List.range 32).foldl (fun acc bit =>
        if xn.testBit bit then some bit else acc) (none : Option Nat)
      match hi with
      | some b => UInt32.ofNat (31 - b)
      | none   => UInt32.ofNat 32
  | .popc =>
      let xn := x.toNat
      let res := (List.range 32).foldl (fun acc bit =>
        if xn.testBit bit then acc + 1 else acc) 0
      UInt32.ofNat res
  | .bnot   => x ^^^ 0xFFFFFFFF
  | .neg    => 0 - x
  | .absS   => if x.toNat ≥ 0x80000000 then 0 - x else x
  | .sext8  =>
      let b := x.toNat &&& 0xFF
      UInt32.ofNat (if b ≥ 0x80 then b ||| 0xFFFFFF00 else b)
  | .sext16 =>
      let h := x.toNat &&& 0xFFFF
      UInt32.ofNat (if h ≥ 0x8000 then h ||| 0xFFFF0000 else h)
  | .zext8  => UInt32.ofNat (x.toNat &&& 0xFF)
  | .zext16 => UInt32.ofNat (x.toNat &&& 0xFFFF)

@[inline] def evalPtxPrmt (a b sel : UInt32) : UInt32 :=
  let an := a.toNat
  let bn := b.toNat
  let sn := sel.toNat
  let res := (List.range 4).foldl (fun acc i =>
    let nib := (sn >>> (4 * i)) &&& 0xF
    let srcIdx := nib &&& 7
    let srcByte :=
      if srcIdx < 4 then (an >>> (8 * srcIdx)) &&& 0xFF
      else (bn >>> (8 * (srcIdx - 4))) &&& 0xFF
    let outByte :=
      if nib ≥ 8 then (if srcByte ≥ 0x80 then 0xFF else 0x00)
      else srcByte
    acc ||| (outByte <<< (8 * i))) 0
  UInt32.ofNat res

@[inline] def evalPtxShflLane (mode : PtxShflMode) (lane : Nat) (off : Nat) (clamp : Nat) : Nat :=
  let l := lane % 32
  match mode with
  | .bfly =>
      let seg := if clamp == 0 then 31 else clamp &&& 0x1F
      let src := l ^^^ (off % 32)
      if src ≤ (l ||| seg) then src else l
  | .down =>
      let maxL := if clamp == 0 then 31 else clamp &&& 0x1F
      if l + off ≤ maxL then l + off else l
  | .up =>
      let minL := clamp &&& 0x1F
      if l ≥ minL + off then l - off else l
  | .idx =>
      let segMask := (clamp >>> 8) &&& 0x1F
      let minL := l &&& segMask
      let maxL := clamp &&& 0x1F
      let src := minL ||| (off &&& (31 ^^^ segMask))
      if src ≤ maxL then src else l

@[inline] def evalPtxLop3U32 (a b c : UInt32) (imm : Nat) : UInt32 :=
  let an := a.toNat
  let bn := b.toNat
  let cn := c.toNat
  let res := (List.range 32).foldl (fun acc bit =>
    let idx := ((if an.testBit bit then 4 else 0) +
                (if bn.testBit bit then 2 else 0) +
                (if cn.testBit bit then 1 else 0))
    if imm.testBit idx then acc ||| (1 <<< bit) else acc) 0
  UInt32.ofNat res

@[inline] def evalPtxCmpLane (op : PtxCmpOp) (signed : Bool) (a b : UInt32) : Bool :=
  if signed then
    let sa := toSigned32 a
    let sb := toSigned32 b
    match op with
    | .eq => sa == sb | .ne => sa != sb | .lt => sa < sb
    | .le => sa ≤ sb  | .gt => sa > sb  | .ge => sa ≥ sb
  else
    match op with
    | .eq => a == b | .ne => a != b | .lt => a < b
    | .le => a ≤ b  | .gt => a > b  | .ge => a ≥ b

def evalPtxCmpMask32 (op : PtxCmpOp) (signed : Bool) (a b : LaneVec32) : Nat :=
  (List.finRange 32).foldl (fun acc l =>
    if evalPtxCmpLane op signed (a l) (b l) then acc ||| (1 <<< l.val) else acc) 0

@[inline] def PtxWarpState.evalGuardMask (st : PtxWarpState) : PtxPredGuard → Nat
  | .none => fullWarpMask32
  | .pos p => (st.preds p).getD fullWarpMask32
  | .neg p =>
      match st.preds p with
      | some m => fullWarpMask32 ^^^ (m &&& fullWarpMask32)
      | none   => fullWarpMask32

/-- Single-step 32-lane operational semantics for one NVPTX instruction. -/
def stepPtxInstr (st : PtxWarpState) (ins : PtxInstr) : PtxWarpState :=
  match ins with
  | .label _ | .nop | .smemMem _ _ _ _ _ _ => st
  | .invalidate dst => st.setReg dst none
  | .mov dst src => st.setReg dst (st.evalOperand src)
  | .binOp op dst a b =>
      match st.evalOperand a, st.evalOperand b with
      | some va, some vb => st.setReg dst (some fun l => evalPtxBinOp op (va l) (vb l))
      | _, _ => st.setReg dst none
  | .mad dst a b c =>
      match st.evalOperand a, st.evalOperand b, st.evalOperand c with
      | some va, some vb, some vc => st.setReg dst (some fun l => va l * vb l + vc l)
      | _, _, _ => st.setReg dst none
  | .lop3 dst a b c imm =>
      match st.evalOperand a, st.evalOperand b, st.evalOperand c with
      | some va, some vb, some vc => st.setReg dst (some fun l => evalPtxLop3U32 (va l) (vb l) (vc l) imm)
      | _, _, _ => st.setReg dst none
  | .electSync dstPred =>
      st.setPred dstPred (some 1)
  | .movPred dst src =>
      if src == "1" || src == "true" then st.setPred dst (some fullWarpMask32)
      else if src == "0" || src == "false" then st.setPred dst (some 0)
      else st.setPred dst (st.preds src)
  | .notPred dst src =>
      match st.preds src with
      | some m => st.setPred dst (some (fullWarpMask32 ^^^ (m &&& fullWarpMask32)))
      | none   => st.setPred dst none
  | .predBinOp op dst a b =>
      match st.preds a, st.preds b with
      | some ma, some mb =>
          let res := match op with
            | .band => (ma &&& mb) &&& fullWarpMask32
            | .bor  => (ma ||| mb) &&& fullWarpMask32
            | .bxor => (ma ^^^ mb) &&& fullWarpMask32
          st.setPred dst (some res)
      | _, _ => st.setPred dst none
  | .setp op signed dst dstNeg? a b =>
      match st.evalOperand a, st.evalOperand b with
      | some va, some vb =>
          let m := evalPtxCmpMask32 op signed va vb
          let st1 := st.setPred dst (some m)
          match dstNeg? with
          | some dn => st1.setPred dn (some (fullWarpMask32 ^^^ (m &&& fullWarpMask32)))
          | none    => st1
      | _, _ =>
          let st1 := st.setPred dst none
          match dstNeg? with
          | some dn => st1.setPred dn none
          | none    => st1

/-! ### 2. Mechanized Soundness Theorems (NVPTX Semantics → `MaskedBankConflictFree` & `TmemModel`) -/

/-- Exact 32-bit wrapped byte address function for a PTX shared-memory site. -/
@[inline] def ptxSiteAddrFn (va : LaneVec32) (off : Int) : Fin 32 → Nat :=
  fun l =>
    let offU : Nat := (off % (0x100000000 : Int)).toNat
    ((va l).toNat + offU) % 0x100000000

/-- Executable site-level bank-conflict verifier backed by `checkMaskedBankConflictFree`. -/
def checkPtxSiteBcf (kind : AccessKind) (w : AccessWidth) (mask : Nat)
    (va : LaneVec32) (off : Int) : Bool :=
  checkMaskedBankConflictFree kind w mask (ptxSiteAddrFn va off)

/-- **Soundness & Completeness of `checkPtxSiteBcf`:**
    Executable verdict equals `true` iff the 32-lane warp access under `mask` provably
    satisfies `MaskedBankConflictFree`. -/
theorem checkPtxSiteBcf_eq_true_iff (kind : AccessKind) (w : AccessWidth) (mask : Nat)
    (va : LaneVec32) (off : Int) :
    checkPtxSiteBcf kind w mask va off = true ↔
      MaskedBankConflictFree kind w mask (ptxSiteAddrFn va off) :=
  checkMaskedBankConflictFree_eq_true_iff kind w mask (ptxSiteAddrFn va off)

/-- **Fast-Checker Equivalence for PTX Sites:**
    The `O(lanes × words)` runtime `fastMaskedBankStats` used by `auditPtxKernel` agrees
    bit-for-bit with `checkPtxSiteBcf` (and thus with `MaskedBankConflictFree`). -/
theorem checkPtxSiteBcf_eq_fastStats (kind : AccessKind) (w : AccessWidth) (mask : Nat)
    (va : LaneVec32) (off : Int) :
    checkPtxSiteBcf kind w mask va off =
      (fastMaskedBankStats kind w mask (ptxSiteAddrFn va off)).1 := by
  apply Bool.eq_iff_iff.mpr
  rw [checkPtxSiteBcf_eq_true_iff, fastMaskedBankStats_bcf_iff]

/-- **Single-Lane Election Theorem (`elect.sync`):**
    Any shared-memory load or store predicated on a register produced by `elect.sync`
    executes on at most one elected lane (`lane 0`, mask `1 = 1 <<< 0`) and is therefore
    provably bank-conflict-free for every access width and load/store kind. -/
theorem electSync_site_bcf (kind : AccessKind) (w : AccessWidth)
    (st : PtxWarpState) (p : String) (va : LaneVec32) (off : Int) :
    checkPtxSiteBcf kind w ((stepPtxInstr st (.electSync p)).evalGuardMask (.pos p)) va off = true := by
  have hmask : (stepPtxInstr st (.electSync p)).evalGuardMask (.pos p) = 1 <<< (⟨0, by decide⟩ : Fin 32).val := by
    simp [stepPtxInstr, PtxWarpState.setPred, PtxWarpState.evalGuardMask]
  rw [checkPtxSiteBcf_eq_true_iff, hmask]
  exact maskedBankConflictFree_single_lane kind w ⟨0, by decide⟩ (ptxSiteAddrFn va off)

/-- **Predicate Conjunction Monotonicity (`and.pred` / nested `@%p`):**
    Intersecting an active-lane mask with any predicate `pm` never activates an inactive lane. -/
theorem predAnd_lane_subset (mask pm : Nat) (l : Fin 32) :
    laneActive32 (mask &&& pm) l = true → laneActive32 mask l = true := by
  intro h
  unfold laneActive32 at h ⊢
  rw [Nat.testBit_and, Bool.and_eq_true] at h
  exact h.1

/-- **Predicate Narrowing Preserves Bank-Conflict-Freedom (When Compaction State Is Preserved):**
    Any bank-conflict-free warp access remains bank-conflict-free under any tighter predicate mask
    that does not cross into Hopper sparse-mask load compaction. -/
theorem predAnd_preserves_bcf (kind : AccessKind) (w : AccessWidth)
    (mask pm : Nat) (addr : Fin 32 → Nat)
    (hcomp : w.loadCompacts kind (mask &&& pm) = w.loadCompacts kind mask)
    (hbcf : MaskedBankConflictFree kind w mask addr) :
    MaskedBankConflictFree kind w (mask &&& pm) addr :=
  maskedBankConflictFree_mono kind w (mask &&& pm) mask addr (predAnd_lane_subset mask pm) hcomp hbcf

/-- Executable per-instruction Blackwell `tcgen05` TMEM column-bounds check. -/
def checkTmemInstrBounds (shape : TmemShape) (mult : Nat) (packing : TmemPacking)
    (colOffset allocCols : Nat) : Bool :=
  decide (colOffset + tmemColsPerInstr shape mult packing ≤ allocCols ∧
          allocCols ≤ SM100_MAX_TMEM_COLS)

/-- **Soundness & Completeness of `checkTmemInstrBounds`:**
    Directly ties the compiled PTX TMEM checker to `TileCert.Hardware.tmemOpInBounds`. -/
theorem checkTmemInstrBounds_iff (shape : TmemShape) (mult : Nat) (packing : TmemPacking)
    (colOffset allocCols : Nat) :
    checkTmemInstrBounds shape mult packing colOffset allocCols = true ↔
      tmemOpInBounds allocCols
        { shape := shape, instrMult := mult, packing := packing,
          baseCol := colOffset, colStride := 0, numIters := 1 } := by
  unfold checkTmemInstrBounds tmemOpInBounds TmemOpSpec.maxCol TmemOpSpec.colSpan
  simp

/-- **Whole-Program Soundness Spec (`AllPtxSitesBcf`):**
    Asserts that every sliced `smemMem` instruction reached during 32-lane execution of `prog`
    satisfies `MaskedBankConflictFree` under its exact predicate mask. -/
def AllPtxSitesBcf : PtxWarpState → List PtxInstr → Prop
  | _, [] => True
  | st, ins :: rest =>
      (match ins with
       | .smemMem _ w kind guard addrOp off =>
           match st.evalOperand addrOp with
           | some va => MaskedBankConflictFree kind w (st.evalGuardMask guard) (ptxSiteAddrFn va off)
           | none => True
       | _ => True) ∧
      AllPtxSitesBcf (stepPtxInstr st ins) rest

/-- Executable whole-program checker matching `AllPtxSitesBcf`. -/
def checkAllPtxSitesBcf : PtxWarpState → List PtxInstr → Bool
  | _, [] => true
  | st, ins :: rest =>
      let okHere :=
        match ins with
        | .smemMem _ w kind guard addrOp off =>
            match st.evalOperand addrOp with
            | some va => checkPtxSiteBcf kind w (st.evalGuardMask guard) va off
            | none => true
        | _ => true
      okHere && checkAllPtxSitesBcf (stepPtxInstr st ins) rest

/-- **End-to-End Whole-Program Soundness & Completeness Theorem:**
    `checkAllPtxSitesBcf st prog = true` iff EVERY sliced SMEM site in `prog` provably
    satisfies `MaskedBankConflictFree` under the exact 32-lane NVPTX operational semantics. -/
theorem checkAllPtxSitesBcf_eq_true_iff (st : PtxWarpState) (prog : List PtxInstr) :
    checkAllPtxSitesBcf st prog = true ↔ AllPtxSitesBcf st prog := by
  induction prog generalizing st with
  | nil => simp [checkAllPtxSitesBcf, AllPtxSitesBcf]
  | cons ins rest ih =>
      simp only [checkAllPtxSitesBcf, AllPtxSitesBcf, Bool.and_eq_true]
      rw [ih (stepPtxInstr st ins)]
      apply and_congr_left
      intro _
      cases ins with
      | smemMem op w kind guard addrOp off =>
          cases h : st.evalOperand addrOp with
          | none => simp [h]
          | some va =>
              simp only [h]
              exact checkPtxSiteBcf_eq_true_iff kind w (st.evalGuardMask guard) va off
      | _ => simp


end TileCert.Isa
