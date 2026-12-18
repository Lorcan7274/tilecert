/-
  TileCert/Isa/Sass/Semantics.lean — Verified `LOP3.LUT` semantics and
  32-bit Known-Bits Abstract Domain (`UR0..UR63`) soundness theorems.
-/
import TileCert.Isa.Common

namespace TileCert.Isa

/-! ### 1. Verified `LOP3.LUT` Semantics (`BitVec 32`) -/

/-- Exact 3-input NVIDIA `LOP3.LUT` bitwise truth-table evaluator on `BitVec 32`.
    Matches PTX `lop3.b32` and SASS `LOP3.LUT`:
    `Ta = 0xF0` (bits 4..7), `Tb = 0xCC` (bits 2,3,6,7), `Tc = 0xAA` (bits 1,3,5,7). -/
def evalLop3Bv (a b c : BitVec 32) (lut : UInt8) : BitVec 32 :=
  let m (bit : Nat) : BitVec 32 :=
    if (lut.toNat >>> bit) &&& 1 == 1 then ~~~(0#32) else 0#32
  (m 0 &&& (~~~a &&& ~~~b &&& ~~~c)) |||
  (m 1 &&& (~~~a &&& ~~~b &&&    c)) |||
  (m 2 &&& (~~~a &&&    b &&& ~~~c)) |||
  (m 3 &&& (~~~a &&&    b &&&    c)) |||
  (m 4 &&& (   a &&& ~~~b &&& ~~~c)) |||
  (m 5 &&& (   a &&& ~~~b &&&    c)) |||
  (m 6 &&& (   a &&&    b &&& ~~~c)) |||
  (m 7 &&& (   a &&&    b &&&    c))

/-- Fast `UInt32` wrapper around `evalLop3Bv` for compiled SASS auditing. -/
@[inline] def evalLop3U32 (a b c : UInt32) (lut : UInt8) : UInt32 :=
  UInt32.ofBitVec (evalLop3Bv a.toBitVec b.toBitVec c.toBitVec lut)

private theorem bv32_allOnes_getElem (i : Nat) (hi : i < 32) : (4294967295#32)[i] = true := by
  revert i hi; decide

theorem evalLop3Bv_and (a b c : BitVec 32) :
    evalLop3Bv a b c 0xc0 = a &&& b := by
  ext i; simp [evalLop3Bv, bv32_allOnes_getElem]; cases a[i] <;> cases b[i] <;> cases c[i] <;> rfl

theorem evalLop3Bv_or (a b c : BitVec 32) :
    evalLop3Bv a b c 0xfc = a ||| b := by
  ext i; simp [evalLop3Bv, bv32_allOnes_getElem]; cases a[i] <;> cases b[i] <;> cases c[i] <;> rfl

theorem evalLop3Bv_xor (a b c : BitVec 32) :
    evalLop3Bv a b c 0x3c = a ^^^ b := by
  ext i; simp [evalLop3Bv, bv32_allOnes_getElem]; cases a[i] <;> cases b[i] <;> cases c[i] <;> rfl

theorem evalLop3Bv_xor3 (a b c : BitVec 32) :
    evalLop3Bv a b c 0x96 = a ^^^ b ^^^ c := by
  ext i; simp [evalLop3Bv, bv32_allOnes_getElem]; cases a[i] <;> cases b[i] <;> cases c[i] <;> rfl

theorem evalLop3Bv_not_b (a b c : BitVec 32) :
    evalLop3Bv a b c 0x33 = ~~~b := by
  ext i; simp [evalLop3Bv, bv32_allOnes_getElem]; cases a[i] <;> cases b[i] <;> cases c[i] <;> rfl

theorem evalLop3Bv_xor_or (a b c : BitVec 32) :
    evalLop3Bv a b c 0x1e = a ^^^ (b ||| c) := by
  ext i; simp [evalLop3Bv, bv32_allOnes_getElem]; cases a[i] <;> cases b[i] <;> cases c[i] <;> rfl

/-! ### 1.5. Verified 32-Bit Known-Bits Abstract Domain (`UR0..UR63`) -/

/-- 32-bit known-bits abstract value for uniform SASS registers (`UR0..UR63`).
    Invariant: every concrete `x : UInt32` satisfying `kb` obeys `(x &&& kb.mask) = (kb.val &&& kb.mask)`. -/
structure KnownBits32 where
  mask : UInt32
  val  : UInt32
  deriving Repr, BEq, DecidableEq, Inhabited

def KnownBits32.top : KnownBits32 := ⟨0, 0⟩
def KnownBits32.const (c : UInt32) : KnownBits32 := ⟨0xffffffff, c⟩

def KnownBits32.Matches (kb : KnownBits32) (x : UInt32) : Prop :=
  (x &&& kb.mask) = (kb.val &&& kb.mask)

/-- Sound lattice join of two 32-bit known-bits values. -/
def kb32Join (a b : KnownBits32) : KnownBits32 :=
  let m := a.mask &&& b.mask &&& ~~~(a.val ^^^ b.val)
  ⟨m, a.val &&& m⟩

/-- Exact bitwise negation in the 32-bit known-bits domain (`!P`). -/
def kb32Not (a : KnownBits32) : KnownBits32 :=
  ⟨a.mask, (~~~a.val) &&& a.mask⟩

/-- Sound upper-bound bitmask of bits that MAY be `1` under `a : KnownBits32`. -/
def kb32MayBeTrue (a : KnownBits32) : UInt32 :=
  (~~~a.mask) ||| (a.mask &&& a.val)

/-- Sound upper-bound bitmask of bits that MAY be `0` under `a : KnownBits32`. -/
def kb32MayBeFalse (a : KnownBits32) : UInt32 :=
  (~~~a.mask) ||| (a.mask &&& ~~~a.val)

/-- Exact O(1) bit-parallel 3-input `ULOP3.LUT` known-bits transfer function.
    Handles all 256 truth tables (AND, OR, XOR, bitfield mask/insert) without loops. -/
def evalLop3Kb32 (a b c : KnownBits32) (lut : UInt8) : KnownBits32 :=
  let a0 := ~~~(a.mask &&& a.val)
  let a1 := ~~~(a.mask &&& ~~~a.val)
  let b0 := ~~~(b.mask &&& b.val)
  let b1 := ~~~(b.mask &&& ~~~b.val)
  let c0 := ~~~(c.mask &&& c.val)
  let c1 := ~~~(c.mask &&& ~~~c.val)
  let t0 := a0 &&& b0 &&& c0
  let t1 := a0 &&& b0 &&& c1
  let t2 := a0 &&& b1 &&& c0
  let t3 := a0 &&& b1 &&& c1
  let t4 := a1 &&& b0 &&& c0
  let t5 := a1 &&& b0 &&& c1
  let t6 := a1 &&& b1 &&& c0
  let t7 := a1 &&& b1 &&& c1
  let b0v := (lut.toNat >>> 0) &&& 1 == 1
  let b1v := (lut.toNat >>> 1) &&& 1 == 1
  let b2v := (lut.toNat >>> 2) &&& 1 == 1
  let b3v := (lut.toNat >>> 3) &&& 1 == 1
  let b4v := (lut.toNat >>> 4) &&& 1 == 1
  let b5v := (lut.toNat >>> 5) &&& 1 == 1
  let b6v := (lut.toNat >>> 6) &&& 1 == 1
  let b7v := (lut.toNat >>> 7) &&& 1 == 1
  let can0 :=
    (if b0v then 0 else t0) ||| (if b1v then 0 else t1) |||
    (if b2v then 0 else t2) ||| (if b3v then 0 else t3) |||
    (if b4v then 0 else t4) ||| (if b5v then 0 else t5) |||
    (if b6v then 0 else t6) ||| (if b7v then 0 else t7)
  let can1 :=
    (if b0v then t0 else 0) ||| (if b1v then t1 else 0) |||
    (if b2v then t2 else 0) ||| (if b3v then t3 else 0) |||
    (if b4v then t4 else 0) ||| (if b5v then t5 else 0) |||
    (if b6v then t6 else 0) ||| (if b7v then t7 else 0)
  let m := ~~~can1 ||| ~~~can0
  ⟨m, ~~~can0 &&& m⟩

/-- Sound left-shift known-bits transfer (`sh < 32`). -/
def kb32Shl (a : KnownBits32) (sh : Nat) : KnownBits32 :=
  if sh ≥ 32 then KnownBits32.const 0
  else if sh == 0 then a
  else
    let s := UInt32.ofNat sh
    let lowOnes : UInt32 := ((1 : UInt32) <<< s) - 1
    let m := (a.mask <<< s) ||| lowOnes
    ⟨m, (a.val <<< s) &&& m⟩

/-- Sound logical right-shift known-bits transfer (`sh < 32`). -/
def kb32Shr (a : KnownBits32) (sh : Nat) : KnownBits32 :=
  if sh ≥ 32 then KnownBits32.const 0
  else if sh == 0 then a
  else
    let s := UInt32.ofNat sh
    let hiOnes : UInt32 := ~~~(((1 : UInt32) <<< UInt32.ofNat (32 - sh)) - 1)
    let m := (a.mask >>> s) ||| hiOnes
    ⟨m, (a.val >>> s) &&& m⟩

/-- Sound addition known-bits transfer preserving the contiguous low known-bit prefix
    (e.g. proves 16B alignment or misalignment across `UIADD3 UR4, UR_dyn, 0x1000, URZ`). -/
def kb32Add (a b : KnownBits32) : KnownBits32 :=
  let both := a.mask &&& b.mask
  let inv := ~~~both
  let prefMask : UInt32 := (inv &&& (0 - inv)) - 1
  ⟨prefMask, (a.val + b.val) &&& prefMask⟩

/-- Maximum concrete `Nat` value matching `a : KnownBits32`. -/
def kb32MaxNat (a : KnownBits32) : Nat :=
  ((a.val &&& a.mask) ||| ~~~a.mask).toNat

/-- Minimum concrete `Nat` value matching `a : KnownBits32`. -/
def kb32MinNat (a : KnownBits32) : Nat :=
  (a.val &&& a.mask).toNat

/-- Sound high-32-bit known-bits transfer for 64-bit 3-input uniform addition
    `UIADD3.64 (loA, hiA) + (loB, hiB) + (loC, hiC)`:
    proves carry = 0 whenever `max(loA) + max(loB) + max(loC) < 2^32`,
    carry = 1 whenever `2^32 ≤ min ≤ max < 2 * 2^32`, and soundly joins
    all feasible carries `{0, 1}` or `{0, 1, 2}` otherwise. -/
def kb32Add64Hi (loA loB loC hiA hiB hiC : KnownBits32) : KnownBits32 :=
  let baseHi := kb32Add (kb32Add hiA hiB) hiC
  let minLo := kb32MinNat loA + kb32MinNat loB + kb32MinNat loC
  let maxLo := kb32MaxNat loA + kb32MaxNat loB + kb32MaxNat loC
  let p32 : Nat := 4294967296
  if maxLo < p32 then
    baseHi
  else if p32 ≤ minLo && maxLo < 2 * p32 then
    kb32Add baseHi (KnownBits32.const 1)
  else if maxLo < 2 * p32 then
    kb32Join baseHi (kb32Add baseHi (KnownBits32.const 1))
  else
    kb32Join (kb32Join baseHi (kb32Add baseHi (KnownBits32.const 1)))
             (kb32Add baseHi (KnownBits32.const 2))

/-- **Soundness of `kb32Join` (left):** -/
theorem kb32Join_sound_left (a b : KnownBits32) (x : UInt32) (hx : a.Matches x) :
    (kb32Join a b).Matches x := by
  unfold KnownBits32.Matches kb32Join at *
  have hx' := congrArg UInt32.toBitVec hx
  apply UInt32.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hxi := congrArg (fun bv : BitVec 32 => bv.getLsbD i) hx'
  simp only [UInt32.toBitVec_and, UInt32.toBitVec_not, UInt32.toBitVec_xor,
    BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_xor, hi, decide_true, Bool.true_and] at hxi ⊢
  cases hx0 : x.toBitVec.getLsbD i <;>
  cases ham : a.mask.toBitVec.getLsbD i <;> cases hbm : b.mask.toBitVec.getLsbD i <;>
  cases hav : a.val.toBitVec.getLsbD i <;> cases hbv : b.val.toBitVec.getLsbD i <;>
  simp_all

/-- **Soundness of `kb32Join` (right):** -/
theorem kb32Join_sound_right (a b : KnownBits32) (x : UInt32) (hx : b.Matches x) :
    (kb32Join a b).Matches x := by
  unfold KnownBits32.Matches kb32Join at *
  have hx' := congrArg UInt32.toBitVec hx
  apply UInt32.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hxi := congrArg (fun bv : BitVec 32 => bv.getLsbD i) hx'
  simp only [UInt32.toBitVec_and, UInt32.toBitVec_not, UInt32.toBitVec_xor,
    BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_xor, hi, decide_true, Bool.true_and] at hxi ⊢
  cases hx0 : x.toBitVec.getLsbD i <;>
  cases ham : a.mask.toBitVec.getLsbD i <;> cases hbm : b.mask.toBitVec.getLsbD i <;>
  cases hav : a.val.toBitVec.getLsbD i <;> cases hbv : b.val.toBitVec.getLsbD i <;>
  simp_all

private theorem kb_bit_of_can0 (can0 can1 : Bool) (h : can0 = true) :
    (false && (!can1 || !can0)) = ((!can0 && (!can1 || !can0)) && (!can1 || !can0)) := by
  subst h; rfl

private theorem kb_bit_of_can1 (can0 can1 : Bool) (h : can1 = true) :
    (true && (!can1 || !can0)) = ((!can0 && (!can1 || !can0)) && (!can1 || !can0)) := by
  subst h; cases can0 <;> rfl

private theorem lop3_bit_kb_sound
    (am av bm bv cm cv x y z b0 b1 b2 b3 b4 b5 b6 b7 : Bool)
    (hx : (x && am) = (av && am))
    (hy : (y && bm) = (bv && bm))
    (hz : (z && cm) = (cv && cm)) :
    let a0 := !(am && av); let a1 := !(am && !av)
    let b0' := !(bm && bv); let b1' := !(bm && !bv)
    let c0 := !(cm && cv); let c1 := !(cm && !cv)
    let t0 := a0 && b0' && c0; let t1 := a0 && b0' && c1
    let t2 := a0 && b1' && c0; let t3 := a0 && b1' && c1
    let t4 := a1 && b0' && c0; let t5 := a1 && b0' && c1
    let t6 := a1 && b1' && c0; let t7 := a1 && b1' && c1
    let can0 := (if b0 then false else t0) || (if b1 then false else t1) ||
                (if b2 then false else t2) || (if b3 then false else t3) ||
                (if b4 then false else t4) || (if b5 then false else t5) ||
                (if b6 then false else t6) || (if b7 then false else t7)
    let can1 := (if b0 then t0 else false) || (if b1 then t1 else false) ||
                (if b2 then t2 else false) || (if b3 then t3 else false) ||
                (if b4 then t4 else false) || (if b5 then t5 else false) ||
                (if b6 then t6 else false) || (if b7 then t7 else false)
    let out := (b0 && (!x && !y && !z)) || (b1 && (!x && !y && z)) ||
               (b2 && (!x && y && !z))  || (b3 && (!x && y && z))  ||
               (b4 && (x && !y && !z))  || (b5 && (x && !y && z))  ||
               (b6 && (x && y && !z))   || (b7 && (x && y && z))
    let m := !can1 || !can0
    (out && m) = ((!can0 && m) && m) := by
  dsimp only
  have h0a : x = false → (!(am && av)) = true := by intro h; subst h; cases am <;> cases av <;> simp_all
  have h1a : x = true  → (!(am && !av)) = true := by intro h; subst h; cases am <;> cases av <;> simp_all
  have h0b : y = false → (!(bm && bv)) = true := by intro h; subst h; cases bm <;> cases bv <;> simp_all
  have h1b : y = true  → (!(bm && !bv)) = true := by intro h; subst h; cases bm <;> cases bv <;> simp_all
  have h0c : z = false → (!(cm && cv)) = true := by intro h; subst h; cases cm <;> cases cv <;> simp_all
  have h1c : z = true  → (!(cm && !cv)) = true := by intro h; subst h; cases cm <;> cases cv <;> simp_all
  cases x <;> cases y <;> cases z
  · have ha := h0a rfl; have hb := h0b rfl; have hc := h0c rfl
    have hout : (b0 && (!false && !false && !false) || b1 && (!false && !false && false) ||
      b2 && (!false && false && !false) || b3 && (!false && false && false) ||
      b4 && (false && !false && !false) || b5 && (false && !false && false) ||
      b6 && (false && false && !false) || b7 && (false && false && false)) = b0 := by simp
    rw [hout]; cases b0
    · refine kb_bit_of_can0 _ _ ?_; simp [ha, hb, hc]
    · refine kb_bit_of_can1 _ _ ?_; simp [ha, hb, hc]
  · have ha := h0a rfl; have hb := h0b rfl; have hc := h1c rfl
    have hout : (b0 && (!false && !false && !true) || b1 && (!false && !false && true) ||
      b2 && (!false && false && !true) || b3 && (!false && false && true) ||
      b4 && (false && !false && !true) || b5 && (false && !false && true) ||
      b6 && (false && false && !true) || b7 && (false && false && true)) = b1 := by simp
    rw [hout]; cases b1
    · refine kb_bit_of_can0 _ _ ?_; simp [ha, hb, hc]
    · refine kb_bit_of_can1 _ _ ?_; simp [ha, hb, hc]
  · have ha := h0a rfl; have hb := h1b rfl; have hc := h0c rfl
    have hout : (b0 && (!false && !true && !false) || b1 && (!false && !true && false) ||
      b2 && (!false && true && !false) || b3 && (!false && true && false) ||
      b4 && (false && !true && !false) || b5 && (false && !true && false) ||
      b6 && (false && true && !false) || b7 && (false && true && false)) = b2 := by simp
    rw [hout]; cases b2
    · refine kb_bit_of_can0 _ _ ?_; simp [ha, hb, hc]
    · refine kb_bit_of_can1 _ _ ?_; simp [ha, hb, hc]
  · have ha := h0a rfl; have hb := h1b rfl; have hc := h1c rfl
    have hout : (b0 && (!false && !true && !true) || b1 && (!false && !true && true) ||
      b2 && (!false && true && !true) || b3 && (!false && true && true) ||
      b4 && (false && !true && !true) || b5 && (false && !true && true) ||
      b6 && (false && true && !true) || b7 && (false && true && true)) = b3 := by simp
    rw [hout]; cases b3
    · refine kb_bit_of_can0 _ _ ?_; simp [ha, hb, hc]
    · refine kb_bit_of_can1 _ _ ?_; simp [ha, hb, hc]
  · have ha := h1a rfl; have hb := h0b rfl; have hc := h0c rfl
    have hout : (b0 && (!true && !false && !false) || b1 && (!true && !false && false) ||
      b2 && (!true && false && !false) || b3 && (!true && false && false) ||
      b4 && (true && !false && !false) || b5 && (true && !false && false) ||
      b6 && (true && false && !false) || b7 && (true && false && false)) = b4 := by simp
    rw [hout]; cases b4
    · refine kb_bit_of_can0 _ _ ?_; simp [ha, hb, hc]
    · refine kb_bit_of_can1 _ _ ?_; simp [ha, hb, hc]
  · have ha := h1a rfl; have hb := h0b rfl; have hc := h1c rfl
    have hout : (b0 && (!true && !false && !true) || b1 && (!true && !false && true) ||
      b2 && (!true && false && !true) || b3 && (!true && false && true) ||
      b4 && (true && !false && !true) || b5 && (true && !false && true) ||
      b6 && (true && false && !true) || b7 && (true && false && true)) = b5 := by simp
    rw [hout]; cases b5
    · refine kb_bit_of_can0 _ _ ?_; simp [ha, hb, hc]
    · refine kb_bit_of_can1 _ _ ?_; simp [ha, hb, hc]
  · have ha := h1a rfl; have hb := h1b rfl; have hc := h0c rfl
    have hout : (b0 && (!true && !true && !false) || b1 && (!true && !true && false) ||
      b2 && (!true && true && !false) || b3 && (!true && true && false) ||
      b4 && (true && !true && !false) || b5 && (true && !true && false) ||
      b6 && (true && true && !false) || b7 && (true && true && false)) = b6 := by simp
    rw [hout]; cases b6
    · refine kb_bit_of_can0 _ _ ?_; simp [ha, hb, hc]
    · refine kb_bit_of_can1 _ _ ?_; simp [ha, hb, hc]
  · have ha := h1a rfl; have hb := h1b rfl; have hc := h1c rfl
    have hout : (b0 && (!true && !true && !true) || b1 && (!true && !true && true) ||
      b2 && (!true && true && !true) || b3 && (!true && true && true) ||
      b4 && (true && !true && !true) || b5 && (true && !true && true) ||
      b6 && (true && true && !true) || b7 && (true && true && true)) = b7 := by simp
    rw [hout]; cases b7
    · refine kb_bit_of_can0 _ _ ?_; simp [ha, hb, hc]
    · refine kb_bit_of_can1 _ _ ?_; simp [ha, hb, hc]

private theorem ite_u32_getElem (b : Bool) (u v : UInt32) (i : Nat) (hi : i < 32) :
    (if b then u else v).toBitVec[i] = if b then u.toBitVec[i] else v.toBitVec[i] := by
  cases b <;> rfl

private theorem ite_bv32_mask_getElem (b : Bool) (i : Nat) (hi : i < 32) :
    (if b then ~~~(0#32) else 0#32)[i] = b := by
  cases b <;> simp [bv32_allOnes_getElem i hi]

/-- **Soundness of `evalLop3Kb32`:** for all 256 `ULOP3.LUT` truth tables and all concrete words
    matching `(a, b, c)`, `evalLop3U32 x y z lut` satisfies `evalLop3Kb32 a b c lut`. -/
theorem evalLop3Kb32_sound (a b c : KnownBits32) (x y z : UInt32) (lut : UInt8)
    (hx : a.Matches x) (hy : b.Matches y) (hz : c.Matches z) :
    (evalLop3Kb32 a b c lut).Matches (evalLop3U32 x y z lut) := by
  unfold KnownBits32.Matches evalLop3Kb32 evalLop3U32 evalLop3Bv at *
  apply UInt32.eq_of_toBitVec_eq
  apply BitVec.eq_of_getElem_eq
  intro i hi
  have hx' := congrArg (fun u : UInt32 => u.toBitVec[i]) hx
  have hy' := congrArg (fun u : UInt32 => u.toBitVec[i]) hy
  have hz' := congrArg (fun u : UInt32 => u.toBitVec[i]) hz
  simp only [UInt32.toBitVec_and, BitVec.getElem_and] at hx' hy' hz'
  simp only [UInt32.toBitVec_and, UInt32.toBitVec_or, UInt32.toBitVec_not,
    BitVec.getElem_and, BitVec.getElem_or, BitVec.getElem_not,
    ite_u32_getElem _ _ _ i hi, ite_bv32_mask_getElem _ i hi,
    UInt32.toBitVec_zero, BitVec.getElem_zero]
  exact lop3_bit_kb_sound
    a.mask.toBitVec[i] a.val.toBitVec[i]
    b.mask.toBitVec[i] b.val.toBitVec[i]
    c.mask.toBitVec[i] c.val.toBitVec[i]
    x.toBitVec[i] y.toBitVec[i] z.toBitVec[i]
    ((lut.toNat >>> 0) &&& 1 == 1) ((lut.toNat >>> 1) &&& 1 == 1)
    ((lut.toNat >>> 2) &&& 1 == 1) ((lut.toNat >>> 3) &&& 1 == 1)
    ((lut.toNat >>> 4) &&& 1 == 1) ((lut.toNat >>> 5) &&& 1 == 1)
    ((lut.toNat >>> 6) &&& 1 == 1) ((lut.toNat >>> 7) &&& 1 == 1)
    hx' hy' hz'


end TileCert.Isa
