/-
  TileCert.Hardware.IntRangeModel
  ===============================
  Verified signed/unsigned integer interval abstract domain (`IntRange`) and
  reduced-product refinement with bitmask / known-bits bounds, designed strictly
  for GPU memory-address & index-sink safety:
  - 32-bit signed/unsigned pointer-offset overflow (`sglang#55542`)
  - Shift-amount UB (`shift < 0 ∨ shift ≥ width`, `cuvs#3180`)
  - Unguarded address-calculation division by zero (`vllm#72044`)

  Zero external dependencies (Lean 4 core `Init` + `Std` only, no Mathlib).
  All transfer and soundness theorems are kernel-checked with zero `sorry`,
  zero `native_decide`, and only standard Lean axioms.
-/

import TileCert.Hardware.BoundsModel

namespace TileCert.Hardware

/-! ### Architectural Integer Limits -/

def S32_MIN : Int := -2147483648
def S32_MAX : Int :=  2147483647
def U32_MAX : Int :=  4294967295
def S64_MIN : Int := -9223372036854775808
def S64_MAX : Int :=  9223372036854775807
def U64_MAX : Int :=  18446744073709551615

/-! ### `IntRange` Abstract Domain -/

/-- Closed integer interval `[lo, hi]` approximating the exact mathematical (unwrapped)
    value of an address or index expression before 32-bit truncation/widening. -/
structure IntRange where
  lo : Int
  hi : Int
  deriving Repr, BEq, DecidableEq

namespace IntRange

/-- Concretization: exact integer `x` lies in `[r.lo, r.hi]`. -/
def Mem (x : Int) (r : IntRange) : Prop :=
  r.lo ≤ x ∧ x ≤ r.hi

/-- Exact singleton constant `[c, c]`. -/
@[inline] def const (c : Int) : IntRange := ⟨c, c⟩

/-- Non-negative unsigned range `[0, hi]`. -/
@[inline] def natRange (hi : Nat) : IntRange := ⟨0, (hi : Int)⟩

/-- Full 32-bit signed / unsigned ranges. -/
def s32Full : IntRange := ⟨S32_MIN, S32_MAX⟩
def u32Full : IntRange := ⟨0, U32_MAX⟩
def s64Full : IntRange := ⟨S64_MIN, S64_MAX⟩
def u64Full : IntRange := ⟨0, U64_MAX⟩

/-- Interval fits strictly inside signed 32-bit range `[-2^31, 2^31 - 1]` (no `s32` wrap). -/
@[inline] def fitsS32 (r : IntRange) : Bool :=
  decide (S32_MIN ≤ r.lo ∧ r.hi ≤ S32_MAX)

/-- Interval fits strictly inside unsigned 32-bit range `[0, 2^32 - 1]` (no `u32` wrap). -/
@[inline] def fitsU32 (r : IntRange) : Bool :=
  decide (0 ≤ r.lo ∧ r.hi ≤ U32_MAX)

/-- Interval provably wraps signed 32-bit arithmetic (`hi < S32_MIN ∨ S32_MAX < lo`). -/
@[inline] def provablyWrapsS32 (r : IntRange) : Bool :=
  decide (r.hi < S32_MIN ∨ S32_MAX < r.lo)

/-- Interval provably wraps unsigned 32-bit arithmetic (`hi < 0 ∨ U32_MAX < lo`). -/
@[inline] def provablyWrapsU32 (r : IntRange) : Bool :=
  decide (r.hi < 0 ∨ U32_MAX < r.lo)

/-- Interval contains `0` (potential divisor zero). -/
@[inline] def mayBeZero (r : IntRange) : Bool :=
  decide (r.lo ≤ 0 ∧ 0 ≤ r.hi)

/-- Shift amount is guaranteed in-bounds `[0, width)` (no shift UB). -/
@[inline] def shiftSafe (width : Nat) (r : IntRange) : Bool :=
  decide (0 ≤ r.lo ∧ r.hi < (width : Int))

/-- Every value in the interval is out of `[0, width)` (provable shift UB). -/
@[inline] def provablyShiftUb (width : Nat) (r : IntRange) : Bool :=
  decide (r.hi < 0 ∨ (width : Int) ≤ r.lo)

/-! ### Abstract Transfer Functions -/

/-- Least upper bound (join) of two intervals at CFG merge points. -/
@[inline] def join (a b : IntRange) : IntRange :=
  ⟨min a.lo b.lo, max a.hi b.hi⟩

/-- Exact interval addition `[a.lo + b.lo, a.hi + b.hi]`. -/
@[inline] def add (a b : IntRange) : IntRange :=
  ⟨a.lo + b.lo, a.hi + b.hi⟩

/-- Exact interval subtraction `[a.lo - b.hi, a.hi - b.lo]`. -/
@[inline] def sub (a b : IntRange) : IntRange :=
  ⟨a.lo - b.hi, a.hi - b.lo⟩

/-- Exact interval negation `[-a.hi, -a.lo]`. -/
@[inline] def neg (a : IntRange) : IntRange :=
  ⟨-a.hi, -a.lo⟩

/-- Exact bilinear interval multiplication via corner extrema. -/
def mul (a b : IntRange) : IntRange :=
  let p1 := a.lo * b.lo
  let p2 := a.lo * b.hi
  let p3 := a.hi * b.lo
  let p4 := a.hi * b.hi
  ⟨min (min p1 p2) (min p3 p4), max (max p1 p2) (max p3 p4)⟩

/-- Exact fused multiply-add `a * b + c`. -/
@[inline] def mad (a b c : IntRange) : IntRange :=
  add (mul a b) c

/-- Exact left shift by a constant `k` (`x * 2^k`). -/
@[inline] def shlConst (a : IntRange) (k : Nat) : IntRange :=
  let f : Int := ((2 ^ k : Nat) : Int)
  ⟨a.lo * f, a.hi * f⟩

/-- Exact unsigned right shift by a constant `k` on non-negative intervals. -/
@[inline] def shrNatConst (a : IntRange) (k : Nat) : IntRange :=
  if 0 ≤ a.lo then
    let f : Int := ((2 ^ k : Nat) : Int)
    ⟨a.lo / f, a.hi / f⟩
  else
    ⟨a.lo, a.hi⟩

/-- Unsigned bitmask refinement (`x &&& mask` for non-negative `x`):
    result always lies in `[0, min a.hi mask]` when `a.lo ≥ 0`, else `[0, mask]`. -/
@[inline] def andMaskNonneg (a : IntRange) (mask : Nat) : IntRange :=
  let m : Int := (mask : Int)
  if 0 ≤ a.lo then
    ⟨0, min a.hi m⟩
  else
    ⟨0, m⟩

/-- Unsigned modulo by a positive constant `m > 0`: `[0, m - 1]`, tightened by `a.hi` if `0 ≤ a.lo`. -/
@[inline] def modConstNonneg (a : IntRange) (m : Nat) : IntRange :=
  if m == 0 then a
  else if 0 ≤ a.lo then
    ⟨0, min a.hi ((m - 1 : Nat) : Int)⟩
  else
    ⟨0, ((m - 1 : Nat) : Int)⟩

/-- Reduced-product refinement with a known unsigned range `[loU, hiU]`
    (e.g., extracted from `KnownBits32` / `KnownBits64`). -/
@[inline] def refineBounds (r : IntRange) (loB hiB : Int) : IntRange :=
  ⟨max r.lo loB, min r.hi hiB⟩

/-- Unsigned lower/upper envelope implied by `(knownMask, knownVal)` on a `width`-bit unsigned value:
    - lower bound: all unknown bits set to `0` (`knownVal &&& knownMask`),
    - upper bound: all unknown bits set to `1` (`(knownVal &&& knownMask) ||| (full - (full &&& knownMask))`). -/
def fromUnsignedKnownBits (width knownMask knownVal : Nat) : IntRange :=
  let full := (1 <<< width) - 1
  let km := knownMask &&& full
  let kv := knownVal &&& km
  let loU := kv
  let hiU := kv + (full - km)
  ⟨(loU : Int), (hiU : Int)⟩

/-! ### Mechanized Soundness Theorems (Standard Lean Axioms Only) -/

theorem const_sound (c : Int) : (const c).Mem c := by
  exact ⟨Int.le_refl c, Int.le_refl c⟩

theorem natRange_sound (x hi : Nat) (h : x ≤ hi) : (natRange hi).Mem (x : Int) := by
  dsimp only [natRange, Mem]
  omega

theorem join_left_sound (a b : IntRange) (x : Int) (hx : a.Mem x) : (join a b).Mem x := by
  dsimp only [join, Mem] at *
  omega

theorem join_right_sound (a b : IntRange) (x : Int) (hx : b.Mem x) : (join a b).Mem x := by
  dsimp only [join, Mem] at *
  omega

theorem add_sound (a b : IntRange) (x y : Int) (hx : a.Mem x) (hy : b.Mem y) :
    (add a b).Mem (x + y) := by
  dsimp only [add, Mem] at *
  omega

theorem sub_sound (a b : IntRange) (x y : Int) (hx : a.Mem x) (hy : b.Mem y) :
    (sub a b).Mem (x - y) := by
  dsimp only [sub, Mem] at *
  omega

theorem neg_sound (a : IntRange) (x : Int) (hx : a.Mem x) :
    (neg a).Mem (-x) := by
  dsimp only [neg, Mem] at *
  omega

private theorem mul_le_max_corners (a1 a2 b1 b2 x y : Int)
    (hx1 : a1 ≤ x) (hx2 : x ≤ a2) (hy1 : b1 ≤ y) (hy2 : y ≤ b2) :
    x * y ≤ max (max (a1 * b1) (a1 * b2)) (max (a2 * b1) (a2 * b2)) := by
  have h1 : x * y ≤ max (x * b1) (x * b2) := by
    by_cases hx0 : 0 ≤ x
    · have : x * y ≤ x * b2 := Int.mul_le_mul_of_nonneg_left hy2 hx0
      omega
    · have hxneg : 0 ≤ -x := by omega
      have hmul := Int.mul_le_mul_of_nonneg_left hy1 hxneg
      have : x * y ≤ x * b1 := by
        have h1' : (-x) * b1 = -(x * b1) := Int.neg_mul x b1
        have h2' : (-x) * y = -(x * y) := Int.neg_mul x y
        omega
      omega
  have h2 : x * b1 ≤ max (a1 * b1) (a2 * b1) := by
    by_cases hb : 0 ≤ b1
    · have := Int.mul_le_mul_of_nonneg_right hx2 hb
      omega
    · have hbneg : 0 ≤ -b1 := by omega
      have hmul := Int.mul_le_mul_of_nonneg_right hx1 hbneg
      have h1' : a1 * (-b1) = -(a1 * b1) := Int.mul_neg a1 b1
      have h2' : x * (-b1) = -(x * b1) := Int.mul_neg x b1
      omega
  have h3 : x * b2 ≤ max (a1 * b2) (a2 * b2) := by
    by_cases hb : 0 ≤ b2
    · have := Int.mul_le_mul_of_nonneg_right hx2 hb
      omega
    · have hbneg : 0 ≤ -b2 := by omega
      have hmul := Int.mul_le_mul_of_nonneg_right hx1 hbneg
      have h1' : a1 * (-b2) = -(a1 * b2) := Int.mul_neg a1 b2
      have h2' : x * (-b2) = -(x * b2) := Int.mul_neg x b2
      omega
  omega

private theorem min_corners_le_mul (a1 a2 b1 b2 x y : Int)
    (hx1 : a1 ≤ x) (hx2 : x ≤ a2) (hy1 : b1 ≤ y) (hy2 : y ≤ b2) :
    min (min (a1 * b1) (a1 * b2)) (min (a2 * b1) (a2 * b2)) ≤ x * y := by
  have hneg := mul_le_max_corners (-a2) (-a1) b1 b2 (-x) y (by omega) (by omega) hy1 hy2
  simp only [Int.neg_mul] at hneg
  omega

theorem mul_sound (a b : IntRange) (x y : Int) (hx : a.Mem x) (hy : b.Mem y) :
    (mul a b).Mem (x * y) := by
  unfold mul Mem at *
  exact ⟨min_corners_le_mul a.lo a.hi b.lo b.hi x y hx.1 hx.2 hy.1 hy.2,
         mul_le_max_corners a.lo a.hi b.lo b.hi x y hx.1 hx.2 hy.1 hy.2⟩

theorem mad_sound (a b c : IntRange) (x y z : Int)
    (hx : a.Mem x) (hy : b.Mem y) (hz : c.Mem z) :
    (mad a b c).Mem (x * y + z) :=
  add_sound (mul a b) c (x * y) z (mul_sound a b x y hx hy) hz

theorem shlConst_sound (a : IntRange) (k : Nat) (x : Int) (hx : a.Mem x) :
    (shlConst a k).Mem (x * ((2 ^ k : Nat) : Int)) := by
  unfold shlConst Mem at *
  have hf : (0 : Int) ≤ ((2 ^ k : Nat) : Int) := Int.natCast_nonneg _
  exact ⟨Int.mul_le_mul_of_nonneg_right hx.1 hf, Int.mul_le_mul_of_nonneg_right hx.2 hf⟩

theorem shlConst_nat_sound (a : IntRange) (k x : Nat) (hx : a.Mem (x : Int)) :
    (shlConst a k).Mem (((x <<< k : Nat) : Int)) := by
  have hshl : ((x <<< k : Nat) : Int) = (x : Int) * ((2 ^ k : Nat) : Int) := by
    rw [Nat.shiftLeft_eq]
    exact Int.natCast_mul x (2 ^ k)
  rw [hshl]
  exact shlConst_sound a k (x : Int) hx

theorem shrNatConst_sound (a : IntRange) (k x : Nat) (hx : a.Mem (x : Int)) :
    (shrNatConst a k).Mem (((x >>> k : Nat) : Int)) := by
  dsimp only [shrNatConst, Mem] at *
  have hshr : ((x >>> k : Nat) : Int) = (x : Int) / ((2 ^ k : Nat) : Int) := by
    rw [Nat.shiftRight_eq_div_pow]
    exact Int.natCast_ediv x (2 ^ k)
  split
  · rename_i hlo
    dsimp only
    rw [hshr]
    have hpos : (0 : Int) < ((2 ^ k : Nat) : Int) := Int.natCast_pos.mpr (Nat.two_pow_pos k)
    exact ⟨Int.ediv_le_ediv hpos hx.1, Int.ediv_le_ediv hpos hx.2⟩
  · rename_i hneg
    dsimp only
    have hle : (x >>> k : Nat) ≤ x := by
      rw [Nat.shiftRight_eq_div_pow]
      exact Nat.div_le_self x (2 ^ k)
    have hge0 : (0 : Int) ≤ ((x >>> k : Nat) : Int) := Int.natCast_nonneg _
    omega

theorem andMaskNonneg_sound (a : IntRange) (mask x : Nat) (hx : a.Mem (x : Int)) :
    (andMaskNonneg a mask).Mem (((x &&& mask : Nat) : Int)) := by
  dsimp only [andMaskNonneg, Mem] at *
  have hle_m : x &&& mask ≤ mask := Nat.and_le_right
  have hle_x : x &&& mask ≤ x := Nat.and_le_left
  split <;> dsimp only <;> omega

theorem modConstNonneg_sound (a : IntRange) (m x : Nat) (hm : 0 < m) (hx : a.Mem (x : Int)) :
    (modConstNonneg a m).Mem (((x % m : Nat) : Int)) := by
  dsimp only [modConstNonneg, Mem] at *
  have hm0 : (m == 0) = false := by
    have : m ≠ 0 := by omega
    simp [this]
  simp only [hm0, Bool.false_eq_true, ↓reduceIte]
  have hlt : x % m < m := Nat.mod_lt x hm
  have hle : x % m ≤ x := Nat.mod_le x m
  split <;> dsimp only <;> omega

theorem refineBounds_sound (r : IntRange) (loB hiB x : Int)
    (hr : r.Mem x) (hb : loB ≤ x ∧ x ≤ hiB) :
    (refineBounds r loB hiB).Mem x := by
  dsimp only [refineBounds, Mem] at *
  omega

private theorem nat_and_add_or (a b : Nat) : (a &&& b) + (a ||| b) = a + b := by
  induction a using Nat.strongRecOn generalizing b with
  | ind a ih =>
    by_cases ha : a = 0
    · subst ha; simp
    · by_cases hb : b = 0
      · subst hb; simp
      · have hlt : a / 2 < a := Nat.div_lt_self (Nat.pos_of_ne_zero ha) (by decide)
        have hrec := ih (a / 2) hlt (b / 2)
        have h1 : (a &&& b) = 2 * ((a / 2) &&& (b / 2)) + ((a % 2) &&& (b % 2)) := by
          apply Nat.eq_of_testBit_eq; intro i
          cases i with
          | zero =>
            simp only [Nat.testBit_zero]
            have ha2 : a % 2 = 0 ∨ a % 2 = 1 := by omega
            have hb2 : b % 2 = 0 ∨ b % 2 = 1 := by omega
            rcases ha2 with ha2 | ha2 <;> rcases hb2 with hb2 | hb2 <;> simp [ha2, hb2]
          | succ j =>
            have hdiv : (2 * ((a / 2) &&& (b / 2)) + ((a % 2) &&& (b % 2))) / 2 = (a / 2) &&& (b / 2) := by
              have ha2 : a % 2 = 0 ∨ a % 2 = 1 := by omega
              have hb2 : b % 2 = 0 ∨ b % 2 = 1 := by omega
              rcases ha2 with ha2 | ha2 <;> rcases hb2 with hb2 | hb2 <;> simp [ha2, hb2] <;> omega
            rw [Nat.testBit_and, Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ, hdiv, Nat.testBit_and]
        have h2 : (a ||| b) = 2 * ((a / 2) ||| (b / 2)) + ((a % 2) ||| (b % 2)) := by
          apply Nat.eq_of_testBit_eq; intro i
          cases i with
          | zero =>
            simp only [Nat.testBit_zero]
            have ha2 : a % 2 = 0 ∨ a % 2 = 1 := by omega
            have hb2 : b % 2 = 0 ∨ b % 2 = 1 := by omega
            rcases ha2 with ha2 | ha2 <;> rcases hb2 with hb2 | hb2 <;> simp [ha2, hb2]
          | succ j =>
            have hdiv : (2 * ((a / 2) ||| (b / 2)) + ((a % 2) ||| (b % 2))) / 2 = (a / 2) ||| (b / 2) := by
              have ha2 : a % 2 = 0 ∨ a % 2 = 1 := by omega
              have hb2 : b % 2 = 0 ∨ b % 2 = 1 := by omega
              rcases ha2 with ha2 | ha2 <;> rcases hb2 with hb2 | hb2 <;> simp [ha2, hb2] <;> omega
            rw [Nat.testBit_or, Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ, hdiv, Nat.testBit_or]
        have hbit : ((a % 2) &&& (b % 2)) + ((a % 2) ||| (b % 2)) = (a % 2) + (b % 2) := by
          have ha2 : a % 2 = 0 ∨ a % 2 = 1 := by omega
          have hb2 : b % 2 = 0 ∨ b % 2 = 1 := by omega
          rcases ha2 with ha2 | ha2 <;> rcases hb2 with hb2 | hb2 <;> simp [ha2, hb2]
        omega

/-- **Soundness of `fromUnsignedKnownBits`:** any `width`-bit unsigned value `x < 2^width`
    matching `(knownMask, knownVal)` on its low `width` bits lies inside `fromUnsignedKnownBits`. -/
theorem fromUnsignedKnownBits_sound (width knownMask knownVal x : Nat)
    (hx : x < 2 ^ width)
    (hmatch : x &&& (knownMask &&& ((1 <<< width) - 1)) = knownVal &&& (knownMask &&& ((1 <<< width) - 1))) :
    (fromUnsignedKnownBits width knownMask knownVal).Mem (x : Int) := by
  dsimp only [fromUnsignedKnownBits, Mem]
  let full := (1 <<< width) - 1
  let km := knownMask &&& full
  let kv := knownVal &&& km
  have hmatch' : x &&& km = kv := hmatch
  have hfull_eq : full = 2 ^ width - 1 := by
    simp [full, Nat.shiftLeft_eq]
  have hkm_le : km ≤ full := Nat.and_le_right
  have hkm_lt : km < 2 ^ width := by
    have hpos : 0 < 2 ^ width := Nat.two_pow_pos width
    omega
  have hlo : kv ≤ x := by
    rw [← hmatch']
    exact Nat.and_le_left
  have hor_lt : x ||| km < 2 ^ width := Nat.or_lt_two_pow hx hkm_lt
  have hsum : (x &&& km) + (x ||| km) = x + km := nat_and_add_or x km
  have hhi : x ≤ kv + (full - km) := by
    rw [hmatch'] at hsum
    omega
  change (kv : Int) ≤ (x : Int) ∧ (x : Int) ≤ ((kv + (full - km) : Nat) : Int)
  omega

/-! ### Bridge Theorems to `BoundsModel` Overflow / UB Predicates -/

/-- If `r.fitsU32 = true` and `x ∈ r`, then `NoOverflowU32 x` (`x < 2^32`) holds. -/
theorem fitsU32_sound (r : IntRange) (x : Nat) (hfit : r.fitsU32 = true) (hx : r.Mem (x : Int)) :
    NoOverflowU32 x := by
  unfold fitsU32 U32_MAX Mem NoOverflowU32 at *
  simp only [decide_eq_true_eq] at hfit
  omega

/-- If `r.fitsS32 = true` and `x ∈ r`, then `NoOverflowI32 x` (`x < 2^31`) holds. -/
theorem fitsS32_sound (r : IntRange) (x : Nat) (hfit : r.fitsS32 = true) (hx : r.Mem (x : Int)) :
    NoOverflowI32 x := by
  unfold fitsS32 S32_MAX Mem NoOverflowI32 at *
  simp only [decide_eq_true_eq] at hfit
  omega

/-- If `r.shiftSafe w = true` and `s ∈ r`, then `s` is strictly in `[0, w)` (no shift UB). -/
theorem shiftSafe_sound (w : Nat) (r : IntRange) (s : Int)
    (hsafe : r.shiftSafe w = true) (hs : r.Mem s) :
    0 ≤ s ∧ s < (w : Int) := by
  unfold shiftSafe Mem at *
  simp only [decide_eq_true_eq] at hsafe
  omega

/-- If `r.provablyShiftUb w = true` and `s ∈ r`, then `s` is guaranteed UB (`s < 0 ∨ w ≤ s`). -/
theorem provablyShiftUb_sound (w : Nat) (r : IntRange) (s : Int)
    (hub : r.provablyShiftUb w = true) (hs : r.Mem s) :
    s < 0 ∨ (w : Int) ≤ s := by
  unfold provablyShiftUb Mem at *
  simp only [decide_eq_true_eq] at hub
  omega

/-- If `r.mayBeZero = false` and `d ∈ r`, then `d ≠ 0` (division by `d` cannot trap). -/
theorem not_mayBeZero_sound (r : IntRange) (d : Int)
    (hnz : r.mayBeZero = false) (hd : r.Mem d) :
    d ≠ 0 := by
  unfold mayBeZero Mem at *
  simp only [decide_eq_false_iff_not] at hnz
  omega

/-- Symbolic `--assume` overflow-freedom helper: if `a ≤ maxA`, `b ≤ maxB`, and
    `maxA * maxB < 2^31`, then `a * b` cannot overflow signed 32-bit addressing. -/
theorem nonneg_mul_no_s32_overflow (a b maxA maxB : Nat)
    (ha : a ≤ maxA) (hb : b ≤ maxB) (hlim : maxA * maxB < 2 ^ 31) :
    NoOverflowI32 (a * b) := by
  unfold NoOverflowI32
  have hmul : a * b ≤ maxA * maxB := Nat.mul_le_mul ha hb
  omega

end IntRange
end TileCert.Hardware
