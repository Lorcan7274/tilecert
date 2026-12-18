/-
  TileCert.Isa.SassIsa
  ====================
  Native NVIDIA SASS (`cuobjdump --dump-sass` / `nvdisasm`) parser, abstract
  evaluator, bank-conflict & coalescing auditor, and Lean 4 certificate emitter.

  Addresses NVIDIA's `ptxas` PTX -> SASS gap by auditing compiled machine
  instructions directly across SM80–SM121a (Ampere, Ada, Hopper, Blackwell),
  grounded in `florianmattana/sass-king` SM89/SM120 ISA pattern specs.

  Zero external dependencies (Lean 4 core `Init` + `Std` only).
  All theorems are kernel-checked with zero `sorry` and zero `native_decide`.
-/

import Std.Data.HashMap
import TileCert.Hardware.BankModel
import TileCert.Hardware.CoalesceModel
import TileCert.Hardware.DescriptorModel
import TileCert.Hardware.TmemModel
import TileCert.Hardware.OptimizerModel
import TileCert.Hardware.Parametric
import TileCert.Isa.Common
import TileCert.Isa.PtxIsa

namespace TileCert.Isa

open TileCert.Hardware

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

/-! ### 2. SASS Audit Data Structures -/

/-- Shared-memory access site result from auditing a compiled NVIDIA SASS function. -/
structure SassSiteResult where
  pc               : Nat
  opcode           : String
  kind             : AccessKind
  accessWidth      : AccessWidth
  activeMask       : Nat
  activeLanes      : Nat
  inLoop           : Bool
  sampleAddrs      : Array Nat      -- 32-lane byte addresses
  bankConflictFree : Bool
  maxWay           : Nat
  excessWavefronts : Nat
  misaligned       : Bool
  writeRace        : Bool
  hasParamBase     : Bool           -- address includes a uniform constant-bank base
  resolved         : Bool           -- true if concrete 32-lane address was recovered
  idempotentRedMask : Option Nat := none -- non-zero XOR symmetry mask when colliding STS is proved idempotent
  sourceFile       : Option String := none
  sourceLine       : Option Nat := none
  deriving Repr

/-- Parametric shared-memory access site whose address is affine in a `c[0x0][off]` runtime stride. -/
structure SassParamSiteResult where
  pc                : Nat
  opcode            : String
  kind              : AccessKind
  accessWidth       : AccessWidth
  accessBytes       : Nat
  isStore           : Bool
  activeMask        : Nat
  activeLanes       : Nat
  inLoop            : Bool
  paramName         : String
  modulus           : Nat
  alignStep         : Nat
  verdict           : ParamVerdict
  precondition      : String
  goodResidues      : List Nat
  badResidues       : List Nat
  worstWay          : Nat
  worstWitness      : Option Nat
  sourceFile        : Option String := none
  sourceLine        : Option Nat := none
  deriving Repr

/-- Global-memory access site result (32-byte sector coalescing via `CoalesceModel`). -/
structure SassGlobalSiteResult where
  pc              : Nat
  opcode          : String
  isStore         : Bool
  bytesPerLane    : Nat
  inLoop          : Bool
  distinctSectors : Nat
  optimalSectors  : Nat
  coalesced       : Bool
  resolved        : Bool
  sourceFile      : Option String := none
  sourceLine      : Option Nat := none
  deriving Repr

/-- SASS TMA / bulk-copy site audit result (`UTMALDG`, `UTMASTG`, `UBLKCP`). -/
structure SassTmaSiteResult where
  pc         : Nat
  opcode     : String
  direction  : String           -- "load" or "store"
  smemAddr   : Option Nat := none
  aligned16  : Option Bool := none
  kbMask     : UInt32 := 0
  kbVal      : UInt32 := 0
  ok         : Bool := true
  errors     : Array String := #[]
  sourceFile : Option String := none
  sourceLine : Option Nat := none
  deriving Repr

/-- SASS 64-bit matrix descriptor site audit result (`HGMMA`/`QGMMA`/`IGMMA`/`BGMMA` & `UTC*MMA`/`UTCCP`). -/
structure SassDescSiteResult where
  pc             : Nat
  opcode         : String
  kind           : String           -- "wgmma" or "umma"
  regName        : String           -- e.g. "UR12"
  swizzleMode    : String
  lboBytes       : Option Nat := none
  sboBytes       : Option Nat := none
  baseOffset     : Option Nat := none
  startAddrBytes : Option Nat := none
  kbMask         : UInt64 := 0
  kbVal          : UInt64 := 0
  status         : String           -- "certified" | "verified_hi32" | "unresolved" | "invalid"
  ok             : Bool := true
  errors         : Array String := #[]
  sourceFile     : Option String := none
  sourceLine     : Option Nat := none
  deriving Repr

/-- SASS Blackwell Tensor Memory site audit result (`LDTM`, `STTM`, `UTCCP`, `UTC*MMA`). -/
structure SassTmemSiteResult where
  pc         : Nat
  opcode     : String
  kind       : String           -- "ldtm" | "sttm" | "utccp" | "mma"
  row        : Option Nat := none
  col        : Option Nat := none
  cols       : Nat := 0
  rawAddr    : Option UInt32 := none
  shape      : Option TmemShape := none
  mult       : Nat := 1
  packing    : TmemPacking := .packed
  inBounds   : Option Bool := none
  waitHazard : Bool := false
  ok         : Bool := true
  errors     : Array String := #[]
  sourceFile : Option String := none
  sourceLine : Option Nat := none
  deriving Repr

/-- Per-kernel SASS instruction & `sass-king` anti-pattern summary. -/
structure SassPatternStats where
  lds8       : Nat := 0
  lds16      : Nat := 0
  lds32      : Nat := 0
  lds64      : Nat := 0
  lds128     : Nat := 0
  sts8       : Nat := 0
  sts16      : Nat := 0
  sts32      : Nat := 0
  sts64      : Nat := 0
  sts128     : Nat := 0
  ldsm       : Nat := 0
  stsm       : Nat := 0
  ldgsts     : Nat := 0
  atoms      : Nat := 0
  ldgNarrow            : Nat := 0   -- LDG.E.{U8,S8,U16,S16} narrow global loads
  ldg32                : Nat := 0
  ldg64                : Nat := 0
  ldg128               : Nat := 0
  stgNarrow            : Nat := 0   -- STG.E.{U8,S8,U16,S16} narrow global stores
  stg32                : Nat := 0
  stg64                : Nat := 0
  stg128               : Nat := 0
  globalDevecBursts    : Nat := 0   -- >=4 contiguous same-base narrow global ops (vectorizable)
  globalDevecHotBursts : Nat := 0   -- hot-loop global de-vectorization bursts
  ldlSpills  : Nat := 0   -- PATTERN-09: local-memory register spill loads
  stlSpills  : Nat := 0   -- PATTERN-09: local-memory register spill stores
  hotSpills  : Nat := 0   -- PATTERN-09: LDL/STL inside detected loops
  mufuOps    : Nat := 0   -- PATTERN-12: MUFU slowpath ops
  localCalls : Nat := 0   -- PATTERN-26: local CALL instructions
  mmaOps     : Nat := 0   -- PATTERN-02/03/04: HMMA/QMMA/OMMA/WGMMA/UTC*MMA
  tmaOps               : Nat := 0   -- SM90+/SM100+ TMA & bulk-copy ops (UTMALDG/UTMASTG/UBLKCP)
  tmemOps              : Nat := 0   -- SM100+ Blackwell TMEM ops (LDTM/STTM/UTCCP)
  hotNumericSlowpaths  : Nat := 0   -- hot-loop CALL slowpaths (IEEE div/transcendentals)
  hotAccidentalFp64    : Nat := 0   -- hot-loop F32->F64->DALU->F32 accidental promotion ops
  hotIntDivOps         : Nat := 0   -- hot-loop emulated int div/rem (I2F + MUFU.RCP + F2I)
  hotFp16ScalarOps     : Nat := 0   -- hot-loop scalar HADD/HMUL/HFMA ops (with 0 packed H*2)
  deriving Repr

/-- Complete audit report for one SASS function (`Function : <name>`). -/
structure SassKernelResult where
  name             : String
  arch             : String
  totalInstrs      : Nat
  sites            : Array SassSiteResult
  parametricSites  : Array SassParamSiteResult := #[]
  globalSites      : Array SassGlobalSiteResult
  tmaSites         : Array SassTmaSiteResult := #[]
  descSites        : Array SassDescSiteResult := #[]
  tmemSites        : Array SassTmemSiteResult := #[]
  stats            : SassPatternStats
  conflictSites    : Nat
  unresolvedSites  : Nat
  errorSites       : Nat
  warnings         : Array String
  deriving Repr

/-! ### 3. Low-Level SASS Line & Operand Parsing -/

/-- Parse decimal or `0x`-prefixed hex integer (with optional leading `-`). -/
@[inline] private def parseSassInt (raw : String) : Option Int := parseIntHexDec? raw

private def intToU32 (x : Int) : UInt32 :=
  if x ≥ 0 then UInt32.ofNat x.toNat
  else 0 - UInt32.ofNat (-x).toNat

/-- Parse hex PC token like `/*00a0*/` at the start of a trimmed SASS line. -/
private def parseLeadingPc (s : String) : Option (Nat × String) := Id.run do
  let n := s.utf8ByteSize
  if n < 5 || fastByteAt s 0 != 47 || fastByteAt s 1 != 42 then return none
  let mut i := 2
  let mut acc : Nat := 0
  let mut digits := 0
  while i < n do
    let b := fastByteAt s i
    if b == 42 && i + 1 < n && fastByteAt s (i + 1) == 47 then -- "*/"
      return if digits == 0 then none else some (acc, fastTrimSlice s (i + 2) n)
    let some d := hexDigitVal? b | return none
    acc := acc * 16 + d
    digits := digits + 1
    i := i + 1
  return none

/-- Strip trailing `; /* 0x... */` and SM120 `&wr=...`/`?trans1` scoreboard annotations from a SASS line. -/
private def stripSassTrail (s : String) : String := Id.run do
  let n := s.utf8ByteSize
  let mut i := 0
  let mut depth : Nat := 0
  while i < n do
    let b := fastByteAt s i
    if b == 91 then depth := depth + 1 -- '['
    else if b == 93 && depth > 0 then depth := depth - 1 -- ']'
    else if depth == 0 then
      if b == 59 || b == 38 || b == 63 then -- ';', '&', '?'
        return fastTrimSlice s 0 i
      if b == 47 && i + 1 < n && fastByteAt s (i + 1) == 42 then -- "/*"
        return fastTrimSlice s 0 i
    i := i + 1
  return trimStr s

/-- Split comma-separated operands respecting `[...]` brackets. -/
@[inline] private def splitSassOps (s : String) : Array String :=
  splitDelimitedOps s 91 93

/-- Strip SASS operand suffixes like `.reuse`, `.64`, `.X16`, `.H1_H0`, `.B0`. -/
@[inline] private def stripRegModifiers (tok : String) : String :=
  fastBeforeDot (trimStr tok)

/-- Parse a SASS vector/uniform register name (`R0`..`R255`, `RZ`, `UR0`..`UR63`, `URZ`). -/
private inductive SassReg where
  | r (idx : Nat)
  | rz
  | ur (idx : Nat)
  | urz
  deriving Repr, BEq

private def parseSassReg (raw : String) : Option SassReg := Id.run do
  let s := stripRegModifiers raw
  if s == "RZ" then return some .rz
  if s == "URZ" then return some .urz
  let n := s.utf8ByteSize
  if n ≥ 2 && fastByteAt s 0 == 82 then -- 'R'
    match parseSassInt (fastSlice s 1 n) with
    | some k => if k ≥ 0 then return some (.r k.toNat) else return none
    | none => return none
  if n ≥ 3 && fastByteAt s 0 == 85 && fastByteAt s 1 == 82 then -- "UR"
    match parseSassInt (fastSlice s 2 n) with
    | some k => if k ≥ 0 then return some (.ur k.toNat) else return none
    | none => return none
  return none

/-- Parse predicate name `P0`..`P6`, `PT`, `UP0`..`UP6`, `UPT` (with optional `!`). -/
private def parsePredToken (raw : String) : Option (Bool × Bool × Nat) := Id.run do
  -- Returns (isNegated, isUniform, predIdx) where predIdx = 7 means PT/UPT.
  let s0 := trimStr raw
  if s0.isEmpty then return none
  let neg := fastByteAt s0 0 == 33 -- '!'
  let s := if neg then fastSlice s0 1 s0.utf8ByteSize else s0
  if s == "PT" then return some (neg, false, 7)
  if s == "UPT" then return some (neg, true, 7)
  let n := s.utf8ByteSize
  if n ≥ 2 && fastByteAt s 0 == 80 then -- 'P'
    match parseSassInt (fastSlice s 1 n) with
    | some k => if k ≥ 0 && k ≤ 6 then return some (neg, false, k.toNat) else return none
    | none => return none
  if n ≥ 3 && fastByteAt s 0 == 85 && fastByteAt s 1 == 80 then -- "UP"
    match parseSassInt (fastSlice s 2 n) with
    | some k => if k ≥ 0 && k ≤ 6 then return some (neg, true, k.toNat) else return none
    | none => return none
  return none

/-- Parsed single SASS instruction. -/
private structure SassInstr where
  pc         : Nat
  guard      : Option (Bool × Bool × Nat) -- optional `@P0` / `@!P0` / `@UP0`
  opcode     : String
  baseOp     : String                     -- prefix before first `.`
  operands   : Array String
  sourceFile : Option String := none
  sourceLine : Option Nat := none
  deriving Repr, Inhabited

/-- Parse `cuobjdump --dump-sass -lineinfo` / `nvdisasm -g` directive:
    `//## File "/path/to/file.cu", line 142[, inlined at ...]` -/
private def parseLineInfoComment (line : String) : Option (String × Nat) := Id.run do
  let s := trimStr line
  if !fastHasSub s "//## File \"" then return none
  let parts := s.splitOn "//## File \""
  if parts.length < 2 then return none
  let rest := parts[1]!
  let qParts := rest.splitOn "\""
  if qParts.length < 2 then return none
  let filePath := qParts[0]!
  let afterFile := qParts[1]!
  let lParts := afterFile.splitOn "line "
  if lParts.length < 2 then return none
  let numTail := trimStr lParts[1]!
  let n := numTail.utf8ByteSize
  let mut acc : Nat := 0
  let mut digits := 0
  for i in [0:n] do
    let b := fastByteAt numTail i
    if 48 ≤ b && b ≤ 57 then
      acc := acc * 10 + (b.toNat - 48)
      digits := digits + 1
    else
      break
  if digits == 0 then return none
  return some (filePath, acc)

private def parseSassLine (line : String) (srcFile : Option String := none)
    (srcLine : Option Nat := none) : Option SassInstr := Id.run do
  let s0 := trimStr line
  let some (pc, rest0) := parseLeadingPc s0 | return none
  let rest1 := stripSassTrail rest0
  if rest1.isEmpty then return none
  let mut guard : Option (Bool × Bool × Nat) := none
  let mut rest := rest1
  if fastByteAt rest 0 == 64 then -- '@'
    let (gTok, afterG) := fastSplitFirstWs rest
    guard := parsePredToken (fastSlice gTok 1 gTok.utf8ByteSize)
    rest := trimStr afterG
  if rest.isEmpty then return none
  let (op, opStr) := fastSplitFirstWs rest
  if op.isEmpty then return none
  let baseOp := fastBeforeDot op
  let operands := if opStr.isEmpty then #[] else splitSassOps opStr
  return some { pc, guard, opcode := op, baseOp, operands, sourceFile := srcFile, sourceLine := srcLine }

/-! ### 4. Abstract 32-Lane Register Evaluator -/

/-- 32-lane abstract value for NVIDIA SASS vector & uniform registers.
    `affine paramName base coeff` tracks exact linear dependence `base[l] + coeff[l] * P`
    on a constant-bank runtime parameter `c[0x0][off]`. -/
private inductive SassVal where
  | unif (v : UInt32) (paramBase : Bool := false)
  | vec (vals : Array UInt32) (paramBase : Bool := false)
  | affine (paramName : String) (base : Array UInt32) (coeff : Array UInt32) (paramBase : Bool := true)
  | unknown
  deriving Repr, BEq

namespace SassVal

@[inline] def isParamBase : SassVal → Bool
  | .unif _ pb | .vec _ pb | .affine _ _ _ pb => pb
  | .unknown => false

/-- Return `some v` if all 32 elements of `a` equal `v`. -/
def uniformElem? (a : Array UInt32) : Option UInt32 := Id.run do
  if a.size != 32 then return none
  let v0 := a[0]!
  for i in [1:32] do
    if a[i]! != v0 then return none
  return some v0

/-- Return `true` if all active lanes in `mask` share the same value in `a`. -/
def uniformOnMask (mask : Nat) (a : Array UInt32) : Bool := Id.run do
  if a.size != 32 then return false
  let mut first : Option UInt32 := none
  for i in [0:32] do
    if mask.testBit i then
      match first with
      | none => first := some a[i]!
      | some v0 => if a[i]! != v0 then return false
  return true

private def zip32 (f : UInt32 → UInt32 → UInt32) (a b : Array UInt32) : Array UInt32 := Id.run do
  let mut out := Array.mkEmpty 32
  for i in [0:32] do out := out.push (f a[i]! b[i]!)
  return out

def toVec32 : SassVal → Option (Array UInt32)
  | .unif v _ => some (Array.replicate 32 v)
  | .vec a _  => if a.size == 32 then some a else none
  | .affine _ _ _ _ | .unknown => none

def mapUnary (f : UInt32 → UInt32) : SassVal → SassVal
  | .unif v pb => .unif (f v) pb
  | .vec a pb  => .vec (a.map f) pb
  | .affine _ _ _ _ | .unknown => .unknown

def mapBinary (f : UInt32 → UInt32 → UInt32) : SassVal → SassVal → SassVal
  | .unif a pa, .unif b pb => .unif (f a b) (pa || pb)
  | .unif a pa, .vec bs pb => .vec (bs.map (fun b => f a b)) (pa || pb)
  | .vec as pa, .unif b pb => .vec (as.map (fun a => f a b)) (pa || pb)
  | .vec as pa, .vec bs pb =>
      if as.size == 32 && bs.size == 32 then .vec (zip32 f as bs) (pa || pb) else .unknown
  | _, _ => .unknown

def mapTernary (f : UInt32 → UInt32 → UInt32 → UInt32) (x y z : SassVal) : SassVal :=
  match x, y, z with
  | .unif a pa, .unif b pb, .unif c pc => .unif (f a b c) (pa || pb || pc)
  | _, _, _ =>
      match x.toVec32, y.toVec32, z.toVec32 with
      | some ax, some ay, some az => Id.run do
          let mut out := Array.mkEmpty 32
          for i in [0:32] do out := out.push (f ax[i]! ay[i]! az[i]!)
          return .vec out (x.isParamBase || y.isParamBase || z.isParamBase)
      | _, _, _ => .unknown

/-- Exact negation preserving 1-parameter affine form. -/
def neg : SassVal → SassVal
  | .affine pn b c pb => .affine pn (b.map (0 - ·)) (c.map (0 - ·)) pb
  | v => v.mapUnary (0 - ·)

/-- Exact constant left-shift (`* 2^s`) preserving 1-parameter affine form. -/
def shlConst (x : SassVal) (s : UInt32) : SassVal :=
  match x with
  | .affine pn b c pb => .affine pn (b.map (· <<< s)) (c.map (· <<< s)) pb
  | v => v.mapUnary (· <<< s)

/-- Exact addition preserving 1-parameter affine constant-bank expressions. -/
def add (x y : SassVal) : SassVal :=
  match x, y with
  | .affine p1 b1 c1 pb1, .affine p2 b2 c2 pb2 =>
      if p1 == p2 then
        let b := zip32 (· + ·) b1 b2
        let c := zip32 (· + ·) c1 c2
        if uniformElem? c == some 0 then .vec b (pb1 || pb2)
        else .affine p1 b c (pb1 || pb2)
      else if (uniformElem? c1).isSome then
        -- Uniform constant-bank base `p1` + strided `p2`: bank differences depend only on `p2`.
        .affine p2 (zip32 (· + ·) b1 b2) c2 true
      else if (uniformElem? c2).isSome then
        .affine p1 (zip32 (· + ·) b1 b2) c1 true
      else .unknown
  | .affine pn b c pb, other =>
      match other.toVec32 with
      | some ov => .affine pn (zip32 (· + ·) b ov) c (pb || other.isParamBase)
      | none    => .unknown
  | other, .affine pn b c pb =>
      match other.toVec32 with
      | some ov => .affine pn (zip32 (· + ·) ov b) c (pb || other.isParamBase)
      | none    => .unknown
  | _, _ => mapBinary (· + ·) x y

/-- Sound multiplication:
    1. ONLY true constant `0` (`paramBase == false`, e.g. `RZ`/`URZ`/`SR_CTAID.X=0`) annihilates.
       Constant-bank parameters (`c[0x0][off]`) NEVER annihilate!
    2. Multiplying a concrete non-param value by a 1-parameter `.affine` preserves affine form. -/
def mul (x y : SassVal) : SassVal :=
  match x, y with
  | .unif 0 false, _ => .unif 0 false
  | _, .unif 0 false => .unif 0 false
  | .affine pn b c _, other =>
      if other.isParamBase then .unknown
      else match other.toVec32 with
        | some ov => .affine pn (zip32 (· * ·) b ov) (zip32 (· * ·) c ov) true
        | none    => .unknown
  | other, .affine pn b c _ =>
      if other.isParamBase then .unknown
      else match other.toVec32 with
        | some ov => .affine pn (zip32 (· * ·) ov b) (zip32 (· * ·) ov c) true
        | none    => .unknown
  | _, _ => mapBinary (· * ·) x y

end SassVal

private structure SassState where
  rRegs          : Std.HashMap Nat SassVal       := {}
  urRegs         : Std.HashMap Nat SassVal       := {}
  urKb           : Std.HashMap Nat KnownBits32   := {}  -- 32-bit known bits for `UR0..UR63`
  bflySym        : Std.HashMap Nat Nat           := {}  -- 5-bit lane-XOR symmetry mask (`0..0x1f`) for `R0..R255`
  bflyPartner    : Std.HashMap Nat (Nat × Nat)   := {}  -- `Rdst -> (Rsrc, dist)` from `SHFL.BFLY`
  pMasks         : Std.HashMap Nat KnownBits32   := {}  -- P0..P6 3-valued 32-lane predicate masks
  upVals         : Std.HashMap Nat Bool          := {}  -- UP0..UP6 uniform predicates
  localMem       : Std.HashMap Nat SassVal       := {}  -- stack slots `[R1+off]` from `STL`/`LDL`
  activeWarpMask : Nat                           := fullWarpMask32
  seenCondBranch : Bool                          := false
  sttmPending    : Bool                          := false  -- `STTM` issued without intervening TMEM fence/sync

private instance : Inhabited SassState := ⟨{}⟩

namespace SassState

def getReg (st : SassState) : SassReg → SassVal
  | .rz     => .unif 0 false
  | .urz    => .unif 0 false
  | .r idx  => st.rRegs.getD idx .unknown
  | .ur idx => st.urRegs.getD idx .unknown

def getUrKb (st : SassState) (idx : Nat) : KnownBits32 :=
  match st.urRegs.get? idx with
  | some (.unif v false) => KnownBits32.const v
  | _ => st.urKb.getD idx KnownBits32.top

def setUrKb (st : SassState) (idx : Nat) (kb : KnownBits32) : SassState :=
  if kb.mask == 0 then { st with urKb := st.urKb.erase idx }
  else { st with urKb := st.urKb.insert idx kb }

private def evalUrKbAtom (st : SassState) (s0 : String) : KnownBits32 :=
  match parseSassReg s0 with
  | some .rz | some .urz => KnownBits32.const 0
  | some (.ur idx) => st.getUrKb idx
  | some (.r idx) =>
      match st.rRegs.get? idx with
      | some (.unif v false) => KnownBits32.const v
      | _ => KnownBits32.top
  | none =>
      match parseSassInt s0 with
      | some k => KnownBits32.const (intToU32 k)
      | none   => KnownBits32.top

def evalUrKbOperand (st : SassState) (raw : String) : KnownBits32 :=
  let s0 := trimStr raw
  if s0.isEmpty then KnownBits32.top
  else if fastByteAt s0 0 == 126 then
    let inner := st.evalUrKbAtom (fastTrimSlice s0 1 s0.utf8ByteSize)
    ⟨inner.mask, (~~~inner.val) &&& inner.mask⟩
  else st.evalUrKbAtom s0

def setReg (st : SassState) (reg : SassReg) (v : SassVal) : SassState :=
  match reg with
  | .rz | .urz => st
  | .r idx     => { st with rRegs := st.rRegs.insert idx v }
  | .ur idx    =>
      let kb := match v with | .unif c false => KnownBits32.const c | _ => KnownBits32.top
      let st1 := { st with urRegs := st.urRegs.insert idx v }
      st1.setUrKb idx kb

/-- Write a register with exact per-lane SASS predication semantics:
    on active lanes (`mask.testBit i`) store `v[i]`; on inactive lanes keep `old[i]` (or `0` if uninit). -/
def setRegMasked (st : SassState) (reg : SassReg) (mask : Nat) (v : SassVal) : SassState :=
  if mask == 0 then st
  else if mask == fullWarpMask32 then st.setReg reg v
  else
    match reg with
    | .rz | .urz => st
    | .ur idx =>
        -- Uniform register write under non-zero mask
        st.setReg (.ur idx) v
    | .r idx =>
        match v.toVec32 with
        | some nv =>
            let oldv := (st.getReg reg).toVec32.getD (Array.replicate 32 0)
            let merged := Id.run do
              let mut out := Array.mkEmpty 32
              for i in [0:32] do
                out := out.push (if mask.testBit i then nv[i]! else oldv[i]!)
              return out
            { st with rRegs := st.rRegs.insert idx (.vec merged (v.isParamBase || (st.getReg reg).isParamBase)) }
        | none => { st with rRegs := st.rRegs.insert idx .unknown }

/-- Extract optional `.X4` / `.X8` / `.X16` addressing scale factor from a SASS register token. -/
private def regScaleFactor (tok : String) : UInt32 :=
  if fastHasSub tok ".X16" then 16
  else if fastHasSub tok ".X8" then 8
  else if fastHasSub tok ".X4" then 4
  else 1

/-- Evaluate an atomic SASS operand (register with optional `.X4`/`.X8`/`.X16` scale, immediate, or `c[0x0][off]`). -/
def evalAtomOperand (st : SassState) (s0 : String) : SassVal := Id.run do
  if s0.isEmpty then return .unknown
  -- Constant-bank load operand `c[0x0][0x...]` (warp-uniform runtime parameter; never zero-annihilated).
  if fastHasSub s0 "c[" then
    -- Reject lane-varying vector-register indexed constant loads like `c[0x0][R4]`.
    if fastHasSub s0 "[R" || fastHasSub s0 "+R" || fastHasSub s0 "-R" then
      return .unknown
    return .affine s0 (Array.replicate 32 0) (Array.replicate 32 1) true
  -- Register (with optional `.X4`/`.X8`/`.X16` memory-operand scale)
  if let some reg := parseSassReg s0 then
    let v := st.getReg reg
    let sc := regScaleFactor s0
    if sc != 1 then return SassVal.mul v (.unif sc false)
    return v
  -- Integer immediate
  if let some k := parseSassInt s0 then
    return .unif (intToU32 k) false
  return .unknown

/-- Evaluate a SASS source operand (register, immediate, `c[0x0][off]`, or unary `-`/`~`). -/
def evalOperand (st : SassState) (raw : String) : SassVal := Id.run do
  let s0 := trimStr raw
  if s0.isEmpty then return .unknown
  let b0 := fastByteAt s0 0
  if b0 == 126 then -- '~'
    return (st.evalAtomOperand (fastTrimSlice s0 1 s0.utf8ByteSize)).mapUnary (fun x => ~~~x)
  if b0 == 45 then -- '-'
    match parseSassInt s0 with
    | some k => return .unif (intToU32 k) false
    | none   => return (st.evalAtomOperand (fastTrimSlice s0 1 s0.utf8ByteSize)).neg
  return st.evalAtomOperand s0

/-- Resolve 3-valued 32-lane `KnownBits32` mask for an optional `@P0` / `@!P0` / `@UP0` predicate. -/
def evalPredKb (st : SassState) : Option (Bool × Bool × Nat) → KnownBits32
  | none => KnownBits32.const 0xffffffff
  | some (neg, _, 7) => KnownBits32.const (if neg then 0 else 0xffffffff)
  | some (neg, true, idx) =>
      match st.upVals.get? idx with
      | some b => KnownBits32.const (if (if neg then !b else b) then 0xffffffff else 0)
      | none   => KnownBits32.top
  | some (neg, false, idx) =>
      let kb := st.pMasks.getD idx KnownBits32.top
      if neg then kb32Not kb else kb

/-- Resolve exact active 32-lane warp mask for an optional `@P0` / `@!P0` guard (`none` if any lane is unknown). -/
def evalGuardMask (st : SassState) (g : Option (Bool × Bool × Nat)) : Option Nat :=
  let kb := st.evalPredKb g
  if kb.mask == 0xffffffff then some kb.val.toNat else none

/-- Sound upper-bound 32-lane warp mask of lanes that MAY satisfy guard `g`
    (excludes all provably-false lanes even when other lanes are unknown). -/
def guardMask (st : SassState) (g : Option (Bool × Bool × Nat)) : Nat :=
  (kb32MayBeTrue (st.evalPredKb g)).toNat

/-- Write a 3-valued predicate destination (`P0..P6` / `UP0..UP6`, ignoring `PT`/`UPT`) with per-lane
    masking under `gMask`. -/
def setPredKbMasked (st : SassState) (pTok : String) (gMask : Nat) (kb : KnownBits32) : SassState :=
  if gMask == 0 then st
  else match parsePredToken pTok with
    | some (neg, isUnif, idx) =>
        if idx ≥ 7 then st
        else
          let eff := if neg then kb32Not kb else kb
          if isUnif then
            if eff.mask == 0xffffffff then { st with upVals := st.upVals.insert idx (eff.val != 0) }
            else { st with upVals := st.upVals.erase idx }
          else if gMask == fullWarpMask32 then
            if eff.mask == 0 then { st with pMasks := st.pMasks.erase idx }
            else { st with pMasks := st.pMasks.insert idx eff }
          else
            let oldKb := st.pMasks.getD idx KnownBits32.top
            let gm := UInt32.ofNat gMask
            let newMask := (eff.mask &&& gm) ||| (oldKb.mask &&& ~~~gm)
            let newVal := ((eff.val &&& eff.mask) &&& gm) ||| ((oldKb.val &&& oldKb.mask) &&& ~~~gm)
            if newMask == 0 then { st with pMasks := st.pMasks.erase idx }
            else { st with pMasks := st.pMasks.insert idx ⟨newMask, newVal⟩ }
    | none => st

/-- Write a predicate destination (`P0..P6` / `UP0..UP6`, ignoring `PT`/`UPT`) with per-lane
    masking under `gMask`. Passing `m? = none` soundly erases the predicate. -/
def setPredMasked (st : SassState) (pTok : String) (gMask : Nat) (m? : Option Nat) : SassState :=
  st.setPredKbMasked pTok gMask
    (match m? with | some m => KnownBits32.const (UInt32.ofNat m) | none => KnownBits32.top)

end SassState

/-- Extract signed additive terms from the last `[...]` memory expression in `raw`
    (handles `[R0+0x8]`, `[R7+UR5+0x10]`, `desc[UR6][R2.64+0x80]`, `tmem[UR4+0x40]`). -/
private def parseSassMemTerms? (raw : String) : Option (Array (Bool × String)) := Id.run do
  let s := trimStr raw
  let n := s.utf8ByteSize
  let mut lb : Option Nat := none
  let mut rb : Option Nat := none
  for i in [0:n] do
    let b := fastByteAt s i
    if b == 91 then lb := some i
    else if b == 93 then rb := some i
  let (some l, some r) := (lb, rb) | return none
  if r ≤ l + 1 then return none
  let inner := fastTrimSlice s (l + 1) r
  let m := inner.utf8ByteSize
  let mut terms : Array (Bool × String) := #[]
  let mut termStart := 0
  let mut termNeg := false
  let mut i := 0
  while i ≤ m do
    let isEnd := i == m
    let b := if isEnd then 0 else fastByteAt inner i
    if isEnd || (i > termStart && (b == 43 || b == 45)) then -- '+' or '-'
      let tok := fastTrimSlice inner termStart i
      if !tok.isEmpty then terms := terms.push (termNeg, tok)
      termStart := i + 1
      termNeg := (b == 45)
    i := i + 1
  return some terms

/-- Parse a SASS memory address expression `[R0]`, `[R0+0x8]`, `[R7+UR5]`, `[R7+UR5+0x10]`,
    `desc[UR6][R2.64+0x80]`, `[R2.64]`, etc. -/
private def evalMemAddr (st : SassState) (raw : String) : SassVal := Id.run do
  let some terms := parseSassMemTerms? raw | return .unknown
  let mut acc : SassVal := .unif 0 false
  for (isNeg, tok) in terms do
    let tv := st.evalOperand tok
    acc := SassVal.add acc (if isNeg then tv.neg else tv)
  return acc

/-- Decode width suffix of `LDS`/`STS` into `AccessWidth`. -/
private def sassLdsStsWidth (opcode : String) : AccessWidth :=
  if fastHasSub opcode ".128" then .b128
  else if fastHasSub opcode ".64" then .b64
  else if fastHasSub opcode ".U16" || fastHasSub opcode ".S16" then .b16
  else if fastHasSub opcode ".U8" || fastHasSub opcode ".S8" then .b8
  else .b32

/-- Classify shared-memory SASS opcodes into `(AccessKind, AccessWidth)`. -/
private def classifySassSmemOp (opcode baseOp : String) : Option (AccessKind × AccessWidth) :=
  if baseOp == "LDS" then some (.load, sassLdsStsWidth opcode)
  else if baseOp == "STS" then some (.store, sassLdsStsWidth opcode)
  else if baseOp == "LDSM" || baseOp == "STSM" then
    let kind := if baseOp == "LDSM" then AccessKind.load else AccessKind.store
    let w :=
      if fastHasSub opcode ".4" then AccessWidth.ldmatrix_x4
      else if fastHasSub opcode ".2" then AccessWidth.ldmatrix_x2
      else AccessWidth.ldmatrix_x1
    some (kind, w)
  else if baseOp == "LDGSTS" then
    let w :=
      if fastHasSub opcode ".128" then AccessWidth.b128
      else if fastHasSub opcode ".64" then AccessWidth.b64
      else AccessWidth.b32
    some (.store, w)
  else if baseOp == "ATOMS" || baseOp == "REDS" then
    some (.atomic, if fastHasSub opcode ".64" then .b64 else .b32)
  else
    none

/-- Classify global-memory SASS opcodes (`LDG`, `STG`) into `(isStore, bytesPerLane)`. -/
private def classifySassGlobalOp (opcode baseOp : String) : Option (Bool × Nat) :=
  if baseOp == "LDG" || baseOp == "STG" then
    let isSt := baseOp == "STG"
    let bpl :=
      if fastHasSub opcode ".256" then 32
      else if fastHasSub opcode ".128" then 16
      else if fastHasSub opcode ".64" then 8
      else if fastHasSub opcode ".U16" || fastHasSub opcode ".S16" || fastHasSub opcode ".16" then 2
      else if fastHasSub opcode ".U8" || fastHasSub opcode ".S8" || fastHasSub opcode ".8" then 1
      else 4
    some (isSt, bpl)
  else
    none

/-- Evaluate `ISETP.<cmp>` on two `SassVal`s into a 32-bit lane mask if concrete (non-param). -/
private def evalIsetpMask (opcode : String) (va vb : SassVal) : Option Nat := do
  if va.isParamBase || vb.isParamBase then none
  let aa ← va.toVec32
  let bb ← vb.toVec32
  let isSigned := !fastHasSub opcode ".U32" && !fastHasSub opcode ".U64"
  let cmp (x y : UInt32) : Bool :=
    if fastHasSub opcode ".EQ." then x == y
    else if fastHasSub opcode ".NE." then x != y
    else if fastHasSub opcode ".LT." then
      if isSigned then (x.toInt32 < y.toInt32) else (x < y)
    else if fastHasSub opcode ".LE." then
      if isSigned then (x.toInt32 ≤ y.toInt32) else (x ≤ y)
    else if fastHasSub opcode ".GT." then
      if isSigned then (x.toInt32 > y.toInt32) else (x > y)
    else if fastHasSub opcode ".GE." then
      if isSigned then (x.toInt32 ≥ y.toInt32) else (x ≥ y)
    else false
  Id.run do
    let mut m : Nat := 0
    for i in [0:32] do
      if cmp aa[i]! bb[i]! then m := m ||| (1 <<< i)
    return some m

/-- Exact 32-bit arithmetic right shift (for `LEA.HI.SX32` / signed `SHF.R.S32`). -/
private def asrU32 (x : UInt32) (shift : Nat) : UInt32 :=
  let s := shift % 32
  if s == 0 then x
  else
    let lo := x >>> UInt32.ofNat s
    if (x &&& (0x80000000 : UInt32)) != 0 then
      lo ||| ((0xffffffff : UInt32) <<< UInt32.ofNat (32 - s))
    else
      lo

/-- Exact NVIDIA SASS `PRMT` default byte-permute (`PRMT Rd, Ra, sel, Rb`). -/
private def evalPrmtU32 (a b sel : UInt32) : UInt32 := Id.run do
  let mut out : UInt32 := 0
  for k in [0:4] do
    let nib := ((sel >>> UInt32.ofNat (4 * k)) &&& 0xf).toNat
    let idx := nib &&& 0x7
    let srcByte : UInt32 :=
      if idx < 4 then (a >>> UInt32.ofNat (8 * idx)) &&& 0xff
      else (b >>> UInt32.ofNat (8 * (idx - 4))) &&& 0xff
    let outByte : UInt32 :=
      if (nib &&& 0x8) != 0 then
        if (srcByte &&& 0x80) != 0 then 0xff else 0x00
      else srcByte
    out := out ||| (outByte <<< UInt32.ofNat (8 * k))
  return out

/-- Exact NVIDIA SASS `SGXT` / `SGXT.U32` bit-width zero/sign extension. -/
private def evalSgxtU32 (x width : UInt32) (isUnsigned : Bool) : UInt32 :=
  let w := width.toNat
  if w == 0 then 0
  else if w ≥ 32 then x
  else
    let mask : UInt32 := ((1 : UInt32) <<< UInt32.ofNat w) - 1
    let lo := x &&& mask
    if isUnsigned then lo
    else
      let signBit : UInt32 := (1 : UInt32) <<< UInt32.ofNat (w - 1)
      if (lo &&& signBit) != 0 then lo ||| (~~~mask) else lo

/-- Exact 64-bit high-word multiply-add for NVIDIA SASS `IMAD.HI` / `IMAD.HI.U32`:
    returns `((a * b) >>> 32) + c` in 32-bit two's complement (signed or unsigned). -/
def evalImadHiU32 (a b c : UInt32) (isUnsigned : Bool) : UInt32 :=
  let a64 : UInt64 :=
    if !isUnsigned && (a &&& (0x80000000 : UInt32)) != 0 then
      a.toUInt64 ||| (0xffffffff00000000 : UInt64)
    else a.toUInt64
  let b64 : UInt64 :=
    if !isUnsigned && (b &&& (0x80000000 : UInt32)) != 0 then
      b.toUInt64 ||| (0xffffffff00000000 : UInt64)
    else b.toUInt64
  let prod64 : UInt64 := a64 * b64
  (prod64 >>> 32).toUInt32 + c

/-- Mechanized spec for unsigned `IMAD.HI.U32`: exact upper 32 bits of 64-bit product plus `c`. -/
theorem evalImadHiU32_unsigned_spec (a b c : UInt32) :
    evalImadHiU32 a b c true = ((a.toUInt64 * b.toUInt64) >>> 32).toUInt32 + c := rfl

/-- Exact NVIDIA SASS `SHFL.{IDX,BFLY,UP,DOWN}` lane selector.
    Returns `(inBounds, srcLane)` for lane `l ∈ [0..31]`. -/
def evalSassShflLane (opcode : String) (l : Nat) (b c : UInt32) : Bool × Nat :=
  let bval := (b.toNat) &&& 0x1f
  let cval := (c.toNat) &&& 0x1f
  let segMask := ((c.toNat) >>> 8) &&& 0x1f
  let clampLane := (l &&& segMask) ||| (cval &&& (31 ^^^ segMask))
  if fastHasSub opcode ".UP" then
    if l ≥ bval && l - bval ≥ clampLane then (true, l - bval) else (false, l)
  else if fastHasSub opcode ".DOWN" then
    if l + bval ≤ clampLane then (true, l + bval) else (false, l)
  else if fastHasSub opcode ".BFLY" then
    let j := l ^^^ bval
    if j ≤ clampLane then (true, j) else (false, l)
  else
    -- `SHFL.IDX`
    let j := (l &&& segMask) ||| (bval &&& (31 ^^^ segMask))
    if j ≤ clampLane then (true, j) else (false, l)

private theorem and_31_lt32 (x : Nat) : (x &&& 0x1f) < 32 := by
  have h : x &&& 31 = x % 32 := Nat.and_two_pow_sub_one_eq_mod x 5
  change x &&& 31 < 32
  rw [h]
  exact Nat.mod_lt x (by decide)

private theorem clampLane_lt32 (l cval segMask : Nat) (hl : l < 32) (hc : cval < 32) :
    ((l &&& segMask) ||| (cval &&& (31 ^^^ segMask))) < 32 := by
  have h1 : (l &&& segMask) < 2 ^ 5 := by rw [Nat.and_comm]; exact Nat.and_lt_two_pow segMask hl
  have h2 : (cval &&& (31 ^^^ segMask)) < 2 ^ 5 := by rw [Nat.and_comm]; exact Nat.and_lt_two_pow (31 ^^^ segMask) hc
  exact Nat.or_lt_two_pow h1 h2

/-- Mechanized safety theorem: for any valid lane `l < 32` and arbitrary 32-bit `b, c`,
    `evalSassShflLane` always selects a valid warp lane `< 32`. -/
theorem evalSassShflLane_lt (opcode : String) (l : Nat) (hl : l < 32) (b c : UInt32) :
    (evalSassShflLane opcode l b c).2 < 32 := by
  unfold evalSassShflLane
  dsimp only
  have hclamp : ((l &&& ((c.toNat >>> 8) &&& 0x1f)) ||| ((c.toNat &&& 0x1f) &&& (31 ^^^ ((c.toNat >>> 8) &&& 0x1f)))) < 32 :=
    clampLane_lt32 l (c.toNat &&& 0x1f) ((c.toNat >>> 8) &&& 0x1f) hl (and_31_lt32 _)
  split
  · split <;> dsimp only <;> omega
  · split
    · split <;> dsimp only <;> omega
    · split
      · split <;> dsimp only <;> omega
      · split <;> dsimp only <;> omega

/-- Exact 32-bit population count (for NVIDIA SASS `POPC`). -/
@[inline] private def popcU32 (x : UInt32) : UInt32 := UInt32.ofNat (popcount32 x.toNat)

/-- Exact NVIDIA SASS `FLO[.U32][.SH]` / `UFLO` find-leading-one bit position. -/
private def evalFloU32 (x : UInt32) (isUnsigned isShift : Bool) : UInt32 := Id.run do
  let n := x.toNat
  let target : Bool := if isUnsigned then true else !(n.testBit 31)
  let top := if isUnsigned then 31 else 30
  let mut i : Nat := top + 1
  while i > 0 do
    i := i - 1
    if n.testBit i == target then
      return UInt32.ofNat (if isShift then 31 - i else i)
  return 0xffffffff

/-- Parse a constant stack-pointer-relative local-memory slot (`[R1+off]`, `[R75+off]`, `[off]`)
    for `STL`/`LDL` forwarding, supporting `LDC R1, c[0x0][0x37c]` and `local_window_base` rebasing. -/
private def evalLocalSlot? (st : SassState) (raw : String) : Option Nat :=
  let stWithSp :=
    match st.rRegs.get? 1 with
    | some .unknown | none => { st with rRegs := st.rRegs.insert 1 (.unif 0 false) }
    | some _ => st
  match evalMemAddr stWithSp raw with
  | .unif off _ => some off.toNat
  | .vec a _ => (SassVal.uniformElem? a).map UInt32.toNat
  | .affine _ base coeff _ =>
      if SassVal.uniformElem? coeff == some 1 then
        (SassVal.uniformElem? base).map UInt32.toNat
      else none
  | .unknown => none

/-- Exact NVIDIA SASS `BFE` / `BFE.U32` bitfield extract (`pos = desc[7:0], len = desc[15:8]`). -/
private def evalBfeU32 (x desc : UInt32) (isUnsigned : Bool) : UInt32 :=
  let pos := (desc &&& 0xff).toNat
  let len := ((desc >>> 8) &&& 0xff).toNat
  if len == 0 then 0
  else if pos ≥ 32 then
    if isUnsigned then 0
    else if (x &&& (0x80000000 : UInt32)) != 0 then 0xffffffff else 0
  else
    let shifted := if isUnsigned then x >>> UInt32.ofNat pos else asrU32 x pos
    evalSgxtU32 shifted (UInt32.ofNat len) isUnsigned

/-- High register of a 64-bit register pair (`R(idx+1)` / `UR(idx+1)`). -/
private def nextReg? : SassReg → Option SassReg
  | .r idx  => some (.r (idx + 1))
  | .ur idx => some (.ur (idx + 1))
  | _       => none

/-- Invalidate a destination register (plus optional high word `idx + 1` for 64-bit pair writes). -/
private def invalidateDst (st : SassState) (dst : SassReg) (wide64 : Bool := false) : SassState :=
  let st1 := st.setReg dst .unknown
  if !wide64 then st1
  else match nextReg? dst with
    | some hi => st1.setReg hi .unknown
    | none    => st1

/-- Count leading predicate operands (e.g. carry-out predicates on `IADD3`/`LEA`/`VIMNMX`) starting at `start`. -/
private def skipPredPrefix (ops : Array String) (start : Nat) : Nat := Id.run do
  let mut off := 0
  while start + off < ops.size && (parsePredToken ops[start + off]!).isSome do
    off := off + 1
  return off

/-- Return whether `baseOp` is a non-register-writing instruction (stores, branches, barriers). -/
private def isNonRegWriteOp (base : String) : Bool :=
  base == "STS" || base == "STSM" || base == "STG" || base == "STL" ||
  base == "STTM" || base == "STAS" || base == "REDG" ||
  base == "BRA" || base == "BRX" || base == "BRXU" ||
  base == "BAR" || base == "EXIT" || base == "RET" || base == "PREEXIT" ||
  base == "NOP" || base == "CALL" || base == "LDGSTS" || base == "MEMBAR" ||
  base == "FENCE" || base == "BSYNC" || base == "BSSY" || base == "WARPSYNC" ||
  base == "DEPBAR" || base == "LDGDEPBAR" || base == "UTMALDG" || base == "UTMASTG" ||
  base == "UTMACCTL" || base == "UBLKCP" || base == "ENDCOLLECTIVE" ||
  base == "ACQBULK" || base == "BPT" || base == "NANOSLEEP" || base == "YIELD" ||
  base == "BREAK" || base == "CCTL" || base == "ARRIVES" || base == "USETMAXREG" ||
  base == "UTCBAR" || base == "UTCCP" || base == "UTCHMMA" || base == "UTCQMMA" ||
  base == "UTCOMMA" || base == "UTCIMMA" || base == "UTCDMMA" || base == "UTCMMA" ||
  base == "UTMAPF" || base == "UTMACMDFLUSH" || base == "WARPGROUP" || base == "SYNCS" ||
  base == "UCGABAR_ARV" || base == "UCGABAR_WAIT" || base == "UVIRTCOUNT"

/-- 5-bit lane-XOR symmetry mask of a vector register (`0x1f` = warp-uniform, `0x7` = 8-lane butterfly-reduced). -/
private def getRegBflySym (st : SassState) (idx : Nat) : Nat :=
  match st.rRegs.get? idx with
  | some (.unif _ _) => 0x1f
  | _ => st.bflySym.getD idx 0

/-- Strip unary SASS arithmetic modifiers (`-`, `|...|`, `~`) to recover a bare register token. -/
private def stripArithWrap (raw : String) : String := Id.run do
  let mut s := trimStr raw
  if s.utf8ByteSize ≥ 1 && (fastByteAt s 0 == 45 || fastByteAt s 0 == 126) then
    s := fastTrimSlice s 1 s.utf8ByteSize
  if s.utf8ByteSize ≥ 2 && fastByteAt s 0 == 124 && fastByteAt s (s.utf8ByteSize - 1) == 124 then
    s := fastTrimSlice s 1 (s.utf8ByteSize - 1)
  return s

private def getOpBflySym (st : SassState) (raw : String) : Nat :=
  let s := stripArithWrap raw
  if fastHasSub s "c[" then
    if fastHasSub s "[R" || fastHasSub s "+R" || fastHasSub s "-R" then 0 else 0x1f
  else match parseSassReg s with
  | some .rz | some .urz | some (.ur _) => 0x1f
  | some (.r idx) => getRegBflySym st idx
  | none =>
      if (parseSassInt s).isSome || (parsePredToken s).isSome then 0x1f else 0

private def isBflyCombineOp (base : String) : Bool :=
  base == "FADD" || base == "FMNMX" || base == "FMUL" || base == "DADD" || base == "HADD2" ||
  base == "IADD" || base == "IADD3" || base == "VIADD" || base == "IMNMX" ||
  base == "VIMNMX" || base == "LOP3"

private def isPureLaneIndepOp (base : String) : Bool :=
  isBflyCombineOp base ||
  base == "MOV" || base == "FFMA" || base == "F2F" || base == "F2FP" || base == "F2I" ||
  base == "I2F" || base == "MUFU" || base == "DMUL" || base == "DFMA" || base == "HMUL2" ||
  base == "HFMA2" || base == "IMAD" || base == "LEA" || base == "SHF" || base == "PRMT" ||
  base == "SGXT" || base == "BFE" || base == "POPC" || base == "FLO" || base == "VIADDMNMX"

private def eraseBflyReg (sym : Std.HashMap Nat Nat) (part : Std.HashMap Nat (Nat × Nat))
    (idx : Nat) : Std.HashMap Nat Nat × Std.HashMap Nat (Nat × Nat) := Id.run do
  let sym' := sym.erase idx
  let mut part' := part.erase idx
  for (k, (srcIdx, _)) in part.toList do
    if srcIdx == idx then part' := part'.erase k
  return (sym', part')

/-- Soundly track 5-bit lane-XOR symmetry across `SHFL.BFLY` butterfly warp-reduction chains
    and pure lane-independent ALU/FP instructions. -/
private def stepBflySym (pre post : SassState) (ins : SassInstr) : SassState := Id.run do
  let base := ins.baseOp
  let op := ins.opcode
  let ops := ins.operands
  if isNonRegWriteOp base then return post
  let fullWarp := pre.evalGuardMask ins.guard == some fullWarpMask32
  -- `SHFL.BFLY Pdst, Rd, Ra, dist, clamp`
  if base == "SHFL" then
    if ops.size ≥ 5 then
      if let some (.r dstIdx) := parseSassReg ops[1]! then
        let (sym0, part0) := eraseBflyReg post.bflySym post.bflyPartner dstIdx
        if fullWarp && fastHasSub op ".BFLY" then
          if let (some (.r srcIdx), .unif dU false, .unif cU false) :=
              (parseSassReg ops[2]!, pre.evalOperand ops[3]!, pre.evalOperand ops[4]!) then
            let d := dU.toNat
            let c := cU.toNat
            if c == 0x1f && (d == 1 || d == 2 || d == 4 || d == 8 || d == 16) then
              let sSym := getRegBflySym pre srcIdx
              let sym1 := if sSym == 0 then sym0 else sym0.insert dstIdx sSym
              let part1 := part0.insert dstIdx (srcIdx, d)
              return { post with bflySym := sym1, bflyPartner := part1 }
        return { post with bflySym := sym0, bflyPartner := part0 }
    return post
  -- `LDS[.64|.128] Rd, [addr]`: lanes reading the exact same concrete SMEM address read identical words!
  if base == "LDS" && fullWarp && ops.size ≥ 2 then
    if let some (.r dstIdx) := parseSassReg ops[0]! then
      let words := if fastHasSub op ".128" then 4 else if fastHasSub op ".64" then 2 else 1
      let mut sym0 := post.bflySym
      let mut part0 := post.bflyPartner
      for w in [0:words] do
        let (s', p') := eraseBflyReg sym0 part0 (dstIdx + w)
        sym0 := s'; part0 := p'
      if let some addrTok := ops.find? (fun tok => fastHasSub tok "[") then
        let aval := evalMemAddr pre addrTok
        let addrsOpt : Option (Array UInt32) :=
          match aval with
          | .unif v _ => some (Array.replicate 32 v)
          | .vec vs _ => if vs.size == 32 then some vs else none
          | _ => none
        if let some addrsU32 := addrsOpt then
          let mut m : Nat := 0
          for bit in [0:5] do
            let d := 1 <<< bit
            let mut ok := true
            for l in [0:32] do
              if addrsU32[l]! != addrsU32[l ^^^ d]! then ok := false
            if ok then m := m ||| d
          if m != 0 then
            for w in [0:words] do
              sym0 := sym0.insert (dstIdx + w) m
      return { post with bflySym := sym0, bflyPartner := part0 }
  let off := skipPredPrefix ops 0
  if ops.size ≤ off then return post
  let some (.r dstIdx) := parseSassReg ops[off]! | return post
  let isWide := fastHasSub op ".64" || fastHasSub op ".128" || fastHasSub op ".WIDE" || base == "CS2R"
  let (sym0Init, part0Init) := eraseBflyReg post.bflySym post.bflyPartner dstIdx
  let mut sym0 := sym0Init
  let mut part0 := part0Init
  if isWide then
    let words := if fastHasSub op ".128" then 4 else 2
    for w in [1:words] do
      let (s', p') := eraseBflyReg sym0 part0 (dstIdx + w)
      sym0 := s'; part0 := p'
  if !fullWarp || isWide || !isPureLaneIndepOp base then
    return { post with bflySym := sym0, bflyPartner := part0 }
  let srcStart := off + 1 + skipPredPrefix ops (off + 1)
  if srcStart ≥ ops.size then
    return { post with bflySym := sym0, bflyPartner := part0 }
  -- Check for a butterfly combine `(src, SHFL.BFLY(src, dist))`
  let mut newSym : Option Nat := none
  if isBflyCombineOp base then
    let mut srcRIdxs : Array Nat := #[]
    for j in [srcStart:ops.size] do
      if let some (.r rIdx) := parseSassReg (stripArithWrap ops[j]!) then
        srcRIdxs := srcRIdxs.push rIdx
    for aIdx in srcRIdxs do
      if let some (origIdx, dist) := pre.bflyPartner.get? aIdx then
        if srcRIdxs.any (· == origIdx) then
          newSym := some (getRegBflySym pre origIdx ||| dist)
          break
  let finalSym : Nat :=
    match newSym with
    | some m => m &&& 0x1f
    | none => Id.run do
        let mut m := 0x1f
        for j in [srcStart:ops.size] do
          m := m &&& getOpBflySym pre ops[j]!
        return m
  let sym1 := if finalSym == 0 then sym0 else sym0.insert dstIdx finalSym
  return { post with bflySym := sym1, bflyPartner := part0 }

/-- Soundly erase all leading writable predicate destinations (`P0..P6`/`UP0..UP6`) in `ops`. -/
private def eraseLeadingPredDsts (st : SassState) (ops : Array String) : SassState := Id.run do
  let off := skipPredPrefix ops 0
  let mut s := st
  for j in [0:off] do
    if let some (_, isUnif, idx) := parsePredToken ops[j]! then
      if idx < 7 then
        s := if isUnif then { s with upVals := s.upVals.erase idx }
             else { s with pMasks := s.pMasks.erase idx }
  return s

/-- Step abstract SASS state over one instruction (pure register/predicate update). -/
private def stepSassStateCore (st : SassState) (ins : SassInstr)
    (tidY : UInt32 := 0) (warpId : UInt32 := 0) : SassState := Id.run do
  let op := ins.opcode
  let base := ins.baseOp
  let ops := ins.operands
  -- Distinguish statically-false guard (no-op) from unknown guard (must soundly invalidate dst!).
  let gMask : Nat ← match st.evalGuardMask ins.guard with
    | some 0 => return st
    | some m => pure m
    | none =>
        -- Unknown predicate: soundly invalidate any destination register/predicate so stale values never leak.
        if base == "STL" then
          return { st with localMem := {} }
        if base == "SYNCS" || base == "USETMAXREG" then
          let s0 := if base == "SYNCS" then { st with sttmPending := false } else st
          return eraseLeadingPredDsts s0 ops
        if base == "SHFL" then
          let mut s1 := st
          if ops.size ≥ 1 then
            if let some (_, isUnif, idx) := parsePredToken ops[0]! then
              if !isUnif && idx < 7 then s1 := { s1 with pMasks := s1.pMasks.erase idx }
          if ops.size ≥ 2 then
            if let some dst := parseSassReg ops[1]! then s1 := invalidateDst s1 dst false
          return s1
        if !isNonRegWriteOp base && ops.size ≥ 1 then
          let mut s1 := eraseLeadingPredDsts st ops
          let off := skipPredPrefix ops 0
          if ops.size > off then
            if let some dst := parseSassReg ops[off]! then
              let is64 := fastHasSub op ".64" || fastHasSub op ".WIDE" || base == "CS2R"
              s1 := invalidateDst s1 dst is64
          return s1
        return st
  let setDst (s : SassState) (dst : SassReg) (v : SassVal) : SassState :=
    s.setRegMasked dst gMask v
  let setDstPair (s : SassState) (dst : SassReg) (lo hi : SassVal) : SassState :=
    let s1 := setDst s dst lo
    match nextReg? dst with
    | some hiReg => setDst s1 hiReg hi
    | none       => s1
  -- Special register reads: S2R / S2UR / CS2R
  if base == "CS2R" then
    if ops.size ≥ 2 then
      if let some dst := parseSassReg ops[0]! then
        if trimStr ops[1]! == "SRZ" then
          return setDstPair st dst (.unif 0 false) (.unif 0 false)
        return invalidateDst st dst true
    return st
  if base == "S2R" || base == "S2UR" then
    if ops.size ≥ 2 then
      if let some dst := parseSassReg ops[0]! then
        let sr := trimStr ops[1]!
        let val : SassVal :=
          if sr == "SR_TID.X" || sr == "SR_LANEID" then
            .vec (Array.ofFn fun (i : Fin 32) => UInt32.ofNat i.val) false
          else if sr == "SR_TID.Y" then
            .unif tidY false
          else if sr == "SR_WARPID" then
            .unif warpId false
          else if sr == "SR_TID.Z" || fastHasSub sr "SR_CTAID" || sr == "SR_CgaCtaId" ||
                  sr == "SR_SWINHI" || sr == "SR_TID" || sr == "SRZ" then
            .unif 0 false
          else
            .unknown
        return setDst st dst val
    return st
  -- Track Blackwell `STTM` -> `FENCE.VIEW.ASYNC.T` / sync ordering for TMEM wait-hazard auditing
  if base == "STTM" then
    return { st with sttmPending := true }
  if base == "FENCE" || base == "MEMBAR" || base == "SYNCS" || base == "DEPBAR" ||
     base == "BAR" || base == "UTCBAR" || base == "WARPSYNC" then
    let s0 := { st with sttmPending := false }
    -- `SYNCS.PHASECHK Pdst, [addr], phase` writes a predicate destination; soundly erase it.
    return if base == "SYNCS" then eraseLeadingPredDsts s0 ops else s0
  -- `USETMAXREG.TRY_ALLOC.CTAPOOL UP1, 0x90` writes a uniform predicate; soundly erase it.
  if base == "USETMAXREG" then
    return eraseLeadingPredDsts st ops
  -- `ELECT Pdst, URdst, Psrc`: Hopper/Blackwell warp-leader election (elects lowest active lane where Psrc holds).
  if base == "ELECT" then
    if ops.size ≥ 3 then
      let srcKb := st.evalPredKb (parsePredToken ops[2]!)
      let effActive := st.activeWarpMask &&& gMask
      let mustTrue := (srcKb.mask &&& srcKb.val).toNat &&& effActive
      let mayTrue := (kb32MayBeTrue srcKb).toNat &&& effActive
      let electedKb : KnownBits32 := Id.run do
        if mayTrue == 0 then return KnownBits32.const 0
        for l in [0:32] do
          if mayTrue.testBit l then
            if mustTrue.testBit l then
              return KnownBits32.const (UInt32.ofNat (1 <<< l))
            else
              return KnownBits32.top
        return KnownBits32.top
      let mut s1 := st.setPredKbMasked ops[0]! gMask electedKb
      if let some dst := parseSassReg ops[1]! then
        s1 := invalidateDst s1 dst false
      return s1
    return eraseLeadingPredDsts st ops
  -- MOV / UMOV / R2UR (handles both `R2UR URd, Rs` and predicated `R2UR Pdst, URd, Rs`)
  if base == "MOV" || base == "UMOV" || base == "R2UR" then
    let off := skipPredPrefix ops 0
    if ops.size ≥ 2 + off then
      if let some dst := parseSassReg ops[off]! then
        let s1 := setDst st dst (st.evalOperand ops[1 + off]!)
        if let .ur idx := dst then
          let kb := st.evalUrKbOperand ops[1 + off]!
          if kb.mask != 0 then return s1.setUrKb idx kb
        return s1
    return st
  -- Constant-bank loads: LDC / LDCU / ULDC (track exact `c[0x0][off]` as 1-param affine)
  if base == "LDC" || base == "LDCU" || base == "ULDC" then
    if ops.size ≥ 2 then
      if let some dst := parseSassReg ops[0]! then
        let srcTok := trimStr ops[1]!
        let pVal : SassVal :=
          if fastHasSub srcTok "c[" &&
             !(fastHasSub srcTok "[R" || fastHasSub srcTok "+R" || fastHasSub srcTok "-R") then
            .affine srcTok (Array.replicate 32 0) (Array.replicate 32 1) true
          else .unknown
        if fastHasSub op ".64" then
          return setDstPair st dst pVal .unknown
        return setDst st dst pVal
    return st
  -- VOTEU.ALL / VOTEU.ANY: `VOTEU.ALL UP0, P0` (3-valued sound; erases UPd when indeterminate)
  if base == "VOTEU" || base == "VOTE" then
    if ops.size ≥ 2 then
      if let some (_, isUnifDst, dstIdx) := parsePredToken ops[0]! then
        if isUnifDst && dstIdx < 7 then
          let kb := st.evalPredKb (parsePredToken ops[1]!)
          let res? : Option Bool :=
            if fastHasSub op ".ALL" then
              if (kb.mask &&& ~~~kb.val) != 0 then some false
              else if kb.mask == 0xffffffff && kb.val == 0xffffffff then some true
              else none
            else if fastHasSub op ".ANY" then
              if (kb.mask &&& kb.val) != 0 then some true
              else if kb.mask == 0xffffffff && kb.val == 0 then some false
              else none
            else none
          return match res? with
            | some b => { st with upVals := st.upVals.insert dstIdx b }
            | none   => { st with upVals := st.upVals.erase dstIdx }
    return eraseLeadingPredDsts st ops
  -- SHFL.{IDX,BFLY,UP,DOWN}: `SHFL.<MODE> Pdst, Rd, Ra, b, c`
  if base == "SHFL" then
    if ops.size ≥ 5 then
      let srcV := st.evalOperand ops[2]!
      let bV := st.evalOperand ops[3]!
      let cV := st.evalOperand ops[4]!
      let mut stOut := st
      -- Compute per-lane `(inBounds, srcLane)` if `b` and `c` are concrete (non-param).
      let laneMap? : Option (Nat × Array Nat) :=
        if bV.isParamBase || cV.isParamBase then none
        else match bV.toVec32, cV.toVec32 with
          | some bv, some cv => Id.run do
              let mut pMask : Nat := 0
              let mut lanes := Array.mkEmpty 32
              for l in [0:32] do
                let (ok, srcL) := evalSassShflLane op l bv[l]! cv[l]!
                if ok then pMask := pMask ||| (1 <<< l)
                lanes := lanes.push srcL
              return some (pMask, lanes)
          | _, _ => none
      -- Update optional in-bounds predicate destination `ops[0]`.
      stOut := stOut.setPredMasked ops[0]! gMask (laneMap?.map Prod.fst)
      -- Update destination register `ops[1]`.
      if let some dst := parseSassReg ops[1]! then
        let res : SassVal :=
          match srcV with
          | .unif v pb => .unif v pb
          | .vec a pb =>
              match laneMap? with
              | some (_, lanes) =>
                  if a.size == 32 then
                    .vec (Array.ofFn fun (i : Fin 32) => a[lanes[i.val]!]!) pb
                  else .unknown
              | none => .unknown
          | .affine pn baseA coeffA pb =>
              match laneMap? with
              | some (_, lanes) =>
                  if baseA.size == 32 && coeffA.size == 32 then
                    .affine pn
                      (Array.ofFn fun (i : Fin 32) => baseA[lanes[i.val]!]!)
                      (Array.ofFn fun (i : Fin 32) => coeffA[lanes[i.val]!]!)
                      pb
                  else .unknown
              | none => .unknown
          | .unknown => .unknown
        return setDst stOut dst res
      return stOut
    return st
  -- IMAD / UIMAD (covers IMAD, IMAD.MOV.U32, IMAD.SHL.U32, IMAD.IADD, IMAD.WIDE, IMAD.HI[.U32])
  if base == "IMAD" || base == "UIMAD" then
    if ops.size ≥ 4 then
      if let some dst := parseSassReg ops[0]! then
        let a := st.evalOperand ops[1]!
        let b := st.evalOperand ops[2]!
        let c := st.evalOperand ops[3]!
        if fastHasSub op ".HI" then
          if a.isParamBase || b.isParamBase || c.isParamBase then
            return setDst st dst .unknown
          let isU := fastHasSub op ".U32"
          return setDst st dst (SassVal.mapTernary (fun x y z => evalImadHiU32 x y z isU) a b c)
        let res := SassVal.add (SassVal.mul a b) c
        let s1 := setDst st dst res
        if fastHasSub op ".WIDE" then
          match nextReg? dst with
          | some hi => return s1.setReg hi .unknown
          | none    => return s1
        return s1
    return st
  -- IADD / UIADD / VIADD / UVIADD (2-input integer add, including Blackwell VIADD)
  if base == "IADD" || base == "UIADD" || base == "VIADD" || base == "UVIADD" then
    if ops.size ≥ 3 then
      if let some dst := parseSassReg ops[0]! then
        let s1 := setDst st dst (SassVal.add (st.evalOperand ops[1]!) (st.evalOperand ops[2]!))
        if let .ur idx := dst then
          let kb := kb32Add (st.evalUrKbOperand ops[1]!) (st.evalUrKbOperand ops[2]!)
          if kb.mask != 0 then return s1.setUrKb idx kb
        return s1
    return st
  -- IADD3 / UIADD3 (3-input; carry-in `.X` is conservative `.unknown`; skip 0..2 carry-out preds;
  -- handles 64-bit uniform pair add `UIADD3.64 URd, URa, URb, URc` used by Hopper `HGMMA` descriptors)
  if base == "IADD3" || base == "UIADD3" then
    if ops.size ≥ 4 then
      if let some dst := parseSassReg ops[0]! then
        if fastHasSub op ".X" then return setDst st dst .unknown
        let off := skipPredPrefix ops 1
        if ops.size ≥ 4 + off then
          let a := st.evalOperand ops[1 + off]!
          let b := st.evalOperand ops[2 + off]!
          let c := st.evalOperand ops[3 + off]!
          let mut s1 := setDst st dst (SassVal.add (SassVal.add a b) c)
          if let .ur idx := dst then
            let ka := st.evalUrKbOperand ops[1 + off]!
            let kb := st.evalUrKbOperand ops[2 + off]!
            let kc := st.evalUrKbOperand ops[3 + off]!
            let ksum := kb32Add (kb32Add ka kb) kc
            if ksum.mask != 0 then s1 := s1.setUrKb idx ksum
            if fastHasSub op ".64" then
              let evalHiKb (tok : String) : KnownBits32 :=
                let s := trimStr tok
                if s == "URZ" || s == "RZ" || s == "0" || s == "0x0" then KnownBits32.const 0
                else match parseSassReg s with
                  | some (.ur k) => st.getUrKb (k + 1)
                  | some .urz | some .rz => KnownBits32.const 0
                  | _ => KnownBits32.top
              let evalHiVal (tok : String) : SassVal :=
                let s := trimStr tok
                if s == "URZ" || s == "RZ" || s == "0" || s == "0x0" then .unif 0 false
                else match parseSassReg s with
                  | some (.ur k) => st.getReg (.ur (k + 1))
                  | some .urz | some .rz => .unif 0 false
                  | _ => .unknown
              let ha := evalHiKb ops[1 + off]!
              let hb := evalHiKb ops[2 + off]!
              let hc := evalHiKb ops[3 + off]!
              let hiKb := kb32Add64Hi ka kb kc ha hb hc
              let hiVal : SassVal :=
                match a, b, c, evalHiVal ops[1 + off]!, evalHiVal ops[2 + off]!, evalHiVal ops[3 + off]! with
                | .unif va false, .unif vb false, .unif vc false,
                  .unif vha false, .unif vhb false, .unif vhc false =>
                    let carry : UInt32 := UInt32.ofNat ((va.toNat + vb.toNat + vc.toNat) / 4294967296)
                    .unif (vha + vhb + vhc + carry) false
                | _, _, _, _, _, _ => .unknown
              s1 := setDst s1 (.ur (idx + 1)) hiVal
              if hiKb.mask != 0 then s1 := s1.setUrKb (idx + 1) hiKb
          return s1
    return st
  -- LEA / ULEA:
  --   non-HI: `LEA Rd, [P0,] Ra, Rb, immShift` => `(Ra <<< immShift) + Rb`
  --   .HI 5-op: `LEA.HI Rd, [P0,] Ra, Rb, Rc, immShift` => `(Ra >>> (32 - immShift)) + (Rc <<< immShift) + Rb`
  --   .HI 4-op: `LEA.HI[.SX32] Rd, [P0,] Ra, Rb, immShift` => `(asr/lsr Ra (32 - immShift)) + Rb`
  if base == "LEA" || base == "ULEA" then
    if ops.size ≥ 4 then
      if let some dst := parseSassReg ops[0]! then
        let off := skipPredPrefix ops 1
        if fastHasSub op ".HI" then
          if ops.size ≥ 5 + off then
            let a := st.evalOperand ops[1 + off]!
            let b := st.evalOperand ops[2 + off]!
            let c := st.evalOperand ops[3 + off]!
            match parseSassInt ops[4 + off]! with
            | some sh =>
                let s := sh.toNat % 32
                let res := SassVal.mapTernary (fun va vb vc =>
                  let loCarry := if s == 0 then 0 else va >>> UInt32.ofNat (32 - s)
                  let hiShift := vc <<< UInt32.ofNat s
                  loCarry + hiShift + vb) a b c
                return setDst st dst res
            | none =>
                return setDst st dst .unknown
          else if ops.size == 4 + off then
            let a := st.evalOperand ops[1 + off]!
            let b := st.evalOperand ops[2 + off]!
            let isSx := fastHasSub op ".SX32"
            match parseSassInt ops[3 + off]! with
            | some sh =>
                let s := sh.toNat % 32
                let res := SassVal.mapBinary (fun va vb =>
                  let hiPart :=
                    if s == 0 then 0
                    else if isSx then asrU32 va (32 - s)
                    else va >>> UInt32.ofNat (32 - s)
                  hiPart + vb) a b
                return setDst st dst res
            | none =>
                return setDst st dst .unknown
        else if ops.size ≥ 4 + off then
          let a := st.evalOperand ops[1 + off]!
          let b := st.evalOperand ops[2 + off]!
          match parseSassInt ops[3 + off]! with
          | some sh =>
              let shNat := sh.toNat % 32
              let shU := UInt32.ofNat shNat
              let s1 := setDst st dst (SassVal.add (a.shlConst shU) b)
              if let .ur idx := dst then
                let ka := kb32Shl (st.evalUrKbOperand ops[1 + off]!) shNat
                let kb := st.evalUrKbOperand ops[2 + off]!
                let kres := kb32Add ka kb
                if kres.mask != 0 then return s1.setUrKb idx kres
              return s1
          | none =>
              return setDst st dst .unknown
    return st
  -- PRMT / UPRMT: default byte permute `PRMT Rd, Ra, sel, Rb`
  if base == "PRMT" || base == "UPRMT" then
    if ops.size ≥ 4 then
      if let some dst := parseSassReg ops[0]! then
        if fastHasSub op ".F4E" || fastHasSub op ".B4E" || fastHasSub op ".RC8" ||
           fastHasSub op ".ECL" || fastHasSub op ".ECR" || fastHasSub op ".RC16" then
          return setDst st dst .unknown
        let a := st.evalOperand ops[1]!
        let sel := st.evalOperand ops[2]!
        let b := st.evalOperand ops[3]!
        return setDst st dst (SassVal.mapTernary (fun va vs vb => evalPrmtU32 va vb vs) a sel b)
    return st
  -- SGXT / USGXT: bitfield sign/zero extend `SGXT[.U32] Rd, Ra, width`
  if base == "SGXT" || base == "USGXT" then
    if ops.size ≥ 3 then
      if let some dst := parseSassReg ops[0]! then
        let a := st.evalOperand ops[1]!
        let w := st.evalOperand ops[2]!
        let isU := fastHasSub op ".U32"
        return setDst st dst (SassVal.mapBinary (fun va vw => evalSgxtU32 va vw isU) a w)
    return st
  -- BFE / UBFE: bitfield extract `BFE[.U32] Rd, Ra, posLen`
  if base == "BFE" || base == "UBFE" then
    if ops.size ≥ 3 then
      if let some dst := parseSassReg ops[0]! then
        let a := st.evalOperand ops[1]!
        let desc := st.evalOperand ops[2]!
        let isU := fastHasSub op ".U32"
        return setDst st dst (SassVal.mapBinary (fun va vd => evalBfeU32 va vd isU) a desc)
    return st
  -- VIMNMX / IMNMX: integer min/max (`!PT` selects min, `PT` selects max)
  if base == "VIMNMX" || base == "IMNMX" then
    if ops.size ≥ 4 then
      if let some dst := parseSassReg ops[0]! then
        let off := skipPredPrefix ops 1
        if ops.size ≥ 4 + off then
          let a := st.evalOperand ops[1 + off]!
          let b := st.evalOperand ops[2 + off]!
          let isU := fastHasSub op ".U32"
          match parsePredToken ops[3 + off]! with
          | some (neg, _, 7) =>
              -- `!PT` => min, `PT` => max
              let res := SassVal.mapBinary (fun x y =>
                let lt := if isU then x < y else x.toInt32 < y.toInt32
                if neg then (if lt then x else y) else (if lt then y else x)) a b
              return setDst st dst res
          | _ => return setDst st dst .unknown
    return st
  -- LOP3 / ULOP3: `LOP3.LUT [Pdst,] Rd, Ra, Rb, Rc, immLut, !PT`
  if base == "LOP3" || base == "ULOP3" then
    let off := skipPredPrefix ops 0
    if ops.size ≥ 5 + off then
      let a := st.evalOperand ops[1 + off]!
      let b := st.evalOperand ops[2 + off]!
      let c := st.evalOperand ops[3 + off]!
      let res : SassVal :=
        match parseSassInt ops[4 + off]! with
        | some lutInt =>
            let lut := UInt8.ofNat (lutInt.toNat % 256)
            SassVal.mapTernary (fun x y z => evalLop3U32 x y z lut) a b c
        | none => .unknown
      let mut s1 := st
      if let some dst := parseSassReg ops[off]! then
        s1 := setDst s1 dst res
        if let .ur idx := dst then
          if let some lutInt := parseSassInt ops[4 + off]! then
            let lut := UInt8.ofNat (lutInt.toNat % 256)
            let kb := evalLop3Kb32
              (st.evalUrKbOperand ops[1 + off]!)
              (st.evalUrKbOperand ops[2 + off]!)
              (st.evalUrKbOperand ops[3 + off]!) lut
            if kb.mask != 0 then s1 := s1.setUrKb idx kb
      if off ≥ 1 then
        let pm? : Option Nat :=
          if res.isParamBase then none
          else res.toVec32.map fun rv => Id.run do
            let mut pm : Nat := 0
            for l in [0:32] do
              if rv[l]! != (0 : UInt32) then pm := pm ||| (1 <<< l)
            return pm
        s1 := s1.setPredMasked ops[0]! gMask pm?
      return s1
    return st
  -- SHF / USHF: funnel shift `SHF.L.U32 Rd, Ra, sh, Rb` / `SHF.R.U32.HI Rd, Ra, sh, Rb`
  if base == "SHF" || base == "USHF" then
    if ops.size ≥ 4 then
      if let some dst := parseSassReg ops[0]! then
        let lo := st.evalOperand ops[1]!
        let shv := st.evalOperand ops[2]!
        let hi := st.evalOperand ops[3]!
        if fastHasSub op ".L." then
          if !fastHasSub op ".HI" then
            if let .unif sh false := shv then
              let shNat := sh.toNat % 32
              let s1 := setDst st dst (lo.shlConst (UInt32.ofNat shNat))
              if let .ur idx := dst then
                let kb := kb32Shl (st.evalUrKbOperand ops[1]!) shNat
                if kb.mask != 0 then return s1.setUrKb idx kb
              return s1
          let res := SassVal.mapTernary (fun a sh b =>
            let s := sh.toNat % 32
            if fastHasSub op ".HI" then
              if s == 0 then b else (b <<< UInt32.ofNat s) ||| (a >>> UInt32.ofNat (32 - s))
            else
              a <<< UInt32.ofNat s) lo shv hi
          return setDst st dst res
        else if fastHasSub op ".R." then
          let isSigned := fastHasSub op ".S32"
          let res := SassVal.mapTernary (fun a sh b =>
            let s := sh.toNat % 32
            if fastHasSub op ".HI" then
              if isSigned then asrU32 b s else b >>> UInt32.ofNat s
            else
              if s == 0 then a else (a >>> UInt32.ofNat s) ||| (b <<< UInt32.ofNat (32 - s))) lo shv hi
          let s1 := setDst st dst res
          if !isSigned && fastHasSub op ".HI" then
            if let .ur idx := dst then
              if let .unif sh false := shv then
                let kb := kb32Shr (st.evalUrKbOperand ops[3]!) (sh.toNat % 32)
                if kb.mask != 0 then return s1.setUrKb idx kb
          return s1
    return st
  -- SEL / USEL: `SEL Rd, Ra, Rb, P0`
  if base == "SEL" || base == "USEL" then
    if ops.size ≥ 4 then
      if let some dst := parseSassReg ops[0]! then
        let va := st.evalOperand ops[1]!
        let vb := st.evalOperand ops[2]!
        let pMask := st.guardMask (parsePredToken ops[3]!)
        match va.toVec32, vb.toVec32 with
        | some aa, some bb =>
            let merged := Id.run do
              let mut out := Array.mkEmpty 32
              for i in [0:32] do
                out := out.push (if pMask.testBit i then aa[i]! else bb[i]!)
              return out
            return setDst st dst (.vec merged (va.isParamBase || vb.isParamBase))
        | _, _ => return setDst st dst .unknown
    return st
  -- STL / LDL: local-memory stack-slot forwarding for spilled 32/64/128-bit registers (`[R1+off]`)
  if base == "STL" then
    if ops.size ≥ 2 then
      let isSubWord := fastHasSub op ".U8" || fastHasSub op ".S8" || fastHasSub op ".U16" || fastHasSub op ".S16"
      let words : Nat :=
        if fastHasSub op ".128" then 4 else if fastHasSub op ".64" then 2 else 1
      match evalLocalSlot? st ops[0]! with
      | some off =>
          let mut lm := st.localMem
          if isSubWord then
            lm := lm.erase (off - off % 4)
          else if gMask == fullWarpMask32 then
            match parseSassReg ops[1]! with
            | some (SassReg.r rIdx) =>
                for w in [0:words] do
                  lm := lm.insert (off + 4 * w) (st.getReg (.r (rIdx + w)))
            | _ =>
                if words == 1 then lm := lm.insert off (st.evalOperand ops[1]!)
                else for w in [0:words] do lm := lm.erase (off + 4 * w)
          else
            for w in [0:words] do lm := lm.erase (off + 4 * w)
          return { st with localMem := lm }
      | none =>
          return { st with localMem := {} }
    return st
  if base == "LDL" then
    if ops.size ≥ 2 then
      if let some dst := parseSassReg ops[0]! then
        let isSubWord := fastHasSub op ".U8" || fastHasSub op ".S8" || fastHasSub op ".U16" || fastHasSub op ".S16"
        if isSubWord then return invalidateDst st dst false
        let words : Nat :=
          if fastHasSub op ".128" then 4 else if fastHasSub op ".64" then 2 else 1
        match evalLocalSlot? st ops[1]! with
        | some off =>
            match dst with
            | .r rIdx =>
                let mut s1 := st
                for w in [0:words] do
                  s1 := setDst s1 (.r (rIdx + w)) (st.localMem.getD (off + 4 * w) .unknown)
                return s1
            | _ => return invalidateDst st dst (words ≥ 2)
        | none =>
            match dst with
            | .r rIdx =>
                let mut s1 := st
                for w in [0:words] do s1 := s1.setReg (.r (rIdx + w)) .unknown
                return s1
            | _ => return invalidateDst st dst (words ≥ 2)
    return st
  -- VIADDMNMX: `VIADDMNMX[.U32] Rd, Ra, Rb, Rc, [!PT|PT]` => min/max(Ra + Rb, Rc)
  if base == "VIADDMNMX" then
    if ops.size ≥ 5 then
      if let some dst := parseSassReg ops[0]! then
        let off := skipPredPrefix ops 1
        if ops.size ≥ 5 + off then
          let a := st.evalOperand ops[1 + off]!
          let b := st.evalOperand ops[2 + off]!
          let c := st.evalOperand ops[3 + off]!
          let isU := fastHasSub op ".U32"
          match parsePredToken ops[4 + off]! with
          | some (neg, _, 7) =>
              let res := SassVal.mapTernary (fun x y z =>
                let s := x + y
                let lt := if isU then s < z else s.toInt32 < z.toInt32
                if neg then (if lt then s else z) else (if lt then z else s)) a b c
              return setDst st dst res
          | _ => return setDst st dst .unknown
    return st
  -- POPC: 32-bit population count `POPC Rd, Ra`
  if base == "POPC" then
    if ops.size ≥ 2 then
      if let some dst := parseSassReg ops[0]! then
        return setDst st dst ((st.evalOperand ops[1]!).mapUnary popcU32)
    return st
  -- FLO / UFLO: find leading one `FLO[.U32][.SH] Rd, Ra`
  if base == "FLO" || base == "UFLO" then
    if ops.size ≥ 2 then
      if let some dst := parseSassReg ops[0]! then
        let isU := fastHasSub op ".U32"
        let isSh := fastHasSub op ".SH"
        return setDst st dst ((st.evalOperand ops[1]!).mapUnary (fun x => evalFloU32 x isU isSh))
    return st
  -- REDUX / CREDUX: warp-wide reduction from vector `Ra` into uniform `URd`
  if base == "REDUX" || base == "CREDUX" then
    if ops.size ≥ 2 then
      if let some dst := parseSassReg ops[0]! then
        let srcV := st.evalOperand ops[1]!
        if srcV.isParamBase then return setDst st dst .unknown
        match srcV.toVec32 with
        | some av =>
            let isSigned := fastHasSub op ".S32"
            let res? : Option UInt32 :=
              if fastHasSub op ".AND" then some (av.foldl (· &&& ·) 0xffffffff)
              else if fastHasSub op ".OR" then some (av.foldl (· ||| ·) 0)
              else if fastHasSub op ".XOR" then some (av.foldl (· ^^^ ·) 0)
              else if fastHasSub op ".SUM" || fastHasSub op ".ADD" then some (av.foldl (· + ·) 0)
              else if fastHasSub op ".MIN" then
                some (av.foldl (fun acc x =>
                  if (if isSigned then x.toInt32 < acc.toInt32 else x < acc) then x else acc) av[0]!)
              else if fastHasSub op ".MAX" then
                some (av.foldl (fun acc x =>
                  if (if isSigned then x.toInt32 > acc.toInt32 else x > acc) then x else acc) av[0]!)
              else none
            match res? with
            | some r => return setDst st dst (.unif r false)
            | none   => return setDst st dst .unknown
        | none => return setDst st dst .unknown
    return st
  -- PLOP3 / UPLOP3: `PLOP3.LUT Pdst0, Pdst1, Pa, Pb, Pc, immLut0, immLut1` (exact 3-valued KnownBits32)
  if base == "PLOP3" || base == "UPLOP3" then
    if ops.size ≥ 6 then
      let ka := st.evalPredKb (parsePredToken ops[2]!)
      let kb := st.evalPredKb (parsePredToken ops[3]!)
      let kc := st.evalPredKb (parsePredToken ops[4]!)
      let evalLut (lutTok : String) : KnownBits32 :=
        match parseSassInt lutTok with
        | some li => evalLop3Kb32 ka kb kc (UInt8.ofNat (li.toNat % 256))
        | none    => KnownBits32.top
      let s1 := st.setPredKbMasked ops[0]! gMask (evalLut ops[5]!)
      return if ops.size ≥ 7 then s1.setPredKbMasked ops[1]! gMask (evalLut ops[6]!) else s1
    return eraseLeadingPredDsts st ops
  -- ISETP / UISETP: 3-valued KnownBits32 predicate tracking with `.AND`/`.OR`/`.XOR` combiner
  -- Preserves known-true lanes across `ISETP.*.OR` and known-false lanes across `ISETP.*.AND`
  -- even when the comparison operands are runtime-unknown.
  if base == "ISETP" || base == "UISETP" then
    if ops.size ≥ 4 then
      let va := st.evalOperand ops[2]!
      let vb := st.evalOperand ops[3]!
      let cmpKb : KnownBits32 :=
        if fastHasSub op ".EX" then KnownBits32.top
        else match evalIsetpMask op va vb with
          | some m => KnownBits32.const (UInt32.ofNat m)
          | none   => KnownBits32.top
      let combKb : KnownBits32 :=
        if ops.size ≥ 5 then st.evalPredKb (parsePredToken ops[4]!)
        else KnownBits32.const 0xffffffff
      let combLut : UInt8 :=
        if fastHasSub op ".OR" then 0xfc
        else if fastHasSub op ".XOR" then 0x3c
        else 0xc0
      let p0Kb := evalLop3Kb32 cmpKb combKb (KnownBits32.const 0) combLut
      let p1Kb := evalLop3Kb32 (kb32Not cmpKb) combKb (KnownBits32.const 0) combLut
      let s1 := st.setPredKbMasked ops[0]! gMask p0Kb
      return s1.setPredKbMasked ops[1]! gMask p1Kb
    return eraseLeadingPredDsts st ops
  -- Any other instruction writing leading predicate(s) or a vector/uniform destination register invalidates them
  if !isNonRegWriteOp base then
    let mut s1 := eraseLeadingPredDsts st ops
    let off := skipPredPrefix ops 0
    if ops.size > off then
      if let some dst := parseSassReg ops[off]! then
        let is64 := fastHasSub op ".64" || fastHasSub op ".128" || fastHasSub op ".WIDE"
        s1 := invalidateDst s1 dst is64
    return s1
  return st

private def stepSassState (st : SassState) (ins : SassInstr)
    (tidY : UInt32 := 0) (warpId : UInt32 := 0) : SassState :=
  let post := stepSassStateCore st ins tidY warpId
  stepBflySym st post ins

/-! ### 5. Function Splitter & Loop Detector -/

/-- Parse `EF_CUDA_SM<N>` architecture tag from an `nvdisasm` `.headerflags` line. -/
private def parseNvdisasmArch? (line : String) : Option String := Id.run do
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
private def parseNvdisasmSection? (t : String) : Option (Option String) := Id.run do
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

/-- Split a `cuobjdump --dump-sass` / `nvdisasm` dump into `(arch, funcName, lines)`. -/
def splitSassFunctions (text : String) : Array (String × String × Array String) := Id.run do
  let rawLines := fastSplitLines text
  let mut curArch := "sm_90a"
  let mut fnArch := "sm_90a"
  let mut curName : Option String := none
  let mut curBody : Array String := #[]
  let mut out : Array (String × String × Array String) := #[]
  for ln in rawLines do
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
      curBody := #[]
    else if let some secName? := parseNvdisasmSection? t then
      if let some nm := curName then
        if !curBody.isEmpty then out := out.push (fnArch, nm, curBody)
      fnArch := curArch
      curName := secName?
      curBody := #[]
    else if curName.isSome then
      curBody := curBody.push ln
    else if (parseLeadingPc t).isSome then
      -- Bare nvdisasm snippet without `Function :` or `.section .text.` header
      fnArch := curArch
      curName := some "sass_kernel"
      curBody := #[ln]
  if let some nm := curName then
    if !curBody.isEmpty then out := out.push (fnArch, nm, curBody)
  return out

/-- Resolve a SASS `BRA` target token: either a hex/decimal PC (`0x1a0`) from `cuobjdump`,
    or a symbolic label (`.L_x_12` / `` `(.L_x_12) ``) from `nvdisasm`. -/
private def resolveBranchTarget? (labelToPc : Std.HashMap String Nat) (rawTok : String) : Option Nat := Id.run do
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
private def detectSassLoops (instrs : Array SassInstr) (labelToPc : Std.HashMap String Nat := {}) :
    Array (Nat × Nat) := Id.run do
  let mut loops : Array (Nat × Nat) := #[]
  for ins in instrs do
    if ins.baseOp == "BRA" && ins.operands.size ≥ 1 then
      let targetTok := ins.operands[ins.operands.size - 1]!
      if let some tgt := resolveBranchTarget? labelToPc targetTok then
        if tgt ≤ ins.pc then
          loops := loops.push (tgt, ins.pc)
  return loops

private def pcInLoop (loops : Array (Nat × Nat)) (pc : Nat) : Bool :=
  loops.any fun (lo, hi) => lo ≤ pc && pc ≤ hi

/-! ### 5.5. Basic-Block CFG, Sound Join & Dead-Branch Pruning -/

/-- Sound lattice join of two abstract `SassState`s at a CFG merge point:
    entries agreeing across both predecessors survive; differing or missing entries drop to `.unknown`. -/
private def joinSassState (s1 s2 : SassState) : SassState := Id.run do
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
private def mergeIntoOpt (cur : Option SassState) (inc : SassState) : Option SassState :=
  match cur with
  | none    => some inc
  | some s0 => some (joinSassState s0 inc)

/-- Extract `(targetPc?, hasFallthrough, condPred?, isIndirect)` for a block terminator
    (`BRA`/`BRX`/`BRXU`/`EXIT`/`RET`). -/
private def analyzeTerminator (labelToPc : Std.HashMap String Nat) (ins : SassInstr) :
    Option (Option Nat × Bool × Option (Bool × Bool × Nat) × Bool) :=
  let b := ins.baseOp
  if b == "EXIT" || b == "RET" then
    let cond? := ins.guard
    some (none, cond?.isSome, cond?, false)
  else if b == "BRX" || b == "BRXU" then
    -- Indirect switch jump table (`BRX R10 -0x6570` / `BRXU UR4 -0x1f0`).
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
private def refineBranchEdge (st : SassState) (pred? : Option (Bool × Bool × Nat))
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

private def preserveNonZeroMask (baseMask : Nat) (s : SassState) : SassState :=
  if s.activeWarpMask == 0 then { s with activeWarpMask := baseMask } else s

/-- Split a SASS instruction array into basic blocks `(blocks, pcToBlockIdx)` at `BRA` targets
    and immediately after `BRA`/`EXIT`/`RET` terminators. -/
private def buildSassBlocks (instrs : Array SassInstr) (labelToPc : Std.HashMap String Nat := {}) :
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

/-- Resolve a `SassVal` to concrete 32-lane addresses `(addrsU32, isUniformAddr)` when either
    concrete or uniform-coefficient affine (uniform constant-bank base offset). -/
private def resolveConcreteAddr? (mask : Nat) (aval : SassVal) : Option (Array UInt32 × Bool) :=
  match aval with
  | .unif v _ => some (Array.replicate 32 v, true)
  | .vec a _  => if a.size == 32 then some (a, SassVal.uniformOnMask mask a) else none
  | .affine _ base coeff _ =>
      if base.size == 32 && coeff.size == 32 && SassVal.uniformOnMask mask coeff then
        some (base, SassVal.uniformOnMask mask base)
      else none
  | .unknown => none

/-- Concrete SMEM site evaluation shared across Pass 0, multi-iteration loop IV checks,
    and non-zero `(tid.y, warpid)` probes. -/
private structure ConcreteSmemEval where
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

@[inline] private def effectiveSmemMask (st : SassState) (ins : SassInstr) (width : AccessWidth) : Nat :=
  let rawMask := st.guardMask ins.guard &&& st.activeWarpMask
  match width with
  | .ldmatrix_x1 => rawMask &&& 0xff
  | .ldmatrix_x2 => rawMask &&& 0xffff
  | _ => rawMask

private def evalSmemSiteConcrete (st : SassState) (ins : SassInstr)
    (kind : AccessKind) (width : AccessWidth) : Option ConcreteSmemEval := Id.run do
  let some addrTok := ins.operands.find? (fun tok => fastHasSub tok "[") | return none
  let mask := effectiveSmemMask st ins width
  let actLanes := popcount32 mask
  let aval := evalMemAddr st addrTok
  let some (addrsU32, isUnifAddr) := resolveConcreteAddr? mask aval | return none
  let addrsNat := addrsU32.map UInt32.toNat
  let (bcf0, mw0, ex0) := fastMaskedBankStatsArr kind width mask addrsNat
  let hasUnknownGuard := ins.guard.isSome && (st.evalGuardMask ins.guard).isNone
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
private def advanceLoopHeaderState (hdrSt latchSt : SassState) : Option SassState := Id.run do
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
private def mergeSecondarySiteEval (sites : Array SassSiteResult)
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
private def parseSassGpuArch (s : String) : Option GpuArch :=
  let lo := s.toLower
  if fastHasSub lo "sm_80" || lo == "sm80" then some .sm80
  else if fastHasSub lo "sm_86" || fastHasSub lo "sm_87" || lo == "sm86" then some .sm86
  else if fastHasSub lo "sm_89" || lo == "sm89" then some .sm89
  else if fastHasSub lo "sm_90" || lo == "sm90" then some .sm90
  else if fastHasSub lo "sm_103" || lo == "sm103" then some .sm103
  else if fastHasSub lo "sm_100" || lo == "sm100" then some .sm100
  else if fastHasSub lo "sm_120" || fastHasSub lo "sm_121" || lo == "sm120" then some .sm120
  else none

/-- Evaluate known-bits of a SASS `[...]` uniform address expression (`[UR4]`, `[UR4+0x100]`, `tmem[UR4+0x40]`). -/
private def evalMemAddrKb32 (st : SassState) (raw : String) : KnownBits32 := Id.run do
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
private def parseGdescUrIdx? (raw : String) : Option Nat := Id.run do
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
    Verified against CUTLASS SM90/SM100 & FlashMLA SASS:
    - `UTMALDG.* [UR_smem], [UR_tmap], ...` -> `("load", 0)`
    - `UTMASTG.* [UR_smem], [UR_tmap]`      -> `("store", 0)`
    - `UBLKCP.S.G [UR_smem], [UR_gmem], sz` -> `("load", 0)`
    - `UBLKCP.G.S [UR_gmem], [UR_smem], sz` -> `("store", 1)` -/
private def classifySassTmaOp (opcode baseOp : String) : Option (String × Nat) :=
  if baseOp == "UTMALDG" then some ("load", 0)
  else if baseOp == "UTMASTG" then some ("store", 0)
  else if baseOp == "UBLKCP" then
    if fastHasSub opcode ".S.G" then some ("load", 0)
    else if fastHasSub opcode ".G.S" then some ("store", 1)
    else none
  else none

/-- Audit a SASS TMA / bulk-copy instruction for architecture support and 16B SMEM alignment. -/
private def auditSassTmaSite (gpuArch? : Option GpuArch) (st : SassState) (ins : SassInstr)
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
private def isSassWgmmaOp (baseOp : String) : Bool :=
  baseOp == "HGMMA" || baseOp == "QGMMA" || baseOp == "IGMMA" || baseOp == "BGMMA" || baseOp == "WGMMA"

/-- Whether `baseOp` is a Blackwell `tcgen05` UMMA / `UTCCP` op consuming 64-bit `UMMA::SmemDescriptor`. -/
private def isSassUmmaDescOp (baseOp : String) : Bool :=
  baseOp == "UTCHMMA" || baseOp == "UTCQMMA" || baseOp == "UTCOMMA" ||
  baseOp == "UTCIMMA" || baseOp == "UTCDMMA" || baseOp == "UTCMMA" || baseOp == "UTCCP"

/-- Audit all `gdesc[UR<n>]` 64-bit matrix descriptors referenced by a Hopper WGMMA or Blackwell UMMA/UTCCP SASS op. -/
private def auditSassDescSites (gpuArch? : Option GpuArch) (st : SassState) (ins : SassInstr) :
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
        errs := errs.push s!"{ins.opcode} tcgen05 UMMA descriptor unsupported on {repr g} (requires Blackwell sm_100a/sm_103a)"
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
private def parseSassTmemSpec (opcode : String) : TmemShape × Nat × TmemPacking :=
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
private def auditSassTmemSites (gpuArch? : Option GpuArch) (st : SassState) (ins : SassInstr) :
    Array SassTmemSiteResult := Id.run do
  let b := ins.baseOp
  let isLdtm := b == "LDTM"
  let isSttm := b == "STTM"
  let isUtccp := b == "UTCCP"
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
        errs := errs.push s!"{ins.opcode} TMEM op unsupported on {repr g} (requires Blackwell sm_100a/sm_103a)"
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

/-! ### 6. Main SASS Kernel & File Auditor -/

/-- Audit one parsed SASS function and produce bank-conflict, parametric, coalescing, and anti-pattern findings. -/
def auditSassFunction (arch name : String) (lines : Array String) (checkGlobal : Bool := false) :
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
  let loops := detectSassLoops instrs labelToPc
  let (blocks, pcToBlk) := buildSassBlocks instrs labelToPc
  let numBlks := blocks.size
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
      let inLoop := pcInLoop loops ins.pc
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
              isSassWgmmaOp b || (isSassUmmaDescOp b && b != "UTCCP") then
        stats := { stats with mmaOps := stats.mmaOps + 1 }
      if (classifySassTmaOp op b).isSome then
        stats := { stats with tmaOps := stats.tmaOps + 1 }
      if b == "LDTM" || b == "STTM" || b == "UTCCP" then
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

      -- Audit Blackwell SM100 TMEM bounds (`LDTM`/`STTM`/`UTCCP`/`UTC*MMA`) & `STTM` -> `UTC*MMA` fence hazards
      if b == "LDTM" || b == "STTM" || isSassUmmaDescOp b then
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
                      let effPeriod := max paramStep (128 / coeffGcd)
                      let analysis := analyzeNvidiaSymbolicParam pname kind width mask evalAt paramStep effPeriod
                      parametricSites := parametricSites.push {
                        pc := ins.pc, opcode := op, kind, accessWidth := width,
                        accessBytes := alignReq, isStore := kind == .store,
                        activeMask := mask, activeLanes := actLanes, inLoop,
                        paramName := analysis.paramName, modulus := analysis.modulus,
                        alignStep := analysis.alignStep, verdict := analysis.verdict,
                        precondition := analysis.precondition,
                        goodResidues := analysis.goodResidues, badResidues := analysis.badResidues,
                        worstWay := analysis.worstWay, worstWitness := analysis.worstWitness,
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
  for blk in blocks do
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
              gBursts := gBursts.insert key (prev.push (off, pcInLoop loops ins.pc))
      -- Flush any burst whose base register (or 64-bit pair high register) is overwritten
      if !isNonRegWriteOp b then
        let offP := skipPredPrefix ins.operands 0
        if ins.operands.size > offP then
          if let some (.r dstIdx) := parseSassReg ins.operands[offP]! then
            let widthRegs : Nat :=
              if fastHasSub op ".128" then 4
              else if fastHasSub op ".64" || fastHasSub op ".WIDE" || b == "CS2R" then 2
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

  -- Static ISA numeric lowering guardrails (hot-loop only, zero-spec, low-noise)
  let nameLo := name.toLower
  let isLegitFp64Name :=
    fastHasSub nameLo "double" || fastHasSub nameLo "fp64" || fastHasSub nameLo "f64" ||
    fastHasSub nameLo "dgemm" || fastHasSub name "Pd" || fastHasSub name "PKd" ||
    fastHasSub name "IdE"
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
  for blk in blocks do
    for ins in blk do
      let deadG := match ins.guard with | some (true, _, 7) => true | _ => false
      if deadG || !pcInLoop loops ins.pc then continue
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
  if hotCalls > 0 then
    warnings := warnings.push s!"NUMERIC-SLOWPATH (hot loop): {hotCalls}x `CALL` slowpath instruction(s) inside detected loop(s)"
  let accFp64Cnt :=
    if !isLegitFp64Name && hotF32ToF64 > 0 && hotFp64Alu > 0 && hotF64ToF32 > 0 then hotFp64Alu else 0
  if accFp64Cnt > 0 then
    warnings := warnings.push s!"ACCIDENTAL-FP64 (hot loop): {accFp64Cnt}x FP64 ALU op(s) with F32->F64->F32 round-trip ({hotF32ToF64} widen, {hotF64ToF32} narrow); check for untyped double literals or double math calls"
  let hotIntDivCnt :=
    if hotMufuRcp64h > 0 && hotI2F > 0 && hotF2I > 0 then hotMufuRcp64h
    else if hotI2F > 0 && hotMufuRcp > 0 && hotF2I > 0 then hotMufuRcp
    else 0
  if hotIntDivCnt > 0 then
    warnings := warnings.push s!"HOT-INT-DIV (hot loop): emulated integer div/rem sequence ({hotI2F} I2F, {hotMufuRcp64h + hotMufuRcp} MUFU.RCP*, {hotF2I} F2I) inside detected loop(s)"
  let hotFp16DevecCnt :=
    if hotFp16Scalar ≥ 4 && hotFp16Packed == 0 then hotFp16Scalar else 0
  if hotFp16DevecCnt > 0 then
    warnings := warnings.push s!"FP16-DEVEC (hot loop): {hotFp16DevecCnt}x scalar FP16 ALU ops (`HADD`/`HMUL`/`HFMA`) with 0 packed `H*2` ops"
  stats := { stats with
    hotNumericSlowpaths := hotCalls,
    hotAccidentalFp64 := accFp64Cnt,
    hotIntDivOps := hotIntDivCnt,
    hotFp16ScalarOps := hotFp16DevecCnt
  }

  return {
    name, arch, totalInstrs := instrs.size,
    sites, parametricSites, globalSites,
    tmaSites, descSites, tmemSites, stats,
    conflictSites, unresolvedSites, errorSites, warnings
  }

/-- Audit all functions in a `cuobjdump --dump-sass` / `nvdisasm` text dump. -/
def auditSassText (text : String) (archOverride : Option String := none)
    (checkGlobal : Bool := false) : Array SassKernelResult := Id.run do
  let funcs := splitSassFunctions text
  let mut out : Array SassKernelResult := #[]
  for (detectedArch, fnName, bodyLines) in funcs do
    let arch := archOverride.getD detectedArch
    out := out.push (auditSassFunction arch fnName bodyLines checkGlobal)
  return out

/-! ### 7. Proof-Carrying Lean 4 Certificate Emission -/

private def sassWidthCtor : AccessWidth → String
  | .b8 => ".b8"
  | .b16 => ".b16"
  | .b32 => ".b32"
  | .b64 => ".b64"
  | .b128 => ".b128"
  | .b256 => ".b256"
  | .ldmatrix_x1 => ".ldmatrix_x1"
  | .ldmatrix_x2 => ".ldmatrix_x2"
  | .ldmatrix_x4 => ".ldmatrix_x4"

private def sassKindCtor : AccessKind → String
  | .load => ".load"
  | .store => ".store"
  | .atomic => ".atomic"

private def sassTmemShapeCtor : TmemShape → String
  | .dp16x64b   => ".dp16x64b"
  | .dp16x32bx2 => ".dp16x32bx2"
  | .dp16x128b  => ".dp16x128b"
  | .dp16x256b  => ".dp16x256b"
  | .dp32x32b   => ".dp32x32b"

private def sassTmemPackingCtor : TmemPacking → String
  | .packed    => ".packed"
  | .sparse16b => ".sparse16b"

/-- Emit a standalone kernel-checkable Lean 4 certificate covering verified SASS SMEM
    bank-conflict-freedom, byte-level write-race-freedom, post-`SHFL.BFLY` idempotent
    broadcast stores, 64-bit WGMMA/UMMA descriptors (`certified` + `verified_hi32`),
    TMA 16-byte SMEM alignment, and Blackwell SM100 TMEM bounds. -/
def emitSassLeanCert (ks : Array SassKernelResult) (maxCertSites : Nat := 32) : String := Id.run do
  let hasIdemSts := ks.any fun k => k.sites.any fun s =>
    s.resolved && s.kind == .store && !s.writeRace && s.sampleAddrs.size == 32 && s.idempotentRedMask.isSome
  let hasTmaCert := ks.any fun k => k.tmaSites.any fun t =>
    t.ok && t.aligned16 == some true && (t.kbMask &&& 0xf) == 0xf && (t.kbVal &&& 0xf) == 0
  let hasTmemCert := ks.any fun k => k.tmemSites.any fun tm =>
    tm.ok && tm.inBounds == some true && tm.rawAddr.isSome && tm.shape.isSome
  let hasDescCert := ks.any fun k => k.descSites.any fun d =>
    (d.status == "certified" || d.status == "verified_hi32") && d.ok
  let needsSoundness := hasIdemSts || hasTmaCert || hasTmemCert
  let needsIsa := needsSoundness || hasDescCert
  let mut lines : Array String := #[
    "import TileCert.Hardware.BankModel"
  ]
  if needsSoundness then
    lines := lines.push "import TileCert.Isa.Soundness"
  else if hasDescCert then
    lines := lines.push "import TileCert.Isa.PtxIsa"
  lines := lines ++ #[
    "",
    "/-!",
    "  Auto-generated TileCert Proof-Carrying NVIDIA SASS Audit Certificate",
    "  Independently kernel-checkable via `lake env lean <this_file.lean>`.",
    "  Zero `sorry`, zero `native_decide`.",
    "-/",
    "",
    if needsIsa then "open TileCert.Hardware TileCert.Isa" else "open TileCert.Hardware",
    "set_option maxRecDepth 8192",
    "",
    "namespace TileCert.Cert.Sass",
    ""
  ]
  let mut kIdx := 0
  for k in ks do
    let kTag := sanitizeIdent k.name
    let mut smemEmitted := 0
    for s in k.sites do
      if smemEmitted ≥ maxCertSites then break
      if !s.resolved || s.sampleAddrs.size != 32 then continue
      let kC := sassKindCtor s.kind
      let wC := sassWidthCtor s.accessWidth
      let arrStr := String.intercalate ", " (s.sampleAddrs.toList.map toString)
      let opDoc := sanitizeCommentStr s.opcode
      -- 1. Masked bank-conflict-freedom
      if s.bankConflictFree && (fastMaskedBankStatsArr s.kind s.accessWidth s.activeMask s.sampleAddrs).1 then
        let thmName := s!"k{kIdx}_{kTag}_pc{s.pc}_bcf"
        lines := lines.push s!"/-- Verified NVIDIA SASS `{opDoc}` at pc={s.pc} (arch={sanitizeCommentStr k.arch}, active_lanes={s.activeLanes}). -/"
        lines := lines.push s!"theorem {thmName} :"
        lines := lines.push s!"    MaskedBankConflictFree {kC} {wC} {s.activeMask} (fun l => (#[{arrStr}] : Array Nat)[l.val]!) :="
        lines := lines.push s!"  (fastMaskedBankStats_bcf_iff {kC} {wC} {s.activeMask} _).mp (by decide)"
        lines := lines.push ""
        smemEmitted := smemEmitted + 1
      -- 2. Byte-level write-race-freedom (disjoint `STS`) or idempotent post-`SHFL.BFLY` broadcast safety
      if s.kind == .store && !s.writeRace then
        if fastCheckMaskedWarpByteWriteRaceFreeArr s.accessWidth s.activeMask s.sampleAddrs then
          let thmName := s!"k{kIdx}_{kTag}_pc{s.pc}_wrf"
          lines := lines.push s!"/-- Verified byte-level write-race-free NVIDIA SASS `{opDoc}` at pc={s.pc}. -/"
          lines := lines.push s!"theorem {thmName} :"
          lines := lines.push s!"    MaskedWarpByteWriteRaceFree {wC} {s.activeMask} (fun l => (#[{arrStr}] : Array Nat)[l.val]!) :="
          lines := lines.push s!"  (checkMaskedWarpByteWriteRaceFree_eq_true_iff {wC} {s.activeMask} _).mp (by decide)"
          lines := lines.push ""
        else if let some rm := s.idempotentRedMask then
          let rmHex := String.ofList (Nat.toDigits 16 rm)
          let thmName := s!"k{kIdx}_{kTag}_pc{s.pc}_idem_sts"
          lines := lines.push s!"/-- Verified idempotent post-`SHFL.BFLY` broadcast SASS `{opDoc}` (XOR symmetry mask 0x{rmHex}) at pc={s.pc}. -/"
          lines := lines.push s!"theorem {thmName} \{α : Type} (val : Fin 32 → α)"
          lines := lines.push s!"    (hsym : LaneXorSymmetric 0x{rmHex} val) :"
          lines := lines.push s!"    IdempotentWarpByteStoreSafe {wC} {s.activeMask} (fun l => (#[{arrStr}] : Array Nat)[l.val]!) val :="
          lines := lines.push s!"  checkIdempotentBroadcastStore_sound {wC} {s.activeMask} 0x{rmHex} _ val hsym (by decide)"
          lines := lines.push ""
    -- 3. Universal 64-bit Hopper WGMMA & Blackwell UMMA descriptor certificates (`certified` & `verified_hi32`)
    let mut descEmitted := 0
    let mut dIdx := 0
    for d in k.descSites do
      if descEmitted ≥ maxCertSites then break
      if !d.ok || (d.status != "certified" && d.status != "verified_hi32") then continue
      let effArch : GpuArch :=
        match parseSassGpuArch k.arch with
        | some g => g
        | none => if d.kind == "wgmma" then .sm90 else .sm100
      let archCtor :=
        match effArch with
        | .sm90 => ".sm90"
        | .sm103 => ".sm103"
        | .sm100 => ".sm100"
        | _ => if d.kind == "wgmma" then ".sm90" else ".sm100"
      let kb : KnownBits64 := ⟨d.kbMask, d.kbVal⟩
      let thmName := s!"k{kIdx}_{kTag}_pc{d.pc}_desc{dIdx}"
      let opDoc := sanitizeCommentStr d.opcode
      let mHex := toHexStr d.kbMask.toNat
      let vHex := toHexStr d.kbVal.toNat
      let isWgmma := d.kind == "wgmma"
      let goalStr :=
        if isWgmma then s!"ValidWgmmaDesc {archCtor} (decodeWgmmaDesc64 raw)"
        else s!"∃ mode, ValidUmmaDesc {archCtor} (decodeUmmaDesc64 raw) mode"
      let certSpec? : Option (String × String × Bool) :=
        if d.status == "certified" then
          if isWgmma && checkWgmmaDescKbBool effArch kb then
            some ("64-bit", "checkWgmmaDescKbBool_sound", false)
          else if !isWgmma && checkUmmaDescKbBool effArch kb then
            some ("64-bit", "checkUmmaDescKbBool_sound", false)
          else none
        else if d.status == "verified_hi32" then
          if isWgmma && checkWgmmaDescHiKbBool effArch kb then
            some ("high-word", "checkWgmmaDescHiKbBool_sound", true)
          else if !isWgmma && checkUmmaDescHiKbBool effArch kb then
            some ("high-word", "checkUmmaDescHiKbBool_sound", true)
          else none
        else none
      if let some (label, soundFn, needsHiRes) := certSpec? then
        let note := if needsHiRes then ", explicit low-word reserved-bit hypothesis" else ""
        lines := lines.push s!"/-- Universally certified {label} SASS `{opDoc}` {d.kind} descriptor `{d.regName}` ({d.swizzleMode}{note}) at pc={d.pc}. -/"
        if needsHiRes then
          lines := lines.push s!"theorem {thmName} (raw : UInt64) (h : KnownBits64.Matches ⟨0x{mHex}, 0x{vHex}⟩ raw)"
          lines := lines.push s!"    (hres : (raw &&& descLowResMask64) = 0) :"
          lines := lines.push s!"    {goalStr} :="
          lines := lines.push s!"  {soundFn} {archCtor} ⟨0x{mHex}, 0x{vHex}⟩ (by decide) raw h hres"
        else
          lines := lines.push s!"theorem {thmName} (raw : UInt64) (h : KnownBits64.Matches ⟨0x{mHex}, 0x{vHex}⟩ raw) :"
          lines := lines.push s!"    {goalStr} :="
          lines := lines.push s!"  {soundFn} {archCtor} ⟨0x{mHex}, 0x{vHex}⟩ (by decide) raw h"
        lines := lines.push ""
        descEmitted := descEmitted + 1
        dIdx := dIdx + 1
    -- 4. Universal TMA / bulk-copy 16-byte SMEM alignment certificates
    let mut tmaEmitted := 0
    let mut tIdx := 0
    for t in k.tmaSites do
      if tmaEmitted ≥ maxCertSites then break
      if !t.ok || t.aligned16 != some true then continue
      if (t.kbMask &&& 0xf) != 0xf || (t.kbVal &&& 0xf) != 0 then continue
      let mHex := toHexStr t.kbMask.toNat
      let vHex := toHexStr t.kbVal.toNat
      let thmName := s!"k{kIdx}_{kTag}_pc{t.pc}_tma{tIdx}_align16"
      let opDoc := sanitizeCommentStr t.opcode
      lines := lines.push s!"/-- Universally certified 16B-aligned SASS TMA `{opDoc}` ({t.direction}) at pc={t.pc}. -/"
      lines := lines.push s!"theorem {thmName} (addr : UInt32) (h : KnownBits32.Matches ⟨0x{mHex}, 0x{vHex}⟩ addr) :"
      lines := lines.push s!"    addr.toNat % 16 = 0 :="
      lines := lines.push s!"  sass_tma_align16_sound ⟨0x{mHex}, 0x{vHex}⟩ addr h (by decide) (by decide)"
      lines := lines.push ""
      tmaEmitted := tmaEmitted + 1
      tIdx := tIdx + 1
    -- 5. Blackwell SM100 TMEM row & column bounds certificates (`LDTM` / `STTM`)
    let mut tmemEmitted := 0
    let mut tmIdx := 0
    for tm in k.tmemSites do
      if tmemEmitted ≥ maxCertSites then break
      if !tm.ok || tm.inBounds != some true then continue
      let (some v, some sh) := (tm.rawAddr, tm.shape) | continue
      let vHex := toHexStr v.toNat
      let shC := sassTmemShapeCtor sh
      let pkC := sassTmemPackingCtor tm.packing
      let thmName := s!"k{kIdx}_{kTag}_pc{tm.pc}_tmem{tmIdx}_bounds"
      let opDoc := sanitizeCommentStr tm.opcode
      lines := lines.push s!"/-- Verified Blackwell SM100 TMEM bounds for SASS `{opDoc}` (row={tm.row.getD 0}, col={tm.col.getD 0}, cols={tm.cols}) at pc={tm.pc}. -/"
      lines := lines.push s!"theorem {thmName} :"
      lines := lines.push s!"    tmemAddrRow (0x{vHex} : UInt32).toNat < SM100_MAX_TMEM_ROWS ∧"
      lines := lines.push s!"    tmemOpInBounds SM100_MAX_TMEM_COLS \{"
      lines := lines.push s!"      shape := {shC}, instrMult := {tm.mult}, packing := {pkC},"
      lines := lines.push s!"      baseCol := tmemAddrCol (0x{vHex} : UInt32).toNat, colStride := 0, numIters := 1"
      lines := lines.push s!"    } :="
      lines := lines.push s!"  sass_tmem_bounds_sound (0x{vHex} : UInt32) {shC} {tm.mult} {pkC} (by decide) (by decide)"
      lines := lines.push ""
      tmemEmitted := tmemEmitted + 1
      tmIdx := tmIdx + 1
    kIdx := kIdx + 1
  lines := lines.push "end TileCert.Cert.Sass"
  return String.intercalate "\n" lines.toList ++ "\n"

/-! ### 8. JSON Serialization -/

private def sassParamSiteToJson (p : SassParamSiteResult) : String :=
  let kindStr := match p.kind with | .load => "load" | .store => "store" | .atomic => "atomic"
  jsonParamSite p.pc p.opcode kindStr
    [ s!"\"access_bytes\":{p.accessBytes}", s!"\"is_store\":{p.isStore}" ]
    p.activeMask p.activeLanes p.inLoop p.paramName none
    p.modulus p.alignStep true "periodic_exact" p.verdict.toStr p.precondition
    p.goodResidues p.badResidues p.worstWay p.worstWitness p.sourceFile p.sourceLine

def sassKernelToJson (k : SassKernelResult) : String := Id.run do
  let siteJsons := k.sites.toList.map fun s =>
    let isSt := s.kind == .store
    "{" ++
    s!"\"pc\":{s.pc}," ++
    s!"\"opcode\":{jsonStr s.opcode}," ++
    s!"\"kind\":\"{reprStr s.kind}\"," ++
    s!"\"is_store\":{isSt}," ++
    s!"\"width\":\"{reprStr s.accessWidth}\"," ++
    s!"\"active_lanes\":{s.activeLanes}," ++
    s!"\"in_loop\":{s.inLoop}," ++
    s!"\"resolved\":{s.resolved}," ++
    s!"\"bank_conflict_free\":{s.bankConflictFree}," ++
    s!"\"max_way\":{s.maxWay}," ++
    s!"\"excess_wavefronts\":{s.excessWavefronts}," ++
    s!"\"misaligned\":{s.misaligned}," ++
    s!"\"write_race\":{s.writeRace}," ++
    s!"\"source_file\":{jsonOptStr s.sourceFile}," ++
    s!"\"source_line\":{jsonOptNat s.sourceLine}" ++
    "}"
  let paramJsons := k.parametricSites.toList.map sassParamSiteToJson
  let mut errList : List String := []
  let mut hotConflicts : Nat := 0
  for s in k.sites do
    let pcHex := String.ofList (Nat.toDigits 16 s.pc)
    if !s.bankConflictFree && s.inLoop then
      hotConflicts := hotConflicts + 1
    if s.misaligned then
      errList := errList ++ [s!"pc=0x{pcHex} {s.opcode}: misaligned shared-memory access"]
    if s.writeRace then
      errList := errList ++ [s!"pc=0x{pcHex} {s.opcode}: intra-warp shared-memory write race"]
  for t in k.tmaSites do
    let pcHex := String.ofList (Nat.toDigits 16 t.pc)
    for e in t.errors do
      errList := errList ++ [s!"pc=0x{pcHex} {e}"]
  for d in k.descSites do
    let pcHex := String.ofList (Nat.toDigits 16 d.pc)
    for e in d.errors do
      errList := errList ++ [s!"pc=0x{pcHex} {e}"]
  for tm in k.tmemSites do
    let pcHex := String.ofList (Nat.toDigits 16 tm.pc)
    for e in tm.errors do
      errList := errList ++ [s!"pc=0x{pcHex} {e}"]
  let tmaJsons := k.tmaSites.toList.map fun t =>
    "{" ++
    s!"\"pc\":{t.pc}," ++
    s!"\"opcode\":{jsonStr t.opcode}," ++
    s!"\"direction\":{jsonStr t.direction}," ++
    s!"\"smem_addr\":{jsonOptNat t.smemAddr}," ++
    s!"\"aligned_16\":{jsonOptBool t.aligned16}," ++
    s!"\"ok\":{t.ok}," ++
    s!"\"errors\":{jsonStrList t.errors.toList}," ++
    s!"\"source_file\":{jsonOptStr t.sourceFile}," ++
    s!"\"source_line\":{jsonOptNat t.sourceLine}" ++
    "}"
  let descJsons := k.descSites.toList.map fun d =>
    "{" ++
    s!"\"pc\":{d.pc}," ++
    s!"\"opcode\":{jsonStr d.opcode}," ++
    s!"\"kind\":{jsonStr d.kind}," ++
    s!"\"reg\":{jsonStr d.regName}," ++
    s!"\"swizzle_mode\":{jsonStr d.swizzleMode}," ++
    s!"\"lbo_bytes\":{jsonOptNat d.lboBytes}," ++
    s!"\"sbo_bytes\":{jsonOptNat d.sboBytes}," ++
    s!"\"base_offset\":{jsonOptNat d.baseOffset}," ++
    s!"\"start_addr_bytes\":{jsonOptNat d.startAddrBytes}," ++
    s!"\"status\":{jsonStr d.status}," ++
    s!"\"ok\":{d.ok}," ++
    s!"\"errors\":{jsonStrList d.errors.toList}," ++
    s!"\"source_file\":{jsonOptStr d.sourceFile}," ++
    s!"\"source_line\":{jsonOptNat d.sourceLine}" ++
    "}"
  let tmemJsons := k.tmemSites.toList.map fun tm =>
    "{" ++
    s!"\"pc\":{tm.pc}," ++
    s!"\"opcode\":{jsonStr tm.opcode}," ++
    s!"\"kind\":{jsonStr tm.kind}," ++
    s!"\"row\":{jsonOptNat tm.row}," ++
    s!"\"col\":{jsonOptNat tm.col}," ++
    s!"\"cols\":{tm.cols}," ++
    s!"\"in_bounds\":{jsonOptBool tm.inBounds}," ++
    s!"\"wait_hazard\":{tm.waitHazard}," ++
    s!"\"ok\":{tm.ok}," ++
    s!"\"errors\":{jsonStrList tm.errors.toList}," ++
    s!"\"source_file\":{jsonOptStr tm.sourceFile}," ++
    s!"\"source_line\":{jsonOptNat tm.sourceLine}" ++
    "}"
  let gJsons := k.globalSites.toList.map fun g =>
    "{" ++
    s!"\"pc\":{g.pc}," ++
    s!"\"opcode\":{jsonStr g.opcode}," ++
    s!"\"is_store\":{g.isStore}," ++
    s!"\"bytes_per_lane\":{g.bytesPerLane}," ++
    s!"\"in_loop\":{g.inLoop}," ++
    s!"\"resolved\":{g.resolved}," ++
    s!"\"distinct_sectors\":{g.distinctSectors}," ++
    s!"\"optimal_sectors\":{g.optimalSectors}," ++
    s!"\"coalesced\":{g.coalesced}," ++
    s!"\"source_file\":{jsonOptStr g.sourceFile}," ++
    s!"\"source_line\":{jsonOptNat g.sourceLine}" ++
    "}"
  let st := k.stats
  let opsB32 := st.lds32 + st.sts32
  let opsB64 := st.lds64 + st.sts64
  let opsB128 := st.lds128 + st.sts128 + st.ldsm + st.stsm + st.ldgsts
  let spillOps := st.ldlSpills + st.stlSpills
  let resolvedConcrete := k.sites.size - k.unresolvedSites
  let totalSmemSites := k.sites.size + k.parametricSites.size
  let resolvedTotal := resolvedConcrete + k.parametricSites.size
  let boundaryJson := jsonVerificationBoundary
    ["layout_bank_conflicts", "alignment", "write_race_idempotence", "known_bits_predicates", "tma_alignment", "wgmma_umma_descriptors", "tmem_bounds", "parametric_periodicity"]
    ["hot_loop_ldl_stl_spills", "lds64_split_detection", "global_devectorization", "numeric_slowpath", "accidental_fp64", "hot_int_div", "fp16_devectorization", "opcode_histograms"]
  let statsJson :=
    "{" ++
    s!"\"lds_32\":{st.lds32},\"lds_64\":{st.lds64},\"lds_128\":{st.lds128}," ++
    s!"\"sts_32\":{st.sts32},\"sts_64\":{st.sts64},\"sts_128\":{st.sts128}," ++
    s!"\"ldsm\":{st.ldsm},\"stsm\":{st.stsm},\"ldgsts\":{st.ldgsts},\"atoms\":{st.atoms}," ++
    s!"\"ldg_narrow\":{st.ldgNarrow},\"ldg_32\":{st.ldg32},\"ldg_64\":{st.ldg64},\"ldg_128\":{st.ldg128}," ++
    s!"\"stg_narrow\":{st.stgNarrow},\"stg_32\":{st.stg32},\"stg_64\":{st.stg64},\"stg_128\":{st.stg128}," ++
    s!"\"global_devec_bursts\":{st.globalDevecBursts},\"global_devec_hot_bursts\":{st.globalDevecHotBursts}," ++
    s!"\"ldl_spills\":{st.ldlSpills},\"stl_spills\":{st.stlSpills},\"hot_spills\":{st.hotSpills}," ++
    s!"\"hot_numeric_slowpaths\":{st.hotNumericSlowpaths},\"hot_accidental_fp64\":{st.hotAccidentalFp64}," ++
    s!"\"hot_int_div\":{st.hotIntDivOps},\"hot_fp16_scalar_ops\":{st.hotFp16ScalarOps}," ++
    s!"\"mufu\":{st.mufuOps},\"local_calls\":{st.localCalls},\"mma\":{st.mmaOps},\"tma\":{st.tmaOps},\"tmem\":{st.tmemOps}" ++
    "}"
  let sitesArr := "[" ++ String.intercalate "," siteJsons ++ "]"
  let paramArr := "[" ++ String.intercalate "," paramJsons ++ "]"
  return "{" ++
    s!"\"name\":{jsonStr k.name}," ++
    s!"\"arch\":{jsonStr k.arch}," ++
    s!"\"ok\":{errList.isEmpty}," ++
    s!"\"total_instrs\":{k.totalInstrs}," ++
    s!"\"conflicts\":{k.conflictSites}," ++
    s!"\"hot_conflicts\":{hotConflicts}," ++
    s!"\"hot_spills\":{st.hotSpills}," ++
    s!"\"hot_numeric_slowpaths\":{st.hotNumericSlowpaths}," ++
    s!"\"hot_accidental_fp64\":{st.hotAccidentalFp64}," ++
    s!"\"hot_int_div\":{st.hotIntDivOps}," ++
    s!"\"hot_fp16_scalar_ops\":{st.hotFp16ScalarOps}," ++
    s!"\"global_devec_bursts\":{st.globalDevecBursts}," ++
    s!"\"verification_boundary\":{boundaryJson}," ++
    s!"\"conflict_sites\":{k.conflictSites}," ++
    s!"\"unresolved_sites\":{k.unresolvedSites}," ++
    s!"\"error_sites\":{k.errorSites}," ++
    s!"\"smem_sites_total\":{totalSmemSites}," ++
    s!"\"smem_sites_sliced\":{resolvedConcrete}," ++
    s!"\"resolved_sites\":{resolvedTotal}," ++
    s!"\"smem_sites_bank_conflicts\":{k.conflictSites}," ++
    s!"\"smem_sites_hot_loop_conflicts\":{hotConflicts}," ++
    s!"\"smem_ops_b32\":{opsB32}," ++
    s!"\"smem_ops_b64\":{opsB64}," ++
    s!"\"smem_ops_b128\":{opsB128}," ++
    s!"\"local_spill_ops\":{spillOps}," ++
    s!"\"errors\":{jsonStrList errList}," ++
    s!"\"stats\":{statsJson}," ++
    s!"\"sites\":{sitesArr}," ++
    s!"\"parametric_sites\":{paramArr}," ++
    s!"\"global_sites\":[{String.intercalate "," gJsons}]," ++
    s!"\"tma_sites\":[{String.intercalate "," tmaJsons}]," ++
    s!"\"descriptor_sites\":[{String.intercalate "," descJsons}]," ++
    s!"\"tmem_sites\":[{String.intercalate "," tmemJsons}]," ++
    s!"\"warnings\":{jsonStrList k.warnings.toList}" ++
    "}"

end TileCert.Isa
