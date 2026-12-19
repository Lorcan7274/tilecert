/-
  TileCert/Isa/OverflowSoundness.lean
  ===================================
  End-to-end mechanized soundness theory connecting concrete GPU address-slice
  execution (shared string-free IR extracted from NVPTX, NVIDIA SASS, and AMDGPU
  CDNA3/CDNA4) through the verified `TileCert.Hardware.IntRangeModel` abstract
  interpreter directly to:
  - 32-bit signed & unsigned overflow-freedom (`NoOverflowI32`, `NoOverflowU32`),
  - exact bit-for-bit equivalence between 32-bit two's-complement hardware
    truncation and mathematical integer arithmetic (`fitsU32_mod_eq`, `fitsS32_trunc_eq`),
  - shift-amount UB freedom (`0 ≤ s < width`), and
  - division-by-zero freedom (`d ≠ 0`).

  Design highlights (zero `sorry`, zero `admit`, zero custom `axiom`, zero `native_decide`):
  1. Relational concrete semantics (`EvalAddrRel`) faithfully modeling non-deterministic
     thread IDs (`movTid`), bounded runtime kernel parameters (`movParam`), and arbitrary
     unmodeled register writes (`kill`).
  2. Exact 32-bit wrap-equivalence theorems proving that whenever a register's abstract
     interval fits in `u32` or `s32`, hardware 32-bit truncation is the identity function.
  3. String-free indexed instruction AST (`AddrIrInstr`) enabling millisecond kernel-checked
     `by decide` proof certificates emitted by `tilecert --emit-cert`.
  4. CFG join soundness (`joinAbsEnv_left_sound`, `joinAbsEnv_right_sound`) for branch merges.
-/

import Std.Data.HashMap
import TileCert.Hardware.IntRangeModel

namespace TileCert.Isa

open TileCert.Hardware

/-! ### 1. Exact 32-Bit Hardware Truncation Equivalence -/

/-- Unsigned 32-bit wrap-around: `x mod 2^32`. -/
def truncU32 (x : Int) : Int :=
  x % (4294967296 : Int)

/-- Signed 32-bit two's-complement wrap-around: `((x + 2^31) mod 2^32) - 2^31`. -/
def truncS32 (x : Int) : Int :=
  ((x + 2147483648) % (4294967296 : Int)) - 2147483648

/-- If `x` lies in `[0, 2^32 - 1]`, unsigned 32-bit hardware truncation is exact (`truncU32 x = x`). -/
theorem fitsU32_trunc_eq (r : IntRange) (x : Int)
    (hfit : r.fitsU32 = true) (hx : r.Mem x) :
    truncU32 x = x := by
  unfold truncU32 IntRange.fitsU32 U32_MAX IntRange.Mem at *
  simp only [decide_eq_true_eq] at hfit
  exact Int.emod_eq_of_lt (by omega) (by omega)

/-- If `x` lies in `[-2^31, 2^31 - 1]`, signed 32-bit two's-complement truncation is exact (`truncS32 x = x`). -/
theorem fitsS32_trunc_eq (r : IntRange) (x : Int)
    (hfit : r.fitsS32 = true) (hx : r.Mem x) :
    truncS32 x = x := by
  unfold truncS32 IntRange.fitsS32 S32_MIN S32_MAX IntRange.Mem at *
  simp only [decide_eq_true_eq] at hfit
  have hmod : (x + 2147483648) % (4294967296 : Int) = x + 2147483648 :=
    Int.emod_eq_of_lt (by omega) (by omega)
  omega

/-- Signed 32-bit interval safety implies `S32_MIN ≤ x ∧ x ≤ S32_MAX` and exact `truncS32 x = x`. -/
theorem fitsS32_exact (r : IntRange) (x : Int)
    (hfit : r.fitsS32 = true) (hx : r.Mem x) :
    S32_MIN ≤ x ∧ x ≤ S32_MAX ∧ truncS32 x = x := by
  have htr := fitsS32_trunc_eq r x hfit hx
  unfold IntRange.fitsS32 S32_MIN S32_MAX IntRange.Mem at *
  simp only [decide_eq_true_eq] at hfit
  omega

/-- Unsigned 32-bit interval safety implies `0 ≤ x ∧ x ≤ U32_MAX`, `NoOverflowU32 x.toNat`,
    and exact `truncU32 x = x`. -/
theorem fitsU32_exact (r : IntRange) (x : Int)
    (hfit : r.fitsU32 = true) (hx : r.Mem x) :
    0 ≤ x ∧ x ≤ U32_MAX ∧ NoOverflowU32 x.toNat ∧ truncU32 x = x := by
  have htr := fitsU32_trunc_eq r x hfit hx
  unfold IntRange.fitsU32 U32_MAX IntRange.Mem NoOverflowU32 at *
  simp only [decide_eq_true_eq] at hfit
  omega

/-! ### 2. String-Free Shared Address-Slice IR (PTX, SASS, AMDGPU) -/

/-- String-free indexed instruction AST for GPU address-slice integer safety verification.
    Register operands are dense `Nat` indices (`0, 1, ...`) so Lean's kernel `by decide`
    checks full instruction-level soundness certificates in milliseconds. -/
inductive AddrIrInstr where
  | movConst      (dst : Nat) (c : Int)
  | movReg        (dst src : Nat)
  | movTid        (dst : Nat) (lim : Nat)           -- non-deterministic `t ∈ [0, max(lim-1, 0)]`
  | movParam      (dst : Nat) (lo hi : Int)         -- non-deterministic `p ∈ [lo, hi]`
  | add           (dst a b : Nat)
  | sub           (dst a b : Nat)
  | neg           (dst a : Nat)
  | mul           (dst a b : Nat)
  | mad           (dst a b c : Nat)
  | shlConst      (dst a : Nat) (k : Nat)           -- exact `x * 2^k`
  | shrNatConst   (dst a : Nat) (k : Nat)           -- unsigned `x.toNat >>> k` (requires `x ≥ 0`)
  | andMask       (dst a : Nat) (mask : Nat)        -- unsigned `x.toNat &&& mask` (requires `x ≥ 0`)
  | modConst      (dst a : Nat) (m : Nat)           -- unsigned `x.toNat % m` (requires `x ≥ 0 ∧ m > 0`)
  | kill          (dst : Nat)                       -- arbitrary unmodeled write to `dst`
  | checkFitsS32  (src : Nat)                       -- widening s32 -> s64 check
  | checkFitsU32  (src : Nat)                       -- widening u32 -> u64 check
  | checkShiftSafe (src : Nat) (width : Nat)        -- shift-amount UB check (`0 ≤ s < width`)
  | checkNonZero  (src : Nat)                       -- divisor non-zero check (`d ≠ 0`)
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Concrete mathematical register file mapping register index to exact integer value. -/
abbrev ConcreteAddrEnv := Nat → Int

/-- Update a concrete register file at index `r`. -/
def setConcreteReg (env : ConcreteAddrEnv) (r : Nat) (v : Int) : ConcreteAddrEnv :=
  fun k => if k == r then v else env k

/-- Concrete safety property required at a single instruction `ins` in state `env`. -/
def ConcreteCheckHolds (ins : AddrIrInstr) (env : ConcreteAddrEnv) : Prop :=
  match ins with
  | .checkFitsS32 src      => S32_MIN ≤ env src ∧ env src ≤ S32_MAX ∧ truncS32 (env src) = env src
  | .checkFitsU32 src      => 0 ≤ env src ∧ env src ≤ U32_MAX ∧ NoOverflowU32 (env src).toNat ∧ truncU32 (env src) = env src
  | .checkShiftSafe src w  => 0 ≤ env src ∧ env src < (w : Int) ∧ (w ≤ 32 → truncU32 (env src) = env src)
  | .checkNonZero src      => env src ≠ 0 ∧
      ((0 ≤ env src ∧ env src ≤ U32_MAX ∧ truncU32 (env src) ≠ 0) ∨
       (S32_MIN ≤ env src ∧ env src ≤ S32_MAX ∧ truncS32 (env src) ≠ 0))
  | .shrNatConst _ a _     => 0 ≤ env a ∧ env a ≤ U32_MAX ∧ truncU32 (env a) = env a
  | .andMask _ a _         => 0 ≤ env a ∧ env a ≤ U32_MAX ∧ truncU32 (env a) = env a
  | .modConst _ a m        => 0 ≤ env a ∧ env a ≤ U32_MAX ∧ truncU32 (env a) = env a ∧ 0 < m
  | _                      => True

/-- Non-deterministic single-step concrete operational semantics for `AddrIrInstr`.
    Models all valid thread IDs (`movTid`), all valid runtime parameters (`movParam`),
    and completely arbitrary values written by unmodeled instructions (`kill`). -/
inductive StepConcreteAddr : AddrIrInstr → ConcreteAddrEnv → ConcreteAddrEnv → Prop where
  | movConst {dst c env} :
      StepConcreteAddr (.movConst dst c) env (setConcreteReg env dst c)
  | movReg {dst src env} :
      StepConcreteAddr (.movReg dst src) env (setConcreteReg env dst (env src))
  | movTid {dst lim env} {t : Nat} (ht : t ≤ (if lim > 0 then lim - 1 else 0)) :
      StepConcreteAddr (.movTid dst lim) env (setConcreteReg env dst (t : Int))
  | movParam {dst lo hi env} {v : Int} (hlo : lo ≤ v) (hhi : v ≤ hi) :
      StepConcreteAddr (.movParam dst lo hi) env (setConcreteReg env dst v)
  | add {dst a b env} :
      StepConcreteAddr (.add dst a b) env (setConcreteReg env dst (env a + env b))
  | sub {dst a b env} :
      StepConcreteAddr (.sub dst a b) env (setConcreteReg env dst (env a - env b))
  | neg {dst a env} :
      StepConcreteAddr (.neg dst a) env (setConcreteReg env dst (-(env a)))
  | mul {dst a b env} :
      StepConcreteAddr (.mul dst a b) env (setConcreteReg env dst (env a * env b))
  | mad {dst a b c env} :
      StepConcreteAddr (.mad dst a b c) env (setConcreteReg env dst (env a * env b + env c))
  | shlConst {dst a k env} :
      StepConcreteAddr (.shlConst dst a k) env (setConcreteReg env dst (env a * ((2 ^ k : Nat) : Int)))
  | shrNatConst {dst a k env} (hnn : 0 ≤ env a) :
      StepConcreteAddr (.shrNatConst dst a k) env (setConcreteReg env dst (((env a).toNat >>> k : Nat) : Int))
  | andMask {dst a mask env} (hnn : 0 ≤ env a) :
      StepConcreteAddr (.andMask dst a mask) env (setConcreteReg env dst (((env a).toNat &&& mask : Nat) : Int))
  | modConst {dst a m env} (hnn : 0 ≤ env a) (hm : 0 < m) :
      StepConcreteAddr (.modConst dst a m) env (setConcreteReg env dst (((env a).toNat % m : Nat) : Int))
  | kill {dst env} (v : Int) :
      StepConcreteAddr (.kill dst) env (setConcreteReg env dst v)
  | checkFitsS32 {src env} :
      StepConcreteAddr (.checkFitsS32 src) env env
  | checkFitsU32 {src env} :
      StepConcreteAddr (.checkFitsU32 src) env env
  | checkShiftSafe {src w env} :
      StepConcreteAddr (.checkShiftSafe src w) env env
  | checkNonZero {src env} :
      StepConcreteAddr (.checkNonZero src) env env

/-- **End-to-End Concrete Program Safety (`AllAddrChecksSafe`):**
    Along EVERY non-deterministic concrete execution of `prog` starting from `env`,
    every safety check holds before its step and every remaining check holds after. -/
def AllAddrChecksSafe : List AddrIrInstr → ConcreteAddrEnv → Prop
  | [], _ => True
  | ins :: rest, env =>
      ConcreteCheckHolds ins env ∧
      ∀ env', StepConcreteAddr ins env env' → AllAddrChecksSafe rest env'

/-! ### 3. Verified Abstract Interpreter (`AbsAddrEnv` + `checkAddrProgSafe`) -/

/-- Simple association-list abstract environment (`Nat → Option IntRange`) for fast,
    zero-hash kernel reduction under `by decide`. -/
abbrev AbsAddrEnv := List (Nat × IntRange)

/-- Look up the abstract interval of register `r` (`none` = TOP / unknown). -/
def absLookup : AbsAddrEnv → Nat → Option IntRange
  | [], _ => none
  | (k, v) :: tl, r => if k == r then some v else absLookup tl r

/-- Bind register `r` to abstract interval `v` (overriding any previous binding). -/
def absSet (aenv : AbsAddrEnv) (r : Nat) (v : IntRange) : AbsAddrEnv :=
  (r, v) :: aenv

/-- Erase register `r` (set to TOP / unknown). -/
def absErase : AbsAddrEnv → Nat → AbsAddrEnv
  | [], _ => []
  | (k, v) :: tl, r => if k == r then absErase tl r else (k, v) :: absErase tl r

/-- Soundness invariant linking an abstract environment `aenv` to a concrete register file `env`:
    every bound register `(r, rng)` satisfies `rng.Mem (env r)`. -/
def AbsEnvSound (aenv : AbsAddrEnv) (env : ConcreteAddrEnv) : Prop :=
  ∀ r rng, absLookup aenv r = some rng → rng.Mem (env r)

private theorem absLookup_set_same (aenv : AbsAddrEnv) (r : Nat) (v : IntRange) :
    absLookup (absSet aenv r v) r = some v := by
  simp [absSet, absLookup]

private theorem absLookup_set_ne (aenv : AbsAddrEnv) (r k : Nat) (v : IntRange) (hne : r ≠ k) :
    absLookup (absSet aenv r v) k = absLookup aenv k := by
  have hbeq : (r == k) = false := beq_false_of_ne hne
  simp [absSet, absLookup, hbeq]

private theorem absLookup_erase_same (aenv : AbsAddrEnv) (r : Nat) :
    absLookup (absErase aenv r) r = none := by
  induction aenv with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨k, v⟩
    by_cases h : k = r
    · subst h; simp [absErase, ih]
    · have hbeq : (k == r) = false := beq_false_of_ne h
      simp [absErase, absLookup, hbeq, ih]

private theorem absLookup_erase_ne (aenv : AbsAddrEnv) (r k : Nat) (hne : k ≠ r) :
    absLookup (absErase aenv r) k = absLookup aenv k := by
  induction aenv with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨k0, v0⟩
    by_cases h1 : k0 = r
    · subst h1
      have hbeq : (k0 == k) = false := beq_false_of_ne (Ne.symm hne)
      simp [absErase, absLookup, hbeq, ih]
    · have hbeq1 : (k0 == r) = false := beq_false_of_ne h1
      by_cases h2 : k0 = k
      · subst h2; simp [absErase, absLookup, hbeq1]
      · have hbeq2 : (k0 == k) = false := beq_false_of_ne h2
        simp [absErase, absLookup, hbeq1, hbeq2, ih]

theorem absEnvSound_empty (env : ConcreteAddrEnv) : AbsEnvSound [] env := by
  intro r rng h; cases h

theorem absEnvSound_set {aenv : AbsAddrEnv} {env : ConcreteAddrEnv}
    (hs : AbsEnvSound aenv env) (dst : Nat) (v : Int) (rng : IntRange) (hv : rng.Mem v) :
    AbsEnvSound (absSet aenv dst rng) (setConcreteReg env dst v) := by
  intro r rng' hlook
  by_cases h : r = dst
  · subst h
    rw [absLookup_set_same] at hlook
    injection hlook with heq
    subst heq
    simpa [setConcreteReg] using hv
  · rw [absLookup_set_ne aenv dst r rng (Ne.symm h)] at hlook
    have hbeq : (r == dst) = false := beq_false_of_ne h
    simpa [setConcreteReg, hbeq] using hs r rng' hlook

theorem absEnvSound_erase {aenv : AbsAddrEnv} {env : ConcreteAddrEnv}
    (hs : AbsEnvSound aenv env) (dst : Nat) (v : Int) :
    AbsEnvSound (absErase aenv dst) (setConcreteReg env dst v) := by
  intro r rng' hlook
  by_cases h : r = dst
  · subst h
    rw [absLookup_erase_same] at hlook
    cases hlook
  · rw [absLookup_erase_ne aenv dst r h] at hlook
    have hbeq : (r == dst) = false := beq_false_of_ne h
    simpa [setConcreteReg, hbeq] using hs r rng' hlook

/-! #### CFG Merge / Join Soundness -/

/-- Pointwise join of two abstract environments (keeps registers bounded in BOTH branches
    and widens their intervals via `IntRange.join`). -/
def joinAbsEnv (a b : AbsAddrEnv) : AbsAddrEnv :=
  a.filterMap fun (r, ra) =>
    match absLookup b r with
    | some rb => some (r, IntRange.join ra rb)
    | none    => none

private theorem absLookup_join_some {a b : AbsAddrEnv} {r : Nat} {rng : IntRange}
    (h : absLookup (joinAbsEnv a b) r = some rng) :
    ∃ ra rb, absLookup a r = some ra ∧ absLookup b r = some rb ∧ rng = IntRange.join ra rb := by
  induction a with
  | nil => simp [joinAbsEnv, absLookup] at h
  | cons hd tl ih =>
    rcases hd with ⟨k, ra⟩
    cases hb : absLookup b k with
    | none =>
      have h' : absLookup (joinAbsEnv tl b) r = some rng := by
        simpa [joinAbsEnv, List.filterMap, hb] using h
      obtain ⟨ra', rb', ha', hb', heq⟩ := ih h'
      by_cases hkr : k = r
      · subst hkr; rw [hb] at hb'; cases hb'
      · have hbeq : (k == r) = false := beq_false_of_ne hkr
        exact ⟨ra', rb', by simp [absLookup, hbeq, ha'], hb', heq⟩
    | some rb =>
      by_cases hkr : k = r
      · subst hkr
        have h' : some (IntRange.join ra rb) = some rng := by
          simpa [joinAbsEnv, List.filterMap, hb, absLookup] using h
        injection h' with heq
        exact ⟨ra, rb, by simp [absLookup], hb, heq.symm⟩
      · have hbeq : (k == r) = false := beq_false_of_ne hkr
        have h' : absLookup (joinAbsEnv tl b) r = some rng := by
          simpa [joinAbsEnv, List.filterMap, hb, absLookup, hbeq] using h
        obtain ⟨ra', rb', ha', hb', heq⟩ := ih h'
        exact ⟨ra', rb', by simp [absLookup, hbeq, ha'], hb', heq⟩

theorem joinAbsEnv_left_sound {a b : AbsAddrEnv} {env : ConcreteAddrEnv}
    (ha : AbsEnvSound a env) : AbsEnvSound (joinAbsEnv a b) env := by
  intro r rng hlook
  obtain ⟨ra, rb, hra, _, heq⟩ := absLookup_join_some hlook
  subst heq
  exact IntRange.join_left_sound ra rb (env r) (ha r ra hra)

theorem joinAbsEnv_right_sound {a b : AbsAddrEnv} {env : ConcreteAddrEnv}
    (hb : AbsEnvSound b env) : AbsEnvSound (joinAbsEnv a b) env := by
  intro r rng hlook
  obtain ⟨ra, rb, _, hrb, heq⟩ := absLookup_join_some hlook
  subst heq
  exact IntRange.join_right_sound ra rb (env r) (hb r rb hrb)

/-! #### Single-Step and Multi-Step Abstract Execution & Soundness -/

/-- Single abstract step returning `(checkPassed, nextAbsEnv)`. -/
def stepAbsAddr (aenv : AbsAddrEnv) (ins : AddrIrInstr) : Bool × AbsAddrEnv :=
  match ins with
  | .movConst dst c =>
      (true, absSet aenv dst (IntRange.const c))
  | .movReg dst src =>
      match absLookup aenv src with
      | some r => (true, absSet aenv dst r)
      | none   => (true, absErase aenv dst)
  | .movTid dst lim =>
      (true, absSet aenv dst (IntRange.natRange (if lim > 0 then lim - 1 else 0)))
  | .movParam dst lo hi =>
      (true, absSet aenv dst ⟨lo, hi⟩)
  | .add dst a b =>
      match absLookup aenv a, absLookup aenv b with
      | some ra, some rb => (true, absSet aenv dst (IntRange.add ra rb))
      | _, _             => (true, absErase aenv dst)
  | .sub dst a b =>
      match absLookup aenv a, absLookup aenv b with
      | some ra, some rb => (true, absSet aenv dst (IntRange.sub ra rb))
      | _, _             => (true, absErase aenv dst)
  | .neg dst a =>
      match absLookup aenv a with
      | some ra => (true, absSet aenv dst (IntRange.neg ra))
      | none    => (true, absErase aenv dst)
  | .mul dst a b =>
      match absLookup aenv a, absLookup aenv b with
      | some ra, some rb => (true, absSet aenv dst (IntRange.mul ra rb))
      | _, _             => (true, absErase aenv dst)
  | .mad dst a b c =>
      match absLookup aenv a, absLookup aenv b, absLookup aenv c with
      | some ra, some rb, some rc => (true, absSet aenv dst (IntRange.mad ra rb rc))
      | _, _, _                   => (true, absErase aenv dst)
  | .shlConst dst a k =>
      match absLookup aenv a with
      | some ra => (true, absSet aenv dst (IntRange.shlConst ra k))
      | none    => (true, absErase aenv dst)
  | .shrNatConst dst a k =>
      match absLookup aenv a with
      | some ra =>
          if ra.fitsU32 then (true, absSet aenv dst (IntRange.shrNatConst ra k))
          else (false, absErase aenv dst)
      | none => (false, absErase aenv dst)
  | .andMask dst a mask =>
      match absLookup aenv a with
      | some ra =>
          if ra.fitsU32 then (true, absSet aenv dst (IntRange.andMaskNonneg ra mask))
          else (false, absErase aenv dst)
      | none => (false, absErase aenv dst)
  | .modConst dst a m =>
      match absLookup aenv a with
      | some ra =>
          if ra.fitsU32 && decide (0 < m) then (true, absSet aenv dst (IntRange.modConstNonneg ra m))
          else (false, absErase aenv dst)
      | none => (false, absErase aenv dst)
  | .kill dst =>
      (true, absErase aenv dst)
  | .checkFitsS32 src =>
      match absLookup aenv src with
      | some r => (r.fitsS32, aenv)
      | none   => (false, aenv)
  | .checkFitsU32 src =>
      match absLookup aenv src with
      | some r => (r.fitsU32, aenv)
      | none   => (false, aenv)
  | .checkShiftSafe src w =>
      match absLookup aenv src with
      | some r => (r.shiftSafe w, aenv)
      | none   => (false, aenv)
  | .checkNonZero src =>
      match absLookup aenv src with
      | some r => (!r.mayBeZero && (r.fitsU32 || r.fitsS32), aenv)
      | none   => (false, aenv)

/-- Run the abstract interpreter over an entire address-slice instruction list. -/
def checkAddrProgFrom : AbsAddrEnv → List AddrIrInstr → Bool
  | _, [] => true
  | aenv, ins :: rest =>
      let (ok, aenv') := stepAbsAddr aenv ins
      ok && checkAddrProgFrom aenv' rest

/-- Entry-point decidable verifier starting from an empty abstract environment. -/
def checkAddrProgSafe (prog : List AddrIrInstr) : Bool :=
  checkAddrProgFrom [] prog

private theorem int_toNat_cast_of_nonneg {x : Int} (h : 0 ≤ x) : ((x.toNat : Nat) : Int) = x := by
  omega

/-- **Single-Step Transfer Soundness (`stepAbsAddr_sound`):**
    Whenever `stepAbsAddr aenv ins = (true, aenv')` and `AbsEnvSound aenv env`,
    (1) `ConcreteCheckHolds ins env` holds, and
    (2) every concrete transition `StepConcreteAddr ins env env'` preserves `AbsEnvSound aenv' env'`. -/
theorem stepAbsAddr_sound (aenv : AbsAddrEnv) (ins : AddrIrInstr) (env : ConcreteAddrEnv)
    (hs : AbsEnvSound aenv env)
    (hok : (stepAbsAddr aenv ins).1 = true) :
    ConcreteCheckHolds ins env ∧
    ∀ env', StepConcreteAddr ins env env' → AbsEnvSound (stepAbsAddr aenv ins).2 env' := by
  cases ins with
  | movConst dst c =>
    refine ⟨trivial, fun env' hstep => ?_⟩
    cases hstep
    exact absEnvSound_set hs dst c (IntRange.const c) (IntRange.const_sound c)
  | movReg dst src =>
    refine ⟨trivial, fun env' hstep => ?_⟩
    cases hstep
    dsimp only [stepAbsAddr]
    cases hl : absLookup aenv src with
    | none => exact absEnvSound_erase hs dst (env src)
    | some r => exact absEnvSound_set hs dst (env src) r (hs src r hl)
  | movTid dst lim =>
    refine ⟨trivial, fun env' hstep => ?_⟩
    cases hstep with
    | movTid ht =>
      exact absEnvSound_set hs dst _ _ (IntRange.natRange_sound _ _ ht)
  | movParam dst lo hi =>
    refine ⟨trivial, fun env' hstep => ?_⟩
    cases hstep with
    | movParam hlo hhi =>
      exact absEnvSound_set hs dst _ ⟨lo, hi⟩ ⟨hlo, hhi⟩
  | add dst a b =>
    refine ⟨trivial, fun env' hstep => ?_⟩
    cases hstep
    dsimp only [stepAbsAddr]
    cases hla : absLookup aenv a with
    | none => exact absEnvSound_erase hs dst _
    | some ra =>
      cases hlb : absLookup aenv b with
      | none => exact absEnvSound_erase hs dst _
      | some rb => exact absEnvSound_set hs dst _ _ (IntRange.add_sound ra rb _ _ (hs a ra hla) (hs b rb hlb))
  | sub dst a b =>
    refine ⟨trivial, fun env' hstep => ?_⟩
    cases hstep
    dsimp only [stepAbsAddr]
    cases hla : absLookup aenv a with
    | none => exact absEnvSound_erase hs dst _
    | some ra =>
      cases hlb : absLookup aenv b with
      | none => exact absEnvSound_erase hs dst _
      | some rb => exact absEnvSound_set hs dst _ _ (IntRange.sub_sound ra rb _ _ (hs a ra hla) (hs b rb hlb))
  | neg dst a =>
    refine ⟨trivial, fun env' hstep => ?_⟩
    cases hstep
    dsimp only [stepAbsAddr]
    cases hla : absLookup aenv a with
    | none => exact absEnvSound_erase hs dst _
    | some ra => exact absEnvSound_set hs dst _ _ (IntRange.neg_sound ra _ (hs a ra hla))
  | mul dst a b =>
    refine ⟨trivial, fun env' hstep => ?_⟩
    cases hstep
    dsimp only [stepAbsAddr]
    cases hla : absLookup aenv a with
    | none => exact absEnvSound_erase hs dst _
    | some ra =>
      cases hlb : absLookup aenv b with
      | none => exact absEnvSound_erase hs dst _
      | some rb => exact absEnvSound_set hs dst _ _ (IntRange.mul_sound ra rb _ _ (hs a ra hla) (hs b rb hlb))
  | mad dst a b c =>
    refine ⟨trivial, fun env' hstep => ?_⟩
    cases hstep
    dsimp only [stepAbsAddr]
    cases hla : absLookup aenv a with
    | none => exact absEnvSound_erase hs dst _
    | some ra =>
      cases hlb : absLookup aenv b with
      | none => exact absEnvSound_erase hs dst _
      | some rb =>
        cases hlc : absLookup aenv c with
        | none => exact absEnvSound_erase hs dst _
        | some rc =>
          exact absEnvSound_set hs dst _ _ (IntRange.mad_sound ra rb rc _ _ _ (hs a ra hla) (hs b rb hlb) (hs c rc hlc))
  | shlConst dst a k =>
    refine ⟨trivial, fun env' hstep => ?_⟩
    cases hstep
    dsimp only [stepAbsAddr]
    cases hla : absLookup aenv a with
    | none => exact absEnvSound_erase hs dst _
    | some ra => exact absEnvSound_set hs dst _ _ (IntRange.shlConst_sound ra k _ (hs a ra hla))
  | shrNatConst dst a k =>
    dsimp only [stepAbsAddr] at hok ⊢
    cases hla : absLookup aenv a with
    | none => simp [hla] at hok
    | some ra =>
      simp only [hla] at hok ⊢
      cases hfit : ra.fitsU32 with
      | false => simp [hfit] at hok
      | true =>
        simp only [↓reduceIte]
        have hma := hs a ra hla
        have hex := fitsU32_exact ra (env a) hfit hma
        refine ⟨⟨hex.1, hex.2.1, hex.2.2.2⟩, fun env' hstep => ?_⟩
        cases hstep with
        | shrNatConst _ =>
          have hma' : ra.Mem ((env a).toNat : Int) := by
            rw [int_toNat_cast_of_nonneg hex.1]; exact hma
          exact absEnvSound_set hs dst _ _ (IntRange.shrNatConst_sound ra k (env a).toNat hma')
  | andMask dst a mask =>
    dsimp only [stepAbsAddr] at hok ⊢
    cases hla : absLookup aenv a with
    | none => simp [hla] at hok
    | some ra =>
      simp only [hla] at hok ⊢
      cases hfit : ra.fitsU32 with
      | false => simp [hfit] at hok
      | true =>
        simp only [↓reduceIte]
        have hma := hs a ra hla
        have hex := fitsU32_exact ra (env a) hfit hma
        refine ⟨⟨hex.1, hex.2.1, hex.2.2.2⟩, fun env' hstep => ?_⟩
        cases hstep with
        | andMask _ =>
          have hma' : ra.Mem ((env a).toNat : Int) := by
            rw [int_toNat_cast_of_nonneg hex.1]; exact hma
          exact absEnvSound_set hs dst _ _ (IntRange.andMaskNonneg_sound ra mask (env a).toNat hma')
  | modConst dst a m =>
    dsimp only [stepAbsAddr] at hok ⊢
    cases hla : absLookup aenv a with
    | none => simp [hla] at hok
    | some ra =>
      simp only [hla] at hok ⊢
      cases hfit : ra.fitsU32 with
      | false => simp [hfit] at hok
      | true =>
        by_cases hm : 0 < m
        · have hdec : decide (0 < m) = true := decide_eq_true hm
          simp only [hdec, Bool.and_self, ↓reduceIte]
          have hma := hs a ra hla
          have hex := fitsU32_exact ra (env a) hfit hma
          refine ⟨⟨hex.1, hex.2.1, hex.2.2.2, hm⟩, fun env' hstep => ?_⟩
          cases hstep with
          | modConst _ _ =>
            have hma' : ra.Mem ((env a).toNat : Int) := by
              rw [int_toNat_cast_of_nonneg hex.1]; exact hma
            exact absEnvSound_set hs dst _ _ (IntRange.modConstNonneg_sound ra m (env a).toNat hm hma')
        · have hdec : decide (0 < m) = false := decide_eq_false hm
          simp [hfit, hdec] at hok
  | kill dst =>
    refine ⟨trivial, fun env' hstep => ?_⟩
    cases hstep with
    | kill v => exact absEnvSound_erase hs dst v
  | checkFitsS32 src =>
    dsimp only [stepAbsAddr] at hok ⊢
    cases hl : absLookup aenv src with
    | none => simp [hl] at hok
    | some r =>
      simp only [hl] at hok ⊢
      refine ⟨fitsS32_exact r (env src) hok (hs src r hl), fun env' hstep => ?_⟩
      cases hstep; exact hs
  | checkFitsU32 src =>
    dsimp only [stepAbsAddr] at hok ⊢
    cases hl : absLookup aenv src with
    | none => simp [hl] at hok
    | some r =>
      simp only [hl] at hok ⊢
      refine ⟨fitsU32_exact r (env src) hok (hs src r hl), fun env' hstep => ?_⟩
      cases hstep; exact hs
  | checkShiftSafe src w =>
    dsimp only [stepAbsAddr] at hok ⊢
    cases hl : absLookup aenv src with
    | none => simp [hl] at hok
    | some r =>
      simp only [hl] at hok ⊢
      have hs0 := IntRange.shiftSafe_sound w r (env src) hok (hs src r hl)
      refine ⟨⟨hs0.1, hs0.2, fun hw => ?_⟩, fun env' hstep => ?_⟩
      · unfold truncU32
        exact Int.emod_eq_of_lt hs0.1 (by omega)
      · cases hstep; exact hs
  | checkNonZero src =>
    dsimp only [stepAbsAddr] at hok ⊢
    cases hl : absLookup aenv src with
    | none => simp [hl] at hok
    | some r =>
      simp only [hl] at hok ⊢
      have hparts : (!r.mayBeZero) = true ∧ (r.fitsU32 || r.fitsS32) = true := Bool.and_eq_true_iff.mp hok
      have hnz : r.mayBeZero = false := by cases hm : r.mayBeZero <;> simp [hm] at hparts ⊢
      have hne : env src ≠ 0 := IntRange.not_mayBeZero_sound r (env src) hnz (hs src r hl)
      have htrunc :
          (0 ≤ env src ∧ env src ≤ U32_MAX ∧ truncU32 (env src) ≠ 0) ∨
          (S32_MIN ≤ env src ∧ env src ≤ S32_MAX ∧ truncS32 (env src) ≠ 0) := by
        cases hfit : Bool.or_eq_true_iff.mp hparts.2 with
        | inl hu =>
            have hex := fitsU32_exact r (env src) hu (hs src r hl)
            exact Or.inl ⟨hex.1, hex.2.1, by rw [hex.2.2.2]; exact hne⟩
        | inr hs32 =>
            have hex := fitsS32_exact r (env src) hs32 (hs src r hl)
            exact Or.inr ⟨hex.1, hex.2.1, by rw [hex.2.2]; exact hne⟩
      refine ⟨⟨hne, htrunc⟩, fun env' hstep => ?_⟩
      cases hstep; exact hs

/-- Inductive program-level soundness from any sound starting abstract environment. -/
theorem checkAddrProgFrom_sound (prog : List AddrIrInstr) (aenv : AbsAddrEnv) (env : ConcreteAddrEnv)
    (hs : AbsEnvSound aenv env)
    (hok : checkAddrProgFrom aenv prog = true) :
    AllAddrChecksSafe prog env := by
  induction prog generalizing aenv env with
  | nil => trivial
  | cons ins rest ih =>
    unfold checkAddrProgFrom at hok
    have hsplit : (stepAbsAddr aenv ins).1 = true ∧ checkAddrProgFrom (stepAbsAddr aenv ins).2 rest = true := by
      cases h1 : (stepAbsAddr aenv ins).1 <;> simp [h1] at hok
      exact ⟨rfl, hok⟩
    obtain ⟨hchk, hnext⟩ := stepAbsAddr_sound aenv ins env hs hsplit.1
    exact ⟨hchk, fun env' hstep => ih (stepAbsAddr aenv ins).2 env' (hnext env' hstep) hsplit.2⟩

/-- **Main End-to-End ISA Address-Safety Soundness Theorem:**
    If `checkAddrProgSafe prog = true`, then for EVERY initial register state `env0`,
    EVERY thread ID, EVERY runtime parameter value in range, and EVERY arbitrary value
    produced by unmodeled instructions, every 32-bit widening check (`s32`/`u32`),
    shift-amount check, and divisor non-zero check in `prog` holds under exact hardware semantics. -/
theorem checkAddrProgSafe_sound (prog : List AddrIrInstr) (env0 : ConcreteAddrEnv)
    (hok : checkAddrProgSafe prog = true) :
    AllAddrChecksSafe prog env0 :=
  checkAddrProgFrom_sound prog [] env0 (absEnvSound_empty env0) hok

/-! ### 4. Compact `AddrIrBuilder` & `--emit-cert` Pretty-Printer -/

/-- True if `ins` is a safety-check sink instruction. -/
def AddrIrInstr.isCheck : AddrIrInstr → Bool
  | .checkFitsS32 _     => true
  | .checkFitsU32 _     => true
  | .checkShiftSafe _ _ => true
  | .checkNonZero _     => true
  | _                   => false

/-- Incremental builder mapping ISA register names to dense `Nat` indices (`0, 1, ...`)
    for fast kernel-checked `--emit-cert` programs. -/
structure AddrIrBuilder where
  regIds    : Std.HashMap String Nat := {}
  nextId    : Nat := 0
  instrs    : Array AddrIrInstr := #[]
  hasCheck  : Bool := false
  truncated : Bool := false
  maxInstrs : Nat := 128

def AddrIrBuilder.intern (b : AddrIrBuilder) (name : String) : Nat × AddrIrBuilder :=
  match b.regIds[name]? with
  | some id => (id, b)
  | none =>
      let id := b.nextId
      (id, { b with regIds := b.regIds.insert name id, nextId := id + 1 })

def AddrIrBuilder.fresh (b : AddrIrBuilder) : Nat × AddrIrBuilder :=
  (b.nextId, { b with nextId := b.nextId + 1 })

def AddrIrBuilder.push (b : AddrIrBuilder) (ins : AddrIrInstr) : AddrIrBuilder :=
  if b.truncated || b.instrs.size ≥ b.maxInstrs then { b with truncated := true }
  else { b with instrs := b.instrs.push ins, hasCheck := b.hasCheck || ins.isCheck }

/-- Trim trailing non-check instructions and validate via `checkAddrProgSafe`,
    returning `(prog, status)` where `status` is `"certified"`, `"refused_truncated_or_cfg"`,
    `"refused_check_failed"`, or `"none"`. Refuses to emit a certificate (`[]`) if the
    builder was truncated or encountered unmodeled indirect control flow. -/
def AddrIrBuilder.finalizeWithStatus (b : AddrIrBuilder) : List AddrIrInstr × String :=
  if b.truncated then ([], "refused_truncated_or_cfg")
  else if !b.hasCheck then ([], "none")
  else
    let arr := b.instrs
    let lastChk := Id.run do
      let mut lc := 0
      for i in [0:arr.size] do
        if arr[i]!.isCheck then lc := i + 1
      return lc
    let trimmed := (arr.extract 0 lastChk).toList
    if !trimmed.isEmpty && checkAddrProgSafe trimmed then (trimmed, "certified")
    else ([], "refused_check_failed")

def AddrIrBuilder.finalize (b : AddrIrBuilder) : List AddrIrInstr :=
  b.finalizeWithStatus.1

private def fmtAddrInt (v : Int) : String :=
  if v < 0 then s!"({v})" else s!"{v}"

/-- Render a single `AddrIrInstr` as valid Lean 4 syntax. -/
def fmtAddrIrInstr : AddrIrInstr → String
  | .movConst d c        => s!".movConst {d} {fmtAddrInt c}"
  | .movReg d s          => s!".movReg {d} {s}"
  | .movTid d lim        => s!".movTid {d} {lim}"
  | .movParam d lo hi    => s!".movParam {d} {fmtAddrInt lo} {fmtAddrInt hi}"
  | .add d a b           => s!".add {d} {a} {b}"
  | .sub d a b           => s!".sub {d} {a} {b}"
  | .neg d a             => s!".neg {d} {a}"
  | .mul d a b           => s!".mul {d} {a} {b}"
  | .mad d a b c         => s!".mad {d} {a} {b} {c}"
  | .shlConst d a k      => s!".shlConst {d} {a} {k}"
  | .shrNatConst d a k   => s!".shrNatConst {d} {a} {k}"
  | .andMask d a m       => s!".andMask {d} {a} {m}"
  | .modConst d a m      => s!".modConst {d} {a} {m}"
  | .kill d              => s!".kill {d}"
  | .checkFitsS32 s      => s!".checkFitsS32 {s}"
  | .checkFitsU32 s      => s!".checkFitsU32 {s}"
  | .checkShiftSafe s w  => s!".checkShiftSafe {s} {w}"
  | .checkNonZero s      => s!".checkNonZero {s}"

/-- Emit an end-to-end instruction-level `AllAddrChecksSafe` certificate theorem
    backed by `checkAddrProgSafe_sound` (`by decide`, zero `sorry`, standard axioms only). -/
def emitAddrIrCertLines (kIdx : Nat) (kTag isaLabel : String)
    (prog : List AddrIrInstr) : Array String :=
  if prog.isEmpty || !checkAddrProgSafe prog then #[]
  else
    let defNm := s!"k{kIdx}_{kTag}_addr_ir"
    let thmNm := s!"k{kIdx}_{kTag}_addr_ir_sound"
    let items := prog.map (fun ins => "  " ++ fmtAddrIrInstr ins)
    let body := String.intercalate ",\n" items
    #[
      s!"/-- Extracted {isaLabel} address-slice model ({prog.length} IR ops; parser/extractor are in the TCB). -/",
      s!"def {defNm} : List AddrIrInstr := [",
      body,
      "]",
      "",
      s!"/-- Mechanized soundness for the extracted {isaLabel} address-slice model `{defNm}`: every widening, shift, intermediate unsigned bitwise/mod, and non-zero divisor check in `{defNm}` holds under exact 32-bit truncation equivalence. -/",
      s!"theorem {thmNm} (env0 : ConcreteAddrEnv) :",
      s!"    AllAddrChecksSafe {defNm} env0 :=",
      s!"  checkAddrProgSafe_sound {defNm} env0 (by decide)",
      ""
    ]

end TileCert.Isa
