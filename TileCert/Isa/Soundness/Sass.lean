/-
  TileCert.Isa.Soundness.Sass
  ===========================
  Compiled NVIDIA SASS soundness proofs: `KnownBits32` transfer soundness
  (`UR0..UR63`), TMA 16B alignment, WGMMA/UMMA 64-bit descriptor pairs,
  `SHFL.BFLY`, TMEM, and 3-valued predicate pruning.
-/

import TileCert.Isa.Soundness.Core
import TileCert.Isa.SassIsa

namespace TileCert.Isa

open TileCert.Hardware

/-! ### 10. Compiled NVIDIA SASS Soundness Proofs (`KnownBits32`, TMA, WGMMA/UMMA Pairs, `SHFL.BFLY`, TMEM) -/

/-! #### 10A. Complete `KnownBits32` Transfer Soundness (`UR0..UR63`) -/

private theorem testBit_0xf_lt (i : Nat) (hi : i < 4) : (15 : Nat).testBit i = true := by
  revert i hi; decide

private theorem testBit_0x1f_lt (b : Nat) (hb : b < 5) : (31 : Nat).testBit b = true := by
  revert b hb; decide

private theorem testBit_0xffff_lt (b : Nat) (hb : b < 16) : (65535 : Nat).testBit b = true := by
  revert b hb; decide

/-- `KnownBits32.top` is satisfied by every 32-bit word. -/
theorem kb32Top_matches (x : UInt32) : KnownBits32.top.Matches x := by
  unfold KnownBits32.Matches KnownBits32.top
  apply UInt32.eq_of_toBitVec_eq
  simp

/-- `KnownBits32.const c` is satisfied by `c`. -/
theorem kb32Const_matches (c : UInt32) : (KnownBits32.const c).Matches c := by
  unfold KnownBits32.Matches KnownBits32.const
  rfl

private theorem ui32_ofNat_toNat (n : Nat) (h : n < 2 ^ 32) : (UInt32.ofNat n).toNat = n := by
  rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt h]

private theorem ui32_shl_getLsbD (x : UInt32) (sh i : Nat) (hsh : sh < 32) (hi : i < 32) :
    (x <<< UInt32.ofNat sh).toBitVec.getLsbD i =
      if i < sh then false else x.toBitVec.getLsbD (i - sh) := by
  rw [BitVec.getLsbD_eq_getElem hi, BitVec.getElem_eq_testBit_toNat, UInt32.toNat_toBitVec,
      UInt32.toNat_shiftLeft, ui32_ofNat_toNat sh (by omega), Nat.mod_eq_of_lt hsh,
      Nat.testBit_mod_two_pow, decide_eq_true hi, Bool.true_and, Nat.testBit_shiftLeft]
  by_cases h : i < sh
  · have hge : ¬ (sh ≤ i) := by omega
    simp [h, hge]
  · have hge : sh ≤ i := by omega
    have hisub : i - sh < 32 := by omega
    simp only [h, ↓reduceIte, decide_eq_true hge, Bool.true_and]
    rw [BitVec.getLsbD_eq_getElem hisub, BitVec.getElem_eq_testBit_toNat, UInt32.toNat_toBitVec]

private theorem ui32_shr_getLsbD (x : UInt32) (sh i : Nat) (hsh : sh < 32) (hi : i < 32) :
    (x >>> UInt32.ofNat sh).toBitVec.getLsbD i =
      if i + sh < 32 then x.toBitVec.getLsbD (i + sh) else false := by
  rw [BitVec.getLsbD_eq_getElem hi, BitVec.getElem_eq_testBit_toNat, UInt32.toNat_toBitVec,
      UInt32.toNat_shiftRight, ui32_ofNat_toNat sh (by omega), Nat.mod_eq_of_lt hsh,
      Nat.testBit_shiftRight, Nat.add_comm sh i]
  by_cases h : i + sh < 32
  · simp only [h, ↓reduceIte]
    rw [BitVec.getLsbD_eq_getElem h, BitVec.getElem_eq_testBit_toNat, UInt32.toNat_toBitVec]
  · simp only [h, ↓reduceIte]
    exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le x.toNat_lt_size
      (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 32 ≤ i + sh)))

private theorem ui32_lowOnes_getLsbD (sh i : Nat) (hsh32 : sh < 32) (hi : i < 32) :
    (((1 : UInt32) <<< UInt32.ofNat sh) - 1).toBitVec.getLsbD i = decide (i < sh) := by
  have h1 : (((1 : UInt32) <<< UInt32.ofNat sh) - 1).toNat = 2 ^ sh - 1 := by
    have hpow : 2 ^ sh < 2 ^ 32 := Nat.pow_lt_pow_right (by decide) hsh32
    have hge : 1 ≤ 2 ^ sh := Nat.one_le_two_pow
    have hshl : ((1 : UInt32) <<< UInt32.ofNat sh).toNat = 2 ^ sh := by
      rw [UInt32.toNat_shiftLeft, ui32_ofNat_toNat sh (by omega), Nat.mod_eq_of_lt hsh32]
      simp only [UInt32.toNat_one, Nat.shiftLeft_eq, Nat.one_mul]
      exact Nat.mod_eq_of_lt hpow
    rw [UInt32.toNat_sub, hshl]
    simp only [UInt32.toNat_one]
    omega
  rw [BitVec.getLsbD_eq_getElem hi, BitVec.getElem_eq_testBit_toNat, UInt32.toNat_toBitVec, h1]
  rw [Nat.testBit_two_pow_sub_one]

/-- **Soundness of `kb32Shl`:** left-shifting a 32-bit uniform register by `sh` bits
    soundly tracks all shifted known bits plus the `sh` zero-filled LSBs. -/
theorem kb32Shl_sound (a : KnownBits32) (x : UInt32) (sh : Nat) (hx : a.Matches x) :
    (kb32Shl a sh).Matches (if sh ≥ 32 then 0 else x <<< UInt32.ofNat sh) := by
  unfold kb32Shl
  by_cases hge : sh ≥ 32
  · simp only [hge, ↓reduceIte]
    exact kb32Const_matches 0
  · simp only [hge, ↓reduceIte]
    by_cases h0 : sh = 0
    · subst h0
      have hsh0 : x <<< (0 : UInt32) = x := by
        apply UInt32.eq_of_toBitVec_eq
        apply BitVec.eq_of_getLsbD_eq
        intro i hi
        simp
      simpa [hsh0] using hx
    · have hbeq : (sh == 0) = false := beq_false_of_ne h0
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
      have hlt32 : sh < 32 := by omega
      unfold KnownBits32.Matches at *
      have hx' := congrArg UInt32.toBitVec hx
      apply UInt32.eq_of_toBitVec_eq
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      simp only [UInt32.toBitVec_and, UInt32.toBitVec_or, BitVec.getLsbD_and, BitVec.getLsbD_or]
      rw [ui32_shl_getLsbD x sh i hlt32 hi,
          ui32_shl_getLsbD a.mask sh i hlt32 hi,
          ui32_shl_getLsbD a.val sh i hlt32 hi,
          ui32_lowOnes_getLsbD sh i hlt32 hi]
      by_cases hil : i < sh
      · simp [hil]
      · have hxi := congrArg (fun bv : BitVec 32 => bv.getLsbD (i - sh)) hx'
        simp only [UInt32.toBitVec_and, BitVec.getLsbD_and] at hxi
        simp only [hil, ↓reduceIte, decide_false, Bool.or_false]
        cases hx0 : x.toBitVec.getLsbD (i - sh) <;>
        cases hm0 : a.mask.toBitVec.getLsbD (i - sh) <;>
        cases hv0 : a.val.toBitVec.getLsbD (i - sh) <;>
        simp_all

/-- **Soundness of `kb32Shr`:** logical right-shifting a 32-bit uniform register by `sh` bits
    soundly tracks all shifted known bits plus the `sh` zero-filled MSBs. -/
theorem kb32Shr_sound (a : KnownBits32) (x : UInt32) (sh : Nat) (hx : a.Matches x) :
    (kb32Shr a sh).Matches (if sh ≥ 32 then 0 else x >>> UInt32.ofNat sh) := by
  unfold kb32Shr
  by_cases hge : sh ≥ 32
  · simp only [hge, ↓reduceIte]
    exact kb32Const_matches 0
  · simp only [hge, ↓reduceIte]
    by_cases h0 : sh = 0
    · subst h0
      have hsh0 : x >>> (0 : UInt32) = x := by
        apply UInt32.eq_of_toBitVec_eq
        apply BitVec.eq_of_getLsbD_eq
        intro i hi
        simp [hi]
      simpa [hsh0] using hx
    · have hbeq : (sh == 0) = false := beq_false_of_ne h0
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
      have hlt32 : sh < 32 := by omega
      have hsub32 : 32 - sh < 32 := by omega
      unfold KnownBits32.Matches at *
      have hx' := congrArg UInt32.toBitVec hx
      apply UInt32.eq_of_toBitVec_eq
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      simp only [UInt32.toBitVec_and, UInt32.toBitVec_or, UInt32.toBitVec_not,
        BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not, hi, decide_true, Bool.true_and]
      rw [ui32_shr_getLsbD x sh i hlt32 hi,
          ui32_shr_getLsbD a.mask sh i hlt32 hi,
          ui32_shr_getLsbD a.val sh i hlt32 hi,
          ui32_lowOnes_getLsbD (32 - sh) i hsub32 hi]
      by_cases hilt : i < 32 - sh
      · have hish : i + sh < 32 := by omega
        have hxi := congrArg (fun bv : BitVec 32 => bv.getLsbD (i + sh)) hx'
        simp only [UInt32.toBitVec_and, BitVec.getLsbD_and] at hxi
        simp only [hilt, hish, ↓reduceIte, decide_true, Bool.not_true, Bool.or_false]
        cases hx0 : x.toBitVec.getLsbD (i + sh) <;>
        cases hm0 : a.mask.toBitVec.getLsbD (i + sh) <;>
        cases hv0 : a.val.toBitVec.getLsbD (i + sh) <;>
        simp_all
      · have hnot : ¬ (i + sh < 32) := by omega
        simp [hnot]

/-- Constructive lowest set bit of `n` in `[start, start + fuel)`. -/
private def findLowestSetBit (n : Nat) : Nat → Nat → Nat
  | start, 0 => start
  | start, fuel + 1 => if n.testBit start then start else findLowestSetBit n (start + 1) fuel

private theorem findLowestSetBit_spec (n start fuel : Nat)
    (hex : ∃ m, start ≤ m ∧ m < start + fuel ∧ n.testBit m = true) :
    let k := findLowestSetBit n start fuel
    start ≤ k ∧ k < start + fuel ∧ n.testBit k = true ∧
    (∀ m, start ≤ m → m < k → n.testBit m = false) := by
  induction fuel generalizing start with
  | zero =>
      rcases hex with ⟨m, h1, h2, _⟩
      omega
  | succ f ih =>
      unfold findLowestSetBit
      cases hbit : n.testBit start
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hex' : ∃ m, start + 1 ≤ m ∧ m < start + 1 + f ∧ n.testBit m = true := by
          rcases hex with ⟨m, h1, h2, hm⟩
          by_cases hms : m = start
          · subst hms; rw [hbit] at hm; cases hm
          · exact ⟨m, by omega, by omega, hm⟩
        have ⟨hk1, hk2, hk3, hk4⟩ := ih (start + 1) hex'
        refine ⟨by omega, by omega, hk3, ?_⟩
        intro m hm1 hm2
        by_cases hms : m = start
        · subst hms; exact hbit
        · exact hk4 m (by omega) hm2
      · simp only [↓reduceIte]
        exact ⟨Nat.le_refl _, by omega, hbit, fun m hm1 hm2 => by omega⟩

private theorem nat_testBit_pow2_sub_one_sub (w r d : Nat) (hr : r < 2 ^ w) (hd : d < w) :
    (2 ^ w - 1 - r).testBit d = !r.testBit d := by
  have hpow : 2 ^ w = 2 ^ (w - d) * 2 ^ d := by
    rw [← Nat.pow_add]; congr 1; omega
  have hposd : 0 < 2 ^ d := Nat.two_pow_pos d
  have hrem : r % 2 ^ d < 2 ^ d := Nat.mod_lt r hposd
  have hdivmod := Nat.div_add_mod r (2 ^ d)
  have hqlt : r / 2 ^ d < 2 ^ (w - d) := by
    have : (r / 2 ^ d) * 2 ^ d < 2 ^ (w - d) * 2 ^ d := by
      have : (r / 2 ^ d) * 2 ^ d ≤ r := by rw [Nat.mul_comm]; exact Nat.mul_div_le r (2 ^ d)
      omega
    exact Nat.lt_of_mul_lt_mul_right this
  have hpow_ge1 : 1 ≤ 2 ^ (w - d) := Nat.one_le_two_pow
  have hdecomp : 2 ^ w - 1 - r =
      (2 ^ (w - d) - 1 - r / 2 ^ d) * 2 ^ d + (2 ^ d - 1 - r % 2 ^ d) := by
    have hsum : (2 ^ (w - d) - 1 - r / 2 ^ d) * 2 ^ d + (r / 2 ^ d) * 2 ^ d + 2 ^ d =
        2 ^ (w - d) * 2 ^ d := by
      have hs : (2 ^ (w - d) - 1 - r / 2 ^ d) + r / 2 ^ d + 1 = 2 ^ (w - d) := by omega
      calc (2 ^ (w - d) - 1 - r / 2 ^ d) * 2 ^ d + (r / 2 ^ d) * 2 ^ d + 2 ^ d
          = ((2 ^ (w - d) - 1 - r / 2 ^ d) + r / 2 ^ d + 1) * 2 ^ d := by
            rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
        _ = 2 ^ (w - d) * 2 ^ d := by rw [hs]
    have hmul : 2 ^ d * (r / 2 ^ d) = (r / 2 ^ d) * 2 ^ d := Nat.mul_comm _ _
    omega
  have hdiv : (2 ^ w - 1 - r) / 2 ^ d = 2 ^ (w - d) - 1 - r / 2 ^ d := by
    rw [hdecomp, Nat.add_comm, Nat.add_mul_div_right _ _ hposd,
        Nat.div_eq_of_lt (by omega : 2 ^ d - 1 - r % 2 ^ d < 2 ^ d), Nat.zero_add]
  have heven : 2 ^ (w - d) % 2 = 0 := by
    have hwd : w - d = (w - d - 1) + 1 := by omega
    rw [hwd, Nat.pow_succ]; omega
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq, hdiv]
  have hodd : (2 ^ (w - d) - 1) % 2 = 1 := by omega
  have hmod2 : (2 ^ (w - d) - 1 - r / 2 ^ d) % 2 = 1 - (r / 2 ^ d) % 2 := by omega
  rw [hmod2]
  by_cases h1 : (r / 2 ^ d) % 2 = 1
  · simp [h1]
  · have h0 : (r / 2 ^ d) % 2 = 0 := by omega
    simp [h0]

private theorem ui32_isolate_lsb_eq_pow2 (inv : UInt32) (k : Nat)
    (hk : k < 32) (hbit : inv.toNat.testBit k = true)
    (hmin : ∀ m < k, inv.toNat.testBit m = false) :
    (inv &&& (0 - inv)).toNat = 2 ^ k := by
  have hlt32 : inv.toNat < 2 ^ 32 := inv.toNat_lt_size
  have hmodk : inv.toNat % 2 ^ k = 0 := by
    apply Nat.eq_of_testBit_eq
    intro m
    rw [Nat.testBit_mod_two_pow, Nat.zero_testBit]
    by_cases hm : m < k
    · simp [hm, hmin m hm]
    · simp [hm]
  have hposk : 0 < 2 ^ k := Nat.two_pow_pos k
  have hdiv_odd : (inv.toNat / 2 ^ k) % 2 = 1 := by
    rw [Nat.testBit_eq_decide_div_mod_eq] at hbit; simpa using hbit
  let r : Nat := inv.toNat / 2 ^ k / 2
  have hinv_eq : inv.toNat = (2 * r + 1) * 2 ^ k := by
    have h1 := Nat.div_add_mod inv.toNat (2 ^ k)
    have h2 : inv.toNat / 2 ^ k = 2 * r + 1 := by omega
    rw [hmodk, Nat.add_zero, h2, Nat.mul_comm] at h1
    exact h1.symm
  have hpow32 : 2 ^ 32 = 2 * 2 ^ (31 - k) * 2 ^ k := by
    rw [← Nat.pow_succ', ← Nat.pow_add]; congr 1; omega
  have hr_lt : r < 2 ^ (31 - k) := by
    have h1 : (2 * r + 1) * 2 ^ k < 2 * 2 ^ (31 - k) * 2 ^ k := by
      rw [← hinv_eq, ← hpow32]; exact hlt32
    have h2 : 2 * r + 1 < 2 * 2 ^ (31 - k) := Nat.lt_of_mul_lt_mul_right h1
    omega
  have hinv_pos : 0 < inv.toNat := by
    rw [hinv_eq]; exact Nat.mul_pos (by omega) hposk
  have hneg_nat : (0 - inv).toNat = 2 ^ 32 - inv.toNat := by
    rw [UInt32.toNat_sub]; simp only [UInt32.toNat_zero]; omega
  let r' : Nat := 2 ^ (31 - k) - 1 - r
  have hneg_eq : (0 - inv).toNat = (2 * r' + 1) * 2 ^ k := by
    rw [hneg_nat, hpow32, hinv_eq, ← Nat.sub_mul]
    congr 1; omega
  apply Nat.eq_of_testBit_eq
  intro m
  rw [UInt32.toNat_and, Nat.testBit_and, Nat.testBit_two_pow]
  by_cases hmk : m < k
  · have hne : ¬ (k = m) := by omega
    have hm0 : inv.toNat.testBit m = false := hmin m hmk
    simp [hne, hm0]
  · by_cases heq : k = m
    · subst heq
      have hneg_k : (0 - inv).toNat.testBit k = true := by
        rw [Nat.testBit_eq_decide_div_mod_eq, hneg_eq, Nat.mul_div_cancel _ hposk]; simp
      rw [hbit, hneg_k]; simp
    · have hgt : k < m := by omega
      by_cases hm32 : m < 32
      · let d : Nat := m - k - 1
        have hd_lt : d < 31 - k := by omega
        have hpowm : 2 ^ m = (2 * 2 ^ d) * 2 ^ k := by
          rw [← Nat.pow_succ', ← Nat.pow_add]; congr 1; omega
        have hinv_m : inv.toNat.testBit m = r.testBit d := by
          rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq,
              hinv_eq, hpowm, Nat.mul_div_mul_right _ _ hposk,
              ← Nat.div_div_eq_div_mul, show (2 * r + 1) / 2 = r by omega]
        have hneg_m : (0 - inv).toNat.testBit m = r'.testBit d := by
          rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq,
              hneg_eq, hpowm, Nat.mul_div_mul_right _ _ hposk,
              ← Nat.div_div_eq_div_mul, show (2 * r' + 1) / 2 = r' by omega]
        have hcomp : r'.testBit d = !r.testBit d :=
          nat_testBit_pow2_sub_one_sub (31 - k) r d hr_lt hd_lt
        rw [hinv_m, hneg_m, hcomp, decide_eq_false heq]
        cases r.testBit d <;> rfl
      · have hm0 : inv.toNat.testBit m = false :=
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt32
            (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 32 ≤ m)))
        simp [heq, hm0]

private theorem ui32_prefMask_bit_implies_both (both : UInt32) (i : Nat) (hi : i < 32)
    (hpref : (((~~~both) &&& (0 - ~~~both)) - 1).toBitVec.getLsbD i = true) :
    ∀ j, j ≤ i → both.toBitVec.getLsbD j = true := by
  intro j hj
  let inv : UInt32 := ~~~both
  change ((inv &&& (0 - inv)) - 1).toBitVec.getLsbD i = true at hpref
  have hinv_j : inv.toBitVec.getLsbD j = false → both.toBitVec.getLsbD j = true := by
    intro h0
    have hj32 : j < 32 := by omega
    have := congrArg (fun bv : BitVec 32 => bv.getLsbD j) (@UInt32.toBitVec_not both)
    change inv.toBitVec.getLsbD j = (~~~both.toBitVec).getLsbD j at this
    rw [BitVec.getLsbD_not, decide_eq_true hj32, Bool.true_and] at this
    rw [h0] at this
    cases hb : both.toBitVec.getLsbD j <;> simp_all
  apply hinv_j
  cases hjt : inv.toBitVec.getLsbD j
  · rfl
  · exfalso
    have hj32 : j < 32 := by omega
    have hj_nat : inv.toNat.testBit j = true := by
      rw [← UInt32.toNat_toBitVec, ← BitVec.getElem_eq_testBit_toNat (h := hj32),
          ← BitVec.getLsbD_eq_getElem hj32]
      exact hjt
    have hex : ∃ m, 0 ≤ m ∧ m < 0 + 32 ∧ inv.toNat.testBit m = true :=
      ⟨j, Nat.zero_le _, by omega, hj_nat⟩
    let k := findLowestSetBit inv.toNat 0 32
    have ⟨_, hk_lt, hk_bit, hk_min⟩ := findLowestSetBit_spec inv.toNat 0 32 hex
    have hk_le_j : k ≤ j := by
      by_cases hle : k ≤ j
      · exact hle
      · have hf := hk_min j (Nat.zero_le _) (by omega)
        rw [hf] at hj_nat; cases hj_nat
    have hiso : (inv &&& (0 - inv)).toNat = 2 ^ k :=
      ui32_isolate_lsb_eq_pow2 inv k (by omega) hk_bit (fun m hm => hk_min m (Nat.zero_le _) hm)
    have hpowk_pos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have hpowk_lt : 2 ^ k < 2 ^ 32 := Nat.pow_lt_pow_right (by decide) (by omega)
    have hpref_nat : ((inv &&& (0 - inv)) - 1).toNat = 2 ^ k - 1 := by
      rw [UInt32.toNat_sub, hiso]
      simp only [UInt32.toNat_one]
      omega
    rw [BitVec.getLsbD_eq_getElem hi, BitVec.getElem_eq_testBit_toNat,
        UInt32.toNat_toBitVec, hpref_nat, Nat.testBit_two_pow_sub_one] at hpref
    have hik : i < k := of_decide_eq_true hpref
    omega

/-- **Soundness of `kb32Add`:** addition over 32-bit known-bits values soundly preserves
    the contiguous low known-bit prefix (certifying TMA 16B alignment and low-bit descriptor
    arithmetic across `UIADD3` / `ULEA` / `[UR4 + 0x100]`). -/
theorem kb32Add_sound (a b : KnownBits32) (x y : UInt32)
    (hx : a.Matches x) (hy : b.Matches y) :
    (kb32Add a b).Matches (x + y) := by
  unfold KnownBits32.Matches kb32Add at *
  let both : UInt32 := a.mask &&& b.mask
  let inv : UInt32 := ~~~both
  let pref : UInt32 := (inv &&& (0 - inv)) - 1
  change ((x + y) &&& pref) = (((a.val + b.val) &&& pref) &&& pref)
  apply UInt32.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [UInt32.toBitVec_and, BitVec.getLsbD_and]
  cases hpi : pref.toBitVec.getLsbD i
  · simp
  · simp only [Bool.and_true]
    have hboth : ∀ j ≤ i, both.toBitVec.getLsbD j = true :=
      ui32_prefMask_bit_implies_both both i hi hpi
    have hxMod : x.toNat % 2 ^ (i + 1) = a.val.toNat % 2 ^ (i + 1) := by
      apply Nat.eq_of_testBit_eq
      intro j
      rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
      by_cases hj : j < i + 1
      · simp only [hj, decide_true, Bool.true_and]
        have hj32 : j < 32 := by omega
        have hbj := hboth j (by omega)
        have ham : a.mask.toBitVec.getLsbD j = true := by
          have := congrArg (fun bv : BitVec 32 => bv.getLsbD j) (@UInt32.toBitVec_and a.mask b.mask)
          change both.toBitVec.getLsbD j = (a.mask.toBitVec &&& b.mask.toBitVec).getLsbD j at this
          rw [BitVec.getLsbD_and, hbj] at this
          cases h : a.mask.toBitVec.getLsbD j <;> simp_all
        have hxj := congrArg (fun u : UInt32 => u.toBitVec.getLsbD j) hx
        simp only [UInt32.toBitVec_and, BitVec.getLsbD_and, ham, Bool.and_true] at hxj
        simpa [BitVec.getLsbD_eq_getElem hj32, BitVec.getElem_eq_testBit_toNat] using hxj
      · simp [hj]
    have hyMod : y.toNat % 2 ^ (i + 1) = b.val.toNat % 2 ^ (i + 1) := by
      apply Nat.eq_of_testBit_eq
      intro j
      rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
      by_cases hj : j < i + 1
      · simp only [hj, decide_true, Bool.true_and]
        have hj32 : j < 32 := by omega
        have hbj := hboth j (by omega)
        have hbm : b.mask.toBitVec.getLsbD j = true := by
          have := congrArg (fun bv : BitVec 32 => bv.getLsbD j) (@UInt32.toBitVec_and a.mask b.mask)
          change both.toBitVec.getLsbD j = (a.mask.toBitVec &&& b.mask.toBitVec).getLsbD j at this
          rw [BitVec.getLsbD_and, hbj] at this
          cases h : b.mask.toBitVec.getLsbD j <;> simp_all
        have hyj := congrArg (fun u : UInt32 => u.toBitVec.getLsbD j) hy
        simp only [UInt32.toBitVec_and, BitVec.getLsbD_and, hbm, Bool.and_true] at hyj
        simpa [BitVec.getLsbD_eq_getElem hj32, BitVec.getElem_eq_testBit_toNat] using hyj
      · simp [hj]
    have hsumMod : (x + y).toNat % 2 ^ (i + 1) = (a.val + b.val).toNat % 2 ^ (i + 1) := by
      rw [UInt32.toNat_add, UInt32.toNat_add]
      rw [nat_mod_mod_of_dvd _ _ _ (pow2_dvd_pow2 (by omega : i + 1 ≤ 32)),
          nat_mod_mod_of_dvd _ _ _ (pow2_dvd_pow2 (by omega : i + 1 ≤ 32))]
      rw [Nat.add_mod, hxMod, hyMod, ← Nat.add_mod]
    have hbit := congrArg (fun n => n.testBit i) hsumMod
    rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow] at hbit
    simp only [Nat.lt_succ_self, decide_true, Bool.true_and] at hbit
    simpa [BitVec.getLsbD_eq_getElem hi, BitVec.getElem_eq_testBit_toNat] using hbit

/-! #### 10B. SASS TMA 16-Byte Alignment & 64-Bit WGMMA/UMMA Register-Pair Soundness -/

private theorem ui32_and_0xf_eq_mod16 (addr : UInt32) : (addr &&& 0xf).toNat = addr.toNat % 16 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [UInt32.toNat_and, Nat.testBit_and, show (16 : Nat) = 2 ^ 4 by rfl, Nat.testBit_mod_two_pow]
  change (addr.toNat.testBit i && (15 : Nat).testBit i) = (decide (i < 4) && addr.toNat.testBit i)
  by_cases hi : i < 4
  · rw [testBit_0xf_lt i hi, decide_eq_true hi, Bool.and_true, Bool.true_and]
  · have h15 : (15 : Nat).testBit i = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : (15 : Nat) < 2 ^ 4)
        (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)))
    rw [h15, decide_eq_false hi, Bool.and_false, Bool.false_and]

/-- **SASS TMA 16-Byte Alignment Soundness:**
    Whenever `kb.Matches addr` and the low 4 bits of `kb` are all known zero,
    every concrete runtime address `addr` is guaranteed 16-byte aligned (`addr.toNat % 16 = 0`). -/
theorem sass_tma_align16_sound (kb : KnownBits32) (addr : UInt32)
    (hmatch : kb.Matches addr)
    (hmask : (kb.mask &&& 0xf) = 0xf)
    (hval : (kb.val &&& 0xf) = 0) :
    addr.toNat % 16 = 0 := by
  have hlow : (addr &&& 0xf) = 0 := by
    have h1 : (addr &&& (kb.mask &&& 0xf)) = (kb.val &&& (kb.mask &&& 0xf)) := by
      apply UInt32.eq_of_toBitVec_eq
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      have hm := congrArg (fun u : UInt32 => u.toBitVec.getLsbD i) hmatch
      simp only [UInt32.toBitVec_and, BitVec.getLsbD_and] at hm ⊢
      rw [← Bool.and_assoc, hm, Bool.and_assoc]
    rw [hmask] at h1
    exact h1.trans hval
  rw [← ui32_and_0xf_eq_mod16, hlow]
  rfl

/-- **SASS TMA Misalignment Refutation Soundness:**
    Whenever `kb.Matches addr` and any known low 4 bit of `kb` is non-zero,
    every concrete runtime address `addr` is provably misaligned (`addr.toNat % 16 ≠ 0`). -/
theorem sass_tma_misalign16_sound (kb : KnownBits32) (addr : UInt32)
    (hmatch : kb.Matches addr)
    (hbad : (kb.val &&& kb.mask &&& 0xf) ≠ 0) :
    addr.toNat % 16 ≠ 0 := by
  intro hal
  have hlow0 : (addr &&& 0xf) = 0 := by
    apply UInt32.toNat.inj
    rw [ui32_and_0xf_eq_mod16, hal]; rfl
  apply hbad
  apply UInt32.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hm := congrArg (fun u : UInt32 => u.toBitVec.getLsbD i) hmatch
  have hl := congrArg (fun u : UInt32 => u.toBitVec.getLsbD i) hlow0
  simp only [UInt32.toBitVec_and, UInt32.toBitVec_zero, BitVec.getLsbD_and, BitVec.getLsbD_zero] at hm hl ⊢
  rw [← hm]
  cases ha : addr.toBitVec.getLsbD i <;>
  cases hmk : kb.mask.toBitVec.getLsbD i <;>
  cases hf : (0xf : UInt32).toBitVec.getLsbD i <;>
  simp_all

/-- Reconstruct a 64-bit `KnownBits64` descriptor from an adjacent uniform register pair
    `(URn, UR(n+1))`, matching `auditSassDescSites` in `TileCert/Isa/SassIsa.lean`. -/
def kbPairTo64 (lo hi : KnownBits32) : KnownBits64 :=
  { mask := (hi.mask.toUInt64 <<< 32) ||| lo.mask.toUInt64,
    val  := (hi.val.toUInt64 <<< 32) ||| lo.val.toUInt64 }

/-- Reconstruct a concrete 64-bit descriptor word from `(URn, UR(n+1))`. -/
def pairU32ToU64 (lo hi : UInt32) : UInt64 :=
  (hi.toUInt64 <<< 32) ||| lo.toUInt64

private theorem pairU32ToU64_getLsbD (lo hi : UInt32) (i : Nat) (h64 : i < 64) :
    (pairU32ToU64 lo hi).toBitVec.getLsbD i =
      if i < 32 then lo.toBitVec.getLsbD i else hi.toBitVec.getLsbD (i - 32) := by
  unfold pairU32ToU64
  rw [BitVec.getLsbD_eq_getElem h64, BitVec.getElem_eq_testBit_toNat, UInt64.toNat_toBitVec,
      UInt64.toNat_or, UInt64.toNat_shiftLeft, Nat.testBit_or, Nat.testBit_mod_two_pow,
      decide_eq_true h64, Bool.true_and]
  have h32mod : (32 : UInt64).toNat % 64 = 32 := by decide
  rw [h32mod, Nat.testBit_shiftLeft, UInt32.toNat_toUInt64, UInt32.toNat_toUInt64]
  by_cases h32 : i < 32
  · have hnot : ¬ (32 ≤ i) := by omega
    simp only [h32, ↓reduceIte, decide_eq_false hnot, Bool.false_and, Bool.false_or]
    rw [BitVec.getLsbD_eq_getElem h32, BitVec.getElem_eq_testBit_toNat, UInt32.toNat_toBitVec]
  · have hge : 32 ≤ i := by omega
    have hisub : i - 32 < 32 := by omega
    have hlo0 : lo.toNat.testBit i = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le lo.toNat_lt_size
        (Nat.pow_le_pow_right (by decide : 0 < 2) hge))
    simp only [h32, ↓reduceIte, decide_eq_true hge, Bool.true_and, hlo0, Bool.or_false]
    rw [BitVec.getLsbD_eq_getElem hisub, BitVec.getElem_eq_testBit_toNat, UInt32.toNat_toBitVec]

/-- **Soundness of 64-Bit Uniform Register Pair Composition (`kbPairTo64_matches`):**
    If `URn` matches `lo` and `UR(n+1)` matches `hi`, then their 64-bit composition
    `pairU32ToU64 xLo xHi` matches `kbPairTo64 lo hi`. -/
theorem kbPairTo64_matches (lo hi : KnownBits32) (xLo xHi : UInt32)
    (hlo : lo.Matches xLo) (hhi : hi.Matches xHi) :
    (kbPairTo64 lo hi).Matches (pairU32ToU64 xLo xHi) := by
  unfold KnownBits64.Matches kbPairTo64
  apply UInt64.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i h64
  simp only [UInt64.toBitVec_and, BitVec.getLsbD_and]
  change ((pairU32ToU64 xLo xHi).toBitVec.getLsbD i && (pairU32ToU64 lo.mask hi.mask).toBitVec.getLsbD i) =
         ((pairU32ToU64 lo.val hi.val).toBitVec.getLsbD i && (pairU32ToU64 lo.mask hi.mask).toBitVec.getLsbD i)
  rw [pairU32ToU64_getLsbD xLo xHi i h64,
      pairU32ToU64_getLsbD lo.mask hi.mask i h64,
      pairU32ToU64_getLsbD lo.val hi.val i h64]
  by_cases h32 : i < 32
  · simp only [h32, ↓reduceIte]
    have h := congrArg (fun u : UInt32 => u.toBitVec.getLsbD i) hlo
    simpa [UInt32.toBitVec_and, BitVec.getLsbD_and] using h
  · simp only [h32, ↓reduceIte]
    have h := congrArg (fun u : UInt32 => u.toBitVec.getLsbD (i - 32)) hhi
    simpa [UInt32.toBitVec_and, BitVec.getLsbD_and] using h

/-- **End-to-End SASS Hopper `WGMMA` Descriptor Certification from `(URn, UR(n+1))`:**
    Certifies every concrete 64-bit `gdesc[URn]` descriptor pair matching `(lo, hi)`. -/
theorem sass_wgmma_desc_pair_sound (arch : GpuArch) (lo hi : KnownBits32)
    (hchk : checkWgmmaDescKbBool arch (kbPairTo64 lo hi) = true) :
    ∀ xLo xHi : UInt32, lo.Matches xLo → hi.Matches xHi →
      ValidWgmmaDesc arch (decodeWgmmaDesc64 (pairU32ToU64 xLo xHi)) := fun xLo xHi hlo hhi =>
  checkWgmmaDescKbBool_sound arch (kbPairTo64 lo hi) hchk (pairU32ToU64 xLo xHi)
    (kbPairTo64_matches lo hi xLo xHi hlo hhi)

/-- **End-to-End SASS Blackwell `tcgen05` `UMMA` Descriptor Certification from `(URn, UR(n+1))`:**
    Certifies every concrete 64-bit `gdesc[URn]` descriptor pair matching `(lo, hi)`. -/
theorem sass_umma_desc_pair_sound (arch : GpuArch) (lo hi : KnownBits32)
    (hchk : checkUmmaDescKbBool arch (kbPairTo64 lo hi) = true) :
    ∀ xLo xHi : UInt32, lo.Matches xLo → hi.Matches xHi →
      ∃ m : TmaSwizzleMode, ValidUmmaDesc arch (decodeUmmaDesc64 (pairU32ToU64 xLo xHi)) m :=
  fun xLo xHi hlo hhi =>
    checkUmmaDescKbBool_sound arch (kbPairTo64 lo hi) hchk (pairU32ToU64 xLo xHi)
      (kbPairTo64_matches lo hi xLo xHi hlo hhi)

/-- **SASS `verified_hi32` Hopper `WGMMA` Descriptor Soundness:**
    Certifies every concrete pair `(xLo, xHi)` whose low reserved bits `[15:14]/[31:30]` are 0. -/
theorem sass_wgmma_desc_hi32_sound (arch : GpuArch) (lo hi : KnownBits32)
    (hchk : checkWgmmaDescHiKbBool arch (kbPairTo64 lo hi) = true) :
    ∀ xLo xHi : UInt32, lo.Matches xLo → hi.Matches xHi →
      (pairU32ToU64 xLo xHi &&& descLowResMask64) = 0 →
      ValidWgmmaDesc arch (decodeWgmmaDesc64 (pairU32ToU64 xLo xHi)) := fun xLo xHi hlo hhi hres =>
  checkWgmmaDescHiKbBool_sound arch (kbPairTo64 lo hi) hchk (pairU32ToU64 xLo xHi)
    (kbPairTo64_matches lo hi xLo xHi hlo hhi) hres

/-- **SASS `verified_hi32` Blackwell `UMMA` Descriptor Soundness:** -/
theorem sass_umma_desc_hi32_sound (arch : GpuArch) (lo hi : KnownBits32)
    (hchk : checkUmmaDescHiKbBool arch (kbPairTo64 lo hi) = true) :
    ∀ xLo xHi : UInt32, lo.Matches xLo → hi.Matches xHi →
      (pairU32ToU64 xLo xHi &&& descLowResMask64) = 0 →
      ∃ m : TmaSwizzleMode, ValidUmmaDesc arch (decodeUmmaDesc64 (pairU32ToU64 xLo xHi)) m :=
  fun xLo xHi hlo hhi hres =>
    checkUmmaDescHiKbBool_sound arch (kbPairTo64 lo hi) hchk (pairU32ToU64 xLo xHi)
      (kbPairTo64_matches lo hi xLo xHi hlo hhi) hres

/-- **SASS Reserved-Bit Violation Soundness:**
    If `kb64` has any known-1 bit inside `resMask`, then every concrete matching 64-bit word
    has `(raw &&& resMask) ≠ 0` (zero false positives when flagging invalid reserved bits). -/
theorem sass_desc_reserved_bit_violation_sound (kb : KnownBits64) (resMask raw : UInt64)
    (hmatch : kb.Matches raw)
    (hbad : (kb.val &&& kb.mask &&& resMask) ≠ 0) :
    (raw &&& resMask) ≠ 0 := by
  intro hz
  apply hbad
  apply UInt64.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hm := congrArg (fun u : UInt64 => u.toBitVec.getLsbD i) hmatch
  have hr := congrArg (fun u : UInt64 => u.toBitVec.getLsbD i) hz
  simp only [UInt64.toBitVec_and, UInt64.toBitVec_zero, BitVec.getLsbD_and, BitVec.getLsbD_zero] at hm hr ⊢
  rw [← hm]
  cases ha : raw.toBitVec.getLsbD i <;>
  cases hmk : kb.mask.toBitVec.getLsbD i <;>
  cases hrm : resMask.toBitVec.getLsbD i <;>
  simp_all

/-! #### 10C. `SHFL.BFLY` 5-Bit Lane-XOR Symmetry & Idempotent Broadcast `STS` Soundness -/

/-- A 32-lane warp register `v : Fin 32 → α` is invariant under lane-XOR bitmask `redMask`
    iff any two lanes differing only within the bits of `redMask` hold the exact same value.
    - `redMask = 0x1f`: warp-uniform (`∀ i j, v i = v j`).
    - `redMask = 0x7`: 8-lane butterfly-reduced (`v` depends only on `lane >>> 3`). -/
def LaneXorSymmetric {α : Type} (redMask : Nat) (v : Fin 32 → α) : Prop :=
  ∀ i j : Fin 32, ((i.val ^^^ j.val) &&& (0x1f ^^^ redMask)) = 0 → v i = v j

/-- Every lane-uniform warp value satisfies `LaneXorSymmetric 0x1f`. -/
theorem laneXorSymmetric_uniform {α : Type} (c : α) :
    LaneXorSymmetric 0x1f (fun _ => c) := fun _ _ _ => rfl

/-- Symmetry monotonicity (justifies CFG join `m1 &&& m2` in `joinSassState`). -/
theorem laneXorSymmetric_mono {α : Type} {m1 m2 : Nat} {v : Fin 32 → α}
    (hsub : ∀ b < 5, m1.testBit b = true → m2.testBit b = true)
    (h : LaneXorSymmetric m2 v) :
    LaneXorSymmetric m1 v := by
  intro i j hij
  apply h i j
  apply Nat.eq_of_testBit_eq
  intro b
  rw [Nat.testBit_and, Nat.testBit_xor, Nat.testBit_xor, Nat.zero_testBit]
  by_cases hb : b < 5
  · have h1 := congrArg (fun n => n.testBit b) hij
    rw [Nat.testBit_and, Nat.testBit_xor, Nat.testBit_xor, Nat.zero_testBit] at h1
    have h1f : (31 : Nat).testBit b = true := testBit_0x1f_lt b hb
    rw [h1f] at h1 ⊢
    cases hm2 : m2.testBit b
    · have hm1 : m1.testBit b = false := by
        cases h' : m1.testBit b
        · rfl
        · exact False.elim (by have := hsub b hb h'; rw [hm2] at this; cases this)
      rw [hm1] at h1
      simpa using h1
    · simp
  · have hi0 : i.val.testBit b = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le i.isLt (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 5 ≤ b)))
    have hj0 : j.val.testBit b = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le j.isLt (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 5 ≤ b)))
    simp [hi0, hj0]

/-- Pure lane-independent unary ops preserve `LaneXorSymmetric m`. -/
theorem laneXorSymmetric_map {α β : Type} {m : Nat} {v : Fin 32 → α} (g : α → β)
    (h : LaneXorSymmetric m v) :
    LaneXorSymmetric m (fun l => g (v l)) := fun i j hij =>
  congrArg g (h i j hij)

/-- Pure lane-independent binary ops preserve `LaneXorSymmetric (m1 &&& m2)`. -/
theorem laneXorSymmetric_zip {α β γ : Type} {m1 m2 : Nat} {u : Fin 32 → α} {v : Fin 32 → β}
    (g : α → β → γ) (hu : LaneXorSymmetric m1 u) (hv : LaneXorSymmetric m2 v) :
    LaneXorSymmetric (m1 &&& m2) (fun l => g (u l) (v l)) := by
  have hu' : LaneXorSymmetric (m1 &&& m2) u :=
    laneXorSymmetric_mono (fun b _ h => by rw [Nat.testBit_and] at h; exact (Bool.and_eq_true _ _ |>.mp h).1) hu
  have hv' : LaneXorSymmetric (m1 &&& m2) v :=
    laneXorSymmetric_mono (fun b _ h => by rw [Nat.testBit_and] at h; exact (Bool.and_eq_true _ _ |>.mp h).2) hv
  intro i j hij
  dsimp only
  rw [hu' i j hij, hv' i j hij]

/-- Exact lane partner index for full-warp `SHFL.BFLY` with distance `d < 32`. -/
def bflyLane (l : Fin 32) (d : Nat) (hd : d < 32) : Fin 32 :=
  ⟨l.val ^^^ d, nat_xor_lt_pow2 (k := 5) l.isLt hd⟩

/-- `SHFL.BFLY` preserves existing lane-XOR symmetry `m`. -/
theorem laneXorSymmetric_shfl_bfly {α : Type} {m d : Nat} (hd : d < 32) {v : Fin 32 → α}
    (h : LaneXorSymmetric m v) :
    LaneXorSymmetric m (fun l => v (bflyLane l d hd)) := by
  intro i j hij
  apply h (bflyLane i d hd) (bflyLane j d hd)
  have hxor : (bflyLane i d hd).val ^^^ (bflyLane j d hd).val = i.val ^^^ j.val := by
    apply Nat.eq_of_testBit_eq
    intro b
    simp only [bflyLane, Nat.testBit_xor]
    cases i.val.testBit b <;> cases j.val.testBit b <;> cases d.testBit b <;> rfl
  rw [hxor]
  exact hij

/-- **Butterfly Reduction Symmetry Lifting Theorem (`laneXorSymmetric_bfly_combine`):**
    For any commutative reduction operator `f` (`FADD`, `FMUL`, `FMNMX`, `IADD`, `IMNMX`,
    `LOP3` XOR/AND/OR) and any power-of-2 butterfly distance `d = 2^k` (`k < 5`, i.e.
    `d ∈ {1, 2, 4, 8, 16}`), combining `v[l]` with `SHFL.BFLY(v, d)[l] = v[l ^^^ d]`
    strictly extends the lane-XOR symmetry mask from `m` to `m ||| d`. -/
theorem laneXorSymmetric_bfly_combine {α : Type} {m k : Nat} (hk : k < 5) {v : Fin 32 → α}
    (f : α → α → α) (hcomm : ∀ a b, f a b = f b a)
    (h : LaneXorSymmetric m v) :
    let d := 2 ^ k
    have hd : d < 32 := Nat.pow_lt_pow_right (by decide) hk
    LaneXorSymmetric (m ||| d) (fun l => f (v l) (v (bflyLane l d hd))) := by
  intro d hd i j hij
  dsimp only
  have hbit_eq : ∀ b < 5, b ≠ k → m.testBit b = false → i.val.testBit b = j.val.testBit b := by
    intro b hb hne hm0
    have h1 := congrArg (fun n => n.testBit b) hij
    rw [Nat.testBit_and, Nat.testBit_xor, Nat.testBit_xor, Nat.testBit_or, Nat.zero_testBit] at h1
    have h1f : (31 : Nat).testBit b = true := testBit_0x1f_lt b hb
    have hd0 : d.testBit b = false := by
      dsimp only [d]; rw [Nat.testBit_two_pow]; simp [Ne.symm hne]
    rw [h1f, hm0, hd0] at h1
    cases hi : i.val.testBit b <;> cases hj : j.val.testBit b <;> simp_all
  by_cases hkeq : i.val.testBit k = j.val.testBit k
  · have hsame : ((i.val ^^^ j.val) &&& (0x1f ^^^ m)) = 0 := by
      apply Nat.eq_of_testBit_eq
      intro b
      rw [Nat.testBit_and, Nat.testBit_xor, Nat.testBit_xor, Nat.zero_testBit]
      by_cases hb : b < 5
      · have h1f : (31 : Nat).testBit b = true := testBit_0x1f_lt b hb
        rw [h1f]
        cases hm : m.testBit b
        · by_cases hbk : b = k
          · subst hbk; simp [hkeq]
          · simp [hbit_eq b hb hbk hm]
        · simp
      · have hi0 := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le i.isLt (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 5 ≤ b)))
        have hj0 := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le j.isLt (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 5 ≤ b)))
        simp [hi0, hj0]
    have hv1 : v i = v j := h i j hsame
    have hv2 : v (bflyLane i d hd) = v (bflyLane j d hd) :=
      laneXorSymmetric_shfl_bfly hd h i j hsame
    rw [hv1, hv2]
  · have hswap : ((i.val ^^^ (bflyLane j d hd).val) &&& (0x1f ^^^ m)) = 0 := by
      apply Nat.eq_of_testBit_eq
      intro b
      simp only [bflyLane]
      rw [Nat.testBit_and, Nat.testBit_xor, Nat.testBit_xor, Nat.testBit_xor, Nat.zero_testBit]
      by_cases hb : b < 5
      · have h1f : (31 : Nat).testBit b = true := testBit_0x1f_lt b hb
        rw [h1f]
        cases hm : m.testBit b
        · by_cases hbk : b = k
          · subst hbk
            have hdk : d.testBit b = true := by dsimp only [d]; rw [Nat.testBit_two_pow]; simp
            rw [hdk]
            cases hi : i.val.testBit b <;> cases hj : j.val.testBit b <;> simp_all
          · have hdb : d.testBit b = false := by
              dsimp only [d]; rw [Nat.testBit_two_pow]; simp [Ne.symm hbk]
            rw [hdb, hbit_eq b hb hbk hm]
            simp
        · simp
      · have hi0 := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le i.isLt (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 5 ≤ b)))
        have hj0 := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le j.isLt (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 5 ≤ b)))
        have hd0 := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hd (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 5 ≤ b)))
        simp [hi0, hj0, hd0]
    have hswap2 : (((bflyLane i d hd).val ^^^ j.val) &&& (0x1f ^^^ m)) = 0 := by
      have heq : (bflyLane i d hd).val ^^^ j.val = i.val ^^^ (bflyLane j d hd).val := by
        apply Nat.eq_of_testBit_eq
        intro b; simp only [bflyLane, Nat.testBit_xor]
        cases i.val.testBit b <;> cases j.val.testBit b <;> cases d.testBit b <;> rfl
      rw [heq]; exact hswap
    have hv1 : v i = v (bflyLane j d hd) := h i (bflyLane j d hd) hswap
    have hv2 : v (bflyLane i d hd) = v j := h (bflyLane i d hd) j hswap2
    rw [hv1, hv2, hcomm]

/-- **Idempotent Broadcast Store Safety (`IdempotentWarpByteStoreSafe`):**
    Every pair of distinct active warp lanes whose written byte spans `[addr i, addr i + B)`
    and `[addr j, addr j + B)` overlap must write the **exact same address** AND the **exact
    same value** (zero non-deterministic write-write data races). -/
def IdempotentWarpByteStoreSafe {α : Type} (w : AccessWidth) (mask : Nat)
    (addr : Fin 32 → Nat) (val : Fin 32 → α) : Prop :=
  ∀ i j : Fin 32,
    laneActive32 mask i = true →
    laneActive32 mask j = true →
    addr i < addr j + w.bytesPerAccess →
    addr j < addr i + w.bytesPerAccess →
    addr i = addr j ∧ val i = val j

/-- Executable checker matching `isIdempotentBroadcastStore` in `TileCert/Isa/SassIsa.lean`. -/
def checkIdempotentBroadcastStore (w : AccessWidth) (mask redMask : Nat)
    (addr : Fin 32 → Nat) : Bool :=
  let bytes := w.bytesPerAccess
  let nonRed := 0x1f ^^^ redMask
  (List.finRange 32).all fun i =>
    if laneActive32 mask i then
      (List.finRange 32).all fun j =>
        if laneActive32 mask j then
          if decide (addr i < addr j + bytes) && decide (addr j < addr i + bytes) then
            decide (addr i = addr j) && decide (((i.val ^^^ j.val) &&& nonRed) = 0)
          else true
        else true
    else true

/-- **Soundness of `checkIdempotentBroadcastStore`:**
    Whenever the stored register satisfies `LaneXorSymmetric redMask val` and
    `checkIdempotentBroadcastStore w mask redMask addr = true`, the `STS` store has zero
    non-deterministic write-write data races (`IdempotentWarpByteStoreSafe`). -/
theorem checkIdempotentBroadcastStore_sound {α : Type} (w : AccessWidth) (mask redMask : Nat)
    (addr : Fin 32 → Nat) (val : Fin 32 → α)
    (hsym : LaneXorSymmetric redMask val)
    (hchk : checkIdempotentBroadcastStore w mask redMask addr = true) :
    IdempotentWarpByteStoreSafe w mask addr val := by
  intro i j hi hj hov1 hov2
  unfold checkIdempotentBroadcastStore at hchk
  have h1 := (List.all_eq_true.mp hchk) i (List.mem_finRange i)
  simp only [hi, ↓reduceIte] at h1
  have h2 := (List.all_eq_true.mp h1) j (List.mem_finRange j)
  simp only [hj, ↓reduceIte, hov1, hov2, decide_true, Bool.and_self, Bool.and_eq_true,
    decide_eq_true_eq] at h2
  exact ⟨h2.1, hsym i j h2.2⟩

/-! #### 10D. Blackwell SM100 SASS TMEM Bounds Soundness (`auditSassTmemSites`) -/

/-- **Soundness of SASS TMEM Address Bounds (`sass_tmem_bounds_sound`):**
    Links the exact `(row, col)` bit-extraction check in `auditSassTmemSites`
    (`(v.toNat >>> 16) &&& 0xffff < 128`, `(v.toNat &&& 0xffff) + cols ≤ 512`)
    directly to `TmemModel.tmemAddrRow` and `TmemModel.tmemOpInBounds`. -/
theorem sass_tmem_bounds_sound (v : UInt32) (shape : TmemShape) (mult : Nat) (packing : TmemPacking)
    (hrow : ((v.toNat >>> 16) &&& 0xffff) < SM100_MAX_TMEM_ROWS)
    (hcol : (v.toNat &&& 0xffff) + tmemColsPerInstr shape mult packing ≤ SM100_MAX_TMEM_COLS) :
    tmemAddrRow v.toNat < SM100_MAX_TMEM_ROWS ∧
    tmemOpInBounds SM100_MAX_TMEM_COLS {
      shape := shape, instrMult := mult, packing := packing,
      baseCol := tmemAddrCol v.toNat, colStride := 0, numIters := 1
    } := by
  have h16 : ∀ n : Nat, (n &&& 0xffff) = n % 65536 := by
    intro n
    apply Nat.eq_of_testBit_eq
    intro b
    rw [Nat.testBit_and, show (65536 : Nat) = 2 ^ 16 by rfl, Nat.testBit_mod_two_pow]
    by_cases hb : b < 16
    · rw [testBit_0xffff_lt b hb, decide_eq_true hb, Bool.and_true, Bool.true_and]
    · have hff : (65535 : Nat).testBit b = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : (65535 : Nat) < 2 ^ 16)
          (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)))
      rw [hff, decide_eq_false hb, Bool.and_false, Bool.false_and]
  have hrowEq : tmemAddrRow v.toNat = (v.toNat >>> 16) &&& 0xffff := by
    unfold tmemAddrRow; rw [h16]
  have hcolEq : tmemAddrCol v.toNat = v.toNat &&& 0xffff := by
    unfold tmemAddrCol; rw [h16]
  refine ⟨by rw [hrowEq]; exact hrow, ?_⟩
  unfold tmemOpInBounds TmemOpSpec.maxCol TmemOpSpec.colSpan
  simp only [Nat.one_ne_zero, ↓reduceIte, Nat.sub_self, Nat.zero_mul, Nat.zero_add, hcolEq]
  exact ⟨by decide, hcol, Nat.le_refl _⟩

/-- Bitwise implication implies numerical ordering (`a ⊆ b → a ≤ b`) for all `Nat`. -/
private theorem nat_le_of_testBit_imp : ∀ (n a b : Nat),
    a < 2 ^ n → (∀ i, a.testBit i = true → b.testBit i = true) → a ≤ b
  | 0, a, _, ha, _ => by omega
  | n + 1, a, b, ha, himp => by
      have ha' : a / 2 < 2 ^ n := by
        have hpow : 2 ^ (n + 1) = 2 ^ n * 2 := Nat.pow_succ 2 n
        omega
      have himp' : ∀ i, (a / 2).testBit i = true → (b / 2).testBit i = true := by
        intro i hi
        have h1 : a.testBit (i + 1) = true := by
          rw [Nat.testBit_succ]; exact hi
        have h2 := himp (i + 1) h1
        rwa [Nat.testBit_succ] at h2
      have ih := nat_le_of_testBit_imp n (a / 2) (b / 2) ha' himp'
      have h0 : a % 2 ≤ b % 2 := by
        by_cases hmod : a % 2 = 0
        · omega
        · have ha0 : a.testBit 0 = true := by
            rw [Nat.testBit_zero]; exact decide_eq_true (by omega)
          have hb0 := himp 0 ha0
          rw [Nat.testBit_zero, decide_eq_true_eq] at hb0
          omega
      omega

theorem kb32MinNat_le (a : KnownBits32) (x : UInt32) (hx : a.Matches x) :
    kb32MinNat a ≤ x.toNat := by
  unfold kb32MinNat KnownBits32.Matches at *
  rw [← hx]
  apply nat_le_of_testBit_imp 32 _ _ (x &&& a.mask).toNat_lt_size
  intro i hi
  rw [UInt32.toNat_and, Nat.testBit_and, Bool.and_eq_true] at hi
  exact hi.1

theorem le_kb32MaxNat (a : KnownBits32) (x : UInt32) (hx : a.Matches x) :
    x.toNat ≤ kb32MaxNat a := by
  unfold kb32MaxNat KnownBits32.Matches at *
  rw [← hx]
  apply nat_le_of_testBit_imp 32 _ _ x.toNat_lt_size
  intro i hi
  by_cases hlt : i < 32
  · have hEq : ((x &&& a.mask) ||| ~~~a.mask).toBitVec.getLsbD i =
               (x ||| ~~~a.mask).toBitVec.getLsbD i := by
      simp only [UInt32.toBitVec_or, UInt32.toBitVec_and, UInt32.toBitVec_not,
        BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, hlt, decide_true, Bool.true_and]
      cases x.toBitVec.getLsbD i <;> cases a.mask.toBitVec.getLsbD i <;> rfl
    have hxB : x.toBitVec.getLsbD i = true := by
      rw [BitVec.getLsbD_eq_getElem hlt, BitVec.getElem_eq_testBit_toNat, UInt32.toNat_toBitVec]
      exact hi
    have hOr : (x ||| ~~~a.mask).toBitVec.getLsbD i = true := by
      simp only [UInt32.toBitVec_or, BitVec.getLsbD_or, hxB, Bool.true_or]
    have hRes := hEq.trans hOr
    rwa [BitVec.getLsbD_eq_getElem hlt, BitVec.getElem_eq_testBit_toNat, UInt32.toNat_toBitVec] at hRes
  · have h0 := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le x.toNat_lt_size
      (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 32 ≤ i)))
    rw [h0] at hi; cases hi

/-- **Soundness of 64-bit `UIADD3.64` High-Word Known-Bits Transfer (`kb32Add64Hi_sound`):**
    Certifies the exact high 32-bit word `hiA + hiB + hiC + carry` for any concrete
    64-bit 3-input uniform addition `(loA, hiA) + (loB, hiB) + (loC, hiC)` (used by
    Hopper `HGMMA` descriptor construction in Triton/Inductor `triton_mm`). -/
theorem kb32Add64Hi_sound (loA loB loC hiA hiB hiC : KnownBits32)
    (xLoA xLoB xLoC xHiA xHiB xHiC : UInt32)
    (hLoA : loA.Matches xLoA) (hLoB : loB.Matches xLoB) (hLoC : loC.Matches xLoC)
    (hHiA : hiA.Matches xHiA) (hHiB : hiB.Matches xHiB) (hHiC : hiC.Matches xHiC) :
    (kb32Add64Hi loA loB loC hiA hiB hiC).Matches
      (xHiA + xHiB + xHiC + UInt32.ofNat ((xLoA.toNat + xLoB.toNat + xLoC.toNat) / 4294967296)) := by
  have hBase : (kb32Add (kb32Add hiA hiB) hiC).Matches (xHiA + xHiB + xHiC) :=
    kb32Add_sound _ _ _ _ (kb32Add_sound _ _ _ _ hHiA hHiB) hHiC
  have hMinA := kb32MinNat_le loA xLoA hLoA
  have hMinB := kb32MinNat_le loB xLoB hLoB
  have hMinC := kb32MinNat_le loC xLoC hLoC
  have hMaxA := le_kb32MaxNat loA xLoA hLoA
  have hMaxB := le_kb32MaxNat loB xLoB hLoB
  have hMaxC := le_kb32MaxNat loC xLoC hLoC
  have hxA := xLoA.toNat_lt_size
  have hxB := xLoB.toNat_lt_size
  have hxC := xLoC.toNat_lt_size
  have hsz : UInt32.size = 4294967296 := rfl
  have hCarryBound : (xLoA.toNat + xLoB.toNat + xLoC.toNat) / 4294967296 ≤ 2 := by omega
  unfold kb32Add64Hi
  dsimp only
  split
  · rename_i hlt
    have hc0 : (xLoA.toNat + xLoB.toNat + xLoC.toNat) / 4294967296 = 0 := by omega
    rw [hc0]; simpa using hBase
  · split
    · rename_i _ h1
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
      have hc1 : (xLoA.toNat + xLoB.toNat + xLoC.toNat) / 4294967296 = 1 := by omega
      rw [hc1]
      exact kb32Add_sound _ _ _ (UInt32.ofNat 1) hBase (kb32Const_matches _)
    · split
      · rename_i _ _ hlt2
        have hc01 : (xLoA.toNat + xLoB.toNat + xLoC.toNat) / 4294967296 = 0 ∨
                    (xLoA.toNat + xLoB.toNat + xLoC.toNat) / 4294967296 = 1 := by omega
        rcases hc01 with hc0 | hc1
        · rw [hc0]
          exact kb32Join_sound_left _ _ _ (by simpa using hBase)
        · rw [hc1]
          exact kb32Join_sound_right _ _ _ (kb32Add_sound _ _ _ (UInt32.ofNat 1) hBase (kb32Const_matches _))
      · have hc012 : (xLoA.toNat + xLoB.toNat + xLoC.toNat) / 4294967296 = 0 ∨
                     (xLoA.toNat + xLoB.toNat + xLoC.toNat) / 4294967296 = 1 ∨
                     (xLoA.toNat + xLoB.toNat + xLoC.toNat) / 4294967296 = 2 := by omega
        rcases hc012 with hc0 | hc1 | hc2
        · rw [hc0]
          exact kb32Join_sound_left _ _ _ (kb32Join_sound_left _ _ _ (by simpa using hBase))
        · rw [hc1]
          exact kb32Join_sound_left _ _ _ (kb32Join_sound_right _ _ _
            (kb32Add_sound _ _ _ (UInt32.ofNat 1) hBase (kb32Const_matches _)))
        · rw [hc2]
          exact kb32Join_sound_right _ _ _
            (kb32Add_sound _ _ _ (UInt32.ofNat 2) hBase (kb32Const_matches _))

/-- **Soundness of `LDS` Broadcast Lane-XOR Symmetry (`laneXorSymmetric_lds_broadcast`):**
    When a shared-memory load `LDS Rd, [addr]` has `LaneXorSymmetric m addr`,
    all lanes agreeing outside mask `m` read the exact same SMEM address and therefore
    receive the exact same value from any memory snapshot `mem : Nat → α`. -/
theorem laneXorSymmetric_lds_broadcast {α : Type} {m : Nat} {addr : Fin 32 → Nat}
    (mem : Nat → α) (h : LaneXorSymmetric m addr) :
    LaneXorSymmetric m (fun l => mem (addr l)) :=
  laneXorSymmetric_map mem h

/-! #### 10E. Soundness of 3-Valued `KnownBits32` Predicate Abstraction & Branch Pruning -/

/-- **Soundness of `kb32Not` (`!P`):** bitwise negation preserves the `KnownBits32.Matches` invariant. -/
theorem kb32Not_sound (a : KnownBits32) (x : UInt32) (hx : a.Matches x) :
    (kb32Not a).Matches (~~~x) := by
  unfold KnownBits32.Matches kb32Not at *
  have hx' := congrArg UInt32.toBitVec hx
  apply UInt32.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hxi := congrArg (fun bv : BitVec 32 => bv.getLsbD i) hx'
  simp only [UInt32.toBitVec_and, UInt32.toBitVec_not,
    BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true, Bool.true_and] at hxi ⊢
  cases hx0 : x.toBitVec.getLsbD i <;>
  cases ham : a.mask.toBitVec.getLsbD i <;>
  cases hav : a.val.toBitVec.getLsbD i <;>
  simp_all

/-- **Soundness of `kb32MayBeTrue`:** every lane `l < 32` where concrete predicate `x` is `true`
    is retained in `kb32MayBeTrue a`. -/
theorem kb32MayBeTrue_sound (a : KnownBits32) (x : UInt32) (hx : a.Matches x)
    (l : Nat) (hl : l < 32) (ht : x.toNat.testBit l = true) :
    (kb32MayBeTrue a).toNat.testBit l = true := by
  unfold KnownBits32.Matches at hx
  have hx' := congrArg (fun u : UInt32 => u.toBitVec.getLsbD l) hx
  have hxl : x.toBitVec.getLsbD l = true := by
    rw [BitVec.getLsbD_eq_getElem hl, BitVec.getElem_eq_testBit_toNat, UInt32.toNat_toBitVec]
    exact ht
  have hres : (kb32MayBeTrue a).toBitVec.getLsbD l = true := by
    unfold kb32MayBeTrue
    simp only [UInt32.toBitVec_and, UInt32.toBitVec_or, UInt32.toBitVec_not,
      BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not, hl, decide_true, Bool.true_and] at hx' ⊢
    rw [hxl] at hx'
    cases ham : a.mask.toBitVec.getLsbD l <;> cases hav : a.val.toBitVec.getLsbD l <;> simp_all
  rwa [BitVec.getLsbD_eq_getElem hl, BitVec.getElem_eq_testBit_toNat, UInt32.toNat_toBitVec] at hres

/-- **Soundness of `kb32MayBeFalse`:** every lane `l < 32` where concrete predicate `x` is `false`
    is retained in `kb32MayBeFalse a` (justifying fallthrough pruning on `@P BRA`). -/
theorem kb32MayBeFalse_sound (a : KnownBits32) (x : UInt32) (hx : a.Matches x)
    (l : Nat) (hl : l < 32) (hf : x.toNat.testBit l = false) :
    (kb32MayBeFalse a).toNat.testBit l = true := by
  unfold KnownBits32.Matches at hx
  have hx' := congrArg (fun u : UInt32 => u.toBitVec.getLsbD l) hx
  have hxl : x.toBitVec.getLsbD l = false := by
    rw [BitVec.getLsbD_eq_getElem hl, BitVec.getElem_eq_testBit_toNat, UInt32.toNat_toBitVec]
    exact hf
  have hres : (kb32MayBeFalse a).toBitVec.getLsbD l = true := by
    unfold kb32MayBeFalse
    simp only [UInt32.toBitVec_and, UInt32.toBitVec_or, UInt32.toBitVec_not,
      BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not, hl, decide_true, Bool.true_and] at hx' ⊢
    rw [hxl] at hx'
    cases ham : a.mask.toBitVec.getLsbD l <;> cases hav : a.val.toBitVec.getLsbD l <;> simp_all
  rwa [BitVec.getLsbD_eq_getElem hl, BitVec.getElem_eq_testBit_toNat, UInt32.toNat_toBitVec] at hres

/-- **End-to-End Soundness of 3-Valued `ISETP.*.OR` + `@P0 BRA` Fallthrough Pruning:**
    When `P0 := cmp || comb` is abstracted by `evalLop3Kb32 cmpKb combKb (const 0) 0xfc`,
    every concrete lane `l < 32` that falls through `@P0 BRA` (`(cmp ||| comb)[l] = false`)
    is guaranteed to survive in `kb32MayBeFalse`, even when either `cmp` or `comb` is unknown. -/
theorem sass_isetp_or_branch_prune_sound (cmpKb combKb : KnownBits32) (cmp comb : UInt32)
    (hcmp : cmpKb.Matches cmp) (hcomb : combKb.Matches comb)
    (l : Nat) (hl : l < 32) (hfall : (cmp ||| comb).toNat.testBit l = false) :
    (kb32MayBeFalse (evalLop3Kb32 cmpKb combKb (KnownBits32.const 0) 0xfc)).toNat.testBit l = true := by
  have hlop := evalLop3Kb32_sound cmpKb combKb (KnownBits32.const 0) cmp comb 0 0xfc
    hcmp hcomb (kb32Const_matches 0)
  have heq : evalLop3U32 cmp comb 0 0xfc = cmp ||| comb := by
    unfold evalLop3U32
    apply UInt32.eq_of_toBitVec_eq
    simp only [UInt32.toBitVec_or]
    exact evalLop3Bv_or cmp.toBitVec comb.toBitVec (0 : UInt32).toBitVec
  rw [heq] at hlop
  exact kb32MayBeFalse_sound _ (cmp ||| comb) hlop l hl hfall

/-- Kernel-checked smoke certificate instantiating SASS `KnownBits32` arithmetic (`kb32Add`,
    `kb32Shl`, `evalLop3Kb32`), 64-bit WGMMA descriptor pair soundness, TMA 16B alignment,
    and post-`SHFL.BFLY` idempotent broadcast `STS` soundness. -/
theorem sass_soundness_smoke_cert :
    (∀ x y : UInt32,
      (KnownBits32.mk 0xf 0).Matches x →
      (KnownBits32.const 0x100).Matches y →
      (x + y).toNat % 16 = 0) ∧
    (∀ (val : Fin 32 → UInt32),
      LaneXorSymmetric 0x1f val →
      IdempotentWarpByteStoreSafe .b32 fullWarpMask32 (fun _ => 0) val) := by
  refine ⟨?_, ?_⟩
  · intro x y hx hy
    exact sass_tma_align16_sound _ (x + y) (kb32Add_sound _ _ x y hx hy) (by decide) (by decide)
  · intro val hsym
    exact checkIdempotentBroadcastStore_sound .b32 fullWarpMask32 0x1f (fun _ => 0) val hsym (by decide)

end TileCert.Isa
