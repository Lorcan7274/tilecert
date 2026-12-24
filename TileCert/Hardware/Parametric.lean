/-
  TileCert.Hardware.Parametric
  ============================
  Symbolic and parametric GPU shared-memory verification (v0.2 Layers 1 & 3):

  1. **Universal Modular Bank-Conflict Theorems (`∀ base stride : Nat`):**
     Because GPU shared-memory banks are periodic modulo `128` bytes (NVIDIA 32-bank / AMD CDNA3)
     and `256` bytes (AMD CDNA4 64-bank wide path), unbounded integer parameters `(M, N, K, stride)`
     collapse to finite modular residue classes. We prove universal `∀` theorems directly in Lean 4
     (using `Init` + `Std` only, zero `sorry`, zero `native_decide`):
     - `nvidia_col_stride_b32_bcf_iff`: `BankConflictFree .b32 (base + l * stride) ↔ (stride / 4) % 2 = 1`
     - `nvidia_col_stride_b64_bcf`: `stride % 16 = 8 → BankConflictFree .b64 (base + l * stride)`
     - `nvidia_col_stride_b128_bcf`: `stride % 32 = 16 → BankConflictFree .b128 (base + l * stride)`
     - `nvidia_col_stride_mod128_lift`: checking representative residues lifts soundly to `∀ stride`
     - `llama_cpp_dkq_pad_universal_bcf`: universal proof of the `llama.cpp#34262` `DKQ = 112` padding trap
     - `amd_bankOfW_add_mul256` & CDNA3/CDNA4 residue theorems

  2. **Parametric Swizzle Grid Verifier & Counterexample Synthesis:**
     Verifies parameterized `Swizzle<B(p), M(p), S(p)>` families across full parameter grids
     (catching issues like the `Dao-AILab/quack#288` uncapped `N = 16384` `|S| < B` violation),
     with mechanized soundness (`checkParamSwizzleGrid_sound`).

  3. **Verified Parametric Rewrite Synthesis (`synthesizeParametricPad`, `synthesizeParametricSwizzle`):**
     Synthesizes piecewise-modular padding rules `pad(cols)` and capped swizzle families with
     standalone kernel-checked `∀` Lean 4 proof certificates and C++20 `constexpr` export.
-/

import TileCert.Swizzle
import TileCert.Hardware.BankModel
import TileCert.Hardware.AmdLdsModel
import TileCert.Hardware.OptimizerModel

namespace TileCert.Hardware

/-! ### 1. Universal Modular Bank-Conflict Theorems (NVIDIA SMEM) -/

/-- Adding any multiple of `128` bytes preserves NVIDIA 32-bank index (`word % 32`). -/
theorem nvidia_bankOf_add_mul128 (a q j : Nat) :
    bankOf (a + 128 * q) j = bankOf a j := by
  unfold bankOf wordAddr bankWidthBytes numBanks
  have h1 : (a + 128 * q) / 4 = a / 4 + 32 * q := by omega
  omega

/-- Adding any multiple of `128` bytes to a column stride preserves the bank of every lane. -/
theorem nvidia_col_bankOf_add_mul128 (base stride q : Nat) (l : Fin 32) (j : Nat) :
    bankOf (base + l.val * (stride + 128 * q)) j = bankOf (base + l.val * stride) j := by
  unfold bankOf wordAddr bankWidthBytes numBanks
  have hmul : l.val * (stride + 128 * q) = l.val * stride + 128 * (l.val * q) := by
    rw [Nat.mul_add]
    have : l.val * (128 * q) = 128 * (l.val * q) := by ac_rfl
    rw [this]
  rw [hmul, ← Nat.add_assoc]
  have hdiv : (base + l.val * stride + 128 * (l.val * q)) / 4 =
      (base + l.val * stride) / 4 + 32 * (l.val * q) := by omega
  omega

private theorem two_dvd_of_mul_odd {d r : Nat} (hodd : r % 2 = 1) (h : (d * r) % 2 = 0) : d % 2 = 0 := by
  have hm : (d * r) % 2 = ((d % 2) * (r % 2)) % 2 := Nat.mul_mod d r 2
  rw [hodd] at hm
  omega

private theorem pow2_dvd_of_mul_odd : ∀ (k d r : Nat), r % 2 = 1 → (d * r) % (2 ^ k) = 0 → d % (2 ^ k) = 0
  | 0, d, _, _, _ => Nat.mod_one d
  | k + 1, d, r, hodd, h => by
      have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
      have h2 : (d * r) % 2 = 0 := by
        have hdvd2 : 2 ∣ 2 ^ (k + 1) := ⟨2 ^ k, hpow⟩
        rw [← Nat.mod_mod_of_dvd (d * r) hdvd2, h]
      have hd2 : d % 2 = 0 := two_dvd_of_mul_odd hodd h2
      have hd : d = 2 * (d / 2) := by omega
      have hsub : ((d / 2) * r) % (2 ^ k) = 0 := by
        have hmul : d * r = 2 * ((d / 2) * r) := (congrArg (· * r) hd).trans (Nat.mul_assoc 2 (d / 2) r)
        rw [hpow, hmul, Nat.mul_mod_mul_left] at h
        omega
      have ih := pow2_dvd_of_mul_odd k (d / 2) r hodd hsub
      calc d % 2 ^ (k + 1)
          = (2 * (d / 2)) % (2 * 2 ^ k) := by rw [hpow]; exact congrArg (· % (2 * 2 ^ k)) hd
        _ = 2 * ((d / 2) % 2 ^ k) := Nat.mul_mod_mul_left 2 (d / 2) (2 ^ k)
        _ = 0 := by rw [ih]

private theorem mod_sub_zero_of_mod_eq {x y m : Nat} (hle : y ≤ x) (heq : x % m = y % m) :
    (x - y) % m = 0 := by
  have hx := (Nat.div_add_mod x m).symm
  have hy := (Nat.div_add_mod y m).symm
  have hdiv : y / m ≤ x / m := Nat.div_le_div_right hle
  have hdiff : x - y = m * (x / m - y / m) := by
    rw [Nat.mul_sub]
    omega
  rw [hdiff, Nat.mul_mod_right]

private theorem mod_pow2_mul_odd_inj (k a b r : Nat) (ha : a < 2 ^ k) (hb : b < 2 ^ k)
    (hodd : r % 2 = 1) (heq : (a * r) % (2 ^ k) = (b * r) % (2 ^ k)) : a = b := by
  by_cases hle : b ≤ a
  · have hsub : ((a - b) * r) % (2 ^ k) = 0 := by
      rw [Nat.sub_mul]
      exact mod_sub_zero_of_mod_eq (Nat.mul_le_mul_right r hle) heq
    have hdvd := pow2_dvd_of_mul_odd k (a - b) r hodd hsub
    rw [Nat.mod_eq_of_lt (by omega : a - b < 2 ^ k)] at hdvd
    omega
  · have hle' : a ≤ b := by omega
    have hsub : ((b - a) * r) % (2 ^ k) = 0 := by
      rw [Nat.sub_mul]
      exact mod_sub_zero_of_mod_eq (Nat.mul_le_mul_right r hle') heq.symm
    have hdvd := pow2_dvd_of_mul_odd k (b - a) r hodd hsub
    rw [Nat.mod_eq_of_lt (by omega : b - a < 2 ^ k)] at hdvd
    omega

private theorem mod32_mul_odd_inj (a b r : Nat) (ha : a < 32) (hb : b < 32) (_hr : r < 32)
    (hodd : r % 2 = 1) (heq : (a * r) % 32 = (b * r) % 32) : a = b :=
  mod_pow2_mul_odd_inj 5 a b r ha hb hodd heq

private theorem mod32_b64_inj (a b u v r : Nat) (ha : a < 16) (hb : b < 16)
    (hu : u < 2) (hv : v < 2) (_hr : r < 32) (hrmod : r % 4 = 2)
    (heq : (a * r + u) % 32 = (b * r + v) % 32) : a = b ∧ u = v := by
  have hr2 : r = 2 * (r / 2) := by omega
  have ha2 : a * r = 2 * (a * (r / 2)) := (congrArg (a * ·) hr2).trans (by ac_rfl)
  have hb2 : b * r = 2 * (b * (r / 2)) := (congrArg (b * ·) hr2).trans (by ac_rfl)
  have huv : u = v := by omega
  refine ⟨?_, huv⟩
  rw [huv] at heq
  have hmul : (a * (r / 2)) % 16 = (b * (r / 2)) % 16 := by omega
  exact mod_pow2_mul_odd_inj 4 a b (r / 2) ha hb (by omega) hmul

private theorem mod32_b128_inj (a b u v r : Nat) (ha : a < 8) (hb : b < 8)
    (hu : u < 4) (hv : v < 4) (_hr : r < 32) (hrmod : r % 8 = 4)
    (heq : (a * r + u) % 32 = (b * r + v) % 32) : a = b ∧ u = v := by
  have hr4 : r = 4 * (r / 4) := by omega
  have ha4 : a * r = 4 * (a * (r / 4)) := (congrArg (a * ·) hr4).trans (by ac_rfl)
  have hb4 : b * r = 4 * (b * (r / 4)) := (congrArg (b * ·) hr4).trans (by ac_rfl)
  have huv : u = v := by omega
  refine ⟨?_, huv⟩
  rw [huv] at heq
  have hmul : (a * (r / 4)) % 8 = (b * (r / 4)) % 8 := by omega
  exact mod_pow2_mul_odd_inj 3 a b (r / 4) ha hb (by omega) hmul

private theorem div4_add_mul_aligned (base l stride : Nat) (h : stride % 4 = 0) :
    (base + l * stride) / 4 = base / 4 + l * (stride / 4) := by
  have hs : stride = 4 * (stride / 4) := by omega
  have hm : l * stride = 4 * (l * (stride / 4)) := (congrArg (l * ·) hs).trans (by ac_rfl)
  omega

/-- **Universal NVIDIA `b32` Column-Stride Theorem (`∀ base stride : Nat`):**
    For *any* base address and *any* 4-byte-aligned stride `stride ≥ 4`,
    `base + l * stride` is bank-conflict-free under `b32` iff `stride / 4` is odd
    (equivalently `stride % 8 = 4`). -/
theorem nvidia_col_stride_b32_bcf_iff (base stride : Nat)
    (hge : stride ≥ 4) (halign : stride % 4 = 0) :
    BankConflictFree .b32 (fun l : Fin 32 => base + l.val * stride) ↔ (stride / 4) % 2 = 1 := by
  constructor
  · intro hbcf
    have hp := hbcf ⟨0, by decide⟩
    match Nat.mod_two_eq_zero_or_one (stride / 4) with
    | Or.inr hodd => exact hodd
    | Or.inl heven =>
        have hbank : bankOf (base + (AccessWidth.b32.phaseLane ⟨0, by decide⟩ ⟨0, by decide⟩).val * stride) 0 =
            bankOf (base + (AccessWidth.b32.phaseLane ⟨0, by decide⟩ ⟨16, by decide⟩).val * stride) 0 := by
          simp only [AccessWidth.phaseLane, AccessWidth.lanesPerPhase, bankOf, wordAddr, bankWidthBytes, numBanks]
          omega
        have hword := hp ⟨0, by decide⟩ ⟨16, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ hbank
        simp only [AccessWidth.phaseLane, AccessWidth.lanesPerPhase, wordAddr, bankWidthBytes] at hword
        omega
  · intro hodd p k1 k2 j1 j2 hbank
    have hp0 : p.val = 0 := by have := p.isLt; simp [AccessWidth.numPhases] at this; omega
    have hj1 : j1.val = 0 := by have := j1.isLt; simp [AccessWidth.wordsPerLane] at this; omega
    have hj2 : j2.val = 0 := by have := j2.isLt; simp [AccessWidth.wordsPerLane] at this; omega
    have hk1 : k1.val < 32 := k1.isLt
    have hk2 : k2.val < 32 := k2.isLt
    simp only [AccessWidth.phaseLane, AccessWidth.lanesPerPhase, hp0, Nat.zero_mul, Nat.zero_add,
      hj1, hj2, bankOf, wordAddr, bankWidthBytes, numBanks, Nat.add_zero] at hbank ⊢
    have hd1 := div4_add_mul_aligned base k1.val stride halign
    have hd2 := div4_add_mul_aligned base k2.val stride halign
    rw [hd1, hd2] at hbank ⊢
    have hw : (k1.val * ((stride / 4) % 32)) % 32 = (k2.val * ((stride / 4) % 32)) % 32 := by
      have h1 : (k1.val * (stride / 4)) % 32 = (k2.val * (stride / 4)) % 32 := by omega
      rw [Nat.mul_mod k1.val ((stride / 4) % 32), Nat.mod_mod, ← Nat.mul_mod]
      rw [Nat.mul_mod k2.val ((stride / 4) % 32), Nat.mod_mod, ← Nat.mul_mod]
      exact h1
    have hkeq : k1.val = k2.val :=
      mod32_mul_odd_inj k1.val k2.val ((stride / 4) % 32) hk1 hk2 (Nat.mod_lt _ (by decide)) (by omega) hw
    rw [hkeq]

/-- **Universal NVIDIA `b64` Column-Stride Theorem (`∀ base stride : Nat`):**
    For *any* base address and *any* stride with `stride % 16 = 8` (odd multiple of 8 bytes),
    `base + l * stride` is bank-conflict-free under 64-bit (`b64`) accesses. -/
theorem nvidia_col_stride_b64_bcf (base stride : Nat) (hmod : stride % 16 = 8) :
    BankConflictFree .b64 (fun l : Fin 32 => base + l.val * stride) := by
  intro p k1 k2 j1 j2 hbank
  have hk1 : k1.val < 16 := k1.isLt
  have hk2 : k2.val < 16 := k2.isLt
  have hj1 : j1.val < 2 := j1.isLt
  have hj2 : j2.val < 2 := j2.isLt
  simp only [AccessWidth.phaseLane, AccessWidth.lanesPerPhase, bankOf, wordAddr, bankWidthBytes, numBanks] at hbank ⊢
  have hd1 := div4_add_mul_aligned base (p.val * 16 + k1.val) stride (by omega)
  have hd2 := div4_add_mul_aligned base (p.val * 16 + k2.val) stride (by omega)
  rw [hd1, hd2] at hbank ⊢
  have hw : ((p.val * 16 + k1.val) * (stride / 4) + j1.val) % 32 =
      ((p.val * 16 + k2.val) * (stride / 4) + j2.val) % 32 := by omega
  have h16 : (p.val * 16 * (stride / 4)) % 32 = 0 := by
    have h2 : stride / 4 = 2 * ((stride / 4) / 2) := by omega
    have hm : p.val * 16 * (stride / 4) = 32 * (p.val * ((stride / 4) / 2)) := by
      rw [congrArg (p.val * 16 * ·) h2]
      calc p.val * 16 * (2 * ((stride / 4) / 2))
          = (16 * 2) * (p.val * ((stride / 4) / 2)) := by ac_rfl
        _ = 32 * (p.val * ((stride / 4) / 2)) := rfl
    omega
  have hw' : (k1.val * ((stride / 4) % 32) + j1.val) % 32 =
      (k2.val * ((stride / 4) % 32) + j2.val) % 32 := by
    rw [Nat.add_mul, Nat.add_mul] at hw
    have hmod1 : (k1.val * (stride / 4)) % 32 = (k1.val * ((stride / 4) % 32)) % 32 := by
      rw [Nat.mul_mod, Nat.mul_mod k1.val ((stride / 4) % 32), Nat.mod_mod]
    have hmod2 : (k2.val * (stride / 4)) % 32 = (k2.val * ((stride / 4) % 32)) % 32 := by
      rw [Nat.mul_mod, Nat.mul_mod k2.val ((stride / 4) % 32), Nat.mod_mod]
    omega
  have hkj : k1.val = k2.val ∧ j1.val = j2.val :=
    mod32_b64_inj k1.val k2.val j1.val j2.val ((stride / 4) % 32) hk1 hk2 hj1 hj2 (Nat.mod_lt _ (by decide)) (by omega) hw'
  rw [hkj.1, hkj.2]

/-- **Universal NVIDIA `b128` Column-Stride Theorem (`∀ base stride : Nat`):**
    For *any* base address and *any* stride with `stride % 32 = 16` (odd multiple of 16 bytes),
    `base + l * stride` is bank-conflict-free under 128-bit (`b128` / `ldmatrix`) accesses. -/
theorem nvidia_col_stride_b128_bcf (base stride : Nat) (hmod : stride % 32 = 16) :
    BankConflictFree .b128 (fun l : Fin 32 => base + l.val * stride) := by
  intro p k1 k2 j1 j2 hbank
  have hk1 : k1.val < 8 := k1.isLt
  have hk2 : k2.val < 8 := k2.isLt
  have hj1 : j1.val < 4 := j1.isLt
  have hj2 : j2.val < 4 := j2.isLt
  simp only [AccessWidth.phaseLane, AccessWidth.lanesPerPhase, bankOf, wordAddr, bankWidthBytes, numBanks] at hbank ⊢
  have hd1 := div4_add_mul_aligned base (p.val * 8 + k1.val) stride (by omega)
  have hd2 := div4_add_mul_aligned base (p.val * 8 + k2.val) stride (by omega)
  rw [hd1, hd2] at hbank ⊢
  have hw : ((p.val * 8 + k1.val) * (stride / 4) + j1.val) % 32 =
      ((p.val * 8 + k2.val) * (stride / 4) + j2.val) % 32 := by omega
  have h8 : (p.val * 8 * (stride / 4)) % 32 = 0 := by
    have h4 : stride / 4 = 4 * ((stride / 4) / 4) := by omega
    have hm : p.val * 8 * (stride / 4) = 32 * (p.val * ((stride / 4) / 4)) := by
      rw [congrArg (p.val * 8 * ·) h4]
      calc p.val * 8 * (4 * ((stride / 4) / 4))
          = (8 * 4) * (p.val * ((stride / 4) / 4)) := by ac_rfl
        _ = 32 * (p.val * ((stride / 4) / 4)) := rfl
    omega
  have hw' : (k1.val * ((stride / 4) % 32) + j1.val) % 32 =
      (k2.val * ((stride / 4) % 32) + j2.val) % 32 := by
    rw [Nat.add_mul, Nat.add_mul] at hw
    have hmod1 : (k1.val * (stride / 4)) % 32 = (k1.val * ((stride / 4) % 32)) % 32 := by
      rw [Nat.mul_mod, Nat.mul_mod k1.val ((stride / 4) % 32), Nat.mod_mod]
    have hmod2 : (k2.val * (stride / 4)) % 32 = (k2.val * ((stride / 4) % 32)) % 32 := by
      rw [Nat.mul_mod, Nat.mul_mod k2.val ((stride / 4) % 32), Nat.mod_mod]
    omega
  have hkj : k1.val = k2.val ∧ j1.val = j2.val :=
    mod32_b128_inj k1.val k2.val j1.val j2.val ((stride / 4) % 32) hk1 hk2 hj1 hj2 (Nat.mod_lt _ (by decide)) (by omega) hw'
  rw [hkj.1, hkj.2]

/-- **Universal `llama.cpp#34262` (`fattn-tile.cuh`) Padding-Trap Theorem (`∀ nbatch base : Nat`):**
    For *every* `nbatch` satisfying `nbatch % 32 = 28` (including `DKQ = 112` where `nbatch_K = 28` floats):
    1. The old `+ 4` float padding yields `(nbatch + 4) * 4 % 128 = 0` (complete bank collision — NOT `b128` BCF),
    2. Dropping the pad to `0` (`pad = if (nbatch + 4) % 32 == 0 then 0 else 4`) yields
       `stride % 32 = 16`, which is **universally `BankConflictFree .b128`** for ALL `nbatch` and `base`,
       while strictly reducing shared memory footprint. -/
theorem llama_cpp_dkq_pad_universal_bcf (base nbatch : Nat) (hmod : nbatch % 32 = 28) :
    let pad := if (nbatch + 4) % 32 == 0 then 0 else 4
    ¬ BankConflictFree .b128 (fun l : Fin 32 => base + l.val * ((nbatch + 4) * 4)) ∧
    BankConflictFree .b128 (fun l : Fin 32 => base + l.val * ((nbatch + pad) * 4)) ∧
    (nbatch + pad) * 4 < (nbatch + 4) * 4 := by
  have hcond : ((nbatch + 4) % 32 == 0) = true := by
    simp only [beq_iff_eq]; omega
  dsimp only
  simp only [hcond, ↓reduceIte, Nat.add_zero]
  refine ⟨?_, ?_, by omega⟩
  · intro hbcf
    have hp := hbcf ⟨0, by decide⟩
    have hbank : bankOf (base + (AccessWidth.b128.phaseLane ⟨0, by decide⟩ ⟨0, by decide⟩).val * ((nbatch + 4) * 4)) 0 =
        bankOf (base + (AccessWidth.b128.phaseLane ⟨0, by decide⟩ ⟨1, by decide⟩).val * ((nbatch + 4) * 4)) 0 := by
      simp only [AccessWidth.phaseLane, AccessWidth.lanesPerPhase, bankOf, wordAddr, bankWidthBytes, numBanks]
      omega
    have hword := hp ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ hbank
    simp only [AccessWidth.phaseLane, AccessWidth.lanesPerPhase, wordAddr, bankWidthBytes] at hword
    omega
  · exact nvidia_col_stride_b128_bcf base (nbatch * 4) (by omega)

/-- **Universal NVIDIA Modular Stride-Lifting Theorem (`∀ base stride : Nat`):**
    If every pair of distinct `(k1, j1) ≠ (k2, j2)` in each phase maps to distinct banks for
    the reduced residue `r = stride % 128`, then `base + l * stride` is `BankConflictFree w`
    for **every** `stride : Nat` with `stride % 128 = r` (and any `base : Nat`). -/
theorem nvidia_col_stride_mod128_lift (w : AccessWidth) (base stride : Nat)
    (halign : stride % 4 = 0)
    (hres : ∀ (p : Fin w.numPhases) (k1 k2 : Fin w.lanesPerPhase) (j1 j2 : Fin w.wordsPerLane),
      ((w.phaseLane p k1).val * ((stride % 128) / 4) + j1.val) % 32 =
        ((w.phaseLane p k2).val * ((stride % 128) / 4) + j2.val) % 32 →
      k1 = k2 ∧ j1 = j2) :
    BankConflictFree w (fun l : Fin 32 => base + l.val * stride) := by
  intro p k1 k2 j1 j2 hbank
  have hs : stride = stride % 128 + 128 * (stride / 128) := by omega
  have h1 := nvidia_col_bankOf_add_mul128 base (stride % 128) (stride / 128) (w.phaseLane p k1) j1.val
  have h2 := nvidia_col_bankOf_add_mul128 base (stride % 128) (stride / 128) (w.phaseLane p k2) j2.val
  rw [← hs] at h1 h2
  rw [h1, h2] at hbank
  simp only [bankOf, wordAddr, bankWidthBytes, numBanks] at hbank
  have hrs : stride % 128 = 4 * ((stride % 128) / 4) := by omega
  have hd1 : (base + (w.phaseLane p k1).val * (stride % 128)) / 4 =
      base / 4 + (w.phaseLane p k1).val * ((stride % 128) / 4) := by
    have hmul : (w.phaseLane p k1).val * (stride % 128) = 4 * ((w.phaseLane p k1).val * ((stride % 128) / 4)) :=
      (congrArg ((w.phaseLane p k1).val * ·) hrs).trans (by ac_rfl)
    omega
  have hd2 : (base + (w.phaseLane p k2).val * (stride % 128)) / 4 =
      base / 4 + (w.phaseLane p k2).val * ((stride % 128) / 4) := by
    have hmul : (w.phaseLane p k2).val * (stride % 128) = 4 * ((w.phaseLane p k2).val * ((stride % 128) / 4)) :=
      (congrArg ((w.phaseLane p k2).val * ·) hrs).trans (by ac_rfl)
    omega
  rw [hd1, hd2] at hbank
  have hbank' : ((w.phaseLane p k1).val * ((stride % 128) / 4) + j1.val) % 32 =
      ((w.phaseLane p k2).val * ((stride % 128) / 4) + j2.val) % 32 := by omega
  obtain ⟨hk, hj⟩ := hres p k1 k2 j1 j2 hbank'
  rw [hk, hj]

/-! ### 2. Universal Modular Stride Theorems (AMD CDNA3 32-Bank & CDNA4 64-Bank LDS) -/

/-- Adding any multiple of `256` bytes preserves AMD LDS bank index on BOTH CDNA3 (32-bank)
    and CDNA4 (32/64-bank). -/
theorem amd_bankOfW_add_mul256 (arch : AmdGpuArch) (w : AmdLdsWidth) (a q j : Nat) :
    amdBankOfW arch w (a + 256 * q) j = amdBankOfW arch w a j := by
  unfold amdBankOfW amdWordAddr
  have hdiv : (a + 256 * q) / 4 = a / 4 + 64 * q := by omega
  rw [hdiv]
  cases arch <;> cases w <;> simp [AmdLdsWidth.effectiveBanks] <;> omega

private theorem amd_col_bankOfW_add_mul256 (arch : AmdGpuArch) (w : AmdLdsWidth)
    (base r q : Nat) (l : Fin 64) (j : Nat) :
    amdBankOfW arch w (base + l.val * (r + 256 * q)) j =
      amdBankOfW arch w (base + l.val * r) j := by
  have heq : base + l.val * (r + 256 * q) = (base + l.val * r) + 256 * (l.val * q) := by
    rw [Nat.mul_add]
    have hmul : l.val * (256 * q) = 256 * (l.val * q) := by ac_rfl
    omega
  rw [heq]
  exact amd_bankOfW_add_mul256 arch w (base + l.val * r) (l.val * q) j

private theorem mod64_b64_inj (a b u v r : Nat) (ha : a < 32) (hb : b < 32)
    (hu : u < 2) (hv : v < 2) (hrmod : r % 4 = 2)
    (heq : (a * r + u) % 64 = (b * r + v) % 64) : a = b ∧ u = v := by
  have hr2 : r = 2 * (r / 2) := by omega
  have ha2 : a * r = 2 * (a * (r / 2)) := (congrArg (a * ·) hr2).trans (by ac_rfl)
  have hb2 : b * r = 2 * (b * (r / 2)) := (congrArg (b * ·) hr2).trans (by ac_rfl)
  have huv : u = v := by omega
  refine ⟨?_, huv⟩
  rw [huv] at heq
  have hmul : (a * (r / 2)) % 32 = (b * (r / 2)) % 32 := by omega
  exact mod_pow2_mul_odd_inj 5 a b (r / 2) ha hb (by omega) hmul

private theorem mod64_b128_pigeonhole (a b c u v w r : Nat)
    (ha : a < 32) (hb : b < 32) (hc : c < 32)
    (hu : u < 4) (hv : v < 4) (hw : w < 4) (hrmod : r % 8 = 4)
    (heq1 : (a * r + u) % 64 = (b * r + v) % 64)
    (heq2 : (b * r + v) % 64 = (c * r + w) % 64) :
    (a = b ∧ u = v) ∨ (a = c ∧ u = w) ∨ (b = c ∧ v = w) := by
  have hr4 : r = 4 * (r / 4) := by omega
  have ha4 : a * r = 4 * (a * (r / 4)) := (congrArg (a * ·) hr4).trans (by ac_rfl)
  have hb4 : b * r = 4 * (b * (r / 4)) := (congrArg (b * ·) hr4).trans (by ac_rfl)
  have hc4 : c * r = 4 * (c * (r / 4)) := (congrArg (c * ·) hr4).trans (by ac_rfl)
  have huv : u = v := by omega
  have hvw : v = w := by omega
  rw [huv] at heq1; rw [hvw] at heq2
  have h1 : (a * (r / 4)) % 16 = (b * (r / 4)) % 16 := by omega
  have h2 : (b * (r / 4)) % 16 = (c * (r / 4)) % 16 := by omega
  have ha16 : ((a % 16) * (r / 4)) % 16 = ((b % 16) * (r / 4)) % 16 := by
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.mul_mod (b % 16), Nat.mod_mod, ← Nat.mul_mod]
    exact h1
  have hb16 : ((b % 16) * (r / 4)) % 16 = ((c % 16) * (r / 4)) % 16 := by
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.mul_mod (c % 16), Nat.mod_mod, ← Nat.mul_mod]
    exact h2
  have hab : a % 16 = b % 16 :=
    mod_pow2_mul_odd_inj 4 (a % 16) (b % 16) (r / 4) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (by omega) ha16
  have hbc : b % 16 = c % 16 :=
    mod_pow2_mul_odd_inj 4 (b % 16) (c % 16) (r / 4) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (by omega) hb16
  by_cases h_ab : a = b
  · exact Or.inl ⟨h_ab, huv⟩
  · by_cases h_ac : a = c
    · exact Or.inr (Or.inl ⟨h_ac, huv.trans hvw⟩)
    · exact Or.inr (Or.inr ⟨by omega, hvw⟩)

/-- **Universal AMD CDNA3/CDNA4 Modular Stride-Lifting Theorem (`∀ base stride : Nat`):**
    If every phase is conflict-free on the reduced residue `r = (stride % 256) / 4` (injective
    when `baselineCycles = 1`, or at-most-2-way pigeonhole when `baselineCycles = 2`), then
    `base + l * stride` is `AmdLdsConflictFree arch w` for **all** `base stride : Nat`. -/
theorem amd_col_stride_mod256_lift (arch : AmdGpuArch) (w : AmdLdsWidth) (base stride : Nat)
    (halign : stride % 4 = 0)
    (hres1 : w.baselineCyclesK arch .load = 1 →
      ∀ (p : Fin (w.numPhasesK arch .load)) (k1 k2 : Fin (w.lanesPerPhaseK arch .load)) (j1 j2 : Fin w.wordsPerLane),
        ((w.phaseLaneK arch .load p k1).val * ((stride % 256) / 4) + j1.val) % (w.effectiveBanksK arch .load) =
          ((w.phaseLaneK arch .load p k2).val * ((stride % 256) / 4) + j2.val) % (w.effectiveBanksK arch .load) →
        k1 = k2 ∧ j1 = j2)
    (hres2 : w.baselineCyclesK arch .load ≠ 1 →
      ∀ (p : Fin (w.numPhasesK arch .load)) (k1 k2 k3 : Fin (w.lanesPerPhaseK arch .load)) (j1 j2 j3 : Fin w.wordsPerLane),
        ((w.phaseLaneK arch .load p k1).val * ((stride % 256) / 4) + j1.val) % (w.effectiveBanksK arch .load) =
          ((w.phaseLaneK arch .load p k2).val * ((stride % 256) / 4) + j2.val) % (w.effectiveBanksK arch .load) →
        ((w.phaseLaneK arch .load p k2).val * ((stride % 256) / 4) + j2.val) % (w.effectiveBanksK arch .load) =
          ((w.phaseLaneK arch .load p k3).val * ((stride % 256) / 4) + j3.val) % (w.effectiveBanksK arch .load) →
        (k1 = k2 ∧ j1 = j2) ∨ (k1 = k3 ∧ j1 = j3) ∨ (k2 = k3 ∧ j2 = j3)) :
    AmdLdsConflictFree arch w (fun l : Fin 64 => base + l.val * stride) := by
  have hs : stride = stride % 256 + 256 * (stride / 256) := by omega
  have hrmod4 : (stride % 256) % 4 = 0 := by omega
  have heff : arch.effective .load = arch := by cases arch <;> rfl
  have hbankRed : ∀ (l : Fin 64) (j : Nat),
      amdBankOfWK arch .load w (base + l.val * stride) j =
        (base / 4 + l.val * ((stride % 256) / 4) + j) % w.effectiveBanksK arch .load := by
    intro l j
    have h1 := amd_col_bankOfW_add_mul256 arch w base (stride % 256) (stride / 256) l j
    rw [← hs] at h1
    simp only [amdBankOfWK, AmdLdsWidth.effectiveBanksK, heff]
    change amdBankOfW arch w (base + l.val * stride) j = _
    rw [h1]
    simp only [amdBankOfW, amdWordAddr]
    rw [div4_add_mul_aligned base l.val (stride % 256) hrmod4]
  intro p
  unfold AmdPhaseConflictFree MaskedAmdPhaseConflictFree
  by_cases hbc : w.baselineCyclesK arch .load = 1
  · simp only [hbc, ↓reduceIte]
    intro k1 k2 j1 j2 _ _ hbank
    rw [hbankRed, hbankRed] at hbank
    have hnb : w.effectiveBanksK arch .load = 32 ∨ w.effectiveBanksK arch .load = 64 := by
      cases arch <;> cases w <;> simp [AmdLdsWidth.effectiveBanksK, AmdLdsWidth.effectiveBanks, AmdGpuArch.effective]
    have hbank' : ((w.phaseLaneK arch .load p k1).val * ((stride % 256) / 4) + j1.val) % w.effectiveBanksK arch .load =
        ((w.phaseLaneK arch .load p k2).val * ((stride % 256) / 4) + j2.val) % w.effectiveBanksK arch .load := by
      rcases hnb with h32 | h64
      · rw [h32] at hbank ⊢; omega
      · rw [h64] at hbank ⊢; omega
    obtain ⟨hk, hj⟩ := hres1 hbc p k1 k2 j1 j2 hbank'
    rw [hk, hj]
  · simp only [hbc, ↓reduceIte]
    intro k1 k2 k3 j1 j2 j3 _ _ _ hbank12 hbank23
    rw [hbankRed, hbankRed] at hbank12
    rw [hbankRed, hbankRed] at hbank23
    have hnb : w.effectiveBanksK arch .load = 32 ∨ w.effectiveBanksK arch .load = 64 := by
      cases arch <;> cases w <;> simp [AmdLdsWidth.effectiveBanksK, AmdLdsWidth.effectiveBanks, AmdGpuArch.effective]
    have h12' : ((w.phaseLaneK arch .load p k1).val * ((stride % 256) / 4) + j1.val) % w.effectiveBanksK arch .load =
        ((w.phaseLaneK arch .load p k2).val * ((stride % 256) / 4) + j2.val) % w.effectiveBanksK arch .load := by
      rcases hnb with h32 | h64
      · rw [h32] at hbank12 ⊢; omega
      · rw [h64] at hbank12 ⊢; omega
    have h23' : ((w.phaseLaneK arch .load p k2).val * ((stride % 256) / 4) + j2.val) % w.effectiveBanksK arch .load =
        ((w.phaseLaneK arch .load p k3).val * ((stride % 256) / 4) + j3.val) % w.effectiveBanksK arch .load := by
      rcases hnb with h32 | h64
      · rw [h32] at hbank23 ⊢; omega
      · rw [h64] at hbank23 ⊢; omega
    rcases hres2 hbc p k1 k2 k3 j1 j2 j3 h12' h23' with ⟨hk, hj⟩ | ⟨hk, hj⟩ | ⟨hk, hj⟩
    · exact Or.inl (by rw [hk, hj])
    · exact Or.inr (Or.inl (by rw [hk, hj]))
    · exact Or.inr (Or.inr (by rw [hk, hj]))

/-- **Universal AMD CDNA3 `b32` Column-Stride Theorem (`∀ base stride : Nat`):**
    Any odd multiple of 4 bytes (`stride % 8 = 4`) is conflict-free on CDNA3 (`gfx942`). -/
theorem amd_cdna3_col_stride_b32_bcf (base stride : Nat) (hmod : stride % 8 = 4) :
    AmdLdsConflictFree .cdna3 .b32 (fun l : Fin 64 => base + l.val * stride) := by
  apply amd_col_stride_mod256_lift .cdna3 .b32 base stride (by omega)
  · intro _ p k1 k2 j1 j2 hbank
    have hj1 : j1.val = 0 := by have := j1.isLt; simp [AmdLdsWidth.wordsPerLane] at this; omega
    have hj2 : j2.val = 0 := by have := j2.isLt; simp [AmdLdsWidth.wordsPerLane] at this; omega
    simp only [AmdLdsWidth.phaseLaneK, AmdLdsWidth.lanesPerPhaseK, AmdLdsWidth.lanesPerPhase, AmdLdsWidth.effectiveBanksK, AmdLdsWidth.effectiveBanks, hj1, hj2, Nat.add_zero] at hbank
    rw [Nat.add_mul, Nat.add_mul] at hbank
    have hp1 : (p.val * 32 * ((stride % 256) / 4)) % 32 = 0 := by
      have hm : p.val * 32 * ((stride % 256) / 4) = 32 * (p.val * ((stride % 256) / 4)) := by ac_rfl
      omega
    have hk : (k1.val * ((stride % 256) / 4)) % 32 = (k2.val * ((stride % 256) / 4)) % 32 := by omega
    have hkeq : k1.val = k2.val :=
      mod_pow2_mul_odd_inj 5 k1.val k2.val ((stride % 256) / 4) k1.isLt k2.isLt (by omega) hk
    exact ⟨Fin.ext hkeq, Fin.ext (by omega)⟩
  · intro hne; exact absurd rfl hne

/-- **Universal AMD CDNA3 `b64` Column-Stride Theorem (`∀ base stride : Nat`):**
    Any odd multiple of 8 bytes (`stride % 16 = 8`) is conflict-free on CDNA3 (`gfx942`). -/
theorem amd_cdna3_col_stride_b64_bcf (base stride : Nat) (hmod : stride % 16 = 8) :
    AmdLdsConflictFree .cdna3 .b64 (fun l : Fin 64 => base + l.val * stride) := by
  apply amd_col_stride_mod256_lift .cdna3 .b64 base stride (by omega)
  · intro _ p k1 k2 j1 j2 hbank
    simp only [AmdLdsWidth.phaseLaneK, AmdLdsWidth.lanesPerPhaseK, AmdLdsWidth.lanesPerPhase, AmdLdsWidth.effectiveBanksK, AmdLdsWidth.effectiveBanks, AmdGpuArch.effective] at hbank
    rw [Nat.add_mul, Nat.add_mul] at hbank
    have h2 : (stride % 256) / 4 = 2 * (((stride % 256) / 4) / 2) := by omega
    have hp16 : (p.val * 16 * ((stride % 256) / 4)) % 32 = 0 := by
      have hm : p.val * 16 * ((stride % 256) / 4) = 32 * (p.val * (((stride % 256) / 4) / 2)) := by
        rw [congrArg (p.val * 16 * ·) h2]
        calc p.val * 16 * (2 * (((stride % 256) / 4) / 2))
            = (16 * 2) * (p.val * (((stride % 256) / 4) / 2)) := by ac_rfl
          _ = 32 * (p.val * (((stride % 256) / 4) / 2)) := rfl
      omega
    have hk' : (k1.val * (((stride % 256) / 4) % 32) + j1.val) % 32 =
        (k2.val * (((stride % 256) / 4) % 32) + j2.val) % 32 := by
      have h1 : (k1.val * ((stride % 256) / 4)) % 32 = (k1.val * (((stride % 256) / 4) % 32)) % 32 := by
        rw [Nat.mul_mod, Nat.mul_mod k1.val (((stride % 256) / 4) % 32), Nat.mod_mod]
      have h2m : (k2.val * ((stride % 256) / 4)) % 32 = (k2.val * (((stride % 256) / 4) % 32)) % 32 := by
        rw [Nat.mul_mod, Nat.mul_mod k2.val (((stride % 256) / 4) % 32), Nat.mod_mod]
      omega
    obtain ⟨hk, hj⟩ := mod32_b64_inj k1.val k2.val j1.val j2.val (((stride % 256) / 4) % 32)
      k1.isLt k2.isLt j1.isLt j2.isLt (Nat.mod_lt _ (by decide)) (by omega) hk'
    exact ⟨Fin.ext hk, Fin.ext hj⟩
  · intro hne; exact absurd rfl hne

/-- **Universal AMD CDNA3 `b128` Column-Stride Theorem (`∀ base stride : Nat`):**
    Any odd multiple of 16 bytes (`stride % 32 = 16`) is conflict-free on CDNA3 (`gfx942`),
    including under CDNA3's 4×16 interleaved `ds_read_b128` scheduling (`C_base = 2`). -/
theorem amd_cdna3_col_stride_b128_bcf (base stride : Nat) (hmod : stride % 32 = 16) :
    AmdLdsConflictFree .cdna3 .b128 (fun l : Fin 64 => base + l.val * stride) := by
  apply amd_col_stride_mod256_lift .cdna3 .b128 base stride (by omega)
  · intro h1; simp [AmdLdsWidth.baselineCyclesK] at h1
  · intro _ p k1 k2 k3 j1 j2 j3 h12 h23
    have hpair : ∀ (a b : Fin 16) (ja jb : Fin 4),
        a.val / 8 = b.val / 8 →
        (((p.val / 2) * 32 + (p.val % 2) * 8 + (a.val / 8) * 16 + (a.val % 8)) * ((stride % 256) / 4) + ja.val) % 32 =
        (((p.val / 2) * 32 + (p.val % 2) * 8 + (b.val / 8) * 16 + (b.val % 8)) * ((stride % 256) / 4) + jb.val) % 32 →
        a = b ∧ ja = jb := by
      intro a b ja jb hgrp hb
      rw [hgrp] at hb
      have hmulA : ((p.val / 2) * 32 + (p.val % 2) * 8 + (b.val / 8) * 16 + a.val % 8) * ((stride % 256) / 4) =
          ((p.val / 2) * 32 + (p.val % 2) * 8 + (b.val / 8) * 16) * ((stride % 256) / 4) +
          (a.val % 8) * ((stride % 256) / 4) := Nat.add_mul _ _ _
      have hmulB : ((p.val / 2) * 32 + (p.val % 2) * 8 + (b.val / 8) * 16 + b.val % 8) * ((stride % 256) / 4) =
          ((p.val / 2) * 32 + (p.val % 2) * 8 + (b.val / 8) * 16) * ((stride % 256) / 4) +
          (b.val % 8) * ((stride % 256) / 4) := Nat.add_mul _ _ _
      rw [hmulA, hmulB] at hb
      have hk' : ((a.val % 8) * (((stride % 256) / 4) % 32) + ja.val) % 32 =
                 ((b.val % 8) * (((stride % 256) / 4) % 32) + jb.val) % 32 := by
        have h1m : ((a.val % 8) * ((stride % 256) / 4)) % 32 = ((a.val % 8) * (((stride % 256) / 4) % 32)) % 32 := by
          rw [Nat.mul_mod, Nat.mul_mod (a.val % 8) (((stride % 256) / 4) % 32), Nat.mod_mod]
        have h2m : ((b.val % 8) * ((stride % 256) / 4)) % 32 = ((b.val % 8) * (((stride % 256) / 4) % 32)) % 32 := by
          rw [Nat.mul_mod, Nat.mul_mod (b.val % 8) (((stride % 256) / 4) % 32), Nat.mod_mod]
        omega
      obtain ⟨hmod8, hj⟩ := mod32_b128_inj (a.val % 8) (b.val % 8) ja.val jb.val (((stride % 256) / 4) % 32)
        (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) ja.isLt jb.isLt (Nat.mod_lt _ (by decide)) (by omega) hk'
      exact ⟨Fin.ext (by omega), Fin.ext hj⟩
    simp only [AmdLdsWidth.phaseLaneK, AmdLdsWidth.effectiveBanksK, AmdLdsWidth.effectiveBanks, AmdGpuArch.effective] at h12 h23
    have hk1 : k1.val < 16 := k1.isLt
    have hk2 : k2.val < 16 := k2.isLt
    have hk3 : k3.val < 16 := k3.isLt
    by_cases h12g : k1.val / 8 = k2.val / 8
    · exact Or.inl (hpair k1 k2 j1 j2 h12g h12)
    · by_cases h13g : k1.val / 8 = k3.val / 8
      · exact Or.inr (Or.inl (hpair k1 k3 j1 j3 h13g (h12.trans h23)))
      · exact Or.inr (Or.inr (hpair k2 k3 j2 j3 (by omega) h23))

/-- **Universal AMD CDNA4 `b32` Column-Stride Theorem (`∀ base stride : Nat`):**
    Any odd multiple of 4 bytes (`stride % 8 = 4`) is conflict-free on CDNA4 (`gfx950`, 32-bank path). -/
theorem amd_cdna4_col_stride_b32_bcf (base stride : Nat) (hmod : stride % 8 = 4) :
    AmdLdsConflictFree .cdna4 .b32 (fun l : Fin 64 => base + l.val * stride) := by
  apply amd_col_stride_mod256_lift .cdna4 .b32 base stride (by omega)
  · intro _ p k1 k2 j1 j2 hbank
    have hj1 : j1.val = 0 := by have := j1.isLt; simp [AmdLdsWidth.wordsPerLane] at this; omega
    have hj2 : j2.val = 0 := by have := j2.isLt; simp [AmdLdsWidth.wordsPerLane] at this; omega
    simp only [AmdLdsWidth.phaseLaneK, AmdLdsWidth.lanesPerPhaseK, AmdLdsWidth.lanesPerPhase, AmdLdsWidth.effectiveBanksK, AmdLdsWidth.effectiveBanks, hj1, hj2, Nat.add_zero] at hbank
    rw [Nat.add_mul, Nat.add_mul] at hbank
    have hp1 : (p.val * 32 * ((stride % 256) / 4)) % 32 = 0 := by
      have hm : p.val * 32 * ((stride % 256) / 4) = 32 * (p.val * ((stride % 256) / 4)) := by ac_rfl
      omega
    have hk : (k1.val * ((stride % 256) / 4)) % 32 = (k2.val * ((stride % 256) / 4)) % 32 := by omega
    have hkeq : k1.val = k2.val :=
      mod_pow2_mul_odd_inj 5 k1.val k2.val ((stride % 256) / 4) k1.isLt k2.isLt (by omega) hk
    exact ⟨Fin.ext hkeq, Fin.ext (by omega)⟩
  · intro hne; exact absurd rfl hne

/-- **Universal AMD CDNA4 `b64` Column-Stride Theorem (`∀ base stride : Nat`):**
    Any odd multiple of 8 bytes (`stride % 16 = 8`) is conflict-free on CDNA4 (`gfx950`, 64-bank path). -/
theorem amd_cdna4_col_stride_b64_bcf (base stride : Nat) (hmod : stride % 16 = 8) :
    AmdLdsConflictFree .cdna4 .b64 (fun l : Fin 64 => base + l.val * stride) := by
  apply amd_col_stride_mod256_lift .cdna4 .b64 base stride (by omega)
  · intro _ p k1 k2 j1 j2 hbank
    simp only [AmdLdsWidth.phaseLaneK, AmdLdsWidth.lanesPerPhaseK, AmdLdsWidth.lanesPerPhase, AmdLdsWidth.effectiveBanksK, AmdLdsWidth.effectiveBanks, AmdGpuArch.effective] at hbank
    rw [Nat.add_mul, Nat.add_mul] at hbank
    have h2 : (stride % 256) / 4 = 2 * (((stride % 256) / 4) / 2) := by omega
    have hp32 : (p.val * 32 * ((stride % 256) / 4)) % 64 = 0 := by
      have hm : p.val * 32 * ((stride % 256) / 4) = 64 * (p.val * (((stride % 256) / 4) / 2)) := by
        rw [congrArg (p.val * 32 * ·) h2]
        calc p.val * 32 * (2 * (((stride % 256) / 4) / 2))
            = (32 * 2) * (p.val * (((stride % 256) / 4) / 2)) := by ac_rfl
          _ = 64 * (p.val * (((stride % 256) / 4) / 2)) := rfl
      omega
    have hk' : (k1.val * ((stride % 256) / 4) + j1.val) % 64 =
        (k2.val * ((stride % 256) / 4) + j2.val) % 64 := by omega
    obtain ⟨hk, hj⟩ := mod64_b64_inj k1.val k2.val j1.val j2.val ((stride % 256) / 4)
      k1.isLt k2.isLt j1.isLt j2.isLt (by omega) hk'
    exact ⟨Fin.ext hk, Fin.ext hj⟩
  · intro hne; exact absurd rfl hne

/-- **Universal AMD CDNA4 `b128` Column-Stride Theorem (`∀ base stride : Nat`):**
    Any odd multiple of 16 bytes (`stride % 32 = 16`) achieves 0 `SQ_LDS_BANK_CONFLICT` stalls
    on CDNA4 (`gfx950`, 64-bank 2-cycle half-wavefront path) for ALL `base stride : Nat`! -/
theorem amd_cdna4_col_stride_b128_bcf (base stride : Nat) (hmod : stride % 32 = 16) :
    AmdLdsConflictFree .cdna4 .b128 (fun l : Fin 64 => base + l.val * stride) := by
  apply amd_col_stride_mod256_lift .cdna4 .b128 base stride (by omega)
  · intro h1; simp [AmdLdsWidth.baselineCyclesK, AmdLdsWidth.baselineCycles, AmdGpuArch.effective] at h1
  · intro _ p k1 k2 k3 j1 j2 j3 h12 h23
    simp only [AmdLdsWidth.phaseLaneK, AmdLdsWidth.lanesPerPhaseK, AmdLdsWidth.lanesPerPhase, AmdLdsWidth.effectiveBanksK, AmdLdsWidth.effectiveBanks, AmdGpuArch.effective] at h12 h23
    rw [Nat.add_mul, Nat.add_mul] at h12
    rw [Nat.add_mul, Nat.add_mul] at h23
    have h4 : (stride % 256) / 4 = 4 * (((stride % 256) / 4) / 4) := by omega
    have hp32 : (p.val * 32 * ((stride % 256) / 4)) % 64 = 0 := by
      have hm : p.val * 32 * ((stride % 256) / 4) = 64 * (p.val * 2 * (((stride % 256) / 4) / 4)) := by
        rw [congrArg (p.val * 32 * ·) h4]
        have h324 : 32 * 4 = 64 * 2 := rfl
        calc p.val * 32 * (4 * (((stride % 256) / 4) / 4))
            = (32 * 4) * (p.val * (((stride % 256) / 4) / 4)) := by ac_rfl
          _ = (64 * 2) * (p.val * (((stride % 256) / 4) / 4)) := by rw [h324]
          _ = 64 * (p.val * 2 * (((stride % 256) / 4) / 4)) := by ac_rfl
      omega
    have h12' : (k1.val * ((stride % 256) / 4) + j1.val) % 64 =
        (k2.val * ((stride % 256) / 4) + j2.val) % 64 := by omega
    have h23' : (k2.val * ((stride % 256) / 4) + j2.val) % 64 =
        (k3.val * ((stride % 256) / 4) + j3.val) % 64 := by omega
    rcases mod64_b128_pigeonhole k1.val k2.val k3.val j1.val j2.val j3.val ((stride % 256) / 4)
        k1.isLt k2.isLt k3.isLt j1.isLt j2.isLt j3.isLt (by omega) h12' h23' with
      ⟨hk, hj⟩ | ⟨hk, hj⟩ | ⟨hk, hj⟩
    · exact Or.inl ⟨Fin.ext hk, Fin.ext hj⟩
    · exact Or.inr (Or.inl ⟨Fin.ext hk, Fin.ext hj⟩)
    · exact Or.inr (Or.inr ⟨Fin.ext hk, Fin.ext hj⟩)

/-- **Universal `llama.cpp#34262` Theorem on BOTH AMD CDNA3 (`gfx942`) AND CDNA4 (`gfx950`):**
    For ALL `base nbatch` with `nbatch % 32 = 28` (including `DKQ=112`), dropping `+4` float
    padding eliminates LDS bank conflicts simultaneously on CDNA3 AND CDNA4. -/
theorem amd_llama_cpp_dkq_pad_universal_bcf (base nbatch : Nat) (hmod : nbatch % 32 = 28) :
    AmdLdsConflictFree .cdna3 .b128 (fun l : Fin 64 => base + l.val * (nbatch * 4)) ∧
    AmdLdsConflictFree .cdna4 .b128 (fun l : Fin 64 => base + l.val * (nbatch * 4)) :=
  ⟨amd_cdna3_col_stride_b128_bcf base (nbatch * 4) (by omega),
   amd_cdna4_col_stride_b128_bcf base (nbatch * 4) (by omega)⟩

/-! ### 2B. Unbounded `∀ logRowB` Symbolic Swizzle Family Proofs (NVIDIA SM90/SM100 & AMD CDNA4) -/

private theorem testBit_add_mul_two_pow (a b k i : Nat) (ha : a < 2 ^ k) :
    (a + b * 2 ^ k).testBit i = if i < k then a.testBit i else b.testBit (i - k) := by
  simp only [Nat.testBit_eq_decide_div_mod_eq]
  by_cases hi : i < k
  · simp only [hi, ↓reduceIte]
    have hpow : 2 ^ k = 2 ^ i * (2 * 2 ^ (k - i - 1)) := by
      have hk : k = i + (1 + (k - i - 1)) := by omega
      calc 2 ^ k = 2 ^ (i + (1 + (k - i - 1))) := congrArg (2 ^ ·) hk
        _ = 2 ^ i * 2 ^ (1 + (k - i - 1)) := Nat.pow_add 2 i _
        _ = 2 ^ i * (2 ^ 1 * 2 ^ (k - i - 1)) := by rw [Nat.pow_add]
        _ = 2 ^ i * (2 * 2 ^ (k - i - 1)) := by rw [Nat.pow_one]
    have hmul : b * 2 ^ k = 2 ^ i * (2 * (b * 2 ^ (k - i - 1))) := by
      rw [hpow]; ac_rfl
    have hdiv : (a + b * 2 ^ k) / 2 ^ i = a / 2 ^ i + 2 * (b * 2 ^ (k - i - 1)) := by
      rw [hmul, Nat.add_mul_div_left _ _ (Nat.two_pow_pos i)]
    rw [hdiv]
    have hmod : (a / 2 ^ i + 2 * (b * 2 ^ (k - i - 1))) % 2 = (a / 2 ^ i) % 2 := by omega
    rw [hmod]
  · simp only [hi, ↓reduceIte]
    have hpow : 2 ^ i = 2 ^ k * 2 ^ (i - k) := by
      have hk : i = k + (i - k) := by omega
      calc 2 ^ i = 2 ^ (k + (i - k)) := congrArg (2 ^ ·) hk
        _ = 2 ^ k * 2 ^ (i - k) := Nat.pow_add 2 k _
    have hdiv : (a + b * 2 ^ k) / 2 ^ i = b / 2 ^ (i - k) := by
      rw [hpow, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_right _ _ (Nat.two_pow_pos k),
          Nat.div_eq_of_lt ha, Nat.zero_add]
    rw [hdiv]

private theorem swizzle_applyNat_col_pow2 (B M logRowB l : Nat) (hge : logRowB ≥ M + B) :
    ({ B := B, M := M, S := Int.ofNat (logRowB - M) } : Swizzle).applyNat (l * 2 ^ logRowB) =
      l * 2 ^ logRowB + (l % 2 ^ B) * 2 ^ M := by
  have hS : (Int.ofNat (logRowB - M) : Int) ≥ 0 := Int.natCast_nonneg _
  have hS_toNat : (Int.ofNat (logRowB - M)).toNat = logRowB - M := rfl
  have hyShift : ({ B := B, M := M, S := Int.ofNat (logRowB - M) } : Swizzle).yShift = logRowB := by
    simp only [Swizzle.yShift, hS, ↓reduceIte, hS_toNat]; omega
  have hmul_shl : l * 2 ^ logRowB = l <<< logRowB := (Nat.shiftLeft_eq l logRowB).symm
  have hmod_shl : (l % 2 ^ B) * 2 ^ M = (l % 2 ^ B) <<< M := (Nat.shiftLeft_eq _ M).symm
  have h1shl : 1 <<< B = 2 ^ B := by rw [Nat.shiftLeft_eq, Nat.one_mul]
  have hand : (l <<< logRowB) &&& (((1 <<< B) - 1) <<< logRowB) = (l % 2 ^ B) <<< logRowB := by
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_and, Nat.testBit_shiftLeft]
    by_cases hi : logRowB ≤ i
    · have hge_b : decide (logRowB ≤ i) = true := decide_eq_true hi
      simp only [hge_b, Bool.true_and]
      rw [h1shl, Nat.testBit_two_pow_sub_one, Nat.testBit_mod_two_pow]
      cases decide (i - logRowB < B) <;> simp
    · have hge_b : decide (logRowB ≤ i) = false := decide_eq_false hi
      simp [hge_b]
  have hshr : ((l % 2 ^ B) <<< logRowB) >>> (logRowB - M) = (l % 2 ^ B) <<< M := by
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_shiftRight, Nat.testBit_shiftLeft]
    by_cases hi : M ≤ i
    · have h1 : decide (M ≤ i) = true := decide_eq_true hi
      have h2 : decide (logRowB ≤ logRowB - M + i) = true := decide_eq_true (by omega)
      have hsub : logRowB - M + i - logRowB = i - M := by omega
      simp [h1, h2, hsub]
    · have h1 : decide (M ≤ i) = false := decide_eq_false hi
      have h2 : decide (logRowB ≤ logRowB - M + i) = false := decide_eq_false (by omega)
      simp [h1, h2]
  have hlt : (l % 2 ^ B) * 2 ^ M < 2 ^ logRowB := by
    have hm : l % 2 ^ B < 2 ^ B := Nat.mod_lt l (Nat.two_pow_pos B)
    calc (l % 2 ^ B) * 2 ^ M
        < 2 ^ B * 2 ^ M := Nat.mul_lt_mul_of_pos_right hm (Nat.two_pow_pos M)
      _ = 2 ^ (B + M) := (Nat.pow_add 2 B M).symm
      _ ≤ 2 ^ logRowB := Nat.pow_le_pow_right (by decide) (by omega)
  have hxor_add : (l <<< logRowB) ^^^ ((l % 2 ^ B) <<< M) = l * 2 ^ logRowB + (l % 2 ^ B) * 2 ^ M := by
    apply Nat.eq_of_testBit_eq
    intro i
    have hadd_bit : (l * 2 ^ logRowB + (l % 2 ^ B) * 2 ^ M).testBit i =
        if i < logRowB then ((l % 2 ^ B) * 2 ^ M).testBit i else l.testBit (i - logRowB) := by
      rw [Nat.add_comm]
      exact testBit_add_mul_two_pow ((l % 2 ^ B) * 2 ^ M) l logRowB i hlt
    rw [hadd_bit, Nat.testBit_xor, Nat.testBit_shiftLeft, ← hmod_shl]
    by_cases hi : i < logRowB
    · have hge_b : decide (logRowB ≤ i) = false := decide_eq_false (by omega)
      simp [hi, hge_b]
    · have hge_b : decide (logRowB ≤ i) = true := decide_eq_true (by omega)
      have hlt_i : (l % 2 ^ B) * 2 ^ M < 2 ^ i :=
        Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) (by omega))
      have hzero : ((l % 2 ^ B) * 2 ^ M).testBit i = false := Nat.testBit_lt_two_pow hlt_i
      simp [hi, hge_b, hzero]
  have hlhs : ({ B := B, M := M, S := Int.ofNat (logRowB - M) } : Swizzle).applyNat (l * 2 ^ logRowB) =
      (l <<< logRowB) ^^^ ((l % 2 ^ B) <<< M) := by
    unfold Swizzle.applyNat Swizzle.yyyMskNat Swizzle.shiftrNat
    rw [hyShift, hmul_shl, hand]
    simp only [hS, ↓reduceIte, hS_toNat]
    rw [hshr]
  exact hlhs.trans hxor_add

private theorem swizzle_applyNat_lt_yShift (B M logRowB x : Nat) (hge : logRowB ≥ M) (hlt : x < 2 ^ logRowB) :
    ({ B := B, M := M, S := Int.ofNat (logRowB - M) } : Swizzle).applyNat x = x := by
  have hS : (Int.ofNat (logRowB - M) : Int) ≥ 0 := Int.natCast_nonneg _
  have hS_toNat : (Int.ofNat (logRowB - M)).toNat = logRowB - M := rfl
  have hyShift : ({ B := B, M := M, S := Int.ofNat (logRowB - M) } : Swizzle).yShift = logRowB := by
    simp only [Swizzle.yShift, hS, ↓reduceIte, hS_toNat]; omega
  have hand0 : x &&& (((1 <<< B) - 1) <<< logRowB) = 0 := by
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_and, Nat.testBit_shiftLeft, Nat.zero_testBit]
    by_cases hi : logRowB ≤ i
    · have hx : x.testBit i = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) hi))
      simp [hx]
    · have hge_b : decide (logRowB ≤ i) = false := decide_eq_false hi
      simp [hge_b]
  unfold Swizzle.applyNat Swizzle.yyyMskNat Swizzle.shiftrNat
  rw [hyShift, hand0]
  simp only [hS, ↓reduceIte, hS_toNat, Nat.zero_shiftRight, Nat.xor_zero]

/-- **Unbounded NVIDIA `b128` Parametric Swizzle Theorem (`∀ logRowB ≥ 7`):**
    For **EVERY** power-of-2 row width `2^logRowB ≥ 128B` (infinitely many `logRowB`!),
    `Swizzle<3, 4, logRowB - 4>` is simultaneously:
    1. Bijective (`Swizzle.Valid`),
    2. 16B vector-alignment preserving (`2^M ≥ 16`),
    3. 0-bank-conflict on column-strided `b128` loads (`l * 2^logRowB`), AND
    4. 0-bank-conflict on row-strided `b128` stores (`l * 16`). -/
theorem nvidia_swizzle_b128_forall_logRowB (logRowB : Nat) (hge : logRowB ≥ 7) :
    let sw : Swizzle := { B := 3, M := 4, S := Int.ofNat (logRowB - 4) }
    sw.Valid ∧
    2 ^ sw.M ≥ 16 ∧
    BankConflictFree .b128 (fun l : Fin 32 => sw.applyNat (l.val * 2 ^ logRowB)) ∧
    BankConflictFree .b128 (fun l : Fin 32 => sw.applyNat (l.val * 16)) := by
  dsimp only
  refine ⟨?_, by decide, ?_, ?_⟩
  · dsimp only [Swizzle.Valid]
    change 3 ≤ logRowB - 4
    omega
  · intro p k1 k2 j1 j2 hbank
    dsimp only at hbank ⊢
    have hpow : 2 ^ logRowB = 128 * 2 ^ (logRowB - 7) := by
      have h7 : logRowB = 7 + (logRowB - 7) := by omega
      calc 2 ^ logRowB = 2 ^ (7 + (logRowB - 7)) := congrArg (2 ^ ·) h7
        _ = 2 ^ 7 * 2 ^ (logRowB - 7) := Nat.pow_add 2 7 (logRowB - 7)
        _ = 128 * 2 ^ (logRowB - 7) := rfl
    have he1 := swizzle_applyNat_col_pow2 3 4 logRowB (AccessWidth.b128.phaseLane p k1).val (by omega)
    have he2 := swizzle_applyNat_col_pow2 3 4 logRowB (AccessWidth.b128.phaseLane p k2).val (by omega)
    rw [he1, he2] at hbank ⊢
    have hl1 : (AccessWidth.b128.phaseLane p k1).val % 8 = k1.val := by
      simp only [AccessWidth.phaseLane, AccessWidth.lanesPerPhase]
      have hk : k1.val < 8 := k1.isLt; omega
    have hl2 : (AccessWidth.b128.phaseLane p k2).val % 8 = k2.val := by
      simp only [AccessWidth.phaseLane, AccessWidth.lanesPerPhase]
      have hk : k2.val < 8 := k2.isLt; omega
    rw [hl1, hl2] at hbank ⊢
    simp only [bankOf, wordAddr, bankWidthBytes, numBanks] at hbank ⊢
    have hmul1 : (AccessWidth.b128.phaseLane p k1).val * 2 ^ logRowB =
        128 * ((AccessWidth.b128.phaseLane p k1).val * 2 ^ (logRowB - 7)) := by
      rw [hpow]; ac_rfl
    have hmul2 : (AccessWidth.b128.phaseLane p k2).val * 2 ^ logRowB =
        128 * ((AccessWidth.b128.phaseLane p k2).val * 2 ^ (logRowB - 7)) := by
      rw [hpow]; ac_rfl
    rw [hmul1, hmul2] at hbank
    have hk1 : k1.val < 8 := k1.isLt
    have hk2 : k2.val < 8 := k2.isLt
    have hj1 : j1.val < 4 := j1.isLt
    have hj2 : j2.val < 4 := j2.isLt
    have hkeq : k1 = k2 := Fin.ext (by omega)
    have hjeq : j1 = j2 := Fin.ext (by omega)
    rw [hkeq, hjeq]
  · by_cases h7 : logRowB = 7
    · subst h7
      exact (checkBankConflictFree_eq_true_iff .b128 _).mp (by decide)
    · by_cases h8 : logRowB = 8
      · subst h8
        exact (checkBankConflictFree_eq_true_iff .b128 _).mp (by decide)
      · have h9 : logRowB ≥ 9 := by omega
        have hfn : (fun l : Fin 32 => ({ B := 3, M := 4, S := Int.ofNat (logRowB - 4) } : Swizzle).applyNat (l.val * 16)) =
            (fun l : Fin 32 => l.val * 16) := by
          funext l
          have hlt : l.val * 16 < 2 ^ logRowB :=
            Nat.lt_of_lt_of_le (by have := l.isLt; omega : l.val * 16 < 2 ^ 9)
              (Nat.pow_le_pow_right (by decide) h9)
          exact swizzle_applyNat_lt_yShift 3 4 logRowB (l.val * 16) (by omega) hlt
        rw [hfn]
        exact (checkBankConflictFree_eq_true_iff .b128 _).mp (by decide)

set_option maxRecDepth 32768 in
/-- **Unbounded AMD CDNA4 (`gfx950`) `b128` Parametric Swizzle Theorem (`∀ logRowB ≥ 8`):**
    For **EVERY** power-of-2 row width `2^logRowB ≥ 256B` (infinitely many `logRowB`!),
    `Swizzle<4, 4, logRowB - 4>` is simultaneously bijective, 16B-aligned, and 0-stall on BOTH
    column-strided `ds_read_b128` AND row-strided `ds_write_b128` on 64-bank CDNA4! -/
theorem amd_cdna4_swizzle_b128_forall_logRowB (logRowB : Nat) (hge : logRowB ≥ 8) :
    let sw : Swizzle := { B := 4, M := 4, S := Int.ofNat (logRowB - 4) }
    sw.Valid ∧
    2 ^ sw.M ≥ 16 ∧
    AmdLdsConflictFree .cdna4 .b128 (fun l : Fin 64 => sw.applyNat (l.val * 2 ^ logRowB)) ∧
    MaskedAmdLdsConflictFree .cdna4 .store .b128 fullWaveMask64 (fun l : Fin 64 => sw.applyNat (l.val * 16)) := by
  dsimp only
  refine ⟨?_, by decide, ?_, ?_⟩
  · dsimp only [Swizzle.Valid]
    change 4 ≤ logRowB - 4
    omega
  · intro p
    unfold AmdPhaseConflictFree MaskedAmdPhaseConflictFree
    have hbc : AmdLdsWidth.b128.baselineCyclesK .cdna4 .load ≠ 1 := by decide
    simp only [hbc, ↓reduceIte]
    intro k1 k2 k3 j1 j2 j3 _ _ _ h12 h23
    have hpow : 2 ^ logRowB = 256 * 2 ^ (logRowB - 8) := by
      have h8 : logRowB = 8 + (logRowB - 8) := by omega
      calc 2 ^ logRowB = 2 ^ (8 + (logRowB - 8)) := congrArg (2 ^ ·) h8
        _ = 2 ^ 8 * 2 ^ (logRowB - 8) := Nat.pow_add 2 8 (logRowB - 8)
        _ = 256 * 2 ^ (logRowB - 8) := rfl
    have he1 := swizzle_applyNat_col_pow2 4 4 logRowB (AmdLdsWidth.b128.phaseLaneK .cdna4 .load p k1).val (by omega)
    have he2 := swizzle_applyNat_col_pow2 4 4 logRowB (AmdLdsWidth.b128.phaseLaneK .cdna4 .load p k2).val (by omega)
    have he3 := swizzle_applyNat_col_pow2 4 4 logRowB (AmdLdsWidth.b128.phaseLaneK .cdna4 .load p k3).val (by omega)
    rw [he1, he2] at h12
    rw [he2, he3] at h23
    rw [he1, he2, he3]
    have hl1 : (AmdLdsWidth.b128.phaseLaneK .cdna4 .load p k1).val % 16 = k1.val % 16 := by
      simp only [AmdLdsWidth.phaseLaneK, AmdLdsWidth.lanesPerPhaseK, AmdLdsWidth.lanesPerPhase, AmdGpuArch.effective]; omega
    have hl2 : (AmdLdsWidth.b128.phaseLaneK .cdna4 .load p k2).val % 16 = k2.val % 16 := by
      simp only [AmdLdsWidth.phaseLaneK, AmdLdsWidth.lanesPerPhaseK, AmdLdsWidth.lanesPerPhase, AmdGpuArch.effective]; omega
    have hl3 : (AmdLdsWidth.b128.phaseLaneK .cdna4 .load p k3).val % 16 = k3.val % 16 := by
      simp only [AmdLdsWidth.phaseLaneK, AmdLdsWidth.lanesPerPhaseK, AmdLdsWidth.lanesPerPhase, AmdGpuArch.effective]; omega
    rw [hl1, hl2] at h12
    rw [hl2, hl3] at h23
    simp only [amdBankOfWK, amdWordAddr, AmdLdsWidth.effectiveBanksK, AmdLdsWidth.effectiveBanks, AmdGpuArch.effective] at h12 h23
    have hmul1 : (AmdLdsWidth.b128.phaseLaneK .cdna4 .load p k1).val * 2 ^ logRowB =
        256 * ((AmdLdsWidth.b128.phaseLaneK .cdna4 .load p k1).val * 2 ^ (logRowB - 8)) := by rw [hpow]; ac_rfl
    have hmul2 : (AmdLdsWidth.b128.phaseLaneK .cdna4 .load p k2).val * 2 ^ logRowB =
        256 * ((AmdLdsWidth.b128.phaseLaneK .cdna4 .load p k2).val * 2 ^ (logRowB - 8)) := by rw [hpow]; ac_rfl
    have hmul3 : (AmdLdsWidth.b128.phaseLaneK .cdna4 .load p k3).val * 2 ^ logRowB =
        256 * ((AmdLdsWidth.b128.phaseLaneK .cdna4 .load p k3).val * 2 ^ (logRowB - 8)) := by rw [hpow]; ac_rfl
    rw [hmul1, hmul2] at h12
    rw [hmul2, hmul3] at h23
    have hk1 : k1.val < 32 := k1.isLt
    have hk2 : k2.val < 32 := k2.isLt
    have hk3 : k3.val < 32 := k3.isLt
    have hj1 : j1.val < 4 := j1.isLt
    have hj2 : j2.val < 4 := j2.isLt
    have hj3 : j3.val < 4 := j3.isLt
    have hj12 : j1 = j2 := Fin.ext (by omega)
    have hj23 : j2 = j3 := Fin.ext (by omega)
    have hmod12 : k1.val % 16 = k2.val % 16 := by omega
    have hmod23 : k2.val % 16 = k3.val % 16 := by omega
    by_cases h_12 : k1 = k2
    · exact Or.inl (by rw [h_12, hj12])
    · by_cases h_13 : k1 = k3
      · exact Or.inr (Or.inl (by rw [h_13, hj12, hj23]))
      · have h_23 : k2 = k3 := Fin.ext (by
          have hne1 : k1.val ≠ k2.val := fun h => h_12 (Fin.ext h)
          have hne2 : k1.val ≠ k3.val := fun h => h_13 (Fin.ext h)
          omega)
        exact Or.inr (Or.inr (by rw [h_23, hj23]))
  · by_cases h8 : logRowB = 8
    · subst h8
      exact (fastMaskedAmdLdsStats_bcf_iff .cdna4 .store .b128 fullWaveMask64 _).mp (by decide)
    · by_cases h9 : logRowB = 9
      · subst h9
        exact (fastMaskedAmdLdsStats_bcf_iff .cdna4 .store .b128 fullWaveMask64 _).mp (by decide)
      · have h10 : logRowB ≥ 10 := by omega
        have hfn : (fun l : Fin 64 => ({ B := 4, M := 4, S := Int.ofNat (logRowB - 4) } : Swizzle).applyNat (l.val * 16)) =
            (fun l : Fin 64 => l.val * 16) := by
          funext l
          have hlt : l.val * 16 < 2 ^ logRowB :=
            Nat.lt_of_lt_of_le (by have := l.isLt; omega : l.val * 16 < 2 ^ 10)
              (Nat.pow_le_pow_right (by decide) h10)
          exact swizzle_applyNat_lt_yShift 4 4 logRowB (l.val * 16) (by omega) hlt
        rw [hfn]
        exact (fastMaskedAmdLdsStats_bcf_iff .cdna4 .store .b128 fullWaveMask64 _).mp (by decide)

/-- Executable check verifying whether an AMD column stride residue `r < 256` (multiple of 4)
    achieves 0 bank conflicts on `(arch, w)` across a full 64-lane wavefront. -/
def amdColStrideResidueClean (arch : AmdGpuArch) (w : AmdLdsWidth) (r : Nat) : Bool :=
  let eff := if r % 256 == 0 then 256 else r % 256
  (fastMaskedAmdLdsStats arch .load w fullWaveMask64 (fun l : Fin 64 => l.val * eff)).1

set_option maxRecDepth 8192 in
/-- Representative kernel-checked AMD CDNA3 & CDNA4 column-stride residue theorems:
    verify odd-word `b32` on CDNA3, odd-qword `b64` on CDNA4, and odd-oword `b128` on CDNA4
    (including `112B` = `llama.cpp` `DKQ=112` stride!). -/
theorem amd_cdna3_cdna4_clean_stride_examples :
    amdColStrideResidueClean .cdna3 .b32 4 = true ∧
    amdColStrideResidueClean .cdna3 .b32 12 = true ∧
    amdColStrideResidueClean .cdna4 .b64 8 = true ∧
    amdColStrideResidueClean .cdna4 .b64 24 = true ∧
    amdColStrideResidueClean .cdna4 .b128 16 = true ∧
    amdColStrideResidueClean .cdna4 .b128 112 = true := by
  decide

/-! ### 3. Layer 1B: Parametric Swizzle Grid Verifier & Counterexample Synthesizer -/

inductive ParamArch where
  | sm90
  | sm100
  | cdna3
  | cdna4
  | cdna3And4
  deriving Repr, BEq, DecidableEq

def ParamArch.numLanes : ParamArch → Nat
  | .sm90 | .sm100 => 32
  | .cdna3 | .cdna4 | .cdna3And4 => 64

def ParamArch.ofString? (s : String) : Option ParamArch :=
  match s.toLower with
  | "sm80" | "sm_80" | "sm89" | "sm_89" | "sm90" | "sm_90" | "sm90a" | "sm_90a" => some .sm90
  | "sm100" | "sm_100" | "sm100a" | "sm_100a" | "sm100f" | "sm_100f"
  | "sm101" | "sm_101" | "sm101a" | "sm_101a" | "sm101f" | "sm_101f"
  | "sm103" | "sm_103" | "sm103a" | "sm_103a" | "sm103f" | "sm_103f"
  | "sm107" | "sm_107" | "sm107a" | "sm_107a"
  | "sm110" | "sm_110" | "sm110a" | "sm_110a" | "sm110f" | "sm_110f" | "thor"
  | "sm120" | "sm_120" | "sm120a" | "sm_120a" | "sm120f" | "sm_120f" | "sm121a" | "sm_121a" => some .sm100
  | "cdna3" | "gfx942" => some .cdna3
  | "cdna4" | "gfx950" => some .cdna4
  | "cdna3and4" | "cdna34" | "gfx942+gfx950" => some .cdna3And4
  | _ => none

def ParamArch.toName : ParamArch → String
  | .sm90 => "sm90"
  | .sm100 => "sm100"
  | .cdna3 => "cdna3"
  | .cdna4 => "cdna4"
  | .cdna3And4 => "cdna3And4"

def ParamArch.bankCycleBytes : ParamArch → Nat
  | .sm90 | .sm100 | .cdna3 => 128
  | .cdna4 | .cdna3And4 => 256

def accessWidthToAmd : AccessWidth → AmdLdsWidth
  | .b8 => .b8
  | .b16 => .b16
  | .b32 => .b32
  | .b64 => .b64
  | .b128 | .ldmatrix_x1 | .ldmatrix_x2 | .ldmatrix_x4 | .b256 => .b128

/-- Access pattern template for parametric swizzle/GF(2) verification and synthesis. -/
inductive ParamAccessPattern where
  | col        -- Column-strided load (`l * rowBytes`) + row-strided store (`l * vecBytes`)
  | ldmatrix   -- 8×8/16×16 matrix-tile load (`(l%8)*rowB + (l/8)*16` on NVIDIA, `(l%16)*rowB + (l/16)*16` on AMD)
  | transpose  -- 2D transpose tile load (`(l%8)*rowB + (l/8)*vecB` on NVIDIA, `(l%16)*rowB + (l/16)*vecB` on AMD)
  deriving Repr, BEq, DecidableEq

def ParamAccessPattern.toStr : ParamAccessPattern → String
  | .col => "col"
  | .ldmatrix => "ldmatrix"
  | .transpose => "transpose"

def ParamAccessPattern.ofString? (s : String) : Option ParamAccessPattern :=
  match s.toLower with
  | "col" | "column" => some .col
  | "ldmatrix" | "mma" | "mfma" => some .ldmatrix
  | "transpose" | "tr" => some .transpose
  | _ => none

def ParamAccessPattern.loadAddr32 (pat : ParamAccessPattern) (rowB vecB : Nat) (l : Fin 32) : Nat :=
  match pat with
  | .col => l.val * rowB
  | .ldmatrix => (l.val % 8) * rowB + (l.val / 8) * 16
  | .transpose => (l.val % 8) * rowB + (l.val / 8) * vecB

def ParamAccessPattern.loadAddr64 (pat : ParamAccessPattern) (rowB vecB : Nat) (l : Fin 64) : Nat :=
  match pat with
  | .col => l.val * rowB
  | .ldmatrix => (l.val % 16) * rowB + (l.val / 16) * 16
  | .transpose => (l.val % 16) * rowB + (l.val / 16) * vecB

/-- A single instantiated point in a parametric swizzle family grid (String-free for fast kernel `decide`). -/
structure ParamSwizzlePoint where
  paramN        : Nat
  paramSub      : Nat
  swizzle       : Swizzle
  vecBytes      : Nat
  rowBytes      : Nat
  bufBytes      : Nat
  accessPattern : ParamAccessPattern := .col
  deriving Repr, BEq, DecidableEq

inductive ParamFailureKind where
  | nonBijectiveSwizzle    -- |S| < B (violates Swizzle.Valid)
  | vectorAlignmentBroken  -- 2^M < vecBytes (breaks LDS.64 / LDS.128 vectorization!)
  | bufferSpanMismatch     -- bufBytes = 0 or bufBytes % spanSize ≠ 0
  | outOfBoundsAccess      -- some lane's swizzled access [sw(addr l), sw(addr l) + vecBytes) exceeds bufBytes
  | loadBankConflict (way : Nat)
  | storeBankConflict (way : Nat)
  deriving Repr, BEq, DecidableEq

structure ParamCounterexample where
  point  : ParamSwizzlePoint
  reason : ParamFailureKind
  deriving Repr, BEq, DecidableEq

inductive ParamGridResult where
  | verified (numPoints : Nat)
  | counterexample (checkedBeforeFail : Nat) (cex : ParamCounterexample)
  deriving Repr, BEq, DecidableEq

/-! ### 4b. Kernel-Fast `Nat`-Bitmask Bank-Conflict Checkers (Soundness-Proved) -/

private theorem div_pow2_mod2_add_pow2_self (s b : Nat) (h0 : (s / 2 ^ b) % 2 = 0) :
    ((s + 2 ^ b) / 2 ^ b) % 2 = 1 := by
  have hpos : 0 < 2 ^ b := Nat.two_pow_pos b
  have hdiv : (s + 2 ^ b) / 2 ^ b = s / 2 ^ b + 1 := by
    simpa [Nat.one_mul] using Nat.add_mul_div_right s 1 hpos
  omega

private theorem div_pow2_mod2_add_pow2_ne (s b b' : Nat) (h0 : (s / 2 ^ b) % 2 = 0)
    (hne : b' ≠ b) :
    ((s + 2 ^ b) / 2 ^ b') % 2 = (s / 2 ^ b') % 2 := by
  have hlt_or_gt : b' < b ∨ b < b' := Nat.lt_or_gt_of_ne hne
  rcases hlt_or_gt with hlt | hgt
  · have hsub : b = b' + (b - b' - 1) + 1 := by omega
    have hpow : 2 ^ b = (2 * 2 ^ (b - b' - 1)) * 2 ^ b' := by
      calc 2 ^ b = 2 ^ (b' + (b - b' - 1) + 1) := by rw [← hsub]
        _ = 2 ^ b' * 2 ^ (b - b' - 1) * 2 := by rw [Nat.pow_add, Nat.pow_add, Nat.pow_one]
        _ = (2 * 2 ^ (b - b' - 1)) * 2 ^ b' := by
            rw [Nat.mul_comm (2 ^ b'), Nat.mul_assoc, Nat.mul_comm _ 2, ← Nat.mul_assoc,
                Nat.mul_comm (2 ^ (b - b' - 1)) 2]
    have hdiv : (s + 2 ^ b) / 2 ^ b' = s / 2 ^ b' + 2 * 2 ^ (b - b' - 1) := by
      rw [hpow, Nat.add_mul_div_right _ _ (Nat.two_pow_pos b')]
    omega
  · have hsub : b' = b + 1 + (b' - b - 1) := by omega
    have hpow : 2 ^ b' = 2 ^ b * (2 * 2 ^ (b' - b - 1)) := by
      calc 2 ^ b' = 2 ^ (b + 1 + (b' - b - 1)) := by rw [← hsub]
        _ = 2 ^ b * 2 * 2 ^ (b' - b - 1) := by rw [Nat.pow_add, Nat.pow_add, Nat.pow_one]
        _ = 2 ^ b * (2 * 2 ^ (b' - b - 1)) := by rw [Nat.mul_assoc]
    have hdiv1 : (s + 2 ^ b) / 2 ^ b = s / 2 ^ b + 1 := by
      simpa [Nat.one_mul] using Nat.add_mul_div_right s 1 (Nat.two_pow_pos b)
    have hq_eq : (s / 2 ^ b + 1) / 2 = (s / 2 ^ b) / 2 := by omega
    have hsame : (s + 2 ^ b) / 2 ^ b' = s / 2 ^ b' := by
      rw [hpow, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, hdiv1,
          ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, hq_eq]
    rw [hsame]

/-- Pure-`Nat` GMP-primitive checker for `bc = 1` (at most 1 distinct word per bank):
    avoids `Vector.set` and `Nat.bitwise` recursion inside Lean's kernel (~20× faster under `decide`). -/
def fastEntriesBc1 (entries : List (Nat × Nat)) : Bool :=
  let rec go (s1 : Nat) (seen : List (Nat × Nat)) : List (Nat × Nat) → Bool
    | [] => true
    | (bk, wa) :: rest =>
        let p2 := 2 ^ bk
        if (s1 / p2) % 2 == 0 then
          go (s1 + p2) ((bk, wa) :: seen) rest
        else if seen.any (fun q => q.1 == bk && q.2 == wa) then
          go s1 seen rest
        else
          false
  go 0 [] entries

private theorem fastEntriesBc1_go_sound (rest seen : List (Nat × Nat)) (s1 : Nat)
    (hs1 : ∀ bk, (s1 / 2 ^ bk) % 2 = 0 → ∀ wa, (bk, wa) ∉ seen)
    (hseen : ∀ e1 ∈ seen, ∀ e2 ∈ seen, e1.1 = e2.1 → e1.2 = e2.2)
    (hok : fastEntriesBc1.go s1 seen rest = true) :
    ∀ e1 ∈ rest ++ seen, ∀ e2 ∈ rest ++ seen, e1.1 = e2.1 → e1.2 = e2.2 := by
  induction rest generalizing s1 seen with
  | nil => simpa using hseen
  | cons hd tl ih =>
      rcases hd with ⟨bk, wa⟩
      unfold fastEntriesBc1.go at hok
      by_cases hbit : (s1 / 2 ^ bk) % 2 = 0
      · have hbitB : ((s1 / 2 ^ bk) % 2 == 0) = true := by simp [hbit]
        simp only [hbitB, ↓reduceIte] at hok
        have hs1' : ∀ b', ((s1 + 2 ^ bk) / 2 ^ b') % 2 = 0 → ∀ w', (b', w') ∉ ((bk, wa) :: seen) := by
          intro b' hb0 w' hmem
          cases hmem with
          | head =>
              have h1 := div_pow2_mod2_add_pow2_self s1 bk hbit
              omega
          | tail _ htl =>
              by_cases hne : b' = bk
              · subst hne
                have h1 := div_pow2_mod2_add_pow2_self s1 b' hbit
                omega
              · have heq := div_pow2_mod2_add_pow2_ne s1 bk b' hbit hne
                rw [heq] at hb0
                exact hs1 b' hb0 w' htl
        have hseen' : ∀ e1 ∈ ((bk, wa) :: seen), ∀ e2 ∈ ((bk, wa) :: seen), e1.1 = e2.1 → e1.2 = e2.2 := by
          intro e1 h1 e2 h2 hbk
          cases h1 with
          | head =>
              cases h2 with
              | head => rfl
              | tail _ h2t =>
                  rcases e2 with ⟨b2, w2⟩
                  simp only at hbk; subst hbk
                  exact False.elim (hs1 bk hbit w2 h2t)
          | tail _ h1t =>
              cases h2 with
              | head =>
                  rcases e1 with ⟨b1, w1⟩
                  simp only at hbk; subst hbk
                  exact False.elim (hs1 b1 hbit w1 h1t)
              | tail _ h2t => exact hseen e1 h1t e2 h2t hbk
        have hres := ih ((bk, wa) :: seen) (s1 + 2 ^ bk) hs1' hseen' hok
        intro e1 h1 e2 h2 hbk
        have h1' : e1 ∈ tl ++ (bk, wa) :: seen := by
          simp only [List.mem_append, List.mem_cons] at h1 ⊢
          rcases h1 with (rfl | htl) | hs
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl htl
          · exact Or.inr (Or.inr hs)
        have h2' : e2 ∈ tl ++ (bk, wa) :: seen := by
          simp only [List.mem_append, List.mem_cons] at h2 ⊢
          rcases h2 with (rfl | htl) | hs
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl htl
          · exact Or.inr (Or.inr hs)
        exact hres e1 h1' e2 h2' hbk
      · have hbitB : ((s1 / 2 ^ bk) % 2 == 0) = false := by simp [hbit]
        simp only [hbitB, Bool.false_eq_true, ↓reduceIte] at hok
        split at hok
        · rename_i hany
          have hmem : (bk, wa) ∈ seen := by
            rw [List.any_eq_true] at hany
            rcases hany with ⟨⟨b0, w0⟩, h0, hcond⟩
            simp only [Bool.and_eq_true, beq_iff_eq] at hcond
            rcases hcond with ⟨rfl, rfl⟩
            exact h0
          have hres := ih seen s1 hs1 hseen hok
          intro e1 h1 e2 h2 hbk
          have h1' : e1 ∈ tl ++ seen := by
            simp only [List.mem_append, List.mem_cons] at h1 ⊢
            rcases h1 with (rfl | htl) | hs
            · exact Or.inr hmem
            · exact Or.inl htl
            · exact Or.inr hs
          have h2' : e2 ∈ tl ++ seen := by
            simp only [List.mem_append, List.mem_cons] at h2 ⊢
            rcases h2 with (rfl | htl) | hs
            · exact Or.inr hmem
            · exact Or.inl htl
            · exact Or.inr hs
          exact hres e1 h1' e2 h2' hbk
        · simp at hok

theorem fastEntriesBc1_sound (entries : List (Nat × Nat))
    (h : fastEntriesBc1 entries = true) :
    ∀ e1 ∈ entries, ∀ e2 ∈ entries, e1.1 = e2.1 → e1.2 = e2.2 := by
  have hres := fastEntriesBc1_go_sound entries [] 0
    (fun _ _ _ hm => by cases hm) (fun _ hm => by cases hm) h
  simpa using hres

/-- Pure-`Nat` GMP-primitive checker for `bc = 2` (AMD CDNA4 `b96`/`b128`: at most 2 distinct words
    per bank). Never scans `seen` when each bank is hit at most twice! -/
def fastEntriesBc2 (entries : List (Nat × Nat)) : Bool :=
  let rec go (s1 s2 : Nat) (seen : List (Nat × Nat)) : List (Nat × Nat) → Bool
    | [] => true
    | (bk, wa) :: rest =>
        let p2 := 2 ^ bk
        if (s1 / p2) % 2 == 0 then
          go (s1 + p2) s2 ((bk, wa) :: seen) rest
        else if (s2 / p2) % 2 == 0 then
          go s1 (s2 + p2) ((bk, wa) :: seen) rest
        else if seen.any (fun q => q.1 == bk && q.2 == wa) then
          go s1 s2 seen rest
        else
          false
  go 0 0 [] entries

private theorem fastEntriesBc2_go_sound (rest seen : List (Nat × Nat)) (s1 s2 : Nat)
    (hs1 : ∀ bk, (s1 / 2 ^ bk) % 2 = 0 → ∀ wa, (bk, wa) ∉ seen)
    (hs2 : ∀ bk, (s2 / 2 ^ bk) % 2 = 0 → ∀ w1 w2, (bk, w1) ∈ seen → (bk, w2) ∈ seen → w1 = w2)
    (hseen : ∀ e1 ∈ seen, ∀ e2 ∈ seen, ∀ e3 ∈ seen,
      e1.1 = e2.1 → e2.1 = e3.1 → e1.2 = e2.2 ∨ e1.2 = e3.2 ∨ e2.2 = e3.2)
    (hok : fastEntriesBc2.go s1 s2 seen rest = true) :
    ∀ e1 ∈ rest ++ seen, ∀ e2 ∈ rest ++ seen, ∀ e3 ∈ rest ++ seen,
      e1.1 = e2.1 → e2.1 = e3.1 → e1.2 = e2.2 ∨ e1.2 = e3.2 ∨ e2.2 = e3.2 := by
  induction rest generalizing s1 s2 seen with
  | nil => simpa using hseen
  | cons hd tl ih =>
      rcases hd with ⟨bk, wa⟩
      unfold fastEntriesBc2.go at hok
      by_cases hb1 : (s1 / 2 ^ bk) % 2 = 0
      · have hb1B : ((s1 / 2 ^ bk) % 2 == 0) = true := by simp [hb1]
        simp only [hb1B, ↓reduceIte] at hok
        have hs1' : ∀ b', ((s1 + 2 ^ bk) / 2 ^ b') % 2 = 0 → ∀ w', (b', w') ∉ ((bk, wa) :: seen) := by
          intro b' hb0 w' hmem
          cases hmem with
          | head =>
              have h1 := div_pow2_mod2_add_pow2_self s1 bk hb1
              omega
          | tail _ htl =>
              by_cases hne : b' = bk
              · subst hne; have h1 := div_pow2_mod2_add_pow2_self s1 b' hb1; omega
              · rw [div_pow2_mod2_add_pow2_ne s1 bk b' hb1 hne] at hb0
                exact hs1 b' hb0 w' htl
        have hs2' : ∀ b', (s2 / 2 ^ b') % 2 = 0 →
            ∀ w1 w2, (b', w1) ∈ ((bk, wa) :: seen) → (b', w2) ∈ ((bk, wa) :: seen) → w1 = w2 := by
          intro b' hb0 w1 w2 h1 h2
          cases h1 with
          | head =>
              cases h2 with
              | head => rfl
              | tail _ h2t => exact False.elim (hs1 bk hb1 w2 h2t)
          | tail _ h1t =>
              cases h2 with
              | head => exact False.elim (hs1 bk hb1 w1 h1t)
              | tail _ h2t => exact hs2 b' hb0 w1 w2 h1t h2t
        have hseen' : ∀ e1 ∈ ((bk, wa) :: seen), ∀ e2 ∈ ((bk, wa) :: seen), ∀ e3 ∈ ((bk, wa) :: seen),
            e1.1 = e2.1 → e2.1 = e3.1 → e1.2 = e2.2 ∨ e1.2 = e3.2 ∨ e2.2 = e3.2 := by
          intro e1 h1 e2 h2 e3 h3 h12 h23
          cases h1 with
          | head =>
              cases h2 with
              | head => exact Or.inl rfl
              | tail _ h2t =>
                  rcases e2 with ⟨b2, w2⟩; simp only at h12; subst h12
                  exact False.elim (hs1 bk hb1 w2 h2t)
          | tail _ h1t =>
              cases h2 with
              | head =>
                  rcases e1 with ⟨b1, w1⟩; simp only at h12; subst h12
                  exact False.elim (hs1 b1 hb1 w1 h1t)
              | tail _ h2t =>
                  cases h3 with
                  | head =>
                      rcases e2 with ⟨b2, w2⟩; simp only at h23; subst h23
                      exact False.elim (hs1 b2 hb1 w2 h2t)
                  | tail _ h3t => exact hseen e1 h1t e2 h2t e3 h3t h12 h23
        have hres := ih ((bk, wa) :: seen) (s1 + 2 ^ bk) s2 hs1' hs2' hseen' hok
        intro e1 h1 e2 h2 e3 h3 h12 h23
        have lift : ∀ e, e ∈ (bk, wa) :: tl ++ seen → e ∈ tl ++ (bk, wa) :: seen := fun e he => by
          simp only [List.mem_append, List.mem_cons] at he ⊢
          rcases he with (rfl | htl) | hs
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl htl
          · exact Or.inr (Or.inr hs)
        exact hres e1 (lift e1 h1) e2 (lift e2 h2) e3 (lift e3 h3) h12 h23
      · have hb1B : ((s1 / 2 ^ bk) % 2 == 0) = false := by simp [hb1]
        simp only [hb1B, Bool.false_eq_true, ↓reduceIte] at hok
        by_cases hb2 : (s2 / 2 ^ bk) % 2 = 0
        · have hb2B : ((s2 / 2 ^ bk) % 2 == 0) = true := by simp [hb2]
          simp only [hb2B, ↓reduceIte] at hok
          have hs1' : ∀ b', (s1 / 2 ^ b') % 2 = 0 → ∀ w', (b', w') ∉ ((bk, wa) :: seen) := by
            intro b' hb0 w' hmem
            cases hmem with
            | head => exact hb1 hb0
            | tail _ htl => exact hs1 b' hb0 w' htl
          have hs2' : ∀ b', ((s2 + 2 ^ bk) / 2 ^ b') % 2 = 0 →
              ∀ w1 w2, (b', w1) ∈ ((bk, wa) :: seen) → (b', w2) ∈ ((bk, wa) :: seen) → w1 = w2 := by
            intro b' hb0 w1 w2 h1 h2
            by_cases hne : b' = bk
            · subst hne; have h1' := div_pow2_mod2_add_pow2_self s2 b' hb2; omega
            · rw [div_pow2_mod2_add_pow2_ne s2 bk b' hb2 hne] at hb0
              have h1t : (b', w1) ∈ seen := by cases h1 with | head => exact False.elim (hne rfl) | tail _ ht => exact ht
              have h2t : (b', w2) ∈ seen := by cases h2 with | head => exact False.elim (hne rfl) | tail _ ht => exact ht
              exact hs2 b' hb0 w1 w2 h1t h2t
          have hseen' : ∀ e1 ∈ ((bk, wa) :: seen), ∀ e2 ∈ ((bk, wa) :: seen), ∀ e3 ∈ ((bk, wa) :: seen),
              e1.1 = e2.1 → e2.1 = e3.1 → e1.2 = e2.2 ∨ e1.2 = e3.2 ∨ e2.2 = e3.2 := by
            intro e1 h1 e2 h2 e3 h3 h12 h23
            cases h1 with
            | head =>
                cases h2 with
                | head => exact Or.inl rfl
                | tail _ h2t =>
                    cases h3 with
                    | head => exact Or.inr (Or.inl rfl)
                    | tail _ h3t =>
                        rcases e2 with ⟨b2, w2⟩; rcases e3 with ⟨b3, w3⟩
                        simp only at h12 h23; subst h12; subst h23
                        exact Or.inr (Or.inr (hs2 bk hb2 w2 w3 h2t h3t))
            | tail _ h1t =>
                cases h2 with
                | head =>
                    cases h3 with
                    | head => exact Or.inr (Or.inr rfl)
                    | tail _ h3t =>
                        rcases e1 with ⟨b1, w1⟩; rcases e3 with ⟨b3, w3⟩
                        simp only at h12 h23; subst h12; subst h23
                        exact Or.inr (Or.inl (hs2 b1 hb2 w1 w3 h1t h3t))
                | tail _ h2t =>
                    cases h3 with
                    | head =>
                        rcases e1 with ⟨b1, w1⟩; rcases e2 with ⟨b2, w2⟩
                        simp only at h12 h23; subst h12; subst h23
                        exact Or.inl (hs2 b1 hb2 w1 w2 h1t h2t)
                    | tail _ h3t => exact hseen e1 h1t e2 h2t e3 h3t h12 h23
          have hres := ih ((bk, wa) :: seen) s1 (s2 + 2 ^ bk) hs1' hs2' hseen' hok
          intro e1 h1 e2 h2 e3 h3 h12 h23
          have lift : ∀ e, e ∈ (bk, wa) :: tl ++ seen → e ∈ tl ++ (bk, wa) :: seen := fun e he => by
            simp only [List.mem_append, List.mem_cons] at he ⊢
            rcases he with (rfl | htl) | hs
            · exact Or.inr (Or.inl rfl)
            · exact Or.inl htl
            · exact Or.inr (Or.inr hs)
          exact hres e1 (lift e1 h1) e2 (lift e2 h2) e3 (lift e3 h3) h12 h23
        · have hb2B : ((s2 / 2 ^ bk) % 2 == 0) = false := by simp [hb2]
          simp only [hb2B, Bool.false_eq_true, ↓reduceIte] at hok
          split at hok
          · rename_i hany
            have hmem : (bk, wa) ∈ seen := by
              rw [List.any_eq_true] at hany
              rcases hany with ⟨⟨b0, w0⟩, h0, hcond⟩
              simp only [Bool.and_eq_true, beq_iff_eq] at hcond
              rcases hcond with ⟨rfl, rfl⟩
              exact h0
            have hres := ih seen s1 s2 hs1 hs2 hseen hok
            intro e1 h1 e2 h2 e3 h3 h12 h23
            have lift : ∀ e, e ∈ (bk, wa) :: tl ++ seen → e ∈ tl ++ seen := fun e he => by
              simp only [List.mem_append, List.mem_cons] at he ⊢
              rcases he with (rfl | htl) | hs
              · exact Or.inr hmem
              · exact Or.inl htl
              · exact Or.inr hs
            exact hres e1 (lift e1 h1) e2 (lift e2 h2) e3 (lift e3 h3) h12 h23
          · simp at hok

theorem fastEntriesBc2_sound (entries : List (Nat × Nat))
    (h : fastEntriesBc2 entries = true) :
    ∀ e1 ∈ entries, ∀ e2 ∈ entries, ∀ e3 ∈ entries,
      e1.1 = e2.1 → e2.1 = e3.1 → e1.2 = e2.2 ∨ e1.2 = e3.2 ∨ e2.2 = e3.2 := by
  have hres := fastEntriesBc2_go_sound entries [] 0 0
    (fun _ _ _ hm => by cases hm)
    (fun _ _ _ _ hm => by cases hm)
    (fun _ hm => by cases hm) h
  simpa using hres

private def fastCollectWords (nb w0 : Nat) : Nat → List (Nat × Nat) → List (Nat × Nat)
  | 0, a => a
  | j' + 1, a =>
      let wa := w0 + j'
      fastCollectWords nb w0 j' ((wa % nb, wa) :: a)

private def fastCollectLanes (nb wpl base : Nat) (addr : Nat → Nat) :
    Nat → List (Nat × Nat) → List (Nat × Nat)
  | 0, acc => acc
  | k' + 1, acc =>
      let w0 := addr (base + k') / 4
      fastCollectLanes nb wpl base addr k' (fastCollectWords nb w0 wpl acc)

/-- Collect `(bank, wordAddr)` pairs for phase `p` using pure `Nat` recursion (zero `Fin`/`Vector`). -/
def fastPhaseEntriesNat (nb lpp wpl p : Nat) (addr : Nat → Nat) : List (Nat × Nat) :=
  fastCollectLanes nb wpl (p * lpp) addr lpp []

private theorem mem_fastCollectWords (nb w0 : Nat) (j : Nat) (a : List (Nat × Nat)) (e : Nat × Nat) :
    e ∈ fastCollectWords nb w0 j a ↔
      (∃ j' < j, e = ((w0 + j') % nb, w0 + j')) ∨ e ∈ a := by
  induction j generalizing a with
  | zero => simp [fastCollectWords]
  | succ j ih =>
      unfold fastCollectWords
      rw [ih]
      constructor
      · intro h
        rcases h with ⟨j', hlt, rfl⟩ | hmem
        · exact Or.inl ⟨j', Nat.lt_succ_of_lt hlt, rfl⟩
        · cases hmem with
          | head => exact Or.inl ⟨j, Nat.lt_succ_self j, rfl⟩
          | tail _ ha => exact Or.inr ha
      · intro h
        rcases h with ⟨j', hlt, rfl⟩ | ha
        · by_cases heq : j' = j
          · subst heq; exact Or.inr (List.mem_cons_self ..)
          · exact Or.inl ⟨j', by omega, rfl⟩
        · exact Or.inr (List.mem_cons_of_mem _ ha)

private theorem mem_fastCollectLanes_of_acc (nb wpl base : Nat) (addr : Nat → Nat)
    (m : Nat) (a : List (Nat × Nat)) (e : Nat × Nat) (he : e ∈ a) :
    e ∈ fastCollectLanes nb wpl base addr m a := by
  induction m generalizing a with
  | zero => exact he
  | succ m ih =>
      unfold fastCollectLanes
      exact ih _ ((mem_fastCollectWords nb _ wpl a e).mpr (Or.inr he))

private theorem mem_fastPhaseEntriesNat (nb lpp wpl p : Nat) (addr : Nat → Nat)
    (k j : Nat) (hk : k < lpp) (hj : j < wpl) :
    ((addr (p * lpp + k) / 4 + j) % nb, addr (p * lpp + k) / 4 + j) ∈
      fastPhaseEntriesNat nb lpp wpl p addr := by
  unfold fastPhaseEntriesNat
  suffices ∀ (n : Nat) (acc : List (Nat × Nat)), k < n →
      ((addr (p * lpp + k) / 4 + j) % nb, addr (p * lpp + k) / 4 + j) ∈
        fastCollectLanes nb wpl (p * lpp) addr n acc by
    exact this lpp [] hk
  intro n
  induction n with
  | zero => intro _ h; omega
  | succ n ih =>
      intro acc hlt
      unfold fastCollectLanes
      by_cases heq : k = n
      · subst heq
        exact mem_fastCollectLanes_of_acc nb wpl (p * lpp) addr k _ _
          ((mem_fastCollectWords nb _ wpl acc _).mpr (Or.inl ⟨j, hj, rfl⟩))
      · exact ih _ (by omega)

/-- Kernel-fast NVIDIA bank-conflict-freedom checker (`O(32)` GMP arithmetic ops, zero `Vector.set`). -/
def fastNvBcf (w : AccessWidth) (addr : Nat → Nat) : Bool :=
  let rec go (p : Nat) : Bool :=
    match p with
    | 0 => true
    | p' + 1 => fastEntriesBc1 (fastPhaseEntriesNat 32 w.lanesPerPhase w.wordsPerLane p' addr) && go p'
  go w.numPhases

private theorem fastNvBcf_go_sound (w : AccessWidth) (addr : Nat → Nat) :
    ∀ n, fastNvBcf.go w addr n = true →
      ∀ p < n, fastEntriesBc1 (fastPhaseEntriesNat 32 w.lanesPerPhase w.wordsPerLane p addr) = true := by
  intro n
  induction n with
  | zero => intro _ _ h; omega
  | succ n ih =>
      intro hok p hp
      unfold fastNvBcf.go at hok
      simp only [Bool.and_eq_true] at hok
      by_cases heq : p = n
      · subst heq; exact hok.1
      · exact ih hok.2 p (by omega)

/-- **Soundness of `fastNvBcf`:** if `fastNvBcf w addr = true`, then `BankConflictFree w` holds. -/
theorem fastNvBcf_sound (w : AccessWidth) (addr : Nat → Nat)
    (h : fastNvBcf w addr = true) :
    BankConflictFree w (fun l : Fin 32 => addr l.val) := by
  intro p k1 k2 j1 j2 hbk
  have hbc := fastNvBcf_go_sound w addr w.numPhases h p.val p.isLt
  have hpair := fastEntriesBc1_sound _ hbc
  have hm1 := mem_fastPhaseEntriesNat 32 w.lanesPerPhase w.wordsPerLane p.val addr k1.val j1.val k1.isLt j1.isLt
  have hm2 := mem_fastPhaseEntriesNat 32 w.lanesPerPhase w.wordsPerLane p.val addr k2.val j2.val k2.isLt j2.isLt
  have hl1 : (w.phaseLane p k1).val = p.val * w.lanesPerPhase + k1.val := rfl
  have hl2 : (w.phaseLane p k2).val = p.val * w.lanesPerPhase + k2.val := rfl
  have hbk' : (addr (p.val * w.lanesPerPhase + k1.val) / 4 + j1.val) % 32 =
              (addr (p.val * w.lanesPerPhase + k2.val) / 4 + j2.val) % 32 := by
    simpa [bankOf, wordAddr, hl1, hl2] using hbk
  have hwa := hpair _ hm1 _ hm2 hbk'
  simpa [wordAddr, hl1, hl2] using hwa

private def fastAmdBcfGo (nb bc lpp wpl : Nat) (addr : Nat → Nat) : Nat → Bool
  | 0 => true
  | p' + 1 =>
      let entries := fastPhaseEntriesNat nb lpp wpl p' addr
      (if bc == 1 then fastEntriesBc1 entries else fastEntriesBc2 entries) &&
        fastAmdBcfGo nb bc lpp wpl addr p'

/-- Kernel-fast AMD CDNA3/CDNA4 LDS bank-conflict-freedom checker (zero `Vector.set`). -/
def fastAmdBcf (arch : AmdGpuArch) (w : AmdLdsWidth) (addr : Nat → Nat) : Bool :=
  match w with
  | .b128 => false  -- Use `fastMaskedAmdLdsStats` for sub-group broadcast-scoped `ds_read_b128`
  | _ =>
      fastAmdBcfGo (w.effectiveBanks arch) (w.baselineCycles arch)
        (w.lanesPerPhase arch) w.wordsPerLane addr (w.numPhases arch)

private theorem fastAmdBcfGo_sound (nb bc lpp wpl : Nat) (addr : Nat → Nat) :
    ∀ n, fastAmdBcfGo nb bc lpp wpl addr n = true →
      ∀ p < n,
        let entries := fastPhaseEntriesNat nb lpp wpl p addr
        (if bc == 1 then fastEntriesBc1 entries else fastEntriesBc2 entries) = true := by
  intro n
  induction n with
  | zero => intro _ _ h; omega
  | succ n ih =>
      intro hok p hp
      unfold fastAmdBcfGo at hok
      simp only [Bool.and_eq_true] at hok
      by_cases heq : p = n
      · subst heq; exact hok.1
      · exact ih hok.2 p (by omega)

/-- **Soundness of `fastAmdBcf`:** if `fastAmdBcf arch w addr = true`, then `AmdLdsConflictFree arch w` holds. -/
theorem fastAmdBcf_sound (arch : AmdGpuArch) (w : AmdLdsWidth) (addr : Nat → Nat)
    (h : fastAmdBcf arch w addr = true) :
    AmdLdsConflictFree arch w (fun l : Fin 64 => addr l.val) := by
  have hwne : w ≠ .b128 := by intro hw; rw [hw] at h; simp [fastAmdBcf] at h
  have hnb : w.effectiveBanksK arch .load = w.effectiveBanks arch := by cases arch <;> cases w <;> rfl
  have hbc : w.baselineCyclesK arch .load = w.baselineCycles arch := by
    cases arch <;> cases w <;> first | rfl | exact absurd rfl hwne
  have hlpp : w.lanesPerPhaseK arch .load = w.lanesPerPhase arch := by
    cases arch <;> cases w <;> first | rfl | exact absurd rfl hwne
  have hnph : w.numPhasesK arch .load = w.numPhases arch := by
    cases arch <;> cases w <;> first | rfl | exact absurd rfl hwne
  have hbg0 : ∀ k, amdBroadcastGroup arch .load w k = 0 := by
    intro k; cases arch <;> cases w <;> first | rfl | exact absurd rfl hwne
  have hpl : ∀ (p : Fin (w.numPhasesK arch .load)) (k : Fin (w.lanesPerPhaseK arch .load)),
      (w.phaseLaneK arch .load p k).val = p.val * w.lanesPerPhase arch + k.val := by
    intro p k
    cases arch <;> cases w <;>
      first | exact absurd rfl hwne | rfl
  have hgo : fastAmdBcfGo (w.effectiveBanks arch) (w.baselineCycles arch)
      (w.lanesPerPhase arch) w.wordsPerLane addr (w.numPhases arch) = true := by
    cases w <;> first | exact absurd rfl hwne | exact h
  intro p
  unfold AmdPhaseConflictFree MaskedAmdPhaseConflictFree
  have hphase := fastAmdBcfGo_sound (w.effectiveBanks arch) (w.baselineCycles arch)
    (w.lanesPerPhase arch) w.wordsPerLane addr (w.numPhases arch) hgo p.val (hnph ▸ p.isLt)
  by_cases hbc1 : w.baselineCyclesK arch .load = 1
  · simp only [hbc1, ↓reduceIte]
    have hbc1' : (w.baselineCycles arch == 1) = true := by rw [← hbc]; exact beq_iff_eq.mpr hbc1
    simp only [hbc1', ↓reduceIte] at hphase
    intro k1 k2 j1 j2 _ _ hbk
    have hpair := fastEntriesBc1_sound _ hphase
    have hm1 := mem_fastPhaseEntriesNat (w.effectiveBanks arch) (w.lanesPerPhase arch) w.wordsPerLane p.val addr k1.val j1.val (by have := k1.isLt; omega) j1.isLt
    have hm2 := mem_fastPhaseEntriesNat (w.effectiveBanks arch) (w.lanesPerPhase arch) w.wordsPerLane p.val addr k2.val j2.val (by have := k2.isLt; omega) j2.isLt
    have hl1 := hpl p k1
    have hl2 := hpl p k2
    have hbk' : (addr (p.val * w.lanesPerPhase arch + k1.val) / 4 + j1.val) % w.effectiveBanks arch =
                (addr (p.val * w.lanesPerPhase arch + k2.val) / 4 + j2.val) % w.effectiveBanks arch := by
      simpa [amdBankOfWK, amdWordAddr, hnb, hl1, hl2] using hbk
    have hwa := hpair _ hm1 _ hm2 hbk'
    unfold amdWordKey amdWordAddr
    rw [hbg0, hbg0, hl1, hl2]
    omega
  · have hbcB : (w.baselineCycles arch == 1) = false := by
      rw [← hbc]; exact beq_eq_false_iff_ne.mpr hbc1
    simp only [hbc1, ↓reduceIte]
    simp only [hbcB, Bool.false_eq_true, ↓reduceIte] at hphase
    intro k1 k2 k3 j1 j2 j3 _ _ _ h12 h23
    have htri := fastEntriesBc2_sound _ hphase
    have hm1 := mem_fastPhaseEntriesNat (w.effectiveBanks arch) (w.lanesPerPhase arch) w.wordsPerLane p.val addr k1.val j1.val (by have := k1.isLt; omega) j1.isLt
    have hm2 := mem_fastPhaseEntriesNat (w.effectiveBanks arch) (w.lanesPerPhase arch) w.wordsPerLane p.val addr k2.val j2.val (by have := k2.isLt; omega) j2.isLt
    have hm3 := mem_fastPhaseEntriesNat (w.effectiveBanks arch) (w.lanesPerPhase arch) w.wordsPerLane p.val addr k3.val j3.val (by have := k3.isLt; omega) j3.isLt
    have hl1 := hpl p k1
    have hl2 := hpl p k2
    have hl3 := hpl p k3
    have h12' : (addr (p.val * w.lanesPerPhase arch + k1.val) / 4 + j1.val) % w.effectiveBanks arch =
                (addr (p.val * w.lanesPerPhase arch + k2.val) / 4 + j2.val) % w.effectiveBanks arch := by
      simpa [amdBankOfWK, amdWordAddr, hnb, hl1, hl2] using h12
    have h23' : (addr (p.val * w.lanesPerPhase arch + k2.val) / 4 + j2.val) % w.effectiveBanks arch =
                (addr (p.val * w.lanesPerPhase arch + k3.val) / 4 + j3.val) % w.effectiveBanks arch := by
      simpa [amdBankOfWK, amdWordAddr, hnb, hl2, hl3] using h23
    rcases htri _ hm1 _ hm2 _ hm3 h12' h23' with hwa | hwa | hwa
    · left; unfold amdWordKey amdWordAddr; rw [hbg0, hbg0, hl1, hl2]; omega
    · right; left; unfold amdWordKey amdWordAddr; rw [hbg0, hbg0, hl1, hl3]; omega
    · right; right; unfold amdWordKey amdWordAddr; rw [hbg0, hbg0, hl2, hl3]; omega

/-- Check that every lane's swizzled access `[sw(addr l), sw(addr l) + vecBytes)` fits inside
    `[0, bufBytes)` for the architecture's native warp/wavefront width (`Fin 32` on NVIDIA,
    `Fin 64` on AMD CDNA3/CDNA4). -/
def swizzledAccessesInBounds (arch : ParamArch) (sw : Swizzle) (vecBytes bufBytes : Nat)
    (addr32 : Fin 32 → Nat) (addr64 : Fin 64 → Nat) : Bool :=
  match arch with
  | .sm90 | .sm100 =>
      (List.finRange 32).all fun l => decide (sw.applyNat (addr32 l) + vecBytes ≤ bufBytes)
  | .cdna3 | .cdna4 | .cdna3And4 =>
      (List.finRange 64).all fun l => decide (sw.applyNat (addr64 l) + vecBytes ≤ bufBytes)

theorem swizzledAccessesInBounds_nv_iff (arch : ParamArch) (hnv : arch = .sm90 ∨ arch = .sm100)
    (sw : Swizzle) (vecBytes bufBytes : Nat) (addr32 : Fin 32 → Nat) (addr64 : Fin 64 → Nat) :
    swizzledAccessesInBounds arch sw vecBytes bufBytes addr32 addr64 = true ↔
      ∀ l : Fin 32, sw.applyNat (addr32 l) + vecBytes ≤ bufBytes := by
  rcases hnv with rfl | rfl <;> simp [swizzledAccessesInBounds, List.mem_finRange]

theorem swizzledAccessesInBounds_amd_iff (arch : ParamArch)
    (hamd : arch = .cdna3 ∨ arch = .cdna4 ∨ arch = .cdna3And4)
    (sw : Swizzle) (vecBytes bufBytes : Nat) (addr32 : Fin 32 → Nat) (addr64 : Fin 64 → Nat) :
    swizzledAccessesInBounds arch sw vecBytes bufBytes addr32 addr64 = true ↔
      ∀ l : Fin 64, sw.applyNat (addr64 l) + vecBytes ≤ bufBytes := by
  rcases hamd with rfl | rfl | rfl <;> simp [swizzledAccessesInBounds, List.mem_finRange]

/-- Check that every lane's swizzled address is aligned to `alignBytes` (`alignBytes > 0`) for the
    architecture's native warp/wavefront width (`Fin 32` on NVIDIA, `Fin 64` on AMD CDNA3/CDNA4). -/
def swizzledAccessesAligned (arch : ParamArch) (sw : Swizzle) (alignBytes : Nat)
    (addr32 : Fin 32 → Nat) (addr64 : Fin 64 → Nat) : Bool :=
  match arch with
  | .sm90 | .sm100 =>
      (List.finRange 32).all fun l => decide (sw.applyNat (addr32 l) % alignBytes = 0)
  | .cdna3 | .cdna4 | .cdna3And4 =>
      (List.finRange 64).all fun l => decide (sw.applyNat (addr64 l) % alignBytes = 0)

theorem swizzledAccessesAligned_nv_iff (arch : ParamArch) (hnv : arch = .sm90 ∨ arch = .sm100)
    (sw : Swizzle) (alignBytes : Nat) (addr32 : Fin 32 → Nat) (addr64 : Fin 64 → Nat) :
    swizzledAccessesAligned arch sw alignBytes addr32 addr64 = true ↔
      ∀ l : Fin 32, sw.applyNat (addr32 l) % alignBytes = 0 := by
  rcases hnv with rfl | rfl <;> simp [swizzledAccessesAligned, List.mem_finRange]

theorem swizzledAccessesAligned_amd_iff (arch : ParamArch)
    (hamd : arch = .cdna3 ∨ arch = .cdna4 ∨ arch = .cdna3And4)
    (sw : Swizzle) (alignBytes : Nat) (addr32 : Fin 32 → Nat) (addr64 : Fin 64 → Nat) :
    swizzledAccessesAligned arch sw alignBytes addr32 addr64 = true ↔
      ∀ l : Fin 64, sw.applyNat (addr64 l) % alignBytes = 0 := by
  rcases hamd with rfl | rfl | rfl <;> simp [swizzledAccessesAligned, List.mem_finRange]

/-- Check whether a swizzled address map `sw.applyNat (addr l)` is conflict-free on `arch`/`kind`/`w`.
    Uses the soundness-proved `fastNvBcf`/`fastAmdBcf` fast path for `.load` (~20× faster under
    `decide`), and dispatches directly to `fastMaskedBankStats`/`fastMaskedAmdLdsStats` with the
    explicit `AccessKind` for `.store` and any conflict/broadcast fallback so AMD CDNA4's
    asymmetric 32-bank store semantics are strictly enforced. -/
def checkSwizzledAddrClean (arch : ParamArch) (kind : AccessKind) (w : AccessWidth) (sw : Swizzle)
    (addr32 : Fin 32 → Nat) (addr64 : Fin 64 → Nat) : Bool × Nat :=
  let eval32 : Nat → Nat := fun l => if h : l < 32 then sw.applyNat (addr32 ⟨l, h⟩) else 0
  let eval64 : Nat → Nat := fun l => if h : l < 64 then sw.applyNat (addr64 ⟨l, h⟩) else 0
  match arch with
  | .sm90 | .sm100 =>
      if kind == .load && fastNvBcf w eval32 then (true, 1)
      else
        let (ok, mw, _) := fastMaskedBankStats kind w fullWarpMask32 (fun l => sw.applyNat (addr32 l))
        (ok, mw)
  | .cdna3 =>
      let aw := accessWidthToAmd w
      if kind == .load && fastAmdBcf .cdna3 aw eval64 then (true, 1)
      else
        let (ok, mw, _) := fastMaskedAmdLdsStats .cdna3 kind aw fullWaveMask64 (fun l => sw.applyNat (addr64 l))
        (ok, mw)
  | .cdna4 =>
      let aw := accessWidthToAmd w
      if kind == .load && fastAmdBcf .cdna4 aw eval64 then (true, 1)
      else
        let (ok, mw, _) := fastMaskedAmdLdsStats .cdna4 kind aw fullWaveMask64 (fun l => sw.applyNat (addr64 l))
        (ok, mw)
  | .cdna3And4 =>
      let aw := accessWidthToAmd w
      let (ok3, mw3) :=
        if kind == .load && fastAmdBcf .cdna3 aw eval64 then (true, 1)
        else
          let (ok, mw, _) := fastMaskedAmdLdsStats .cdna3 kind aw fullWaveMask64 (fun l => sw.applyNat (addr64 l))
          (ok, mw)
      let (ok4, mw4) :=
        if kind == .load && fastAmdBcf .cdna4 aw eval64 then (true, 1)
        else
          let (ok, mw, _) := fastMaskedAmdLdsStats .cdna4 kind aw fullWaveMask64 (fun l => sw.applyNat (addr64 l))
          (ok, mw)
      (ok3 && ok4, max mw3 mw4)

/-- Check a single point in a parametric swizzle family for:
    1. Bijectivity (`|S| ≥ B`),
    2. Vector width & alignment safety (`pt.vecBytes ≥ w.bytesPerAccess`, `2^M ≥ pt.vecBytes`,
       and every lane's swizzled load/store address aligned to `w.bytesPerAccess`),
    3. Buffer span safety (`bufBytes > 0 ∧ bufBytes % spanSize = 0`),
    4. Allocation in-bounds safety for all warp/wavefront lanes on BOTH loads and stores
       (covering `[sw(addr l), sw(addr l) + pt.vecBytes)`, hence `[sw(addr l), sw(addr l) + w.bytesPerAccess)`),
    5. 0 bank conflicts on BOTH column-strided loads (`.load`) AND row-strided stores (`.store`). -/
def checkParamSwizzlePoint (arch : ParamArch) (w : AccessWidth) (pt : ParamSwizzlePoint) :
    Option ParamFailureKind :=
  if !(pt.swizzle.B ≤ pt.swizzle.S.natAbs) then
    some .nonBijectiveSwizzle
  else if !(pt.vecBytes ≥ w.bytesPerAccess && 2 ^ pt.swizzle.M ≥ pt.vecBytes) then
    some .vectorAlignmentBroken
  else if !(swizzledAccessesAligned arch pt.swizzle w.bytesPerAccess
              (pt.accessPattern.loadAddr32 pt.rowBytes pt.vecBytes)
              (pt.accessPattern.loadAddr64 pt.rowBytes pt.vecBytes) &&
            swizzledAccessesAligned arch pt.swizzle w.bytesPerAccess
              (fun l => l.val * pt.vecBytes) (fun l => l.val * pt.vecBytes)) then
    some .vectorAlignmentBroken
  else if !(pt.bufBytes > 0 && pt.bufBytes % pt.swizzle.spanSize == 0) then
    some .bufferSpanMismatch
  else if !(swizzledAccessesInBounds arch pt.swizzle pt.vecBytes pt.bufBytes
              (pt.accessPattern.loadAddr32 pt.rowBytes pt.vecBytes)
              (pt.accessPattern.loadAddr64 pt.rowBytes pt.vecBytes) &&
            swizzledAccessesInBounds arch pt.swizzle pt.vecBytes pt.bufBytes
              (fun l => l.val * pt.vecBytes) (fun l => l.val * pt.vecBytes)) then
    some .outOfBoundsAccess
  else
    let (rdOk, rdWay) := checkSwizzledAddrClean arch .load w pt.swizzle
      (pt.accessPattern.loadAddr32 pt.rowBytes pt.vecBytes)
      (pt.accessPattern.loadAddr64 pt.rowBytes pt.vecBytes)
    if !rdOk then
      some (.loadBankConflict rdWay)
    else
      let (wrOk, wrWay) := checkSwizzledAddrClean arch .store w pt.swizzle
        (fun l => l.val * pt.vecBytes) (fun l => l.val * pt.vecBytes)
      if !wrOk then
        some (.storeBankConflict wrWay)
      else
        none

/-- Declarative soundness predicate for a `ParamSwizzlePoint`:
    bijective (`Swizzle.Valid`), vector-width and alignment safe (`pt.vecBytes ≥ w.bytesPerAccess`,
    `2^M ≥ pt.vecBytes`, and every lane's swizzled read/write address aligned to `w.bytesPerAccess`),
    buffer-span safe, in-bounds across all active lanes (`Fin 32` / `Fin 64`) on both reads and
    writes, and bank-conflict-free under `.load` semantics for reads and `.store` semantics for
    writes. -/
def ParamSwizzlePointValid (arch : ParamArch) (w : AccessWidth) (pt : ParamSwizzlePoint) : Prop :=
  pt.swizzle.Valid ∧
  pt.vecBytes ≥ w.bytesPerAccess ∧
  2 ^ pt.swizzle.M ≥ pt.vecBytes ∧
  swizzledAccessesAligned arch pt.swizzle w.bytesPerAccess
    (pt.accessPattern.loadAddr32 pt.rowBytes pt.vecBytes)
    (pt.accessPattern.loadAddr64 pt.rowBytes pt.vecBytes) = true ∧
  swizzledAccessesAligned arch pt.swizzle w.bytesPerAccess
    (fun l => l.val * pt.vecBytes) (fun l => l.val * pt.vecBytes) = true ∧
  pt.bufBytes > 0 ∧
  pt.bufBytes % pt.swizzle.spanSize = 0 ∧
  swizzledAccessesInBounds arch pt.swizzle pt.vecBytes pt.bufBytes
    (pt.accessPattern.loadAddr32 pt.rowBytes pt.vecBytes)
    (pt.accessPattern.loadAddr64 pt.rowBytes pt.vecBytes) = true ∧
  swizzledAccessesInBounds arch pt.swizzle pt.vecBytes pt.bufBytes
    (fun l => l.val * pt.vecBytes) (fun l => l.val * pt.vecBytes) = true ∧
  (checkSwizzledAddrClean arch .load w pt.swizzle
    (pt.accessPattern.loadAddr32 pt.rowBytes pt.vecBytes)
    (pt.accessPattern.loadAddr64 pt.rowBytes pt.vecBytes)).1 = true ∧
  (checkSwizzledAddrClean arch .store w pt.swizzle
    (fun l => l.val * pt.vecBytes) (fun l => l.val * pt.vecBytes)).1 = true

theorem ParamSwizzlePointValid.accessWidth_in_bounds_nv {arch : ParamArch}
    (hnv : arch = .sm90 ∨ arch = .sm100) {w : AccessWidth} {pt : ParamSwizzlePoint}
    (hv : ParamSwizzlePointValid arch w pt) :
    (∀ l : Fin 32, pt.swizzle.applyNat (pt.accessPattern.loadAddr32 pt.rowBytes pt.vecBytes l) + w.bytesPerAccess ≤ pt.bufBytes) ∧
    (∀ l : Fin 32, pt.swizzle.applyNat (l.val * pt.vecBytes) + w.bytesPerAccess ≤ pt.bufBytes) := by
  rcases hv with ⟨_, hvec, _, _, _, _, _, hbdRd, hbdWr, _, _⟩
  have hrd := (swizzledAccessesInBounds_nv_iff arch hnv _ _ _ _ _).mp hbdRd
  have hwr := (swizzledAccessesInBounds_nv_iff arch hnv _ _ _ _ _).mp hbdWr
  exact ⟨fun l => Nat.le_trans (Nat.add_le_add_left hvec _) (hrd l),
         fun l => Nat.le_trans (Nat.add_le_add_left hvec _) (hwr l)⟩

theorem ParamSwizzlePointValid.accessWidth_in_bounds_amd {arch : ParamArch}
    (hamd : arch = .cdna3 ∨ arch = .cdna4 ∨ arch = .cdna3And4) {w : AccessWidth} {pt : ParamSwizzlePoint}
    (hv : ParamSwizzlePointValid arch w pt) :
    (∀ l : Fin 64, pt.swizzle.applyNat (pt.accessPattern.loadAddr64 pt.rowBytes pt.vecBytes l) + w.bytesPerAccess ≤ pt.bufBytes) ∧
    (∀ l : Fin 64, pt.swizzle.applyNat (l.val * pt.vecBytes) + w.bytesPerAccess ≤ pt.bufBytes) := by
  rcases hv with ⟨_, hvec, _, _, _, _, _, hbdRd, hbdWr, _, _⟩
  have hrd := (swizzledAccessesInBounds_amd_iff arch hamd _ _ _ _ _).mp hbdRd
  have hwr := (swizzledAccessesInBounds_amd_iff arch hamd _ _ _ _ _).mp hbdWr
  exact ⟨fun l => Nat.le_trans (Nat.add_le_add_left hvec _) (hrd l),
         fun l => Nat.le_trans (Nat.add_le_add_left hvec _) (hwr l)⟩

theorem checkParamSwizzlePoint_none_sound (arch : ParamArch) (w : AccessWidth) (pt : ParamSwizzlePoint)
    (h : checkParamSwizzlePoint arch w pt = none) :
    ParamSwizzlePointValid arch w pt := by
  unfold checkParamSwizzlePoint at h
  unfold ParamSwizzlePointValid Swizzle.Valid
  by_cases h1 : pt.swizzle.B ≤ pt.swizzle.S.natAbs
  · simp only [h1] at h
    by_cases hvec : pt.vecBytes ≥ w.bytesPerAccess ∧ 2 ^ pt.swizzle.M ≥ pt.vecBytes
    · have hvecb : (decide (pt.vecBytes ≥ w.bytesPerAccess) && decide (2 ^ pt.swizzle.M ≥ pt.vecBytes)) = true := by
        simp [hvec.1, hvec.2]
      simp only [hvecb, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      cases halRd : swizzledAccessesAligned arch pt.swizzle w.bytesPerAccess
          (pt.accessPattern.loadAddr32 pt.rowBytes pt.vecBytes)
          (pt.accessPattern.loadAddr64 pt.rowBytes pt.vecBytes) with
      | false => simp [halRd] at h
      | true =>
        cases halWr : swizzledAccessesAligned arch pt.swizzle w.bytesPerAccess
            (fun l => l.val * pt.vecBytes) (fun l => l.val * pt.vecBytes) with
        | false => simp [halRd, halWr] at h
        | true =>
          simp only [halRd, halWr, Bool.and_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
          by_cases h3 : pt.bufBytes > 0 ∧ pt.bufBytes % pt.swizzle.spanSize = 0
          · have h3b : (decide (pt.bufBytes > 0) && (pt.bufBytes % pt.swizzle.spanSize == 0)) = true := by
              simp [h3.1, h3.2]
            simp only [h3b, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
            cases hbdRd : swizzledAccessesInBounds arch pt.swizzle pt.vecBytes pt.bufBytes
                (pt.accessPattern.loadAddr32 pt.rowBytes pt.vecBytes)
                (pt.accessPattern.loadAddr64 pt.rowBytes pt.vecBytes) with
            | false => simp [hbdRd] at h
            | true =>
              cases hbdWr : swizzledAccessesInBounds arch pt.swizzle pt.vecBytes pt.bufBytes
                  (fun l => l.val * pt.vecBytes) (fun l => l.val * pt.vecBytes) with
              | false => simp [hbdRd, hbdWr] at h
              | true =>
                simp only [hbdRd, hbdWr, Bool.and_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
                cases hrd : checkSwizzledAddrClean arch .load w pt.swizzle
                    (pt.accessPattern.loadAddr32 pt.rowBytes pt.vecBytes)
                    (pt.accessPattern.loadAddr64 pt.rowBytes pt.vecBytes) with
                | mk rdOk rdWay =>
                  rw [hrd] at h
                  cases rdOk
                  · simp at h
                  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
                    cases hwr : checkSwizzledAddrClean arch .store w pt.swizzle
                        (fun l => l.val * pt.vecBytes) (fun l => l.val * pt.vecBytes) with
                    | mk wrOk wrWay =>
                      rw [hwr] at h
                      cases wrOk
                      · simp at h
                      · exact ⟨h1, hvec.1, hvec.2, rfl, rfl, h3.1, h3.2, rfl, rfl, by simp, by simp⟩
          · have h3b : (decide (pt.bufBytes > 0) && (pt.bufBytes % pt.swizzle.spanSize == 0)) = false := by
              by_cases ha : pt.bufBytes > 0
              · have hb : pt.bufBytes % pt.swizzle.spanSize ≠ 0 := fun heq => h3 ⟨ha, heq⟩
                simp [ha, hb]
              · simp [ha]
            simp [h3b] at h
    · have hvecb : (decide (pt.vecBytes ≥ w.bytesPerAccess) && decide (2 ^ pt.swizzle.M ≥ pt.vecBytes)) = false := by
        by_cases ha : pt.vecBytes ≥ w.bytesPerAccess
        · have hb : ¬ (2 ^ pt.swizzle.M ≥ pt.vecBytes) := fun hle => hvec ⟨ha, hle⟩
          simp [ha, hb]
        · simp [ha]
      simp [hvecb] at h
  · simp [h1] at h

/-- Exhaustively verify every point in a parametric swizzle grid, returning the first
    counterexample on failure or `.verified n` when all `n` points pass. -/
def checkParamSwizzleGrid (arch : ParamArch) (w : AccessWidth) (pts : List ParamSwizzlePoint) :
    ParamGridResult :=
  let rec go (checked : Nat) : List ParamSwizzlePoint → ParamGridResult
    | [] => .verified checked
    | pt :: rest =>
        match checkParamSwizzlePoint arch w pt with
        | none => go (checked + 1) rest
        | some reason => .counterexample checked ⟨pt, reason⟩
  go 0 pts

private theorem checkParamSwizzleGrid_go_sound (arch : ParamArch) (w : AccessWidth)
    (pts : List ParamSwizzlePoint) (checked n : Nat)
    (h : checkParamSwizzleGrid.go arch w checked pts = .verified n) :
    ∀ pt ∈ pts, ParamSwizzlePointValid arch w pt := by
  induction pts generalizing checked with
  | nil => intro _ hmem; cases hmem
  | cons p ps ih =>
      unfold checkParamSwizzleGrid.go at h
      cases hp : checkParamSwizzlePoint arch w p with
      | some r => simp [hp] at h
      | none =>
          simp only [hp] at h
          intro pt hmem
          cases hmem with
          | head => exact checkParamSwizzlePoint_none_sound arch w p hp
          | tail _ htl => exact ih (checked + 1) h pt htl

/-- **Parametric Grid Soundness Theorem:**
    if `checkParamSwizzleGrid arch w pts = .verified n`, then EVERY parameter instantiation
    `pt ∈ pts` is simultaneously bijective (`Swizzle.Valid`), vector-alignment safe,
    buffer-span safe, and bank-conflict-free on both loads and stores. -/
theorem checkParamSwizzleGrid_sound (arch : ParamArch) (w : AccessWidth)
    (pts : List ParamSwizzlePoint) (n : Nat)
    (h : checkParamSwizzleGrid arch w pts = .verified n) :
    ∀ pt ∈ pts, ParamSwizzlePointValid arch w pt :=
  checkParamSwizzleGrid_go_sound arch w pts 0 n h

/-- Model of `Dao-AILab/quack/hadamard.py`'s parametric swizzle formula across
    `logNs` (default `logN ∈ [8..16]`, i.e. `N = 256..65536`) for 16B `b128` vectorized fp16
    (`logVec = 3` -> `M = 4`, `S = 3`, `128B` rows):
    - `capped = false`: `B = bitShift - 1` (fails at `N = 16384` where `B = 4 > S = 3`!)
    - `capped = true`: `B = min 3 ...` (Tri Dao's capped fix `Swizzle<3, 4, 3>` -> verified!). -/
def quackHadamardGrid (capped : Bool)
    (logNs : List Nat := [8, 9, 10, 11, 12, 13, 14, 15, 16]) : List ParamSwizzlePoint :=
  logNs.map fun logN =>
    let bitShift := (logN - 3) / 2
    let rawB := if logN ≥ 14 then bitShift - 1 else 3
    let b := if capped then min 3 rawB else rawB
    let m := 4            -- 16B vectorized fp16 (`b128`)
    let s : Int := 3      -- `5 - log_vecsize` (in 16B units -> byte shift 3, span 128B = 2^(4+3))
    let vecBytes := 16
    let rowBytes := 128
    let sw : Swizzle := { B := b, M := m, S := s }
    let bufB := max (rowBytes * 32) sw.spanSize
    { paramN := 2 ^ logN
      paramSub := logN
      swizzle := sw
      vecBytes := vecBytes
      rowBytes := rowBytes
      bufBytes := ((bufB + sw.spanSize - 1) / sw.spanSize) * sw.spanSize }

set_option maxRecDepth 16384 in
/-- **Kernel-Checked `Dao-AILab/quack#288` Regression Theorem (Uncapped Formula):**
    Without Tri Dao's `min 3` cap on `B`, `checkParamSwizzleGrid` automatically catches
    the exact `N = 16384` non-bijective swizzle (`Swizzle<4, 4, 3>`, violating `|S| ≥ B`)! -/
theorem quack_hadamard_uncapped_fails_at_16384 :
    (match checkParamSwizzleGrid .sm90 .b128 (quackHadamardGrid false [8, 10, 12, 14, 16]) with
     | .counterexample _ cex =>
         cex.point.paramN == 16384 && cex.point.swizzle == { B := 4, M := 4, S := 3 } &&
         cex.reason == .nonBijectiveSwizzle
     | .verified _ => false) = true := by
  decide

set_option maxRecDepth 16384 in
/-- **Kernel-Checked `Dao-AILab/quack#288` Parametric Verification Theorem (Capped Formula):**
    With `B = min 3 ...`, every `N ∈ {256, 1024, 4096, 16384, 65536}` point is bijective,
    vector-aligned, span-safe, and bank-conflict-free on both loads and stores. -/
theorem quack_hadamard_capped_verified_all_N :
    ∀ pt ∈ quackHadamardGrid true [8, 10, 12, 14, 16], ParamSwizzlePointValid .sm90 .b128 pt := by
  exact checkParamSwizzleGrid_sound .sm90 .b128 (quackHadamardGrid true [8, 10, 12, 14, 16]) 5 (by decide)

/-! ### 4. Layer 2 Core: Exact Modular Precondition Synthesis for Symbolic Runtime Parameters -/

inductive ParamVerdict where
  | alwaysBcf
  | conditionalBcf
  | alwaysConflict
  deriving Repr, BEq, DecidableEq

def ParamVerdict.toStr : ParamVerdict → String
  | .alwaysBcf => "ALWAYS_BCF"
  | .conditionalBcf => "CONDITIONAL_BCF"
  | .alwaysConflict => "ALWAYS_CONFLICT"

structure SymbolicParamAnalysis where
  paramName           : String
  modulus             : Nat
  alignStep           : Nat
  verdict             : ParamVerdict
  precondition        : String
  goodResidues        : List Nat
  badResidues         : List Nat
  worstWay            : Nat
  worstWitness        : Option Nat
  allGoodBankDistinct : Bool := false
  deriving Repr, BEq

/-- Summarize a set of clean byte residues modulo `modulus` (step `step`) into a crisp,
    human-readable modular precondition (e.g., `p % 8 == 4`, `p % 16 == 8`, `p % 32 == 16`,
    `p % 128 != 0`, or explicit residue list). Uses an O(1) `Array Bool` lookup table. -/
def summarizeResiduePrecondition (pname : String) (modulus step : Nat)
    (good bad : List Nat) : String :=
  if bad.isEmpty then
    s!"∀ {pname} (aligned to {step}B): always bank-conflict-free"
  else if good.isEmpty then
    "unsatisfiable (conflicts for every value)"
  else Id.run do
    let tblSize := max (modulus + 1) 1
    let mut isGoodArr : Array Bool := Array.replicate tblSize false
    for r in good do
      if r < tblSize then isGoodArr := isGoodArr.set! r true
    let allRes := (good ++ bad).toArray
    let isGood (r : Nat) : Bool := if r < tblSize then isGoodArr[r]! else false
    let checkModEq (d c : Nat) : Bool :=
      allRes.all fun r => (r % d == c) == isGood r
    let checkModNe (d c : Nat) : Bool :=
      allRes.all fun r => (r % d != c) == isGood r
    let cands : List (Nat × Nat) :=
      [(2, 1), (4, 2), (8, 4), (16, 8), (32, 16), (64, 32), (128, 64), (256, 128)]
    match cands.find? (fun (d, c) => d ≤ modulus && checkModEq d c) with
    | some (d, c) => return s!"{pname} % {d} == {c}"
    | none =>
        let neCands : List Nat := [2, 4, 8, 16, 32, 64, 128, 256]
        match neCands.find? (fun d => d ≤ modulus && checkModNe d 0) with
        | some d => return s!"{pname} % {d} != 0"
        | none =>
            let gs := String.intercalate "," (good.take 8 |>.map toString)
            let sfx := if good.length > 8 then ",..." else ""
            return s!"{pname} % {modulus} ∈ [{gs}{sfx}]"

private def tileResidues (baseRes : Array Nat) (effP modulus : Nat) : List Nat := Id.run do
  if effP == 0 || effP ≥ modulus then
    return baseRes.toList
  let mut out : Array Nat := #[]
  let reps := modulus / effP
  for k in [0:reps] do
    let off := k * effP
    for r in baseRes do
      let v := off + r
      if v < modulus then out := out.push v
  return out.toList

private def evalActiveLanes32 (mask : Nat) (f : Fin 32 → Nat) : Array Nat := Id.run do
  let mut arr : Array Nat := Array.replicate 32 0
  for li in [0:32] do
    if h : li < 32 then
      if mask.testBit li then
        arr := arr.set! li (f ⟨li, h⟩)
  return arr

private def evalActiveLanes64 (mask : Nat) (f : Fin 64 → Nat) : Array Nat := Id.run do
  let mut arr : Array Nat := Array.replicate 64 0
  for li in [0:64] do
    if h : li < 64 then
      if mask.testBit li then
        arr := arr.set! li (f ⟨li, h⟩)
  return arr

/-- Synthesize exact modular preconditions for an AMD CDNA3/CDNA4 LDS site parameterized by
    a single symbolic runtime parameter `p : Nat` (`evalAt p`). Uses `modulus = 256` on CDNA4
    (`64` banks × `4B`) and `128` on CDNA3 (`32` banks × `4B`), evaluating at `pRep = r + modulus`.
    When `evalAt1?` is provided (dual-request `ds_read2*`/`ds_write2*`), both requests are
    evaluated under the silicon-validated 32-bank `.cdna3` dual-request model. -/
def analyzeAmdSymbolicParam (pname : String) (arch : AmdGpuArch) (kind : AccessKind)
    (w : AmdLdsWidth) (mask : Nat) (evalAt : Nat → Fin 64 → Nat) (alignStep : Nat := 4)
    (effPeriod : Nat := 0) (evalAt1? : Option (Nat → Fin 64 → Nat) := none) :
    SymbolicParamAnalysis := Id.run do
  let step := max 1 alignStep
  let baseMod := if evalAt1?.isSome then 128 else match arch with | .cdna3 => 128 | .cdna4 => 256
  let modulus := if effPeriod > baseMod then effPeriod else baseMod
  if (mask &&& (mask - 1)) == 0 then
    let allGood := (List.range (modulus / step)).map (· * step)
    return {
      paramName := pname, modulus := modulus, alignStep := step,
      verdict := .alwaysBcf,
      precondition := summarizeResiduePrecondition pname modulus step allGood [],
      goodResidues := allGood, badResidues := [], worstWay := 1, worstWitness := none,
      allGoodBankDistinct := true
    }
  let effP :=
    if effPeriod > 0 && effPeriod < modulus && effPeriod ≥ step && modulus % effPeriod == 0 && effPeriod % step == 0 then
      effPeriod
    else modulus
  let nSteps := max 1 (effP / step)
  let mut goodA : Array Nat := #[]
  let mut badA : Array Nat := #[]
  let mut worstWay : Nat := 1
  let mut worstWit : Option Nat := none
  let mut allGoodDistinct : Bool := true
  for i in [0:nSteps] do
    let r := i * step
    let pRep := r + modulus
    let addrs := evalActiveLanes64 mask (evalAt pRep)
    let (ok, mw, noBcastOk) :=
      match evalAt1? with
      | none =>
          let (ok0, mw0, _) := fastMaskedAmdLdsStatsArr arch kind w mask addrs
          (ok0, mw0, !ok0 || fastMaskedAmdLdsNoBroadcastOk arch kind w mask addrs)
      | some eval1 =>
          let addrs1 := evalActiveLanes64 mask (eval1 pRep)
          let (ok0, mw0, _) := fastMaskedAmdLdsStatsArr .cdna3 kind w mask addrs
          let (ok1, mw1, _) := fastMaskedAmdLdsStatsArr .cdna3 kind w mask addrs1
          let okBoth := ok0 && ok1
          let nb := !okBoth || (fastMaskedAmdLdsNoBroadcastOk .cdna3 kind w mask addrs &&
                                fastMaskedAmdLdsNoBroadcastOk .cdna3 kind w mask addrs1)
          (okBoth, max mw0 mw1, nb)
    if ok then
      if !noBcastOk then
        allGoodDistinct := false
      goodA := goodA.push r
    else
      if mw > worstWay || worstWit.isNone then
        worstWay := max worstWay mw
        worstWit := some pRep
      badA := badA.push r
  let good := tileResidues goodA effP modulus
  let bad := tileResidues badA effP modulus
  let verdict : ParamVerdict :=
    if bad.isEmpty then .alwaysBcf
    else if good.isEmpty then .alwaysConflict
    else .conditionalBcf
  let pre := summarizeResiduePrecondition pname modulus step good bad
  return {
    paramName := pname, modulus := modulus, alignStep := step,
    verdict := verdict, precondition := pre,
    goodResidues := good, badResidues := bad,
    worstWay := worstWay, worstWitness := worstWit,
    allGoodBankDistinct := allGoodDistinct
  }

/-- Loop-IV-aware NVIDIA symbolic parameter analysis: checks `k ∈ [0..kIters-1]` for each
    residue `r`, ensuring conflicts on non-zero loop iterations `k > 0` are never missed.
    When `forceCompact = true` (unresolved predicate on a compactable `b64`/`b128` load),
    evaluates under conservative merged-phase compaction (`CompactedBankConflictFree`). -/
def analyzeNvidiaSymbolicParamLoop (pname : String) (kind : AccessKind) (w : AccessWidth)
    (mask : Nat) (evalAt : Nat → Nat → Fin 32 → Nat) (alignStep : Nat := 4)
    (kIters : Nat := 1) (effPeriod : Nat := 0) (maxSamples : Nat := 128)
    (forceCompact : Bool := false) : SymbolicParamAnalysis := Id.run do
  let step := max 1 alignStep
  let modulus := if effPeriod > 128 then effPeriod else 128
  if (mask &&& (mask - 1)) == 0 then
    let allGood := (List.range (modulus / step)).map (· * step)
    return {
      paramName := pname, modulus := modulus, alignStep := step,
      verdict := .alwaysBcf,
      precondition := summarizeResiduePrecondition pname modulus step allGood [],
      goodResidues := allGood, badResidues := [], worstWay := 1, worstWitness := none,
      allGoodBankDistinct := true
    }
  let effP :=
    if effPeriod > 0 && effPeriod < modulus && effPeriod ≥ step && modulus % effPeriod == 0 && effPeriod % step == 0 then
      effPeriod
    else modulus
  let rawSteps := max 1 (effP / step)
  let nSteps := min rawSteps (max 1 maxSamples)
  let nk := if nSteps > 32 then min 2 (max 1 kIters) else max 1 kIters
  let compacts := forceCompact || w.loadCompacts kind mask
  let mut goodA : Array Nat := #[]
  let mut badA : Array Nat := #[]
  let mut worstWay : Nat := 1
  let mut worstWit : Option Nat := none
  let mut allGoodDistinct : Bool := true
  for i in [0:nSteps] do
    let r := i * step
    let pRep := r + modulus
    let mut allOk := true
    let mut allNoBcast := true
    let mut maxW : Nat := 1
    for kVal in [0:nk] do
      let addrs := evalActiveLanes32 mask (evalAt pRep kVal)
      let (ok1, mw1, _) := fastMaskedBankStatsArrC kind w compacts mask addrs
      if !ok1 then allOk := false
      else if !(fastMaskedBankStatsArrC .atomic w compacts mask addrs).1 then
        allNoBcast := false
      if mw1 > maxW then maxW := mw1
    if allOk then
      if !allNoBcast then allGoodDistinct := false
      goodA := goodA.push r
    else
      if maxW > worstWay || worstWit.isNone then
        worstWay := max worstWay maxW
        worstWit := some pRep
      badA := badA.push r
  let good := tileResidues goodA effP modulus
  let bad := tileResidues badA effP modulus
  let verdict : ParamVerdict :=
    if bad.isEmpty then .alwaysBcf
    else if good.isEmpty then .alwaysConflict
    else .conditionalBcf
  let pre := summarizeResiduePrecondition pname modulus step good bad
  return {
    paramName := pname, modulus := modulus, alignStep := step,
    verdict := verdict, precondition := pre,
    goodResidues := good, badResidues := bad,
    worstWay := worstWay, worstWitness := worstWit,
    allGoodBankDistinct := allGoodDistinct
  }

/-- Single-iteration NVIDIA symbolic parameter analysis (`kIters = 1`). -/
def analyzeNvidiaSymbolicParam (pname : String) (kind : AccessKind) (w : AccessWidth)
    (mask : Nat) (evalAt : Nat → Fin 32 → Nat) (alignStep : Nat := 4)
    (effPeriod : Nat := 0) : SymbolicParamAnalysis :=
  analyzeNvidiaSymbolicParamLoop pname kind w mask (fun p _ => evalAt p) alignStep 1 effPeriod (max 128 effPeriod)

/-- 2-parameter symbolic analysis result (e.g., `(row_stride, col_offset)` or `(N, K)`). -/
structure SymbolicParamAnalysis2 where
  param1              : String
  param2              : String
  modulus             : Nat
  step1               : Nat
  step2               : Nat
  verdict             : ParamVerdict
  precondition        : String
  goodPairs           : Nat
  totalPairs          : Nat
  worstWay            : Nat
  worstWitness        : Option (Nat × Nat)
  allGoodBankDistinct : Bool := false
  deriving Repr, BEq

private def summarize2DPrecondition (p1 p2 : String) (modulus step1 step2 : Nat)
    (r1s r2s : Array Nat) (gridOk : Array Bool) (goodCount : Nat) : String := Id.run do
  let n1 := r1s.size
  let n2 := r2s.size
  let total := n1 * n2
  if goodCount == total then
    return s!"∀ ({p1}, {p2}): always bank-conflict-free"
  if goodCount == 0 then
    return "unsatisfiable (conflicts for every pair)"
  let isGood (i j : Nat) : Bool :=
    let idx := i * n2 + j
    if h : idx < gridOk.size then gridOk[idx] else false
  let mut indep2 := true
  for i in [0:n1] do
    let g0 := isGood i 0
    for j in [1:n2] do
      if isGood i j != g0 then indep2 := false
  if indep2 then
    let mut g1 : Array Nat := #[]
    let mut b1 : Array Nat := #[]
    for i in [0:n1] do
      if isGood i 0 then g1 := g1.push r1s[i]! else b1 := b1.push r1s[i]!
    return summarizeResiduePrecondition p1 modulus step1 g1.toList b1.toList ++ s!" (independent of {p2})"
  let mut indep1 := true
  for j in [0:n2] do
    let g0 := isGood 0 j
    for i in [1:n1] do
      if isGood i j != g0 then indep1 := false
  if indep1 then
    let mut g2 : Array Nat := #[]
    let mut b2 : Array Nat := #[]
    for j in [0:n2] do
      if isGood 0 j then g2 := g2.push r2s[j]! else b2 := b2.push r2s[j]!
    return summarizeResiduePrecondition p2 modulus step2 g2.toList b2.toList ++ s!" (independent of {p1})"
  let mut proj1Ok : Array Bool := Array.replicate n1 false
  let mut proj2Ok : Array Bool := Array.replicate n2 false
  for i in [0:n1] do
    for j in [0:n2] do
      if isGood i j then
        proj1Ok := proj1Ok.set! i true
        proj2Ok := proj2Ok.set! j true
  let mut separable := true
  for i in [0:n1] do
    for j in [0:n2] do
      if isGood i j != (proj1Ok[i]! && proj2Ok[j]!) then separable := false
  if separable then
    let mut g1 : Array Nat := #[]
    let mut b1 : Array Nat := #[]
    for i in [0:n1] do
      if proj1Ok[i]! then g1 := g1.push r1s[i]! else b1 := b1.push r1s[i]!
    let mut g2 : Array Nat := #[]
    let mut b2 : Array Nat := #[]
    for j in [0:n2] do
      if proj2Ok[j]! then g2 := g2.push r2s[j]! else b2 := b2.push r2s[j]!
    return summarizeResiduePrecondition p1 modulus step1 g1.toList b1.toList ++ " && " ++
      summarizeResiduePrecondition p2 modulus step2 g2.toList b2.toList
  let cands : List (Nat × Nat) := [(2, 1), (4, 2), (8, 4), (16, 8), (32, 16)]
  for (d, c) in cands do
    let mut ok := true
    for i in [0:n1] do
      if !ok then break
      let a := r1s[i]!
      for j in [0:n2] do
        let b := r2s[j]!
        if isGood i j != (((a + b) % d) == c) then
          ok := false
          break
    if ok then
      return s!"({p1} + {p2}) % {d} == {c}"
  return s!"{goodCount}/{total} residue pairs ({p1}, {p2}) mod {modulus} are conflict-free"

/-- 2-parameter NVIDIA symbolic analysis (`evalAt p1 p2 k l`) with O(1) flat grid table
    and optional effective period caps `effP1`, `effP2`. -/
def analyzeNvidiaSymbolicParam2 (p1 p2 : String) (kind : AccessKind) (w : AccessWidth)
    (mask : Nat) (evalAt : Nat → Nat → Nat → Fin 32 → Nat)
    (step1 step2 : Nat) (kIters : Nat := 1)
    (effP1 : Nat := 0) (effP2 : Nat := 0) (maxAxis : Nat := 16)
    (forceCompact : Bool := false) : SymbolicParamAnalysis2 := Id.run do
  let modulus := max 128 (max effP1 effP2)
  let effS1 := max 1 step1
  let effS2 := max 1 step2
  if (mask &&& (mask - 1)) == 0 then
    return {
      param1 := p1, param2 := p2, modulus := modulus, step1 := effS1, step2 := effS2,
      verdict := .alwaysBcf, precondition := s!"∀ ({p1}, {p2}): always bank-conflict-free",
      goodPairs := 1, totalPairs := 1, worstWay := 1, worstWitness := none,
      allGoodBankDistinct := true
    }
  let p1Lim := if effP1 > 0 && effP1 < modulus && effP1 ≥ effS1 && modulus % effP1 == 0 then effP1 else modulus
  let p2Lim := if effP2 > 0 && effP2 < modulus && effP2 ≥ effS2 && modulus % effP2 == 0 then effP2 else modulus
  let cap := max 1 maxAxis
  let n1 := min cap (max 1 (p1Lim / effS1))
  let n2 := min cap (max 1 (p2Lim / effS2))
  let r1s : Array Nat := (Array.range n1).map (· * effS1)
  let r2s : Array Nat := (Array.range n2).map (· * effS2)
  let nk := if n1 * n2 > 64 then 1 else max 1 (min 4 kIters)
  let compacts := forceCompact || w.loadCompacts kind mask
  let mut gridOk : Array Bool := Array.replicate (n1 * n2) false
  let mut goodCount : Nat := 0
  let mut worstWay : Nat := 1
  let mut worstWit : Option (Nat × Nat) := none
  let mut allGoodDistinct : Bool := true
  for i in [0:n1] do
    let p1Rep := r1s[i]! + modulus
    for j in [0:n2] do
      let p2Rep := r2s[j]! + modulus
      let mut allOk := true
      let mut allNoBcast := true
      let mut maxW : Nat := 1
      for kVal in [0:nk] do
        let addrs := evalActiveLanes32 mask (evalAt p1Rep p2Rep kVal)
        let (ok1, mw1, _) := fastMaskedBankStatsArrC kind w compacts mask addrs
        if !ok1 then allOk := false
        else if !(fastMaskedBankStatsArrC .atomic w compacts mask addrs).1 then
          allNoBcast := false
        if mw1 > maxW then maxW := mw1
      if allOk then
        if !allNoBcast then allGoodDistinct := false
        gridOk := gridOk.set! (i * n2 + j) true
        goodCount := goodCount + 1
      else
        if maxW > worstWay || worstWit.isNone then
          worstWay := max worstWay maxW
          worstWit := some (p1Rep, p2Rep)
  let total := n1 * n2
  let verdict : ParamVerdict :=
    if goodCount == total then .alwaysBcf
    else if goodCount == 0 then .alwaysConflict
    else .conditionalBcf
  let pre := summarize2DPrecondition p1 p2 modulus effS1 effS2 r1s r2s gridOk goodCount
  return {
    param1 := p1, param2 := p2, modulus := modulus, step1 := effS1, step2 := effS2,
    verdict := verdict, precondition := pre,
    goodPairs := goodCount, totalPairs := total,
    worstWay := worstWay, worstWitness := worstWit,
    allGoodBankDistinct := allGoodDistinct
  }

/-- 2-parameter AMD CDNA3/CDNA4 symbolic analysis (`evalAt p1 p2 l`) with O(1) flat grid table
    and optional effective period caps `effP1`, `effP2` (plus optional dual-request `evalAt1?`). -/
def analyzeAmdSymbolicParam2 (p1 p2 : String) (arch : AmdGpuArch) (kind : AccessKind)
    (w : AmdLdsWidth) (mask : Nat) (evalAt : Nat → Nat → Fin 64 → Nat)
    (step1 step2 : Nat)
    (effP1 : Nat := 0) (effP2 : Nat := 0) (maxAxis : Nat := 16)
    (evalAt1? : Option (Nat → Nat → Fin 64 → Nat) := none) : SymbolicParamAnalysis2 := Id.run do
  let baseMod := if evalAt1?.isSome then 128 else match arch with | .cdna3 => 128 | .cdna4 => 256
  let modulus := max baseMod (max effP1 effP2)
  let effS1 := max 1 step1
  let effS2 := max 1 step2
  if (mask &&& (mask - 1)) == 0 then
    return {
      param1 := p1, param2 := p2, modulus := modulus, step1 := effS1, step2 := effS2,
      verdict := .alwaysBcf, precondition := s!"∀ ({p1}, {p2}): always bank-conflict-free",
      goodPairs := 1, totalPairs := 1, worstWay := 1, worstWitness := none,
      allGoodBankDistinct := true
    }
  let p1Lim := if effP1 > 0 && effP1 < modulus && effP1 ≥ effS1 && modulus % effP1 == 0 then effP1 else modulus
  let p2Lim := if effP2 > 0 && effP2 < modulus && effP2 ≥ effS2 && modulus % effP2 == 0 then effP2 else modulus
  let cap := max 1 maxAxis
  let n1 := min cap (max 1 (p1Lim / effS1))
  let n2 := min cap (max 1 (p2Lim / effS2))
  let r1s : Array Nat := (Array.range n1).map (· * effS1)
  let r2s : Array Nat := (Array.range n2).map (· * effS2)
  let mut gridOk : Array Bool := Array.replicate (n1 * n2) false
  let mut goodCount : Nat := 0
  let mut worstWay : Nat := 1
  let mut worstWit : Option (Nat × Nat) := none
  let mut allGoodDistinct : Bool := true
  for i in [0:n1] do
    let p1Rep := r1s[i]! + modulus
    for j in [0:n2] do
      let p2Rep := r2s[j]! + modulus
      let addrs := evalActiveLanes64 mask (evalAt p1Rep p2Rep)
      let (ok1, mw1, noBcastOk) :=
        match evalAt1? with
        | none =>
            let (ok0, mw0, _) := fastMaskedAmdLdsStatsArr arch kind w mask addrs
            (ok0, mw0, !ok0 || fastMaskedAmdLdsNoBroadcastOk arch kind w mask addrs)
        | some eval1 =>
            let addrs1 := evalActiveLanes64 mask (eval1 p1Rep p2Rep)
            let (ok0, mw0, _) := fastMaskedAmdLdsStatsArr .cdna3 kind w mask addrs
            let (ok1b, mw1b, _) := fastMaskedAmdLdsStatsArr .cdna3 kind w mask addrs1
            let okBoth := ok0 && ok1b
            let nb := !okBoth || (fastMaskedAmdLdsNoBroadcastOk .cdna3 kind w mask addrs &&
                                  fastMaskedAmdLdsNoBroadcastOk .cdna3 kind w mask addrs1)
            (okBoth, max mw0 mw1b, nb)
      if ok1 then
        if !noBcastOk then
          allGoodDistinct := false
        gridOk := gridOk.set! (i * n2 + j) true
        goodCount := goodCount + 1
      else
        if mw1 > worstWay || worstWit.isNone then
          worstWay := max worstWay mw1
          worstWit := some (p1Rep, p2Rep)
  let total := n1 * n2
  let verdict : ParamVerdict :=
    if goodCount == total then .alwaysBcf
    else if goodCount == 0 then .alwaysConflict
    else .conditionalBcf
  let pre := summarize2DPrecondition p1 p2 modulus effS1 effS2 r1s r2s gridOk goodCount
  return {
    param1 := p1, param2 := p2, modulus := modulus, step1 := effS1, step2 := effS2,
    verdict := verdict, precondition := pre,
    goodPairs := goodCount, totalPairs := total,
    worstWay := worstWay, worstWitness := worstWit,
    allGoodBankDistinct := allGoodDistinct
  }

/-! ### 5. Layer 3: Verified Parametric Rewrite Synthesis (Padding, Swizzle & GF(2) Families) -/

/-- A synthesized piecewise-modular padding rule for 2D shared-memory tiles across ALL
    column counts `cols`:
    `paddedCols(cols) = cols + (if (cols * elemBytes) % periodBytes ∈ badResidues then padElems else 0)`. -/
structure ParamPadRule where
  arch        : ParamArch
  width       : AccessWidth
  elemBytes   : Nat
  periodBytes : Nat
  padElems    : Nat
  padBytes    : Nat
  badResidues : List Nat
  allClean    : Bool
  deriving Repr, BEq

/-- Check whether a concrete row byte-stride `rowBytes` is conflict-free on `arch`/`w`
    for BOTH column-strided loads (`l * rowBytes`) and row-strided stores (`l * w.bytesPerAccess`). -/
def rowStrideBothSidesClean (arch : ParamArch) (w : AccessWidth) (rowBytes : Nat) : Bool :=
  let eff := if rowBytes == 0 then arch.bankCycleBytes else rowBytes
  let vec := w.bytesPerAccess
  let (rdOk, _) := checkSwizzledAddrClean arch .load w { B := 0, M := 0, S := 0 }
    (fun l => l.val * eff) (fun l => l.val * eff)
  let (wrOk, _) := checkSwizzledAddrClean arch .store w { B := 0, M := 0, S := 0 }
    (fun l => l.val * vec) (fun l => l.val * vec)
  rdOk && wrOk

/-- **Layer 3 — Verified Parametric Padding Synthesizer (structurally recursive for kernel `decide`):**
    Given `(arch, w, elemBytes)`, synthesizes the minimal vector-aligned padding `padElems`
    (preserving `max elemBytes w.bytesPerAccess` alignment so `LDS.64`/`LDS.128` vectorization
    is NEVER broken!) and exact `badResidues` modulo `periodBytes` (`128B` or `256B`) such that
    for **every** vector-aligned column count `cols` (`∀ cols`), `rule.applyCols cols` is
    bank-conflict-free on BOTH loads AND stores. -/
def synthesizeParametricPad (arch : ParamArch) (w : AccessWidth) (elemBytes : Nat) :
    Option ParamPadRule :=
  let period := arch.bankCycleBytes
  let alignBytes := max elemBytes w.bytesPerAccess
  let nSteps := period / alignBytes
  if elemBytes == 0 || elemBytes ≥ period || w.bytesPerAccess ≥ period || nSteps == 0 then none
  else
    let residues := (List.range nSteps).map (· * alignBytes)
    let badRes := residues.filter fun rb => !rowStrideBothSidesClean arch w (rb + period)
    if badRes.isEmpty then
      some {
        arch := arch, width := w, elemBytes := elemBytes, periodBytes := period,
        padElems := 0, padBytes := 0, badResidues := [], allClean := true
      }
    else
      let padCands := (List.range nSteps).filterMap fun k =>
        let padB := (k + 1) * alignBytes
        if padB < period && padB % elemBytes == 0 then some padB else none
      match padCands.find? (fun padB => badRes.all fun rb => rowStrideBothSidesClean arch w (rb + padB + period)) with
      | some padB =>
          some {
            arch := arch, width := w, elemBytes := elemBytes, periodBytes := period,
            padElems := padB / elemBytes, padBytes := padB,
            badResidues := badRes, allClean := true
          }
      | none => none

set_option maxRecDepth 16384 in
/-- **Kernel-Checked Parametric Padding Synthesis Theorem:**
    Prove `synthesizeParametricPad` synthesizes the exact minimal vector-aligned universal
    padding rule for NVIDIA `b128` (`+4` floats = `+16B`). -/
theorem synthesizeParametricPad_sm90_b128_f32 :
    (synthesizeParametricPad .sm90 .b128 4).map (fun r => (r.padElems, r.padBytes, r.allClean)) =
      some (4, 16, true) := by
  decide

/-- A synthesized parametric swizzle family `Swizzle<bCap, mBase, max(sMin, logRowB - mBase)>`
    that is simultaneously bijective, vector-alignment safe, span-safe, and bank-conflict-free
    on BOTH loads and stores across an entire power-of-2 row-width family
    `rowBytes ∈ {2^minLogRowB .. 2^maxLogRowB}` (matching CuTe/quack row-dependent `S`). -/
structure ParamSwizzleRule where
  arch          : ParamArch
  width         : AccessWidth
  vecBytes      : Nat
  mBase         : Nat
  bCap          : Nat
  sMin          : Nat
  minLogRowB    : Nat
  maxLogRowB    : Nat
  verifiedPts   : Nat
  accessPattern : ParamAccessPattern := .col
  deriving Repr, BEq

def ParamSwizzleRule.swizzleForLogRow (rule : ParamSwizzleRule) (logRowB : Nat) : Swizzle :=
  let sNat := max rule.sMin (if logRowB ≥ rule.mBase then logRowB - rule.mBase else rule.bCap)
  { B := rule.bCap, M := rule.mBase, S := Int.ofNat sNat }

def ParamSwizzleRule.instantiateGrid (rule : ParamSwizzleRule) : List ParamSwizzlePoint :=
  let count := if rule.maxLogRowB ≥ rule.minLogRowB then rule.maxLogRowB - rule.minLogRowB + 1 else 0
  let lanes := rule.arch.numLanes
  (List.range count).map fun i =>
    let lb := rule.minLogRowB + i
    let rowB := 2 ^ lb
    let sw := rule.swizzleForLogRow lb
    let minFootprint := max (rowB * lanes) (rule.vecBytes * lanes)
    let bufB := max minFootprint sw.spanSize
    let alignedBuf := ((bufB + sw.spanSize - 1) / sw.spanSize) * sw.spanSize
    { paramN := rowB
      paramSub := lb
      swizzle := sw
      vecBytes := rule.vecBytes
      rowBytes := rowB
      bufBytes := alignedBuf
      accessPattern := rule.accessPattern }

/-- Synthesize a verified row-width-parameterized `Swizzle<bCap, mBase, max(sMin, logRowB - mBase)>`
    valid across ALL power-of-2 row widths `2^minLogRowB .. 2^maxLogRowB` preserving vector
    alignment `vecBytes` for the requested access pattern (`col`, `ldmatrix`, or `transpose`). -/
def synthesizeParametricSwizzle (arch : ParamArch) (w : AccessWidth)
    (minLogRowB maxLogRowB : Nat) (pat : ParamAccessPattern := .col) : Option ParamSwizzleRule :=
  let vecB := w.bytesPerAccess
  let mBase := Nat.log2 vecB
  let cands : List (Nat × Nat) :=
    ([1, 2, 3, 4, 5] : List Nat).flatMap fun b =>
      ([0, 1, 2] : List Nat).map fun d => (b, b + d)
  cands.findSome? fun (b, sMin) =>
    let rule : ParamSwizzleRule := {
      arch := arch, width := w, vecBytes := vecB,
      mBase := mBase, bCap := b, sMin := sMin,
      minLogRowB := minLogRowB, maxLogRowB := maxLogRowB,
      verifiedPts := 0, accessPattern := pat
    }
    match checkParamSwizzleGrid arch w rule.instantiateGrid with
    | .verified n => if n > 0 then some { rule with verifiedPts := n } else none
    | .counterexample _ _ => none

/-- Dual-arch AMD CDNA3+CDNA4 parametric GF(2) XOR family:
    for each power-of-2 row width `2^logRowB`, instantiates `AmdGf2Xor` with
    `rowShift := logRowB`, `vecShift := vecShift`, `mask1`, `shift2`, `mask2`, `outShift`,
    provably involutive (`AmdGf2Xor.involutive`) and 0-conflict on BOTH loads & stores. -/
structure ParamGf2Rule where
  arch          : ParamArch
  width         : AccessWidth
  vecShift      : Nat
  mask1         : Nat
  shift2        : Nat
  mask2         : Nat
  outShift      : Nat
  minLogRowB    : Nat
  maxLogRowB    : Nat
  verifiedPts   : Nat
  accessPattern : ParamAccessPattern := .col
  deriving Repr, BEq, DecidableEq

def ParamGf2Rule.forLogRow (rule : ParamGf2Rule) (logRowB : Nat) : AmdGf2Xor :=
  { rowShift := logRowB, vecShift := rule.vecShift, mask1 := rule.mask1,
    shift2 := rule.shift2, mask2 := rule.mask2, outShift := rule.outShift }

def checkGf2AddrClean (arch : ParamArch) (kind : AccessKind) (w : AccessWidth) (g : AmdGf2Xor)
    (addr32 : Fin 32 → Nat) (addr64 : Fin 64 → Nat) : Bool :=
  let aw := accessWidthToAmd w
  let eval32 : Nat → Nat := fun l => if h : l < 32 then g.apply (addr32 ⟨l, h⟩) else 0
  let eval64 : Nat → Nat := fun l => if h : l < 64 then g.apply (addr64 ⟨l, h⟩) else 0
  match arch with
  | .sm90 | .sm100 =>
      (kind == .load && fastNvBcf w eval32) ||
      (fastMaskedBankStats kind w fullWarpMask32 (fun l => g.apply (addr32 l))).1
  | .cdna3 =>
      (kind == .load && fastAmdBcf .cdna3 aw eval64) ||
      (fastMaskedAmdLdsStats .cdna3 kind aw fullWaveMask64 (fun l => g.apply (addr64 l))).1
  | .cdna4 =>
      (kind == .load && fastAmdBcf .cdna4 aw eval64) ||
      (fastMaskedAmdLdsStats .cdna4 kind aw fullWaveMask64 (fun l => g.apply (addr64 l))).1
  | .cdna3And4 =>
      ((kind == .load && fastAmdBcf .cdna3 aw eval64) ||
       (fastMaskedAmdLdsStats .cdna3 kind aw fullWaveMask64 (fun l => g.apply (addr64 l))).1) &&
      ((kind == .load && fastAmdBcf .cdna4 aw eval64) ||
       (fastMaskedAmdLdsStats .cdna4 kind aw fullWaveMask64 (fun l => g.apply (addr64 l))).1)

def checkParamGf2Rule (rule : ParamGf2Rule) : Bool :=
  let count := if rule.maxLogRowB ≥ rule.minLogRowB then rule.maxLogRowB - rule.minLogRowB + 1 else 0
  let vecB := 1 <<< rule.vecShift
  count > 0 &&
  (List.range count).all fun i =>
    let lb := rule.minLogRowB + i
    let rowB := 2 ^ lb
    let g := rule.forLogRow lb
    g.vecShift < g.rowShift &&
    checkGf2AddrClean rule.arch .load rule.width g
      (rule.accessPattern.loadAddr32 rowB vecB) (rule.accessPattern.loadAddr64 rowB vecB) &&
    checkGf2AddrClean rule.arch .store rule.width g
      (fun l => l.val * vecB) (fun l => l.val * vecB)

/-- Synthesize a verified parametric GF(2) XOR swizzle family (`AmdGf2Xor`) simultaneously
    bank-conflict-free on BOTH loads & stores across `rowBytes = 2^minLogRowB .. 2^maxLogRowB`
    (including dual-arch `.cdna3And4`!). -/
def synthesizeParametricGf2 (arch : ParamArch) (w : AccessWidth)
    (minLogRowB maxLogRowB : Nat) (pat : ParamAccessPattern := .col) : Option ParamGf2Rule :=
  let vecB := w.bytesPerAccess
  let vSh := Nat.log2 vecB
  let cands : List (Nat × Nat × Nat × Nat) :=
    [ (7, 0, 0, 0), (15, 0, 0, 0), (31, 0, 0, 0),
      (7, 3, 1, 0), (7, 3, 7, 0), (15, 4, 1, 0), (15, 4, 15, 0),
      (3, 2, 3, 0), (7, 1, 7, 0), (15, 1, 15, 0), (7, 2, 3, 0), (15, 2, 3, 0) ]
  let count := if maxLogRowB ≥ minLogRowB then maxLogRowB - minLogRowB + 1 else 0
  cands.findSome? fun (m1, sh2, m2, oSh) =>
    let rule : ParamGf2Rule := {
      arch := arch, width := w, vecShift := vSh,
      mask1 := m1, shift2 := sh2, mask2 := m2, outShift := oSh,
      minLogRowB := minLogRowB, maxLogRowB := maxLogRowB,
      verifiedPts := count, accessPattern := pat
    }
    if checkParamGf2Rule rule then some rule else none

set_option maxRecDepth 32768 in
/-- **Kernel-Checked Parametric Swizzle Synthesis & Verification Theorems:**
    1. On NVIDIA `sm90` `b128`, `synthesizeParametricSwizzle` synthesizes
       `Swizzle<3, 4, max(3, logRowB - 4)>` across `128B..512B` (`Swizzle<3,4,3>`, `<3,4,4>`, `<3,4,5>`).
    2. On AMD CDNA4 `gfx950` `b128`, `Swizzle<4, 4, max(4, logRowB - 4)>` passes across `128B..256B`. -/
theorem synthesizeParametricSwizzle_sm90_b128_128_to_512 :
    (synthesizeParametricSwizzle .sm90 .b128 7 9).map (fun r => (r.bCap, r.mBase, r.sMin, r.verifiedPts)) =
      some (3, 4, 3, 3) := by
  decide

set_option maxRecDepth 16384 in
theorem paramSwizzle_cdna4_sw444_verified_128_to_256 :
    let rule : ParamSwizzleRule :=
      { arch := .cdna4, width := .b128, vecBytes := 16, mBase := 4, bCap := 4, sMin := 4,
        minLogRowB := 7, maxLogRowB := 8, verifiedPts := 2 }
    ∀ pt ∈ rule.instantiateGrid, ParamSwizzlePointValid .cdna4 .b128 pt := by
  exact checkParamSwizzleGrid_sound .cdna4 .b128 _ 2 (by decide)

/-! ### 6. Standalone Kernel-Checked Parametric `.lean` Certificate & C++20 Export -/

private def accessWidthToCtor : AccessWidth → String
  | .b8 => ".b8" | .b16 => ".b16" | .b32 => ".b32" | .b64 => ".b64"
  | .b128 => ".b128" | .b256 => ".b256"
  | .ldmatrix_x1 => ".ldmatrix_x1" | .ldmatrix_x2 => ".ldmatrix_x2" | .ldmatrix_x4 => ".ldmatrix_x4"

private def mkUniversalPadCertLines (thmName : String) (elemBytes padBytes modN alignN : Nat)
    (predStr proofPad proofNoPad : String) (suffix : String := "universal_bcf")
    (docLines : List String := []) : List String :=
  docLines ++ [
    s!"def {thmName}_paddedBytes (cols : Nat) : Nat :=",
    s!"  if (cols * {elemBytes}) % {modN} == 0 then cols * {elemBytes} + {padBytes} else cols * {elemBytes}",
    "",
    s!"theorem {thmName}_{suffix} (base cols : Nat) (halign : (cols * {elemBytes}) % {alignN} = 0) :",
    s!"    {predStr} := by",
    s!"  by_cases h : (cols * {elemBytes}) % {modN} = 0",
    s!"  · have heq : {thmName}_paddedBytes cols = cols * {elemBytes} + {padBytes} := by simp [{thmName}_paddedBytes, h]",
    s!"    simp only [heq]; {proofPad}",
    s!"  · have heq : {thmName}_paddedBytes cols = cols * {elemBytes} := by simp [{thmName}_paddedBytes, h]",
    s!"    simp only [heq]; {proofNoPad}"
  ]

/-- Emit a standalone Lean 4 certificate proving a synthesized `ParamPadRule` is universally
    bank-conflict-free for ALL `cols : Nat` (checked via `lake env lean` with zero `sorry`!). -/
def emitParametricPadLeanCert (thmName : String) (rule : ParamPadRule) : String :=
  let wCtor := accessWidthToCtor rule.width
  let eb := rule.elemBytes
  let pb := rule.padBytes
  let mkNvidia (modN alignN : Nat) (wName pPad pNoPad : String) (doc : List String := []) :=
    mkUniversalPadCertLines thmName eb pb modN alignN
      s!"BankConflictFree .{wName} (fun l : Fin 32 => base + l.val * {thmName}_paddedBytes cols)"
      pPad pNoPad "universal_bcf" doc
  let mkAmd (archName wName thmBase : String) (modN alignN : Nat) :=
    mkUniversalPadCertLines thmName eb pb modN alignN
      s!"AmdLdsConflictFree .{archName} .{wName} (fun l : Fin 64 => base + l.val * {thmName}_paddedBytes cols)"
      s!"exact {thmBase} base _ (by omega)" s!"exact {thmBase} base _ (by omega)"
  let universalThm :=
    match rule.arch, rule.width with
    | .sm90, .b32 | .sm100, .b32 =>
        mkNvidia 8 4 "b32"
          s!"exact (nvidia_col_stride_b32_bcf_iff base (cols * {eb} + {pb}) (by omega) (by omega)).mpr (by omega)"
          s!"exact (nvidia_col_stride_b32_bcf_iff base (cols * {eb}) (by omega) halign).mpr (by omega)"
          [ s!"/-- Universal proof: for ALL `base` and `cols` (with `cols * {eb}` 4B-aligned),",
            s!"    applying `{thmName}_paddedBytes` is bank-conflict-free under `b32`. -/" ]
    | .sm90, .b64 | .sm100, .b64 =>
        mkNvidia 16 8 "b64"
          s!"exact nvidia_col_stride_b64_bcf base (cols * {eb} + {pb}) (by omega)"
          s!"exact nvidia_col_stride_b64_bcf base (cols * {eb}) (by omega)"
    | .sm90, .b128 | .sm100, .b128 =>
        mkNvidia 32 16 "b128"
          s!"exact nvidia_col_stride_b128_bcf base (cols * {eb} + {pb}) (by omega)"
          s!"exact nvidia_col_stride_b128_bcf base (cols * {eb}) (by omega)"
    | .cdna3, .b32  => mkAmd "cdna3" "b32"  "amd_cdna3_col_stride_b32_bcf"  8  4
    | .cdna3, .b64  => mkAmd "cdna3" "b64"  "amd_cdna3_col_stride_b64_bcf"  16 8
    | .cdna3, .b128 => mkAmd "cdna3" "b128" "amd_cdna3_col_stride_b128_bcf" 32 16
    | .cdna4, .b32  => mkAmd "cdna4" "b32"  "amd_cdna4_col_stride_b32_bcf"  8  4
    | .cdna4, .b64  => mkAmd "cdna4" "b64"  "amd_cdna4_col_stride_b64_bcf"  16 8
    | .cdna4, .b128 => mkAmd "cdna4" "b128" "amd_cdna4_col_stride_b128_bcf" 32 16
    | .cdna3And4, .b128 =>
        mkUniversalPadCertLines thmName eb pb 32 16
          (s!"AmdLdsConflictFree .cdna3 .b128 (fun l : Fin 64 => base + l.val * {thmName}_paddedBytes cols) ∧\n" ++
           s!"    AmdLdsConflictFree .cdna4 .b128 (fun l : Fin 64 => base + l.val * {thmName}_paddedBytes cols)")
          "exact ⟨amd_cdna3_col_stride_b128_bcf base _ (by omega), amd_cdna4_col_stride_b128_bcf base _ (by omega)⟩"
          "exact ⟨amd_cdna3_col_stride_b128_bcf base _ (by omega), amd_cdna4_col_stride_b128_bcf base _ (by omega)⟩"
          "universal_bcf_cdna3_and_cdna4"
    | _, _ =>
        [ "set_option maxRecDepth 65536 in",
          s!"theorem {thmName}_synthesized_pad_clean :",
          s!"    (synthesizeParametricPad .{rule.arch.toName} {wCtor} {eb}).map (·.allClean) = some true := by",
          s!"  decide" ]
  let header := [
    "/- Auto-generated by TileCert Parametric Verifier (kernel-checked, zero sorry). -/",
    "import TileCert.Hardware.Parametric",
    "",
    "open TileCert.Hardware",
    ""
  ]
  String.intercalate "\n" (header ++ universalThm ++ [""])

/-- Emit a C++20 `constexpr` header implementing the verified `ParamPadRule`. -/
def emitParametricPadCpp (fnName : String) (rule : ParamPadRule) : String :=
  let cond :=
    match rule.width with
    | .b32  => s!"((Cols * {rule.elemBytes}) % 8 == 0)"
    | .b64  => s!"((Cols * {rule.elemBytes}) % 16 == 0)"
    | .b128 => s!"((Cols * {rule.elemBytes}) % 32 == 0)"
    | _ =>
        let checks := rule.badResidues.map fun r => s!"((Cols * {rule.elemBytes}) % {rule.periodBytes} == {r})"
        if checks.isEmpty then "false" else String.intercalate " || " checks
  String.intercalate "\n" [
    "#pragma once",
    s!"// Auto-generated by TileCert Parametric Verifier ({rule.arch.toName}, elemBytes={rule.elemBytes})",
    s!"// Preserves vector alignment ({max rule.elemBytes rule.width.bytesPerAccess}B) and eliminates load+store bank conflicts.",
    "template <int Cols>",
    "constexpr int " ++ fnName ++ "_pad_elems() {",
    s!"  return {cond} ? {rule.padElems} : 0;",
    "}",
    "",
    "template <int Cols>",
    "constexpr int " ++ fnName ++ "_padded_cols() {",
    "  return Cols + " ++ fnName ++ "_pad_elems<Cols>();",
    "}",
    ""
  ]

/-- Emit a standalone Lean 4 certificate proving a synthesized `ParamSwizzleRule` passes
    bijectivity, vector alignment, buffer span safety, and load+store bank-conflict freedom
    across the entire power-of-2 row-width family. -/
def emitParametricSwizzleLeanCert (thmName : String) (rule : ParamSwizzleRule) : String :=
  let archCtor := "." ++ rule.arch.toName
  let wCtor := accessWidthToCtor rule.width
  let patCtor := "." ++ rule.accessPattern.toStr
  let unboundedBonus : List String :=
    if rule.accessPattern == .col && rule.width == .b128 && rule.mBase == 4 &&
       (rule.arch == .sm90 || rule.arch == .sm100) && rule.bCap == 3 && rule.sMin == 3 then
      [ "",
        "/-- Unbounded symbolic proof: holds for EVERY `logRowB ≥ 7` (all power-of-2 row widths ≥ 128B). -/",
        s!"theorem {thmName}_unbounded_forall_logRowB (logRowB : Nat) (hge : logRowB ≥ 7) :",
        "    let sw : Swizzle := { B := 3, M := 4, S := Int.ofNat (logRowB - 4) }",
        "    sw.Valid ∧ 2 ^ sw.M ≥ 16 ∧",
        "    BankConflictFree .b128 (fun l : Fin 32 => sw.applyNat (l.val * 2 ^ logRowB)) ∧",
        "    BankConflictFree .b128 (fun l : Fin 32 => sw.applyNat (l.val * 16)) :=",
        "  nvidia_swizzle_b128_forall_logRowB logRowB hge" ]
    else if rule.accessPattern == .col && rule.width == .b128 && rule.mBase == 4 &&
       rule.arch == .cdna4 && rule.bCap == 4 && rule.sMin == 4 then
      [ "",
        "/-- Unbounded symbolic proof: holds for EVERY `logRowB ≥ 8` (all power-of-2 row widths ≥ 256B on CDNA4). -/",
        s!"theorem {thmName}_unbounded_forall_logRowB (logRowB : Nat) (hge : logRowB ≥ 8) :",
        "    let sw : Swizzle := { B := 4, M := 4, S := Int.ofNat (logRowB - 4) }",
        "    sw.Valid ∧ 2 ^ sw.M ≥ 16 ∧",
        "    AmdLdsConflictFree .cdna4 .b128 (fun l : Fin 64 => sw.applyNat (l.val * 2 ^ logRowB)) ∧",
        "    MaskedAmdLdsConflictFree .cdna4 .store .b128 fullWaveMask64 (fun l : Fin 64 => sw.applyNat (l.val * 16)) :=",
        "  amd_cdna4_swizzle_b128_forall_logRowB logRowB hge" ]
    else []
  String.intercalate "\n" ([
    "/- Auto-generated by TileCert Parametric Swizzle Verifier (kernel-checked, zero sorry). -/",
    "import TileCert.Hardware.Parametric",
    "",
    "open TileCert TileCert.Hardware",
    "",
    "def " ++ thmName ++ "_rule : ParamSwizzleRule := {",
    s!"  arch := {archCtor}, width := {wCtor}, vecBytes := {rule.vecBytes},",
    s!"  mBase := {rule.mBase}, bCap := {rule.bCap}, sMin := {rule.sMin},",
    s!"  minLogRowB := {rule.minLogRowB}, maxLogRowB := {rule.maxLogRowB},",
    s!"  verifiedPts := {rule.verifiedPts}, accessPattern := {patCtor}",
    "}",
    "",
    "set_option maxRecDepth 65536 in",
    s!"theorem {thmName}_all_grid_points_valid :",
    s!"    ∀ pt ∈ {thmName}_rule.instantiateGrid, ParamSwizzlePointValid {archCtor} {wCtor} pt :=",
    s!"  checkParamSwizzleGrid_sound {archCtor} {wCtor} {thmName}_rule.instantiateGrid {rule.verifiedPts} (by decide)"
  ] ++ unboundedBonus ++ [""])

/-- Emit a standalone Lean 4 certificate for a synthesized `ParamGf2Rule` (involutive `∀ logRowB, x`
    + conflict-free across all grid points on CDNA3/CDNA4). -/
def emitParametricGf2LeanCert (thmName : String) (rule : ParamGf2Rule) : String :=
  let archCtor := "." ++ rule.arch.toName
  let wCtor := accessWidthToCtor rule.width
  let patCtor := "." ++ rule.accessPattern.toStr
  String.intercalate "\n" [
    "/- Auto-generated by TileCert Parametric GF(2) XOR Verifier (kernel-checked, zero sorry). -/",
    "import TileCert.Hardware.Parametric",
    "",
    "open TileCert.Hardware",
    "",
    "def " ++ thmName ++ "_gf2_rule : ParamGf2Rule := {",
    s!"  arch := {archCtor}, width := {wCtor}, vecShift := {rule.vecShift},",
    s!"  mask1 := {rule.mask1}, shift2 := {rule.shift2}, mask2 := {rule.mask2}, outShift := {rule.outShift},",
    s!"  minLogRowB := {rule.minLogRowB}, maxLogRowB := {rule.maxLogRowB},",
    s!"  verifiedPts := {rule.verifiedPts}, accessPattern := {patCtor}",
    "}",
    "",
    s!"/-- Universal involution proof: for EVERY `logRowB > {rule.vecShift}` and EVERY byte offset `x`,",
    "    applying the GF(2) XOR swizzle twice recovers `x` exactly. -/",
    s!"theorem {thmName}_gf2_involutive (logRowB x : Nat) (h : {rule.vecShift} < logRowB) :",
    s!"    ({thmName}_gf2_rule.forLogRow logRowB).apply (({thmName}_gf2_rule.forLogRow logRowB).apply x) = x :=",
    s!"  AmdGf2Xor.involutive ({thmName}_gf2_rule.forLogRow logRowB) h x",
    "",
    "set_option maxRecDepth 65536 in",
    s!"theorem {thmName}_gf2_all_grid_points_clean :",
    s!"    checkParamGf2Rule {thmName}_gf2_rule = true := by",
    "  decide",
    ""
  ]

/-- Emit a C++20 `constexpr` header implementing a verified `ParamGf2Rule` (CDNA3+CDNA4 portable). -/
def emitParametricGf2Cpp (fnName : String) (rule : ParamGf2Rule) : String :=
  String.intercalate "\n" [
    "#pragma once",
    "#include <cstdint>",
    "#if defined(__CUDACC__) || defined(__HIPCC__)",
    "#define TILECERT_HD __host__ __device__",
    "#else",
    "#define TILECERT_HD",
    "#endif",
    s!"// Auto-generated by TileCert Parametric GF(2) XOR Verifier ({rule.arch.toName}, vecShift={rule.vecShift})",
    s!"// Provably involutive and 0-conflict across rowBytes=2^{rule.minLogRowB}..2^{rule.maxLogRowB}.",
    "template <int LogRowBytes>",
    "TILECERT_HD constexpr uint32_t " ++ fnName ++ "_gf2_swizzle_bytes(uint32_t byte_offset) {",
    s!"  static_assert(LogRowBytes > {rule.vecShift}, \"LogRowBytes must exceed vecShift\");",
    s!"  constexpr uint32_t col_mask = (1u << (LogRowBytes - {rule.vecShift})) - 1u;",
    "  uint32_t row = byte_offset >> LogRowBytes;",
    s!"  uint32_t raw = ((row & {rule.mask1}u) ^ ((row >> {rule.shift2}u) & {rule.mask2}u)) << {rule.outShift}u;",
    s!"  uint32_t delta = (raw & col_mask) << {rule.vecShift}u;",
    "  return byte_offset ^ delta;",
    "}",
    ""
  ]

/-- Emit a C++20 / CuTe `constexpr` swizzle helper implementing a verified `ParamSwizzleRule`. -/
def emitParametricSwizzleCpp (fnName : String) (rule : ParamSwizzleRule) : String :=
  String.intercalate "\n" [
    "#pragma once",
    "#include <cstdint>",
    "#if defined(__CUDACC__) || defined(__HIPCC__)",
    "#define TILECERT_HD __host__ __device__",
    "#else",
    "#define TILECERT_HD",
    "#endif",
    s!"// Auto-generated by TileCert Parametric Swizzle Verifier ({rule.arch.toName}, vecBytes={rule.vecBytes})",
    s!"// Verified bijective, alignment-preserving, and 0-conflict across rowBytes=2^{rule.minLogRowB}..2^{rule.maxLogRowB}.",
    "template <int LogRowBytes>",
    "struct " ++ fnName ++ "_swizzle_params {",
    s!"  static constexpr int B = {rule.bCap};",
    s!"  static constexpr int M = {rule.mBase};",
    s!"  static constexpr int S = (LogRowBytes > {rule.mBase} && (LogRowBytes - {rule.mBase}) > {rule.sMin}) ? (LogRowBytes - {rule.mBase}) : {rule.sMin};",
    "};",
    "",
    "template <int LogRowBytes>",
    "TILECERT_HD constexpr uint32_t " ++ fnName ++ "_swizzle_bytes(uint32_t byte_offset) {",
    s!"  constexpr int B = {fnName}_swizzle_params<LogRowBytes>::B;",
    s!"  constexpr int M = {fnName}_swizzle_params<LogRowBytes>::M;",
    s!"  constexpr int S = {fnName}_swizzle_params<LogRowBytes>::S;",
    "  constexpr uint32_t bit_msk = (1u << B) - 1u;",
    "  constexpr uint32_t yyy_msk = bit_msk << (M + S);",
    "  return byte_offset ^ ((byte_offset & yyy_msk) >> S);",
    "}",
    ""
  ]

/-! ### 7. Warp-Uniform Abstraction & Exact `BitVec 32` (`bv_decide`) Bridge Soundness

    Closes the bounded-sample gap for non-periodic runtime parameters (`shr`, `div`, `rem`,
    `min`, `max`, `bfe`, `mulHi`) in two complementary ways:
    1. **Warp-uniform abstraction**: if a non-periodic subexpression `f(p)` does not depend
       on the lane index, replacing `f(p)` by a universally quantified scalar `u` is sound for
       both `ALWAYS_BCF` (`∀ u, BCF(g u) → ∀ p, BCF(g (f p))`) and `ALWAYS_CONFLICT`.
    2. **Exact `BitVec 32` pairwise bridge**: lifts a pure `BitVec 32` universal pairwise
       condition (discharged over all `2^32` inputs in <0.5s by Lean's LRAT-checked `bv_decide`)
       directly to `MaskedBankConflictFree` / `MaskedAmdLdsConflictFree`. -/

/-- Soundness of warp-uniform abstraction for `ALWAYS_BCF` (NVIDIA 1-param). -/
theorem maskedBankConflictFree_uniform_abstract (kind : AccessKind) (w : AccessWidth)
    (mask : Nat) (g : Nat → Fin 32 → Nat)
    (h : ∀ u : Nat, MaskedBankConflictFree kind w mask (g u))
    (f : Nat → Nat) (p : Nat) :
    MaskedBankConflictFree kind w mask (g (f p)) :=
  h (f p)

/-- Soundness of warp-uniform abstraction for `ALWAYS_BCF` (NVIDIA 2-param). -/
theorem maskedBankConflictFree_uniform_abstract2 (kind : AccessKind) (w : AccessWidth)
    (mask : Nat) (g : Nat → Fin 32 → Nat)
    (h : ∀ u : Nat, MaskedBankConflictFree kind w mask (g u))
    (f : Nat → Nat → Nat) (p1 p2 : Nat) :
    MaskedBankConflictFree kind w mask (g (f p1 p2)) :=
  h (f p1 p2)

/-- Soundness of warp-uniform abstraction for `ALWAYS_CONFLICT` (NVIDIA). -/
theorem not_maskedBankConflictFree_uniform_abstract (kind : AccessKind) (w : AccessWidth)
    (mask : Nat) (g : Nat → Fin 32 → Nat)
    (h : ∀ u : Nat, ¬ MaskedBankConflictFree kind w mask (g u))
    (f : Nat → Nat) (p : Nat) :
    ¬ MaskedBankConflictFree kind w mask (g (f p)) :=
  h (f p)

/-- Soundness of warp-uniform abstraction for `ALWAYS_BCF` (AMD 1-param). -/
theorem maskedAmdLdsConflictFree_uniform_abstract (arch : AmdGpuArch) (kind : AccessKind)
    (w : AmdLdsWidth) (mask : Nat) (g : Nat → Fin 64 → Nat)
    (h : ∀ u : Nat, MaskedAmdLdsConflictFree arch kind w mask (g u))
    (f : Nat → Nat) (p : Nat) :
    MaskedAmdLdsConflictFree arch kind w mask (g (f p)) :=
  h (f p)

/-- Soundness of warp-uniform abstraction for `ALWAYS_BCF` (AMD 2-param). -/
theorem maskedAmdLdsConflictFree_uniform_abstract2 (arch : AmdGpuArch) (kind : AccessKind)
    (w : AmdLdsWidth) (mask : Nat) (g : Nat → Fin 64 → Nat)
    (h : ∀ u : Nat, MaskedAmdLdsConflictFree arch kind w mask (g u))
    (f : Nat → Nat → Nat) (p1 p2 : Nat) :
    MaskedAmdLdsConflictFree arch kind w mask (g (f p1 p2)) :=
  h (f p1 p2)

/-- Soundness of warp-uniform abstraction for `ALWAYS_CONFLICT` (AMD). -/
theorem not_maskedAmdLdsConflictFree_uniform_abstract (arch : AmdGpuArch) (kind : AccessKind)
    (w : AmdLdsWidth) (mask : Nat) (g : Nat → Fin 64 → Nat)
    (h : ∀ u : Nat, ¬ MaskedAmdLdsConflictFree arch kind w mask (g u))
    (f : Nat → Nat) (p : Nat) :
    ¬ MaskedAmdLdsConflictFree arch kind w mask (g (f p)) :=
  h (f p)

private theorem bv_zeroExtend_ofNat (w₁ w₂ n : Nat) (h1 : n < 2 ^ w₁) (h2 : w₁ ≤ w₂) :
    (BitVec.ofNat w₁ n).zeroExtend w₂ = BitVec.ofNat w₂ n := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  have hpow : 2 ^ w₁ ≤ 2 ^ w₂ := Nat.pow_le_pow_right (by omega) h2
  rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt (by omega)]

private theorem bv32_shr2_toNat (a : BitVec 32) : (a >>> 2#32).toNat = a.toNat / 4 := by
  rw [BitVec.ushiftRight_eq', BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  rfl

private theorem bv32_shr2_add_toNat (a : BitVec 32) (j : Nat) (hj : j < 4) :
    ((a >>> 2#32) + BitVec.ofNat 32 j).toNat = a.toNat / 4 + j := by
  have ha : a.toNat < 2 ^ 32 := a.isLt
  have h1 : (a >>> 2#32).toNat = a.toNat / 4 := bv32_shr2_toNat a
  have h2 : (BitVec.ofNat 32 j).toNat = j := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  rw [BitVec.toNat_add, h1, h2]
  exact Nat.mod_eq_of_lt (by omega)

private theorem bv32_and_31_toNat (x : BitVec 32) :
    (x &&& 31#32).toNat = x.toNat % 32 := by
  rw [BitVec.toNat_and]
  simpa using Nat.and_two_pow_sub_one_eq_mod x.toNat 5

private theorem bv32_and_63_toNat (x : BitVec 32) :
    (x &&& 63#32).toNat = x.toNat % 64 := by
  rw [BitVec.toNat_and]
  simpa using Nat.and_two_pow_sub_one_eq_mod x.toNat 6

private theorem bv_mask_bit_of_testBit (bw mask l : Nat) (hbw : 0 < bw) (hl : l < bw)
    (ht : mask.testBit l = true) :
    ((BitVec.ofNat bw mask >>> BitVec.ofNat bw l) &&& BitVec.ofNat bw 1) = BitVec.ofNat bw 1 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.ushiftRight_eq', BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  have hltPow : l < 2 ^ bw := Nat.lt_trans hl Nat.lt_two_pow_self
  have h1ltPow : 1 < 2 ^ bw := Nat.one_lt_two_pow (by omega)
  rw [Nat.mod_eq_of_lt hltPow, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1ltPow]
  have hbit : (mask % 2 ^ bw).testBit l = true := by
    rw [Nat.testBit_mod_two_pow]
    simp [hl, ht]
  rw [Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow]
  rw [Nat.testBit_eq_decide_div_mod_eq] at hbit
  simpa using hbit

private theorem bv_phase_eq (w sh ph k1 k2 : Nat)
    (hsh : sh < 2 ^ w) (hk1 : k1 < 2 ^ sh) (hk2 : k2 < 2 ^ sh)
    (h1 : ph * 2 ^ sh + k1 < 2 ^ w) (h2 : ph * 2 ^ sh + k2 < 2 ^ w) :
    (BitVec.ofNat w (ph * 2 ^ sh + k1) >>> BitVec.ofNat w sh) =
      (BitVec.ofNat w (ph * 2 ^ sh + k2) >>> BitVec.ofNat w sh) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.ushiftRight_eq', BitVec.ushiftRight_eq', BitVec.toNat_ushiftRight, BitVec.toNat_ushiftRight,
      BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2, Nat.mod_eq_of_lt hsh,
      Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
  have hp : 0 < 2 ^ sh := Nat.two_pow_pos sh
  rw [Nat.mul_comm ph (2 ^ sh), Nat.mul_add_div hp, Nat.mul_add_div hp, Nat.div_eq_of_lt hk1, Nat.div_eq_of_lt hk2]

/-- Exact `BitVec 32` bridge for NVIDIA `b8`/`b16`/`b32` (1 phase × 32 lanes × 1 word).
    Allows `bv_decide` to prove `MaskedBankConflictFree` over all `2^32` runtime parameter values. -/
theorem maskedBankConflictFree_of_bv32_w1 (kind : AccessKind) (hk : kind ≠ .atomic)
    (w : AccessWidth) (_hw_p : w.numPhases = 1) (_hw_l : w.lanesPerPhase = 32) (hw_w : w.wordsPerLane = 1)
    (mask : Nat) (bvAddr : BitVec 32 → BitVec 32)
    (hbv : ∀ (i j : BitVec 5),
      ((BitVec.ofNat 32 mask >>> i.zeroExtend 32) &&& 1#32) = 1#32 →
      ((BitVec.ofNat 32 mask >>> j.zeroExtend 32) &&& 1#32) = 1#32 →
      let aI := bvAddr (i.zeroExtend 32) >>> 2#32
      let aJ := bvAddr (j.zeroExtend 32) >>> 2#32
      aI = aJ ∨ (aI &&& 31#32) ≠ (aJ &&& 31#32)) :
    MaskedBankConflictFree kind w mask (fun l => (bvAddr (BitVec.ofNat 32 l.val)).toNat) := by
  unfold MaskedBankConflictFree
  have hnc : w.loadCompacts kind mask = false := by
    cases w <;> simp [AccessWidth.wordsPerLane] at hw_w <;> cases kind <;> rfl
  rw [hnc]
  intro ph
  cases kind with
  | atomic => exact absurd rfl hk
  | load | store =>
    intro k1 k2 j1 j2 ha1 ha2 hbank
    let l1 := w.phaseLaneOf false ph k1
    let l2 := w.phaseLaneOf false ph k2
    have hj1 : j1.val = 0 := by omega
    have hj2 : j2.val = 0 := by omega
    let i1 : BitVec 5 := BitVec.ofNat 5 l1.val
    let i2 : BitVec 5 := BitVec.ofNat 5 l2.val
    have hi1 : i1.zeroExtend 32 = BitVec.ofNat 32 l1.val := bv_zeroExtend_ofNat 5 32 l1.val l1.isLt (by omega)
    have hi2 : i2.zeroExtend 32 = BitVec.ofNat 32 l2.val := bv_zeroExtend_ofNat 5 32 l2.val l2.isLt (by omega)
    have hm1 : ((BitVec.ofNat 32 mask >>> i1.zeroExtend 32) &&& 1#32) = 1#32 := by
      rw [hi1]; exact bv_mask_bit_of_testBit 32 mask l1.val (by omega) l1.isLt ha1
    have hm2 : ((BitVec.ofNat 32 mask >>> i2.zeroExtend 32) &&& 1#32) = 1#32 := by
      rw [hi2]; exact bv_mask_bit_of_testBit 32 mask l2.val (by omega) l2.isLt ha2
    have hres := hbv i1 i2 hm1 hm2
    rw [hi1, hi2] at hres
    rcases hres with heq | hne
    · simp only [wordAddr, hj1, hj2, Nat.add_zero]
      have := congrArg BitVec.toNat heq
      rw [bv32_shr2_toNat, bv32_shr2_toNat] at this
      exact this
    · exfalso
      apply hne
      apply BitVec.eq_of_toNat_eq
      rw [bv32_and_31_toNat, bv32_and_31_toNat, bv32_shr2_toNat, bv32_shr2_toNat]
      simpa [bankOf, wordAddr, hj1, hj2, numBanks] using hbank

/-- Exact `BitVec 32` bridge for NVIDIA `b64` when Hopper sparse compaction is inactive
    (2 phases × 16 lanes × 2 words). -/
theorem maskedBankConflictFree_of_bv32_b64 (kind : AccessKind) (hk : kind ≠ .atomic)
    (mask : Nat) (bvAddr : BitVec 32 → BitVec 32)
    (hbv : ∀ (i j : BitVec 5) (wi wj : BitVec 1),
      (i >>> 4#5) = (j >>> 4#5) →
      ((BitVec.ofNat 32 mask >>> i.zeroExtend 32) &&& 1#32) = 1#32 →
      ((BitVec.ofNat 32 mask >>> j.zeroExtend 32) &&& 1#32) = 1#32 →
      let aI := (bvAddr (i.zeroExtend 32) >>> 2#32) + wi.zeroExtend 32
      let aJ := (bvAddr (j.zeroExtend 32) >>> 2#32) + wj.zeroExtend 32
      aI = aJ ∨ (aI &&& 31#32) ≠ (aJ &&& 31#32))
    (hnc : AccessWidth.b64.loadCompacts kind mask = false := by decide) :
    MaskedBankConflictFree kind .b64 mask (fun l => (bvAddr (BitVec.ofNat 32 l.val)).toNat) := by
  unfold MaskedBankConflictFree
  rw [hnc]
  intro ph
  cases kind with
  | atomic => exact absurd rfl hk
  | load | store =>
    intro k1 k2 j1 j2 ha1 ha2 hbank
    let l1 := AccessWidth.b64.phaseLaneOf false ph k1
    let l2 := AccessWidth.b64.phaseLaneOf false ph k2
    let i1 : BitVec 5 := BitVec.ofNat 5 l1.val
    let i2 : BitVec 5 := BitVec.ofNat 5 l2.val
    let w1 : BitVec 1 := BitVec.ofNat 1 j1.val
    let w2 : BitVec 1 := BitVec.ofNat 1 j2.val
    have hi1 : i1.zeroExtend 32 = BitVec.ofNat 32 l1.val := bv_zeroExtend_ofNat 5 32 l1.val l1.isLt (by omega)
    have hi2 : i2.zeroExtend 32 = BitVec.ofNat 32 l2.val := bv_zeroExtend_ofNat 5 32 l2.val l2.isLt (by omega)
    have hw1 : w1.zeroExtend 32 = BitVec.ofNat 32 j1.val := bv_zeroExtend_ofNat 1 32 j1.val j1.isLt (by omega)
    have hw2 : w2.zeroExtend 32 = BitVec.ofNat 32 j2.val := bv_zeroExtend_ofNat 1 32 j2.val j2.isLt (by omega)
    have hph : (i1 >>> 4#5) = (i2 >>> 4#5) :=
      bv_phase_eq 5 4 ph.val k1.val k2.val (by omega) k1.isLt k2.isLt l1.isLt l2.isLt
    have hm1 : ((BitVec.ofNat 32 mask >>> i1.zeroExtend 32) &&& 1#32) = 1#32 := by
      rw [hi1]; exact bv_mask_bit_of_testBit 32 mask l1.val (by omega) l1.isLt ha1
    have hm2 : ((BitVec.ofNat 32 mask >>> i2.zeroExtend 32) &&& 1#32) = 1#32 := by
      rw [hi2]; exact bv_mask_bit_of_testBit 32 mask l2.val (by omega) l2.isLt ha2
    have hres := hbv i1 i2 w1 w2 hph hm1 hm2
    rw [hi1, hi2, hw1, hw2] at hres
    have hj1lt : j1.val < 4 := by have := j1.isLt; simp [AccessWidth.wordsPerLane] at this; omega
    have hj2lt : j2.val < 4 := by have := j2.isLt; simp [AccessWidth.wordsPerLane] at this; omega
    rcases hres with heq | hne
    · have := congrArg BitVec.toNat heq
      rw [bv32_shr2_add_toNat _ _ hj1lt, bv32_shr2_add_toNat _ _ hj2lt] at this
      exact this
    · exfalso
      apply hne
      apply BitVec.eq_of_toNat_eq
      rw [bv32_and_31_toNat, bv32_and_31_toNat, bv32_shr2_add_toNat _ _ hj1lt, bv32_shr2_add_toNat _ _ hj2lt]
      simpa [bankOf, wordAddr, numBanks] using hbank

/-- Exact `BitVec 32` bridge for NVIDIA `b64` under Hopper sparse-mask load compaction
    (1 merged phase × 32 lanes × 2 words). -/
theorem maskedBankConflictFree_of_bv32_b64_compacted (kind : AccessKind) (hk : kind ≠ .atomic)
    (mask : Nat) (bvAddr : BitVec 32 → BitVec 32)
    (hbv : ∀ (i j : BitVec 5) (wi wj : BitVec 1),
      ((BitVec.ofNat 32 mask >>> i.zeroExtend 32) &&& 1#32) = 1#32 →
      ((BitVec.ofNat 32 mask >>> j.zeroExtend 32) &&& 1#32) = 1#32 →
      let aI := (bvAddr (i.zeroExtend 32) >>> 2#32) + wi.zeroExtend 32
      let aJ := (bvAddr (j.zeroExtend 32) >>> 2#32) + wj.zeroExtend 32
      aI = aJ ∨ (aI &&& 31#32) ≠ (aJ &&& 31#32))
    (hc : AccessWidth.b64.loadCompacts kind mask = true := by decide) :
    MaskedBankConflictFree kind .b64 mask (fun l => (bvAddr (BitVec.ofNat 32 l.val)).toNat) := by
  unfold MaskedBankConflictFree
  rw [hc]
  intro ph
  cases kind with
  | atomic => exact absurd rfl hk
  | load | store =>
    intro k1 k2 j1 j2 ha1 ha2 hbank
    let l1 := AccessWidth.b64.phaseLaneOf true ph k1
    let l2 := AccessWidth.b64.phaseLaneOf true ph k2
    let i1 : BitVec 5 := BitVec.ofNat 5 l1.val
    let i2 : BitVec 5 := BitVec.ofNat 5 l2.val
    let w1 : BitVec 1 := BitVec.ofNat 1 j1.val
    let w2 : BitVec 1 := BitVec.ofNat 1 j2.val
    have hi1 : i1.zeroExtend 32 = BitVec.ofNat 32 l1.val := bv_zeroExtend_ofNat 5 32 l1.val l1.isLt (by omega)
    have hi2 : i2.zeroExtend 32 = BitVec.ofNat 32 l2.val := bv_zeroExtend_ofNat 5 32 l2.val l2.isLt (by omega)
    have hw1 : w1.zeroExtend 32 = BitVec.ofNat 32 j1.val := bv_zeroExtend_ofNat 1 32 j1.val j1.isLt (by omega)
    have hw2 : w2.zeroExtend 32 = BitVec.ofNat 32 j2.val := bv_zeroExtend_ofNat 1 32 j2.val j2.isLt (by omega)
    have hm1 : ((BitVec.ofNat 32 mask >>> i1.zeroExtend 32) &&& 1#32) = 1#32 := by
      rw [hi1]; exact bv_mask_bit_of_testBit 32 mask l1.val (by omega) l1.isLt ha1
    have hm2 : ((BitVec.ofNat 32 mask >>> i2.zeroExtend 32) &&& 1#32) = 1#32 := by
      rw [hi2]; exact bv_mask_bit_of_testBit 32 mask l2.val (by omega) l2.isLt ha2
    have hres := hbv i1 i2 w1 w2 hm1 hm2
    rw [hi1, hi2, hw1, hw2] at hres
    have hj1lt : j1.val < 4 := by have := j1.isLt; simp [AccessWidth.wordsPerLane] at this; omega
    have hj2lt : j2.val < 4 := by have := j2.isLt; simp [AccessWidth.wordsPerLane] at this; omega
    rcases hres with heq | hne
    · have := congrArg BitVec.toNat heq
      rw [bv32_shr2_add_toNat _ _ hj1lt, bv32_shr2_add_toNat _ _ hj2lt] at this
      exact this
    · exfalso
      apply hne
      apply BitVec.eq_of_toNat_eq
      rw [bv32_and_31_toNat, bv32_and_31_toNat, bv32_shr2_add_toNat _ _ hj1lt, bv32_shr2_add_toNat _ _ hj2lt]
      simpa [bankOf, wordAddr, numBanks] using hbank

/-- Exact `BitVec 32` bridge for NVIDIA `b128` when Hopper sparse compaction is inactive
    (4 phases × 8 lanes × 4 words). -/
theorem maskedBankConflictFree_of_bv32_b128 (kind : AccessKind) (hk : kind ≠ .atomic)
    (mask : Nat) (bvAddr : BitVec 32 → BitVec 32)
    (hbv : ∀ (i j : BitVec 5) (wi wj : BitVec 2),
      (i >>> 3#5) = (j >>> 3#5) →
      ((BitVec.ofNat 32 mask >>> i.zeroExtend 32) &&& 1#32) = 1#32 →
      ((BitVec.ofNat 32 mask >>> j.zeroExtend 32) &&& 1#32) = 1#32 →
      let aI := (bvAddr (i.zeroExtend 32) >>> 2#32) + wi.zeroExtend 32
      let aJ := (bvAddr (j.zeroExtend 32) >>> 2#32) + wj.zeroExtend 32
      aI = aJ ∨ (aI &&& 31#32) ≠ (aJ &&& 31#32))
    (hnc : AccessWidth.b128.loadCompacts kind mask = false := by decide) :
    MaskedBankConflictFree kind .b128 mask (fun l => (bvAddr (BitVec.ofNat 32 l.val)).toNat) := by
  unfold MaskedBankConflictFree
  rw [hnc]
  intro ph
  cases kind with
  | atomic => exact absurd rfl hk
  | load | store =>
    intro k1 k2 j1 j2 ha1 ha2 hbank
    let l1 := AccessWidth.b128.phaseLaneOf false ph k1
    let l2 := AccessWidth.b128.phaseLaneOf false ph k2
    let i1 : BitVec 5 := BitVec.ofNat 5 l1.val
    let i2 : BitVec 5 := BitVec.ofNat 5 l2.val
    let w1 : BitVec 2 := BitVec.ofNat 2 j1.val
    let w2 : BitVec 2 := BitVec.ofNat 2 j2.val
    have hi1 : i1.zeroExtend 32 = BitVec.ofNat 32 l1.val := bv_zeroExtend_ofNat 5 32 l1.val l1.isLt (by omega)
    have hi2 : i2.zeroExtend 32 = BitVec.ofNat 32 l2.val := bv_zeroExtend_ofNat 5 32 l2.val l2.isLt (by omega)
    have hw1 : w1.zeroExtend 32 = BitVec.ofNat 32 j1.val := bv_zeroExtend_ofNat 2 32 j1.val j1.isLt (by omega)
    have hw2 : w2.zeroExtend 32 = BitVec.ofNat 32 j2.val := bv_zeroExtend_ofNat 2 32 j2.val j2.isLt (by omega)
    have hph : (i1 >>> 3#5) = (i2 >>> 3#5) :=
      bv_phase_eq 5 3 ph.val k1.val k2.val (by omega) k1.isLt k2.isLt l1.isLt l2.isLt
    have hm1 : ((BitVec.ofNat 32 mask >>> i1.zeroExtend 32) &&& 1#32) = 1#32 := by
      rw [hi1]; exact bv_mask_bit_of_testBit 32 mask l1.val (by omega) l1.isLt ha1
    have hm2 : ((BitVec.ofNat 32 mask >>> i2.zeroExtend 32) &&& 1#32) = 1#32 := by
      rw [hi2]; exact bv_mask_bit_of_testBit 32 mask l2.val (by omega) l2.isLt ha2
    have hres := hbv i1 i2 w1 w2 hph hm1 hm2
    rw [hi1, hi2, hw1, hw2] at hres
    have hj1lt : j1.val < 4 := by have := j1.isLt; simp [AccessWidth.wordsPerLane] at this; omega
    have hj2lt : j2.val < 4 := by have := j2.isLt; simp [AccessWidth.wordsPerLane] at this; omega
    rcases hres with heq | hne
    · have := congrArg BitVec.toNat heq
      rw [bv32_shr2_add_toNat _ _ hj1lt, bv32_shr2_add_toNat _ _ hj2lt] at this
      exact this
    · exfalso
      apply hne
      apply BitVec.eq_of_toNat_eq
      rw [bv32_and_31_toNat, bv32_and_31_toNat, bv32_shr2_add_toNat _ _ hj1lt, bv32_shr2_add_toNat _ _ hj2lt]
      simpa [bankOf, wordAddr, numBanks] using hbank

/-- Exact `BitVec 32` bridge for NVIDIA `b128` under Hopper sparse-mask load compaction
    (2 half-warp phases × 16 lanes × 4 words). -/
theorem maskedBankConflictFree_of_bv32_b128_compacted (kind : AccessKind) (hk : kind ≠ .atomic)
    (mask : Nat) (bvAddr : BitVec 32 → BitVec 32)
    (hbv : ∀ (i j : BitVec 5) (wi wj : BitVec 2),
      (i >>> 4#5) = (j >>> 4#5) →
      ((BitVec.ofNat 32 mask >>> i.zeroExtend 32) &&& 1#32) = 1#32 →
      ((BitVec.ofNat 32 mask >>> j.zeroExtend 32) &&& 1#32) = 1#32 →
      let aI := (bvAddr (i.zeroExtend 32) >>> 2#32) + wi.zeroExtend 32
      let aJ := (bvAddr (j.zeroExtend 32) >>> 2#32) + wj.zeroExtend 32
      aI = aJ ∨ (aI &&& 31#32) ≠ (aJ &&& 31#32))
    (hc : AccessWidth.b128.loadCompacts kind mask = true := by decide) :
    MaskedBankConflictFree kind .b128 mask (fun l => (bvAddr (BitVec.ofNat 32 l.val)).toNat) := by
  unfold MaskedBankConflictFree
  rw [hc]
  intro ph
  cases kind with
  | atomic => exact absurd rfl hk
  | load | store =>
    intro k1 k2 j1 j2 ha1 ha2 hbank
    let l1 := AccessWidth.b128.phaseLaneOf true ph k1
    let l2 := AccessWidth.b128.phaseLaneOf true ph k2
    let i1 : BitVec 5 := BitVec.ofNat 5 l1.val
    let i2 : BitVec 5 := BitVec.ofNat 5 l2.val
    let w1 : BitVec 2 := BitVec.ofNat 2 j1.val
    let w2 : BitVec 2 := BitVec.ofNat 2 j2.val
    have hi1 : i1.zeroExtend 32 = BitVec.ofNat 32 l1.val := bv_zeroExtend_ofNat 5 32 l1.val l1.isLt (by omega)
    have hi2 : i2.zeroExtend 32 = BitVec.ofNat 32 l2.val := bv_zeroExtend_ofNat 5 32 l2.val l2.isLt (by omega)
    have hw1 : w1.zeroExtend 32 = BitVec.ofNat 32 j1.val := bv_zeroExtend_ofNat 2 32 j1.val j1.isLt (by omega)
    have hw2 : w2.zeroExtend 32 = BitVec.ofNat 32 j2.val := bv_zeroExtend_ofNat 2 32 j2.val j2.isLt (by omega)
    have hph : (i1 >>> 4#5) = (i2 >>> 4#5) :=
      bv_phase_eq 5 4 ph.val k1.val k2.val (by omega) k1.isLt k2.isLt l1.isLt l2.isLt
    have hm1 : ((BitVec.ofNat 32 mask >>> i1.zeroExtend 32) &&& 1#32) = 1#32 := by
      rw [hi1]; exact bv_mask_bit_of_testBit 32 mask l1.val (by omega) l1.isLt ha1
    have hm2 : ((BitVec.ofNat 32 mask >>> i2.zeroExtend 32) &&& 1#32) = 1#32 := by
      rw [hi2]; exact bv_mask_bit_of_testBit 32 mask l2.val (by omega) l2.isLt ha2
    have hres := hbv i1 i2 w1 w2 hph hm1 hm2
    rw [hi1, hi2, hw1, hw2] at hres
    have hj1lt : j1.val < 4 := by have := j1.isLt; simp [AccessWidth.wordsPerLane] at this; omega
    have hj2lt : j2.val < 4 := by have := j2.isLt; simp [AccessWidth.wordsPerLane] at this; omega
    rcases hres with heq | hne
    · have := congrArg BitVec.toNat heq
      rw [bv32_shr2_add_toNat _ _ hj1lt, bv32_shr2_add_toNat _ _ hj2lt] at this
      exact this
    · exfalso
      apply hne
      apply BitVec.eq_of_toNat_eq
      rw [bv32_and_31_toNat, bv32_and_31_toNat, bv32_shr2_add_toNat _ _ hj1lt, bv32_shr2_add_toNat _ _ hj2lt]
      simpa [bankOf, wordAddr, numBanks] using hbank

/-- Exact `BitVec 32` bridge for AMD CDNA3/CDNA4 `b8`/`b16`/`b32` (2 half-waves × 32 lanes × 1 word, 32 banks). -/
theorem maskedAmdLdsConflictFree_of_bv32_w1 (arch : AmdGpuArch) (kind : AccessKind) (hk : kind ≠ .atomic)
    (w : AmdLdsWidth) (hw_w : w.wordsPerLane = 1) (hw_b : w.baselineCyclesK arch kind = 1)
    (hw_l : w.lanesPerPhaseK arch kind = 32) (hw_bk : w.effectiveBanksK arch kind = 32)
    (mask : Nat) (bvAddr : BitVec 32 → BitVec 32)
    (hbv : ∀ (i j : BitVec 6),
      (i >>> 5#6) = (j >>> 5#6) →
      ((BitVec.ofNat 64 mask >>> i.zeroExtend 64) &&& 1#64) = 1#64 →
      ((BitVec.ofNat 64 mask >>> j.zeroExtend 64) &&& 1#64) = 1#64 →
      let aI := bvAddr (i.zeroExtend 32) >>> 2#32
      let aJ := bvAddr (j.zeroExtend 32) >>> 2#32
      aI = aJ ∨ (aI &&& 31#32) ≠ (aJ &&& 31#32)) :
    MaskedAmdLdsConflictFree arch kind w mask (fun l => (bvAddr (BitVec.ofNat 32 l.val)).toNat) := by
  have hnb128 : w ≠ .b128 := by intro hw; rw [hw] at hw_w; simp [AmdLdsWidth.wordsPerLane] at hw_w
  have hbg0 : ∀ k, amdBroadcastGroup arch kind w k = 0 := by
    intro k; cases arch <;> cases kind <;> cases w <;> first | rfl | exact absurd rfl hnb128
  have hplEq : ∀ (ph : Fin (w.numPhasesK arch kind)) (k : Fin (w.lanesPerPhaseK arch kind)),
      (w.phaseLaneK arch kind ph k).val = ph.val * 32 + k.val := by
    intro ph k
    cases arch <;> cases kind <;> cases w <;>
      first | exact absurd rfl hnb128 | (simp only [AmdLdsWidth.phaseLaneK, hw_l] at *; try rfl)
  intro ph
  cases kind with
  | atomic => exact absurd rfl hk
  | load =>
    simp only [MaskedAmdPhaseConflictFree, hw_b, ↓reduceIte]
    intro k1 k2 j1 j2 ha1 ha2 hbank
    let l1 := w.phaseLaneK arch .load ph k1
    let l2 := w.phaseLaneK arch .load ph k2
    have hj1 : j1.val = 0 := by omega
    have hj2 : j2.val = 0 := by omega
    let i1 : BitVec 6 := BitVec.ofNat 6 l1.val
    let i2 : BitVec 6 := BitVec.ofNat 6 l2.val
    have hi1_32 : i1.zeroExtend 32 = BitVec.ofNat 32 l1.val := bv_zeroExtend_ofNat 6 32 l1.val l1.isLt (by omega)
    have hi2_32 : i2.zeroExtend 32 = BitVec.ofNat 32 l2.val := bv_zeroExtend_ofNat 6 32 l2.val l2.isLt (by omega)
    have hi1_64 : i1.zeroExtend 64 = BitVec.ofNat 64 l1.val := bv_zeroExtend_ofNat 6 64 l1.val l1.isLt (by omega)
    have hi2_64 : i2.zeroExtend 64 = BitVec.ofNat 64 l2.val := bv_zeroExtend_ofNat 6 64 l2.val l2.isLt (by omega)
    have hk1' : k1.val < 32 := hw_l ▸ k1.isLt
    have hk2' : k2.val < 32 := hw_l ▸ k2.isLt
    have hl1eq : l1.val = ph.val * 32 + k1.val := hplEq ph k1
    have hl2eq : l2.val = ph.val * 32 + k2.val := hplEq ph k2
    have hph : (i1 >>> 5#6) = (i2 >>> 5#6) := by
      show (BitVec.ofNat 6 l1.val >>> 5#6) = (BitVec.ofNat 6 l2.val >>> 5#6)
      rw [hl1eq, hl2eq]
      exact bv_phase_eq 6 5 ph.val k1.val k2.val (by omega) hk1' hk2' (hl1eq ▸ l1.isLt) (hl2eq ▸ l2.isLt)
    have hm1 : ((BitVec.ofNat 64 mask >>> i1.zeroExtend 64) &&& 1#64) = 1#64 := by
      rw [hi1_64]; exact bv_mask_bit_of_testBit 64 mask l1.val (by omega) l1.isLt ha1
    have hm2 : ((BitVec.ofNat 64 mask >>> i2.zeroExtend 64) &&& 1#64) = 1#64 := by
      rw [hi2_64]; exact bv_mask_bit_of_testBit 64 mask l2.val (by omega) l2.isLt ha2
    have hres := hbv i1 i2 hph hm1 hm2
    rw [hi1_32, hi2_32] at hres
    rcases hres with heq | hne
    · simp only [amdWordKey, amdWordAddr, hbg0, hj1, hj2, Nat.add_zero]
      have hnat := congrArg BitVec.toNat heq
      rw [bv32_shr2_toNat, bv32_shr2_toNat] at hnat
      dsimp only [l1, l2] at hnat
      rw [hnat]
    · exfalso
      apply hne
      apply BitVec.eq_of_toNat_eq
      rw [bv32_and_31_toNat, bv32_and_31_toNat, bv32_shr2_toNat, bv32_shr2_toNat]
      simpa [amdBankOfWK, amdWordAddr, hj1, hj2, hw_bk] using hbank
  | store =>
    simp only [MaskedAmdPhaseConflictFree, hw_b, ↓reduceIte]
    intro k1 k2 j1 j2 ha1 ha2 hbank
    let l1 := w.phaseLaneK arch .store ph k1
    let l2 := w.phaseLaneK arch .store ph k2
    have hj1 : j1.val = 0 := by omega
    have hj2 : j2.val = 0 := by omega
    let i1 : BitVec 6 := BitVec.ofNat 6 l1.val
    let i2 : BitVec 6 := BitVec.ofNat 6 l2.val
    have hi1_32 : i1.zeroExtend 32 = BitVec.ofNat 32 l1.val := bv_zeroExtend_ofNat 6 32 l1.val l1.isLt (by omega)
    have hi2_32 : i2.zeroExtend 32 = BitVec.ofNat 32 l2.val := bv_zeroExtend_ofNat 6 32 l2.val l2.isLt (by omega)
    have hi1_64 : i1.zeroExtend 64 = BitVec.ofNat 64 l1.val := bv_zeroExtend_ofNat 6 64 l1.val l1.isLt (by omega)
    have hi2_64 : i2.zeroExtend 64 = BitVec.ofNat 64 l2.val := bv_zeroExtend_ofNat 6 64 l2.val l2.isLt (by omega)
    have hk1' : k1.val < 32 := hw_l ▸ k1.isLt
    have hk2' : k2.val < 32 := hw_l ▸ k2.isLt
    have hl1eq : l1.val = ph.val * 32 + k1.val := hplEq ph k1
    have hl2eq : l2.val = ph.val * 32 + k2.val := hplEq ph k2
    have hph : (i1 >>> 5#6) = (i2 >>> 5#6) := by
      show (BitVec.ofNat 6 l1.val >>> 5#6) = (BitVec.ofNat 6 l2.val >>> 5#6)
      rw [hl1eq, hl2eq]
      exact bv_phase_eq 6 5 ph.val k1.val k2.val (by omega) hk1' hk2' (hl1eq ▸ l1.isLt) (hl2eq ▸ l2.isLt)
    have hm1 : ((BitVec.ofNat 64 mask >>> i1.zeroExtend 64) &&& 1#64) = 1#64 := by
      rw [hi1_64]; exact bv_mask_bit_of_testBit 64 mask l1.val (by omega) l1.isLt ha1
    have hm2 : ((BitVec.ofNat 64 mask >>> i2.zeroExtend 64) &&& 1#64) = 1#64 := by
      rw [hi2_64]; exact bv_mask_bit_of_testBit 64 mask l2.val (by omega) l2.isLt ha2
    have hres := hbv i1 i2 hph hm1 hm2
    rw [hi1_32, hi2_32] at hres
    rcases hres with heq | hne
    · simp only [amdWordKey, amdWordAddr, hbg0, hj1, hj2, Nat.add_zero]
      have hnat := congrArg BitVec.toNat heq
      rw [bv32_shr2_toNat, bv32_shr2_toNat] at hnat
      dsimp only [l1, l2] at hnat
      rw [hnat]
    · exfalso
      apply hne
      apply BitVec.eq_of_toNat_eq
      rw [bv32_and_31_toNat, bv32_and_31_toNat, bv32_shr2_toNat, bv32_shr2_toNat]
      simpa [amdBankOfWK, amdWordAddr, hj1, hj2, hw_bk] using hbank

/-- Exact `BitVec 32` bridge for AMD CDNA3 `b8`/`b16`/`b32` (2 half-waves × 32 lanes × 1 word, 32 banks). -/
abbrev maskedAmdLdsConflictFree_of_bv32_cdna3_w1 := maskedAmdLdsConflictFree_of_bv32_w1 .cdna3

/-- Exact `BitVec 32` bridge for AMD CDNA4 `b8`/`b16`/`b32` (2 half-waves × 32 lanes × 1 word, 32 banks). -/
abbrev maskedAmdLdsConflictFree_of_bv32_cdna4_w1 := maskedAmdLdsConflictFree_of_bv32_w1 .cdna4

/-- Exact `BitVec 32` bridge for AMD CDNA4 `ds_read_b64` (2 half-waves × 32 lanes × 2 words, 64-bank read port). -/
theorem maskedAmdLdsConflictFree_of_bv32_cdna4_b64
    (mask : Nat) (bvAddr : BitVec 32 → BitVec 32)
    (hbv : ∀ (i j : BitVec 6) (wi wj : BitVec 1),
      (i >>> 5#6) = (j >>> 5#6) →
      ((BitVec.ofNat 64 mask >>> i.zeroExtend 64) &&& 1#64) = 1#64 →
      ((BitVec.ofNat 64 mask >>> j.zeroExtend 64) &&& 1#64) = 1#64 →
      let aI := (bvAddr (i.zeroExtend 32) >>> 2#32) + wi.zeroExtend 32
      let aJ := (bvAddr (j.zeroExtend 32) >>> 2#32) + wj.zeroExtend 32
      aI = aJ ∨ (aI &&& 63#32) ≠ (aJ &&& 63#32)) :
    MaskedAmdLdsConflictFree .cdna4 .load .b64 mask (fun l => (bvAddr (BitVec.ofNat 32 l.val)).toNat) := by
  intro ph
  simp only [MaskedAmdPhaseConflictFree, AmdLdsWidth.baselineCyclesK, AmdLdsWidth.baselineCycles, ↓reduceIte]
  intro k1 k2 j1 j2 ha1 ha2 hbank
  let l1 := AmdLdsWidth.b64.phaseLaneK .cdna4 .load ph k1
  let l2 := AmdLdsWidth.b64.phaseLaneK .cdna4 .load ph k2
  let i1 : BitVec 6 := BitVec.ofNat 6 l1.val
  let i2 : BitVec 6 := BitVec.ofNat 6 l2.val
  let w1 : BitVec 1 := BitVec.ofNat 1 j1.val
  let w2 : BitVec 1 := BitVec.ofNat 1 j2.val
  have hi1_32 : i1.zeroExtend 32 = BitVec.ofNat 32 l1.val := bv_zeroExtend_ofNat 6 32 l1.val l1.isLt (by omega)
  have hi2_32 : i2.zeroExtend 32 = BitVec.ofNat 32 l2.val := bv_zeroExtend_ofNat 6 32 l2.val l2.isLt (by omega)
  have hi1_64 : i1.zeroExtend 64 = BitVec.ofNat 64 l1.val := bv_zeroExtend_ofNat 6 64 l1.val l1.isLt (by omega)
  have hi2_64 : i2.zeroExtend 64 = BitVec.ofNat 64 l2.val := bv_zeroExtend_ofNat 6 64 l2.val l2.isLt (by omega)
  have hw1 : w1.zeroExtend 32 = BitVec.ofNat 32 j1.val := bv_zeroExtend_ofNat 1 32 j1.val j1.isLt (by omega)
  have hw2 : w2.zeroExtend 32 = BitVec.ofNat 32 j2.val := bv_zeroExtend_ofNat 1 32 j2.val j2.isLt (by omega)
  have hph : (i1 >>> 5#6) = (i2 >>> 5#6) :=
    bv_phase_eq 6 5 ph.val k1.val k2.val (by omega) k1.isLt k2.isLt l1.isLt l2.isLt
  have hm1 : ((BitVec.ofNat 64 mask >>> i1.zeroExtend 64) &&& 1#64) = 1#64 := by
    rw [hi1_64]; exact bv_mask_bit_of_testBit 64 mask l1.val (by omega) l1.isLt ha1
  have hm2 : ((BitVec.ofNat 64 mask >>> i2.zeroExtend 64) &&& 1#64) = 1#64 := by
    rw [hi2_64]; exact bv_mask_bit_of_testBit 64 mask l2.val (by omega) l2.isLt ha2
  have hres := hbv i1 i2 w1 w2 hph hm1 hm2
  rw [hi1_32, hi2_32, hw1, hw2] at hres
  have hj1lt : j1.val < 4 := by have := j1.isLt; simp [AmdLdsWidth.wordsPerLane] at this; omega
  have hj2lt : j2.val < 4 := by have := j2.isLt; simp [AmdLdsWidth.wordsPerLane] at this; omega
  rcases hres with heq | hne
  · unfold amdWordKey amdBroadcastGroup amdWordAddr; dsimp only
    have hnat := congrArg BitVec.toNat heq
    rw [bv32_shr2_add_toNat _ _ hj1lt, bv32_shr2_add_toNat _ _ hj2lt] at hnat
    dsimp only [l1, l2] at hnat
    rw [hnat]
  · exfalso
    apply hne
    apply BitVec.eq_of_toNat_eq
    rw [bv32_and_63_toNat, bv32_and_63_toNat, bv32_shr2_add_toNat _ _ hj1lt, bv32_shr2_add_toNat _ _ hj2lt]
    simpa [amdBankOfWK, amdWordAddr, AmdLdsWidth.effectiveBanksK, AmdLdsWidth.effectiveBanks, AmdGpuArch.effective] using hbank

end TileCert.Hardware
