/-
  TileCert.Isa.Soundness.Core
  ===========================
  Bitwise & bank-congruence foundations, `AbsLaneVal` domain, NVPTX (`PtxInstr`)
  and AMDGPU CDNA3/CDNA4 (`AmdInstr`) abstract interpreters, and GCD-reduced
  affine-loop lifting theorems.
-/

import TileCert.Isa.PtxIsa
import TileCert.Isa.AmdIsa

namespace TileCert.Isa

open TileCert.Hardware

/-! ### 1. Bitwise, `UInt32`, and Exact Bank-Congruence Foundations -/

theorem nat_xor_lt_pow2 {a b k : Nat} (ha : a < 2 ^ k) (hb : b < 2 ^ k) :
    (a ^^^ b) < 2 ^ k := by
  have heq : (a ^^^ b) = (a ^^^ b) % 2 ^ k := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_mod_two_pow]
    by_cases hi : i < k
    · simp [hi]
    · have hle : 2 ^ k ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
      have ha' : a.testBit i = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le ha hle)
      have hb' : b.testBit i = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hb hle)
      simp [hi, Nat.testBit_xor, ha', hb']
  rw [heq]
  exact Nat.mod_lt _ (Nat.two_pow_pos k)

private theorem nat_or_lt_pow2 {a b k : Nat} (ha : a < 2 ^ k) (hb : b < 2 ^ k) :
    (a ||| b) < 2 ^ k := by
  have heq : (a ||| b) = (a ||| b) % 2 ^ k := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_mod_two_pow]
    by_cases hi : i < k
    · simp [hi]
    · have hle : 2 ^ k ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
      have ha' : a.testBit i = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le ha hle)
      have hb' : b.testBit i = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hb hle)
      simp [hi, Nat.testBit_or, ha', hb']
  rw [heq]
  exact Nat.mod_lt _ (Nat.two_pow_pos k)

theorem pow2_dvd_pow2 {k m : Nat} (h : k ≤ m) : 2 ^ k ∣ 2 ^ m := by
  have hpow : 2 ^ m = 2 ^ k * 2 ^ (m - k) := by
    rw [← Nat.pow_add]
    congr 1
    omega
  rw [hpow]
  exact Nat.dvd_mul_right (2 ^ k) (2 ^ (m - k))

theorem nat_mod_mod_of_dvd (x a b : Nat) (h : b ∣ a) : (x % a) % b = x % b := by
  rcases h with ⟨c, rfl⟩
  have hdiv := Nat.div_add_mod x (b * c)
  have h1 : x = x % (b * c) + b * (c * (x / (b * c))) := by
    calc x = b * c * (x / (b * c)) + x % (b * c) := hdiv.symm
      _ = x % (b * c) + b * c * (x / (b * c)) := Nat.add_comm _ _
      _ = x % (b * c) + b * (c * (x / (b * c))) := by rw [Nat.mul_assoc]
  calc x % (b * c) % b
      = (x % (b * c) + b * (c * (x / (b * c)))) % b := (Nat.add_mul_mod_self_left _ _ _).symm
    _ = x % b := by rw [← h1]

private theorem aligned_add_lt_2pow32 {base a k : Nat}
    (hbase : base < 2 ^ 32) (halign : base % 2 ^ k = 0) (hk : k ≤ 32) (ha : a < 2 ^ k) :
    base + a < 2 ^ 32 := by
  obtain ⟨q, hq⟩ : ∃ q, base = 2 ^ k * q := Nat.dvd_of_mod_eq_zero halign
  obtain ⟨m, hm⟩ : ∃ m, 2 ^ 32 = 2 ^ k * m := pow2_dvd_pow2 hk
  have hqlt : q < m := by
    by_cases hlt : q < m
    · exact hlt
    · have h1 : m ≤ q := Nat.le_of_not_lt hlt
      have h2 : 2 ^ k * m ≤ 2 ^ k * q := Nat.mul_le_mul_left (2 ^ k) h1
      omega
  have hq1 : 2 ^ k * (q + 1) ≤ 2 ^ k * m := Nat.mul_le_mul_left (2 ^ k) hqlt
  rw [Nat.mul_add, Nat.mul_one] at hq1
  omega

theorem mod_pow2_of_ge {x lo hi : Nat} (hle : lo ≤ hi) (h : x % 2 ^ hi = 0) :
    x % 2 ^ lo = 0 :=
  Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (pow2_dvd_pow2 hle) (Nat.dvd_of_mod_eq_zero h))

theorem uint32_add_assoc (a b c : UInt32) : (a + b) + c = a + (b + c) := by
  apply UInt32.toNat.inj
  simp only [UInt32.toNat_add]
  omega

theorem uint32_add_comm (a b : UInt32) : a + b = b + a := by
  apply UInt32.toNat.inj
  simp only [UInt32.toNat_add]
  omega

private theorem uint32_add_sub_comm (a b c : UInt32) : (a + c) - b = (a - b) + c := by
  apply UInt32.toNat.inj
  have ha : a.toNat < 2 ^ 32 := a.toNat_lt_size
  have hb : b.toNat < 2 ^ 32 := b.toNat_lt_size
  have hc : c.toNat < 2 ^ 32 := c.toNat_lt_size
  rw [UInt32.toNat_sub, UInt32.toNat_add, UInt32.toNat_add, UInt32.toNat_sub]
  omega

private theorem uint32_add_sub_add_right (a b c : UInt32) : (a + c) - (b + c) = a - b := by
  apply UInt32.toNat.inj
  have ha : a.toNat < 2 ^ 32 := a.toNat_lt_size
  have hb : b.toNat < 2 ^ 32 := b.toNat_lt_size
  have hc : c.toNat < 2 ^ 32 := c.toNat_lt_size
  rw [UInt32.toNat_sub, UInt32.toNat_add, UInt32.toNat_add, UInt32.toNat_sub]
  omega

private theorem uint32_and_comm (a b : UInt32) : a &&& b = b &&& a := by
  apply UInt32.toNat.inj
  rw [UInt32.toNat_and, UInt32.toNat_and]
  apply Nat.eq_of_testBit_eq
  intro i; rw [Nat.testBit_and, Nat.testBit_and, Bool.and_comm]

private theorem uint32_xor_comm (a b : UInt32) : a ^^^ b = b ^^^ a := by
  apply UInt32.toNat.inj
  rw [UInt32.toNat_xor, UInt32.toNat_xor]
  apply Nat.eq_of_testBit_eq
  intro i; rw [Nat.testBit_xor, Nat.testBit_xor, Bool.xor_comm]

private theorem uint32_or_comm (a b : UInt32) : a ||| b = b ||| a := by
  apply UInt32.toNat.inj
  rw [UInt32.toNat_or, UInt32.toNat_or]
  apply Nat.eq_of_testBit_eq
  intro i; rw [Nat.testBit_or, Nat.testBit_or, Bool.or_comm]

/-- Masking a `2^k`-aligned base-shifted `UInt32` by any mask `< 2^k` drops the base shift
    completely (`(a + base) &&& m = a &&& m`). -/
theorem uint32_and_add_aligned (a m base : UInt32) (k : Nat)
    (hk : k ≤ 32) (halign : base.toNat % 2 ^ k = 0)
    (hm : m.toNat < 2 ^ k) :
    (a + base) &&& m = a &&& m := by
  apply UInt32.toNat.inj
  rw [UInt32.toNat_and, UInt32.toNat_and, UInt32.toNat_add]
  have hmod : ((a.toNat + base.toNat) % 2 ^ 32) % 2 ^ k = a.toNat % 2 ^ k := by
    rw [nat_mod_mod_of_dvd _ _ _ (pow2_dvd_pow2 hk), Nat.add_mod, halign, Nat.add_zero, Nat.mod_mod]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_and]
  by_cases hi : i < k
  · have h1 : (((a.toNat + base.toNat) % 2 ^ 32) % 2 ^ k).testBit i =
              ((a.toNat + base.toNat) % 2 ^ 32).testBit i := by
      rw [Nat.testBit_mod_two_pow]; simp [hi]
    have h2 : (a.toNat % 2 ^ k).testBit i = a.toNat.testBit i := by
      rw [Nat.testBit_mod_two_pow]; simp [hi]
    rw [← h1, hmod, h2]
  · have hle : 2 ^ k ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
    have hm0 : m.toNat.testBit i = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hm hle)
    simp [hm0]

/-- XORing a `2^k`-aligned base-shifted `UInt32` (with low offset `< 2^k`) with a swizzle mask
    `< 2^k` commutes cleanly with the base shift (`(a + base) ^^^ b = (a ^^^ b) + base`). -/
theorem uint32_xor_add_aligned (a b base : UInt32) (k : Nat)
    (hk : k ≤ 32) (halign : base.toNat % 2 ^ k = 0)
    (ha : a.toNat < 2 ^ k) (hb : b.toNat < 2 ^ k) :
    (a + base) ^^^ b = (a ^^^ b) + base := by
  apply UInt32.toNat.inj
  have hbaseLt : base.toNat < 2 ^ 32 := base.toBitVec.isLt
  have haddA : a.toNat + base.toNat < 2 ^ 32 := by
    have := aligned_add_lt_2pow32 hbaseLt halign hk ha; omega
  have hxorLt : (a.toNat ^^^ b.toNat) < 2 ^ k := nat_xor_lt_pow2 ha hb
  have haddX : (a.toNat ^^^ b.toNat) + base.toNat < 2 ^ 32 := by
    have := aligned_add_lt_2pow32 hbaseLt halign hk hxorLt; omega
  rw [UInt32.toNat_xor, UInt32.toNat_add, UInt32.toNat_add, UInt32.toNat_xor,
      Nat.mod_eq_of_lt haddA, Nat.mod_eq_of_lt haddX,
      Nat.add_comm a.toNat base.toNat, Nat.add_comm (a.toNat ^^^ b.toNat) base.toNat]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor, testBit_add_pow2_aligned base.toNat a.toNat k i halign ha,
      testBit_add_pow2_aligned base.toNat (a.toNat ^^^ b.toNat) k i halign hxorLt]
  by_cases hi : i < k
  · simp [hi, Nat.testBit_xor]
  · have hle : 2 ^ k ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
    have hb0 : b.toNat.testBit i = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hb hle)
    simp [hi, hb0]

/-- Bitwise OR with a low operand `< 2^k` commutes with a `2^k`-aligned base shift when the
    low offset is also `< 2^k` (`(a + base) ||| b = (a ||| b) + base`). -/
theorem uint32_or_add_aligned (a b base : UInt32) (k : Nat)
    (hk : k ≤ 32) (halign : base.toNat % 2 ^ k = 0)
    (ha : a.toNat < 2 ^ k) (hb : b.toNat < 2 ^ k) :
    (a + base) ||| b = (a ||| b) + base := by
  apply UInt32.toNat.inj
  have hbaseLt : base.toNat < 2 ^ 32 := base.toBitVec.isLt
  have haddA : a.toNat + base.toNat < 2 ^ 32 := by
    have := aligned_add_lt_2pow32 hbaseLt halign hk ha; omega
  have horLt : (a.toNat ||| b.toNat) < 2 ^ k := nat_or_lt_pow2 ha hb
  have haddO : (a.toNat ||| b.toNat) + base.toNat < 2 ^ 32 := by
    have := aligned_add_lt_2pow32 hbaseLt halign hk horLt; omega
  rw [UInt32.toNat_or, UInt32.toNat_add, UInt32.toNat_add, UInt32.toNat_or,
      Nat.mod_eq_of_lt haddA, Nat.mod_eq_of_lt haddO,
      Nat.add_comm a.toNat base.toNat, Nat.add_comm (a.toNat ||| b.toNat) base.toNat]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or, testBit_add_pow2_aligned base.toNat a.toNat k i halign ha,
      testBit_add_pow2_aligned base.toNat (a.toNat ||| b.toNat) k i halign horLt]
  by_cases hi : i < k
  · simp [hi, Nat.testBit_or]
  · have hle : 2 ^ k ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
    have hb0 : b.toNat.testBit i = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hb hle)
    simp [hi, hb0]

/-! #### Exact Bank-Congruence vs. Naive Modulo-128 Counterexample -/

/-- **Counterexample to Naive `mod 128` Bank Congruence:**
    Per-lane congruence `∀ l, a l % 128 = b l % 128` does NOT preserve `MaskedBankConflictFree`,
    because hardware word-level broadcasts compare exact 32-bit word addresses (`addr / 4`),
    not addresses modulo 128. Here `b l = 0` is a conflict-free 32-lane broadcast, whereas
    `a = [0, 128, 128, ...]` has a 2-way conflict on bank 0 (word 0 vs. word 32).
    Sound modular lifting therefore requires a **lane-uniform** multiple of 128B (NVIDIA) or
    256B (AMD CDNA3+CDNA4). -/
theorem naive_mod128_congruence_unsound :
    ∃ (a b : Fin 32 → Nat),
      (∀ l, a l % 128 = b l % 128) ∧
      MaskedBankConflictFree .load .b32 fullWarpMask32 b ∧
      ¬ MaskedBankConflictFree .load .b32 fullWarpMask32 a := by
  refine ⟨fun l => if l.val == 0 then 0 else 128, fun _ => 0, ?_, ?_, ?_⟩
  · intro l
    by_cases h0 : l.val = 0
    · simp [h0]
    · simp [h0]
  · exact (checkMaskedBankConflictFree_eq_true_iff .load .b32 fullWarpMask32 _).mp (by decide)
  · intro h
    have hc := (checkMaskedBankConflictFree_eq_true_iff .load .b32 fullWarpMask32 _).mpr h
    exact absurd hc (by decide)

/-! #### Unified Relational Abstraction-Preservation Theorem (NVIDIA & AMD) -/

/-- Exact relational equivalence criterion for NVIDIA shared-memory bank-conflict preservation:
    two warp address maps `addr₁, addr₂ : Fin 32 → Nat` are conflict-equivalent for width `w`
    whenever they induce the same bank-collision relation AND the same 32-bit word-broadcast
    relation across all lanes and word offsets. -/
def NvidiaRelConflictEquiv (w : AccessWidth) (addr₁ addr₂ : Fin 32 → Nat) : Prop :=
  (∀ (l₁ l₂ : Fin 32) (j₁ j₂ : Fin w.wordsPerLane),
    bankOf (addr₁ l₁) j₁.val = bankOf (addr₁ l₂) j₂.val ↔
      bankOf (addr₂ l₁) j₁.val = bankOf (addr₂ l₂) j₂.val) ∧
  (∀ (l₁ l₂ : Fin 32) (j₁ j₂ : Fin w.wordsPerLane),
    wordAddr (addr₁ l₁) j₁.val = wordAddr (addr₁ l₂) j₂.val ↔
      wordAddr (addr₂ l₁) j₁.val = wordAddr (addr₂ l₂) j₂.val)

/-- **Unified Abstraction-Preservation Theorem (NVIDIA Masked):**
    Any address transformation satisfying `NvidiaRelConflictEquiv` preserves
    `MaskedBankConflictFree` identically across all access kinds (`load`/`store`/`atomic`),
    widths, and predicate masks (including Hopper `allQuadsLe2` compaction). -/
theorem maskedBankConflictFree_iff_of_relEquiv (kind : AccessKind) (w : AccessWidth)
    (mask : Nat) (addr₁ addr₂ : Fin 32 → Nat)
    (hrel : NvidiaRelConflictEquiv w addr₁ addr₂) :
    MaskedBankConflictFree kind w mask addr₁ ↔ MaskedBankConflictFree kind w mask addr₂ := by
  rcases hrel with ⟨hbank, hword⟩
  cases kind with
  | load | store =>
      constructor
      · intro h p k₁ k₂ j₁ j₂ ha₁ ha₂ hb
        exact (hword _ _ j₁ j₂).mp (h p k₁ k₂ j₁ j₂ ha₁ ha₂ ((hbank _ _ j₁ j₂).mpr hb))
      · intro h p k₁ k₂ j₁ j₂ ha₁ ha₂ hb
        exact (hword _ _ j₁ j₂).mpr (h p k₁ k₂ j₁ j₂ ha₁ ha₂ ((hbank _ _ j₁ j₂).mp hb))
  | atomic =>
      constructor
      · intro h p k₁ k₂ j₁ j₂ ha₁ ha₂ hb
        exact h p k₁ k₂ j₁ j₂ ha₁ ha₂ ((hbank _ _ j₁ j₂).mpr hb)
      · intro h p k₁ k₂ j₁ j₂ ha₁ ha₂ hb
        exact h p k₁ k₂ j₁ j₂ ha₁ ha₂ ((hbank _ _ j₁ j₂).mp hb)

/-- **Unified Abstraction-Preservation Theorem (NVIDIA Compacted):**
    `NvidiaRelConflictEquiv` likewise preserves conservative `CompactedBankConflictFree`. -/
theorem compactedBankConflictFree_iff_of_relEquiv (kind : AccessKind) (w : AccessWidth)
    (mask : Nat) (addr₁ addr₂ : Fin 32 → Nat)
    (hrel : NvidiaRelConflictEquiv w addr₁ addr₂) :
    CompactedBankConflictFree kind w mask addr₁ ↔ CompactedBankConflictFree kind w mask addr₂ := by
  rcases hrel with ⟨hbank, hword⟩
  cases kind with
  | load | store =>
      constructor
      · intro h p k₁ k₂ j₁ j₂ ha₁ ha₂ hb
        exact (hword _ _ j₁ j₂).mp (h p k₁ k₂ j₁ j₂ ha₁ ha₂ ((hbank _ _ j₁ j₂).mpr hb))
      · intro h p k₁ k₂ j₁ j₂ ha₁ ha₂ hb
        exact (hword _ _ j₁ j₂).mpr (h p k₁ k₂ j₁ j₂ ha₁ ha₂ ((hbank _ _ j₁ j₂).mp hb))
  | atomic =>
      constructor
      · intro h p k₁ k₂ j₁ j₂ ha₁ ha₂ hb
        exact h p k₁ k₂ j₁ j₂ ha₁ ha₂ ((hbank _ _ j₁ j₂).mpr hb)
      · intro h p k₁ k₂ j₁ j₂ ha₁ ha₂ hb
        exact h p k₁ k₂ j₁ j₂ ha₁ ha₂ ((hbank _ _ j₁ j₂).mp hb)

/-- **Corollary 1 (General 4-Byte Uniform Word-Shift / Bank-Rotation Invariance):**
    ANY lane-uniform multiple-of-4 byte shift (`shift % 4 = 0`, even when `shift % 128 ≠ 0`
    rotates absolute bank indices!) satisfies `NvidiaRelConflictEquiv`, hence preserves both
    `MaskedBankConflictFree` and `CompactedBankConflictFree` identically. -/
theorem nvidiaRelConflictEquiv_add_wordAligned (w : AccessWidth) (addr : Fin 32 → Nat)
    (shift : Nat) (halign : shift % 4 = 0) :
    NvidiaRelConflictEquiv w (fun l => addr l + shift) addr := by
  refine ⟨?_, ?_⟩
  · intro l₁ l₂ j₁ j₂
    dsimp only
    unfold bankOf wordAddr numBanks bankWidthBytes
    omega
  · intro l₁ l₂ j₁ j₂
    dsimp only
    unfold wordAddr bankWidthBytes
    omega

theorem maskedBankConflictFree_add_wordAligned (kind : AccessKind) (w : AccessWidth)
    (mask : Nat) (addr : Fin 32 → Nat) (shift : Nat) (halign : shift % 4 = 0) :
    MaskedBankConflictFree kind w mask (fun l => addr l + shift) ↔
      MaskedBankConflictFree kind w mask addr :=
  maskedBankConflictFree_iff_of_relEquiv kind w mask _ _
    (nvidiaRelConflictEquiv_add_wordAligned w addr shift halign)

/-- **Corollary 2 (Generalized Swizzle-Window Lifting down to `W ≥ 2`):**
    Via bank-rotation invariance (`4 ∣ 2^W`), swizzle-window aligned-base lifting holds for
    EVERY swizzle with window `W = M + B + |S| ≥ 2` (not just `W ≥ 7`!), across all kinds
    and predicate masks. -/
theorem maskedBankConflictFree_swizzled_add_aligned_rel (kind : AccessKind) (w : AccessWidth)
    (mask : Nat) (sw : Swizzle) (base : Nat) (addr : Fin 32 → Nat)
    (hwin : sw.M + sw.B + sw.S.natAbs ≥ 2)
    (hbase : base % 2 ^ (sw.M + sw.B + sw.S.natAbs) = 0)
    (haddr : ∀ l, addr l < 2 ^ (sw.M + sw.B + sw.S.natAbs)) :
    MaskedBankConflictFree kind w mask (fun l => sw.applyNat (base + addr l)) ↔
      MaskedBankConflictFree kind w mask (fun l => sw.applyNat (addr l)) := by
  have hspan : sw.spanSize = 2 ^ (sw.M + sw.B + sw.S.natAbs) := by
    unfold Swizzle.spanSize Swizzle.windowBits
    simp [Nat.shiftLeft_eq]
  have hcomm : (fun l => sw.applyNat (base + addr l)) = (fun l => sw.applyNat (addr l) + base) := by
    funext l
    rw [swizzle_applyNat_add_aligned sw base (addr l) (hspan ▸ hbase) (hspan ▸ haddr l), Nat.add_comm]
  rw [hcomm]
  have h4 : base % 4 = 0 := by
    have hdvd : 2 ^ 2 ∣ 2 ^ (sw.M + sw.B + sw.S.natAbs) := pow2_dvd_pow2 hwin
    exact Nat.mod_eq_zero_of_dvd (Nat.dvd_trans hdvd (Nat.dvd_of_mod_eq_zero hbase))
  exact maskedBankConflictFree_add_wordAligned kind w mask _ base h4

/-- Exact relational equivalence criterion for AMD CDNA3/CDNA4 LDS bank-conflict preservation
    (covering both `C_base = 1` pairwise, CDNA3/CDNA4 `b128` `C_base = 2` triple-word paths,
    and CDNA4 read-only 64-bank datapath asymmetry). -/
def AmdRelConflictEquiv (arch : AmdGpuArch) (kind : AccessKind) (w : AmdLdsWidth)
    (addr₁ addr₂ : Fin 64 → Nat) : Prop :=
  (∀ (l₁ l₂ : Fin 64) (j₁ j₂ : Fin w.wordsPerLane),
    amdBankOfWK arch kind w (addr₁ l₁) j₁.val = amdBankOfWK arch kind w (addr₁ l₂) j₂.val ↔
      amdBankOfWK arch kind w (addr₂ l₁) j₁.val = amdBankOfWK arch kind w (addr₂ l₂) j₂.val) ∧
  (∀ (l₁ l₂ : Fin 64) (j₁ j₂ : Fin w.wordsPerLane),
    amdWordAddr (addr₁ l₁) j₁.val = amdWordAddr (addr₁ l₂) j₂.val ↔
      amdWordAddr (addr₂ l₁) j₁.val = amdWordAddr (addr₂ l₂) j₂.val)

/-- **Unified Abstraction-Preservation Theorem (AMD CDNA3/CDNA4 Masked):**
    `AmdRelConflictEquiv` preserves `MaskedAmdLdsConflictFree` across both CDNA3 and CDNA4
    (including asymmetric 32-bank and 64-bank read/write paths and `C_base = 2` triple-word paths). -/
theorem maskedAmdLdsConflictFree_iff_of_relEquiv (arch : AmdGpuArch) (kind : AccessKind)
    (w : AmdLdsWidth) (mask : Nat) (addr₁ addr₂ : Fin 64 → Nat)
    (hrel : AmdRelConflictEquiv arch kind w addr₁ addr₂) :
    MaskedAmdLdsConflictFree arch kind w mask addr₁ ↔
      MaskedAmdLdsConflictFree arch kind w mask addr₂ := by
  rcases hrel with ⟨hbank, hword⟩
  have hkey : ∀ (l₁ l₂ : Fin 64) (k₁ k₂ : Fin (w.lanesPerPhaseK arch kind)) (j₁ j₂ : Fin w.wordsPerLane),
      amdWordKey arch kind w (addr₁ l₁) k₁.val j₁.val = amdWordKey arch kind w (addr₁ l₂) k₂.val j₂.val ↔
        amdWordKey arch kind w (addr₂ l₁) k₁.val j₁.val = amdWordKey arch kind w (addr₂ l₂) k₂.val j₂.val := by
    intro l₁ l₂ k₁ k₂ j₁ j₂
    have hbg1 : amdBroadcastGroup arch kind w k₁.val < 2 := by
      cases arch <;> cases kind <;> cases w <;>
        (have := k₁.isLt; simp only [amdBroadcastGroup, AmdLdsWidth.lanesPerPhaseK, AmdLdsWidth.lanesPerPhase, AmdGpuArch.effective] at *; omega)
    have hbg2 : amdBroadcastGroup arch kind w k₂.val < 2 := by
      cases arch <;> cases kind <;> cases w <;>
        (have := k₂.isLt; simp only [amdBroadcastGroup, AmdLdsWidth.lanesPerPhaseK, AmdLdsWidth.lanesPerPhase, AmdGpuArch.effective] at *; omega)
    have hw := hword l₁ l₂ j₁ j₂
    unfold amdWordKey
    omega
  cases kind with
  | atomic =>
      constructor
      · intro h p k₁ k₂ j₁ j₂ ha₁ ha₂ hb
        exact h p k₁ k₂ j₁ j₂ ha₁ ha₂ ((hbank _ _ j₁ j₂).mpr hb)
      · intro h p k₁ k₂ j₁ j₂ ha₁ ha₂ hb
        exact h p k₁ k₂ j₁ j₂ ha₁ ha₂ ((hbank _ _ j₁ j₂).mp hb)
  | load =>
      unfold MaskedAmdLdsConflictFree MaskedAmdPhaseConflictFree
      by_cases hbase : w.baselineCyclesK arch .load = 1
      · simp only [hbase, ↓reduceIte]
        constructor
        · intro h p k₁ k₂ j₁ j₂ ha₁ ha₂ hb
          exact (hkey _ _ k₁ k₂ j₁ j₂).mp (h p k₁ k₂ j₁ j₂ ha₁ ha₂ ((hbank _ _ j₁ j₂).mpr hb))
        · intro h p k₁ k₂ j₁ j₂ ha₁ ha₂ hb
          exact (hkey _ _ k₁ k₂ j₁ j₂).mpr (h p k₁ k₂ j₁ j₂ ha₁ ha₂ ((hbank _ _ j₁ j₂).mp hb))
      · simp only [hbase, ↓reduceIte]
        constructor
        · intro h p k₁ k₂ k₃ j₁ j₂ j₃ ha₁ ha₂ ha₃ hb₁₂ hb₁₃
          have h12' := (hbank _ _ j₁ j₂).mpr hb₁₂
          have h13' := (hbank _ _ j₂ j₃).mpr hb₁₃
          rcases h p k₁ k₂ k₃ j₁ j₂ j₃ ha₁ ha₂ ha₃ h12' h13' with h1 | h2 | h3
          · exact Or.inl ((hkey _ _ k₁ k₂ j₁ j₂).mp h1)
          · exact Or.inr (Or.inl ((hkey _ _ k₁ k₃ j₁ j₃).mp h2))
          · exact Or.inr (Or.inr ((hkey _ _ k₂ k₃ j₂ j₃).mp h3))
        · intro h p k₁ k₂ k₃ j₁ j₂ j₃ ha₁ ha₂ ha₃ hb₁₂ hb₁₃
          have h12' := (hbank _ _ j₁ j₂).mp hb₁₂
          have h13' := (hbank _ _ j₂ j₃).mp hb₁₃
          rcases h p k₁ k₂ k₃ j₁ j₂ j₃ ha₁ ha₂ ha₃ h12' h13' with h1 | h2 | h3
          · exact Or.inl ((hkey _ _ k₁ k₂ j₁ j₂).mpr h1)
          · exact Or.inr (Or.inl ((hkey _ _ k₁ k₃ j₁ j₃).mpr h2))
          · exact Or.inr (Or.inr ((hkey _ _ k₂ k₃ j₂ j₃).mpr h3))
  | store =>
      unfold MaskedAmdLdsConflictFree MaskedAmdPhaseConflictFree
      by_cases hbase : w.baselineCyclesK arch .store = 1
      · simp only [hbase, ↓reduceIte]
        constructor
        · intro h p k₁ k₂ j₁ j₂ ha₁ ha₂ hb
          exact (hkey _ _ k₁ k₂ j₁ j₂).mp (h p k₁ k₂ j₁ j₂ ha₁ ha₂ ((hbank _ _ j₁ j₂).mpr hb))
        · intro h p k₁ k₂ j₁ j₂ ha₁ ha₂ hb
          exact (hkey _ _ k₁ k₂ j₁ j₂).mpr (h p k₁ k₂ j₁ j₂ ha₁ ha₂ ((hbank _ _ j₁ j₂).mp hb))
      · simp only [hbase, ↓reduceIte]
        constructor
        · intro h p k₁ k₂ k₃ j₁ j₂ j₃ ha₁ ha₂ ha₃ hb₁₂ hb₁₃
          have h12' := (hbank _ _ j₁ j₂).mpr hb₁₂
          have h13' := (hbank _ _ j₂ j₃).mpr hb₁₃
          rcases h p k₁ k₂ k₃ j₁ j₂ j₃ ha₁ ha₂ ha₃ h12' h13' with h1 | h2 | h3
          · exact Or.inl ((hkey _ _ k₁ k₂ j₁ j₂).mp h1)
          · exact Or.inr (Or.inl ((hkey _ _ k₁ k₃ j₁ j₃).mp h2))
          · exact Or.inr (Or.inr ((hkey _ _ k₂ k₃ j₂ j₃).mp h3))
        · intro h p k₁ k₂ k₃ j₁ j₂ j₃ ha₁ ha₂ ha₃ hb₁₂ hb₁₃
          have h12' := (hbank _ _ j₁ j₂).mp hb₁₂
          have h13' := (hbank _ _ j₂ j₃).mp hb₁₃
          rcases h p k₁ k₂ k₃ j₁ j₂ j₃ ha₁ ha₂ ha₃ h12' h13' with h1 | h2 | h3
          · exact Or.inl ((hkey _ _ k₁ k₂ j₁ j₂).mpr h1)
          · exact Or.inr (Or.inl ((hkey _ _ k₁ k₃ j₁ j₃).mpr h2))
          · exact Or.inr (Or.inr ((hkey _ _ k₂ k₃ j₂ j₃).mpr h3))

theorem maskedAmdLdsConflictFree_add_wordAligned (arch : AmdGpuArch) (kind : AccessKind)
    (w : AmdLdsWidth) (mask : Nat) (addr : Fin 64 → Nat) (shift : Nat)
    (halign : shift % 4 = 0) :
    MaskedAmdLdsConflictFree arch kind w mask (fun l => addr l + shift) ↔
      MaskedAmdLdsConflictFree arch kind w mask addr := by
  apply maskedAmdLdsConflictFree_iff_of_relEquiv
  refine ⟨?_, ?_⟩
  · intro l₁ l₂ j₁ j₂
    dsimp only
    unfold amdBankOfWK amdWordAddr
    cases arch <;> cases kind <;> cases w <;>
      simp only [AmdLdsWidth.effectiveBanksK, AmdLdsWidth.effectiveBanks, AmdGpuArch.effective] <;> omega
  · intro l₁ l₂ j₁ j₂
    dsimp only
    unfold amdWordAddr
    omega

/-- 32-bit wrapped 128B-aligned shift invariance under non-overflow (`addr l + shift < 2^32`). -/
theorem maskedBankConflictFree_add_mod32_aligned128 (kind : AccessKind) (w : AccessWidth)
    (mask : Nat) (addr : Fin 32 → Nat) (shift : Nat)
    (halign : shift % 128 = 0)
    (hnowrap : ∀ l, addr l + shift < 2 ^ 32) :
    MaskedBankConflictFree kind w mask (fun l => (addr l + shift) % 2 ^ 32) ↔
      MaskedBankConflictFree kind w mask addr := by
  have hfun : (fun l => (addr l + shift) % 2 ^ 32) = (fun l => addr l + shift) := by
    funext l; exact Nat.mod_eq_of_lt (hnowrap l)
  rw [hfun]
  exact maskedBankConflictFree_add_aligned128 kind w mask addr shift halign

/-- Unconditional 32-bit wrap-safe 128B-aligned shift invariance for single-word widths
    (`b8`, `b16`, `b32`, where `w.wordsPerLane = 1`). -/
theorem maskedBankConflictFree_add_mod32_singleWord (kind : AccessKind) (w : AccessWidth)
    (mask : Nat) (addr : Fin 32 → Nat) (shift : Nat)
    (hw : w.wordsPerLane = 1)
    (halign : shift % 128 = 0)
    (hlt : ∀ l, addr l < 2 ^ 32) :
    MaskedBankConflictFree kind w mask (fun l => (addr l + shift) % 2 ^ 32) ↔
      MaskedBankConflictFree kind w mask addr := by
  have hbank : ∀ a, bankOf ((a + shift) % 2 ^ 32) 0 = bankOf a 0 := by
    intro a
    unfold bankOf wordAddr numBanks bankWidthBytes
    omega
  have hword : ∀ a1 a2, a1 < 2 ^ 32 → a2 < 2 ^ 32 →
      (wordAddr ((a1 + shift) % 2 ^ 32) 0 = wordAddr ((a2 + shift) % 2 ^ 32) 0 ↔
       wordAddr a1 0 = wordAddr a2 0) := by
    intro a1 a2 h1 h2
    unfold wordAddr bankWidthBytes
    omega
  cases kind with
  | load | store =>
      constructor
      · intro h p k1 k2 j1 j2 ha1 ha2 hb
        have hj1 : j1.val = 0 := by have := j1.isLt; omega
        have hj2 : j2.val = 0 := by have := j2.isLt; omega
        rw [hj1, hj2] at hb ⊢
        have hb' : bankOf ((addr (w.effPhaseLane _ mask p k1) + shift) % 2 ^ 32) 0 =
                   bankOf ((addr (w.effPhaseLane _ mask p k2) + shift) % 2 ^ 32) 0 := by
          rw [hbank, hbank]; exact hb
        have hw' := h p k1 k2 j1 j2 ha1 ha2 (by simpa [hj1, hj2] using hb')
        rw [hj1, hj2] at hw'
        exact (hword _ _ (hlt _) (hlt _)).mp hw'
      · intro h p k1 k2 j1 j2 ha1 ha2 hb
        have hj1 : j1.val = 0 := by have := j1.isLt; omega
        have hj2 : j2.val = 0 := by have := j2.isLt; omega
        rw [hj1, hj2] at hb ⊢
        rw [hbank, hbank] at hb
        have hw' := h p k1 k2 j1 j2 ha1 ha2 (by simpa [hj1, hj2] using hb)
        rw [hj1, hj2] at hw'
        exact (hword _ _ (hlt _) (hlt _)).mpr hw'
  | atomic =>
      constructor
      · intro h p k1 k2 j1 j2 ha1 ha2 hb
        have hj1 : j1.val = 0 := by have := j1.isLt; omega
        have hj2 : j2.val = 0 := by have := j2.isLt; omega
        rw [hj1, hj2] at hb
        have hb' : bankOf ((addr (w.effPhaseLane _ mask p k1) + shift) % 2 ^ 32) 0 =
                   bankOf ((addr (w.effPhaseLane _ mask p k2) + shift) % 2 ^ 32) 0 := by
          rw [hbank, hbank]; exact hb
        exact h p k1 k2 j1 j2 ha1 ha2 (by simpa [hj1, hj2] using hb')
      · intro h p k1 k2 j1 j2 ha1 ha2 hb
        have hj1 : j1.val = 0 := by have := j1.isLt; omega
        have hj2 : j2.val = 0 := by have := j2.isLt; omega
        rw [hj1, hj2] at hb
        rw [hbank, hbank] at hb
        exact h p k1 k2 j1 j2 ha1 ha2 (by simpa [hj1, hj2] using hb)

theorem ptxSiteAddrFn_add_shift (v : LaneVec32) (base : UInt32) (off : Int) (l : Fin 32) :
    ptxSiteAddrFn (fun i => v i + base) off l = (ptxSiteAddrFn v off l + base.toNat) % 2 ^ 32 := by
  unfold ptxSiteAddrFn
  dsimp only
  rw [UInt32.toNat_add]
  generalize (off % (0x100000000 : Int)).toNat = offU
  omega

theorem maskedBankConflictFree_ptxSite_shifted (kind : AccessKind) (w : AccessWidth)
    (mask : Nat) (v : LaneVec32) (off : Int) (base : UInt32)
    (halign : base.toNat % 128 = 0)
    (hbase : base.toNat < 2 ^ 31)
    (hsite : ∀ l, ptxSiteAddrFn v off l < 2 ^ 31) :
    MaskedBankConflictFree kind w mask (ptxSiteAddrFn (fun l => v l + base) off) ↔
      MaskedBankConflictFree kind w mask (ptxSiteAddrFn v off) := by
  have hfun : ptxSiteAddrFn (fun l => v l + base) off =
      fun l => (ptxSiteAddrFn v off l + base.toNat) % 2 ^ 32 := by
    funext l; exact ptxSiteAddrFn_add_shift v base off l
  rw [hfun]
  exact maskedBankConflictFree_add_mod32_aligned128 kind w mask (ptxSiteAddrFn v off) base.toNat
    halign (fun l => by have := hsite l; omega)

theorem compactedBankConflictFree_ptxSite_shifted (kind : AccessKind) (w : AccessWidth)
    (mask : Nat) (v : LaneVec32) (off : Int) (base : UInt32)
    (halign : base.toNat % 128 = 0)
    (hbase : base.toNat < 2 ^ 31)
    (hsite : ∀ l, ptxSiteAddrFn v off l < 2 ^ 31) :
    CompactedBankConflictFree kind w mask (ptxSiteAddrFn (fun l => v l + base) off) ↔
      CompactedBankConflictFree kind w mask (ptxSiteAddrFn v off) := by
  have hfun : ptxSiteAddrFn (fun l => v l + base) off =
      fun l => ptxSiteAddrFn v off l + base.toNat := by
    funext l
    rw [ptxSiteAddrFn_add_shift, Nat.mod_eq_of_lt (by have := hsite l; omega)]
  rw [hfun]
  exact compactedBankConflictFree_add_aligned128 kind w mask (ptxSiteAddrFn v off) base.toNat halign

/-! #### AMD CDNA3 + CDNA4 Unified 256B Shift & Dual-Offset Invariance -/

theorem maskedAmdLdsConflictFree_add_aligned256 (arch : AmdGpuArch) (kind : AccessKind)
    (w : AmdLdsWidth) (mask : Nat) (addr : Fin 64 → Nat) (baseOff : Nat)
    (halign : baseOff % 256 = 0) :
    MaskedAmdLdsConflictFree arch kind w mask (fun l => addr l + baseOff) ↔
      MaskedAmdLdsConflictFree arch kind w mask addr := by
  have hfun : (fun l => addr l + baseOff) = (fun l => addr l + 256 * (baseOff / 256)) := by
    funext l; omega
  rw [hfun]
  exact maskedAmdLdsConflictFree_add_const_mul_256 arch kind w mask addr (baseOff / 256)

/-- Mask monotonicity for dual-offset AMDGPU `ds_read2*`/`ds_write2*`. -/
theorem maskedAmdDualLdsConflictFree_mono (arch : AmdGpuArch) (kind : AccessKind)
    (w : AmdLdsWidth) (m1 m2 : Nat) (addr0 addr1 : Fin 64 → Nat)
    (hsub : ∀ l : Fin 64, laneActive64 m1 l = true → laneActive64 m2 l = true)
    (h : MaskedAmdDualLdsConflictFree arch kind w m2 addr0 addr1) :
    MaskedAmdDualLdsConflictFree arch kind w m1 addr0 addr1 :=
  ⟨maskedAmdLdsConflictFree_mono .cdna3 kind w m1 m2 addr0 hsub h.1,
   maskedAmdLdsConflictFree_mono .cdna3 kind w m1 m2 addr1 hsub h.2⟩

/-- Empty `EXEC` (`mask = 0`) is always conflict-free for dual-offset `ds_read2*`/`ds_write2*`. -/
theorem maskedAmdDualLdsConflictFree_empty (arch : AmdGpuArch) (kind : AccessKind)
    (w : AmdLdsWidth) (addr0 addr1 : Fin 64 → Nat) :
    MaskedAmdDualLdsConflictFree arch kind w 0 addr0 addr1 :=
  ⟨maskedAmdLdsConflictFree_empty .cdna3 kind w addr0,
   maskedAmdLdsConflictFree_empty .cdna3 kind w addr1⟩

/-- Unified 256B shift invariance for dual-offset `ds_read2*`/`ds_write2*` on CDNA3 & CDNA4. -/
theorem maskedAmdDualLdsConflictFree_add_const_mul_256 (arch : AmdGpuArch) (kind : AccessKind)
    (w : AmdLdsWidth) (mask : Nat) (addr0 addr1 : Fin 64 → Nat) (c : Nat) :
    MaskedAmdDualLdsConflictFree arch kind w mask
      (fun l => addr0 l + 256 * c) (fun l => addr1 l + 256 * c) ↔
      MaskedAmdDualLdsConflictFree arch kind w mask addr0 addr1 := by
  unfold MaskedAmdDualLdsConflictFree
  rw [maskedAmdLdsConflictFree_add_const_mul_256, maskedAmdLdsConflictFree_add_const_mul_256]

theorem maskedAmdDualLdsConflictFree_add_aligned256 (arch : AmdGpuArch) (kind : AccessKind)
    (w : AmdLdsWidth) (mask : Nat) (addr0 addr1 : Fin 64 → Nat) (baseOff : Nat)
    (halign : baseOff % 256 = 0) :
    MaskedAmdDualLdsConflictFree arch kind w mask
      (fun l => addr0 l + baseOff) (fun l => addr1 l + baseOff) ↔
      MaskedAmdDualLdsConflictFree arch kind w mask addr0 addr1 := by
  have hfun0 : (fun l => addr0 l + baseOff) = (fun l => addr0 l + 256 * (baseOff / 256)) := by
    funext l; omega
  have hfun1 : (fun l => addr1 l + baseOff) = (fun l => addr1 l + 256 * (baseOff / 256)) := by
    funext l; omega
  rw [hfun0, hfun1]
  exact maskedAmdDualLdsConflictFree_add_const_mul_256 arch kind w mask addr0 addr1 (baseOff / 256)

theorem amdSiteAddrFn_add_shift (v : LaneVec64) (base : UInt32) (off : Nat) (l : Fin 64) :
    amdSiteAddrFn (fun i => v i + base) off l = (amdSiteAddrFn v off l + base.toNat) % 2 ^ 32 := by
  unfold amdSiteAddrFn
  dsimp only
  rw [UInt32.toNat_add]
  omega

theorem maskedAmdLdsConflictFree_amdSite_shifted (arch : AmdGpuArch) (kind : AccessKind)
    (w : AmdLdsWidth) (mask : Nat) (v : LaneVec64) (off : Nat) (base : UInt32)
    (halign : base.toNat % 256 = 0)
    (hbase : base.toNat < 2 ^ 31)
    (hsite : ∀ l, amdSiteAddrFn v off l < 2 ^ 31) :
    MaskedAmdLdsConflictFree arch kind w mask (amdSiteAddrFn (fun l => v l + base) off) ↔
      MaskedAmdLdsConflictFree arch kind w mask (amdSiteAddrFn v off) := by
  have hfun : amdSiteAddrFn (fun l => v l + base) off =
      fun l => amdSiteAddrFn v off l + base.toNat := by
    funext l
    rw [amdSiteAddrFn_add_shift, Nat.mod_eq_of_lt (by have := hsite l; omega)]
  rw [hfun]
  exact maskedAmdLdsConflictFree_add_aligned256 arch kind w mask (amdSiteAddrFn v off) base.toNat halign

theorem maskedAmdDualLdsConflictFree_amdSite_shifted (arch : AmdGpuArch) (kind : AccessKind)
    (w : AmdLdsWidth) (mask : Nat) (v : LaneVec64) (o0 o1 : Nat) (base : UInt32)
    (halign : base.toNat % 256 = 0)
    (hbase : base.toNat < 2 ^ 31)
    (hsite0 : ∀ l, amdSiteAddrFn v o0 l < 2 ^ 31)
    (hsite1 : ∀ l, amdSiteAddrFn v o1 l < 2 ^ 31) :
    MaskedAmdDualLdsConflictFree arch kind w mask
      (amdSiteAddrFn (fun l => v l + base) o0) (amdSiteAddrFn (fun l => v l + base) o1) ↔
      MaskedAmdDualLdsConflictFree arch kind w mask
        (amdSiteAddrFn v o0) (amdSiteAddrFn v o1) := by
  have hfun0 : amdSiteAddrFn (fun l => v l + base) o0 =
      fun l => amdSiteAddrFn v o0 l + base.toNat := by
    funext l
    rw [amdSiteAddrFn_add_shift, Nat.mod_eq_of_lt (by have := hsite0 l; omega)]
  have hfun1 : amdSiteAddrFn (fun l => v l + base) o1 =
      fun l => amdSiteAddrFn v o1 l + base.toNat := by
    funext l
    rw [amdSiteAddrFn_add_shift, Nat.mod_eq_of_lt (by have := hsite1 l; omega)]
  rw [hfun0, hfun1]
  exact maskedAmdDualLdsConflictFree_add_aligned256 arch kind w mask
    (amdSiteAddrFn v o0) (amdSiteAddrFn v o1) base.toNat halign

/-! ### 2. Abstract Value Domain & Single-Lane Mask Predicates -/

/-- Abstract lane-vector domain tracking exact concrete values, lane-uniform `base`-shifted
    values (`v l + base`), arbitrary lane-uniform values (`∃ u, ∀ l, d l = u`), or `top` (unknown). -/
inductive AbsLaneVal (n : Nat) where
  | exact (v : Fin n → UInt32)
  | shifted (v : Fin n → UInt32)
  | uniform
  | top

/-- Concretization of an abstract lane vector against an arbitrary runtime base `base : UInt32`. -/
def AbsLaneVal.Concretizes {n : Nat} (base : UInt32) :
    AbsLaneVal n → Option (Fin n → UInt32) → Prop
  | .exact v,   some d => ∀ l : Fin n, d l = v l
  | .shifted v, some d => ∀ l : Fin n, d l = v l + base
  | .uniform,   some d => ∃ u : UInt32, ∀ l : Fin n, d l = u
  | .top,       _      => True
  | _,          none   => False

/-- Check whether every lane of `v` holds the same constant `UInt32`. -/
def isConstLaneVec {n : Nat} (v : Fin n → UInt32) : Bool :=
  match n with
  | 0 => true
  | _ + 1 => (List.finRange _).all fun l => v l == v ⟨0, Nat.zero_lt_succ _⟩

theorem isConstLaneVec_sound {n : Nat} (v : Fin n → UInt32) (h : isConstLaneVec v = true) :
    ∃ u : UInt32, ∀ l : Fin n, v l = u := by
  cases n with
  | zero => exact ⟨0, fun l => Fin.elim0 l⟩
  | succ m =>
      unfold isConstLaneVec at h
      simp only [List.all_eq_true, List.mem_finRange, beq_iff_eq, forall_const] at h
      exact ⟨v ⟨0, Nat.zero_lt_succ m⟩, h⟩

theorem maskedBankConflictFreeC_const (kind : AccessKind) (w : AccessWidth) (compacts : Bool)
    (hkind : kind ≠ .atomic) (mask : Nat) (u : Nat) :
    MaskedBankConflictFreeC kind w compacts mask (fun _ => u) := by
  unfold MaskedBankConflictFreeC MaskedPhaseConflictFreeC
  intro p
  cases kind with
  | atomic => exact absurd rfl hkind
  | load | store =>
      intro k1 k2 j1 j2 _ _ hbank
      have hwpl : w.wordsPerLane ≤ 8 := by cases w <;> decide
      have hj1 : j1.val < 8 := Nat.lt_of_lt_of_le j1.isLt hwpl
      have hj2 : j2.val < 8 := Nat.lt_of_lt_of_le j2.isLt hwpl
      dsimp only [bankOf, wordAddr, bankWidthBytes, numBanks] at hbank ⊢
      omega

private theorem AbsLaneVal.concretizes_uniform_indep {n : Nat} (b1 b2 : UInt32)
    (d : Option (Fin n → UInt32)) :
    (AbsLaneVal.uniform (n := n)).Concretizes b1 d → (AbsLaneVal.uniform (n := n)).Concretizes b2 d := by
  cases d <;> exact id

private theorem AbsLaneVal.concretizes_exact_indep {n : Nat} (b1 b2 : UInt32)
    (v : Fin n → UInt32) (d : Option (Fin n → UInt32)) :
    (AbsLaneVal.exact v).Concretizes b1 d → (AbsLaneVal.exact v).Concretizes b2 d := by
  cases d <;> exact id

/-- Check whether every lane of `v` is strictly less than `2 ^ k`. -/
def allLtPow2 {n : Nat} (k : Nat) (v : Fin n → UInt32) : Bool :=
  (List.finRange n).all fun l => decide ((v l).toNat < 2 ^ k)

theorem allLtPow2_eq_true_iff {n : Nat} (k : Nat) (v : Fin n → UInt32) :
    allLtPow2 k v = true ↔ ∀ l : Fin n, (v l).toNat < 2 ^ k := by
  unfold allLtPow2
  simp [List.all_eq_true, List.mem_finRange]

/-- Fast `O(32)` check that a 32-bit predicate mask activates at most one warp lane (`0` or `1 <<< c`). -/
def isAtMostOneLane32 (mask : Nat) : Bool :=
  let m := mask &&& fullWarpMask32
  m == 0 || (List.finRange 32).any (fun c => m == (1 <<< c.val))

theorem laneActive32_and_full (mask : Nat) (l : Fin 32) :
    laneActive32 (mask &&& fullWarpMask32) l = laneActive32 mask l := by
  unfold laneActive32
  rw [Nat.testBit_and]
  have hf : fullWarpMask32.testBit l.val = true := laneActive32_full l
  simp [hf]

theorem maskedBankConflictFree_of_isAtMostOneLane32 (kind : AccessKind) (w : AccessWidth)
    (mask : Nat) (addr : Fin 32 → Nat) (h : isAtMostOneLane32 mask = true) :
    MaskedBankConflictFree kind w mask addr := by
  have hcongr : MaskedBankConflictFree kind w (mask &&& fullWarpMask32) addr →
      MaskedBankConflictFree kind w mask addr :=
    (maskedBankConflictFree_congr_mask kind w mask (mask &&& fullWarpMask32) addr
      (fun l => (laneActive32_and_full mask l).symm)).mpr
  apply hcongr
  unfold isAtMostOneLane32 at h
  simp only [Bool.or_eq_true, beq_iff_eq, List.any_eq_true, List.mem_finRange, true_and] at h
  rcases h with hz | ⟨c, hc⟩
  · rw [hz]; exact maskedBankConflictFree_empty kind w addr
  · rw [hc]; exact maskedBankConflictFree_single_lane kind w c addr

/-- Fast `O(64)` check that a 64-bit `EXEC` mask activates at most one wavefront lane. -/
def isAtMostOneLane64 (mask : Nat) : Bool :=
  let m := mask &&& fullWaveMask64
  m == 0 || (List.finRange 64).any (fun c => m == (1 <<< c.val))

theorem laneActive64_and_full (mask : Nat) (l : Fin 64) :
    laneActive64 (mask &&& fullWaveMask64) l = laneActive64 mask l := by
  unfold laneActive64
  rw [Nat.testBit_and]
  have hf : fullWaveMask64.testBit l.val = true := laneActive64_full l
  simp [hf]

theorem maskedAmdLdsConflictFree_of_isAtMostOneLane64 (arch : AmdGpuArch) (kind : AccessKind)
    (w : AmdLdsWidth) (mask : Nat) (addr : Fin 64 → Nat) (h : isAtMostOneLane64 mask = true) :
    MaskedAmdLdsConflictFree arch kind w mask addr := by
  have hmono : MaskedAmdLdsConflictFree arch kind w (mask &&& fullWaveMask64) addr →
      MaskedAmdLdsConflictFree arch kind w mask addr :=
    maskedAmdLdsConflictFree_mono arch kind w mask (mask &&& fullWaveMask64) addr
      (fun l hl => by rw [laneActive64_and_full]; exact hl)
  apply hmono
  unfold isAtMostOneLane64 at h
  simp only [Bool.or_eq_true, beq_iff_eq, List.any_eq_true, List.mem_finRange, true_and] at h
  rcases h with hz | ⟨c, hc⟩
  · rw [hz]; exact maskedAmdLdsConflictFree_empty arch kind w addr
  · rw [hc]; exact maskedAmdLdsConflictFree_single_lane arch kind w c addr

theorem maskedAmdDualLdsConflictFree_of_emptyMask64 (arch : AmdGpuArch) (kind : AccessKind)
    (w : AmdLdsWidth) (mask : Nat) (addr0 addr1 : Fin 64 → Nat)
    (h : ((mask &&& fullWaveMask64) == 0) = true) :
    MaskedAmdDualLdsConflictFree arch kind w mask addr0 addr1 := by
  have hz : mask &&& fullWaveMask64 = 0 := beq_iff_eq.mp h
  apply maskedAmdDualLdsConflictFree_mono arch kind w mask (mask &&& fullWaveMask64) addr0 addr1
    (fun l hl => by rw [laneActive64_and_full]; exact hl)
  rw [hz]
  exact maskedAmdDualLdsConflictFree_empty arch kind w addr0 addr1

theorem abs_exact_eq {n : Nat} {v : Fin n → UInt32} {d : Option (Fin n → UInt32)} {base : UInt32}
    (h : (AbsLaneVal.exact v).Concretizes base d) : d = some v := by
  cases d with
  | none => exact False.elim h
  | some dv => exact congrArg some (funext h)

theorem abs_shifted_eq {n : Nat} {v : Fin n → UInt32} {d : Option (Fin n → UInt32)} {base : UInt32}
    (h : (AbsLaneVal.shifted v).Concretizes base d) : d = some (fun l => v l + base) := by
  cases d with
  | none => exact False.elim h
  | some dv => exact congrArg some (funext h)

private theorem abs_band_shifted_exact {n : Nat} (alignBits : Nat) (va vb : Fin n → UInt32) (base : UInt32)
    (hbits : alignBits ≤ 32) (halign : base.toNat % 2 ^ alignBits = 0) :
    (if allLtPow2 alignBits vb then AbsLaneVal.exact (fun l => va l &&& vb l) else .top).Concretizes base
      (some (fun l => (va l + base) &&& vb l)) := by
  by_cases hm : allLtPow2 alignBits vb = true
  · simp only [hm, ite_true]
    have hlt := (allLtPow2_eq_true_iff alignBits vb).mp hm
    exact fun l => uint32_and_add_aligned (va l) (vb l) base alignBits hbits halign (hlt l)
  · simp [hm, AbsLaneVal.Concretizes]

private theorem abs_band_exact_shifted {n : Nat} (alignBits : Nat) (va vb : Fin n → UInt32) (base : UInt32)
    (hbits : alignBits ≤ 32) (halign : base.toNat % 2 ^ alignBits = 0) :
    (if allLtPow2 alignBits va then AbsLaneVal.exact (fun l => va l &&& vb l) else .top).Concretizes base
      (some (fun l => va l &&& (vb l + base))) := by
  have h := abs_band_shifted_exact alignBits vb va base hbits halign
  by_cases hm : allLtPow2 alignBits va = true
  · simp only [hm, ite_true] at h ⊢
    intro l; dsimp only [AbsLaneVal.Concretizes] at h ⊢
    rw [uint32_and_comm (va l), uint32_and_comm (va l) (vb l)]; exact h l
  · simp [hm, AbsLaneVal.Concretizes]

private theorem abs_bxor_shifted_exact {n : Nat} (alignBits : Nat) (va vb : Fin n → UInt32) (base : UInt32)
    (hbits : alignBits ≤ 32) (halign : base.toNat % 2 ^ alignBits = 0) :
    (if allLtPow2 alignBits va && allLtPow2 alignBits vb then AbsLaneVal.shifted (fun l => va l ^^^ vb l) else .top).Concretizes base
      (some (fun l => (va l + base) ^^^ vb l)) := by
  by_cases hm : (allLtPow2 alignBits va && allLtPow2 alignBits vb) = true
  · simp only [hm, ite_true]; rw [Bool.and_eq_true] at hm
    exact fun l => uint32_xor_add_aligned (va l) (vb l) base alignBits hbits halign
      ((allLtPow2_eq_true_iff alignBits va).mp hm.1 l) ((allLtPow2_eq_true_iff alignBits vb).mp hm.2 l)
  · simp [hm, AbsLaneVal.Concretizes]

private theorem abs_bxor_exact_shifted {n : Nat} (alignBits : Nat) (va vb : Fin n → UInt32) (base : UInt32)
    (hbits : alignBits ≤ 32) (halign : base.toNat % 2 ^ alignBits = 0) :
    (if allLtPow2 alignBits va && allLtPow2 alignBits vb then AbsLaneVal.shifted (fun l => va l ^^^ vb l) else .top).Concretizes base
      (some (fun l => va l ^^^ (vb l + base))) := by
  by_cases hm : (allLtPow2 alignBits va && allLtPow2 alignBits vb) = true
  · simp only [hm, ite_true]; rw [Bool.and_eq_true] at hm
    intro l; dsimp only [AbsLaneVal.Concretizes]
    rw [uint32_xor_comm (va l), uint32_xor_comm (va l) (vb l)]
    exact uint32_xor_add_aligned (vb l) (va l) base alignBits hbits halign
      ((allLtPow2_eq_true_iff alignBits vb).mp hm.2 l) ((allLtPow2_eq_true_iff alignBits va).mp hm.1 l)
  · simp [hm, AbsLaneVal.Concretizes]

private theorem abs_bor_shifted_exact {n : Nat} (alignBits : Nat) (va vb : Fin n → UInt32) (base : UInt32)
    (hbits : alignBits ≤ 32) (halign : base.toNat % 2 ^ alignBits = 0) :
    (if allLtPow2 alignBits va && allLtPow2 alignBits vb then AbsLaneVal.shifted (fun l => va l ||| vb l) else .top).Concretizes base
      (some (fun l => (va l + base) ||| vb l)) := by
  by_cases hm : (allLtPow2 alignBits va && allLtPow2 alignBits vb) = true
  · simp only [hm, ite_true]; rw [Bool.and_eq_true] at hm
    exact fun l => uint32_or_add_aligned (va l) (vb l) base alignBits hbits halign
      ((allLtPow2_eq_true_iff alignBits va).mp hm.1 l) ((allLtPow2_eq_true_iff alignBits vb).mp hm.2 l)
  · simp [hm, AbsLaneVal.Concretizes]

private theorem abs_bor_exact_shifted {n : Nat} (alignBits : Nat) (va vb : Fin n → UInt32) (base : UInt32)
    (hbits : alignBits ≤ 32) (halign : base.toNat % 2 ^ alignBits = 0) :
    (if allLtPow2 alignBits va && allLtPow2 alignBits vb then AbsLaneVal.shifted (fun l => va l ||| vb l) else .top).Concretizes base
      (some (fun l => va l ||| (vb l + base))) := by
  by_cases hm : (allLtPow2 alignBits va && allLtPow2 alignBits vb) = true
  · simp only [hm, ite_true]; rw [Bool.and_eq_true] at hm
    intro l; dsimp only [AbsLaneVal.Concretizes]
    rw [uint32_or_comm (va l), uint32_or_comm (va l) (vb l)]
    exact uint32_or_add_aligned (vb l) (va l) base alignBits hbits halign
      ((allLtPow2_eq_true_iff alignBits vb).mp hm.2 l) ((allLtPow2_eq_true_iff alignBits va).mp hm.1 l)
  · simp [hm, AbsLaneVal.Concretizes]

/-! ### 3. Abstract Interpreter & End-to-End Soundness for `PtxInstr` -/

/-- Concretization for abstract PTX predicates (`none` over-approximates any predicate mask). -/
def AbsPredConcretizes : Option Nat → Option Nat → Prop
  | some m, some m' => m' = m
  | some _, none    => False
  | none,   _       => True

theorem abs_pred_some_eq {m : Nat} {dm : Option Nat}
    (h : AbsPredConcretizes (some m) dm) : dm = some m := by
  cases dm with
  | none => exact False.elim h
  | some m' => exact congrArg some h

/-- Abstract transfer function for binary NVPTX ALU instructions over `AbsLaneVal 32`. -/
def evalAbsPtxBinOp (alignBits : Nat) (op : PtxBinOp) (a b : AbsLaneVal 32) : AbsLaneVal 32 :=
  match a, b with
  | .exact va, .exact vb => .exact (fun l => evalPtxBinOp op (va l) (vb l))
  | .shifted va, .exact vb =>
      match op with
      | .add => .shifted (fun l => va l + vb l)
      | .sub => .shifted (fun l => va l - vb l)
      | .band => if allLtPow2 alignBits vb then .exact (fun l => va l &&& vb l) else .top
      | .bxor => if allLtPow2 alignBits va && allLtPow2 alignBits vb
                 then .shifted (fun l => va l ^^^ vb l) else .top
      | .bor  => if allLtPow2 alignBits va && allLtPow2 alignBits vb
                 then .shifted (fun l => va l ||| vb l) else .top
      | _ => .top
  | .exact va, .shifted vb =>
      match op with
      | .add => .shifted (fun l => va l + vb l)
      | .band => if allLtPow2 alignBits va then .exact (fun l => va l &&& vb l) else .top
      | .bxor => if allLtPow2 alignBits va && allLtPow2 alignBits vb
                 then .shifted (fun l => va l ^^^ vb l) else .top
      | .bor  => if allLtPow2 alignBits va && allLtPow2 alignBits vb
                 then .shifted (fun l => va l ||| vb l) else .top
      | _ => .top
  | .shifted va, .shifted vb =>
      match op with
      | .sub => .exact (fun l => va l - vb l)
      | _ => .top
  | .uniform, .uniform => .uniform
  | .uniform, .exact vb => if isConstLaneVec vb then .uniform else .top
  | .exact va, .uniform => if isConstLaneVec va then .uniform else .top
  | .uniform, .shifted vb => if isConstLaneVec vb then .uniform else .top
  | .shifted va, .uniform => if isConstLaneVec va then .uniform else .top
  | _, _ => .top

theorem evalAbsPtxBinOp_sound (alignBits : Nat) (op : PtxBinOp)
    (a b : AbsLaneVal 32) (da db : Option LaneVec32) (base : UInt32)
    (hbits : alignBits ≤ 32)
    (halign : base.toNat % 2 ^ alignBits = 0)
    (ha : a.Concretizes base da) (hb : b.Concretizes base db) :
    (evalAbsPtxBinOp alignBits op a b).Concretizes base
      (match da, db with
       | some va, some vb => some (fun l => evalPtxBinOp op (va l) (vb l))
       | _, _ => none) := by
  cases a with
  | top => cases b <;> simp [evalAbsPtxBinOp, AbsLaneVal.Concretizes]
  | uniform =>
      cases da with
      | none => exact False.elim ha
      | some fda =>
          rcases ha with ⟨ua, hua⟩
          cases b with
          | top => simp [evalAbsPtxBinOp, AbsLaneVal.Concretizes]
          | uniform =>
              cases db with
              | none => exact False.elim hb
              | some fdb =>
                  rcases hb with ⟨ub, hub⟩
                  exact ⟨evalPtxBinOp op ua ub, fun l => by dsimp only; rw [hua l, hub l]⟩
          | exact vb =>
              rcases abs_exact_eq hb with rfl
              by_cases hc : isConstLaneVec vb = true
              · simp only [evalAbsPtxBinOp, hc, ite_true]
                rcases isConstLaneVec_sound vb hc with ⟨ub, hub⟩
                exact ⟨evalPtxBinOp op ua ub, fun l => by dsimp only; rw [hua l, hub l]⟩
              · simp [evalAbsPtxBinOp, hc, AbsLaneVal.Concretizes]
          | shifted vb =>
              rcases abs_shifted_eq hb with rfl
              by_cases hc : isConstLaneVec vb = true
              · simp only [evalAbsPtxBinOp, hc, ite_true]
                rcases isConstLaneVec_sound vb hc with ⟨ub, hub⟩
                exact ⟨evalPtxBinOp op ua (ub + base), fun l => by dsimp only; rw [hua l, hub l]⟩
              · simp [evalAbsPtxBinOp, hc, AbsLaneVal.Concretizes]
  | exact va =>
      rcases abs_exact_eq ha with rfl
      cases b with
      | top => simp [evalAbsPtxBinOp, AbsLaneVal.Concretizes]
      | uniform =>
          cases db with
          | none => exact False.elim hb
          | some fdb =>
              rcases hb with ⟨ub, hub⟩
              by_cases hc : isConstLaneVec va = true
              · simp only [evalAbsPtxBinOp, hc, ite_true]
                rcases isConstLaneVec_sound va hc with ⟨ua, hua⟩
                exact ⟨evalPtxBinOp op ua ub, fun l => by dsimp only; rw [hua l, hub l]⟩
              · simp [evalAbsPtxBinOp, hc, AbsLaneVal.Concretizes]
      | exact vb => rcases abs_exact_eq hb with rfl; exact fun _ => rfl
      | shifted vb =>
          rcases abs_shifted_eq hb with rfl
          cases op with
          | add => exact fun l => (uint32_add_assoc (va l) (vb l) base).symm
          | band => exact abs_band_exact_shifted alignBits va vb base hbits halign
          | bxor => exact abs_bxor_exact_shifted alignBits va vb base hbits halign
          | bor => exact abs_bor_exact_shifted alignBits va vb base hbits halign
          | _ => simp [evalAbsPtxBinOp, AbsLaneVal.Concretizes]
  | shifted va =>
      rcases abs_shifted_eq ha with rfl
      cases b with
      | top => simp [evalAbsPtxBinOp, AbsLaneVal.Concretizes]
      | uniform =>
          cases db with
          | none => exact False.elim hb
          | some fdb =>
              rcases hb with ⟨ub, hub⟩
              by_cases hc : isConstLaneVec va = true
              · simp only [evalAbsPtxBinOp, hc, ite_true]
                rcases isConstLaneVec_sound va hc with ⟨ua, hua⟩
                exact ⟨evalPtxBinOp op (ua + base) ub, fun l => by dsimp only; rw [hua l, hub l]⟩
              · simp [evalAbsPtxBinOp, hc, AbsLaneVal.Concretizes]
      | exact vb =>
          rcases abs_exact_eq hb with rfl
          cases op with
          | add => exact fun l => by dsimp only [evalAbsPtxBinOp, evalPtxBinOp]; rw [uint32_add_assoc, uint32_add_comm base (vb l), ← uint32_add_assoc]
          | sub => exact fun l => uint32_add_sub_comm (va l) (vb l) base
          | band => exact abs_band_shifted_exact alignBits va vb base hbits halign
          | bxor => exact abs_bxor_shifted_exact alignBits va vb base hbits halign
          | bor => exact abs_bor_shifted_exact alignBits va vb base hbits halign
          | _ => simp [evalAbsPtxBinOp, AbsLaneVal.Concretizes]
      | shifted vb =>
          rcases abs_shifted_eq hb with rfl
          cases op with
          | sub => exact fun l => uint32_add_sub_add_right (va l) (vb l) base
          | _ => simp [evalAbsPtxBinOp, AbsLaneVal.Concretizes]

/-- Abstract 32-lane NVPTX warp state parameterized by alignment `2 ^ alignBits` (default `7` = 128B). -/
structure AbsPtxState where
  alignBits : Nat := 7
  regs      : String → AbsLaneVal 32
  preds     : String → Option Nat

def AbsPtxState.init (alignBits : Nat := 7) : AbsPtxState := {
  alignBits := alignBits
  regs      := fun _ => .top
  preds     := fun _ => none
}

@[inline] def AbsPtxState.setReg (st : AbsPtxState) (r : String) (v : AbsLaneVal 32) : AbsPtxState :=
  { st with regs := fun k => if k == r then v else st.regs k }

@[inline] def AbsPtxState.setPred (st : AbsPtxState) (p : String) (m : Option Nat) : AbsPtxState :=
  { st with preds := fun k => if k == p then m else st.preds k }

/-- Initialize a symbolic `2^alignBits`-aligned shared-memory base register (`0 + base`). -/
@[inline] def AbsPtxState.withBaseReg (st : AbsPtxState) (r : String) : AbsPtxState :=
  st.setReg r (.shifted (laneVec32Const 0))

@[inline] def AbsPtxState.evalOperand (st : AbsPtxState) : PtxOperand → AbsLaneVal 32
  | .reg r   => st.regs r
  | .lit v   => .exact (laneVec32Const v)
  | .laneId  => .exact laneVec32Id
  | .zero    => .exact (laneVec32Const 0)
  | .unknown => .top

@[inline] def AbsPtxState.evalGuardMask (st : AbsPtxState) : PtxPredGuard → Nat
  | .none => fullWarpMask32
  | .pos p => (st.preds p).getD fullWarpMask32
  | .neg p =>
      match st.preds p with
      | some m => fullWarpMask32 ^^^ (m &&& fullWarpMask32)
      | none   => fullWarpMask32

/-- Exact guard-mask abstraction: returns `some m` when the dynamic active mask is known
    to equal `m` bit-for-bit (unpredicated `.none` or known predicate), and `none` when
    the predicate is dynamically unknown (requiring compacted-phase soundness on Hopper). -/
@[inline] def AbsPtxState.evalGuardMaskExact (st : AbsPtxState) : PtxPredGuard → Option Nat
  | .none => some fullWarpMask32
  | .pos p => st.preds p
  | .neg p => (st.preds p).map fun m => fullWarpMask32 ^^^ (m &&& fullWarpMask32)

/-- Concretization relation linking `AbsPtxState` to exact dynamic `PtxWarpState`. -/
def AbsPtxState.Concretizes (base : UInt32) (abs : AbsPtxState) (dyn : PtxWarpState) : Prop :=
  (∀ r : String, (abs.regs r).Concretizes base (dyn.regs r)) ∧
  (∀ p : String, AbsPredConcretizes (abs.preds p) (dyn.preds p))

theorem AbsPtxState.evalGuardMaskExact_sound (abs : AbsPtxState) (dyn : PtxWarpState)
    (base : UInt32) (guard : PtxPredGuard) (h : abs.Concretizes base dyn) :
    ∀ m, abs.evalGuardMaskExact guard = some m →
      ∀ l : Fin 32, laneActive32 (dyn.evalGuardMask guard) l = laneActive32 m l := by
  intro m hm l
  cases guard with
  | none =>
      simp only [AbsPtxState.evalGuardMaskExact, Option.some.injEq] at hm
      subst hm; rfl
  | pos p =>
      have hp := h.2 p
      dsimp only [AbsPtxState.evalGuardMaskExact] at hm
      rw [hm] at hp
      cases hd : dyn.preds p with
      | none => rw [hd] at hp; exact False.elim hp
      | some m' =>
          rw [hd] at hp; subst hp
          simp [PtxWarpState.evalGuardMask, hd]
  | neg p =>
      have hp := h.2 p
      dsimp only [AbsPtxState.evalGuardMaskExact] at hm
      cases ha : abs.preds p with
      | none => rw [ha] at hm; cases hm
      | some ma =>
          rw [ha] at hm hp
          simp only [Option.map_some, Option.some.injEq] at hm
          subst hm
          cases hd : dyn.preds p with
          | none => rw [hd] at hp; exact False.elim hp
          | some m' =>
              rw [hd] at hp; subst hp
              simp [PtxWarpState.evalGuardMask, hd]

theorem AbsPtxState.evalOperand_sound (abs : AbsPtxState) (dyn : PtxWarpState)
    (base : UInt32) (op : PtxOperand) (h : abs.Concretizes base dyn) :
    (abs.evalOperand op).Concretizes base (dyn.evalOperand op) := by
  cases op with
  | reg r => exact h.1 r
  | lit _ => intro _; rfl
  | laneId => intro _; rfl
  | zero => intro _; rfl
  | unknown => trivial

theorem AbsPtxState.evalGuardMask_mono (abs : AbsPtxState) (dyn : PtxWarpState)
    (base : UInt32) (guard : PtxPredGuard) (h : abs.Concretizes base dyn) :
    ∀ l : Fin 32, laneActive32 (dyn.evalGuardMask guard) l = true →
      laneActive32 (abs.evalGuardMask guard) l = true := by
  intro l hl
  cases guard with
  | none => exact hl
  | pos p =>
      have hp := h.2 p
      dsimp only [AbsPtxState.evalGuardMask]
      dsimp only [PtxWarpState.evalGuardMask] at hl
      cases ha : abs.preds p with
      | none =>
          simp only [Option.getD_none]
          exact laneActive32_full l
      | some m =>
          rw [ha] at hp
          cases hd : dyn.preds p with
          | none => rw [hd] at hp; exact False.elim hp
          | some m' =>
              rw [hd] at hp hl
              subst hp
              exact hl
  | neg p =>
      have hp := h.2 p
      dsimp only [AbsPtxState.evalGuardMask]
      dsimp only [PtxWarpState.evalGuardMask] at hl
      cases ha : abs.preds p with
      | none => exact laneActive32_full l
      | some m =>
          rw [ha] at hp
          cases hd : dyn.preds p with
          | none => rw [hd] at hp; exact False.elim hp
          | some m' =>
              rw [hd] at hp hl
              subst hp
              exact hl

theorem AbsPtxState.concretizes_setReg {base : UInt32} {abs : AbsPtxState} {dyn : PtxWarpState}
    (h : abs.Concretizes base dyn) (r : String) (v : AbsLaneVal 32) (dv : Option LaneVec32)
    (hv : v.Concretizes base dv) :
    (abs.setReg r v).Concretizes base (dyn.setReg r dv) := by
  refine ⟨fun k => ?_, h.2⟩
  unfold AbsPtxState.setReg PtxWarpState.setReg
  dsimp only
  by_cases hkr : (k == r) = true
  · simp [hkr, hv]
  · simp [hkr, h.1 k]

theorem AbsPtxState.concretizes_setPred {base : UInt32} {abs : AbsPtxState} {dyn : PtxWarpState}
    (h : abs.Concretizes base dyn) (p : String) (m dm : Option Nat)
    (hm : AbsPredConcretizes m dm) :
    (abs.setPred p m).Concretizes base (dyn.setPred p dm) := by
  refine ⟨h.1, fun k => ?_⟩
  unfold AbsPtxState.setPred PtxWarpState.setPred
  dsimp only
  by_cases hkp : (k == p) = true
  · simp [hkp, hm]
  · simp [hkp, h.2 k]

/-- Single-step abstract operational semantics for `PtxInstr`. -/
def stepAbsPtxInstr (st : AbsPtxState) (ins : PtxInstr) : AbsPtxState :=
  match ins with
  | .label _ | .nop | .smemMem _ _ _ _ _ _ => st
  | .invalidate dst => st.setReg dst .top
  | .mov dst src => st.setReg dst (st.evalOperand src)
  | .binOp op dst a b =>
      st.setReg dst (evalAbsPtxBinOp st.alignBits op (st.evalOperand a) (st.evalOperand b))
  | .mad dst a b c =>
      let res := match st.evalOperand a, st.evalOperand b, st.evalOperand c with
        | .exact va, .exact vb, .exact vc   => .exact (fun l => va l * vb l + vc l)
        | .exact va, .exact vb, .shifted vc => .shifted (fun l => va l * vb l + vc l)
        | _, _, _ => .top
      st.setReg dst res
  | .lop3 dst a b c imm =>
      let res := match st.evalOperand a, st.evalOperand b, st.evalOperand c with
        | .exact va, .exact vb, .exact vc => .exact (fun l => evalPtxLop3U32 (va l) (vb l) (vc l) imm)
        | _, _, _ => .top
      st.setReg dst res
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
      | .exact va, .exact vb =>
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

theorem stepAbsPtxInstr_alignBits (st : AbsPtxState) (ins : PtxInstr) :
    (stepAbsPtxInstr st ins).alignBits = st.alignBits := by
  cases ins <;> dsimp [stepAbsPtxInstr]
  all_goals first
    | rfl
    | (split <;> rfl)
    | (split <;> first | rfl | (split <;> rfl))

/-- **Single-Step Abstract Soundness Theorem (NVPTX):**
    `stepAbsPtxInstr` soundly over-approximates exact 32-lane `stepPtxInstr` for every
    `2^alignBits`-aligned runtime base offset. -/
theorem stepAbsPtxInstr_sound (abs : AbsPtxState) (dyn : PtxWarpState)
    (base : UInt32) (ins : PtxInstr)
    (hbits : abs.alignBits ≤ 32)
    (halign : base.toNat % 2 ^ abs.alignBits = 0)
    (hrel : abs.Concretizes base dyn) :
    (stepAbsPtxInstr abs ins).Concretizes base (stepPtxInstr dyn ins) := by
  cases ins with
  | label _ | nop | smemMem _ _ _ _ _ _ => exact hrel
  | invalidate dst =>
      exact AbsPtxState.concretizes_setReg hrel dst .top none trivial
  | mov dst src =>
      exact AbsPtxState.concretizes_setReg hrel dst _ _ (abs.evalOperand_sound dyn base src hrel)
  | binOp op dst a b =>
      have ha := abs.evalOperand_sound dyn base a hrel
      have hb := abs.evalOperand_sound dyn base b hrel
      dsimp only [stepAbsPtxInstr, stepPtxInstr]
      cases hda : dyn.evalOperand a <;> cases hdb : dyn.evalOperand b <;>
      (rw [hda] at ha; rw [hdb] at hb;
       exact AbsPtxState.concretizes_setReg hrel dst _ _
         (evalAbsPtxBinOp_sound abs.alignBits op _ _ _ _ base hbits halign ha hb))
  | mad dst a b c =>
      have ha := abs.evalOperand_sound dyn base a hrel
      have hb := abs.evalOperand_sound dyn base b hrel
      have hc := abs.evalOperand_sound dyn base c hrel
      dsimp only [stepAbsPtxInstr, stepPtxInstr]
      cases hea : abs.evalOperand a <;> cases heb : abs.evalOperand b <;> cases hec : abs.evalOperand c
      all_goals try (cases dyn.evalOperand a <;> cases dyn.evalOperand b <;> cases dyn.evalOperand c <;>
        exact AbsPtxState.concretizes_setReg hrel dst .top _ trivial)
      · rw [hea] at ha; rw [heb] at hb; rw [hec] at hc
        rw [abs_exact_eq ha, abs_exact_eq hb, abs_exact_eq hc]
        exact AbsPtxState.concretizes_setReg hrel dst _ _ (fun _ => rfl)
      · rw [hea] at ha; rw [heb] at hb; rw [hec] at hc
        rw [abs_exact_eq ha, abs_exact_eq hb, abs_shifted_eq hc]
        exact AbsPtxState.concretizes_setReg hrel dst _ _ (fun l => (uint32_add_assoc _ _ base).symm)
  | lop3 dst a b c imm =>
      have ha := abs.evalOperand_sound dyn base a hrel
      have hb := abs.evalOperand_sound dyn base b hrel
      have hc := abs.evalOperand_sound dyn base c hrel
      dsimp only [stepAbsPtxInstr, stepPtxInstr]
      cases hea : abs.evalOperand a <;> cases heb : abs.evalOperand b <;> cases hec : abs.evalOperand c
      all_goals try (cases dyn.evalOperand a <;> cases dyn.evalOperand b <;> cases dyn.evalOperand c <;>
        exact AbsPtxState.concretizes_setReg hrel dst .top _ trivial)
      rw [hea] at ha; rw [heb] at hb; rw [hec] at hc
      rw [abs_exact_eq ha, abs_exact_eq hb, abs_exact_eq hc]
      exact AbsPtxState.concretizes_setReg hrel dst _ _ (fun _ => rfl)
  | electSync dstPred =>
      exact AbsPtxState.concretizes_setPred hrel dstPred (some 1) (some 1) rfl
  | movPred dst src =>
      dsimp only [stepAbsPtxInstr, stepPtxInstr]
      by_cases h1 : (src == "1" || src == "true") = true
      · simp only [h1, ite_true]
        exact AbsPtxState.concretizes_setPred hrel dst _ _ rfl
      · simp only [h1, Bool.false_eq_true, ite_false]
        by_cases h0 : (src == "0" || src == "false") = true
        · simp only [h0, ite_true]
          exact AbsPtxState.concretizes_setPred hrel dst _ _ rfl
        · simp only [h0, Bool.false_eq_true, ite_false]
          exact AbsPtxState.concretizes_setPred hrel dst _ _ (hrel.2 src)
  | notPred dst src =>
      dsimp only [stepAbsPtxInstr, stepPtxInstr]
      have hs := hrel.2 src
      cases ha : abs.preds src with
      | none => cases dyn.preds src <;> exact AbsPtxState.concretizes_setPred hrel dst none _ trivial
      | some m => rw [ha] at hs; rw [abs_pred_some_eq hs]; exact AbsPtxState.concretizes_setPred hrel dst _ _ rfl
  | predBinOp op dst a b =>
      dsimp only [stepAbsPtxInstr, stepPtxInstr]
      have ha := hrel.2 a; have hb := hrel.2 b
      cases hpa : abs.preds a <;> cases hpb : abs.preds b
      all_goals try (cases dyn.preds a <;> cases dyn.preds b <;> exact AbsPtxState.concretizes_setPred hrel dst none _ trivial)
      rw [hpa] at ha; rw [hpb] at hb; rw [abs_pred_some_eq ha, abs_pred_some_eq hb]
      exact AbsPtxState.concretizes_setPred hrel dst _ _ rfl
  | setp op signed dst dstNeg? a b =>
      have ha := abs.evalOperand_sound dyn base a hrel
      have hb := abs.evalOperand_sound dyn base b hrel
      dsimp only [stepAbsPtxInstr, stepPtxInstr]
      have hdrop : ∀ (da db : Option LaneVec32),
          (match dstNeg? with | some dn => (abs.setPred dst none).setPred dn none | none => abs.setPred dst none).Concretizes base
            (match da, db with
             | some va, some vb =>
                 let m := evalPtxCmpMask32 op signed va vb
                 let st1 := dyn.setPred dst (some m)
                 match dstNeg? with | some dn => st1.setPred dn (some (fullWarpMask32 ^^^ (m &&& fullWarpMask32))) | none => st1
             | _, _ =>
                 let st1 := dyn.setPred dst none
                 match dstNeg? with | some dn => st1.setPred dn none | none => st1) := by
        intro da db
        cases da with
        | none =>
            have h1 := AbsPtxState.concretizes_setPred hrel dst none none trivial
            cases dstNeg? with
            | none => exact h1
            | some dn => exact AbsPtxState.concretizes_setPred h1 dn none none trivial
        | some va =>
            cases db with
            | none =>
                have h1 := AbsPtxState.concretizes_setPred hrel dst none none trivial
                cases dstNeg? with
                | none => exact h1
                | some dn => exact AbsPtxState.concretizes_setPred h1 dn none none trivial
            | some vb =>
                let m := evalPtxCmpMask32 op signed va vb
                have h1 := AbsPtxState.concretizes_setPred hrel dst none (some m) trivial
                cases dstNeg? with
                | none => exact h1
                | some dn => exact AbsPtxState.concretizes_setPred h1 dn none (some (fullWarpMask32 ^^^ (m &&& fullWarpMask32))) trivial
      cases hea : abs.evalOperand a <;> cases heb : abs.evalOperand b
      all_goals try exact hdrop _ _
      rename_i va vb
      rw [hea] at ha; rw [heb] at hb; rw [abs_exact_eq ha, abs_exact_eq hb]
      let m := evalPtxCmpMask32 op signed va vb
      have h1 := AbsPtxState.concretizes_setPred hrel dst (some m) (some m) rfl
      cases dstNeg? with
      | none => exact h1
      | some dn => exact AbsPtxState.concretizes_setPred h1 dn (some _) (some _) rfl

/-- Fail-closed executable abstract verifier for parsed NVPTX ASTs (`List PtxInstr`),
    sound under Hopper (`sm_90a`) warp-wide 4-lane-quad sparse-mask LSU compaction:
    known/unpredicated masks check exact `fastMaskedBankStats`; unknown runtime predicates
    check `fastCompactedBankConflictFree` so sparse dynamic masks cannot introduce hidden
    compaction conflicts. -/
def checkPtxSiteOk (kind : AccessKind) (w : AccessWidth) (off : Int)
    (absMask? : Option Nat) (absAddr : AbsLaneVal 32) : Bool :=
  match absMask? with
  | some absMask =>
      if isAtMostOneLane32 absMask then true
      else match absAddr with
        | .exact va => (fastMaskedBankStats kind w absMask (ptxSiteAddrFn va off)).1
        | .shifted va =>
            (fastMaskedBankStats kind w absMask (ptxSiteAddrFn va off)).1 &&
            (List.finRange 32).all (fun l => decide (ptxSiteAddrFn va off l < 2 ^ 31))
        | .uniform => kind != .atomic
        | .top => false
  | none =>
      match absAddr with
      | .exact va => fastCompactedBankConflictFree kind w fullWarpMask32 (ptxSiteAddrFn va off)
      | .shifted va =>
          fastCompactedBankConflictFree kind w fullWarpMask32 (ptxSiteAddrFn va off) &&
          (List.finRange 32).all (fun l => decide (ptxSiteAddrFn va off l < 2 ^ 31))
      | .uniform => kind != .atomic
      | .top => false

def checkPtxAstBcf : AbsPtxState → List PtxInstr → Bool
  | _, [] => true
  | st, ins :: rest =>
      let okHere :=
        match ins with
        | .smemMem _ w kind guard addrOp off =>
            checkPtxSiteOk kind w off (st.evalGuardMaskExact guard) (st.evalOperand addrOp)
        | _ => true
      okHere && checkPtxAstBcf (stepAbsPtxInstr st ins) rest

private def ptxSiteGoal (kind : AccessKind) (w : AccessWidth) (off : Int)
    (dynMask : Nat) : Option LaneVec32 → Prop
  | some v => MaskedBankConflictFree kind w dynMask (ptxSiteAddrFn v off)
  | none => True

theorem checkPtxSiteBcf_sound (kind : AccessKind) (w : AccessWidth) (off : Int)
    (dynMask : Nat) (absMask? : Option Nat) (absAddr : AbsLaneVal 32) (dynAddr : Option LaneVec32) (base : UInt32)
    (h128 : base.toNat % 128 = 0) (hbase : base.toNat < 2 ^ 31)
    (hmaskExact : ∀ m, absMask? = some m → ∀ l : Fin 32, laneActive32 dynMask l = laneActive32 m l)
    (hop : absAddr.Concretizes base dynAddr)
    (hhere : checkPtxSiteOk kind w off absMask? absAddr = true) :
    ptxSiteGoal kind w off dynMask dynAddr := by
  unfold checkPtxSiteOk at hhere
  unfold ptxSiteGoal
  cases dynAddr with
  | none => trivial
  | some d =>
      cases absMask? with
      | some absMask =>
          dsimp only at hhere ⊢
          rw [maskedBankConflictFree_congr_mask kind w dynMask absMask _ (hmaskExact absMask rfl)]
          by_cases hone : isAtMostOneLane32 absMask = true
          · exact maskedBankConflictFree_of_isAtMostOneLane32 kind w _ _ hone
          · simp only [hone, Bool.false_eq_true, ite_false] at hhere
            cases absAddr with
            | top => cases hhere
            | uniform =>
                rcases hop with ⟨u, hu⟩
                dsimp only at hhere
                have hkind : kind ≠ .atomic := by
                  cases kind with
                  | atomic => cases hhere
                  | load | store => intro h; cases h
                have hfun : ptxSiteAddrFn d off = fun _ => ptxSiteAddrFn (fun _ => u) off ⟨0, by decide⟩ := by
                  funext l; simp [ptxSiteAddrFn, hu l]
                rw [hfun]
                exact maskedBankConflictFreeC_const kind w _ hkind absMask _
            | exact va =>
                rw [funext hop]
                exact (fastMaskedBankStats_bcf_iff kind w _ _).mp hhere
            | shifted va =>
                rw [Bool.and_eq_true] at hhere
                have hbcf := (fastMaskedBankStats_bcf_iff kind w _ _).mp hhere.1
                have hlt : ∀ l, ptxSiteAddrFn va off l < 2 ^ 31 := by
                  have h' := hhere.2
                  simp only [List.all_eq_true, List.mem_finRange, decide_eq_true_eq, forall_const] at h'
                  exact h'
                rw [funext hop]
                exact (maskedBankConflictFree_ptxSite_shifted kind w _ va off base h128 hbase hlt).mpr hbcf
      | none =>
          dsimp only at hhere
          apply maskedBankConflictFree_of_compacted kind w dynMask fullWarpMask32 _ (fun l _ => laneActive32_full l)
          cases absAddr with
          | top => cases hhere
          | uniform =>
              rcases hop with ⟨u, hu⟩
              dsimp only at hhere
              have hkind : kind ≠ .atomic := by
                cases kind with
                | atomic => cases hhere
                | load | store => intro h; cases h
              have hfun : ptxSiteAddrFn d off = fun _ => ptxSiteAddrFn (fun _ => u) off ⟨0, by decide⟩ := by
                funext l; simp [ptxSiteAddrFn, hu l]
              rw [hfun]
              exact maskedBankConflictFreeC_const kind w _ hkind fullWarpMask32 _
          | exact va =>
              rw [funext hop]
              exact (fastCompactedBankConflictFree_iff kind w fullWarpMask32 _).mp hhere
          | shifted va =>
              rw [Bool.and_eq_true] at hhere
              have hbcf := (fastCompactedBankConflictFree_iff kind w fullWarpMask32 _).mp hhere.1
              have hlt : ∀ l, ptxSiteAddrFn va off l < 2 ^ 31 := by
                have h' := hhere.2
                simp only [List.all_eq_true, List.mem_finRange, decide_eq_true_eq, forall_const] at h'
                exact h'
              rw [funext hop]
              exact (compactedBankConflictFree_ptxSite_shifted kind w fullWarpMask32 va off base h128 hbase hlt).mpr hbcf

/-- **End-to-End Soundness Theorem for Parsed NVPTX ASTs (`checkPtxAstBcf_sound`):**
    If `checkPtxAstBcf abs prog = true` (with `7 ≤ abs.alignBits ≤ 31`, e.g., 128B alignment
    `alignBits = 7` or 1024B SW128 alignment `alignBits = 10`), then for EVERY
    `2^alignBits`-aligned runtime base offset `base : UInt32` (`< 2 GiB`) and EVERY dynamic
    warp state `dyn` concretizing `abs`, EVERY `smemMem` instruction reached during exact
    32-lane NVPTX execution provably satisfies `MaskedBankConflictFree`. -/
theorem checkPtxAstBcf_sound (abs : AbsPtxState) (prog : List PtxInstr)
    (hlo : 7 ≤ abs.alignBits) (hhi : abs.alignBits ≤ 31)
    (hchk : checkPtxAstBcf abs prog = true) :
    ∀ (base : UInt32), base.toNat % 2 ^ abs.alignBits = 0 → base.toNat < 2 ^ 31 →
    ∀ (dyn : PtxWarpState), abs.Concretizes base dyn →
      AllPtxSitesBcf dyn prog := by
  induction prog generalizing abs with
  | nil => intro _ _ _ _ _; trivial
  | cons ins rest ih =>
      intro base halign hbase dyn hrel
      simp only [checkPtxAstBcf, Bool.and_eq_true] at hchk
      rcases hchk with ⟨hhere, hrest⟩
      unfold AllPtxSitesBcf
      constructor
      · cases ins with
        | smemMem _ w kind guard addrOp off =>
            exact checkPtxSiteBcf_sound kind w off _ _ _ _ base
              (by simpa using mod_pow2_of_ge hlo halign) hbase
              (abs.evalGuardMaskExact_sound dyn base guard hrel)
              (abs.evalOperand_sound dyn base addrOp hrel) hhere
        | _ => trivial
      · have hbits' : (stepAbsPtxInstr abs ins).alignBits = abs.alignBits :=
          stepAbsPtxInstr_alignBits abs ins
        exact ih (stepAbsPtxInstr abs ins) (by omega) (by omega) hrest base
          (by rw [hbits']; exact halign) hbase (stepPtxInstr dyn ins)
          (stepAbsPtxInstr_sound abs dyn base ins (by omega) halign hrel)

/-! ### 4. Abstract Interpreter & End-to-End Soundness for `AmdInstr` (CDNA3 & CDNA4) -/

/-- Abstract transfer function for binary AMDGPU VALU/SALU instructions over `AbsLaneVal 64`. -/
def evalAbsAmdBinOp (alignBits : Nat) (op : AmdBinOp) (a b : AbsLaneVal 64) : AbsLaneVal 64 :=
  match a, b with
  | .exact va, .exact vb => .exact (fun l => evalAmdBinOp op (va l) (vb l))
  | .shifted va, .exact vb =>
      match op with
      | .add => .shifted (fun l => va l + vb l)
      | .sub => .shifted (fun l => va l - vb l)
      | .band => if allLtPow2 alignBits vb then .exact (fun l => va l &&& vb l) else .top
      | .bxor => if allLtPow2 alignBits va && allLtPow2 alignBits vb
                 then .shifted (fun l => va l ^^^ vb l) else .top
      | .bor  => if allLtPow2 alignBits va && allLtPow2 alignBits vb
                 then .shifted (fun l => va l ||| vb l) else .top
      | _ => .top
  | .exact va, .shifted vb =>
      match op with
      | .add => .shifted (fun l => va l + vb l)
      | .subrev => .shifted (fun l => vb l - va l)
      | .band => if allLtPow2 alignBits va then .exact (fun l => va l &&& vb l) else .top
      | .bxor => if allLtPow2 alignBits va && allLtPow2 alignBits vb
                 then .shifted (fun l => va l ^^^ vb l) else .top
      | .bor  => if allLtPow2 alignBits va && allLtPow2 alignBits vb
                 then .shifted (fun l => va l ||| vb l) else .top
      | _ => .top
  | .shifted va, .shifted vb =>
      match op with
      | .sub    => .exact (fun l => va l - vb l)
      | .subrev => .exact (fun l => vb l - va l)
      | _ => .top
  | _, _ => .top

/-- Abstract transfer function for ternary AMDGPU instructions (`v_lshl_add_u32`, `v_add3_u32`,
    `v_mad_u32_u24`, etc.) over `AbsLaneVal 64`. -/
def evalAbsAmdTriOp (op : AmdTriOp) (a b c : AbsLaneVal 64) : AbsLaneVal 64 :=
  match a, b, c with
  | .exact va, .exact vb, .exact vc => .exact (fun l => evalAmdTriOp op (va l) (vb l) (vc l))
  | .exact va, .exact vb, .shifted vc =>
      match op with
      | .lshlAdd => .shifted (fun l => (va l <<< (vb l &&& 31)) + vc l)
      | .add3    => .shifted (fun l => va l + vb l + vc l)
      | .mad     => .shifted (fun l => va l * vb l + vc l)
      | _ => .top
  | .shifted va, .exact vb, .exact vc =>
      match op with
      | .add3 => .shifted (fun l => va l + vb l + vc l)
      | _ => .top
  | .exact va, .shifted vb, .exact vc =>
      match op with
      | .add3 => .shifted (fun l => va l + vb l + vc l)
      | _ => .top
  | _, _, _ => .top

theorem evalAbsAmdBinOp_sound (alignBits : Nat) (op : AmdBinOp)
    (a b : AbsLaneVal 64) (da db : Option LaneVec64) (base : UInt32)
    (hbits : alignBits ≤ 32)
    (halign : base.toNat % 2 ^ alignBits = 0)
    (ha : a.Concretizes base da) (hb : b.Concretizes base db) :
    (evalAbsAmdBinOp alignBits op a b).Concretizes base
      (match da, db with
       | some va, some vb => some (fun l => evalAmdBinOp op (va l) (vb l))
       | _, _ => none) := by
  cases a with
  | top | uniform => cases b <;> simp [evalAbsAmdBinOp, AbsLaneVal.Concretizes]
  | exact va =>
      rcases abs_exact_eq ha with rfl
      cases b with
      | top | uniform => simp [evalAbsAmdBinOp, AbsLaneVal.Concretizes]
      | exact vb => rcases abs_exact_eq hb with rfl; exact fun _ => rfl
      | shifted vb =>
          rcases abs_shifted_eq hb with rfl
          cases op with
          | add => exact fun l => (uint32_add_assoc (va l) (vb l) base).symm
          | subrev => exact fun l => uint32_add_sub_comm (vb l) (va l) base
          | band => exact abs_band_exact_shifted alignBits va vb base hbits halign
          | bxor => exact abs_bxor_exact_shifted alignBits va vb base hbits halign
          | bor => exact abs_bor_exact_shifted alignBits va vb base hbits halign
          | _ => simp [evalAbsAmdBinOp, AbsLaneVal.Concretizes]
  | shifted va =>
      rcases abs_shifted_eq ha with rfl
      cases b with
      | top | uniform => simp [evalAbsAmdBinOp, AbsLaneVal.Concretizes]
      | exact vb =>
          rcases abs_exact_eq hb with rfl
          cases op with
          | add => exact fun l => by dsimp only [evalAbsAmdBinOp, evalAmdBinOp]; rw [uint32_add_assoc, uint32_add_comm base (vb l), ← uint32_add_assoc]
          | sub => exact fun l => uint32_add_sub_comm (va l) (vb l) base
          | band => exact abs_band_shifted_exact alignBits va vb base hbits halign
          | bxor => exact abs_bxor_shifted_exact alignBits va vb base hbits halign
          | bor => exact abs_bor_shifted_exact alignBits va vb base hbits halign
          | _ => simp [evalAbsAmdBinOp, AbsLaneVal.Concretizes]
      | shifted vb =>
          rcases abs_shifted_eq hb with rfl
          cases op with
          | sub | subrev => exact fun l => uint32_add_sub_add_right _ _ base
          | _ => simp [evalAbsAmdBinOp, AbsLaneVal.Concretizes]

theorem evalAbsAmdTriOp_sound (op : AmdTriOp)
    (a b c : AbsLaneVal 64) (da db dc : Option LaneVec64) (base : UInt32)
    (ha : a.Concretizes base da) (hb : b.Concretizes base db) (hc : c.Concretizes base dc) :
    (evalAbsAmdTriOp op a b c).Concretizes base
      (match da, db, dc with
       | some va, some vb, some vc => some (fun l => evalAmdTriOp op (va l) (vb l) (vc l))
       | _, _, _ => none) := by
  cases a <;> cases b <;> cases c
  all_goals try (simp [evalAbsAmdTriOp, AbsLaneVal.Concretizes])
  · rcases abs_exact_eq ha with rfl; rcases abs_exact_eq hb with rfl; rcases abs_exact_eq hc with rfl
    exact fun _ => rfl
  · rcases abs_exact_eq ha with rfl; rcases abs_exact_eq hb with rfl; rcases abs_shifted_eq hc with rfl
    cases op with
    | lshlAdd | mad | add3 => exact fun l => (uint32_add_assoc _ _ base).symm
    | _ => trivial
  · rcases abs_exact_eq ha with rfl; rcases abs_shifted_eq hb with rfl; rcases abs_exact_eq hc with rfl
    cases op with
    | add3 =>
        exact fun l => by
          dsimp only [evalAbsAmdTriOp, evalAmdTriOp]
          rw [← uint32_add_assoc, uint32_add_assoc, uint32_add_comm base, ← uint32_add_assoc]
    | _ => trivial
  · rcases abs_shifted_eq ha with rfl; rcases abs_exact_eq hb with rfl; rcases abs_exact_eq hc with rfl
    cases op with
    | add3 =>
        exact fun l => by
          dsimp only [evalAbsAmdTriOp, evalAmdTriOp]
          rw [uint32_add_assoc _ base, uint32_add_comm base, ← uint32_add_assoc,
              uint32_add_assoc _ base, uint32_add_comm base, ← uint32_add_assoc]
    | _ => trivial

/-- Exact tracked `EXEC` / SGPR-mask machine state for `AbsAmdState`. -/
structure AbsAmdMaskState where
  execMask  : Nat
  savedExec : List (String × Nat)
  sgprMasks : List (String × Nat)

def AbsAmdMaskState.init : AbsAmdMaskState := {
  execMask  := fullWaveMask64
  savedExec := []
  sgprMasks := []
}

private def AbsAmdMaskState.toDummyWave (ms : AbsAmdMaskState) : AmdWaveState := {
  vregs     := fun _ => none
  sregs     := fun _ => none
  execMask  := ms.execMask
  savedExec := ms.savedExec
  sgprMasks := ms.sgprMasks
}

private def AbsAmdMaskState.ofWave (st : AmdWaveState) : AbsAmdMaskState := {
  execMask  := st.execMask
  savedExec := st.savedExec
  sgprMasks := st.sgprMasks
}

private theorem amd_lookupMask64_indep_regs (v1 s1 v2 s2 : Nat → Option LaneVec64)
    (e : Nat) (se sg : List (String × Nat)) (tok : String) :
    AmdWaveState.lookupMask64 { vregs := v1, sregs := s1, execMask := e, savedExec := se, sgprMasks := sg } tok =
    AmdWaveState.lookupMask64 { vregs := v2, sregs := s2, execMask := e, savedExec := se, sgprMasks := sg } tok :=
  rfl

private theorem stepAmdInstr_masks_indep_regs (v1 s1 v2 s2 : Nat → Option LaneVec64)
    (e : Nat) (se sg : List (String × Nat)) (ins : AmdInstr)
    (hmask : match ins with
      | .movMask64 _ _ | .movExecHalf _ _ | .saveExecAnd _ _ | .notMask64 _ _ | .maskBinOp _ _ _ _ => True
      | _ => False) :
    let st1 := stepAmdInstr { vregs := v1, sregs := s1, execMask := e, savedExec := se, sgprMasks := sg } ins
    let st2 := stepAmdInstr { vregs := v2, sregs := s2, execMask := e, savedExec := se, sgprMasks := sg } ins
    st1.vregs = v1 ∧ st1.sregs = s1 ∧
    st1.execMask = st2.execMask ∧ st1.savedExec = st2.savedExec ∧ st1.sgprMasks = st2.sgprMasks := by
  cases ins with
  | movMask64 dst src =>
      dsimp only [stepAmdInstr]
      rw [amd_lookupMask64_indep_regs v1 s1 v2 s2 e se sg src.trimAscii.toString]
      generalize AmdWaveState.lookupMask64 _ src.trimAscii.toString = lk?
      by_cases hs : src.trimAscii.copy = "exec"
      · simp [hs]
      · by_cases hd : dst.trimAscii.copy = "exec"
        · simp [hs, hd]
        · cases lk? <;> simp [hs, hd]
  | movExecHalf isHi val =>
      dsimp only [stepAmdInstr]
      exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  | saveExecAnd saveDst predSrc =>
      dsimp only [stepAmdInstr]
      rw [amd_lookupMask64_indep_regs v1 s1 v2 s2 e _ _ predSrc]
      generalize AmdWaveState.lookupMask64 _ predSrc = lk?
      cases lk? <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  | notMask64 dst src =>
      dsimp only [stepAmdInstr]
      rw [amd_lookupMask64_indep_regs v1 s1 v2 s2 e se sg src]
      generalize AmdWaveState.lookupMask64 _ src = lk?
      cases lk? with
      | none =>
          by_cases hd : dst.trimAscii.copy = "exec" <;> simp [hd]
      | some _ =>
          by_cases hd : dst.trimAscii.copy = "exec" <;> simp [hd]
  | maskBinOp op dst a b =>
      dsimp only [stepAmdInstr]
      rw [amd_lookupMask64_indep_regs v1 s1 v2 s2 e se sg a,
          amd_lookupMask64_indep_regs v1 s1 v2 s2 e se sg b]
      generalize AmdWaveState.lookupMask64 _ a = lka?
      generalize AmdWaveState.lookupMask64 _ b = lkb?
      cases lka? with
      | none =>
          cases lkb? <;> (
            by_cases hd : dst.trimAscii.copy = "exec"
            · by_cases hop : (op == .bor) = true <;> simp [hd, hop]
            · simp [hd])
      | some _ =>
          cases lkb? with
          | none =>
              by_cases hd : dst.trimAscii.copy = "exec"
              · by_cases hop : (op == .bor) = true <;> simp [hd, hop]
              · simp [hd]
          | some _ =>
              by_cases hd : dst.trimAscii.copy = "exec" <;> simp [hd]
  | _ => exact False.elim hmask

/-- Abstract 64-lane AMDGPU wavefront state parameterized by alignment `2 ^ alignBits`
    (default `8` = 256B covering both CDNA3 128B and CDNA4 256B bank cycles). -/
structure AbsAmdState where
  alignBits : Nat := 8
  vregs     : Nat → AbsLaneVal 64
  sregs     : Nat → AbsLaneVal 64
  masks     : Option AbsAmdMaskState

def AbsAmdState.init (alignBits : Nat := 8) : AbsAmdState := {
  alignBits := alignBits
  vregs     := fun i =>
    if i == 0 then .exact laneVecId
    else if i == 1 || i == 2 then .exact (laneVecConst 0)
    else .top
  sregs     := fun _ => .top
  masks     := some AbsAmdMaskState.init
}

@[inline] def AbsAmdState.getReg (st : AbsAmdState) (r : AmdReg) : AbsLaneVal 64 :=
  match r.kind with
  | .vgpr => st.vregs r.idx
  | .sgpr => st.sregs r.idx

@[inline] def AbsAmdState.setReg (st : AbsAmdState) (r : AmdReg) (v : AbsLaneVal 64) : AbsAmdState :=
  match r.kind with
  | .vgpr => { st with vregs := fun i => if i == r.idx then v else st.vregs i }
  | .sgpr => { st with sregs := fun i => if i == r.idx then v else st.sregs i }

@[inline] def AbsAmdState.invRange (st : AbsAmdState) (rng : AmdRegRange) : AbsAmdState :=
  match rng.kind with
  | .vgpr => { st with vregs := fun i => if rng.lo ≤ i && i ≤ rng.hi then .top else st.vregs i }
  | .sgpr => { st with sregs := fun i => if rng.lo ≤ i && i ≤ rng.hi then .top else st.sregs i }

/-- Initialize a symbolic `2^alignBits`-aligned LDS base register (`0 + base`). -/
@[inline] def AbsAmdState.withBaseReg (st : AbsAmdState) (r : AmdReg) : AbsAmdState :=
  st.setReg r (.shifted (laneVecConst 0))

@[inline] def AbsAmdState.evalOperand (st : AbsAmdState) : AmdOperand → AbsLaneVal 64
  | .reg r    => st.getReg r
  | .lit v    => .exact (laneVecConst v)
  | .execHalf => .exact (laneVecConst 0xFFFFFFFF)
  | .unknown  => .top

@[inline] def AbsAmdState.effExecMask (st : AbsAmdState) : Nat :=
  match st.masks with
  | some ms => ms.execMask
  | none    => fullWaveMask64

def AbsAmdMaskConcretizes : Option AbsAmdMaskState → AmdWaveState → Prop
  | some ms, dyn =>
      dyn.execMask = ms.execMask ∧ dyn.savedExec = ms.savedExec ∧ dyn.sgprMasks = ms.sgprMasks
  | none, _ => True

def AbsAmdState.Concretizes (base : UInt32) (abs : AbsAmdState) (dyn : AmdWaveState) : Prop :=
  (∀ i : Nat, (abs.vregs i).Concretizes base (dyn.vregs i)) ∧
  (∀ i : Nat, (abs.sregs i).Concretizes base (dyn.sregs i)) ∧
  AbsAmdMaskConcretizes abs.masks dyn

theorem AbsAmdState.evalOperand_sound (abs : AbsAmdState) (dyn : AmdWaveState)
    (base : UInt32) (op : AmdOperand) (h : abs.Concretizes base dyn) :
    (abs.evalOperand op).Concretizes base (dyn.evalOperand op) := by
  cases op with
  | reg r =>
      cases r with
      | mk kind idx =>
          cases kind with
          | vgpr => exact h.1 idx
          | sgpr => exact h.2.1 idx
  | lit _ => intro _; rfl
  | execHalf => intro _; rfl
  | unknown => trivial

theorem AbsAmdState.effExecMask_mono (abs : AbsAmdState) (dyn : AmdWaveState)
    (base : UInt32) (h : abs.Concretizes base dyn) :
    ∀ l : Fin 64, laneActive64 dyn.execMask l = true →
      laneActive64 abs.effExecMask l = true := by
  intro l hl
  have hm := h.2.2
  unfold AbsAmdState.effExecMask
  cases hms : abs.masks with
  | none => exact laneActive64_full l
  | some ms =>
      rw [hms] at hm
      rw [hm.1] at hl
      exact hl

theorem AbsAmdState.concretizes_setReg {base : UInt32} {abs : AbsAmdState} {dyn : AmdWaveState}
    (h : abs.Concretizes base dyn) (r : AmdReg) (v : AbsLaneVal 64) (dv : Option LaneVec64)
    (hv : v.Concretizes base dv) :
    (abs.setReg r v).Concretizes base (dyn.setReg r dv) := by
  cases r with
  | mk kind idx =>
      cases kind with
      | vgpr =>
          refine ⟨fun i => ?_, h.2.1, ?_⟩
          · dsimp only [AbsAmdState.setReg, AmdWaveState.setReg]
            by_cases hi : (i == idx) = true
            · simp [hi, hv]
            · simp [hi, h.1 i]
          · have hm := h.2.2
            cases hms : abs.masks with
            | none => simp [AbsAmdState.setReg, AbsAmdMaskConcretizes, hms]
            | some ms =>
                rw [hms] at hm
                simpa [AbsAmdState.setReg, AmdWaveState.setReg, AbsAmdMaskConcretizes, hms] using hm
      | sgpr =>
          refine ⟨h.1, fun i => ?_, ?_⟩
          · dsimp only [AbsAmdState.setReg, AmdWaveState.setReg]
            by_cases hi : (i == idx) = true
            · simp [hi, hv]
            · simp [hi, h.2.1 i]
          · have hm := h.2.2
            cases hms : abs.masks with
            | none => simp [AbsAmdState.setReg, AbsAmdMaskConcretizes, hms]
            | some ms =>
                rw [hms] at hm
                simpa [AbsAmdState.setReg, AmdWaveState.setReg, AbsAmdMaskConcretizes, hms] using hm

theorem AbsAmdState.concretizes_invRange {base : UInt32} {abs : AbsAmdState} {dyn : AmdWaveState}
    (h : abs.Concretizes base dyn) (rng : AmdRegRange) :
    (abs.invRange rng).Concretizes base (dyn.invRange rng) := by
  cases rng with
  | mk kind lo hi =>
      cases kind with
      | vgpr =>
          refine ⟨fun i => ?_, h.2.1, ?_⟩
          · dsimp only [AbsAmdState.invRange, AmdWaveState.invRange]
            by_cases hr : (lo ≤ i && i ≤ hi) = true
            · simp [hr, AbsLaneVal.Concretizes]
            · simp [hr, h.1 i]
          · have hm := h.2.2
            cases hms : abs.masks with
            | none => simp [AbsAmdState.invRange, AbsAmdMaskConcretizes, hms]
            | some ms =>
                rw [hms] at hm
                simpa [AbsAmdState.invRange, AmdWaveState.invRange, AbsAmdMaskConcretizes, hms] using hm
      | sgpr =>
          refine ⟨h.1, fun i => ?_, ?_⟩
          · dsimp only [AbsAmdState.invRange, AmdWaveState.invRange]
            by_cases hr : (lo ≤ i && i ≤ hi) = true
            · simp [hr, AbsLaneVal.Concretizes]
            · simp [hr, h.2.1 i]
          · have hm := h.2.2
            cases hms : abs.masks with
            | none => simp [AbsAmdState.invRange, AbsAmdMaskConcretizes, hms]
            | some ms =>
                rw [hms] at hm
                simpa [AbsAmdState.invRange, AmdWaveState.invRange, AbsAmdMaskConcretizes, hms] using hm

/-- Single-step abstract operational semantics for `AmdInstr`. -/
def stepAbsAmdInstr (st : AbsAmdState) (ins : AmdInstr) : AbsAmdState :=
  match ins with
  | .label _ | .branch _ | .mfma | .bufferLoadLds | .nop => st
  | .scratch isLoad dstInv? =>
      if isLoad then match dstInv? with | some rng => st.invRange rng | none => st
      else st
  | .mbcntLo dst =>
      st.setReg dst (.exact fun l => UInt32.ofNat (min l.val 32))
  | .mbcntHi dst src2 =>
      match st.evalOperand src2 with
      | .exact v2   => st.setReg dst (.exact fun l => v2 l + UInt32.ofNat (l.val - 32))
      | .shifted v2 => st.setReg dst (.shifted fun l => v2 l + UInt32.ofNat (l.val - 32))
      | .uniform | .top => st.setReg dst .top
  | .mov dst src =>
      st.setReg dst (st.evalOperand src)
  | .readfirstlane dst src =>
      match st.evalOperand src with
      | .exact v   => st.setReg dst (.exact (laneVecConst (v ⟨0, by decide⟩)))
      | .shifted v => st.setReg dst (.shifted (laneVecConst (v ⟨0, by decide⟩)))
      | .uniform | .top => st.setReg dst .top
  | .binOp op dst a b =>
      st.setReg dst (evalAbsAmdBinOp st.alignBits op (st.evalOperand a) (st.evalOperand b))
  | .triOp op dst a b c =>
      st.setReg dst (evalAbsAmdTriOp op (st.evalOperand a) (st.evalOperand b) (st.evalOperand c))
  | .cmp isCmpx op signed dstMask a b =>
      match st.masks, st.evalOperand a, st.evalOperand b with
      | some ms, .exact va, .exact vb =>
          let dummy : AmdWaveState := { ms.toDummyWave with
            vregs := fun i => if i == 0 then some va else if i == 1 then some vb else none }
          let st' := stepAmdInstr dummy (.cmp isCmpx op signed dstMask (.reg ⟨.vgpr, 0⟩) (.reg ⟨.vgpr, 1⟩))
          { st with masks := some (AbsAmdMaskState.ofWave st') }
      | _, _, _ => { st with masks := none }
  | .movMask64 dst src =>
      match st.masks with
      | some ms => { st with masks := some (AbsAmdMaskState.ofWave (stepAmdInstr ms.toDummyWave (.movMask64 dst src))) }
      | none    => st
  | .movExecHalf isHi val =>
      match st.masks with
      | some ms => { st with masks := some (AbsAmdMaskState.ofWave (stepAmdInstr ms.toDummyWave (.movExecHalf isHi val))) }
      | none    => st
  | .saveExecAnd saveDst predSrc =>
      match st.masks with
      | some ms => { st with masks := some (AbsAmdMaskState.ofWave (stepAmdInstr ms.toDummyWave (.saveExecAnd saveDst predSrc))) }
      | none    => st
  | .notMask64 dst src =>
      match st.masks with
      | some ms => { st with masks := some (AbsAmdMaskState.ofWave (stepAmdInstr ms.toDummyWave (.notMask64 dst src))) }
      | none    => st
  | .maskBinOp op dst a b =>
      match st.masks with
      | some ms => { st with masks := some (AbsAmdMaskState.ofWave (stepAmdInstr ms.toDummyWave (.maskBinOp op dst a b))) }
      | none    => st
  | .dsMem _ _ kind _ _ dstInv? =>
      match kind, dstInv? with
      | .load, some rng | .atomic, some rng => st.invRange rng
      | _, _ => st
  | .globalMem _ _ isStore _ _ dstInv? =>
      if !isStore then match dstInv? with | some rng => st.invRange rng | none => st
      else st
  | .laneShuffle op dst src idx idx2 =>
      let res : AbsLaneVal 64 :=
        match st.evalOperand src with
        | .exact vs =>
            let vi?  := match st.evalOperand idx  with | .exact v => some v | _ => none
            let vi2? := match st.evalOperand idx2 with | .exact v => some v | _ => none
            match evalAmdShuffle op vs vi? vi2? with
            | some r => .exact r
            | none   => .top
        | _ => .top
      st.setReg dst res
  | .permlaneSwap is32 dst src =>
      match st.evalOperand (.reg dst), st.evalOperand (.reg src) with
      | .exact vd, .exact vs =>
          let (vd', vs') := evalPermlaneSwap is32 vd vs
          (st.setReg dst (.exact vd')).setReg src (.exact vs')
      | _, _ => (st.setReg dst .top).setReg src .top
  | .invalidate rng => st.invRange rng

theorem AbsAmdState.setReg_alignBits (st : AbsAmdState) (r : AmdReg) (v : AbsLaneVal 64) :
    (st.setReg r v).alignBits = st.alignBits := by
  cases r with
  | mk kind _ => cases kind <;> rfl

theorem AbsAmdState.invRange_alignBits (st : AbsAmdState) (rng : AmdRegRange) :
    (st.invRange rng).alignBits = st.alignBits := by
  cases rng with
  | mk kind _ _ => cases kind <;> rfl

theorem stepAbsAmdInstr_alignBits (st : AbsAmdState) (ins : AmdInstr) :
    (stepAbsAmdInstr st ins).alignBits = st.alignBits := by
  cases ins <;> dsimp only [stepAbsAmdInstr]
  all_goals repeat split
  all_goals first
    | rfl
    | exact AbsAmdState.setReg_alignBits _ _ _
    | exact AbsAmdState.invRange_alignBits _ _
    | simp [AbsAmdState.setReg_alignBits]

/-- **Single-Step Abstract Soundness Theorem (AMDGPU CDNA3 & CDNA4):**
    `stepAbsAmdInstr` soundly over-approximates exact 64-lane `stepAmdInstr` for every
    `2^alignBits`-aligned runtime base offset. -/
theorem stepAbsAmdInstr_sound (abs : AbsAmdState) (dyn : AmdWaveState)
    (base : UInt32) (ins : AmdInstr)
    (hbits : abs.alignBits ≤ 32)
    (halign : base.toNat % 2 ^ abs.alignBits = 0)
    (hrel : abs.Concretizes base dyn) :
    (stepAbsAmdInstr abs ins).Concretizes base (stepAmdInstr dyn ins) := by
  have hmaskStep :
      ∀ (insM : AmdInstr),
      (match insM with
       | .movMask64 _ _ | .movExecHalf _ _ | .saveExecAnd _ _ | .notMask64 _ _ | .maskBinOp _ _ _ _ => True
       | _ => False) →
      (match abs.masks with
       | some ms => { abs with masks := some (AbsAmdMaskState.ofWave (stepAmdInstr ms.toDummyWave insM)) }
       | none => abs).Concretizes base (stepAmdInstr dyn insM) := by
    intro insM hM
    have hm := hrel.2.2
    cases hms : abs.masks with
    | none =>
        cases dyn with
        | mk dv ds de dse dsg =>
            have h := stepAmdInstr_masks_indep_regs dv ds dv ds de dse dsg insM hM
            refine ⟨fun i => ?_, fun i => ?_, ?_⟩
            · rw [h.1]; exact hrel.1 i
            · rw [h.2.1]; exact hrel.2.1 i
            · dsimp only [AbsAmdMaskConcretizes]; rw [hms]; trivial
    | some ms =>
        rw [hms] at hm
        cases dyn with
        | mk dv ds de dse dsg =>
            dsimp only [AbsAmdMaskConcretizes] at hm
            rcases hm with ⟨rfl, rfl, rfl⟩
            have h := stepAmdInstr_masks_indep_regs dv ds (fun _ => none) (fun _ => none)
              ms.execMask ms.savedExec ms.sgprMasks insM hM
            refine ⟨fun i => ?_, fun i => ?_, ?_⟩
            · rw [h.1]; exact hrel.1 i
            · rw [h.2.1]; exact hrel.2.1 i
            · exact ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩
  cases ins with
  | label _ | branch _ | mfma | bufferLoadLds | nop => exact hrel
  | scratch isLoad dstInv? =>
      dsimp only [stepAbsAmdInstr, stepAmdInstr]
      by_cases hld : isLoad = true
      · simp only [hld, ite_true]
        cases dstInv? with
        | none => exact hrel
        | some rng => exact AbsAmdState.concretizes_invRange hrel rng
      · simp only [hld, Bool.false_eq_true, ite_false]; exact hrel
  | mbcntLo dst =>
      exact AbsAmdState.concretizes_setReg hrel dst _ _ (fun _ => rfl)
  | mbcntHi dst src2 =>
      have hs := abs.evalOperand_sound dyn base src2 hrel
      dsimp only [stepAbsAmdInstr, stepAmdInstr]
      cases hea : abs.evalOperand src2 with
      | top | uniform => cases dyn.evalOperand src2 <;> exact AbsAmdState.concretizes_setReg hrel dst .top _ trivial
      | exact v2 => rw [hea] at hs; rw [abs_exact_eq hs]; exact AbsAmdState.concretizes_setReg hrel dst _ _ (fun _ => rfl)
      | shifted v2 =>
          rw [hea] at hs; rw [abs_shifted_eq hs]
          exact AbsAmdState.concretizes_setReg hrel dst _ _ (fun l => by dsimp only; rw [uint32_add_assoc, uint32_add_comm base, ← uint32_add_assoc])
  | mov dst src =>
      exact AbsAmdState.concretizes_setReg hrel dst _ _ (abs.evalOperand_sound dyn base src hrel)
  | readfirstlane dst src =>
      have hs := abs.evalOperand_sound dyn base src hrel
      dsimp only [stepAbsAmdInstr, stepAmdInstr]
      cases hea : abs.evalOperand src with
      | top | uniform => cases dyn.evalOperand src <;> exact AbsAmdState.concretizes_setReg hrel dst .top _ trivial
      | exact v => rw [hea] at hs; rw [abs_exact_eq hs]; exact AbsAmdState.concretizes_setReg hrel dst _ _ (fun _ => rfl)
      | shifted v => rw [hea] at hs; rw [abs_shifted_eq hs]; exact AbsAmdState.concretizes_setReg hrel dst _ _ (fun _ => rfl)
  | binOp op dst a b =>
      have ha := abs.evalOperand_sound dyn base a hrel
      have hb := abs.evalOperand_sound dyn base b hrel
      dsimp only [stepAbsAmdInstr, stepAmdInstr]
      cases hda : dyn.evalOperand a <;> cases hdb : dyn.evalOperand b <;>
      (rw [hda] at ha; rw [hdb] at hb;
       exact AbsAmdState.concretizes_setReg hrel dst _ _
         (evalAbsAmdBinOp_sound abs.alignBits op _ _ _ _ base hbits halign ha hb))
  | triOp op dst a b c =>
      have ha := abs.evalOperand_sound dyn base a hrel
      have hb := abs.evalOperand_sound dyn base b hrel
      have hc := abs.evalOperand_sound dyn base c hrel
      dsimp only [stepAbsAmdInstr, stepAmdInstr]
      cases hda : dyn.evalOperand a <;> cases hdb : dyn.evalOperand b <;> cases hdc : dyn.evalOperand c <;>
      (rw [hda] at ha; rw [hdb] at hb; rw [hdc] at hc;
       exact AbsAmdState.concretizes_setReg hrel dst _ _
         (evalAbsAmdTriOp_sound op _ _ _ _ _ _ base ha hb hc))
  | cmp isCmpx op signed dstMask a b =>
      have ha := abs.evalOperand_sound dyn base a hrel
      have hb := abs.evalOperand_sound dyn base b hrel
      have hm := hrel.2.2
      have hcmpNone : ({ abs with masks := none }).Concretizes base
          (stepAmdInstr dyn (.cmp isCmpx op signed dstMask a b)) := by
        dsimp only [stepAmdInstr]
        cases dyn.evalOperand a <;> cases dyn.evalOperand b
        all_goals first
          | (by_cases hne : (dstMask != "exec") = true
             · simp only [hne, ite_true]; exact ⟨hrel.1, hrel.2.1, trivial⟩
             · simp only [hne, Bool.false_eq_true, ite_false]; exact ⟨hrel.1, hrel.2.1, trivial⟩)
          | (cases isCmpx with
             | false => exact ⟨hrel.1, hrel.2.1, trivial⟩
             | true =>
                 by_cases hne : (dstMask != "exec") = true
                 · simp only [hne, ite_true]; exact ⟨hrel.1, hrel.2.1, trivial⟩
                 · simp only [hne, Bool.false_eq_true, ite_false]; exact ⟨hrel.1, hrel.2.1, trivial⟩)
      dsimp only [stepAbsAmdInstr]
      cases hms : abs.masks with
      | none => exact hcmpNone
      | some ms =>
          rw [hms] at hm
          rcases hm with ⟨he, hs, hg⟩
          cases hea : abs.evalOperand a <;> cases heb : abs.evalOperand b
          all_goals try exact hcmpNone
          rw [hea] at ha; rw [heb] at hb
          dsimp only [stepAmdInstr]
          rw [abs_exact_eq ha, abs_exact_eq hb]
          dsimp only [AbsAmdMaskState.ofWave, AbsAmdMaskState.toDummyWave,
                      AmdWaveState.evalOperand, AmdWaveState.getReg]
          cases isCmpx with
          | false => exact ⟨hrel.1, hrel.2.1, by simp [AbsAmdMaskConcretizes, he, hs, hg]⟩
          | true =>
              by_cases hne : (dstMask != "exec") = true <;>
              simp only [hne, Bool.false_eq_true, ite_true, ite_false] <;>
              exact ⟨hrel.1, hrel.2.1, by simp [AbsAmdMaskConcretizes, he, hs, hg]⟩
  | movMask64 dst src => exact hmaskStep (.movMask64 dst src) trivial
  | movExecHalf isHi val => exact hmaskStep (.movExecHalf isHi val) trivial
  | saveExecAnd saveDst predSrc => exact hmaskStep (.saveExecAnd saveDst predSrc) trivial
  | notMask64 dst src => exact hmaskStep (.notMask64 dst src) trivial
  | maskBinOp op dst a b => exact hmaskStep (.maskBinOp op dst a b) trivial
  | dsMem _ _ kind _ _ dstInv? =>
      dsimp only [stepAbsAmdInstr, stepAmdInstr]
      cases kind with
      | store => exact hrel
      | load | atomic =>
          cases dstInv? with
          | none => exact hrel
          | some rng => exact AbsAmdState.concretizes_invRange hrel rng
  | globalMem _ _ isStore _ _ dstInv? =>
      dsimp only [stepAbsAmdInstr, stepAmdInstr]
      by_cases hld : (!isStore) = true
      · simp only [hld, ite_true]
        cases dstInv? with
        | none => exact hrel
        | some rng => exact AbsAmdState.concretizes_invRange hrel rng
      · simp only [hld, Bool.false_eq_true, ite_false]; exact hrel
  | laneShuffle op dst src idx idx2 =>
      have hs := abs.evalOperand_sound dyn base src hrel
      have hi := abs.evalOperand_sound dyn base idx hrel
      have hi2 := abs.evalOperand_sound dyn base idx2 hrel
      dsimp only [stepAbsAmdInstr, stepAmdInstr]
      cases hds : dyn.evalOperand src with
      | none =>
          rw [hds] at hs
          apply AbsAmdState.concretizes_setReg hrel dst
          cases has : abs.evalOperand src with
          | exact _ => rw [has] at hs; simp [AbsLaneVal.Concretizes] at hs
          | shifted _ | uniform | top => simp [AbsLaneVal.Concretizes]
      | some ds =>
          rw [hds] at hs
          apply AbsAmdState.concretizes_setReg hrel dst
          cases has : abs.evalOperand src with
          | top | uniform | shifted _ => simp [AbsLaneVal.Concretizes]
          | exact vs =>
              rw [has] at hs
              simp only [AbsLaneVal.Concretizes] at hs
              have hseq : ds = vs := funext hs
              subst hseq
              cases hai : abs.evalOperand idx with
              | exact vi =>
                  rw [hai] at hi
                  cases hdi : dyn.evalOperand idx with
                  | none => rw [hdi] at hi; simp [AbsLaneVal.Concretizes] at hi
                  | some di =>
                      rw [hdi] at hi
                      simp only [AbsLaneVal.Concretizes] at hi
                      have hieq : di = vi := funext hi
                      subst hieq
                      cases hai2 : abs.evalOperand idx2 with
                      | exact vi2 =>
                          rw [hai2] at hi2
                          cases hdi2 : dyn.evalOperand idx2 with
                          | none => rw [hdi2] at hi2; simp [AbsLaneVal.Concretizes] at hi2
                          | some di2 =>
                              rw [hdi2] at hi2
                              simp only [AbsLaneVal.Concretizes] at hi2
                              have hi2eq : di2 = vi2 := funext hi2
                              subst hi2eq
                              dsimp only
                              cases hres : evalAmdShuffle op ds (some di) (some di2) with
                              | none => simp [AbsLaneVal.Concretizes]
                              | some res => intro l; rfl
                      | shifted _ | uniform | top =>
                          cases op <;> simp [evalAmdShuffle, AbsLaneVal.Concretizes]
                          · rename_i li?; cases li? <;> simp
              | shifted _ | uniform | top =>
                  cases hai2 : abs.evalOperand idx2 with
                  | exact vi2 =>
                      cases op <;> simp [evalAmdShuffle, AbsLaneVal.Concretizes]
                      · rename_i li?; cases li? <;> simp
                  | shifted _ | uniform | top =>
                      cases op <;> simp [evalAmdShuffle, AbsLaneVal.Concretizes]
                      · rename_i li?; cases li? <;> simp
  | permlaneSwap is32 dst src =>
      have hd := abs.evalOperand_sound dyn base (.reg dst) hrel
      have hs := abs.evalOperand_sound dyn base (.reg src) hrel
      dsimp only [stepAbsAmdInstr, stepAmdInstr]
      cases had : abs.evalOperand (.reg dst) with
      | exact vd =>
          cases has : abs.evalOperand (.reg src) with
          | exact vs =>
              rw [had] at hd; rw [has] at hs
              cases hdd : dyn.evalOperand (.reg dst) with
              | none => rw [hdd] at hd; simp [AbsLaneVal.Concretizes] at hd
              | some dd =>
                  cases hds : dyn.evalOperand (.reg src) with
                  | none => rw [hds] at hs; simp [AbsLaneVal.Concretizes] at hs
                  | some ds =>
                      rw [hdd] at hd; rw [hds] at hs
                      simp only [AbsLaneVal.Concretizes] at hd hs
                      have hdeq : dd = vd := funext hd
                      have hseq : ds = vs := funext hs
                      subst hdeq; subst hseq
                      refine AbsAmdState.concretizes_setReg
                        (AbsAmdState.concretizes_setReg hrel dst _ _ (by simp [AbsLaneVal.Concretizes]))
                        src _ _ (by simp [AbsLaneVal.Concretizes])
          | shifted _ | uniform | top =>
              cases dyn.evalOperand (.reg dst) <;> cases dyn.evalOperand (.reg src) <;>
                exact AbsAmdState.concretizes_setReg
                  (AbsAmdState.concretizes_setReg hrel dst _ _ (by simp [AbsLaneVal.Concretizes]))
                  src _ _ (by simp [AbsLaneVal.Concretizes])
      | shifted _ | uniform | top =>
          cases dyn.evalOperand (.reg dst) <;> cases dyn.evalOperand (.reg src) <;>
            exact AbsAmdState.concretizes_setReg
              (AbsAmdState.concretizes_setReg hrel dst _ _ (by simp [AbsLaneVal.Concretizes]))
              src _ _ (by simp [AbsLaneVal.Concretizes])
  | invalidate rng =>
      exact AbsAmdState.concretizes_invRange hrel rng

/-- Fail-closed executable abstract verifier for parsed AMDGPU ASTs (`List AmdInstr`). -/
def checkAmdAstBcf (arch : AmdGpuArch) : AbsAmdState → List AmdInstr → Bool
  | _, [] => true
  | st, ins :: rest =>
      let okHere :=
        match ins with
        | .dsMem _ w kind addrOp offs _ =>
            let mask := st.effExecMask
            match offs with
            | [o0, o1] =>
                if (mask &&& fullWaveMask64) == 0 then true
                else
                  match st.evalOperand addrOp with
                  | .exact va =>
                      (fastMaskedAmdDualLdsStats arch kind w mask
                        (amdSiteAddrFn va o0) (amdSiteAddrFn va o1)).1
                  | .shifted va =>
                      (fastMaskedAmdDualLdsStats arch kind w mask
                        (amdSiteAddrFn va o0) (amdSiteAddrFn va o1)).1 &&
                      (List.finRange 64).all (fun l =>
                        decide (amdSiteAddrFn va o0 l < 2 ^ 31) &&
                        decide (amdSiteAddrFn va o1 l < 2 ^ 31))
                  | .uniform | .top => false
            | _ =>
                if isAtMostOneLane64 mask then true
                else
                  match st.evalOperand addrOp with
                  | .exact va =>
                      offs.all fun off =>
                        (fastMaskedAmdLdsStats arch kind w mask (amdSiteAddrFn va off)).1
                  | .shifted va =>
                      offs.all fun off =>
                        (fastMaskedAmdLdsStats arch kind w mask (amdSiteAddrFn va off)).1 &&
                        (List.finRange 64).all (fun l => decide (amdSiteAddrFn va off l < 2 ^ 31))
                  | .uniform | .top => false
        | _ => true
      okHere && checkAmdAstBcf arch (stepAbsAmdInstr st ins) rest

private def checkAmdSingleOffsOk (arch : AmdGpuArch) (kind : AccessKind) (w : AmdLdsWidth)
    (offsL : List Nat) (absMask : Nat) (absAddr : AbsLaneVal 64) : Bool :=
  if isAtMostOneLane64 absMask then true
  else match absAddr with
    | .exact va => offsL.all fun off => (fastMaskedAmdLdsStats arch kind w absMask (amdSiteAddrFn va off)).1
    | .shifted va => offsL.all fun off =>
        (fastMaskedAmdLdsStats arch kind w absMask (amdSiteAddrFn va off)).1 &&
        (List.finRange 64).all (fun l => decide (amdSiteAddrFn va off l < 2 ^ 31))
    | .uniform | .top => false

def checkAmdDsSiteOk (arch : AmdGpuArch) (kind : AccessKind) (w : AmdLdsWidth)
    (offs : List Nat) (absMask : Nat) (absAddr : AbsLaneVal 64) : Bool :=
  match offs with
  | [o0, o1] =>
      if (absMask &&& fullWaveMask64) == 0 then true
      else match absAddr with
        | .exact va => (fastMaskedAmdDualLdsStats arch kind w absMask (amdSiteAddrFn va o0) (amdSiteAddrFn va o1)).1
        | .shifted va =>
            (fastMaskedAmdDualLdsStats arch kind w absMask (amdSiteAddrFn va o0) (amdSiteAddrFn va o1)).1 &&
            (List.finRange 64).all (fun l => decide (amdSiteAddrFn va o0 l < 2 ^ 31) && decide (amdSiteAddrFn va o1 l < 2 ^ 31))
        | .uniform | .top => false
  | _ => checkAmdSingleOffsOk arch kind w offs absMask absAddr

private def amdDsSiteGoal (arch : AmdGpuArch) (kind : AccessKind) (w : AmdLdsWidth)
    (offs : List Nat) (dynMask : Nat) : Option LaneVec64 → Prop
  | some d =>
      match offs with
      | [o0, o1] => MaskedAmdDualLdsConflictFree arch kind w dynMask (amdSiteAddrFn d o0) (amdSiteAddrFn d o1)
      | _ => ∀ off ∈ offs, MaskedAmdLdsConflictFree arch kind w dynMask (amdSiteAddrFn d off)
  | none => True

theorem checkAmdDsSiteBcf_sound (arch : AmdGpuArch) (kind : AccessKind) (w : AmdLdsWidth)
    (offs : List Nat) (dynMask absMask : Nat) (absAddr : AbsLaneVal 64)
    (dynAddr : Option LaneVec64) (base : UInt32)
    (h256 : base.toNat % 256 = 0) (hbase : base.toNat < 2 ^ 31)
    (hmaskMono : ∀ l, laneActive64 dynMask l = true → laneActive64 absMask l = true)
    (hhere : checkAmdDsSiteOk arch kind w offs absMask absAddr = true)
    (hop : absAddr.Concretizes base dynAddr) :
    amdDsSiteGoal arch kind w offs dynMask dynAddr := by
  unfold checkAmdDsSiteOk at hhere
  unfold amdDsSiteGoal
  cases dynAddr with
  | none => trivial
  | some d =>
      have hsingleList : ∀ (offsL : List Nat),
          checkAmdSingleOffsOk arch kind w offsL absMask absAddr = true →
          ∀ off ∈ offsL, MaskedAmdLdsConflictFree arch kind w dynMask (amdSiteAddrFn d off) := by
        intro offsL hok off hoff
        unfold checkAmdSingleOffsOk at hok
        apply maskedAmdLdsConflictFree_mono arch kind w dynMask absMask _ hmaskMono
        by_cases hone : isAtMostOneLane64 absMask = true
        · exact maskedAmdLdsConflictFree_of_isAtMostOneLane64 arch kind w _ _ hone
        · simp only [hone, Bool.false_eq_true, ite_false] at hok
          cases absAddr with
          | top | uniform => cases hok
          | exact va =>
              rw [List.all_eq_true] at hok; rw [funext hop]
              exact (fastMaskedAmdLdsStats_bcf_iff arch kind w _ _).mp (hok off hoff)
          | shifted va =>
              rw [List.all_eq_true] at hok
              have hpair := hok off hoff
              rw [Bool.and_eq_true] at hpair
              have hlt : ∀ l, amdSiteAddrFn va off l < 2 ^ 31 := by
                have h' := hpair.2
                simp only [List.all_eq_true, List.mem_finRange, decide_eq_true_eq, forall_const] at h'
                exact h'
              rw [funext hop]
              exact (maskedAmdLdsConflictFree_amdSite_shifted arch kind w _ va off base h256 hbase hlt).mpr
                ((fastMaskedAmdLdsStats_bcf_iff arch kind w _ _).mp hpair.1)
      cases offs with
      | nil => intro _ h; cases h
      | cons o0 tl =>
          cases tl with
          | nil => exact hsingleList [o0] hhere
          | cons o1 tl2 =>
              cases tl2 with
              | nil =>
                  dsimp only at hhere ⊢
                  apply maskedAmdDualLdsConflictFree_mono arch kind w dynMask absMask _ _ hmaskMono
                  by_cases hemp : ((absMask &&& fullWaveMask64) == 0) = true
                  · exact maskedAmdDualLdsConflictFree_of_emptyMask64 arch kind w _ _ _ hemp
                  · simp only [hemp, Bool.false_eq_true, ite_false] at hhere
                    cases absAddr with
                    | top | uniform => cases hhere
                    | exact va =>
                        rw [funext hop]
                        exact (fastMaskedAmdDualLdsStats_bcf_iff arch kind w _ _ _).mp hhere
                    | shifted va =>
                        rw [Bool.and_eq_true] at hhere
                        have hlt : ∀ l, amdSiteAddrFn va o0 l < 2 ^ 31 ∧ amdSiteAddrFn va o1 l < 2 ^ 31 := by
                          have h' := hhere.2
                          simp only [List.all_eq_true, List.mem_finRange, Bool.and_eq_true,
                                     decide_eq_true_eq, forall_const] at h'
                          exact h'
                        rw [funext hop]
                        exact (maskedAmdDualLdsConflictFree_amdSite_shifted arch kind w _ va o0 o1
                          base h256 hbase (fun l => (hlt l).1) (fun l => (hlt l).2)).mpr
                          ((fastMaskedAmdDualLdsStats_bcf_iff arch kind w _ _ _).mp hhere.1)
              | cons o2 tail => exact hsingleList (o0 :: o1 :: o2 :: tail) hhere

/-- **End-to-End Soundness Theorem for Parsed AMDGPU ASTs (`checkAmdAstBcf_sound`):**
    If `checkAmdAstBcf arch abs prog = true` (with `8 ≤ abs.alignBits ≤ 31`, e.g., 256B alignment
    covering both CDNA3 and CDNA4), then for EVERY `2^alignBits`-aligned runtime base offset
    `base : UInt32` (`< 2 GiB`) and EVERY dynamic wavefront state `dyn` concretizing `abs`,
    EVERY `dsMem` instruction reached during exact 64-lane AMDGPU execution provably satisfies
    `MaskedAmdLdsConflictFree` (or `MaskedAmdDualLdsConflictFree` for dual-offset ops). -/
theorem checkAmdAstBcf_sound (arch : AmdGpuArch) (abs : AbsAmdState) (prog : List AmdInstr)
    (hlo : 8 ≤ abs.alignBits) (hhi : abs.alignBits ≤ 31)
    (hchk : checkAmdAstBcf arch abs prog = true) :
    ∀ (base : UInt32), base.toNat % 2 ^ abs.alignBits = 0 → base.toNat < 2 ^ 31 →
    ∀ (dyn : AmdWaveState), abs.Concretizes base dyn →
      AllSlicedSitesBcf arch dyn prog := by
  induction prog generalizing abs with
  | nil => intro _ _ _ _ _; trivial
  | cons ins rest ih =>
      intro base halign hbase dyn hrel
      simp only [checkAmdAstBcf, Bool.and_eq_true] at hchk
      rcases hchk with ⟨hhere, hrest⟩
      unfold AllSlicedSitesBcf
      constructor
      · cases ins with
        | dsMem _ w kind addrOp offs _ =>
            exact checkAmdDsSiteBcf_sound arch kind w offs _ _ _ _ base
              (by simpa using mod_pow2_of_ge hlo halign) hbase
              (abs.effExecMask_mono dyn base hrel) hhere
              (abs.evalOperand_sound dyn base addrOp hrel)
        | _ => trivial
      · have hbits' : (stepAbsAmdInstr abs ins).alignBits = abs.alignBits :=
          stepAbsAmdInstr_alignBits abs ins
        exact ih (stepAbsAmdInstr abs ins) (by omega) (by omega) hrest base
          (by rw [hbits']; exact halign) hbase (stepAmdInstr dyn ins)
          (stepAbsAmdInstr_sound abs dyn base ins (by omega) halign hrel)

/-! ### 5. Sharp GCD-Reduced Affine-Loop Lifting Theorems (`∀ k : Nat`) -/

/-- Exact minimal affine loop period modulo 128B for NVIDIA SMEM (`128 / gcd(128, stride)`). -/
def ptxAffinePeriod (stride : Nat) : Nat :=
  128 / Nat.gcd 128 stride

/-- Exact minimal affine loop period modulo 256B for AMD CDNA3+CDNA4 LDS (`256 / gcd(256, stride)`). -/
def amdAffinePeriod (stride : Nat) : Nat :=
  256 / Nat.gcd 256 stride

private theorem period_pos (M stride : Nat) (hM : 0 < M) : 0 < M / Nat.gcd M stride :=
  Nat.div_gcd_pos_of_pos_left stride hM

private theorem period_mul_stride (M stride : Nat) :
    (M / Nat.gcd M stride) * stride = M * (stride / Nat.gcd M stride) := by
  have h1 : Nat.gcd M stride * (M / Nat.gcd M stride) = M :=
    Nat.mul_div_cancel' (Nat.gcd_dvd_left M stride)
  have h2 : Nat.gcd M stride * (stride / Nat.gcd M stride) = stride :=
    Nat.mul_div_cancel' (Nat.gcd_dvd_right M stride)
  calc (M / Nat.gcd M stride) * stride
      = (M / Nat.gcd M stride) * (Nat.gcd M stride * (stride / Nat.gcd M stride)) :=
          congrArg ((M / Nat.gcd M stride) * ·) h2.symm
    _ = (Nat.gcd M stride * (M / Nat.gcd M stride)) * (stride / Nat.gcd M stride) := by ac_rfl
    _ = M * (stride / Nat.gcd M stride) := by rw [h1]

private theorem affine_period_decomp {n : Nat} (M stride k : Nat) (base : Fin n → Nat) :
    (fun l => base l + k * stride) =
      (fun l => (base l + (k % (M / Nat.gcd M stride)) * stride) +
        M * ((k / (M / Nat.gcd M stride)) * (stride / Nat.gcd M stride))) := by
  let P := M / Nat.gcd M stride
  have hk : k = k % P + P * (k / P) := by have := Nat.div_add_mod k P; omega
  have hPs : P * stride = M * (stride / Nat.gcd M stride) := period_mul_stride M stride
  funext l
  calc base l + k * stride
      = base l + (k % P + P * (k / P)) * stride := by rw [← hk]
    _ = base l + ((k % P) * stride + (P * (k / P)) * stride) := by rw [Nat.add_mul]
    _ = (base l + (k % P) * stride) + (k / P) * (P * stride) := by rw [Nat.add_assoc]; congr 1; ac_rfl
    _ = (base l + (k % P) * stride) + M * ((k / P) * (stride / Nat.gcd M stride)) := by rw [hPs]; congr 1; ac_rfl

/-- **Sharp GCD Affine-Loop Periodicity (NVIDIA SMEM):**
    Checking `k < 128 / Nat.gcd 128 stride` proves `MaskedBankConflictFree` for **ALL `k : Nat`**. -/
theorem maskedBankConflictFree_affine_forall_k_gcd (kind : AccessKind) (w : AccessWidth)
    (mask : Nat) (base : Fin 32 → Nat) (stride : Nat)
    (hper : ∀ k < ptxAffinePeriod stride,
      MaskedBankConflictFree kind w mask (fun l => base l + k * stride)) :
    ∀ k : Nat, MaskedBankConflictFree kind w mask (fun l => base l + k * stride) := by
  intro k
  rw [affine_period_decomp 128 stride k base, maskedBankConflictFree_add_const_mul_128]
  exact hper (k % ptxAffinePeriod stride) (Nat.mod_lt k (period_pos 128 stride (by decide)))

/-- Executable GCD-period certificate helper for NVIDIA SMEM (`k ∈ [0, 128 / gcd(128, stride))`). -/
theorem maskedBankConflictFree_affine_forall_k_of_checkGcd (kind : AccessKind) (w : AccessWidth)
    (mask : Nat) (base : Fin 32 → Nat) (stride : Nat)
    (hchk : (List.range (ptxAffinePeriod stride)).all
      (fun k => (fastMaskedBankStats kind w mask (fun l => base l + k * stride)).1) = true) :
    ∀ k : Nat, MaskedBankConflictFree kind w mask (fun l => base l + k * stride) := by
  apply maskedBankConflictFree_affine_forall_k_gcd kind w mask base stride
  intro k hk
  rw [List.all_eq_true] at hchk
  exact (fastMaskedBankStats_bcf_iff kind w mask _).mp (hchk k (List.mem_range.mpr hk))

/-- **Sharp GCD Affine-Loop Periodicity (AMD CDNA3 + CDNA4 LDS):**
    Checking `k < 256 / Nat.gcd 256 stride` proves `MaskedAmdLdsConflictFree` for **ALL `k : Nat`**
    on BOTH `cdna3` and `cdna4`. -/
theorem maskedAmdLdsConflictFree_affine_forall_k_gcd (arch : AmdGpuArch) (kind : AccessKind)
    (w : AmdLdsWidth) (mask : Nat) (base : Fin 64 → Nat) (stride : Nat)
    (hper : ∀ k < amdAffinePeriod stride,
      MaskedAmdLdsConflictFree arch kind w mask (fun l => base l + k * stride)) :
    ∀ k : Nat, MaskedAmdLdsConflictFree arch kind w mask (fun l => base l + k * stride) := by
  intro k
  rw [affine_period_decomp 256 stride k base, maskedAmdLdsConflictFree_add_const_mul_256]
  exact hper (k % amdAffinePeriod stride) (Nat.mod_lt k (period_pos 256 stride (by decide)))

/-- Executable GCD-period certificate helper for AMD CDNA3+CDNA4 LDS. -/
theorem maskedAmdLdsConflictFree_affine_forall_k_of_checkGcd (arch : AmdGpuArch) (kind : AccessKind)
    (w : AmdLdsWidth) (mask : Nat) (base : Fin 64 → Nat) (stride : Nat)
    (hchk : (List.range (amdAffinePeriod stride)).all
      (fun k => (fastMaskedAmdLdsStats arch kind w mask (fun l => base l + k * stride)).1) = true) :
    ∀ k : Nat, MaskedAmdLdsConflictFree arch kind w mask (fun l => base l + k * stride) := by
  apply maskedAmdLdsConflictFree_affine_forall_k_gcd arch kind w mask base stride
  intro k hk
  rw [List.all_eq_true] at hchk
  exact (fastMaskedAmdLdsStats_bcf_iff arch kind w mask _).mp (hchk k (List.mem_range.mpr hk))

/-- **Sharp GCD Affine-Loop Periodicity (AMD Dual-Offset `ds_read2*`/`ds_write2*`):** -/
theorem maskedAmdDualLdsConflictFree_affine_forall_k_gcd (arch : AmdGpuArch) (kind : AccessKind)
    (w : AmdLdsWidth) (mask : Nat) (base0 base1 : Fin 64 → Nat) (stride : Nat)
    (hper : ∀ k < amdAffinePeriod stride,
      MaskedAmdDualLdsConflictFree arch kind w mask
        (fun l => base0 l + k * stride) (fun l => base1 l + k * stride)) :
    ∀ k : Nat, MaskedAmdDualLdsConflictFree arch kind w mask
      (fun l => base0 l + k * stride) (fun l => base1 l + k * stride) := by
  intro k
  rw [affine_period_decomp 256 stride k base0, affine_period_decomp 256 stride k base1,
      maskedAmdDualLdsConflictFree_add_const_mul_256]
  exact hper (k % amdAffinePeriod stride) (Nat.mod_lt k (period_pos 256 stride (by decide)))

/-! #### AST-Level Affine-Loop Soundness (`∀ k : Nat` over Parsed Loop Bodies) -/

/-- Executable checker for a parsed NVPTX loop body with induction register `ivReg` carrying
    `base + k * stride`: checks `r ∈ [0, 128 / Nat.gcd 128 stride)` once. -/
def checkPtxAffineLoopAstBcf (absInit : AbsPtxState) (ivReg : String)
    (stride : Nat) (body : List PtxInstr) : Bool :=
  (List.range (ptxAffinePeriod stride)).all fun r =>
    let stR := { absInit.setReg ivReg (.shifted (laneVec32Const (UInt32.ofNat (r * stride))))
                 with alignBits := 7 }
    checkPtxAstBcf stR body

/-- Predicate asserting an abstract PTX state contains no `base`-dependent (`shifted`) values
    outside `ivReg` (e.g., `AbsPtxState.init` or any exact initial register map). -/
def AbsPtxState.BaseIndependentExcept (abs : AbsPtxState) (ivReg : String) : Prop :=
  ∀ r : String, r ≠ ivReg →
    match abs.regs r with
    | .shifted _ => False
    | _ => True

/-- **AST-Level Affine-Loop Soundness Theorem (NVPTX):**
    Checking `checkPtxAffineLoopAstBcf absInit ivReg stride body = true` over the finite GCD
    period `r ∈ [0, 128 / Nat.gcd 128 stride)` proves `AllPtxSitesBcf` for **ALL loop iterations
    `k : Nat`** and **ALL 128B-aligned runtime bases `base : UInt32`** (`base + k * stride < 2^31`). -/
theorem checkPtxAffineLoopAstBcf_sound (absInit : AbsPtxState) (ivReg : String)
    (stride : Nat) (body : List PtxInstr)
    (hindep : absInit.BaseIndependentExcept ivReg)
    (hchk : checkPtxAffineLoopAstBcf absInit ivReg stride body = true) :
    ∀ (k : Nat) (base : UInt32),
      base.toNat % 128 = 0 →
      base.toNat + k * stride < 2 ^ 31 →
      ∀ (dyn0 : PtxWarpState),
        absInit.Concretizes base dyn0 →
        AllPtxSitesBcf (dyn0.setReg ivReg (some (laneVec32Const (base + UInt32.ofNat (k * stride))))) body := by
  intro k base halign hbound dyn0 hrel0
  let P := ptxAffinePeriod stride
  let r := k % P
  let q := k / P
  have hPpos : 0 < P := period_pos 128 stride (by decide)
  have hrLt : r < P := Nat.mod_lt k hPpos
  have hkEq : k = r + P * q := by
    dsimp only [r, q]
    have := Nat.div_add_mod k P
    omega
  have hPs : P * stride = 128 * (stride / Nat.gcd 128 stride) := period_mul_stride 128 stride
  have hPqStride : (P * q) * stride = 128 * (q * (stride / Nat.gcd 128 stride)) := by
    calc (P * q) * stride = q * (P * stride) := by ac_rfl
      _ = q * (128 * (stride / Nat.gcd 128 stride)) := by rw [hPs]
      _ = 128 * (q * (stride / Nat.gcd 128 stride)) := by ac_rfl
  have hkStride : k * stride = r * stride + (P * q) * stride := by
    calc k * stride = (r + P * q) * stride := by rw [← hkEq]
      _ = r * stride + (P * q) * stride := Nat.add_mul r (P * q) stride
  let base' : UInt32 := base + UInt32.ofNat ((P * q) * stride)
  have hPqLt : (P * q) * stride < 2 ^ 32 := by omega
  have hbase'ToNat : base'.toNat = base.toNat + (P * q) * stride := by
    dsimp only [base']
    rw [UInt32.toNat_add, UInt32.toNat_ofNat', Nat.mod_eq_of_lt hPqLt]
    exact Nat.mod_eq_of_lt (by omega)
  have hbase'Lt : base'.toNat < 2 ^ 31 := by omega
  have hbase'Align : base'.toNat % 2 ^ 7 = 0 := by
    rw [hbase'ToNat, hPqStride]
    have : (2 : Nat) ^ 7 = 128 := by decide
    rw [this]
    omega
  have hivEq : UInt32.ofNat (r * stride) + base' = base + UInt32.ofNat (k * stride) := by
    apply UInt32.toNat.inj
    have hrLt32 : r * stride < 2 ^ 32 := by omega
    have hkLt32 : k * stride < 2 ^ 32 := by omega
    rw [UInt32.toNat_add, hbase'ToNat, UInt32.toNat_add, UInt32.toNat_ofNat', UInt32.toNat_ofNat',
        Nat.mod_eq_of_lt hrLt32, Nat.mod_eq_of_lt hkLt32,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  let stR : AbsPtxState :=
    { absInit.setReg ivReg (.shifted (laneVec32Const (UInt32.ofNat (r * stride)))) with alignBits := 7 }
  have hchkR : checkPtxAstBcf stR body = true := by
    unfold checkPtxAffineLoopAstBcf at hchk
    rw [List.all_eq_true] at hchk
    exact hchk r (List.mem_range.mpr hrLt)
  have hrelR : stR.Concretizes base'
      (dyn0.setReg ivReg (some (laneVec32Const (base + UInt32.ofNat (k * stride))))) := by
    refine ⟨fun reg => ?_, hrel0.2⟩
    dsimp only [stR, AbsPtxState.setReg, PtxWarpState.setReg]
    by_cases heq : (reg == ivReg) = true
    · simp only [heq, ite_true]
      intro _
      exact hivEq.symm
    · simp only [heq, Bool.false_eq_true, ite_false]
      have hne : reg ≠ ivReg := fun h => heq (beq_iff_eq.mpr h)
      have hind := hindep reg hne
      have hreg := hrel0.1 reg
      cases hab : absInit.regs reg with
      | top => trivial
      | uniform =>
          rw [hab] at hreg
          exact AbsLaneVal.concretizes_uniform_indep base base' _ hreg
      | exact v =>
          rw [hab] at hreg
          exact AbsLaneVal.concretizes_exact_indep base base' v _ hreg
      | shifted v => rw [hab] at hind; exact False.elim hind
  exact checkPtxAstBcf_sound stR body (Nat.le_refl 7) (by decide : 7 ≤ 31) hchkR base' hbase'Align hbase'Lt _ hrelR

/-- Executable checker for a parsed AMDGPU loop body with induction register `ivReg` carrying
    `base + k * stride`: checks `r ∈ [0, 256 / Nat.gcd 256 stride)` once (covers BOTH CDNA3 & CDNA4). -/
def checkAmdAffineLoopAstBcf (arch : AmdGpuArch) (absInit : AbsAmdState) (ivReg : AmdReg)
    (stride : Nat) (body : List AmdInstr) : Bool :=
  (List.range (amdAffinePeriod stride)).all fun r =>
    let stR := { absInit.setReg ivReg (.shifted (laneVecConst (UInt32.ofNat (r * stride))))
                 with alignBits := 8 }
    checkAmdAstBcf arch stR body

/-- Predicate asserting an abstract AMDGPU state contains no `base`-dependent (`shifted`) values
    outside `ivReg`. -/
def AbsAmdState.BaseIndependentExcept (abs : AbsAmdState) (ivReg : AmdReg) : Prop :=
  (∀ i : Nat, (ivReg.kind = .vgpr → i ≠ ivReg.idx) →
    match abs.vregs i with | .shifted _ => False | _ => True) ∧
  (∀ i : Nat, (ivReg.kind = .sgpr → i ≠ ivReg.idx) →
    match abs.sregs i with | .shifted _ => False | _ => True)

/-- **AST-Level Affine-Loop Soundness Theorem (AMDGPU CDNA3 & CDNA4):**
    Checking `checkAmdAffineLoopAstBcf arch absInit ivReg stride body = true` over the finite GCD
    period `r ∈ [0, 256 / Nat.gcd 256 stride)` proves `AllSlicedSitesBcf` for **ALL loop iterations
    `k : Nat`** and **ALL 256B-aligned runtime bases `base : UInt32`** (`base + k * stride < 2^31`). -/
theorem checkAmdAffineLoopAstBcf_sound (arch : AmdGpuArch) (absInit : AbsAmdState) (ivReg : AmdReg)
    (stride : Nat) (body : List AmdInstr)
    (hindep : absInit.BaseIndependentExcept ivReg)
    (hchk : checkAmdAffineLoopAstBcf arch absInit ivReg stride body = true) :
    ∀ (k : Nat) (base : UInt32),
      base.toNat % 256 = 0 →
      base.toNat + k * stride < 2 ^ 31 →
      ∀ (dyn0 : AmdWaveState),
        absInit.Concretizes base dyn0 →
        AllSlicedSitesBcf arch
          (dyn0.setReg ivReg (some (laneVecConst (base + UInt32.ofNat (k * stride))))) body := by
  intro k base halign hbound dyn0 hrel0
  let P := amdAffinePeriod stride
  let r := k % P
  let q := k / P
  have hPpos : 0 < P := period_pos 256 stride (by decide)
  have hrLt : r < P := Nat.mod_lt k hPpos
  have hkEq : k = r + P * q := by
    dsimp only [r, q]
    have := Nat.div_add_mod k P
    omega
  have hPs : P * stride = 256 * (stride / Nat.gcd 256 stride) := period_mul_stride 256 stride
  have hPqStride : (P * q) * stride = 256 * (q * (stride / Nat.gcd 256 stride)) := by
    calc (P * q) * stride = q * (P * stride) := by ac_rfl
      _ = q * (256 * (stride / Nat.gcd 256 stride)) := by rw [hPs]
      _ = 256 * (q * (stride / Nat.gcd 256 stride)) := by ac_rfl
  have hkStride : k * stride = r * stride + (P * q) * stride := by
    calc k * stride = (r + P * q) * stride := by rw [← hkEq]
      _ = r * stride + (P * q) * stride := Nat.add_mul r (P * q) stride
  let base' : UInt32 := base + UInt32.ofNat ((P * q) * stride)
  have hPqLt : (P * q) * stride < 2 ^ 32 := by omega
  have hbase'ToNat : base'.toNat = base.toNat + (P * q) * stride := by
    dsimp only [base']
    rw [UInt32.toNat_add, UInt32.toNat_ofNat', Nat.mod_eq_of_lt hPqLt]
    exact Nat.mod_eq_of_lt (by omega)
  have hbase'Lt : base'.toNat < 2 ^ 31 := by omega
  have hbase'Align : base'.toNat % 2 ^ 8 = 0 := by
    rw [hbase'ToNat, hPqStride]
    have : (2 : Nat) ^ 8 = 256 := by decide
    rw [this]
    omega
  have hivEq : UInt32.ofNat (r * stride) + base' = base + UInt32.ofNat (k * stride) := by
    apply UInt32.toNat.inj
    have hrLt32 : r * stride < 2 ^ 32 := by omega
    have hkLt32 : k * stride < 2 ^ 32 := by omega
    rw [UInt32.toNat_add, hbase'ToNat, UInt32.toNat_add, UInt32.toNat_ofNat', UInt32.toNat_ofNat',
        Nat.mod_eq_of_lt hrLt32, Nat.mod_eq_of_lt hkLt32,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  let stR : AbsAmdState :=
    { absInit.setReg ivReg (.shifted (laneVecConst (UInt32.ofNat (r * stride)))) with alignBits := 8 }
  have hchkR : checkAmdAstBcf arch stR body = true := by
    unfold checkAmdAffineLoopAstBcf at hchk
    rw [List.all_eq_true] at hchk
    exact hchk r (List.mem_range.mpr hrLt)
  have hrelR : stR.Concretizes base'
      (dyn0.setReg ivReg (some (laneVecConst (base + UInt32.ofNat (k * stride))))) := by
    cases ivReg with
    | mk kind idx =>
        cases kind with
        | vgpr =>
            refine ⟨fun i => ?_, fun i => ?_, ?_⟩
            · dsimp only [stR, AbsAmdState.setReg, AmdWaveState.setReg]
              by_cases heq : (i == idx) = true
              · simp only [heq, ite_true]
                intro _; exact hivEq.symm
              · simp only [heq, Bool.false_eq_true, ite_false]
                have hne : i ≠ idx := fun h => heq (beq_iff_eq.mpr h)
                have hind := hindep.1 i (fun _ => hne)
                have hreg := hrel0.1 i
                cases hab : absInit.vregs i with
                | top => trivial
                | uniform =>
                    rw [hab] at hreg
                    exact AbsLaneVal.concretizes_uniform_indep base base' _ hreg
                | exact v =>
                    rw [hab] at hreg
                    exact AbsLaneVal.concretizes_exact_indep base base' v _ hreg
                | shifted v => rw [hab] at hind; exact False.elim hind
            · dsimp only [stR, AbsAmdState.setReg, AmdWaveState.setReg]
              have hind := hindep.2 i (fun h => by cases h)
              have hreg := hrel0.2.1 i
              cases hab : absInit.sregs i with
              | top => trivial
              | uniform =>
                  rw [hab] at hreg
                  exact AbsLaneVal.concretizes_uniform_indep base base' _ hreg
              | exact v =>
                  rw [hab] at hreg
                  exact AbsLaneVal.concretizes_exact_indep base base' v _ hreg
              | shifted v => rw [hab] at hind; exact False.elim hind
            · have hm := hrel0.2.2
              cases hms : absInit.masks with
              | none => simp [stR, AbsAmdState.setReg, AbsAmdMaskConcretizes, hms]
              | some ms =>
                  rw [hms] at hm
                  simpa [stR, AbsAmdState.setReg, AmdWaveState.setReg, AbsAmdMaskConcretizes, hms] using hm
        | sgpr =>
            refine ⟨fun i => ?_, fun i => ?_, ?_⟩
            · dsimp only [stR, AbsAmdState.setReg, AmdWaveState.setReg]
              have hind := hindep.1 i (fun h => by cases h)
              have hreg := hrel0.1 i
              cases hab : absInit.vregs i with
              | top => trivial
              | uniform =>
                  rw [hab] at hreg
                  exact AbsLaneVal.concretizes_uniform_indep base base' _ hreg
              | exact v =>
                  rw [hab] at hreg
                  exact AbsLaneVal.concretizes_exact_indep base base' v _ hreg
              | shifted v => rw [hab] at hind; exact False.elim hind
            · dsimp only [stR, AbsAmdState.setReg, AmdWaveState.setReg]
              by_cases heq : (i == idx) = true
              · simp only [heq, ite_true]
                intro _; exact hivEq.symm
              · simp only [heq, Bool.false_eq_true, ite_false]
                have hne : i ≠ idx := fun h => heq (beq_iff_eq.mpr h)
                have hind := hindep.2 i (fun _ => hne)
                have hreg := hrel0.2.1 i
                cases hab : absInit.sregs i with
                | top => trivial
                | uniform =>
                    rw [hab] at hreg
                    exact AbsLaneVal.concretizes_uniform_indep base base' _ hreg
                | exact v =>
                    rw [hab] at hreg
                    exact AbsLaneVal.concretizes_exact_indep base base' v _ hreg
                | shifted v => rw [hab] at hind; exact False.elim hind
            · have hm := hrel0.2.2
              cases hms : absInit.masks with
              | none => simp [stR, AbsAmdState.setReg, AbsAmdMaskConcretizes, hms]
              | some ms =>
                  rw [hms] at hm
                  simpa [stR, AbsAmdState.setReg, AmdWaveState.setReg, AbsAmdMaskConcretizes, hms] using hm
  exact checkAmdAstBcf_sound arch stR body (Nat.le_refl 8) (by decide : 8 ≤ 31) hchkR base' hbase'Align hbase'Lt _ hrelR


end TileCert.Isa
