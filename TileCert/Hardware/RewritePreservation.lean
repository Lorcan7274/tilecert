/-
  TileCert.Hardware.RewritePreservation
  =====================================
  Mechanized semantic preservation, alignment preservation, and memory-footprint
  bounds for coordinated producer-consumer GPU shared-memory layout rewrites:

  1. Generic shared-memory store model (`SmemState`, `writeMem`, `writeBatch`) and
     domain-injective read-after-write equivalence (`rewrite_writeBatch_preserves_read`).
  2. CUTLASS `Swizzle<B, M, S>` rewrites (`sw.Valid`):
     - Exact coordinated read-after-write semantic equivalence (`swizzle_rewrite_preserves_semantics`)
     - `2^k`-byte alignment preservation (`swizzle_preserves_alignment`, `k ≤ sw.M`)
     - Intra-element contiguity / zero tearing (`swizzle_preserves_element_contiguity`, `k ≤ sw.M`)
     - Exact zero-overhead footprint preservation (`swizzle_preserves_footprint_aligned`)
     - Combined `certified_swizzle_rewrite_sound` theorem (BCF + semantics + alignment + footprint)
  3. 2D Row-Padding rewrites (`padTransform rowWidth pad`):
     - Global injectivity (`padTransform_injective`)
     - Coordinated read-after-write equivalence (`padTransform_rewrite_preserves_semantics`)
     - Alignment preservation (`padTransform_preserves_alignment`)
     - Exact SMEM footprint bound (`padTransform_footprint_bound`)
     - Combined `certified_rowpad_rewrite_sound` theorem.
  4. Arbitrary `GF(2)` Linear Layouts (`GF2LinearLayout`):
     - Verified semantic preservation from `checkTrivialKernel L = true`
       (`gf2_rewrite_preserves_semantics`)
     - Exact output-space footprint bound (`< 2^L.outBits`) from `WellFormed L`
       (`gf2_footprint_bound`)
     - Combined `certified_gf2_rewrite_sound` theorem.

  Zero external dependencies (Lean 4 core Init/Std only).
  Zero `sorry`, zero `native_decide`, only standard Lean axioms.
-/

import TileCert.Swizzle
import TileCert.Hardware.BankModel
import TileCert.Hardware.LinearLayout

namespace TileCert.Hardware

/-! ### 1. Generic Shared-Memory Store & Coordinated Rewrite Equivalence -/

/-- Abstract shared-memory state mapping addresses to stored values. -/
abbrev SmemState (Addr Val : Type) := Addr → Val

/-- Single-address write to shared memory. -/
def writeMem {Addr Val : Type} [DecidableEq Addr]
    (mem : SmemState Addr Val) (a : Addr) (v : Val) : SmemState Addr Val :=
  fun x => if x = a then v else mem x

/-- Sequential batch of writes (e.g., all stores executed by producer warps before a barrier). -/
def writeBatch {Addr Val : Type} [DecidableEq Addr]
    (mem : SmemState Addr Val) (writes : List (Addr × Val)) : SmemState Addr Val :=
  writes.foldl (fun m av => writeMem m av.1 av.2) mem

/-- Rewrite every write's destination address through a layout transform `T`. -/
def mapWrites {Addr Addr' Val : Type} (T : Addr → Addr')
    (writes : List (Addr × Val)) : List (Addr' × Val) :=
  writes.map (fun av => (T av.1, av.2))

/-- Domain-restricted injectivity of a layout transform `T`. -/
def InjectiveOn {Addr Addr' : Type} (Dom : Addr → Prop) (T : Addr → Addr') : Prop :=
  ∀ a b, Dom a → Dom b → T a = T b → a = b

/-- Two memory states `mem` (original) and `mem'` (rewritten under `T`) agree on `Dom`. -/
def StatesAgreeOn {Addr Addr' Val : Type} (Dom : Addr → Prop) (T : Addr → Addr')
    (mem : SmemState Addr Val) (mem' : SmemState Addr' Val) : Prop :=
  ∀ a, Dom a → mem' (T a) = mem a

/-- Single coordinated write preserves agreement on `Dom` whenever `T` is injective on `Dom`. -/
theorem rewrite_writeMem_preserves_agreement
    {Addr Addr' Val : Type} [DecidableEq Addr] [DecidableEq Addr']
    {Dom : Addr → Prop} {T : Addr → Addr'}
    (hinj : InjectiveOn Dom T)
    {mem : SmemState Addr Val} {mem' : SmemState Addr' Val}
    (hagree : StatesAgreeOn Dom T mem mem')
    {a : Addr} (ha : Dom a) (v : Val) :
    StatesAgreeOn Dom T (writeMem mem a v) (writeMem mem' (T a) v) := by
  intro b hb
  unfold writeMem
  by_cases hba : b = a
  · subst hba
    simp
  · have hne : T b ≠ T a := fun heq => hba (hinj b a hb ha heq)
    simp [hba, hne, hagree b hb]

/-- **Generic Batch Semantic Preservation Theorem:**
    Under any layout transform `T` injective on `Dom`, if every producer write targets an
    address in `Dom`, then executing the rewritten write batch on a matching initial memory
    yields the exact same value on every consumer read `T b` (`b ∈ Dom`) as the original kernel. -/
theorem rewrite_writeBatch_preserves_read
    {Addr Addr' Val : Type} [DecidableEq Addr] [DecidableEq Addr']
    {Dom : Addr → Prop} {T : Addr → Addr'}
    (hinj : InjectiveOn Dom T)
    (writes : List (Addr × Val))
    (hdom : ∀ av ∈ writes, Dom av.1)
    {mem : SmemState Addr Val} {mem' : SmemState Addr' Val}
    (hagree : StatesAgreeOn Dom T mem mem') :
    StatesAgreeOn Dom T (writeBatch mem writes) (writeBatch mem' (mapWrites T writes)) := by
  induction writes generalizing mem mem' with
  | nil =>
      simpa [writeBatch, mapWrites] using hagree
  | cons av rest ih =>
      simp only [writeBatch, mapWrites, List.map_cons, List.foldl_cons]
      have hav : Dom av.1 := hdom av (by simp)
      have hrest : ∀ p ∈ rest, Dom p.1 := fun p hp => hdom p (by simp [hp])
      have hstep := rewrite_writeMem_preserves_agreement hinj hagree hav av.2
      exact ih hrest hstep

/-- Global injectivity specializes `rewrite_writeBatch_preserves_read` with `Dom := fun _ => True`. -/
theorem rewrite_writeBatch_preserves_read_global
    {Addr Addr' Val : Type} [DecidableEq Addr] [DecidableEq Addr']
    {T : Addr → Addr'}
    (hinj : ∀ a b, T a = T b → a = b)
    (writes : List (Addr × Val))
    {mem : SmemState Addr Val} {mem' : SmemState Addr' Val}
    (hagree : ∀ a, mem' (T a) = mem a) (b : Addr) :
    writeBatch mem' (mapWrites T writes) (T b) = writeBatch mem writes b := by
  have h := rewrite_writeBatch_preserves_read (Dom := fun _ => True)
    (fun a b _ _ heq => hinj a b heq) writes (fun _ _ => trivial) (fun a _ => hagree a)
  exact h b trivial

/-! ### 2. BitVec Arithmetic Helpers for Alignment & Footprint Bounds -/

private theorem bitvec_toNat_mod_two_pow_eq_iff {w k : Nat} (x y : BitVec w) :
    x.toNat % 2 ^ k = y.toNat % 2 ^ k ↔ ∀ i, i < k → x.getLsbD i = y.getLsbD i := by
  constructor
  · intro hmod i hi
    have hx : x.getLsbD i = (x.toNat % 2 ^ k).testBit i := by
      rw [Nat.testBit_mod_two_pow, BitVec.getLsbD]
      simp [hi]
    have hy : y.getLsbD i = (y.toNat % 2 ^ k).testBit i := by
      rw [Nat.testBit_mod_two_pow, BitVec.getLsbD]
      simp [hi]
    rw [hx, hy, hmod]
  · intro hbits
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
    by_cases hi : i < k
    · simp only [hi, decide_true, Bool.true_and]
      have h := hbits i hi
      simpa [BitVec.getLsbD] using h
    · simp [hi]

private theorem bitvec_toNat_div_two_pow_eq_of_high_bits {w n : Nat} (x y : BitVec w)
    (hhigh : ∀ i, n ≤ i → x.getLsbD i = y.getLsbD i) :
    x.toNat / 2 ^ n = y.toNat / 2 ^ n := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_div_two_pow, Nat.testBit_div_two_pow]
  have h := hhigh (j + n) (by omega)
  simpa [BitVec.getLsbD] using h

private theorem nat_xor_lt_two_pow {a b n : Nat} (ha : a < 2 ^ n) (hb : b < 2 ^ n) :
    a ^^^ b < 2 ^ n := by
  have hhi : ∀ i, n ≤ i → (a ^^^ b).testBit i = false := by
    intro i hi
    rw [Nat.testBit_xor]
    have hpow : 2 ^ n ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) hi
    have ha0 : a.testBit i = false := by
      rw [Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt (Nat.lt_of_lt_of_le ha hpow)]; decide
    have hb0 : b.testBit i = false := by
      rw [Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt (Nat.lt_of_lt_of_le hb hpow)]; decide
    simp [ha0, hb0]
  have hmod : a ^^^ b = (a ^^^ b) % 2 ^ n := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_mod_two_pow]
    by_cases hi : i < n
    · simp [hi]
    · simp [hi, hhi i (by omega)]
  rw [hmod]
  exact Nat.mod_lt _ (Nat.pow_pos (by decide))

private theorem nat_add_eq_or_of_and_zero (a b : Nat) (hand : a &&& b = 0) :
    a + b = a ||| b := by
  induction a using Nat.strongRecOn generalizing b with
  | ind a ih =>
    by_cases ha : a = 0
    · subst ha; simp
    · have hlt : a / 2 < a := Nat.div_lt_self (Nat.pos_of_ne_zero ha) (by decide)
      have hand_div : (a / 2) &&& (b / 2) = 0 := by
        apply Nat.eq_of_testBit_eq
        intro i
        rw [Nat.testBit_and, Nat.testBit_div_two, Nat.testBit_div_two, Nat.zero_testBit]
        have h := congrArg (fun x => x.testBit (i + 1)) hand
        simpa [Nat.testBit_and] using h
      have ha2 : a % 2 < 2 := Nat.mod_lt a (by decide)
      have hb2 : b % 2 < 2 := Nat.mod_lt b (by decide)
      have hnotboth : ¬ (a % 2 = 1 ∧ b % 2 = 1) := by
        intro ⟨ha1, hb1⟩
        have h := congrArg (fun x => x.testBit 0) hand
        rw [Nat.testBit_and, Nat.testBit_zero, Nat.testBit_zero, Nat.zero_testBit, ha1, hb1] at h
        exact absurd h (by decide)
      have ih_step := ih (a / 2) hlt (b / 2) hand_div
      have hor_div : (a ||| b) / 2 = (a / 2) ||| (b / 2) := by
        apply Nat.eq_of_testBit_eq
        intro i
        rw [Nat.testBit_div_two, Nat.testBit_or, Nat.testBit_or, Nat.testBit_div_two, Nat.testBit_div_two]
      have hor_mod : (a ||| b) % 2 = a % 2 + b % 2 := by
        have h0 := Nat.testBit_or a b 0
        rw [Nat.testBit_zero, Nat.testBit_zero, Nat.testBit_zero] at h0
        have hmod2 : (a ||| b) % 2 = 0 ∨ (a ||| b) % 2 = 1 := by
          have := Nat.mod_lt (a ||| b) (by decide : 0 < 2); omega
        have hcases : (a % 2 = 0 ∨ a % 2 = 1) ∧ (b % 2 = 0 ∨ b % 2 = 1) := by omega
        rcases hcases with ⟨ha0 | ha1, hb0 | hb1⟩ <;> rcases hmod2 with hm0 | hm1 <;>
          simp_all
      omega

/-! ### 3. CUTLASS `Swizzle<B, M, S>` Semantic, Alignment, Contiguity & Footprint Proofs -/

/-- **Swizzle Coordinated Semantic Preservation:**
    For any valid CUTLASS `Swizzle<B, M, S>` (`|S| ≥ B`), rewriting both producer writes and
    consumer reads through `sw.apply` over `BitVec w` preserves read-after-write semantics
    identically for every write sequence. -/
theorem swizzle_rewrite_preserves_semantics {w : Nat} {Val : Type}
    (sw : Swizzle) (hval : sw.Valid)
    (writes : List (BitVec w × Val))
    {mem mem' : SmemState (BitVec w) Val}
    (hagree : ∀ a, mem' (sw.apply a) = mem a) (b : BitVec w) :
    writeBatch mem' (mapWrites sw.apply writes) (sw.apply b) = writeBatch mem writes b :=
  rewrite_writeBatch_preserves_read_global (fun _ _ h => sw.apply_injective hval h) writes hagree b

/-- **Swizzle Exact Low-Bit Residue Preservation (`k ≤ sw.M`):**
    `(sw.apply x).toNat % 2^k = x.toNat % 2^k`. -/
theorem swizzle_mod_two_pow_eq {w k : Nat} (sw : Swizzle) (hk : k ≤ sw.M) (x : BitVec w) :
    (sw.apply x).toNat % 2 ^ k = x.toNat % 2 ^ k := by
  rw [bitvec_toNat_mod_two_pow_eq_iff]
  intro i hi
  exact sw.apply_preserves_low_bits x (by omega)

/-- **Swizzle Alignment Preservation (`k ≤ sw.M`):**
    A `2^k`-byte aligned address remains `2^k`-byte aligned after swizzling (e.g., 16-byte
    alignment for `ld.shared.b128`/`ldmatrix` whenever `M ≥ 4`). -/
theorem swizzle_preserves_alignment {w k : Nat} (sw : Swizzle) (hk : k ≤ sw.M) (x : BitVec w) :
    2 ^ k ∣ (sw.apply x).toNat ↔ 2 ^ k ∣ x.toNat := by
  have hmod := swizzle_mod_two_pow_eq sw hk x
  simp only [Nat.dvd_iff_mod_eq_zero, hmod]

/-- **Swizzle Zero-Overhead Footprint Preservation (Exact Window Quotient Invariance):**
    `sw.apply` never alters bits at index `≥ sw.windowBits = M + B + |S|`, so
    `(sw.apply x).toNat / 2^sw.windowBits = x.toNat / 2^sw.windowBits`. -/
theorem swizzle_div_window_eq {w : Nat} (sw : Swizzle) (x : BitVec w) :
    (sw.apply x).toNat / 2 ^ sw.windowBits = x.toNat / 2 ^ sw.windowBits := by
  apply bitvec_toNat_div_two_pow_eq_of_high_bits
  intro i hi
  exact sw.apply_preserves_high_bits x hi

/-- **Swizzle Exact Zero-Overhead Shared-Memory Footprint Bound:**
    For any shared-memory buffer whose size `m * 2^sw.windowBits` is a multiple of the swizzle
    span (e.g., any tile of `m` 1024-byte `SW128` atoms), `sw.apply` maps `[0, m * 2^windowBits)`
    strictly inside `[0, m * 2^windowBits)` with **0 bytes of SMEM overhead**. -/
theorem swizzle_preserves_footprint_aligned {w : Nat} (sw : Swizzle) (m : Nat) (x : BitVec w)
    (hx : x.toNat < m * 2 ^ sw.windowBits) :
    (sw.apply x).toNat < m * 2 ^ sw.windowBits := by
  have hpos : 0 < 2 ^ sw.windowBits := Nat.pow_pos (by decide)
  have hq : x.toNat / 2 ^ sw.windowBits < m := (Nat.div_lt_iff_lt_mul hpos).mpr hx
  have hq' : (sw.apply x).toNat / 2 ^ sw.windowBits < m := by
    rw [swizzle_div_window_eq]; exact hq
  exact (Nat.div_lt_iff_lt_mul hpos).mp hq'

/-- **Swizzle Intra-Element Contiguity (`k ≤ sw.M`, `k ≤ w`):**
    If `base` is `2^k`-byte aligned (`base.toNat % 2^k = 0`) and `off < 2^k`, then swizzling
    the element-interior byte address `base + off` equals `(sw.apply base) + off` (no intra-element
    tearing across bytes of a `2^k`-byte vector load/store). -/
theorem swizzle_preserves_element_contiguity {w k : Nat} (sw : Swizzle)
    (hk : k ≤ sw.M) (hkw : k ≤ w)
    (base : BitVec w) (halign : base.toNat % 2 ^ k = 0)
    (off : Nat) (hoff : off < 2 ^ k) :
    (sw.apply (base ||| BitVec.ofNat w off)).toNat = (sw.apply base).toNat + off ∧
    (base ||| BitVec.ofNat w off).toNat = base.toNat + off := by
  have hoff_w : off < 2 ^ w := Nat.lt_of_lt_of_le hoff (Nat.pow_le_pow_right (by decide) hkw)
  have hbase_low : ∀ i, i < k → base.getLsbD i = false := by
    intro i hi
    have h0 : (base.toNat % 2 ^ k).testBit i = false := by rw [halign]; simp
    rw [Nat.testBit_mod_two_pow] at h0
    simp only [hi, decide_true, Bool.true_and] at h0
    simpa [BitVec.getLsbD] using h0
  have hswbase_low : ∀ i, i < k → (sw.apply base).getLsbD i = false := by
    intro i hi
    rw [sw.apply_preserves_low_bits base (by omega)]
    exact hbase_low i hi
  have hoff_hi : ∀ i, k ≤ i → (BitVec.ofNat w off).getLsbD i = false := by
    intro i hi
    rw [BitVec.getLsbD_ofNat]
    by_cases hw : i < w
    · simp only [hw, decide_true, Bool.true_and]
      have hpow : 2 ^ k ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) hi
      rw [Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt (Nat.lt_of_lt_of_le hoff hpow)]
      decide
    · simp [hw]
  have hor_eq_xor : base ||| BitVec.ofNat w off = base ^^^ BitVec.ofNat w off := by
    apply BitVec.eq_of_getLsbD_eq
    intro i
    simp only [BitVec.getLsbD_or, BitVec.getLsbD_xor]
    by_cases hi : i < k
    · simp [hbase_low i hi]
    · simp [hoff_hi i (by omega)]
  have hsw_off : sw.apply (BitVec.ofNat w off) = BitVec.ofNat w off := by
    apply BitVec.eq_of_getLsbD_eq
    intro i _
    by_cases hi : i < k
    · exact sw.apply_preserves_low_bits (BitVec.ofNat w off) (i := i) (by omega)
    · have hzero_ge : ∀ j, sw.M ≤ j → (BitVec.ofNat w off).getLsbD j = false :=
        fun j hj => hoff_hi j (by omega)
      by_cases hs : 0 ≤ sw.S
      · rw [sw.apply_getLsbD_nonneg hs]
        have h1 := hoff_hi i (by omega)
        have h2 := hoff_hi (i + sw.S.toNat) (by omega)
        simp [h1, h2]
      · have hlt : sw.S < 0 := by omega
        rw [sw.apply_getLsbD_neg hlt]
        have h1 := hoff_hi i (by omega)
        by_cases hm : sw.M + sw.S.natAbs ≤ i
        · have h2 := hzero_ge (i - sw.S.natAbs) (by omega)
          simp [h1, h2]
        · simp [h1, hm]
  have hsw_or_eq_xor : sw.apply base ||| BitVec.ofNat w off = sw.apply base ^^^ BitVec.ofNat w off := by
    apply BitVec.eq_of_getLsbD_eq
    intro i
    simp only [BitVec.getLsbD_or, BitVec.getLsbD_xor]
    by_cases hi : i < k
    · simp [hswbase_low i hi]
    · simp [hoff_hi i (by omega)]
  have hdisj_add : ∀ (u : BitVec w), (∀ i, i < k → u.getLsbD i = false) →
      (u ||| BitVec.ofNat w off).toNat = u.toNat + off := by
    intro u hu
    have hand : u.toNat &&& (BitVec.ofNat w off).toNat = 0 := by
      apply Nat.eq_of_testBit_eq
      intro i
      rw [Nat.testBit_and, Nat.zero_testBit]
      by_cases hi : i < k
      · have := hu i hi
        simp [BitVec.getLsbD] at this
        simp [this]
      · have h := hoff_hi i (by omega)
        rw [BitVec.getLsbD] at h
        rw [h]
        simp
    have hadd := nat_add_eq_or_of_and_zero u.toNat (BitVec.ofNat w off).toNat hand
    rw [BitVec.toNat_or, ← hadd, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hoff_w]
  constructor
  · rw [hor_eq_xor, sw.apply_xor_hom, hsw_off, ← hsw_or_eq_xor]
    exact hdisj_add (sw.apply base) hswbase_low
  · exact hdisj_add base hbase_low

/-- **Flagship Combined Theorem (Certified Swizzle Rewrite Soundness):**
    If a valid `Swizzle<B, M, S>` (`|S| ≥ B`, `k ≤ M`) passes TileCert's executable bank-conflict
    checker on a warp pattern `addr : Fin 32 → BitVec w`, then applying `sw` simultaneously
    guarantees:
    1. **Hardware Bank-Conflict Freedom** (`BankConflictFree`),
    2. **Coordinated Read-After-Write Semantic Preservation** for every write batch,
    3. **`2^k`-Byte Alignment Preservation** on every lane, and
    4. **Zero Shared-Memory Footprint Overhead** on any `m * 2^sw.windowBits`-byte tile. -/
theorem certified_swizzle_rewrite_sound {w k : Nat} {Val : Type}
    (sw : Swizzle) (hval : sw.Valid) (hk : k ≤ sw.M)
    (width : AccessWidth) (addr : Fin 32 → BitVec w)
    (hbcf : checkBankConflictFree width (fun l => (sw.apply (addr l)).toNat) = true) :
    BankConflictFree width (fun l => (sw.apply (addr l)).toNat) ∧
    (∀ (writes : List (BitVec w × Val)) (mem mem' : SmemState (BitVec w) Val),
      (∀ a, mem' (sw.apply a) = mem a) →
      ∀ b, writeBatch mem' (mapWrites sw.apply writes) (sw.apply b) = writeBatch mem writes b) ∧
    (∀ l : Fin 32, 2 ^ k ∣ (sw.apply (addr l)).toNat ↔ 2 ^ k ∣ (addr l).toNat) ∧
    (∀ (m : Nat) (l : Fin 32), (addr l).toNat < m * 2 ^ sw.windowBits →
      (sw.apply (addr l)).toNat < m * 2 ^ sw.windowBits) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (checkBankConflictFree_eq_true_iff width (fun l => (sw.apply (addr l)).toNat)).mp hbcf
  · intro writes mem mem' hagree b
    exact swizzle_rewrite_preserves_semantics sw hval writes hagree b
  · intro l
    exact swizzle_preserves_alignment sw hk (addr l)
  · intro m l hlt
    exact swizzle_preserves_footprint_aligned sw m (addr l) hlt

/-! ### 4. 2D Row-Padding Rewrites (`+pad` Stride Padding) -/

/-- Row-padding byte-address transformation: maps linear byte offset `idx` in a row-major
    tile of row width `rowWidth` to the padded tile of row stride `rowWidth + pad`. -/
def padTransform (rowWidth pad : Nat) (idx : Nat) : Nat :=
  (idx / rowWidth) * (rowWidth + pad) + (idx % rowWidth)

/-- **Global Injectivity of 2D Row Padding (`rowWidth > 0`):**
    Because `idx % rowWidth < rowWidth ≤ rowWidth + pad`, `(row, col)` is uniquely recoverable
    from `padTransform rowWidth pad idx`. -/
theorem padTransform_injective (rowWidth pad : Nat) (hrow : 0 < rowWidth) :
    ∀ a b, padTransform rowWidth pad a = padTransform rowWidth pad b → a = b := by
  intro a b heq
  unfold padTransform at heq
  have hstride : 0 < rowWidth + pad := by omega
  have ha_mod : a % rowWidth < rowWidth + pad := Nat.lt_of_lt_of_le (Nat.mod_lt a hrow) (by omega)
  have hb_mod : b % rowWidth < rowWidth + pad := Nat.lt_of_lt_of_le (Nat.mod_lt b hrow) (by omega)
  have hdiv : a / rowWidth = b / rowWidth := by
    have h1 : ((a / rowWidth) * (rowWidth + pad) + a % rowWidth) / (rowWidth + pad) = a / rowWidth := by
      rw [Nat.mul_comm, Nat.mul_add_div hstride, Nat.div_eq_of_lt ha_mod, Nat.add_zero]
    have h2 : ((b / rowWidth) * (rowWidth + pad) + b % rowWidth) / (rowWidth + pad) = b / rowWidth := by
      rw [Nat.mul_comm, Nat.mul_add_div hstride, Nat.div_eq_of_lt hb_mod, Nat.add_zero]
    rw [← h1, ← h2, heq]
  have hmod : a % rowWidth = b % rowWidth := by
    have h1 : ((a / rowWidth) * (rowWidth + pad) + a % rowWidth) % (rowWidth + pad) = a % rowWidth := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt ha_mod]
    have h2 : ((b / rowWidth) * (rowWidth + pad) + b % rowWidth) % (rowWidth + pad) = b % rowWidth := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hb_mod]
    rw [← h1, ← h2, heq]
  have ha_eq := Nat.div_add_mod a rowWidth
  have hb_eq := Nat.div_add_mod b rowWidth
  rw [← ha_eq, ← hb_eq, hdiv, hmod]

/-- **Row-Padding Coordinated Semantic Preservation:** -/
theorem padTransform_rewrite_preserves_semantics {Val : Type}
    (rowWidth pad : Nat) (hrow : 0 < rowWidth)
    (writes : List (Nat × Val))
    {mem mem' : SmemState Nat Val}
    (hagree : ∀ a, mem' (padTransform rowWidth pad a) = mem a) (b : Nat) :
    writeBatch mem' (mapWrites (padTransform rowWidth pad) writes) (padTransform rowWidth pad b) =
      writeBatch mem writes b :=
  rewrite_writeBatch_preserves_read_global (padTransform_injective rowWidth pad hrow) writes hagree b

/-- **Row-Padding Alignment Preservation:**
    Whenever `align ∣ rowWidth` and `align ∣ pad`, row-padding preserves `align`-byte alignment
    for every address `idx` (e.g., `align = 16` for `b128` vector loads/stores). -/
theorem padTransform_preserves_alignment (rowWidth pad align idx : Nat)
    (hrow_dvd : align ∣ rowWidth) (hpad_dvd : align ∣ pad) :
    align ∣ padTransform rowWidth pad idx ↔ align ∣ idx := by
  unfold padTransform
  rcases hrow_dvd with ⟨kr, hkr⟩
  rcases hpad_dvd with ⟨kp, hkp⟩
  have hdecomp : idx = (idx / rowWidth) * rowWidth + idx % rowWidth := by
    have := Nat.div_add_mod idx rowWidth
    rw [Nat.mul_comm] at this
    omega
  have hdiff : (idx / rowWidth) * (rowWidth + pad) = (idx / rowWidth) * rowWidth + (idx / rowWidth) * pad := by
    rw [Nat.mul_add]
  have hpad_term : align ∣ (idx / rowWidth) * pad := by
    refine ⟨(idx / rowWidth) * kp, ?_⟩
    rw [hkp]
    ac_rfl
  have hrow_term : align ∣ (idx / rowWidth) * rowWidth := by
    refine ⟨(idx / rowWidth) * kr, ?_⟩
    rw [hkr]
    ac_rfl
  constructor
  · intro h
    rw [hdiff, Nat.add_assoc] at h
    have hrem : align ∣ (idx / rowWidth) * pad + idx % rowWidth :=
      (Nat.dvd_add_right hrow_term).mp h
    have hmod : align ∣ idx % rowWidth := (Nat.dvd_add_right hpad_term).mp hrem
    rw [hdecomp]
    exact Nat.dvd_add hrow_term hmod
  · intro h
    rw [hdecomp] at h
    have hmod : align ∣ idx % rowWidth := (Nat.dvd_add_right hrow_term).mp h
    rw [hdiff, Nat.add_assoc]
    exact Nat.dvd_add hrow_term (Nat.dvd_add hpad_term hmod)

/-- **Row-Padding Exact Shared-Memory Footprint Bound:**
    Every address `idx < numRows * rowWidth` maps strictly inside `numRows * (rowWidth + pad)`
    bytes (exact SMEM overhead = `numRows * pad` bytes). -/
theorem padTransform_footprint_bound (numRows rowWidth pad idx : Nat)
    (hrow : 0 < rowWidth) (hidx : idx < numRows * rowWidth) :
    padTransform rowWidth pad idx < numRows * (rowWidth + pad) := by
  unfold padTransform
  have hq : idx / rowWidth < numRows := (Nat.div_lt_iff_lt_mul hrow).mpr hidx
  have hmod : idx % rowWidth < rowWidth := Nat.mod_lt idx hrow
  have hle : (idx / rowWidth + 1) * (rowWidth + pad) ≤ numRows * (rowWidth + pad) :=
    Nat.mul_le_mul_right (rowWidth + pad) hq
  rw [Nat.add_mul, Nat.one_mul] at hle
  omega

/-- **Flagship Combined Theorem (Certified Row-Padding Rewrite Soundness):** -/
theorem certified_rowpad_rewrite_sound {Val : Type}
    (numRows rowWidth pad align : Nat)
    (hrow : 0 < rowWidth) (hrow_dvd : align ∣ rowWidth) (hpad_dvd : align ∣ pad)
    (width : AccessWidth) (addr : Fin 32 → Nat)
    (hbcf : checkBankConflictFree width (fun l => padTransform rowWidth pad (addr l)) = true) :
    BankConflictFree width (fun l => padTransform rowWidth pad (addr l)) ∧
    (∀ (writes : List (Nat × Val)) (mem mem' : SmemState Nat Val),
      (∀ a, mem' (padTransform rowWidth pad a) = mem a) →
      ∀ b, writeBatch mem' (mapWrites (padTransform rowWidth pad) writes)
             (padTransform rowWidth pad b) = writeBatch mem writes b) ∧
    (∀ l : Fin 32, align ∣ padTransform rowWidth pad (addr l) ↔ align ∣ addr l) ∧
    (∀ l : Fin 32, addr l < numRows * rowWidth →
      padTransform rowWidth pad (addr l) < numRows * (rowWidth + pad)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (checkBankConflictFree_eq_true_iff width (fun l => padTransform rowWidth pad (addr l))).mp hbcf
  · intro writes mem mem' hagree b
    exact padTransform_rewrite_preserves_semantics rowWidth pad hrow writes hagree b
  · intro l
    exact padTransform_preserves_alignment rowWidth pad align (addr l) hrow_dvd hpad_dvd
  · intro l hlt
    exact padTransform_footprint_bound numRows rowWidth pad (addr l) hrow hlt

/-! ### 5. Arbitrary `GF(2)` Linear Layouts (`GF2LinearLayout`) -/

private theorem applyAux_lt_two_pow (bases : List Nat) (outBits : Nat)
    (hb : ∀ b ∈ bases, b < 2 ^ outBits) (x : Nat) :
    GF2LinearLayout.applyAux bases x < 2 ^ outBits := by
  induction bases generalizing x with
  | nil =>
      simp only [GF2LinearLayout.applyAux]
      exact Nat.pow_pos (by decide)
  | cons b rest ih =>
      unfold GF2LinearLayout.applyAux
      have hb0 : b < 2 ^ outBits := hb b (by simp)
      have hrest : ∀ r ∈ rest, r < 2 ^ outBits := fun r hr => hb r (by simp [hr])
      have htail : GF2LinearLayout.applyAux rest (x / 2) < 2 ^ outBits := ih hrest (x / 2)
      split
      · exact nat_xor_lt_two_pow hb0 htail
      · simpa using htail

/-- **GF(2) Linear Layout Exact Footprint Bound:**
    If `WellFormed L`, every image `L.apply x` lies strictly below `2^L.outBits`. -/
theorem gf2_footprint_bound (L : GF2LinearLayout) (hwf : L.WellFormed) (x : Nat) :
    L.apply x < 2 ^ L.outBits :=
  applyAux_lt_two_pow L.bases L.outBits hwf.2 x

/-- **GF(2) Linear Layout Coordinated Semantic Preservation:**
    Whenever `L.checkTrivialKernel = true`, `L.apply` is injective on `[0, 2^L.inBits)`, so
    coordinated producer-consumer rewriting preserves read-after-write semantics for every
    write batch inside `[0, 2^L.inBits)`. -/
theorem gf2_rewrite_preserves_semantics {Val : Type}
    (L : GF2LinearLayout) (hker : L.checkTrivialKernel = true)
    (writes : List (Nat × Val)) (hdom : ∀ av ∈ writes, av.1 < 2 ^ L.inBits)
    {mem mem' : SmemState Nat Val}
    (hagree : ∀ a, a < 2 ^ L.inBits → mem' (L.apply a) = mem a)
    {b : Nat} (hb : b < 2 ^ L.inBits) :
    writeBatch mem' (mapWrites L.apply writes) (L.apply b) = writeBatch mem writes b := by
  have hinj : L.InjectiveOnDomain := (GF2LinearLayout.checkTrivialKernel_eq_true_iff L).mp hker
  have h := rewrite_writeBatch_preserves_read (Dom := fun a => a < 2 ^ L.inBits)
    hinj writes hdom hagree
  exact h b hb

/-- **Flagship Combined Theorem (Certified GF(2) Linear Layout Rewrite Soundness):**
    Combines kernel-checked GF(2) trivial-kernel injectivity (`checkTrivialKernel`),
    well-formedness (`WellFormed`), and hardware bank-conflict checking (`checkBankConflictFree`)
    into simultaneous bank-conflict freedom, semantic preservation, and output footprint bounds. -/
theorem certified_gf2_rewrite_sound {Val : Type}
    (L : GF2LinearLayout) (hwf : L.WellFormed) (hker : L.checkTrivialKernel = true)
    (width : AccessWidth) (addr : Fin 32 → Nat)
    (hbcf : checkBankConflictFree width (fun l => L.apply (addr l)) = true) :
    BankConflictFree width (fun l => L.apply (addr l)) ∧
    (∀ (writes : List (Nat × Val)), (∀ av ∈ writes, av.1 < 2 ^ L.inBits) →
      ∀ (mem mem' : SmemState Nat Val),
        (∀ a, a < 2 ^ L.inBits → mem' (L.apply a) = mem a) →
        ∀ b, b < 2 ^ L.inBits →
          writeBatch mem' (mapWrites L.apply writes) (L.apply b) = writeBatch mem writes b) ∧
    (∀ x : Nat, L.apply x < 2 ^ L.outBits) := by
  refine ⟨?_, ?_, ?_⟩
  · exact (checkBankConflictFree_eq_true_iff width (fun l => L.apply (addr l))).mp hbcf
  · intro writes hdom mem mem' hagree b hb
    exact gf2_rewrite_preserves_semantics L hker writes hdom hagree hb
  · intro x
    exact gf2_footprint_bound L hwf x

/-- **GF(2) Linear Layout Semantic Preservation via `O(n²)` Left-Inverse Witness:**
    Verifies injectivity in polynomial time (`checkLeftInverse L_inv L = true`) rather than
    `O(2^inBits)` enumeration, enabling sub-millisecond kernel proof checking even for wide
    12-bit to 64-bit GF(2) layouts. -/
theorem gf2_rewrite_preserves_semantics_of_leftInverse {Val : Type}
    (L L_inv : GF2LinearLayout) (hinv : GF2LinearLayout.checkLeftInverse L_inv L = true)
    (writes : List (Nat × Val)) (hdom : ∀ av ∈ writes, av.1 < 2 ^ L.inBits)
    {mem mem' : SmemState Nat Val}
    (hagree : ∀ a, a < 2 ^ L.inBits → mem' (L.apply a) = mem a)
    {b : Nat} (hb : b < 2 ^ L.inBits) :
    writeBatch mem' (mapWrites L.apply writes) (L.apply b) = writeBatch mem writes b := by
  have hinj : L.InjectiveOnDomain := GF2LinearLayout.injectiveOnDomain_of_leftInverse L L_inv hinv
  have h := rewrite_writeBatch_preserves_read (Dom := fun a => a < 2 ^ L.inBits)
    hinj writes hdom hagree
  exact h b hb

/-- **Flagship Combined Theorem (Polynomial-Time Certified GF(2) Linear Layout Rewrite):** -/
theorem certified_gf2_rewrite_sound_of_leftInverse {Val : Type}
    (L L_inv : GF2LinearLayout) (hwf : L.WellFormed)
    (hinv : GF2LinearLayout.checkLeftInverse L_inv L = true)
    (width : AccessWidth) (addr : Fin 32 → Nat)
    (hbcf : checkBankConflictFree width (fun l => L.apply (addr l)) = true) :
    BankConflictFree width (fun l => L.apply (addr l)) ∧
    (∀ (writes : List (Nat × Val)), (∀ av ∈ writes, av.1 < 2 ^ L.inBits) →
      ∀ (mem mem' : SmemState Nat Val),
        (∀ a, a < 2 ^ L.inBits → mem' (L.apply a) = mem a) →
        ∀ b, b < 2 ^ L.inBits →
          writeBatch mem' (mapWrites L.apply writes) (L.apply b) = writeBatch mem writes b) ∧
    (∀ x : Nat, L.apply x < 2 ^ L.outBits) := by
  refine ⟨?_, ?_, ?_⟩
  · exact (checkBankConflictFree_eq_true_iff width (fun l => L.apply (addr l))).mp hbcf
  · intro writes hdom mem mem' hagree b hb
    exact gf2_rewrite_preserves_semantics_of_leftInverse L L_inv hinv writes hdom hagree hb
  · intro x
    exact gf2_footprint_bound L hwf x

end TileCert.Hardware
