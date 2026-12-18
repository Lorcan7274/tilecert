/-
  TileCert/FastDivmod.lean — Kernel-checked Lean 4 soundness proofs for hot-loop
  integer division elimination rewrites:
    1. Granlund-Montgomery 32-bit unsigned `FastDivmod` (universal over all `n < 2^32`, `d ≥ 2`),
       plus universal machine-level `BitVec 32` zero-overflow soundness and concrete divisor specializations.
    2. Incremental `(curProbe, curK)` division-free stepping invariant (`faiss#6125`).
    3. Incremental paged-KV `(bt_idx, bt_off)` backward-stepping invariant (`flash-attention#3401`).
    4. Power-of-2 bitmask modulo equivalence (`BitVec 32`, PyTorch `ScanUtils.cuh`).

  Zero `sorry`, zero `native_decide`, standard Lean axioms only.
-/

namespace TileCert.FastDivmod

/-! ### 1. Granlund-Montgomery Unsigned 32-bit `FastDivmod` -/

/-- Executable Granlund-Montgomery unsigned 32-bit division:
    `t = floor(n * m / 2^32)`, `q = floor((t + floor((n - t) / 2)) / 2^s)`.
    Uses the overflow-free `(t + (n - t) / 2)` average so intermediate sums never exceed 32 bits. -/
def fastDivU32 (n m s : Nat) : Nat :=
  let t := (n * m) / 2^32
  (t + (n - t) / 2) / 2^s

/-- Executable Granlund-Montgomery remainder `n - fastDivU32 n m s * d`. -/
def fastModU32 (n d m s : Nat) : Nat :=
  n - fastDivU32 n m s * d

/-- Compute Granlund-Montgomery `(m, s)` parameters for a divisor `d ≥ 2` (non-power-of-2). -/
def computeFastDivParams (d : Nat) : Nat × Nat :=
  let rec ceilLog2 (v acc fuel : Nat) : Nat :=
    match fuel with
    | 0 => acc
    | fuel' + 1 => if v ≤ 1 then acc else ceilLog2 ((v + 1) / 2) (acc + 1) fuel'
  let l := ceilLog2 d 0 32
  let m := ((2^32) * (2^l - d)) / d + 1
  (m, l - 1)

private theorem mul_div_le_self (n m : Nat) (hm : m < 2^32) : (n * m) / 2^32 ≤ n := by
  have h1 : n * m ≤ n * 2^32 := Nat.mul_le_mul_left n (Nat.le_of_lt hm)
  have h2 : (n * m) / 2^32 ≤ (n * 2^32) / 2^32 := Nat.div_le_div_right h1
  simpa [Nat.mul_div_cancel n (by decide : 0 < 2^32)] using h2

private theorem avg_no_overflow (t n : Nat) (hle : t ≤ n) : t + (n - t) / 2 = (t + n) / 2 := by
  omega

private theorem fastDivU32_collapse (n m l : Nat) (hm : m < 2^32) (hl : 1 ≤ l) :
    fastDivU32 n m (l - 1) = (n * (2^32 + m)) / 2^(32 + l) := by
  dsimp only [fastDivU32]
  have hle : (n * m) / 2^32 ≤ n := mul_div_le_self n m hm
  rw [avg_no_overflow _ _ hle]
  have hadd : (n * m) / 2^32 + n = (n * (2^32 + m)) / 2^32 := by
    have hpos : 0 < 2^32 := by decide
    have h1 : (n * m) / 2^32 + n = (n * m + n * 2^32) / 2^32 := by
      rw [Nat.add_mul_div_right _ _ hpos]
    rw [h1]
    congr 1
    rw [Nat.mul_add, Nat.add_comm]
  rw [hadd, Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul]
  congr 1
  have hpow : 2^32 * (2 * 2^(l - 1)) = 2^(32 + l) := by
    have hl1 : 1 + (l - 1) = l := by omega
    calc 2^32 * (2 * 2^(l - 1))
        = 2^32 * (2^1 * 2^(l - 1)) := by simp
      _ = 2^32 * 2^(1 + (l - 1)) := by rw [Nat.pow_add]
      _ = 2^32 * 2^l := by rw [hl1]
      _ = 2^(32 + l) := by rw [Nat.pow_add]
  exact hpow

/-- Universal soundness of Granlund-Montgomery 32-bit unsigned division:
    for ANY divisor `d ≥ 2`, shift `l ≥ 1`, and multiplier `m < 2^32` satisfying
    `2^(32 + l) ≤ (2^32 + m) * d < 2^(32 + l) + 2^l`, `fastDivU32 n m (l - 1) = n / d`
    holds for ALL 32-bit unsigned dividends `n < 2^32`. -/
theorem fastDivU32_eq_div (n d m l : Nat)
    (hn : n < 2^32) (hd : 2 ≤ d) (hl : 1 ≤ l) (hm : m < 2^32)
    (hlo : 2^(32 + l) ≤ (2^32 + m) * d)
    (hhi : (2^32 + m) * d < 2^(32 + l) + 2^l) :
    fastDivU32 n m (l - 1) = n / d := by
  rw [fastDivU32_collapse n m l hm hl]
  let P := 2^(32 + l)
  let M := 2^32 + m
  have hP_pos : 0 < P := Nat.pow_pos (by omega)
  have hd_pos : 0 < d := by omega
  let q := n / d
  let r := n % d
  have hdiv_mod : d * q + r = n := Nat.div_add_mod n d
  have hr_lt : r < d := Nat.mod_lt n hd_pos
  -- Lower bound: q * P ≤ n * M
  have h_lower : q * P ≤ n * M := by
    calc q * P ≤ q * (M * d) := Nat.mul_le_mul_left q hlo
      _ = (d * q) * M := by ac_rfl
      _ ≤ n * M := Nat.mul_le_mul_right M (by omega)
  -- Upper bound: n * M < (q + 1) * P (proved by multiplying both sides by d > 0)
  have h_upper : n * M < (q + 1) * P := by
    have hmul_lt : n * M * d < (q + 1) * P * d := by
      have hlo' : P ≤ M * d := hlo
      have hhi' : M * d < P + 2^l := hhi
      have hMd : M * d = P + (M * d - P) := by omega
      let e := M * d - P
      have he : e < 2^l := by dsimp only [e]; omega
      have hne : n * e < P := by
        have h1 : n * e ≤ (2^32 - 1) * (2^l - 1) :=
          Nat.mul_le_mul (Nat.le_pred_of_lt hn) (Nat.le_pred_of_lt he)
        have h2 : (2^32 - 1) * (2^l - 1) < 2^32 * 2^l := by
          have ha : 2^32 - 1 < 2^32 := by omega
          have hb : 0 < 2^l := Nat.pow_pos (by omega)
          calc (2^32 - 1) * (2^l - 1) ≤ (2^32 - 1) * 2^l := Nat.mul_le_mul_left _ (by omega)
            _ < 2^32 * 2^l := Nat.mul_lt_mul_of_pos_right ha hb
        have hPeq : 2^32 * 2^l = P := (Nat.pow_add 2 32 l).symm
        omega
      have hrP : r * P + P ≤ d * P := by
        have : r + 1 ≤ d := hr_lt
        calc r * P + P = (r + 1) * P := by rw [Nat.add_mul, Nat.one_mul]
          _ ≤ d * P := Nat.mul_le_mul_right P this
      have h_lhs : n * M * d = d * q * P + r * P + n * e := by
        calc n * M * d = n * (M * d) := Nat.mul_assoc n M d
          _ = n * (P + e) := by rw [hMd]
          _ = n * P + n * e := Nat.mul_add n P e
          _ = (d * q + r) * P + n * e := by rw [hdiv_mod]
          _ = d * q * P + r * P + n * e := by rw [Nat.add_mul]
      have h_rhs : (q + 1) * P * d = d * q * P + d * P := by
        calc (q + 1) * P * d = (q * P + P) * d := by rw [Nat.add_mul, Nat.one_mul]
          _ = q * P * d + P * d := Nat.add_mul _ _ _
          _ = d * q * P + d * P := by ac_rfl
      rw [h_lhs, h_rhs]
      omega
    exact Nat.lt_of_mul_lt_mul_right hmul_lt
  -- Conclude (n * M) / P = q
  have hge : q ≤ (n * M) / P := (Nat.le_div_iff_mul_le hP_pos).2 h_lower
  have hlt : (n * M) / P < q + 1 := (Nat.div_lt_iff_lt_mul hP_pos).2 h_upper
  change (n * M) / P = q
  omega

/-- Companion remainder soundness: `n - fastDivU32 n m (l - 1) * d = n % d`. -/
theorem fastModU32_eq_mod (n d m l : Nat)
    (hn : n < 2^32) (hd : 2 ≤ d) (hl : 1 ≤ l) (hm : m < 2^32)
    (hlo : 2^(32 + l) ≤ (2^32 + m) * d)
    (hhi : (2^32 + m) * d < 2^(32 + l) + 2^l) :
    fastModU32 n d m (l - 1) = n % d := by
  unfold fastModU32
  rw [fastDivU32_eq_div n d m l hn hd hl hm hlo hhi]
  have h := Nat.div_add_mod n d
  rw [Nat.mul_comm] at h
  omega

/-- Machine-level 32-bit `BitVec` Granlund-Montgomery division (`__umulhi` + overflow-free average). -/
def fastDivBv32 (n m s : BitVec 32) : BitVec 32 :=
  let t : BitVec 32 := ((n.zeroExtend 64 * m.zeroExtend 64) >>> 32).truncate 32
  (t + ((n - t) >>> 1)) >>> s

/-- Universal machine-level 32-bit `BitVec` Granlund-Montgomery soundness:
    proves `fastDivBv32 n m s = n / d` with zero 32-bit overflow for ALL `n : BitVec 32`
    and any valid `(d, m, l)` satisfying the Granlund-Montgomery inequality. -/
theorem fastDivBv32_eq_div (n d m : BitVec 32) (l : Nat)
    (hd : 2 ≤ d.toNat) (hl : 1 ≤ l) (hl32 : l ≤ 32)
    (hlo : 2^(32 + l) ≤ (2^32 + m.toNat) * d.toNat)
    (hhi : (2^32 + m.toNat) * d.toNat < 2^(32 + l) + 2^l) :
    fastDivBv32 n m (BitVec.ofNat 32 (l - 1)) = n / d := by
  apply BitVec.eq_of_toNat_eq
  unfold fastDivBv32
  have hn_lt : n.toNat < 2^32 := n.isLt
  have hm_lt : m.toNat < 2^32 := m.isLt
  have ht_toNat : (((n.zeroExtend 64 * m.zeroExtend 64) >>> 32).truncate 32).toNat =
      (n.toNat * m.toNat) / 2^32 := by
    have hprod_lt : n.toNat * m.toNat < 2^64 := by
      calc n.toNat * m.toNat < 2^32 * 2^32 := Nat.mul_lt_mul_of_lt_of_lt hn_lt hm_lt
        _ = 2^64 := by decide
    have ht_lt : (n.toNat * m.toNat) / 2^32 < 2^32 := by
      have hle := mul_div_le_self n.toNat m.toNat hm_lt
      omega
    simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth,
      BitVec.toNat_ushiftRight, BitVec.toNat_mul]
    rw [Nat.mod_eq_of_lt (by omega : n.toNat < 2^64),
        Nat.mod_eq_of_lt (by omega : m.toNat < 2^64),
        Nat.mod_eq_of_lt hprod_lt, Nat.shiftRight_eq_div_pow,
        Nat.mod_eq_of_lt ht_lt]
  have ht_le_n : (n.toNat * m.toNat) / 2^32 ≤ n.toNat := mul_div_le_self n.toNat m.toNat hm_lt
  let t : BitVec 32 := ((n.zeroExtend 64 * m.zeroExtend 64) >>> 32).truncate 32
  have hsub : (n - t).toNat = n.toNat - t.toNat := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change t.toNat ≤ n.toNat; rw [ht_toNat]; exact ht_le_n))]
  have havg_lt : t.toNat + (n.toNat - t.toNat) / 2 < 2^32 := by
    change t.toNat + (n.toNat - t.toNat) / 2 < 2^32
    rw [ht_toNat]; omega
  have hsum : (t + ((n - t) >>> 1)).toNat = t.toNat + (n.toNat - t.toNat) / 2 := by
    simp only [BitVec.toNat_add, BitVec.toNat_ushiftRight, hsub, Nat.shiftRight_eq_div_pow]
    rw [Nat.pow_one, Nat.mod_eq_of_lt havg_lt]
  have hs : (BitVec.ofNat 32 (l - 1)).toNat = l - 1 := by
    simp only [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  change ((t + ((n - t) >>> 1)) >>> (BitVec.ofNat 32 (l - 1)).toNat).toNat = (n / d).toNat
  rw [BitVec.toNat_ushiftRight, hsum, hs, ht_toNat, Nat.shiftRight_eq_div_pow, BitVec.toNat_udiv]
  exact fastDivU32_eq_div n.toNat d.toNat m.toNat l hn_lt hd hl hm_lt hlo hhi

/-- Concrete machine-level `BitVec 32` specializations for common non-power-of-2 GPU divisors. -/
theorem fastDivBv32_exact_3 (n : BitVec 32) :
    fastDivBv32 n 0x55555556#32 1#32 = n / 3#32 :=
  fastDivBv32_eq_div n 3#32 0x55555556#32 2 (by decide) (by decide) (by decide) (by decide) (by decide)

theorem fastDivBv32_exact_5 (n : BitVec 32) :
    fastDivBv32 n 0x9999999a#32 2#32 = n / 5#32 :=
  fastDivBv32_eq_div n 5#32 0x9999999a#32 3 (by decide) (by decide) (by decide) (by decide) (by decide)

theorem fastDivBv32_exact_6 (n : BitVec 32) :
    fastDivBv32 n 0x55555556#32 2#32 = n / 6#32 :=
  fastDivBv32_eq_div n 6#32 0x55555556#32 3 (by decide) (by decide) (by decide) (by decide) (by decide)

theorem fastDivBv32_exact_7 (n : BitVec 32) :
    fastDivBv32 n 0x24924925#32 2#32 = n / 7#32 :=
  fastDivBv32_eq_div n 7#32 0x24924925#32 3 (by decide) (by decide) (by decide) (by decide) (by decide)

theorem fastDivBv32_exact_10 (n : BitVec 32) :
    fastDivBv32 n 0x9999999a#32 3#32 = n / 10#32 :=
  fastDivBv32_eq_div n 10#32 0x9999999a#32 4 (by decide) (by decide) (by decide) (by decide) (by decide)

/-! ### 2. Incremental `(curProbe, curK)` Stepping (`facebookresearch/faiss#6125`) -/

/-- One division-free incremental step of `(q, r)` when linear index advances by `stride`. -/
def stepDivMod (k stepQ stepR : Nat) (st : Nat × Nat) : Nat × Nat :=
  let q := st.1 + stepQ
  let r := st.2 + stepR
  if k ≤ r then (q + 1, r - k) else (q, r)

/-- Single-step invariant: stepping `(q, r)` by `(stride / k, stride % k)` maintains
    `q' * k + r' = (q * k + r) + stride` and `r' < k`. -/
theorem stepDivMod_step (k stride q r : Nat) (hk : 0 < k) (hr : r < k) :
    let st' := stepDivMod k (stride / k) (stride % k) (q, r)
    st'.1 * k + st'.2 = q * k + r + stride ∧ st'.2 < k := by
  dsimp only [stepDivMod]
  have hmod : stride % k < k := Nat.mod_lt stride hk
  have hdm : k * (stride / k) + stride % k = stride := Nat.div_add_mod stride k
  split
  · rename_i hge
    dsimp only
    constructor
    · have : (q + stride / k + 1) * k = q * k + k * (stride / k) + k := by
        rw [Nat.add_mul, Nat.add_mul, Nat.one_mul, Nat.mul_comm (stride / k) k]
      omega
    · omega
  · rename_i hlt
    dsimp only
    constructor
    · have : (q + stride / k) * k = q * k + k * (stride / k) := by
        rw [Nat.add_mul, Nat.mul_comm (stride / k) k]
      omega
    · omega

/-- Iterate `stepDivMod` `steps` times. -/
def iterStepDivMod (k stepQ stepR : Nat) : Nat → Nat × Nat → Nat × Nat
  | 0, st => st
  | steps + 1, st => iterStepDivMod k stepQ stepR steps (stepDivMod k stepQ stepR st)

/-- Multi-step induction theorem: after `steps` iterations starting from `(init / k, init % k)`,
    incremental stepping equals `((init + steps * stride) / k, (init + steps * stride) % k)`
    with zero divisions inside the loop. -/
theorem iterStepDivMod_eq_divMod (k stride init steps : Nat) (hk : 0 < k) :
    iterStepDivMod k (stride / k) (stride % k) steps (init / k, init % k) =
      ((init + steps * stride) / k, (init + steps * stride) % k) := by
  induction steps generalizing init with
  | zero =>
      simp [iterStepDivMod]
  | succ s ih =>
      simp only [iterStepDivMod]
      have hst := stepDivMod_step k stride (init / k) (init % k) hk (Nat.mod_lt init hk)
      let st1 := stepDivMod k (stride / k) (stride % k) (init / k, init % k)
      have hdm : init / k * k + init % k = init := by
        rw [Nat.mul_comm]; exact Nat.div_add_mod init k
      have heq_sum : st1.1 * k + st1.2 = init + stride := by
        have h1 : st1.1 * k + st1.2 = init / k * k + init % k + stride := hst.1
        omega
      have hst1_eq : st1 = ((init + stride) / k, (init + stride) % k) := by
        have hq : st1.1 = (init + stride) / k := by
          have : (st1.1 * k + st1.2) / k = st1.1 := by
            rw [Nat.add_comm, Nat.add_mul_div_right _ _ hk, Nat.div_eq_of_lt hst.2, Nat.zero_add]
          rw [← heq_sum, this]
        have hr : st1.2 = (init + stride) % k := by
          have : (st1.1 * k + st1.2) % k = st1.2 := by
            rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hst.2]
          rw [← heq_sum, this]
        exact Prod.ext hq hr
      change iterStepDivMod k (stride / k) (stride % k) s st1 = _
      rw [hst1_eq, ih (init + stride)]
      have hidx : init + stride + s * stride = init + (s + 1) * stride := by
        rw [Nat.add_mul, Nat.one_mul]; omega
      rw [hidx]

/-! ### 3. Incremental Paged-KV Backward Stepping (`Dao-AILab/flash-attention#3401`) -/

/-- One division-free backward step of `(bt_idx, bt_off)` in FA2 split-KV paged decode. -/
def stepPageBack (pageBlockSize kBlockN : Nat) (st : Nat × Nat) : Nat × Nat :=
  if st.2 == 0 then (st.1 - 1, pageBlockSize - kBlockN) else (st.1, st.2 - kBlockN)

/-- Exactness of FA2 incremental paged-KV backward stepping: whenever `kBlockN ∣ pageBlockSize`
    (guaranteed by FA2's `page_block_size % 256 == 0` and `256 % kBlockN == 0`), stepping
    `(bt_idx, bt_off)` backward matches `((nBlock - 1) * kBlockN / pageBlockSize, % pageBlockSize)`,
    and `bt_off' == pageBlockSize - kBlockN` holds iff the step crossed a page boundary. -/
theorem stepPageBack_eq_divMod (pageBlockSize kBlockN nBlock : Nat)
    (hbn : 0 < kBlockN) (hdvd : kBlockN ∣ pageBlockSize) (hpbs : kBlockN ≤ pageBlockSize)
    (hpos : 0 < nBlock) :
    stepPageBack pageBlockSize kBlockN
      ((nBlock * kBlockN) / pageBlockSize, (nBlock * kBlockN) % pageBlockSize) =
    (((nBlock - 1) * kBlockN) / pageBlockSize, ((nBlock - 1) * kBlockN) % pageBlockSize) := by
  obtain ⟨m, hm⟩ := hdvd
  have hm_pos : 0 < m := by
    rcases Nat.eq_zero_or_pos m with rfl | h
    · simp at hm; omega
    · exact h
  have hpbs_pos : 0 < pageBlockSize := by omega
  unfold stepPageBack
  -- Express (nBlock * kBlockN) / (kBlockN * m) = nBlock / m and % = (nBlock % m) * kBlockN
  have hdiv_cur : (nBlock * kBlockN) / pageBlockSize = nBlock / m := by
    rw [hm, Nat.mul_comm nBlock kBlockN, Nat.mul_div_mul_left nBlock m hbn]
  have hmod_cur : (nBlock * kBlockN) % pageBlockSize = kBlockN * (nBlock % m) := by
    rw [hm, Nat.mul_comm nBlock kBlockN, Nat.mul_mod_mul_left kBlockN nBlock m]
  have hdiv_prev : ((nBlock - 1) * kBlockN) / pageBlockSize = (nBlock - 1) / m := by
    rw [hm, Nat.mul_comm (nBlock - 1) kBlockN, Nat.mul_div_mul_left (nBlock - 1) m hbn]
  have hmod_prev : ((nBlock - 1) * kBlockN) % pageBlockSize = kBlockN * ((nBlock - 1) % m) := by
    rw [hm, Nat.mul_comm (nBlock - 1) kBlockN, Nat.mul_mod_mul_left kBlockN (nBlock - 1) m]
  rw [hdiv_cur, hmod_cur, hdiv_prev, hmod_prev]
  by_cases hzero : nBlock % m = 0
  · have hbe : (kBlockN * (nBlock % m) == 0) = true := by simp [hzero]
    rw [hbe]
    simp only [↓reduceIte]
    have hq_pos : 0 < nBlock / m := by
      have hdm := Nat.div_add_mod nBlock m
      rcases Nat.eq_zero_or_pos (nBlock / m) with hq0 | hqp
      · rw [hq0, hzero] at hdm; simp at hdm; omega
      · exact hqp
    have hdiv_step : nBlock / m - 1 = (nBlock - 1) / m := by
      have hdm := Nat.div_add_mod nBlock m
      have heq : nBlock - 1 = m * (nBlock / m - 1) + (m - 1) := by
        have : m * (nBlock / m - 1) + m = m * (nBlock / m) := by
          rw [Nat.mul_sub_left_distrib, Nat.mul_one]
          have : m ≤ m * (nBlock / m) := Nat.le_mul_of_pos_right m hq_pos
          omega
        omega
      have : (m * (nBlock / m - 1) + (m - 1)) / m = nBlock / m - 1 := by
        rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_right _ _ hm_pos,
            Nat.div_eq_of_lt (by omega : m - 1 < m), Nat.zero_add]
      rw [heq, this]
    have hmod_step : pageBlockSize - kBlockN = kBlockN * ((nBlock - 1) % m) := by
      have hdm := Nat.div_add_mod nBlock m
      have heq : nBlock - 1 = m * (nBlock / m - 1) + (m - 1) := by
        have : m * (nBlock / m - 1) + m = m * (nBlock / m) := by
          rw [Nat.mul_sub_left_distrib, Nat.mul_one]
          have : m ≤ m * (nBlock / m) := Nat.le_mul_of_pos_right m hq_pos
          omega
        omega
      have hrem : (nBlock - 1) % m = m - 1 := by
        rw [heq, Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_right,
            Nat.mod_eq_of_lt (by omega : m - 1 < m)]
      rw [hrem, hm, Nat.mul_sub_left_distrib, Nat.mul_one]
    exact Prod.ext hdiv_step hmod_step
  · have hmod_pos : 0 < nBlock % m := Nat.pos_of_ne_zero hzero
    have hne : kBlockN * (nBlock % m) ≠ 0 := Nat.mul_ne_zero (by omega) hzero
    have hbe : (kBlockN * (nBlock % m) == 0) = false := beq_false_of_ne hne
    rw [hbe]
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hdm := Nat.div_add_mod nBlock m
    have hrem_lt : nBlock % m < m := Nat.mod_lt nBlock hm_pos
    have heq : nBlock - 1 = m * (nBlock / m) + (nBlock % m - 1) := by omega
    have hdiv_step : nBlock / m = (nBlock - 1) / m := by
      rw [heq, Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_right _ _ hm_pos,
          Nat.div_eq_of_lt (by omega : nBlock % m - 1 < m), Nat.zero_add]
    have hmod_step : kBlockN * (nBlock % m) - kBlockN = kBlockN * ((nBlock - 1) % m) := by
      have hrem : (nBlock - 1) % m = nBlock % m - 1 := by
        rw [heq, Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_right,
            Nat.mod_eq_of_lt (by omega : nBlock % m - 1 < m)]
      rw [hrem, Nat.mul_sub_left_distrib, Nat.mul_one]
    exact Prod.ext hdiv_step hmod_step

/-! ### 4. Power-of-2 Bitmask Modulo Equivalence (`pytorch/pytorch` `ScanUtils.cuh`) -/

/-- Exact 32-bit `BitVec` equivalence: `x % (1 <<< m) = x &&& ((1 <<< m) - 1)` for all `m < 32`.
    Pure kernel proof using `Nat.and_two_pow_sub_one_eq_mod` (standard Lean axioms only). -/
theorem bitvec32_mod_pow2_eq_and (x m : BitVec 32) (hm : m.toNat < 32) :
    x % (1#32 <<< m) = x &&& ((1#32 <<< m) - 1#32) := by
  apply BitVec.eq_of_toNat_eq
  have hpow_lt : 2 ^ m.toNat < 2 ^ 32 := Nat.pow_lt_pow_right (by omega) hm
  have hpow_pos : 0 < 2 ^ m.toNat := Nat.pow_pos (by omega)
  have hshl : (1#32 <<< m).toNat = 2 ^ m.toNat := by
    change (1#32 <<< m.toNat).toNat = 2 ^ m.toNat
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by decide : 1 < 2 ^ 32), Nat.shiftLeft_eq, Nat.one_mul,
        Nat.mod_eq_of_lt hpow_lt]
  have hsub : ((1#32 <<< m) - 1#32).toNat = 2 ^ m.toNat - 1 := by
    have hle : (1#32 : BitVec 32) ≤ 1#32 <<< m := by
      rw [BitVec.le_def, hshl]
      exact hpow_pos
    rw [BitVec.toNat_sub_of_le hle, hshl]
    rfl
  rw [BitVec.toNat_umod, BitVec.toNat_and, hshl, hsub, Nat.and_two_pow_sub_one_eq_mod]

end TileCert.FastDivmod
