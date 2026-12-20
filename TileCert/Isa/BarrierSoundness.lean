/-
  TileCert/Isa/BarrierSoundness.lean
  ==================================
  Mechanized soundness theory for extracted multi-warp / multi-wavefront
  shared-memory (SMEM / LDS) initialization traces and CTA-wide barrier visibility
  (`bar.sync 0` on NVIDIA NVPTX, `s_barrier` on AMDGPU CDNA3/CDNA4).

  Design highlights (zero `sorry`, zero `admit`, zero custom `axiom`, zero `native_decide`):
  1. Two-plane concrete CTA shared-memory operational semantics (`CtaSmemState`):
     - `visible b`: byte `b` was written by some warp `w < numWarps` prior to the
       most recent CTA-wide barrier (`bar.sync` / `s_barrier`), making it safely
       visible to ALL warps in the CTA.
     - `localWritten w b`: byte `b` was written by warp `w` in the current phase
       (visible to warp `w` itself before a barrier, NOT yet visible to other warps).
  2. Formal barrier promotion (`barrier`):
     - `visible' b = visible b ∨ ∃ w < numWarps, localWritten w b`.
     - Cross-warp read WITHOUT a barrier is formally rejected (`missing_barrier_unsafe`);
       cross-warp read AFTER a barrier is formally proved safe (`checkBarrierProgSafe_sound`).
  3. Exact soundness of TileCert's `writtenMinWarp` multi-warp tracker (`minWarp_barrier_sound`)
     and universal parametric CTA tile-fill theorem (`cta_linear_fill_barrier_sound`).
  4. Compact decidable verifier (`checkBarrierProgSafe`) for kernel-checked `by decide`
     certificates (`--emit-cert`).
-/

namespace TileCert.Isa

/-! ### 1. Concrete Multi-Warp CTA Barrier & SMEM Initialization Semantics -/

/-- A single byte-range memory write or read by a warp `warpId` across byte offsets `[lo, hi)`,
    or a CTA-wide synchronization barrier (`bar.sync` / `s_barrier`). -/
inductive BarrierOp where
  | writeRange (warpId lo hi : Nat)              -- warp `warpId` writes bytes `[lo, hi)`
  | ctaWriteRange (lo hi : Nat)                  -- all warps `w < numWarps` collectively write `[lo, hi)`
  | barrier                                      -- CTA-wide `bar.sync` / `s_barrier`
  | readRange (warpId lo hi : Nat)               -- warp `warpId` reads bytes `[lo, hi)`
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Concrete two-plane CTA shared-memory initialization state:
    - `visible b`: byte `b` is initialized and visible to every warp (from a completed barrier).
    - `localWritten w b`: byte `b` has been written by warp `w` since the last barrier. -/
structure CtaSmemState where
  visible      : Nat → Bool
  localWritten : Nat → Nat → Bool

/-- Fresh uninitialized CTA shared memory at kernel entry. -/
def CtaSmemState.empty : CtaSmemState :=
  { visible := fun _ => false, localWritten := fun _ _ => false }

/-- Byte `b` is safely readable by warp `w` iff it is globally visible (written before a
    prior barrier) or written locally by the same warp `w`. -/
def CtaSmemState.readableBy (s : CtaSmemState) (w b : Nat) : Prop :=
  s.visible b = true ∨ s.localWritten w b = true

/-- Concrete single-step safety predicate for a `BarrierOp` in a CTA of `numWarps` warps. -/
def BarrierOpSafe (numWarps : Nat) (s : CtaSmemState) : BarrierOp → Prop
  | .readRange w lo hi =>
      w < numWarps → ∀ b, lo ≤ b → b < hi → s.readableBy w b
  | _ => True

/-- Concrete state transition for a single `BarrierOp` in a CTA of `numWarps` warps. -/
def stepCtaSmem (numWarps : Nat) (s : CtaSmemState) : BarrierOp → CtaSmemState
  | .writeRange w lo hi =>
      { s with
        localWritten := fun w' b =>
          if w' == w && decide (lo ≤ b ∧ b < hi) then true else s.localWritten w' b }
  | .ctaWriteRange lo hi =>
      { s with
        localWritten := fun w' b =>
          if decide (w' < numWarps ∧ lo ≤ b ∧ b < hi) then true else s.localWritten w' b }
  | .barrier =>
      { visible := fun b =>
          s.visible b || (List.range numWarps).any (fun w => s.localWritten w b),
        localWritten := fun _ _ => false }
  | .readRange _ _ _ => s

/-- End-to-end concrete safety: every `readRange` in `prog` reads only initialized bytes
    visible to the reading warp (either written locally by the same warp, or written by
    any warp `w < numWarps` before a CTA-wide barrier). -/
def AllBarrierReadsInitialized (numWarps : Nat) : CtaSmemState → List BarrierOp → Prop
  | _, [] => True
  | s, op :: rest =>
      BarrierOpSafe numWarps s op ∧
      AllBarrierReadsInitialized numWarps (stepCtaSmem numWarps s op) rest

/-! ### 2. Fundamental Barrier & Visibility Theorems -/

/-- Helper characterizing `(List.range n).any p = true` as `∃ w < n, p w = true`. -/
theorem any_range_iff {n : Nat} {p : Nat → Bool} :
    (List.range n).any p = true ↔ ∃ w, w < n ∧ p w = true := by
  simp [List.any_eq_true, List.mem_range]

/-- After `bar.sync` / `s_barrier`, any byte written by ANY warp `w < numWarps` becomes
    globally `visible` to EVERY warp `w'`. -/
theorem barrier_promotes_any_warp (numWarps : Nat) (s : CtaSmemState) (w b : Nat)
    (hw : w < numWarps) (hwr : s.localWritten w b = true) :
    (stepCtaSmem numWarps s .barrier).visible b = true := by
  simp only [stepCtaSmem, Bool.or_eq_true]
  right
  exact any_range_iff.mpr ⟨w, hw, hwr⟩

/-- `bar.sync` / `s_barrier` is monotonic on already-visible bytes. -/
theorem barrier_preserves_visible (numWarps : Nat) (s : CtaSmemState) (b : Nat)
    (hv : s.visible b = true) :
    (stepCtaSmem numWarps s .barrier).visible b = true := by
  simp [stepCtaSmem, hv]

/-- **Missing-Barrier Counterexample:** If Warp 1 writes bytes `[128, 256)` and Warp 0
    reads `[128, 132)` WITHOUT an intervening `bar.sync`, concrete CTA safety FAILS. -/
theorem missing_barrier_unsafe :
    ¬ AllBarrierReadsInitialized 2 CtaSmemState.empty
        [.writeRange 1 128 256, .readRange 0 128 132] := by
  intro h
  rcases h with ⟨_, h2, _⟩
  have hr := h2 (by decide) 128 (by decide) (by decide)
  unfold CtaSmemState.readableBy stepCtaSmem CtaSmemState.empty at hr
  simp at hr

/-- **Multi-Warp Barrier Safety Example (FusedRL `sh_dw` / `sh_g` pattern):**
    Warp 0 writes `[0, 128)`, Warp 1 writes `[128, 256)`, CTA executes `bar.sync`,
    then Warp 0 safely reads the entire `[0, 256)` buffer! -/
theorem multi_warp_barrier_safe_example :
    AllBarrierReadsInitialized 2 CtaSmemState.empty
      [.writeRange 0 0 128, .writeRange 1 128 256, .barrier, .readRange 0 0 256] := by
  refine ⟨trivial, trivial, trivial, ?_, trivial⟩
  intro _ b hlo hhi
  unfold CtaSmemState.readableBy
  left
  by_cases h128 : b < 128
  · apply barrier_promotes_any_warp 2 _ 0 b (by decide)
    simp [stepCtaSmem, h128]
  · apply barrier_promotes_any_warp 2 _ 1 b (by decide)
    simp only [stepCtaSmem]
    have hge : 128 ≤ b := by omega
    simp [hge, hhi]

/-! ### 3. Soundness of `writtenMinWarp` Multi-Warp Tracker & Universal Tile-Fill Theorem -/

/-- Soundness invariant for TileCert's `writtenMinWarp` table (used in `TileCert.Isa.Ptx.Audit`):
    whenever `minWarp b < numWarps`, some warp `w < numWarps` has written byte `b`
    (either already promoted to `visible` or locally written in the current phase). -/
def MinWarpTableSound (numWarps : Nat) (minWarp : Nat → Nat) (s : CtaSmemState) : Prop :=
  ∀ b, minWarp b < numWarps →
    s.visible b = true ∨ ∃ w, w < numWarps ∧ s.localWritten w b = true

/-- Updating `minWarp` with `min (minWarp b) w` when warp `w < numWarps` writes `[lo, hi)`
    preserves `MinWarpTableSound`. -/
theorem minWarp_writeRange_sound (numWarps : Nat) (minWarp : Nat → Nat) (s : CtaSmemState)
    (w lo hi : Nat) (hw : w < numWarps)
    (hs : MinWarpTableSound numWarps minWarp s) :
    MinWarpTableSound numWarps
      (fun b => if decide (lo ≤ b ∧ b < hi) then min (minWarp b) w else minWarp b)
      (stepCtaSmem numWarps s (.writeRange w lo hi)) := by
  intro b hlt
  by_cases hrg : lo ≤ b ∧ b < hi
  · right
    refine ⟨w, hw, ?_⟩
    simp [stepCtaSmem, hrg]
  · have hdec : decide (lo ≤ b ∧ b < hi) = false := decide_eq_false hrg
    simp only [hdec, Bool.false_eq_true, ↓reduceIte] at hlt
    rcases hs b hlt with hv | ⟨w0, hw0, hl0⟩
    · left; exact hv
    · right
      refine ⟨w0, hw0, ?_⟩
      simp [stepCtaSmem, hl0]

/-- After `bar.sync` / `s_barrier`, `MinWarpTableSound` implies EVERY byte with
    `minWarp b < numWarps` is globally `visible` to EVERY warp `w' < numWarps`! -/
theorem minWarp_barrier_visible (numWarps : Nat) (minWarp : Nat → Nat) (s : CtaSmemState)
    (hs : MinWarpTableSound numWarps minWarp s) (b : Nat) (hlt : minWarp b < numWarps) :
    (stepCtaSmem numWarps s .barrier).visible b = true := by
  rcases hs b hlt with hv | ⟨w, hw, hloc⟩
  · exact barrier_preserves_visible numWarps s b hv
  · exact barrier_promotes_any_warp numWarps s w b hw hloc

/-- **Universal Parametric CTA Linear Tile-Fill Theorem (`cta_linear_fill_barrier_sound`):**
    For ANY `numWarps`, `warpSize > 0`, `elemBytes > 0`, and `base`: if every warp
    `w < numWarps` writes its contiguous slice `[base + w * warpSize * elemBytes, base + (w + 1) * warpSize * elemBytes)`
    and the CTA executes `bar.sync`, then EVERY byte `b` in `[base, base + numWarps * warpSize * elemBytes)`
    is initialized and `visible` to EVERY warp! -/
theorem cta_linear_fill_barrier_sound
    (numWarps warpSize elemBytes base : Nat)
    (hw : 0 < warpSize) (he : 0 < elemBytes)
    (s : CtaSmemState)
    (hfill : ∀ w, w < numWarps → ∀ b,
      base + w * (warpSize * elemBytes) ≤ b →
      b < base + (w + 1) * (warpSize * elemBytes) →
      s.localWritten w b = true) :
    ∀ b, base ≤ b → b < base + numWarps * (warpSize * elemBytes) →
      (stepCtaSmem numWarps s .barrier).visible b = true := by
  intro b hlo hhi
  let stride := warpSize * elemBytes
  have hstride_pos : 0 < stride := Nat.mul_pos hw he
  let off := b - base
  let w := off / stride
  have hoff_lt : off < numWarps * stride := by
    dsimp only [off, stride]
    omega
  have hw_lt : w < numWarps := by
    have hmul : w * stride ≤ off := Nat.div_mul_le_self off stride
    by_cases hge : numWarps ≤ w
    · have : numWarps * stride ≤ w * stride := Nat.mul_le_mul_right stride hge
      omega
    · omega
  have hdiv_add : stride * w + off % stride = off := Nat.div_add_mod off stride
  have hmod_lt : off % stride < stride := Nat.mod_lt off hstride_pos
  have hb_lo : base + w * stride ≤ b := by
    have : w * stride = stride * w := Nat.mul_comm w stride
    omega
  have hb_hi : b < base + (w + 1) * stride := by
    have : (w + 1) * stride = stride * w + stride := by
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]
    omega
  exact barrier_promotes_any_warp numWarps s w b hw_lt (hfill w hw_lt b hb_lo hb_hi)

/-! ### 4. Decidable Range-Set Verifier & Certificate Emitter (`--emit-cert`) -/

/-- Decidable interval-list abstract state for fast `by decide` barrier certificates:
    - `visRanges`: list of `[lo, hi)` byte ranges globally visible after a barrier.
    - `locRanges`: list of `(warpId, lo, hi)` byte ranges written locally since the last barrier. -/
structure AbsBarrierState where
  visRanges : List (Nat × Nat) := []
  locRanges : List (Nat × Nat × Nat) := []
  deriving Repr, BEq

/-- Fuel-bounded exact interval-union coverage checker: proves `[lo, hi) ⊆ ⋃ ranges` by
    repeatedly advancing `lo` across any overlapping interval `(a, b)` with `a ≤ lo ∧ lo < b`. -/
def rangeCoveredFuel (ranges : List (Nat × Nat)) : Nat → Nat → Nat → Bool
  | 0, lo, hi => decide (hi ≤ lo)
  | fuel + 1, lo, hi =>
      if hi ≤ lo then true
      else
        match ranges.find? (fun ab => decide (ab.1 ≤ lo) && decide (lo < ab.2)) with
        | some (_, b) => rangeCoveredFuel ranges fuel b hi
        | none        => false

def checkRangeCovered (ranges : List (Nat × Nat)) (lo hi : Nat) : Bool :=
  rangeCoveredFuel ranges (ranges.length + 1) lo hi

private theorem rangeCoveredFuel_sound (ranges : List (Nat × Nat)) (P : Nat → Prop)
    (hP : ∀ ab ∈ ranges, ∀ x, ab.1 ≤ x → x < ab.2 → P x) :
    ∀ fuel lo hi, rangeCoveredFuel ranges fuel lo hi = true →
      ∀ x, lo ≤ x → x < hi → P x := by
  intro fuel
  induction fuel with
  | zero =>
    intro lo hi hok x hxlo hxhi
    simp only [rangeCoveredFuel, decide_eq_true_eq] at hok
    omega
  | succ f ih =>
    intro lo hi hok x hxlo hxhi
    unfold rangeCoveredFuel at hok
    by_cases hle : hi ≤ lo
    · omega
    · simp only [hle, ↓reduceIte] at hok
      cases hfind : ranges.find? (fun ab => decide (ab.1 ≤ lo) && decide (lo < ab.2)) with
      | none => simp [hfind] at hok
      | some ab =>
        simp only [hfind] at hok
        have hmem : ab ∈ ranges := List.mem_of_find?_eq_some hfind
        have hpred : ab.1 ≤ lo ∧ lo < ab.2 := by
          have := List.find?_some hfind
          simpa [Bool.and_eq_true, decide_eq_true_eq] using this
        by_cases hxb : x < ab.2
        · exact hP ab hmem x (by omega) hxb
        · exact ih ab.2 hi hok x (by omega) hxhi

/-- Soundness invariant connecting `AbsBarrierState` to concrete `CtaSmemState`. -/
def AbsBarrierSound (numWarps : Nat) (ast : AbsBarrierState) (s : CtaSmemState) : Prop :=
  (∀ ab ∈ ast.visRanges, ∀ b, ab.1 ≤ b → b < ab.2 → s.visible b = true) ∧
  (∀ wlo ∈ ast.locRanges, wlo.1 < numWarps ∧ ∀ b, wlo.2.1 ≤ b → b < wlo.2.2 → s.localWritten wlo.1 b = true)

/-- Single abstract step for `BarrierOp`, returning `(checkPassed, nextState)`. -/
def stepAbsBarrier (numWarps : Nat) (ast : AbsBarrierState) : BarrierOp → Bool × AbsBarrierState
  | .writeRange w lo hi =>
      if w < numWarps then (true, { ast with locRanges := (w, lo, hi) :: ast.locRanges })
      else (true, ast)
  | .ctaWriteRange lo hi =>
      if 0 < numWarps then (true, { ast with locRanges := (0, lo, hi) :: ast.locRanges })
      else (true, ast)
  | .barrier =>
      let promoted := ast.locRanges.map (fun (_, lo, hi) => (lo, hi))
      (true, { visRanges := promoted ++ ast.visRanges, locRanges := [] })
  | .readRange w lo hi =>
      if w < numWarps then
        let ownLoc := ast.locRanges.filterMap (fun (w', a, b) => if w' == w then some (a, b) else none)
        let ok := checkRangeCovered (ast.visRanges ++ ownLoc) lo hi
        (ok, ast)
      else (true, ast)

def checkBarrierProgFrom (numWarps : Nat) : AbsBarrierState → List BarrierOp → Bool
  | _, [] => true
  | ast, op :: rest =>
      let (ok, ast') := stepAbsBarrier numWarps ast op
      ok && checkBarrierProgFrom numWarps ast' rest

/-- Entry-point decidable verifier for multi-warp barrier / SMEM initialization programs. -/
def checkBarrierProgSafe (numWarps : Nat) (prog : List BarrierOp) : Bool :=
  checkBarrierProgFrom numWarps {} prog

theorem stepAbsBarrier_sound (numWarps : Nat) (ast : AbsBarrierState) (s : CtaSmemState) (op : BarrierOp)
    (hs : AbsBarrierSound numWarps ast s)
    (hok : (stepAbsBarrier numWarps ast op).1 = true) :
    BarrierOpSafe numWarps s op ∧
    AbsBarrierSound numWarps (stepAbsBarrier numWarps ast op).2 (stepCtaSmem numWarps s op) := by
  cases op with
  | writeRange w lo hi =>
    refine ⟨trivial, ?_⟩
    dsimp only [stepAbsBarrier]
    by_cases hw : w < numWarps
    · simp only [hw, ↓reduceIte]
      refine ⟨hs.1, ?_⟩
      intro wlo hmem
      rcases List.mem_cons.mp hmem with rfl | htl
      · refine ⟨hw, fun b hlo hhi => ?_⟩
        simp [stepCtaSmem, hlo, hhi]
      · rcases hs.2 wlo htl with ⟨hw0, hloc⟩
        refine ⟨hw0, fun b hlo hhi => ?_⟩
        simp [stepCtaSmem, hloc b hlo hhi]
    · simp only [hw, ↓reduceIte]
      refine ⟨hs.1, ?_⟩
      intro wlo hmem
      rcases hs.2 wlo hmem with ⟨hw0, hloc⟩
      refine ⟨hw0, fun b hlo hhi => ?_⟩
      simp [stepCtaSmem, hloc b hlo hhi]
  | ctaWriteRange lo hi =>
    refine ⟨trivial, ?_⟩
    dsimp only [stepAbsBarrier]
    by_cases hpos : 0 < numWarps
    · simp only [hpos, ↓reduceIte]
      refine ⟨hs.1, ?_⟩
      intro wlo hmem
      rcases List.mem_cons.mp hmem with rfl | htl
      · refine ⟨hpos, fun b hlo hhi => ?_⟩
        simp [stepCtaSmem, hpos, hlo, hhi]
      · rcases hs.2 wlo htl with ⟨hw0, hloc⟩
        refine ⟨hw0, fun b hlo hhi => ?_⟩
        simp only [stepCtaSmem]
        by_cases hc : decide (wlo.1 < numWarps ∧ lo ≤ b ∧ b < hi) = true
        · simp [hc]
        · simp [hc, hloc b hlo hhi]
    · simp only [hpos, ↓reduceIte]
      refine ⟨hs.1, ?_⟩
      intro wlo hmem
      rcases hs.2 wlo hmem with ⟨hw0, hloc⟩
      refine ⟨hw0, fun b hlo hhi => ?_⟩
      simp only [stepCtaSmem]
      by_cases hc : decide (wlo.1 < numWarps ∧ lo ≤ b ∧ b < hi) = true
      · simp [hc]
      · simp [hc, hloc b hlo hhi]
  | barrier =>
    refine ⟨trivial, ?_⟩
    dsimp only [stepAbsBarrier]
    refine ⟨?_, by intro wlo hmem; cases hmem⟩
    intro ab hmem b hlo hhi
    rcases List.mem_append.mp hmem with hprom | Hvis
    · rcases List.mem_map.mp hprom with ⟨⟨w, a, c⟩, hlocMem, heq⟩
      subst heq
      rcases hs.2 (w, a, c) hlocMem with ⟨hw, hwr⟩
      exact barrier_promotes_any_warp numWarps s w b hw (hwr b hlo hhi)
    · exact barrier_preserves_visible numWarps s b (hs.1 ab Hvis b hlo hhi)
  | readRange w lo hi =>
    dsimp only [stepAbsBarrier] at hok ⊢
    by_cases hw : w < numWarps
    · simp only [hw, ↓reduceIte] at hok ⊢
      refine ⟨?_, hs⟩
      intro _ b hlo hhi
      let ownLoc := ast.locRanges.filterMap (fun (w', a, c) => if w' == w then some (a, c) else none)
      have hcov : ∀ ab ∈ ast.visRanges ++ ownLoc, ∀ x, ab.1 ≤ x → x < ab.2 → s.readableBy w x := by
        intro ab hmem x hxlo hxhi
        rcases List.mem_append.mp hmem with hvis | hloc
        · left; exact hs.1 ab hvis x hxlo hxhi
        · right
          rcases List.mem_filterMap.mp hloc with ⟨⟨w', a, c⟩, hlm, hopt⟩
          by_cases heqW : w' = w
          · subst heqW
            simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hopt
            subst hopt
            exact (hs.2 (w', a, c) hlm).2 x hxlo hxhi
          · have hbf : (w' == w) = false := beq_false_of_ne heqW
            simp [hbf] at hopt
      exact rangeCoveredFuel_sound (ast.visRanges ++ ownLoc) (s.readableBy w) hcov _ lo hi hok b hlo hhi
    · simp only [hw, ↓reduceIte]
      refine ⟨fun hw' => absurd hw' hw, hs⟩

theorem checkBarrierProgFrom_sound (numWarps : Nat) (ast : AbsBarrierState) (s : CtaSmemState)
    (prog : List BarrierOp)
    (hs : AbsBarrierSound numWarps ast s)
    (hok : checkBarrierProgFrom numWarps ast prog = true) :
    AllBarrierReadsInitialized numWarps s prog := by
  induction prog generalizing ast s with
  | nil => trivial
  | cons op rest ih =>
    unfold checkBarrierProgFrom at hok
    have hsplit : (stepAbsBarrier numWarps ast op).1 = true ∧
        checkBarrierProgFrom numWarps (stepAbsBarrier numWarps ast op).2 rest = true := by
      cases h1 : (stepAbsBarrier numWarps ast op).1 <;> simp [h1] at hok
      exact ⟨rfl, hok⟩
    obtain ⟨hsafe, hnext⟩ := stepAbsBarrier_sound numWarps ast s op hs hsplit.1
    exact ⟨hsafe, ih (stepAbsBarrier numWarps ast op).2 (stepCtaSmem numWarps s op) hnext hsplit.2⟩

/-- **Main End-to-End Multi-Warp Barrier & SMEM-Initialization Soundness Theorem:**
    If `checkBarrierProgSafe numWarps prog = true`, then starting from completely
    uninitialized CTA shared memory, every warp read in `prog` is guaranteed initialized
    and visible under the multi-warp `bar.sync` / `s_barrier` operational semantics. -/
theorem checkBarrierProgSafe_sound (numWarps : Nat) (prog : List BarrierOp)
    (hok : checkBarrierProgSafe numWarps prog = true) :
    AllBarrierReadsInitialized numWarps CtaSmemState.empty prog :=
  checkBarrierProgFrom_sound numWarps {} CtaSmemState.empty prog
    ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩ hok

/-! ### 5. `--emit-cert` Barrier Certificate Emitter -/

def fmtBarrierOp : BarrierOp → String
  | .writeRange w lo hi  => s!".writeRange {w} {lo} {hi}"
  | .ctaWriteRange lo hi => s!".ctaWriteRange {lo} {hi}"
  | .barrier             => ".barrier"
  | .readRange w lo hi   => s!".readRange {w} {lo} {hi}"

/-- Emit a kernel-checkable multi-warp barrier / SMEM-initialization certificate theorem
    proved by `checkBarrierProgSafe_sound ... (by decide)`. -/
def emitBarrierCertLines (kIdx : Nat) (kTag isaLabel : String)
    (numWarps : Nat) (prog : List BarrierOp) : Array String :=
  let hasRead := prog.any (fun op => match op with | .readRange _ _ _ => true | _ => false)
  if !hasRead || !checkBarrierProgSafe numWarps prog then #[]
  else
    let defNm := s!"k{kIdx}_{kTag}_barrier_ops"
    let thmNm := s!"k{kIdx}_{kTag}_barrier_init_sound"
    let body := String.intercalate ",\n" (prog.map (fun op => "  " ++ fmtBarrierOp op))
    #[
      s!"/-- Extracted {isaLabel} multi-warp shared-memory barrier trace ({prog.length} ops, {numWarps} warps). -/",
      s!"def {defNm} : List BarrierOp := [",
      body,
      "]",
      "",
      s!"/-- Mechanized multi-warp {isaLabel} SMEM initialization & barrier visibility proof: every read in `{defNm}` accesses only bytes initialized by the same warp or by any warp prior to a completed CTA barrier. -/",
      s!"theorem {thmNm} :",
      s!"    AllBarrierReadsInitialized {numWarps} CtaSmemState.empty {defNm} :=",
      s!"  checkBarrierProgSafe_sound {numWarps} {defNm} (by decide)",
      ""
    ]

/-! ### 6. Loop-Carried Cross-Warp SMEM WAR Race Semantics & Formal Soundness -/

/-- Unroll a loop body `body : List BarrierOp` for `k` consecutive iterations. -/
def unrollLoop (body : List BarrierOp) : Nat → List BarrierOp
  | 0     => []
  | k + 1 => body ++ unrollLoop body k

/-- Partition a barrier trace into maximal barrier-free epochs separated by `.barrier`.
    Warps execute asynchronously within each epoch and synchronize between adjacent epochs. -/
def splitEpochs : List BarrierOp → List (List BarrierOp)
  | [] => [[]]
  | .barrier :: rest => [] :: splitEpochs rest
  | op :: rest =>
      match splitEpochs rest with
      | []        => [[op]]
      | ep :: eps => (op :: ep) :: eps

/-- Decidable overlap test for half-open byte intervals `[lo1, hi1)` and `[lo2, hi2)`. -/
def rangesOverlap (lo1 hi1 lo2 hi2 : Nat) : Bool :=
  decide (lo1 < hi2 ∧ lo2 < hi1 ∧ lo1 < hi1 ∧ lo2 < hi2)

theorem rangesOverlap_iff (lo1 hi1 lo2 hi2 : Nat) :
    rangesOverlap lo1 hi1 lo2 hi2 = true ↔
      ∃ b, (lo1 ≤ b ∧ b < hi1) ∧ (lo2 ≤ b ∧ b < hi2) := by
  unfold rangesOverlap
  rw [decide_eq_true_eq]
  constructor
  · intro ⟨h1, h2, h3, h4⟩
    exact ⟨max lo1 lo2, ⟨Nat.le_max_left _ _, by omega⟩, ⟨Nat.le_max_right _ _, by omega⟩⟩
  · intro ⟨b, ⟨hlo1, hhi1⟩, ⟨hlo2, hhi2⟩⟩
    omega

/-- Concrete cross-warp WAR conflict between a read `r` and a write `w` occurring in the
    same barrier-free epoch (including across a loop back-edge when no barrier separates
    a read at the end of iteration `i` from a write at the start of iteration `i + 1`). -/
def OpCrossWarpWarConflict (numWarps : Nat) (r w : BarrierOp) : Prop :=
  match r, w with
  | .readRange wr rlo rhi, .writeRange ww wlo whi =>
      wr < numWarps ∧ ww < numWarps ∧ wr ≠ ww ∧
      ∃ b, (rlo ≤ b ∧ b < rhi) ∧ (wlo ≤ b ∧ b < whi)
  | .readRange wr rlo rhi, .ctaWriteRange wlo whi =>
      wr < numWarps ∧ 2 ≤ numWarps ∧
      ∃ b, (rlo ≤ b ∧ b < rhi) ∧ (wlo ≤ b ∧ b < whi)
  | _, _ => False

/-- Decidable boolean reflection of `OpCrossWarpWarConflict`. -/
def opWarConflictBool (numWarps : Nat) (r w : BarrierOp) : Bool :=
  match r, w with
  | .readRange wr rlo rhi, .writeRange ww wlo whi =>
      decide (wr < numWarps ∧ ww < numWarps ∧ wr ≠ ww) && rangesOverlap rlo rhi wlo whi
  | .readRange wr rlo rhi, .ctaWriteRange wlo whi =>
      decide (wr < numWarps ∧ 2 ≤ numWarps) && rangesOverlap rlo rhi wlo whi
  | _, _ => false

theorem opWarConflictBool_iff (numWarps : Nat) (r w : BarrierOp) :
    opWarConflictBool numWarps r w = true ↔ OpCrossWarpWarConflict numWarps r w := by
  cases r <;> cases w <;> simp [opWarConflictBool, OpCrossWarpWarConflict, rangesOverlap_iff,
    Bool.and_eq_true, decide_eq_true_eq, and_assoc]

/-- A barrier-free epoch `ep` is cross-warp WAR-race-free iff no read and write in `ep`
    conflict across distinct warps on an overlapping byte. -/
def EpochWarRaceFree (numWarps : Nat) (ep : List BarrierOp) : Prop :=
  ∀ r ∈ ep, ∀ w ∈ ep, ¬ OpCrossWarpWarConflict numWarps r w

/-- A trace `ops` is cross-warp WAR-race-free iff every barrier-free epoch in `splitEpochs ops`
    is cross-warp WAR-race-free. -/
def TraceWarRaceFree (numWarps : Nat) (ops : List BarrierOp) : Prop :=
  ∀ ep ∈ splitEpochs ops, EpochWarRaceFree numWarps ep

def epochWarRaceFreeBool (numWarps : Nat) (ep : List BarrierOp) : Bool :=
  ep.all (fun r => ep.all (fun w => !opWarConflictBool numWarps r w))

def traceWarRaceFreeBool (numWarps : Nat) (ops : List BarrierOp) : Bool :=
  (splitEpochs ops).all (epochWarRaceFreeBool numWarps)

theorem epochWarRaceFreeBool_iff (numWarps : Nat) (ep : List BarrierOp) :
    epochWarRaceFreeBool numWarps ep = true ↔ EpochWarRaceFree numWarps ep := by
  unfold epochWarRaceFreeBool EpochWarRaceFree
  simp only [List.all_eq_true, Bool.not_eq_true']
  constructor
  · intro h r hr w hw hconf
    have hf := h r hr w hw
    have ht := (opWarConflictBool_iff numWarps r w).mpr hconf
    rw [hf] at ht
    cases ht
  · intro h r hr w hw
    cases hb : opWarConflictBool numWarps r w with
    | false => rfl
    | true  => exact absurd ((opWarConflictBool_iff numWarps r w).mp hb) (h r hr w hw)

theorem traceWarRaceFreeBool_iff (numWarps : Nat) (ops : List BarrierOp) :
    traceWarRaceFreeBool numWarps ops = true ↔ TraceWarRaceFree numWarps ops := by
  unfold traceWarRaceFreeBool TraceWarRaceFree
  simp only [List.all_eq_true, epochWarRaceFreeBool_iff]

/-- Decidable verifier for loop-carried cross-warp WAR-race freedom: checks 2 unrolled
    iterations `body ++ body`, which is proved both sound and complete for arbitrary
    iteration counts `k : Nat` whenever `body` contains at least one `.barrier`. -/
def checkLoopWarRaceFree (numWarps : Nat) (body : List BarrierOp) : Bool :=
  traceWarRaceFreeBool numWarps (unrollLoop body 2)

/-! #### Structural Epoch Lemmas for Arbitrary-Iteration Soundness -/

theorem splitEpochs_ne_nil (xs : List BarrierOp) : splitEpochs xs ≠ [] := by
  cases xs with
  | nil => simp [splitEpochs]
  | cons op rest =>
    cases op with
    | barrier => simp [splitEpochs]
    | writeRange _ _ _ | ctaWriteRange _ _ | readRange _ _ _ =>
      dsimp only [splitEpochs]
      cases splitEpochs rest <;> simp

/-- Head epoch of `splitEpochs xs` (ops before the first `.barrier`). -/
def firstEpoch (xs : List BarrierOp) : List BarrierOp :=
  (splitEpochs xs).head (splitEpochs_ne_nil xs)

/-- Last epoch of `splitEpochs xs` (ops after the last `.barrier`). -/
def lastEpoch (xs : List BarrierOp) : List BarrierOp :=
  (splitEpochs xs).getLast (splitEpochs_ne_nil xs)

private theorem splitEpochs_cons_nonbarrier {op : BarrierOp} (hne : op ≠ .barrier)
    (rest : List BarrierOp) :
    ∃ ep eps, splitEpochs rest = ep :: eps ∧ splitEpochs (op :: rest) = (op :: ep) :: eps := by
  cases h : splitEpochs rest with
  | nil => exact absurd h (splitEpochs_ne_nil rest)
  | cons ep eps =>
    refine ⟨ep, eps, rfl, ?_⟩
    cases op with
    | barrier => exact absurd rfl hne
    | writeRange _ _ _ | ctaWriteRange _ _ | readRange _ _ _ =>
      simp [splitEpochs, h]

private theorem splitEpochs_append_eq (xs ys : List BarrierOp) :
    ∃ init lastE headE tail,
      splitEpochs xs = init ++ [lastE] ∧
      splitEpochs ys = headE :: tail ∧
      splitEpochs (xs ++ ys) = init ++ (lastE ++ headE) :: tail := by
  induction xs with
  | nil =>
    cases hy : splitEpochs ys with
    | nil => exact absurd hy (splitEpochs_ne_nil ys)
    | cons headE tail =>
      exact ⟨[], [], headE, tail, by simp [splitEpochs], rfl, by simp [hy]⟩
  | cons op rest ih =>
    rcases ih with ⟨init, lastE, headE, tail, hxs, hys, happ⟩
    cases op with
    | barrier =>
      refine ⟨[] :: init, lastE, headE, tail, ?_, hys, ?_⟩
      · simp [splitEpochs, hxs]
      · simp [splitEpochs, happ]
    | writeRange w lo hi =>
      cases init with
      | nil =>
        refine ⟨[], .writeRange w lo hi :: lastE, headE, tail, ?_, hys, ?_⟩
        · simp [splitEpochs, hxs]
        · simp [splitEpochs, happ]
      | cons e0 es =>
        refine ⟨(.writeRange w lo hi :: e0) :: es, lastE, headE, tail, ?_, hys, ?_⟩
        · simp [splitEpochs, hxs]
        · simp [splitEpochs, happ]
    | ctaWriteRange lo hi =>
      cases init with
      | nil =>
        refine ⟨[], .ctaWriteRange lo hi :: lastE, headE, tail, ?_, hys, ?_⟩
        · simp [splitEpochs, hxs]
        · simp [splitEpochs, happ]
      | cons e0 es =>
        refine ⟨(.ctaWriteRange lo hi :: e0) :: es, lastE, headE, tail, ?_, hys, ?_⟩
        · simp [splitEpochs, hxs]
        · simp [splitEpochs, happ]
    | readRange w lo hi =>
      cases init with
      | nil =>
        refine ⟨[], .readRange w lo hi :: lastE, headE, tail, ?_, hys, ?_⟩
        · simp [splitEpochs, hxs]
        · simp [splitEpochs, happ]
      | cons e0 es =>
        refine ⟨(.readRange w lo hi :: e0) :: es, lastE, headE, tail, ?_, hys, ?_⟩
        · simp [splitEpochs, hxs]
        · simp [splitEpochs, happ]

private theorem list_snoc_of_ne_nil {α : Type} :
    ∀ (xs : List α), xs ≠ [] → ∃ init last, xs = init ++ [last]
  | [], h => absurd rfl h
  | [x], _ => ⟨[], x, rfl⟩
  | x :: y :: rest, _ => by
      obtain ⟨init, last, h⟩ := list_snoc_of_ne_nil (y :: rest) (List.cons_ne_nil _ _)
      exact ⟨x :: init, last, by rw [h]; rfl⟩

private theorem splitEpochs_has_barrier_split (body : List BarrierOp) (hbar : .barrier ∈ body) :
    ∃ pre mid post, splitEpochs body = pre :: (mid ++ [post]) := by
  induction body with
  | nil => cases hbar
  | cons op rest ih =>
    rcases List.mem_cons.mp hbar with rfl | hrest
    · obtain ⟨mid, post, hsnoc⟩ := list_snoc_of_ne_nil (splitEpochs rest) (splitEpochs_ne_nil rest)
      exact ⟨[], mid, post, by simp [splitEpochs, hsnoc]⟩
    · rcases ih hrest with ⟨pre, mid, post, hrest_eq⟩
      cases op with
      | barrier =>
        exact ⟨[], pre :: mid, post, by simp [splitEpochs, hrest_eq]⟩
      | writeRange w lo hi =>
        exact ⟨.writeRange w lo hi :: pre, mid, post, by simp [splitEpochs, hrest_eq]⟩
      | ctaWriteRange lo hi =>
        exact ⟨.ctaWriteRange lo hi :: pre, mid, post, by simp [splitEpochs, hrest_eq]⟩
      | readRange w lo hi =>
        exact ⟨.readRange w lo hi :: pre, mid, post, by simp [splitEpochs, hrest_eq]⟩

private theorem splitEpochs_unroll_succ_mem (body : List BarrierOp) (pre : List BarrierOp)
    (mid : List (List BarrierOp)) (post : List BarrierOp)
    (hbody : splitEpochs body = pre :: (mid ++ [post])) :
    ∀ k : Nat,
      (∀ ep ∈ splitEpochs (unrollLoop body (k + 1)),
        ep = pre ∨ ep ∈ mid ∨ ep = post ∨ ep = post ++ pre) ∧
      ∃ rest, splitEpochs (unrollLoop body (k + 1)) = pre :: rest := by
  intro k
  induction k with
  | zero =>
    have hunroll : unrollLoop body 1 = body := by simp [unrollLoop]
    rw [hunroll, hbody]
    refine ⟨?_, mid ++ [post], rfl⟩
    intro ep hmem
    rcases List.mem_cons.mp hmem with rfl | htl
    · exact Or.inl rfl
    · rcases List.mem_append.mp htl with hm | hp
      · exact Or.inr (Or.inl hm)
      · rcases List.mem_singleton.mp hp with rfl
        exact Or.inr (Or.inr (Or.inl rfl))
  | succ k' ih =>
    rcases ih with ⟨ihMem, ⟨rest, hrest⟩⟩
    have hunroll : unrollLoop body (k' + 2) = body ++ unrollLoop body (k' + 1) := rfl
    rw [hunroll]
    rcases splitEpochs_append_eq body (unrollLoop body (k' + 1)) with
      ⟨init, lastE, headE, tail, h1, h2, happ⟩
    -- Extract init = pre :: mid, lastE = post from h1 and hbody
    have hbody_eq : pre :: (mid ++ [post]) = init ++ [lastE] := by rw [← hbody, h1]
    have hbody_eq2 : (pre :: mid) ++ [post] = init ++ [lastE] := by simpa using hbody_eq
    rcases List.append_inj_right' hbody_eq2 rfl with hlast_eq
    have hinit_eq : pre :: mid = init := List.append_inj_left' hbody_eq2 rfl
    have hlast_val : post = lastE := by simpa using hlast_eq
    have hys_eq : pre :: rest = headE :: tail := by rw [← hrest, h2]
    have hhead_val : pre = headE := (List.cons.inj hys_eq).1
    have htail_val : rest = tail := (List.cons.inj hys_eq).2
    rw [← hinit_eq, ← hlast_val, ← hhead_val, ← htail_val] at happ
    refine ⟨?_, mid ++ (post ++ pre) :: rest, by simpa using happ⟩
    intro ep hmem
    rw [happ] at hmem
    rcases List.mem_append.mp hmem with hleft | hright
    · rcases List.mem_cons.mp hleft with rfl | hm
      · exact Or.inl rfl
      · exact Or.inr (Or.inl hm)
    · rcases List.mem_cons.mp hright with rfl | ht
      · exact Or.inr (Or.inr (Or.inr rfl))
      · exact ihMem ep (by rw [hrest]; exact List.mem_cons_of_mem _ ht)

/-- **Main All-Iteration Loop WAR Soundness Theorem (`checkLoopWarRaceFree_sound`):**
    If a loop body `body` contains at least one `.barrier` and 2-iteration checking
    `checkLoopWarRaceFree numWarps body = true` succeeds, then the loop is formally
    cross-warp WAR-race-free for **EVERY** trip count `k : Nat` (`k = 0, 1, 2, ...`). -/
theorem checkLoopWarRaceFree_sound (numWarps : Nat) (body : List BarrierOp)
    (hbar : .barrier ∈ body)
    (hok : checkLoopWarRaceFree numWarps body = true) :
    ∀ k : Nat, TraceWarRaceFree numWarps (unrollLoop body k) := by
  have h2 : TraceWarRaceFree numWarps (unrollLoop body 2) :=
    (traceWarRaceFreeBool_iff numWarps (unrollLoop body 2)).mp hok
  rcases splitEpochs_has_barrier_split body hbar with ⟨pre, mid, post, hbody⟩
  -- Extract that `pre`, every `ep ∈ mid`, `post`, and `post ++ pre` all appear in `splitEpochs (unrollLoop body 2)`
  have hunroll2 : unrollLoop body 2 = body ++ body := by simp [unrollLoop]
  rw [hunroll2] at h2
  rcases splitEpochs_append_eq body body with ⟨init, lastE, headE, tail, h1, h2eq, happ⟩
  have hbody_eq : (pre :: mid) ++ [post] = init ++ [lastE] := by simpa [← hbody] using h1
  have hinit_eq : pre :: mid = init := List.append_inj_left' hbody_eq rfl
  have hlast_val : post = lastE := by simpa using List.append_inj_right' hbody_eq rfl
  have hys_eq : pre :: (mid ++ [post]) = headE :: tail := by rw [← hbody, h2eq]
  have hhead_val : pre = headE := (List.cons.inj hys_eq).1
  have htail_val : mid ++ [post] = tail := (List.cons.inj hys_eq).2
  rw [← hinit_eq, ← hlast_val, ← hhead_val, ← htail_val] at happ
  have hpre_safe : EpochWarRaceFree numWarps pre :=
    h2 pre (by rw [happ]; simp)
  have hmid_safe : ∀ m ∈ mid, EpochWarRaceFree numWarps m := fun m hm =>
    h2 m (by rw [happ]; simp [hm])
  have hpost_safe : EpochWarRaceFree numWarps post :=
    h2 post (by rw [happ]; simp)
  have hwrap_safe : EpochWarRaceFree numWarps (post ++ pre) :=
    h2 (post ++ pre) (by rw [happ]; simp)
  intro k
  cases k with
  | zero =>
    intro ep hmem
    simp [unrollLoop, splitEpochs] at hmem
    subst hmem
    intro r hr; cases hr
  | succ k' =>
    intro ep hmem
    rcases (splitEpochs_unroll_succ_mem body pre mid post hbody k').1 ep hmem with
      rfl | hm | rfl | rfl
    · exact hpre_safe
    · exact hmid_safe ep hm
    · exact hpost_safe
    · exact hwrap_safe

/-- **Counterexample Soundness Theorem (`checkLoopWarRaceFree_false_implies_race`):**
    Whenever `checkLoopWarRaceFree numWarps body = false`, 2 iterations of the loop
    provably exhibit a cross-warp SMEM WAR data race. -/
theorem checkLoopWarRaceFree_false_implies_race (numWarps : Nat) (body : List BarrierOp)
    (hfail : checkLoopWarRaceFree numWarps body = false) :
    ¬ TraceWarRaceFree numWarps (unrollLoop body 2) := by
  intro hsafe
  have ht := (traceWarRaceFreeBool_iff numWarps (unrollLoop body 2)).mpr hsafe
  unfold checkLoopWarRaceFree at hfail
  rw [ht] at hfail
  cases hfail

/-- **Tail-Barrier Fix Theorem (`loop_tail_barrier_sound`):**
    Appending a CTA-wide `.barrier` at the end of any intra-iteration-safe loop body
    `body` eliminates all loop-carried cross-warp WAR races for EVERY trip count `k : Nat`. -/
theorem loop_tail_barrier_sound (numWarps : Nat) (body : List BarrierOp)
    (hbody : TraceWarRaceFree numWarps body) :
    ∀ k : Nat, TraceWarRaceFree numWarps (unrollLoop (body ++ [.barrier]) k) := by
  have hbar : .barrier ∈ body ++ [.barrier] := by simp
  refine checkLoopWarRaceFree_sound numWarps (body ++ [.barrier]) hbar ?_
  unfold checkLoopWarRaceFree
  rw [traceWarRaceFreeBool_iff]
  have h1safe : TraceWarRaceFree numWarps (body ++ [.barrier]) := by
    rcases splitEpochs_append_eq body [.barrier] with ⟨init, lastE, headE, tail, h1, h2, happ⟩
    have h2' : headE = [] ∧ tail = [[]] := by
      have : [[], []] = headE :: tail := by simpa [splitEpochs] using h2
      exact ⟨(List.cons.inj this).1.symm, (List.cons.inj this).2.symm⟩
    rcases h2' with ⟨rfl, rfl⟩
    intro ep hmem
    rw [happ] at hmem
    rcases List.mem_append.mp hmem with hi | ht
    · exact hbody ep (by rw [h1]; exact List.mem_append_left _ hi)
    · rcases List.mem_cons.mp ht with rfl | ht2
      · simpa using hbody lastE (by rw [h1]; simp)
      · rcases List.mem_singleton.mp ht2 with rfl
        intro r hr; cases hr
  -- Now unroll 2 iterations: `(body ++ [.barrier]) ++ (body ++ [.barrier])`
  have h2eq : unrollLoop (body ++ [.barrier]) 2 = (body ++ [.barrier]) ++ (body ++ [.barrier]) := by
    simp [unrollLoop]
  rw [h2eq]
  rcases splitEpochs_append_eq body [.barrier] with ⟨init, lastE, headE, tail, h1, h2, happ1⟩
  have h2' : headE = [] ∧ tail = [[]] := by
    have : [[], []] = headE :: tail := by simpa [splitEpochs] using h2
    exact ⟨(List.cons.inj this).1.symm, (List.cons.inj this).2.symm⟩
  rcases h2' with ⟨rfl, rfl⟩
  have hlast_empty : splitEpochs (body ++ [.barrier]) = (init ++ [lastE]) ++ [[]] := by
    simpa [List.append_assoc] using happ1
  rcases splitEpochs_append_eq (body ++ [.barrier]) (body ++ [.barrier]) with
    ⟨init2, lastE2, headE2, tail2, hA, hB, happ2⟩
  have hA_eq : (init ++ [lastE]) ++ [[]] = init2 ++ [lastE2] := by rw [← hlast_empty, hA]
  have hlast2 : lastE2 = [] := by simpa using List.append_inj_right' hA_eq rfl
  have hinit2 : init ++ [lastE] = init2 := List.append_inj_left' hA_eq rfl
  subst hlast2
  intro ep hmem
  rw [happ2] at hmem
  rcases List.mem_append.mp hmem with hL | hR
  · exact h1safe ep (by rw [hA]; exact List.mem_append_left _ hL)
  · rcases List.mem_cons.mp hR with hEq | hT
    · simp only [List.nil_append] at hEq
      subst hEq
      exact h1safe ep (by rw [hB]; simp)
    · exact h1safe ep (by rw [hB]; exact List.mem_cons_of_mem _ hT)

/-- **Concrete Witness (`huggingface/candle` `moe_wmma_gguf.cu` `k_base` loop):**
    Co-op write `A_sh` `[0, 2048)` -> `bar.sync` -> dequant write `B_sh` `[2048, 4096)`
    -> `bar.sync` -> `wmma.load` read `A_sh` `[0, 2048)` with NO trailing `bar.sync`
    provably has a cross-warp WAR data race in 2 iterations! -/
theorem candle_moe_wmma_loop_war_race :
    ¬ TraceWarRaceFree 4 (unrollLoop
        [.ctaWriteRange 0 2048, .barrier, .ctaWriteRange 2048 4096, .barrier, .readRange 0 0 2048] 2) :=
  checkLoopWarRaceFree_false_implies_race 4 _ (by decide)

/-- **Concrete Verified Fix (`huggingface/candle` `moe_wmma_gguf.cu`):**
    Appending `.barrier` (`__syncthreads()`) at the end of the `k_base` loop proves
    cross-warp WAR-race freedom for ALL trip counts `k : Nat`! -/
theorem candle_moe_wmma_loop_fixed_safe :
    ∀ k : Nat, TraceWarRaceFree 4 (unrollLoop
        [.ctaWriteRange 0 2048, .barrier, .ctaWriteRange 2048 4096, .barrier, .readRange 0 0 2048, .barrier] k) :=
  checkLoopWarRaceFree_sound 4 _ (by simp) (by decide)

/-- Structured loop-carried cross-warp/wavefront SMEM/LDS WAR race finding backed by a
    concrete `BarrierOp` witness (shared across NVPTX and AMDGPU auditors). -/
structure LoopWarFinding where
  hdrPc      : Nat
  readPc     : Nat
  writePc    : Nat
  baseSym    : String
  readLoc    : String
  writeLoc   : String
  readOp     : String
  writeOp    : String
  overlapLo  : Nat
  overlapHi  : Nat
  witnessOps : List BarrierOp
  deriving Repr

end TileCert.Isa
