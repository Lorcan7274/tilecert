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

end TileCert.Isa
