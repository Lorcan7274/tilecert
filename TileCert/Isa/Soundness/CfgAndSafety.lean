/-
  TileCert.Isa.Soundness.CfgAndSafety
  ===================================
  Abstract domain partial orders, verified multi-block CFG witness checkers
  (`checkPtxCfgBcf_sound`, `checkAmdCfgBcf_sound`, `ptx_cfg_cert_theorem`,
  `amd_cfg_cert_theorem`), and lifted SMEM/LDS bounds safety & intra-warp
  write-race freedom (`checkPtxAstSafe`, `checkAmdAstSafe`).
-/

import TileCert.Isa.Soundness.CertAst

namespace TileCert.Isa

open TileCert.Hardware

/-! ### 8. Abstract Domain Partial Orders & Verified Multi-Block CFG Witness Checkers -/

/-! #### 8A. Partial Orders (`AbsLaneVal.Leq`, Predicate & `EXEC` Mask Refinement) -/

/-- Semantic partial order on `AbsLaneVal n`: `a.Leq b` means `b` soundly over-approximates `a`. -/
def AbsLaneVal.Leq {n : Nat} : AbsLaneVal n → AbsLaneVal n → Prop
  | _,               .top           => True
  | .exact v1,       .exact v2      => ∀ l : Fin n, v1 l = v2 l
  | .shifted v1,     .shifted v2    => ∀ l : Fin n, v1 l = v2 l
  | .aligned k1 v1,  .aligned k2 v2 => k2 ≤ k1 ∧ ∀ l : Fin n, v1 l = v2 l
  | .exact v1,       .aligned k2 v2 => k2 ≤ 32 ∧ ∀ l : Fin n, v1 l = v2 l
  | .exact v1,       .uniform       => isConstLaneVec v1 = true
  | .shifted v1,     .uniform       => isConstLaneVec v1 = true
  | .aligned _ v1,   .uniform       => isConstLaneVec v1 = true
  | .uniform,        .aligned k2 v2 => k2 = 0 ∧ isConstLaneVec v2 = true
  | .uniform,        .uniform       => True
  | _,               _              => False

/-- Executable partial-order check on `AbsLaneVal n`. -/
def AbsLaneVal.leq {n : Nat} : AbsLaneVal n → AbsLaneVal n → Bool
  | _,               .top           => true
  | .exact v1,       .exact v2      => (List.finRange n).all fun l => v1 l == v2 l
  | .shifted v1,     .shifted v2    => (List.finRange n).all fun l => v1 l == v2 l
  | .aligned k1 v1,  .aligned k2 v2 => decide (k2 ≤ k1) && (List.finRange n).all fun l => v1 l == v2 l
  | .exact v1,       .aligned k2 v2 => decide (k2 ≤ 32) && (List.finRange n).all fun l => v1 l == v2 l
  | .exact v1,       .uniform       => isConstLaneVec v1
  | .shifted v1,     .uniform       => isConstLaneVec v1
  | .aligned _ v1,   .uniform       => isConstLaneVec v1
  | .uniform,        .aligned k2 v2 => decide (k2 = 0) && isConstLaneVec v2
  | .uniform,        .uniform       => true
  | _,               _              => false

theorem AbsLaneVal.leq_eq_true_iff {n : Nat} (a b : AbsLaneVal n) :
    a.leq b = true ↔ a.Leq b := by
  cases a <;> cases b <;>
    simp [AbsLaneVal.leq, AbsLaneVal.Leq, List.all_eq_true, List.mem_finRange]

theorem AbsLaneVal.Leq_sound {n : Nat} (a b : AbsLaneVal n) (base : UInt32)
    (d : Option (Fin n → UInt32)) (hle : a.Leq b) (hc : a.Concretizes base d) :
    b.Concretizes base d := by
  cases a <;> cases b <;> cases d
  all_goals try exact False.elim hle
  all_goals try exact False.elim hc
  all_goals try trivial
  · intro l; rw [hc l, hle l]
  · refine ⟨hle.1, 0, by simp, fun l => ?_⟩
    rw [hc l, hle.2 l, UInt32.add_zero]
  · rcases isConstLaneVec_sound _ hle with ⟨u, hu⟩
    exact ⟨u, fun l => by rw [hc l, hu l]⟩
  · intro l; rw [hc l, hle l]
  · rcases isConstLaneVec_sound _ hle with ⟨u, hu⟩
    exact ⟨u + base, fun l => by rw [hc l, hu l]⟩
  · rcases hc with ⟨hk1, u, huAl, hu⟩
    refine ⟨Nat.le_trans hle.1 hk1, u, mod_pow2_of_ge hle.1 huAl, fun l => ?_⟩
    rw [hu l, hle.2 l]
  · rcases hc with ⟨_, u, _, hu⟩
    rcases isConstLaneVec_sound _ hle with ⟨c, hc'⟩
    exact ⟨c + u, fun l => by rw [hu l, hc' l]⟩
  · rcases hc with ⟨u, hu⟩
    rcases hle with ⟨rfl, hconst⟩
    rcases isConstLaneVec_sound _ hconst with ⟨c, hc'⟩
    refine ⟨by decide, u - c, Nat.mod_one _, fun l => ?_⟩
    rw [hu l, hc' l]
    apply UInt32.toNat.inj
    have h1 := c.toNat_lt; have h2 := u.toNat_lt
    simp only [UInt32.toNat_add, UInt32.toNat_sub]; omega

theorem AbsLaneVal.leq_sound {n : Nat} (a b : AbsLaneVal n) (base : UInt32)
    (d : Option (Fin n → UInt32)) (hle : a.leq b = true) (hc : a.Concretizes base d) :
    b.Concretizes base d :=
  AbsLaneVal.Leq_sound a b base d ((AbsLaneVal.leq_eq_true_iff a b).mp hle) hc

/-- Partial order on abstract NVPTX predicate masks (`none` = unknown/top). -/
def AbsPredLeq : Option Nat → Option Nat → Prop
  | _,       none    => True
  | some m1, some m2 => m1 = m2
  | none,    some _  => False

/-- Executable predicate mask compatibility check (`absPredLeq`). -/
def absPredLeq : Option Nat → Option Nat → Bool
  | _,       none    => true
  | some m1, some m2 => m1 == m2
  | none,    some _  => false

theorem absPredLeq_eq_true_iff (a b : Option Nat) :
    absPredLeq a b = true ↔ AbsPredLeq a b := by
  cases a <;> cases b <;> simp [absPredLeq, AbsPredLeq]

theorem AbsPredLeq_sound (a b d : Option Nat) (hle : AbsPredLeq a b)
    (hc : AbsPredConcretizes a d) : AbsPredConcretizes b d := by
  cases a <;> cases b <;> cases d
  all_goals try exact False.elim hle
  all_goals try exact False.elim hc
  all_goals try trivial
  exact hc.trans hle

theorem absPredLeq_sound (a b d : Option Nat) (hle : absPredLeq a b = true)
    (hc : AbsPredConcretizes a d) : AbsPredConcretizes b d :=
  AbsPredLeq_sound a b d ((absPredLeq_eq_true_iff a b).mp hle) hc

/-- Partial order on tracked full AMDGPU `EXEC`/SGPR mask state (`none` = unknown/top). -/
def AbsAmdMaskLeq : Option AbsAmdMaskState → Option AbsAmdMaskState → Prop
  | _,       none    => True
  | some m1, some m2 =>
      m1.execMask = m2.execMask ∧ m1.savedExec = m2.savedExec ∧ m1.sgprMasks = m2.sgprMasks
  | none,    some _  => False

def absAmdMaskLeq : Option AbsAmdMaskState → Option AbsAmdMaskState → Bool
  | _,       none    => true
  | some m1, some m2 =>
      (m1.execMask == m2.execMask) && (m1.savedExec == m2.savedExec) && (m1.sgprMasks == m2.sgprMasks)
  | none,    some _  => false

theorem absAmdMaskLeq_eq_true_iff (a b : Option AbsAmdMaskState) :
    absAmdMaskLeq a b = true ↔ AbsAmdMaskLeq a b := by
  cases a <;> cases b <;>
    simp [absAmdMaskLeq, AbsAmdMaskLeq, Bool.and_eq_true, and_assoc]

theorem AbsAmdMaskLeq_sound (a b : Option AbsAmdMaskState) (dyn : AmdWaveState)
    (hle : AbsAmdMaskLeq a b) (hc : AbsAmdMaskConcretizes a dyn) :
    AbsAmdMaskConcretizes b dyn := by
  cases a <;> cases b
  all_goals try exact False.elim hle
  all_goals try trivial
  exact ⟨hc.1.trans hle.1, hc.2.1.trans hle.2.1, hc.2.2.trans hle.2.2⟩

theorem absAmdMaskLeq_sound (a b : Option AbsAmdMaskState) (dyn : AmdWaveState)
    (hle : absAmdMaskLeq a b = true) (hc : AbsAmdMaskConcretizes a dyn) :
    AbsAmdMaskConcretizes b dyn :=
  AbsAmdMaskLeq_sound a b dyn ((absAmdMaskLeq_eq_true_iff a b).mp hle) hc

/-- O(1) bitwise 64-lane `EXEC` subset check (`m1 ⊆ m2` on lanes `0..63`). -/
def maskSub64 (m1 m2 : Nat) : Bool :=
  ((m1 &&& fullWaveMask64) &&& (m2 &&& fullWaveMask64)) == (m1 &&& fullWaveMask64)

theorem maskSub64_sound {m1 m2 : Nat} (h : maskSub64 m1 m2 = true) :
    ∀ l : Fin 64, laneActive64 m1 l = true → laneActive64 m2 l = true := by
  intro l hl
  have heq : (m1 &&& fullWaveMask64) &&& (m2 &&& fullWaveMask64) = m1 &&& fullWaveMask64 :=
    beq_iff_eq.mp h
  have htb := congrArg (fun x => x.testBit l.val) heq
  rw [Nat.testBit_and] at htb
  have h1 : (m1 &&& fullWaveMask64).testBit l.val = true := by
    simpa [laneActive64] using (laneActive64_and_full m1 l).trans hl
  rw [h1, Bool.true_and] at htb
  have h2 : laneActive64 (m2 &&& fullWaveMask64) l = true := htb
  rwa [laneActive64_and_full] at h2

def amdExecMaskLeq : Option Nat → Option Nat → Bool
  | _, none    => true
  | a, some m2 => maskSub64 (a.getD fullWaveMask64) m2

def AmdExecMaskConcretizes (a : Option Nat) (dynMask : Nat) : Prop :=
  match a with
  | some m => ∀ l : Fin 64, laneActive64 dynMask l = true → laneActive64 m l = true
  | none   => True

theorem amdExecMaskLeq_sound (a b : Option Nat) (dynMask : Nat)
    (hle : amdExecMaskLeq a b = true)
    (hc : AmdExecMaskConcretizes a dynMask) :
    AmdExecMaskConcretizes b dynMask := by
  cases b with
  | none => trivial
  | some m2 =>
      intro l hl
      cases a with
      | none =>
          exact maskSub64_sound hle l (laneActive64_full l)
      | some m1 =>
          exact maskSub64_sound hle l (hc l hl)

/-! #### 8B. List Indexing & Finite-Support Witness Helpers -/

private def listAllIdxAux {α : Type} (f : Nat → α → Bool) : Nat → List α → Bool
  | _, []      => true
  | i, x :: xs => f i x && listAllIdxAux f (i + 1) xs

private theorem listAllIdxAux_eq_true_iff {α : Type} (f : Nat → α → Bool)
    (k : Nat) (xs : List α) :
    listAllIdxAux f k xs = true ↔
      ∀ (j : Nat) (x : α), xs[j]? = some x → f (k + j) x = true := by
  induction xs generalizing k with
  | nil => simp [listAllIdxAux]
  | cons x xs ih =>
      simp only [listAllIdxAux, Bool.and_eq_true, ih (k + 1)]
      constructor
      · intro ⟨h0, hrest⟩ j y hj
        cases j with
        | zero =>
            simp only [List.getElem?_cons_zero, Option.some.injEq] at hj
            subst hj; simpa using h0
        | succ j' =>
            simp only [List.getElem?_cons_succ] at hj
            have h := hrest j' y hj
            rwa [show k + 1 + j' = k + (j' + 1) by omega] at h
      · intro hall
        refine ⟨by simpa using hall 0 x (by simp), fun j' y hj => ?_⟩
        have h := hall (j' + 1) y (by simpa using hj)
        rwa [show k + (j' + 1) = k + 1 + j' by omega] at h

private def assocLookup {κ α : Type} [BEq κ] : List (κ × α) → κ → Option α
  | [],            _ => none
  | (k, v) :: rest, q => if q == k then some v else assocLookup rest q

private theorem assocLookup_mem {κ α : Type} [BEq κ] [LawfulBEq κ]
    (xs : List (κ × α)) (q : κ) (v : α) (h : assocLookup xs q = some v) :
    (q, v) ∈ xs := by
  induction xs with
  | nil => cases h
  | cons hd tl ih =>
      rcases hd with ⟨k, w⟩
      unfold assocLookup at h
      by_cases hqk : (q == k) = true
      · simp only [hqk, ite_true, Option.some.injEq] at h
        have hqeq : q = k := beq_iff_eq.mp hqk
        subst hqeq; subst h
        exact List.Mem.head tl
      · simp only [hqk, Bool.false_eq_true, ite_false] at h
        exact List.Mem.tail (k, w) (ih h)

/-! #### 8C. Verified Multi-Block CFG Witness Checker for NVPTX (`PtxInstr`) -/

/-- Semantic partial order on `AbsPtxState`. -/
def AbsPtxState.Leq (a b : AbsPtxState) : Prop :=
  (∀ r : String, (a.regs r).Leq (b.regs r)) ∧
  (∀ p : String, AbsPredLeq (a.preds p) (b.preds p))

theorem AbsPtxState.Leq_sound (a b : AbsPtxState) (base : UInt32) (dyn : PtxWarpState)
    (hle : a.Leq b) (hc : a.Concretizes base dyn) : b.Concretizes base dyn :=
  ⟨fun r => AbsLaneVal.Leq_sound _ _ base _ (hle.1 r) (hc.1 r),
   fun p => AbsPredLeq_sound _ _ _ (hle.2 p) (hc.2 p)⟩

/-- Finite-support NVPTX block invariant witness (every omitted register defaults to `.top`,
    every omitted predicate defaults to `none`). -/
structure PtxWitnessState where
  alignBits : Nat := 7
  regs      : List (String × AbsLaneVal 32) := []
  preds     : List (String × Nat) := []

def PtxWitnessState.toAbsState (w : PtxWitnessState) : AbsPtxState := {
  alignBits := w.alignBits
  regs      := fun r => (assocLookup w.regs r).getD .top
  preds     := fun p => assocLookup w.preds p
}

/-- Executable refinement check `a ≤ w`: verifies `a` refines every constrained register and
    predicate in the finite-support witness `w`. -/
def AbsPtxState.leq (a : AbsPtxState) (w : PtxWitnessState) : Bool :=
  w.regs.all (fun kv => (a.regs kv.1).leq kv.2) &&
  w.preds.all (fun kv => absPredLeq (a.preds kv.1) (some kv.2))

theorem AbsPtxState.leq_implies_Leq (a : AbsPtxState) (w : PtxWitnessState)
    (hle : a.leq w = true) : a.Leq w.toAbsState := by
  unfold AbsPtxState.leq at hle
  rw [Bool.and_eq_true, List.all_eq_true, List.all_eq_true] at hle
  refine ⟨fun r => ?_, fun p => ?_⟩
  · dsimp only [PtxWitnessState.toAbsState]
    cases hlk : assocLookup w.regs r with
    | none => simp [AbsLaneVal.Leq]
    | some v =>
        simp only [Option.getD_some]
        exact (AbsLaneVal.leq_eq_true_iff _ _).mp (hle.1 (r, v) (assocLookup_mem w.regs r v hlk))
  · dsimp only [PtxWitnessState.toAbsState]
    cases hlk : assocLookup w.preds p with
    | none => trivial
    | some m =>
        exact (absPredLeq_eq_true_iff _ _).mp (hle.2 (p, m) (assocLookup_mem w.preds p m hlk))

theorem AbsPtxState.leq_sound (a : AbsPtxState) (w : PtxWitnessState)
    (base : UInt32) (dyn : PtxWarpState)
    (hle : a.leq w = true) (hc : a.Concretizes base dyn) :
    w.toAbsState.Concretizes base dyn :=
  AbsPtxState.Leq_sound a w.toAbsState base dyn (AbsPtxState.leq_implies_Leq a w hle) hc

/-- Basic block in a multi-block NVPTX CFG (supports arbitrary diamonds, merges, and loops). -/
structure PtxCfgBlock where
  instrs : List PtxInstr
  succs  : List Nat

/-- Exact concrete execution of a basic block's instruction list. -/
def runPtxBlock (st : PtxWarpState) (instrs : List PtxInstr) : PtxWarpState :=
  instrs.foldl stepPtxInstr st

/-- Abstract execution of a basic block's instruction list. -/
def runAbsPtxBlock (st : AbsPtxState) (instrs : List PtxInstr) : AbsPtxState :=
  instrs.foldl stepAbsPtxInstr st

theorem runAbsPtxBlock_sound (abs : AbsPtxState) (dyn : PtxWarpState)
    (base : UInt32) (instrs : List PtxInstr)
    (hbits : abs.alignBits ≤ 32)
    (halign : base.toNat % 2 ^ abs.alignBits = 0)
    (hrel : abs.Concretizes base dyn) :
    (runAbsPtxBlock abs instrs).Concretizes base (runPtxBlock dyn instrs) := by
  induction instrs generalizing abs dyn with
  | nil => exact hrel
  | cons ins rest ih =>
      unfold runAbsPtxBlock runPtxBlock at ih ⊢
      simp only [List.foldl_cons]
      have hbits' : (stepAbsPtxInstr abs ins).alignBits = abs.alignBits :=
        stepAbsPtxInstr_alignBits abs ins
      exact ih (stepAbsPtxInstr abs ins) (stepPtxInstr dyn ins)
        (by rw [hbits']; exact hbits) (by rw [hbits']; exact halign)
        (stepAbsPtxInstr_sound abs dyn base ins hbits halign hrel)

/-- Dynamic multi-block CFG reachability indexed by step count `n : Nat` (handles arbitrary
    branches, diamonds, and loops). -/
inductive PtxCfgReachable (cfg : List PtxCfgBlock) (initDyn : PtxWarpState) :
    Nat → Nat → PtxWarpState → Prop where
  | entry : PtxCfgReachable cfg initDyn 0 0 initDyn
  | step {n pc pc' : Nat} {dyn : PtxWarpState} {blk : PtxCfgBlock} :
      PtxCfgReachable cfg initDyn n pc dyn →
      cfg[pc]? = some blk →
      pc' ∈ blk.succs →
      PtxCfgReachable cfg initDyn (n + 1) pc' (runPtxBlock dyn blk.instrs)

/-- Executable multi-block NVPTX CFG witness checker:
    1. Entry witness `witnesses[0]` covers `init`,
    2. Every block `i` passes `checkPtxAstBcf` starting from `witnesses[i]`,
    3. Every CFG edge `i → j ∈ cfg[i].succs` satisfies `post(witnesses[i]) ≤ witnesses[j]`. -/
def checkPtxCfgBcf (init : AbsPtxState) (cfg : List PtxCfgBlock)
    (witnesses : List PtxWitnessState) : Bool :=
  decide (7 ≤ init.alignBits ∧ init.alignBits ≤ 31) &&
  decide (cfg.length > 0) &&
  (witnesses.length == cfg.length) &&
  (match witnesses[0]? with
   | some w0 => init.leq w0
   | none    => false) &&
  listAllIdxAux (fun i blk =>
    match witnesses[i]? with
    | none => false
    | some wi =>
        (wi.alignBits == init.alignBits) &&
        checkPtxAstBcf wi.toAbsState blk.instrs &&
        let post := runAbsPtxBlock wi.toAbsState blk.instrs
        blk.succs.all fun j =>
          match witnesses[j]? with
          | some wj => post.leq wj
          | none    => false
  ) 0 cfg

/-- **Multi-Block CFG Soundness Theorem (NVPTX, `checkPtxCfgBcf_sound`):**
    By induction on dynamic execution step count `n : Nat`, EVERY reachable block `pc` along ANY
    dynamic execution path (arbitrary diamonds and loops) has its concrete state concretized by
    `witnesses[pc]`, and EVERY SMEM access executed in that block is provably
    `MaskedBankConflictFree`. -/
theorem checkPtxCfgBcf_sound (init : AbsPtxState) (cfg : List PtxCfgBlock)
    (witnesses : List PtxWitnessState)
    (hchk : checkPtxCfgBcf init cfg witnesses = true) :
    ∀ (base : UInt32), base.toNat % 2 ^ init.alignBits = 0 → base.toNat < 2 ^ 31 →
    ∀ (initDyn : PtxWarpState), init.Concretizes base initDyn →
    ∀ (n pc : Nat) (dyn : PtxWarpState),
      PtxCfgReachable cfg initDyn n pc dyn →
      (∃ w, witnesses[pc]? = some w ∧ w.toAbsState.Concretizes base dyn) ∧
      (∀ blk, cfg[pc]? = some blk → AllPtxSitesBcf dyn blk.instrs) := by
  unfold checkPtxCfgBcf at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨hlo, hhi⟩, hpos⟩, hlen⟩, hentry⟩, hblks⟩
  have hblks' := (listAllIdxAux_eq_true_iff _ 0 cfg).mp hblks
  intro base halign hbase initDyn hinit
  have hinv : ∀ (n pc : Nat) (dyn : PtxWarpState),
      PtxCfgReachable cfg initDyn n pc dyn →
      ∃ w, witnesses[pc]? = some w ∧ w.alignBits = init.alignBits ∧ w.toAbsState.Concretizes base dyn := by
    intro n pc dyn hreach
    induction hreach with
    | entry =>
        have h0lt : 0 < witnesses.length := by omega
        obtain ⟨w0, hw0⟩ : ∃ w0, witnesses[0]? = some w0 :=
          ⟨witnesses[0], List.getElem?_eq_getElem h0lt⟩
        rw [hw0] at hentry
        obtain ⟨b0, hb0⟩ : ∃ b0, cfg[0]? = some b0 :=
          ⟨cfg[0], List.getElem?_eq_getElem hpos⟩
        have hb0chk := hblks' 0 b0 hb0
        simp only [Nat.zero_add, hw0, Bool.and_eq_true, beq_iff_eq] at hb0chk
        exact ⟨w0, hw0, hb0chk.1.1, AbsPtxState.leq_sound init w0 base initDyn hentry hinit⟩
    | @step n' pc0 pc1 dyn0 blk _ hblk hsucc ih =>
        rcases ih with ⟨wi, hwi, hwiAlign, hwiConc⟩
        have hbi := hblks' pc0 blk hblk
        simp only [Nat.zero_add, hwi, Bool.and_eq_true, beq_iff_eq] at hbi
        have hpostConc : (runAbsPtxBlock wi.toAbsState blk.instrs).Concretizes base
            (runPtxBlock dyn0 blk.instrs) := by
          apply runAbsPtxBlock_sound wi.toAbsState dyn0 base blk.instrs
          · dsimp [PtxWitnessState.toAbsState]; omega
          · dsimp [PtxWitnessState.toAbsState]; rw [hwiAlign]; exact halign
          · exact hwiConc
        have hedge := (List.all_eq_true.mp hbi.2) pc1 hsucc
        cases hwj : witnesses[pc1]? with
        | none => rw [hwj] at hedge; cases hedge
        | some wj =>
            rw [hwj] at hedge
            have hpc1Lt : pc1 < cfg.length := by
              have hltW : pc1 < witnesses.length := (List.getElem?_eq_some_iff.mp hwj).1
              omega
            obtain ⟨blk1, hblk1⟩ : ∃ blk1, cfg[pc1]? = some blk1 :=
              ⟨cfg[pc1], List.getElem?_eq_getElem hpc1Lt⟩
            have hb1 := hblks' pc1 blk1 hblk1
            simp only [Nat.zero_add, hwj, Bool.and_eq_true, beq_iff_eq] at hb1
            exact ⟨wj, rfl, hb1.1.1, AbsPtxState.leq_sound _ wj base _ hedge hpostConc⟩
  intro n pc dyn hreach
  rcases hinv n pc dyn hreach with ⟨w, hw, hwAlign, hwConc⟩
  refine ⟨⟨w, hw, hwConc⟩, fun blk hblk => ?_⟩
  have hbi := hblks' pc blk hblk
  simp only [Nat.zero_add, hw, Bool.and_eq_true, beq_iff_eq] at hbi
  exact checkPtxAstBcf_sound w.toAbsState blk.instrs
    (by dsimp [PtxWitnessState.toAbsState]; omega)
    (by dsimp [PtxWitnessState.toAbsState]; omega)
    hbi.1.2 base (by dsimp [PtxWitnessState.toAbsState]; rw [hwAlign]; exact halign) hbase dyn hwConc

/-! #### 8D. Verified Multi-Block CFG Witness Checker for AMDGPU CDNA3 & CDNA4 (`AmdInstr`) -/

/-- Semantic partial order on `AbsAmdState`. -/
def AbsAmdState.Leq (a b : AbsAmdState) : Prop :=
  (∀ i : Nat, (a.vregs i).Leq (b.vregs i)) ∧
  (∀ i : Nat, (a.sregs i).Leq (b.sregs i)) ∧
  AbsAmdMaskLeq a.masks b.masks

theorem AbsAmdState.Leq_sound (a b : AbsAmdState) (base : UInt32) (dyn : AmdWaveState)
    (hle : a.Leq b) (hc : a.Concretizes base dyn) : b.Concretizes base dyn :=
  ⟨fun i => AbsLaneVal.Leq_sound _ _ base _ (hle.1 i) (hc.1 i),
   fun i => AbsLaneVal.Leq_sound _ _ base _ (hle.2.1 i) (hc.2.1 i),
   AbsAmdMaskLeq_sound _ _ dyn hle.2.2 hc.2.2⟩

/-- Finite-support AMDGPU block invariant witness (omitted VGPRs/SGPRs default to `.top`,
    `masks = none` defaults to full 64-lane `EXEC`). -/
structure AmdWitnessState where
  alignBits : Nat := 8
  vregs     : List (Nat × AbsLaneVal 64) := []
  sregs     : List (Nat × AbsLaneVal 64) := []
  masks     : Option AbsAmdMaskState := none

def AmdWitnessState.toAbsState (w : AmdWitnessState) : AbsAmdState := {
  alignBits := w.alignBits
  vregs     := fun i => (assocLookup w.vregs i).getD .top
  sregs     := fun i => (assocLookup w.sregs i).getD .top
  masks     := w.masks
}

def AbsAmdState.leq (a : AbsAmdState) (w : AmdWitnessState) : Bool :=
  w.vregs.all (fun kv => (a.vregs kv.1).leq kv.2) &&
  w.sregs.all (fun kv => (a.sregs kv.1).leq kv.2) &&
  absAmdMaskLeq a.masks w.masks

theorem AbsAmdState.leq_implies_Leq (a : AbsAmdState) (w : AmdWitnessState)
    (hle : a.leq w = true) : a.Leq w.toAbsState := by
  unfold AbsAmdState.leq at hle
  rw [Bool.and_eq_true, Bool.and_eq_true, List.all_eq_true, List.all_eq_true] at hle
  refine ⟨fun i => ?_, fun i => ?_, (absAmdMaskLeq_eq_true_iff _ _).mp hle.2⟩
  · dsimp only [AmdWitnessState.toAbsState]
    cases hlk : assocLookup w.vregs i with
    | none => simp [AbsLaneVal.Leq]
    | some v =>
        simp only [Option.getD_some]
        exact (AbsLaneVal.leq_eq_true_iff _ _).mp (hle.1.1 (i, v) (assocLookup_mem w.vregs i v hlk))
  · dsimp only [AmdWitnessState.toAbsState]
    cases hlk : assocLookup w.sregs i with
    | none => simp [AbsLaneVal.Leq]
    | some v =>
        simp only [Option.getD_some]
        exact (AbsLaneVal.leq_eq_true_iff _ _).mp (hle.1.2 (i, v) (assocLookup_mem w.sregs i v hlk))

theorem AbsAmdState.leq_sound (a : AbsAmdState) (w : AmdWitnessState)
    (base : UInt32) (dyn : AmdWaveState)
    (hle : a.leq w = true) (hc : a.Concretizes base dyn) :
    w.toAbsState.Concretizes base dyn :=
  AbsAmdState.Leq_sound a w.toAbsState base dyn (AbsAmdState.leq_implies_Leq a w hle) hc

/-- Basic block in a multi-block AMDGPU CFG (CDNA3 / CDNA4). -/
structure AmdCfgBlock where
  instrs : List AmdInstr
  succs  : List Nat

def runAmdBlock (st : AmdWaveState) (instrs : List AmdInstr) : AmdWaveState :=
  instrs.foldl stepAmdInstr st

def runAbsAmdBlock (st : AbsAmdState) (instrs : List AmdInstr) : AbsAmdState :=
  instrs.foldl stepAbsAmdInstr st

theorem runAbsAmdBlock_sound (abs : AbsAmdState) (dyn : AmdWaveState)
    (base : UInt32) (instrs : List AmdInstr)
    (hbits : abs.alignBits ≤ 32)
    (halign : base.toNat % 2 ^ abs.alignBits = 0)
    (hrel : abs.Concretizes base dyn) :
    (runAbsAmdBlock abs instrs).Concretizes base (runAmdBlock dyn instrs) := by
  induction instrs generalizing abs dyn with
  | nil => exact hrel
  | cons ins rest ih =>
      unfold runAbsAmdBlock runAmdBlock at ih ⊢
      simp only [List.foldl_cons]
      have hbits' : (stepAbsAmdInstr abs ins).alignBits = abs.alignBits :=
        stepAbsAmdInstr_alignBits abs ins
      exact ih (stepAbsAmdInstr abs ins) (stepAmdInstr dyn ins)
        (by rw [hbits']; exact hbits) (by rw [hbits']; exact halign)
        (stepAbsAmdInstr_sound abs dyn base ins hbits halign hrel)

inductive AmdCfgReachable (cfg : List AmdCfgBlock) (initDyn : AmdWaveState) :
    Nat → Nat → AmdWaveState → Prop where
  | entry : AmdCfgReachable cfg initDyn 0 0 initDyn
  | step {n pc pc' : Nat} {dyn : AmdWaveState} {blk : AmdCfgBlock} :
      AmdCfgReachable cfg initDyn n pc dyn →
      cfg[pc]? = some blk →
      pc' ∈ blk.succs →
      AmdCfgReachable cfg initDyn (n + 1) pc' (runAmdBlock dyn blk.instrs)

def checkAmdCfgBcf (arch : AmdGpuArch) (init : AbsAmdState) (cfg : List AmdCfgBlock)
    (witnesses : List AmdWitnessState) : Bool :=
  decide (8 ≤ init.alignBits ∧ init.alignBits ≤ 31) &&
  decide (cfg.length > 0) &&
  (witnesses.length == cfg.length) &&
  (match witnesses[0]? with
   | some w0 => init.leq w0
   | none    => false) &&
  listAllIdxAux (fun i blk =>
    match witnesses[i]? with
    | none => false
    | some wi =>
        (wi.alignBits == init.alignBits) &&
        checkAmdAstBcf arch wi.toAbsState blk.instrs &&
        let post := runAbsAmdBlock wi.toAbsState blk.instrs
        blk.succs.all fun j =>
          match witnesses[j]? with
          | some wj => post.leq wj
          | none    => false
  ) 0 cfg

/-- **Multi-Block CFG Soundness Theorem (AMDGPU CDNA3 & CDNA4, `checkAmdCfgBcf_sound`):**
    By induction on dynamic step count `n : Nat`, EVERY reachable block `pc` along ANY path
    (including diamonds and loops) has its wavefront state concretized by `witnesses[pc]`, and
    EVERY `dsMem` instruction executed in that block is provably `MaskedAmdLdsConflictFree` /
    `MaskedAmdDualLdsConflictFree`. -/
theorem checkAmdCfgBcf_sound (arch : AmdGpuArch) (init : AbsAmdState) (cfg : List AmdCfgBlock)
    (witnesses : List AmdWitnessState)
    (hchk : checkAmdCfgBcf arch init cfg witnesses = true) :
    ∀ (base : UInt32), base.toNat % 2 ^ init.alignBits = 0 → base.toNat < 2 ^ 31 →
    ∀ (initDyn : AmdWaveState), init.Concretizes base initDyn →
    ∀ (n pc : Nat) (dyn : AmdWaveState),
      AmdCfgReachable cfg initDyn n pc dyn →
      (∃ w, witnesses[pc]? = some w ∧ w.toAbsState.Concretizes base dyn) ∧
      (∀ blk, cfg[pc]? = some blk → AllSlicedSitesBcf arch dyn blk.instrs) := by
  unfold checkAmdCfgBcf at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨hlo, hhi⟩, hpos⟩, hlen⟩, hentry⟩, hblks⟩
  have hblks' := (listAllIdxAux_eq_true_iff _ 0 cfg).mp hblks
  intro base halign hbase initDyn hinit
  have hinv : ∀ (n pc : Nat) (dyn : AmdWaveState),
      AmdCfgReachable cfg initDyn n pc dyn →
      ∃ w, witnesses[pc]? = some w ∧ w.alignBits = init.alignBits ∧ w.toAbsState.Concretizes base dyn := by
    intro n pc dyn hreach
    induction hreach with
    | entry =>
        have h0lt : 0 < witnesses.length := by omega
        obtain ⟨w0, hw0⟩ : ∃ w0, witnesses[0]? = some w0 :=
          ⟨witnesses[0], List.getElem?_eq_getElem h0lt⟩
        rw [hw0] at hentry
        obtain ⟨b0, hb0⟩ : ∃ b0, cfg[0]? = some b0 :=
          ⟨cfg[0], List.getElem?_eq_getElem hpos⟩
        have hb0chk := hblks' 0 b0 hb0
        simp only [Nat.zero_add, hw0, Bool.and_eq_true, beq_iff_eq] at hb0chk
        exact ⟨w0, hw0, hb0chk.1.1, AbsAmdState.leq_sound init w0 base initDyn hentry hinit⟩
    | @step n' pc0 pc1 dyn0 blk _ hblk hsucc ih =>
        rcases ih with ⟨wi, hwi, hwiAlign, hwiConc⟩
        have hbi := hblks' pc0 blk hblk
        simp only [Nat.zero_add, hwi, Bool.and_eq_true, beq_iff_eq] at hbi
        have hpostConc : (runAbsAmdBlock wi.toAbsState blk.instrs).Concretizes base
            (runAmdBlock dyn0 blk.instrs) := by
          apply runAbsAmdBlock_sound wi.toAbsState dyn0 base blk.instrs
          · dsimp [AmdWitnessState.toAbsState]; omega
          · dsimp [AmdWitnessState.toAbsState]; rw [hwiAlign]; exact halign
          · exact hwiConc
        have hedge := (List.all_eq_true.mp hbi.2) pc1 hsucc
        cases hwj : witnesses[pc1]? with
        | none => rw [hwj] at hedge; cases hedge
        | some wj =>
            rw [hwj] at hedge
            have hpc1Lt : pc1 < cfg.length := by
              have hltW : pc1 < witnesses.length := (List.getElem?_eq_some_iff.mp hwj).1
              omega
            obtain ⟨blk1, hblk1⟩ : ∃ blk1, cfg[pc1]? = some blk1 :=
              ⟨cfg[pc1], List.getElem?_eq_getElem hpc1Lt⟩
            have hb1 := hblks' pc1 blk1 hblk1
            simp only [Nat.zero_add, hwj, Bool.and_eq_true, beq_iff_eq] at hb1
            exact ⟨wj, rfl, hb1.1.1, AbsAmdState.leq_sound _ wj base _ hedge hpostConc⟩
  intro n pc dyn hreach
  rcases hinv n pc dyn hreach with ⟨w, hw, hwAlign, hwConc⟩
  refine ⟨⟨w, hw, hwConc⟩, fun blk hblk => ?_⟩
  have hbi := hblks' pc blk hblk
  simp only [Nat.zero_add, hw, Bool.and_eq_true, beq_iff_eq] at hbi
  exact checkAmdAstBcf_sound arch w.toAbsState blk.instrs
    (by dsimp [AmdWitnessState.toAbsState]; omega)
    (by dsimp [AmdWitnessState.toAbsState]; omega)
    hbi.1.2 base (by dsimp [AmdWitnessState.toAbsState]; rw [hwAlign]; exact halign) hbase dyn hwConc

/-! #### 8E. String-Free Certificate CFG Witness Checkers & Kernel-Checked Examples -/

/-- Finite-support string-free NVPTX CFG witness (`Nat` register/predicate IDs). -/
structure PtxCertWitnessState where
  alignBits : Nat := 7
  regs      : List (Nat × AbsLaneVal 32) := []
  preds     : List (Nat × Nat) := []

def PtxCertWitnessState.toAbsState (w : PtxCertWitnessState) : PtxCertAbsState := {
  alignBits := w.alignBits
  regs      := fun r => (assocLookup w.regs r).getD .top
  preds     := fun p => assocLookup w.preds p
}

def PtxCertAbsState.leq (a : PtxCertAbsState) (w : PtxCertWitnessState) : Bool :=
  w.regs.all (fun kv => (a.regs kv.1).leq kv.2) &&
  w.preds.all (fun kv => absPredLeq (a.preds kv.1) (some kv.2))

theorem PtxCertAbsState.leq_sound (nm : PtxNameMap) (a : PtxCertAbsState)
    (w : PtxCertWitnessState) (base : UInt32) (dyn : PtxWarpState)
    (hle : a.leq w = true) (hc : a.Concretizes nm base dyn) :
    w.toAbsState.Concretizes nm base dyn := by
  unfold PtxCertAbsState.leq at hle
  rw [Bool.and_eq_true, List.all_eq_true, List.all_eq_true] at hle
  refine ⟨fun r => ?_, fun p => ?_⟩
  · dsimp only [PtxCertWitnessState.toAbsState]
    cases hlk : assocLookup w.regs r with
    | none => trivial
    | some v =>
        simp only [Option.getD_some]
        exact AbsLaneVal.leq_sound _ _ base _
          (hle.1 (r, v) (assocLookup_mem w.regs r v hlk)) (hc.1 r)
  · dsimp only [PtxCertWitnessState.toAbsState]
    cases hlk : assocLookup w.preds p with
    | none => trivial
    | some m =>
        exact absPredLeq_sound _ _ _
          (hle.2 (p, m) (assocLookup_mem w.preds p m hlk)) (hc.2 p)

structure PtxCertCfgBlock where
  instrs : List PtxCertInstr
  succs  : List Nat

def PtxCertCfgBlock.toPtxCfgBlock (nm : PtxNameMap) (b : PtxCertCfgBlock) : PtxCfgBlock :=
  { instrs := b.instrs.map (PtxCertInstr.toPtxInstr nm), succs := b.succs }

def runPtxCertAbsBlock (st : PtxCertAbsState) (instrs : List PtxCertInstr) : PtxCertAbsState :=
  instrs.foldl stepPtxCertAbs st

private theorem runPtxCertAbsBlock_sound (nm : PtxNameMap) (abs : PtxCertAbsState)
    (dyn : PtxWarpState) (base : UInt32) (instrs : List PtxCertInstr)
    (hbits : abs.alignBits ≤ 32)
    (halign : base.toNat % 2 ^ abs.alignBits = 0)
    (hrel : abs.Concretizes nm base dyn) :
    (runPtxCertAbsBlock abs instrs).Concretizes nm base
      (runPtxBlock dyn (instrs.map (PtxCertInstr.toPtxInstr nm))) := by
  induction instrs generalizing abs dyn with
  | nil => exact hrel
  | cons ins rest ih =>
      unfold runPtxCertAbsBlock runPtxBlock at ih ⊢
      simp only [List.map_cons, List.foldl_cons]
      have hbits' : (stepPtxCertAbs abs ins).alignBits = abs.alignBits :=
        stepPtxCertAbs_alignBits abs ins
      exact ih (stepPtxCertAbs abs ins) (stepPtxInstr dyn (ins.toPtxInstr nm))
        (by rw [hbits']; exact hbits) (by rw [hbits']; exact halign)
        (stepPtxCertAbs_sound nm abs dyn base ins hbits halign hrel)

/-- Fast string-free NVPTX multi-block CFG witness checker (zero `String` ops in `by decide`). -/
def checkPtxCertCfgBcf (init : PtxCertAbsState) (cfg : List PtxCertCfgBlock)
    (witnesses : List PtxCertWitnessState) : Bool :=
  decide (7 ≤ init.alignBits ∧ init.alignBits ≤ 31) &&
  decide (cfg.length > 0) &&
  (witnesses.length == cfg.length) &&
  (match witnesses[0]? with
   | some w0 => init.leq w0
   | none    => false) &&
  listAllIdxAux (fun i blk =>
    match witnesses[i]? with
    | none => false
    | some wi =>
        (wi.alignBits == init.alignBits) &&
        checkPtxCertAstBcf wi.toAbsState blk.instrs &&
        let post := runPtxCertAbsBlock wi.toAbsState blk.instrs
        blk.succs.all fun j =>
          match witnesses[j]? with
          | some wj => post.leq wj
          | none    => false
  ) 0 cfg

/-- End-to-end semantic soundness spec for a multi-block string-free NVPTX CFG certificate. -/
def PtxCertCfgSound (init : PtxCertAbsState) (cfg : List PtxCertCfgBlock)
    (witnesses : List PtxCertWitnessState) : Prop :=
  ∀ (nm : PtxNameMap) (base : UInt32),
    base.toNat % 2 ^ init.alignBits = 0 → base.toNat < 2 ^ 31 →
    ∀ (initDyn : PtxWarpState), init.Concretizes nm base initDyn →
    ∀ (n pc : Nat) (dyn : PtxWarpState),
      PtxCfgReachable (cfg.map (PtxCertCfgBlock.toPtxCfgBlock nm)) initDyn n pc dyn →
      (∃ w, witnesses[pc]? = some w ∧ w.toAbsState.Concretizes nm base dyn) ∧
      (∀ blk, cfg[pc]? = some blk →
        AllPtxSitesBcf dyn (blk.instrs.map (PtxCertInstr.toPtxInstr nm)))

/-- **String-Free Multi-Block NVPTX CFG Certificate Theorem (`ptx_cfg_cert_theorem`):** -/
theorem ptx_cfg_cert_theorem (init : PtxCertAbsState) (cfg : List PtxCertCfgBlock)
    (witnesses : List PtxCertWitnessState)
    (hchk : checkPtxCertCfgBcf init cfg witnesses = true) :
    PtxCertCfgSound init cfg witnesses := by
  unfold checkPtxCertCfgBcf at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨hlo, hhi⟩, hpos⟩, hlen⟩, hentry⟩, hblks⟩
  have hblks' := (listAllIdxAux_eq_true_iff _ 0 cfg).mp hblks
  intro nm base halign hbase initDyn hinit
  have hinv : ∀ (n pc : Nat) (dyn : PtxWarpState),
      PtxCfgReachable (cfg.map (PtxCertCfgBlock.toPtxCfgBlock nm)) initDyn n pc dyn →
      ∃ w, witnesses[pc]? = some w ∧ w.alignBits = init.alignBits ∧ w.toAbsState.Concretizes nm base dyn := by
    intro n pc dyn hreach
    induction hreach with
    | entry =>
        have h0lt : 0 < witnesses.length := by omega
        obtain ⟨w0, hw0⟩ : ∃ w0, witnesses[0]? = some w0 :=
          ⟨witnesses[0], List.getElem?_eq_getElem h0lt⟩
        rw [hw0] at hentry
        obtain ⟨b0, hb0⟩ : ∃ b0, cfg[0]? = some b0 :=
          ⟨cfg[0], List.getElem?_eq_getElem hpos⟩
        have hb0chk := hblks' 0 b0 hb0
        simp only [Nat.zero_add, hw0, Bool.and_eq_true, beq_iff_eq] at hb0chk
        exact ⟨w0, hw0, hb0chk.1.1, PtxCertAbsState.leq_sound nm init w0 base initDyn hentry hinit⟩
    | @step n' pc0 pc1 dyn0 blk _ hblk hsucc ih =>
        rcases ih with ⟨wi, hwi, hwiAlign, hwiConc⟩
        rw [List.getElem?_map] at hblk
        cases hc0 : cfg[pc0]? with
        | none => rw [hc0] at hblk; cases hblk
        | some cblk =>
            rw [hc0, Option.map_some, Option.some.injEq] at hblk
            subst hblk
            have hbi := hblks' pc0 cblk hc0
            simp only [Nat.zero_add, hwi, Bool.and_eq_true, beq_iff_eq] at hbi
            have hpostConc : (runPtxCertAbsBlock wi.toAbsState cblk.instrs).Concretizes nm base
                (runPtxBlock dyn0 (cblk.toPtxCfgBlock nm).instrs) := by
              apply runPtxCertAbsBlock_sound nm wi.toAbsState dyn0 base cblk.instrs
              · dsimp [PtxCertWitnessState.toAbsState]; omega
              · dsimp [PtxCertWitnessState.toAbsState]; rw [hwiAlign]; exact halign
              · exact hwiConc
            have hedge := (List.all_eq_true.mp hbi.2) pc1 hsucc
            cases hwj : witnesses[pc1]? with
            | none => rw [hwj] at hedge; cases hedge
            | some wj =>
                rw [hwj] at hedge
                have hpc1Lt : pc1 < cfg.length := by
                  have hltW : pc1 < witnesses.length := (List.getElem?_eq_some_iff.mp hwj).1
                  omega
                obtain ⟨blk1, hblk1⟩ : ∃ blk1, cfg[pc1]? = some blk1 :=
                  ⟨cfg[pc1], List.getElem?_eq_getElem hpc1Lt⟩
                have hb1 := hblks' pc1 blk1 hblk1
                simp only [Nat.zero_add, hwj, Bool.and_eq_true, beq_iff_eq] at hb1
                exact ⟨wj, rfl, hb1.1.1, PtxCertAbsState.leq_sound nm _ wj base _ hedge hpostConc⟩
  intro n pc dyn hreach
  rcases hinv n pc dyn hreach with ⟨w, hw, hwAlign, hwConc⟩
  refine ⟨⟨w, hw, hwConc⟩, fun blk hblk => ?_⟩
  have hbi := hblks' pc blk hblk
  simp only [Nat.zero_add, hw, Bool.and_eq_true, beq_iff_eq] at hbi
  exact ptx_ast_cert_theorem w.toAbsState blk.instrs
    (by dsimp [PtxCertWitnessState.toAbsState]; omega)
    (by dsimp [PtxCertWitnessState.toAbsState]; omega)
    hbi.1.2 nm base (by dsimp [PtxCertWitnessState.toAbsState]; rw [hwAlign]; exact halign) hbase dyn hwConc

/-- Finite-support string-free AMDGPU CFG witness with true bitwise-subset `EXEC` mask
    refinement (`amdExecMaskLeq`). -/
structure AmdCertWitnessState where
  alignBits : Nat := 8
  vregs     : List (Nat × AbsLaneVal 64) := []
  sregs     : List (Nat × AbsLaneVal 64) := []
  execMask  : Option Nat := none

def AmdCertWitnessState.toAbsState (w : AmdCertWitnessState) : AmdCertAbsState := {
  alignBits := w.alignBits
  vregs     := fun i => (assocLookup w.vregs i).getD .top
  sregs     := fun i => (assocLookup w.sregs i).getD .top
  execMask  := w.execMask
}

def AmdCertAbsState.leq (a : AmdCertAbsState) (w : AmdCertWitnessState) : Bool :=
  w.vregs.all (fun kv => (a.vregs kv.1).leq kv.2) &&
  w.sregs.all (fun kv => (a.sregs kv.1).leq kv.2) &&
  amdExecMaskLeq a.execMask w.execMask

theorem AmdCertAbsState.leq_sound (a : AmdCertAbsState) (w : AmdCertWitnessState)
    (base : UInt32) (dyn : AmdWaveState)
    (hle : a.leq w = true) (hc : a.Concretizes base dyn) :
    w.toAbsState.Concretizes base dyn := by
  unfold AmdCertAbsState.leq at hle
  rw [Bool.and_eq_true, Bool.and_eq_true, List.all_eq_true, List.all_eq_true] at hle
  refine ⟨fun i => ?_, fun i => ?_, amdExecMaskLeq_sound a.execMask w.execMask dyn.execMask hle.2 hc.2.2⟩
  · dsimp only [AmdCertWitnessState.toAbsState]
    cases hlk : assocLookup w.vregs i with
    | none => trivial
    | some v =>
        simp only [Option.getD_some]
        exact AbsLaneVal.leq_sound _ _ base _
          (hle.1.1 (i, v) (assocLookup_mem w.vregs i v hlk)) (hc.1 i)
  · dsimp only [AmdCertWitnessState.toAbsState]
    cases hlk : assocLookup w.sregs i with
    | none => trivial
    | some v =>
        simp only [Option.getD_some]
        exact AbsLaneVal.leq_sound _ _ base _
          (hle.1.2 (i, v) (assocLookup_mem w.sregs i v hlk)) (hc.2.1 i)

structure AmdCertCfgBlock where
  instrs : List AmdCertInstr
  succs  : List Nat

def AmdCertCfgBlock.toAmdCfgBlock (b : AmdCertCfgBlock) : AmdCfgBlock :=
  { instrs := b.instrs.map AmdCertInstr.toAmdInstr, succs := b.succs }

def runAmdCertAbsBlock (st : AmdCertAbsState) (instrs : List AmdCertInstr) : AmdCertAbsState :=
  instrs.foldl stepAmdCertAbs st

private theorem runAmdCertAbsBlock_sound (abs : AmdCertAbsState)
    (dyn : AmdWaveState) (base : UInt32) (instrs : List AmdCertInstr)
    (hbits : abs.alignBits ≤ 32)
    (halign : base.toNat % 2 ^ abs.alignBits = 0)
    (hrel : abs.Concretizes base dyn) :
    (runAmdCertAbsBlock abs instrs).Concretizes base
      (runAmdBlock dyn (instrs.map AmdCertInstr.toAmdInstr)) := by
  induction instrs generalizing abs dyn with
  | nil => exact hrel
  | cons ins rest ih =>
      unfold runAmdCertAbsBlock runAmdBlock at ih ⊢
      simp only [List.map_cons, List.foldl_cons]
      have hbits' : (stepAmdCertAbs abs ins).alignBits = abs.alignBits :=
        stepAmdCertAbs_alignBits abs ins
      exact ih (stepAmdCertAbs abs ins) (stepAmdInstr dyn ins.toAmdInstr)
        (by rw [hbits']; exact hbits) (by rw [hbits']; exact halign)
        (stepAmdCertAbs_sound abs dyn base ins hbits halign hrel)

/-- Fast string-free AMDGPU multi-block CFG witness checker (zero `String` ops in `by decide`). -/
def checkAmdCertCfgBcf (arch : AmdGpuArch) (init : AmdCertAbsState)
    (cfg : List AmdCertCfgBlock) (witnesses : List AmdCertWitnessState) : Bool :=
  decide (8 ≤ init.alignBits ∧ init.alignBits ≤ 31) &&
  decide (cfg.length > 0) &&
  (witnesses.length == cfg.length) &&
  (match witnesses[0]? with
   | some w0 => init.leq w0
   | none    => false) &&
  listAllIdxAux (fun i blk =>
    match witnesses[i]? with
    | none => false
    | some wi =>
        (wi.alignBits == init.alignBits) &&
        checkAmdCertAstBcf arch wi.toAbsState blk.instrs &&
        let post := runAmdCertAbsBlock wi.toAbsState blk.instrs
        blk.succs.all fun j =>
          match witnesses[j]? with
          | some wj => post.leq wj
          | none    => false
  ) 0 cfg

/-- End-to-end semantic soundness spec for a multi-block string-free AMDGPU CFG certificate. -/
def AmdCertCfgSound (arch : AmdGpuArch) (init : AmdCertAbsState)
    (cfg : List AmdCertCfgBlock) (witnesses : List AmdCertWitnessState) : Prop :=
  ∀ (base : UInt32),
    base.toNat % 2 ^ init.alignBits = 0 → base.toNat < 2 ^ 31 →
    ∀ (initDyn : AmdWaveState), init.Concretizes base initDyn →
    ∀ (n pc : Nat) (dyn : AmdWaveState),
      AmdCfgReachable (cfg.map AmdCertCfgBlock.toAmdCfgBlock) initDyn n pc dyn →
      (∃ w, witnesses[pc]? = some w ∧ w.toAbsState.Concretizes base dyn) ∧
      (∀ blk, cfg[pc]? = some blk →
        AllSlicedSitesBcf arch dyn (blk.instrs.map AmdCertInstr.toAmdInstr))

/-- **String-Free Multi-Block AMDGPU CFG Certificate Theorem (`amd_cfg_cert_theorem`):** -/
theorem amd_cfg_cert_theorem (arch : AmdGpuArch) (init : AmdCertAbsState)
    (cfg : List AmdCertCfgBlock) (witnesses : List AmdCertWitnessState)
    (hchk : checkAmdCertCfgBcf arch init cfg witnesses = true) :
    AmdCertCfgSound arch init cfg witnesses := by
  unfold checkAmdCertCfgBcf at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨hlo, hhi⟩, hpos⟩, hlen⟩, hentry⟩, hblks⟩
  have hblks' := (listAllIdxAux_eq_true_iff _ 0 cfg).mp hblks
  intro base halign hbase initDyn hinit
  have hinv : ∀ (n pc : Nat) (dyn : AmdWaveState),
      AmdCfgReachable (cfg.map AmdCertCfgBlock.toAmdCfgBlock) initDyn n pc dyn →
      ∃ w, witnesses[pc]? = some w ∧ w.alignBits = init.alignBits ∧ w.toAbsState.Concretizes base dyn := by
    intro n pc dyn hreach
    induction hreach with
    | entry =>
        have h0lt : 0 < witnesses.length := by omega
        obtain ⟨w0, hw0⟩ : ∃ w0, witnesses[0]? = some w0 :=
          ⟨witnesses[0], List.getElem?_eq_getElem h0lt⟩
        rw [hw0] at hentry
        obtain ⟨b0, hb0⟩ : ∃ b0, cfg[0]? = some b0 :=
          ⟨cfg[0], List.getElem?_eq_getElem hpos⟩
        have hb0chk := hblks' 0 b0 hb0
        simp only [Nat.zero_add, hw0, Bool.and_eq_true, beq_iff_eq] at hb0chk
        exact ⟨w0, hw0, hb0chk.1.1, AmdCertAbsState.leq_sound init w0 base initDyn hentry hinit⟩
    | @step n' pc0 pc1 dyn0 blk _ hblk hsucc ih =>
        rcases ih with ⟨wi, hwi, hwiAlign, hwiConc⟩
        rw [List.getElem?_map] at hblk
        cases hc0 : cfg[pc0]? with
        | none => rw [hc0] at hblk; cases hblk
        | some cblk =>
            rw [hc0, Option.map_some, Option.some.injEq] at hblk
            subst hblk
            have hbi := hblks' pc0 cblk hc0
            simp only [Nat.zero_add, hwi, Bool.and_eq_true, beq_iff_eq] at hbi
            have hpostConc : (runAmdCertAbsBlock wi.toAbsState cblk.instrs).Concretizes base
                (runAmdBlock dyn0 cblk.toAmdCfgBlock.instrs) := by
              apply runAmdCertAbsBlock_sound wi.toAbsState dyn0 base cblk.instrs
              · dsimp [AmdCertWitnessState.toAbsState]; omega
              · dsimp [AmdCertWitnessState.toAbsState]; rw [hwiAlign]; exact halign
              · exact hwiConc
            have hedge := (List.all_eq_true.mp hbi.2) pc1 hsucc
            cases hwj : witnesses[pc1]? with
            | none => rw [hwj] at hedge; cases hedge
            | some wj =>
                rw [hwj] at hedge
                have hpc1Lt : pc1 < cfg.length := by
                  have hltW : pc1 < witnesses.length := (List.getElem?_eq_some_iff.mp hwj).1
                  omega
                obtain ⟨blk1, hblk1⟩ : ∃ blk1, cfg[pc1]? = some blk1 :=
                  ⟨cfg[pc1], List.getElem?_eq_getElem hpc1Lt⟩
                have hb1 := hblks' pc1 blk1 hblk1
                simp only [Nat.zero_add, hwj, Bool.and_eq_true, beq_iff_eq] at hb1
                exact ⟨wj, rfl, hb1.1.1, AmdCertAbsState.leq_sound _ wj base _ hedge hpostConc⟩
  intro n pc dyn hreach
  rcases hinv n pc dyn hreach with ⟨w, hw, hwAlign, hwConc⟩
  refine ⟨⟨w, hw, hwConc⟩, fun blk hblk => ?_⟩
  have hbi := hblks' pc blk hblk
  simp only [Nat.zero_add, hw, Bool.and_eq_true, beq_iff_eq] at hbi
  exact amd_ast_cert_theorem arch w.toAbsState blk.instrs
    (by dsimp [AmdCertWitnessState.toAbsState]; omega)
    (by dsimp [AmdCertWitnessState.toAbsState]; omega)
    hbi.1.2 base (by dsimp [AmdCertWitnessState.toAbsState]; rw [hwAlign]; exact halign) hbase dyn hwConc

/-! #### 8F. Kernel-Checked Multi-Block CFG Example Theorems (Zero `String`s) -/

/-- Sample 5-block NVPTX diamond + loop CFG:
    - Block 0 (entry): computes `r1 = base + lane * 16`, branches to Block 1 or Block 2.
    - Block 1 (then-branch): sets scratch `r5 = 1`, executes `ld.shared.b128 [r1]`, jumps to Block 3.
    - Block 2 (else-branch): sets scratch `r5 = 2`, `elect.sync p0`, `@p0 st.shared.b32 [r5]`, jumps to Block 3.
    - Block 3 (loop header): diamond join widens `r5 → .top` and `p0 → none` while preserving
      `r1 = base + lane * 16`, executes `ld.shared.b128 [r1]`, invalidates `r5`, loops `3 → 3` or exits `3 → 4`.
    - Block 4 (epilogue): executes `st.shared.b128 [r1]`. -/
def samplePtxDiamondLoopCfg : List PtxCertCfgBlock :=
  [ { instrs := [ .mad 1 .laneId (.lit 16) (.reg 0) ]
    , succs  := [1, 2] }
  , { instrs := [ .mov 5 (.lit 1)
                , .smemMem .b128 .load .none (.reg 1) 0 ]
    , succs  := [3] }
  , { instrs := [ .mov 5 (.lit 2)
                , .electSync 0
                , .smemMem .b32 .store (.pos 0) (.reg 5) 0 ]
    , succs  := [3] }
  , { instrs := [ .smemMem .b128 .load .none (.reg 1) 0
                , .invalidate 5 ]
    , succs  := [3, 4] }
  , { instrs := [ .smemMem .b128 .store .none (.reg 1) 0 ]
    , succs  := [] } ]

def samplePtxDiamondLoopWitnesses : List PtxCertWitnessState :=
  let shLane16 : AbsLaneVal 32 := .shifted (fun l => UInt32.ofNat (l.val * 16))
  [ { alignBits := 7, regs := [(0, .shifted (laneVec32Const 0))] }
  , { alignBits := 7, regs := [(1, shLane16)] }
  , { alignBits := 7, regs := [(1, shLane16)] }
  , { alignBits := 7, regs := [(1, shLane16)] }
  , { alignBits := 7, regs := [(1, shLane16)] } ]

set_option maxRecDepth 8192 in
/-- **Kernel-Checked Multi-Block NVPTX Diamond + Loop CFG Proof:**
    Proves `AllPtxSitesBcf` at EVERY reachable block along ANY dynamic path (arbitrary loop trip
    counts & diamond choices) for EVERY 128B-aligned runtime base `< 2 GiB`. -/
theorem samplePtxDiamondLoopCfg_sound :
    PtxCertCfgSound ((PtxCertAbsState.init 7).withBaseReg 0)
      samplePtxDiamondLoopCfg samplePtxDiamondLoopWitnesses :=
  ptx_cfg_cert_theorem ((PtxCertAbsState.init 7).withBaseReg 0)
    samplePtxDiamondLoopCfg samplePtxDiamondLoopWitnesses (by decide)

/-- Sample 5-block AMDGPU CDNA4 (`gfx950`, 64-bank LDS) diamond + loop CFG exercising
    non-trivial `EXEC` subset joins (`0xFFFF ⊂ 0xFFFFFFFF ⊂ fullWaveMask64`):
    - Block 0 (entry): computes `v3 = (v0 << 4) + v10` (`base + lane * 16`), splits to `[1, 2]`.
    - Block 1 (16-lane branch): `v_cmpx_lt_u32 exec, v0, 16` (`EXEC = 0xFFFF`), `ds_read_b128 v[4:7], v3`, jumps to `3`.
    - Block 2 (32-lane branch): `v_cmpx_lt_u32 exec, v0, 32` (`EXEC = 0xFFFFFFFF`), `ds_read_b128 v[4:7], v3`, jumps to `3`.
    - Block 3 (loop header): joins with `EXEC ⊆ 0xFFFFFFFF` (`maskSub64 0xFFFF 0xFFFFFFFF = true`),
      executes `ds_read_b128 v[4:7], v3`, loops `3 → 3` or exits `3 → 4`.
    - Block 4 (epilogue): executes `ds_write_b128 v3, v[4:7]`. -/
def sampleAmdCdna4LoopCfg : List AmdCertCfgBlock :=
  [ { instrs := [ .triOp .lshlAdd ⟨.vgpr, 3⟩ (.reg ⟨.vgpr, 0⟩) (.lit 4) (.reg ⟨.vgpr, 10⟩) ]
    , succs  := [1, 2] }
  , { instrs := [ .cmpxExec .lt false (.reg ⟨.vgpr, 0⟩) (.lit 16)
                , .dsMem .b128 .load (.reg ⟨.vgpr, 3⟩) [0] (some ⟨.vgpr, 4, 7⟩) ]
    , succs  := [3] }
  , { instrs := [ .cmpxExec .lt false (.reg ⟨.vgpr, 0⟩) (.lit 32)
                , .dsMem .b128 .load (.reg ⟨.vgpr, 3⟩) [0] (some ⟨.vgpr, 4, 7⟩) ]
    , succs  := [3] }
  , { instrs := [ .dsMem .b128 .load (.reg ⟨.vgpr, 3⟩) [0] (some ⟨.vgpr, 4, 7⟩) ]
    , succs  := [3, 4] }
  , { instrs := [ .dsMem .b128 .store (.reg ⟨.vgpr, 3⟩) [0] none ]
    , succs  := [] } ]

def sampleAmdCdna4LoopWitnesses : List AmdCertWitnessState :=
  let shLane16 : AbsLaneVal 64 := .shifted (fun l => UInt32.ofNat (l.val * 16))
  [ { alignBits := 8
    , vregs     := [(0, .exact laneVecId), (10, .shifted (laneVecConst 0))]
    , execMask  := some fullWaveMask64 }
  , { alignBits := 8
    , vregs     := [(0, .exact laneVecId), (3, shLane16)]
    , execMask  := some fullWaveMask64 }
  , { alignBits := 8
    , vregs     := [(0, .exact laneVecId), (3, shLane16)]
    , execMask  := some fullWaveMask64 }
  , { alignBits := 8
    , vregs     := [(3, shLane16)]
    , execMask  := some 0xFFFFFFFF }
  , { alignBits := 8
    , vregs     := [(3, shLane16)]
    , execMask  := some 0xFFFFFFFF } ]

set_option maxRecDepth 8192 in
/-- **Kernel-Checked Multi-Block AMDGPU CDNA4 Loop CFG Proof:**
    Proves `AllSlicedSitesBcf .cdna4` along EVERY dynamic execution path (arbitrary loop trip
    counts & `EXEC` subset merges) for EVERY 256B-aligned runtime LDS base `< 2 GiB`. -/
theorem sampleAmdCdna4LoopCfg_sound :
    AmdCertCfgSound .cdna4 ((AmdCertAbsState.init 8).withBaseReg ⟨.vgpr, 10⟩)
      sampleAmdCdna4LoopCfg sampleAmdCdna4LoopWitnesses :=
  amd_cfg_cert_theorem .cdna4 ((AmdCertAbsState.init 8).withBaseReg ⟨.vgpr, 10⟩)
    sampleAmdCdna4LoopCfg sampleAmdCdna4LoopWitnesses (by decide)

/-! ### 9. Lifted Bounds Safety & Intra-Warp / Wavefront Write-Race Freedom (`checkPtxAstSafe`, `checkAmdAstSafe`) -/

/-! #### 9A. NVPTX Static SMEM Bounds Safety & Byte Write-Race Freedom -/

/-- Exact masked shared-memory bounds safety for a 32-lane NVPTX warp access:
    every active lane's byte interval `[addr l, addr l + w.bytesPerAccess)` stays within
    `smemLimitBytes`. -/
def MaskedPtxSmemInBounds (w : AccessWidth) (mask : Nat) (smemLimitBytes : Nat)
    (addr : Fin 32 → Nat) : Prop :=
  ∀ l : Fin 32, laneActive32 mask l = true → addr l + w.bytesPerAccess ≤ smemLimitBytes

/-- Executable checker for `MaskedPtxSmemInBounds`. -/
def checkMaskedPtxSmemInBounds (w : AccessWidth) (mask : Nat) (smemLimitBytes : Nat)
    (addr : Fin 32 → Nat) : Bool :=
  (List.finRange 32).all fun l =>
    if laneActive32 mask l then decide (addr l + w.bytesPerAccess ≤ smemLimitBytes) else true

theorem checkMaskedPtxSmemInBounds_eq_true_iff (w : AccessWidth) (mask : Nat)
    (smemLimitBytes : Nat) (addr : Fin 32 → Nat) :
    checkMaskedPtxSmemInBounds w mask smemLimitBytes addr = true ↔
      MaskedPtxSmemInBounds w mask smemLimitBytes addr := by
  unfold checkMaskedPtxSmemInBounds MaskedPtxSmemInBounds
  simp only [List.all_eq_true, List.mem_finRange, forall_const]
  constructor
  · intro h l hl
    have hstep := h l
    simp only [hl, ite_true, decide_eq_true_eq] at hstep
    exact hstep
  · intro h l
    by_cases hl : laneActive32 mask l = true
    · simp only [hl, ite_true, decide_eq_true_eq]
      exact h l hl
    · simp [hl]

theorem maskedPtxSmemInBounds_mono (w : AccessWidth) (m1 m2 : Nat) (smemLimitBytes : Nat)
    (addr : Fin 32 → Nat)
    (hsub : ∀ l : Fin 32, laneActive32 m1 l = true → laneActive32 m2 l = true)
    (h : MaskedPtxSmemInBounds w m2 smemLimitBytes addr) :
    MaskedPtxSmemInBounds w m1 smemLimitBytes addr :=
  fun l hl => h l (hsub l hl)

theorem maskedPtxSmemInBounds_of_emptyMask32 (w : AccessWidth) (mask : Nat)
    (smemLimitBytes : Nat) (addr : Fin 32 → Nat)
    (h : ((mask &&& fullWarpMask32) == 0) = true) :
    MaskedPtxSmemInBounds w mask smemLimitBytes addr := by
  intro l hl
  have hz : mask &&& fullWarpMask32 = 0 := beq_iff_eq.mp h
  have h1 : laneActive32 (mask &&& fullWarpMask32) l = true := by
    rwa [laneActive32_and_full]
  rw [hz] at h1
  simp [laneActive32] at h1

theorem maskedWarpByteWriteRaceFree_mono (w : AccessWidth) (m1 m2 : Nat)
    (addr : Fin 32 → Nat)
    (hsub : ∀ l : Fin 32, laneActive32 m1 l = true → laneActive32 m2 l = true)
    (h : MaskedWarpByteWriteRaceFree w m2 addr) :
    MaskedWarpByteWriteRaceFree w m1 addr :=
  fun l1 l2 ha1 ha2 hne => h l1 l2 (hsub l1 ha1) (hsub l2 ha2) hne

theorem maskedWarpByteWriteRaceFree_of_isAtMostOneLane32 (w : AccessWidth) (mask : Nat)
    (addr : Fin 32 → Nat) (h : isAtMostOneLane32 mask = true) :
    MaskedWarpByteWriteRaceFree w mask addr := by
  intro l1 l2 ha1 ha2 hne
  have ha1' : laneActive32 (mask &&& fullWarpMask32) l1 = true := by
    rwa [laneActive32_and_full]
  have ha2' : laneActive32 (mask &&& fullWarpMask32) l2 = true := by
    rwa [laneActive32_and_full]
  unfold isAtMostOneLane32 at h
  simp only [Bool.or_eq_true, beq_iff_eq, List.any_eq_true, List.mem_finRange, true_and] at h
  rcases h with hz | ⟨c, hc⟩
  · rw [hz] at ha1'; simp [laneActive32] at ha1'
  · rw [hc] at ha1' ha2'
    unfold laneActive32 at ha1' ha2'
    rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow, decide_eq_true_eq] at ha1' ha2'
    exact absurd (Fin.ext (by omega)) hne

theorem maskedWarpByteWriteRaceFree_ptxSite_shifted (w : AccessWidth) (mask : Nat)
    (v : LaneVec32) (off : Int) (base : UInt32)
    (hbase : base.toNat < 2 ^ 31)
    (hsite : ∀ l, ptxSiteAddrFn v off l < 2 ^ 31) :
    MaskedWarpByteWriteRaceFree w mask (ptxSiteAddrFn (fun l => v l + base) off) ↔
      MaskedWarpByteWriteRaceFree w mask (ptxSiteAddrFn v off) := by
  have hfun : ∀ l, ptxSiteAddrFn (fun i => v i + base) off l =
      ptxSiteAddrFn v off l + base.toNat := by
    intro l
    rw [ptxSiteAddrFn_add_shift, Nat.mod_eq_of_lt (by have := hsite l; omega)]
  unfold MaskedWarpByteWriteRaceFree
  constructor
  · intro h l1 l2 ha1 ha2 hne
    have h' := h l1 l2 ha1 ha2 hne
    rw [hfun l1, hfun l2] at h'
    omega
  · intro h l1 l2 ha1 ha2 hne
    have h' := h l1 l2 ha1 ha2 hne
    rw [hfun l1, hfun l2]
    omega

/-- **Whole-Program NVPTX Safety Spec (`AllPtxSitesSafe`):**
    Asserts that every `smemMem` instruction reached during exact 32-lane NVPTX execution
    simultaneously satisfies:
    1. `MaskedBankConflictFree` (hardware bank-conflict freedom),
    2. `MaskedPtxSmemInBounds` (every active lane's byte span within `smemLimitBytes`), and
    3. `MaskedWarpByteWriteRaceFree` (for all `.store` sites, zero intra-warp byte write races). -/
def AllPtxSitesSafe (smemLimitBytes : Nat) : PtxWarpState → List PtxInstr → Prop
  | _, [] => True
  | st, ins :: rest =>
      (match ins with
       | .smemMem _ w kind guard addrOp off =>
           match st.evalOperand addrOp with
           | some va =>
               let mask := st.evalGuardMask guard
               let addr := ptxSiteAddrFn va off
               MaskedBankConflictFree kind w mask addr ∧
               MaskedPtxSmemInBounds w mask smemLimitBytes addr ∧
               (kind = .store → MaskedWarpByteWriteRaceFree w mask addr)
           | none => True
       | _ => True) ∧
      AllPtxSitesSafe smemLimitBytes (stepPtxInstr st ins) rest

private def checkPtxSiteSafe (smemLimitBytes maxBaseBytes : Nat) (kind : AccessKind)
    (w : AccessWidth) (off : Int) (absMask? : Option Nat) (absAddr : AbsLaneVal 32) : Bool :=
  let absMask := absMask?.getD fullWarpMask32
  if (absMask &&& fullWarpMask32) == 0 then true
  else
    match absAddr with
    | .exact va =>
        let addr := ptxSiteAddrFn va off
        let bcfOk :=
          match absMask? with
          | some m => isAtMostOneLane32 m || (fastMaskedBankStats kind w m addr).1
          | none   => fastCompactedBankConflictFree kind w fullWarpMask32 addr
        let bndOk := checkMaskedPtxSmemInBounds w absMask smemLimitBytes addr
        let raceOk :=
          if kind == .store then
            isAtMostOneLane32 absMask || checkMaskedWarpByteWriteRaceFree w absMask addr
          else true
        bcfOk && bndOk && raceOk
    | .shifted va =>
        let addr := ptxSiteAddrFn va off
        let noWrap := (List.finRange 32).all fun l => decide (addr l < 2 ^ 31)
        let bcfOk :=
          match absMask? with
          | some m => isAtMostOneLane32 m || (fastMaskedBankStats kind w m addr).1
          | none   => fastCompactedBankConflictFree kind w fullWarpMask32 addr
        let bndOk :=
          decide (maxBaseBytes < 2 ^ 31) &&
          (List.finRange 32).all fun l =>
            if laneActive32 absMask l then
              decide (addr l + maxBaseBytes + w.bytesPerAccess ≤ smemLimitBytes)
            else true
        let raceOk :=
          if kind == .store then
            isAtMostOneLane32 absMask || checkMaskedWarpByteWriteRaceFree w absMask addr
          else true
        noWrap && bcfOk && bndOk && raceOk
    | .aligned _ _ | .uniform | .top => false

private def ptxSiteSafeGoal (smemLimitBytes : Nat) (kind : AccessKind) (w : AccessWidth)
    (off : Int) (dynMask : Nat) : Option LaneVec32 → Prop
  | some va =>
      let addr := ptxSiteAddrFn va off
      MaskedBankConflictFree kind w dynMask addr ∧
      MaskedPtxSmemInBounds w dynMask smemLimitBytes addr ∧
      (kind = .store → MaskedWarpByteWriteRaceFree w dynMask addr)
  | none => True

private theorem checkPtxSiteSafe_sound (smemLimitBytes maxBaseBytes : Nat) (kind : AccessKind)
    (w : AccessWidth) (off : Int) (dynMask : Nat) (absMask? : Option Nat) (absAddr : AbsLaneVal 32)
    (dynAddr : Option LaneVec32) (base : UInt32)
    (h128 : base.toNat % 128 = 0) (hbase : base.toNat < 2 ^ 31)
    (hbaseMax : base.toNat ≤ maxBaseBytes)
    (hmaskExact : ∀ m, absMask? = some m → ∀ l : Fin 32, laneActive32 dynMask l = laneActive32 m l)
    (hop : absAddr.Concretizes base dynAddr)
    (hhere : checkPtxSiteSafe smemLimitBytes maxBaseBytes kind w off absMask? absAddr = true) :
    ptxSiteSafeGoal smemLimitBytes kind w off dynMask dynAddr := by
  have hmaskMono : ∀ l : Fin 32, laneActive32 dynMask l = true →
      laneActive32 (absMask?.getD fullWarpMask32) l = true := by
    intro l hl
    cases hopt : absMask? with
    | none => exact laneActive32_full l
    | some m =>
        simp only [Option.getD_some]
        rw [← hmaskExact m hopt l]; exact hl
  unfold checkPtxSiteSafe at hhere
  dsimp only at hhere
  unfold ptxSiteSafeGoal
  cases dynAddr with
  | none => trivial
  | some d =>
      by_cases hemp : (((absMask?.getD fullWarpMask32) &&& fullWarpMask32) == 0) = true
      · have hdynEmpty : ∀ l : Fin 32, laneActive32 dynMask l = false := by
          intro l
          cases hdl : laneActive32 dynMask l with
          | false => rfl
          | true =>
              have habs := hmaskMono l hdl
              have hz : (absMask?.getD fullWarpMask32) &&& fullWarpMask32 = 0 := beq_iff_eq.mp hemp
              have : laneActive32 ((absMask?.getD fullWarpMask32) &&& fullWarpMask32) l = true := by
                rw [laneActive32_and_full]; exact habs
              rw [hz] at this; simp [laneActive32] at this
        have hdyn0 : MaskedBankConflictFree kind w dynMask (ptxSiteAddrFn d off) :=
          (maskedBankConflictFree_congr_mask kind w dynMask 0 _
            (fun l => by rw [hdynEmpty l]; simp [laneActive32])).mpr
            (maskedBankConflictFree_empty kind w _)
        have hone : isAtMostOneLane32 (absMask?.getD fullWarpMask32) = true := by
          unfold isAtMostOneLane32; simp [hemp]
        refine ⟨hdyn0,
                maskedPtxSmemInBounds_mono w dynMask (absMask?.getD fullWarpMask32) smemLimitBytes _ hmaskMono
                  (maskedPtxSmemInBounds_of_emptyMask32 w (absMask?.getD fullWarpMask32) smemLimitBytes _ hemp),
                fun _ => maskedWarpByteWriteRaceFree_mono w dynMask (absMask?.getD fullWarpMask32) _ hmaskMono
                  (maskedWarpByteWriteRaceFree_of_isAtMostOneLane32 w (absMask?.getD fullWarpMask32) _ hone)⟩
      · simp only [hemp, Bool.false_eq_true, ite_false] at hhere
        cases absAddr with
        | top | uniform | aligned _ _ => cases hhere
        | exact va =>
            rw [funext hop]
            simp only [Bool.and_eq_true] at hhere
            rcases hhere with ⟨⟨hbcf, hbnd⟩, hrace⟩
            refine ⟨?_, ?_, ?_⟩
            · cases hopt : absMask? with
              | some m =>
                  rw [hopt] at hbcf
                  dsimp only at hbcf
                  rw [maskedBankConflictFree_congr_mask kind w dynMask m _ (hmaskExact m hopt)]
                  rw [Bool.or_eq_true] at hbcf
                  rcases hbcf with hone | hfast
                  · exact maskedBankConflictFree_of_isAtMostOneLane32 kind w m _ hone
                  · exact (fastMaskedBankStats_bcf_iff kind w m _).mp hfast
              | none =>
                  rw [hopt] at hbcf
                  dsimp only at hbcf
                  exact maskedBankConflictFree_of_compacted kind w dynMask fullWarpMask32 _
                    (fun l _ => laneActive32_full l)
                    ((fastCompactedBankConflictFree_iff kind w fullWarpMask32 _).mp hbcf)
            · apply maskedPtxSmemInBounds_mono w dynMask (absMask?.getD fullWarpMask32) smemLimitBytes _ hmaskMono
              exact (checkMaskedPtxSmemInBounds_eq_true_iff w (absMask?.getD fullWarpMask32) smemLimitBytes _).mp hbnd
            · intro hst
              subst hst
              have hstEq : (AccessKind.store == AccessKind.store) = true := rfl
              simp only [hstEq, ite_true, Bool.or_eq_true] at hrace
              apply maskedWarpByteWriteRaceFree_mono w dynMask (absMask?.getD fullWarpMask32) _ hmaskMono
              rcases hrace with hone | hr
              · exact maskedWarpByteWriteRaceFree_of_isAtMostOneLane32 w (absMask?.getD fullWarpMask32) _ hone
              · exact (checkMaskedWarpByteWriteRaceFree_eq_true_iff w (absMask?.getD fullWarpMask32) _).mp hr
        | shifted va =>
            rw [funext hop]
            simp only [Bool.and_eq_true] at hhere
            rcases hhere with ⟨⟨⟨hnowrap, hbcf⟩, hbnd⟩, hrace⟩
            have hlt : ∀ l, ptxSiteAddrFn va off l < 2 ^ 31 := by
              simp only [List.all_eq_true, List.mem_finRange, decide_eq_true_eq, forall_const] at hnowrap
              exact hnowrap
            refine ⟨?_, ?_, ?_⟩
            · cases hopt : absMask? with
              | some m =>
                  rw [hopt] at hbcf
                  dsimp only at hbcf
                  rw [maskedBankConflictFree_congr_mask kind w dynMask m _ (hmaskExact m hopt)]
                  rw [Bool.or_eq_true] at hbcf
                  rcases hbcf with hone | hfast
                  · exact maskedBankConflictFree_of_isAtMostOneLane32 kind w m _ hone
                  · exact (maskedBankConflictFree_ptxSite_shifted kind w m va off base h128 hbase hlt).mpr
                      ((fastMaskedBankStats_bcf_iff kind w m _).mp hfast)
              | none =>
                  rw [hopt] at hbcf
                  dsimp only at hbcf
                  exact maskedBankConflictFree_of_compacted kind w dynMask fullWarpMask32 _
                    (fun l _ => laneActive32_full l)
                    ((compactedBankConflictFree_ptxSite_shifted kind w fullWarpMask32 va off base h128 hbase hlt).mpr
                      ((fastCompactedBankConflictFree_iff kind w fullWarpMask32 _).mp hbcf))
            · intro l hl
              have hlAbs := hmaskMono l hl
              have hball := (List.all_eq_true.mp hbnd.2) l (List.mem_finRange l)
              simp only [hlAbs, ite_true, decide_eq_true_eq] at hball
              rw [ptxSiteAddrFn_add_shift, Nat.mod_eq_of_lt (by have := hlt l; omega)]
              omega
            · intro hst
              subst hst
              have hstEq : (AccessKind.store == AccessKind.store) = true := rfl
              simp only [hstEq, ite_true, Bool.or_eq_true] at hrace
              apply maskedWarpByteWriteRaceFree_mono w dynMask (absMask?.getD fullWarpMask32) _ hmaskMono
              rcases hrace with hone | hr
              · exact maskedWarpByteWriteRaceFree_of_isAtMostOneLane32 w (absMask?.getD fullWarpMask32) _ hone
              · exact (maskedWarpByteWriteRaceFree_ptxSite_shifted w (absMask?.getD fullWarpMask32) va off base hbase hlt).mpr
                  ((checkMaskedWarpByteWriteRaceFree_eq_true_iff w (absMask?.getD fullWarpMask32) _).mp hr)

/-- Fail-closed executable safety verifier for parsed NVPTX ASTs (`List PtxInstr`):
    verifies bank-conflict freedom + static SMEM bounds (`smemLimitBytes`) + intra-warp byte
    write-race freedom for every SMEM access. Defaults `maxBaseBytes := 0` (static SMEM `base = 0`),
    or pass any upper bound `maxBaseBytes` on the symbolic aligned base register. -/
def checkPtxAstSafe (smemLimitBytes : Nat) (maxBaseBytes : Nat := 0) :
    AbsPtxState → List PtxInstr → Bool
  | _, [] => true
  | st, ins :: rest =>
      let okHere :=
        match ins with
        | .smemMem _ w kind guard addrOp off =>
            checkPtxSiteSafe smemLimitBytes maxBaseBytes kind w off
              (st.evalGuardMaskExact guard) (st.evalOperand addrOp)
        | _ => true
      okHere && checkPtxAstSafe smemLimitBytes maxBaseBytes (stepAbsPtxInstr st ins) rest

/-- **End-to-End NVPTX AST Safety Theorem (`checkPtxAstSafe_sound`):**
    If `checkPtxAstSafe smemLimitBytes maxBaseBytes abs prog = true` (with `7 ≤ abs.alignBits ≤ 31`),
    then for EVERY `2^alignBits`-aligned base `base : UInt32` (`base.toNat < 2^31`,
    `base.toNat ≤ maxBaseBytes`) and EVERY concretizing warp state `dyn`, EVERY SMEM instruction
    reached during execution simultaneously satisfies `MaskedBankConflictFree`,
    `MaskedPtxSmemInBounds`, and (for stores) `MaskedWarpByteWriteRaceFree`. -/
theorem checkPtxAstSafe_sound (smemLimitBytes : Nat) (maxBaseBytes : Nat := 0)
    (abs : AbsPtxState) (prog : List PtxInstr)
    (hlo : 7 ≤ abs.alignBits) (hhi : abs.alignBits ≤ 31)
    (hchk : checkPtxAstSafe smemLimitBytes maxBaseBytes abs prog = true) :
    ∀ (base : UInt32),
      base.toNat % 2 ^ abs.alignBits = 0 →
      base.toNat < 2 ^ 31 →
      base.toNat ≤ maxBaseBytes →
    ∀ (dyn : PtxWarpState), abs.Concretizes base dyn →
      AllPtxSitesSafe smemLimitBytes dyn prog := by
  induction prog generalizing abs with
  | nil => intro _ _ _ _ _ _; trivial
  | cons ins rest ih =>
      intro base halign hbase hbaseMax dyn hrel
      simp only [checkPtxAstSafe, Bool.and_eq_true] at hchk
      rcases hchk with ⟨hhere, hrest⟩
      unfold AllPtxSitesSafe
      constructor
      · cases ins with
        | smemMem _ w kind guard addrOp off =>
            exact checkPtxSiteSafe_sound smemLimitBytes maxBaseBytes kind w off _ _ _ _ base
              (by simpa using mod_pow2_of_ge hlo halign) hbase hbaseMax
              (abs.evalGuardMaskExact_sound dyn base guard hrel)
              (abs.evalOperand_sound dyn base addrOp hrel) hhere
        | _ => trivial
      · have hbits' : (stepAbsPtxInstr abs ins).alignBits = abs.alignBits :=
          stepAbsPtxInstr_alignBits abs ins
        exact ih (stepAbsPtxInstr abs ins) (by omega) (by omega) hrest base
          (by rw [hbits']; exact halign) hbase hbaseMax (stepPtxInstr dyn ins)
          (stepAbsPtxInstr_sound abs dyn base ins (by omega) halign hrel)

/-! #### 9B. AMDGPU CDNA3 & CDNA4 Static LDS Bounds Safety & Write-Collision Freedom -/

/-- Exact masked LDS bounds safety for a 64-lane AMDGPU wavefront access:
    every active lane's byte interval `[addr l, addr l + w.bytesPerAccess)` stays within
    `ldsLimitBytes`. -/
def MaskedAmdLdsInBounds (w : AmdLdsWidth) (mask : Nat) (ldsLimitBytes : Nat)
    (addr : Fin 64 → Nat) : Prop :=
  ∀ l : Fin 64, laneActive64 mask l = true → addr l + w.bytesPerAccess ≤ ldsLimitBytes

/-- Executable checker for `MaskedAmdLdsInBounds`. -/
def checkMaskedAmdLdsInBounds (w : AmdLdsWidth) (mask : Nat) (ldsLimitBytes : Nat)
    (addr : Fin 64 → Nat) : Bool :=
  (List.finRange 64).all fun l =>
    if laneActive64 mask l then decide (addr l + w.bytesPerAccess ≤ ldsLimitBytes) else true

theorem checkMaskedAmdLdsInBounds_eq_true_iff (w : AmdLdsWidth) (mask : Nat)
    (ldsLimitBytes : Nat) (addr : Fin 64 → Nat) :
    checkMaskedAmdLdsInBounds w mask ldsLimitBytes addr = true ↔
      MaskedAmdLdsInBounds w mask ldsLimitBytes addr := by
  unfold checkMaskedAmdLdsInBounds MaskedAmdLdsInBounds
  simp only [List.all_eq_true, List.mem_finRange, forall_const]
  constructor
  · intro h l hl
    have hstep := h l
    simp only [hl, ite_true, decide_eq_true_eq] at hstep
    exact hstep
  · intro h l
    by_cases hl : laneActive64 mask l = true
    · simp only [hl, ite_true, decide_eq_true_eq]
      exact h l hl
    · simp [hl]

theorem maskedAmdLdsInBounds_mono (w : AmdLdsWidth) (m1 m2 : Nat) (ldsLimitBytes : Nat)
    (addr : Fin 64 → Nat)
    (hsub : ∀ l : Fin 64, laneActive64 m1 l = true → laneActive64 m2 l = true)
    (h : MaskedAmdLdsInBounds w m2 ldsLimitBytes addr) :
    MaskedAmdLdsInBounds w m1 ldsLimitBytes addr :=
  fun l hl => h l (hsub l hl)

theorem maskedAmdLdsInBounds_of_emptyMask64 (w : AmdLdsWidth) (mask : Nat)
    (ldsLimitBytes : Nat) (addr : Fin 64 → Nat)
    (h : ((mask &&& fullWaveMask64) == 0) = true) :
    MaskedAmdLdsInBounds w mask ldsLimitBytes addr := by
  intro l hl
  have hz : mask &&& fullWaveMask64 = 0 := beq_iff_eq.mp h
  have h1 : laneActive64 (mask &&& fullWaveMask64) l = true := by
    rwa [laneActive64_and_full]
  rw [hz] at h1
  simp [laneActive64] at h1

theorem maskedAmdLdsWriteCollisionFree_mono (w : AmdLdsWidth) (m1 m2 : Nat)
    (addr : Fin 64 → Nat)
    (hsub : ∀ l : Fin 64, laneActive64 m1 l = true → laneActive64 m2 l = true)
    (h : MaskedAmdLdsWriteCollisionFree w m2 addr) :
    MaskedAmdLdsWriteCollisionFree w m1 addr :=
  fun l1 l2 j1 j2 ha1 ha2 hw => h l1 l2 j1 j2 (hsub l1 ha1) (hsub l2 ha2) hw

theorem maskedAmdLdsWriteCollisionFree_empty (w : AmdLdsWidth) (addr : Fin 64 → Nat) :
    MaskedAmdLdsWriteCollisionFree w 0 addr := by
  intro l1 _ _ _ ha1
  simp [laneActive64] at ha1

theorem maskedAmdLdsWriteCollisionFree_of_isAtMostOneLane64 (w : AmdLdsWidth) (mask : Nat)
    (addr : Fin 64 → Nat) (h : isAtMostOneLane64 mask = true) :
    MaskedAmdLdsWriteCollisionFree w mask addr := by
  apply maskedAmdLdsWriteCollisionFree_mono w mask (mask &&& fullWaveMask64) addr
    (fun l hl => by rw [laneActive64_and_full]; exact hl)
  unfold isAtMostOneLane64 at h
  simp only [Bool.or_eq_true, beq_iff_eq, List.any_eq_true, List.mem_finRange, true_and] at h
  rcases h with hz | ⟨c, hc⟩
  · rw [hz]; exact maskedAmdLdsWriteCollisionFree_empty w addr
  · rw [hc]; exact maskedAmdLdsWriteCollisionFree_single_lane w c addr

theorem maskedAmdLdsWriteCollisionFree_amdSite_shifted (w : AmdLdsWidth) (mask : Nat)
    (v : LaneVec64) (off : Nat) (base : UInt32)
    (h256 : base.toNat % 256 = 0) (hbase : base.toNat < 2 ^ 31)
    (hsite : ∀ l, amdSiteAddrFn v off l < 2 ^ 31) :
    MaskedAmdLdsWriteCollisionFree w mask (amdSiteAddrFn (fun l => v l + base) off) ↔
      MaskedAmdLdsWriteCollisionFree w mask (amdSiteAddrFn v off) := by
  have hfun : ∀ l, amdSiteAddrFn (fun i => v i + base) off l =
      amdSiteAddrFn v off l + base.toNat := by
    intro l
    rw [amdSiteAddrFn_add_shift, Nat.mod_eq_of_lt (by have := hsite l; omega)]
  have hword : ∀ a1 a2 j1 j2,
      amdWordAddr (a1 + base.toNat) j1 = amdWordAddr (a2 + base.toNat) j2 ↔
        amdWordAddr a1 j1 = amdWordAddr a2 j2 := by
    intro a1 a2 j1 j2
    unfold amdWordAddr
    omega
  unfold MaskedAmdLdsWriteCollisionFree
  constructor
  · intro h l1 l2 j1 j2 ha1 ha2 hw
    exact h l1 l2 j1 j2 ha1 ha2 (by rw [hfun l1, hfun l2]; exact (hword _ _ _ _).mpr hw)
  · intro h l1 l2 j1 j2 ha1 ha2 hw
    rw [hfun l1, hfun l2] at hw
    exact h l1 l2 j1 j2 ha1 ha2 ((hword _ _ _ _).mp hw)

/-- **Whole-Program AMDGPU Safety Spec (`AllAmdSitesSafe`):**
    Asserts that every `dsMem` instruction reached during exact 64-lane AMDGPU execution
    simultaneously satisfies:
    1. `MaskedAmdLdsConflictFree` / `MaskedAmdDualLdsConflictFree` (bank-conflict freedom),
    2. `MaskedAmdLdsInBounds` (every active lane's byte span within `ldsLimitBytes`), and
    3. `MaskedAmdLdsWriteCollisionFree` (for all `.store` sites, zero intra-wavefront dword
       write-write collisions). -/
def AllAmdSitesSafe (arch : AmdGpuArch) (ldsLimitBytes : Nat) : AmdWaveState → List AmdInstr → Prop
  | _, [] => True
  | st, ins :: rest =>
      (match ins with
       | .dsMem _ w kind addrOp offs _ =>
           match st.evalOperand addrOp with
           | some va =>
               (match offs with
                | [o0, o1] =>
                    MaskedAmdDualLdsConflictFree arch kind w st.execMask
                      (amdSiteAddrFn va o0) (amdSiteAddrFn va o1)
                | _ =>
                    ∀ off ∈ offs, MaskedAmdLdsConflictFree arch kind w st.execMask
                      (amdSiteAddrFn va off)) ∧
               (∀ off ∈ offs, MaskedAmdLdsInBounds w st.execMask ldsLimitBytes
                 (amdSiteAddrFn va off)) ∧
               (kind = .store →
                 ∀ off ∈ offs, MaskedAmdLdsWriteCollisionFree w st.execMask
                   (amdSiteAddrFn va off))
           | none => True
       | _ => True) ∧
      AllAmdSitesSafe arch ldsLimitBytes (stepAmdInstr st ins) rest

private def checkAmdDsSiteSafe (arch : AmdGpuArch) (ldsLimitBytes maxBaseBytes : Nat)
    (kind : AccessKind) (w : AmdLdsWidth) (offs : List Nat)
    (absMask : Nat) (absAddr : AbsLaneVal 64) : Bool :=
  if (absMask &&& fullWaveMask64) == 0 then true
  else
    let bcfOk := checkAmdDsSiteOk arch kind w offs absMask absAddr
    let bndAndRaceOk :=
      match absAddr with
      | .exact va =>
          offs.all fun off =>
            let addr := amdSiteAddrFn va off
            let bndOk := checkMaskedAmdLdsInBounds w absMask ldsLimitBytes addr
            let raceOk :=
              if kind == .store then
                isAtMostOneLane64 absMask || checkMaskedAmdLdsWriteCollisionFree w absMask addr
              else true
            bndOk && raceOk
      | .shifted va =>
          decide (maxBaseBytes < 2 ^ 31) &&
          offs.all fun off =>
            let addr := amdSiteAddrFn va off
            let noWrap := (List.finRange 64).all fun l => decide (addr l < 2 ^ 31)
            let bndOk := (List.finRange 64).all fun l =>
              if laneActive64 absMask l then
                decide (addr l + maxBaseBytes + w.bytesPerAccess ≤ ldsLimitBytes)
              else true
            let raceOk :=
              if kind == .store then
                isAtMostOneLane64 absMask || checkMaskedAmdLdsWriteCollisionFree w absMask addr
              else true
            noWrap && bndOk && raceOk
      | .aligned _ _ | .uniform | .top => false
    bcfOk && bndAndRaceOk

private def amdDsSiteSafeGoal (arch : AmdGpuArch) (ldsLimitBytes : Nat) (kind : AccessKind)
    (w : AmdLdsWidth) (offs : List Nat) (dynMask : Nat) : Option LaneVec64 → Prop
  | some va =>
      (match offs with
       | [o0, o1] =>
           MaskedAmdDualLdsConflictFree arch kind w dynMask
             (amdSiteAddrFn va o0) (amdSiteAddrFn va o1)
       | _ =>
           ∀ off ∈ offs, MaskedAmdLdsConflictFree arch kind w dynMask
             (amdSiteAddrFn va off)) ∧
      (∀ off ∈ offs, MaskedAmdLdsInBounds w dynMask ldsLimitBytes
        (amdSiteAddrFn va off)) ∧
      (kind = .store →
        ∀ off ∈ offs, MaskedAmdLdsWriteCollisionFree w dynMask
          (amdSiteAddrFn va off))
  | none => True

private theorem checkAmdDsSiteSafe_sound (arch : AmdGpuArch) (ldsLimitBytes maxBaseBytes : Nat)
    (kind : AccessKind) (w : AmdLdsWidth) (offs : List Nat)
    (dynMask absMask : Nat) (absAddr : AbsLaneVal 64) (dynAddr : Option LaneVec64) (base : UInt32)
    (h256 : base.toNat % 256 = 0) (hbase : base.toNat < 2 ^ 31)
    (hbaseMax : base.toNat ≤ maxBaseBytes)
    (hmaskMono : ∀ l, laneActive64 dynMask l = true → laneActive64 absMask l = true)
    (hhere : checkAmdDsSiteSafe arch ldsLimitBytes maxBaseBytes kind w offs absMask absAddr = true)
    (hop : absAddr.Concretizes base dynAddr) :
    amdDsSiteSafeGoal arch ldsLimitBytes kind w offs dynMask dynAddr := by
  unfold checkAmdDsSiteSafe at hhere
  unfold amdDsSiteSafeGoal
  cases dynAddr with
  | none => trivial
  | some d =>
      by_cases hemp : ((absMask &&& fullWaveMask64) == 0) = true
      · have hone : isAtMostOneLane64 absMask = true := by
          unfold isAtMostOneLane64; simp [hemp]
        refine ⟨?_, fun off _ => maskedAmdLdsInBounds_mono w dynMask absMask ldsLimitBytes _ hmaskMono
                      (maskedAmdLdsInBounds_of_emptyMask64 w absMask ldsLimitBytes _ hemp),
                fun _ off _ => maskedAmdLdsWriteCollisionFree_mono w dynMask absMask _ hmaskMono
                      (maskedAmdLdsWriteCollisionFree_of_isAtMostOneLane64 w absMask _ hone)⟩
        cases offs with
        | nil => intro _ h; cases h
        | cons o0 tl =>
            cases tl with
            | nil =>
                intro off _
                exact maskedAmdLdsConflictFree_mono arch kind w dynMask absMask _ hmaskMono
                  (maskedAmdLdsConflictFree_of_isAtMostOneLane64 arch kind w absMask _ hone)
            | cons o1 tl2 =>
                cases tl2 with
                | nil =>
                    exact maskedAmdDualLdsConflictFree_mono arch kind w dynMask absMask _ _ hmaskMono
                      (maskedAmdDualLdsConflictFree_of_emptyMask64 arch kind w absMask _ _ hemp)
                | cons o2 tail =>
                    intro off _
                    exact maskedAmdLdsConflictFree_mono arch kind w dynMask absMask _ hmaskMono
                      (maskedAmdLdsConflictFree_of_isAtMostOneLane64 arch kind w absMask _ hone)
      · simp only [hemp, Bool.false_eq_true, ite_false, Bool.and_eq_true] at hhere
        rcases hhere with ⟨hbcf, hbr⟩
        have hbcfGoal := checkAmdDsSiteBcf_sound arch kind w offs dynMask absMask absAddr
          (some d) base h256 hbase hmaskMono hbcf hop
        refine ⟨hbcfGoal, ?_, ?_⟩
        · cases absAddr with
          | top | uniform | aligned _ _ => cases hbr
          | exact va =>
              intro off hoff
              rw [funext hop]
              have hitem := (List.all_eq_true.mp hbr) off hoff
              rw [Bool.and_eq_true] at hitem
              exact maskedAmdLdsInBounds_mono w dynMask absMask ldsLimitBytes _ hmaskMono
                ((checkMaskedAmdLdsInBounds_eq_true_iff w absMask ldsLimitBytes _).mp hitem.1)
          | shifted va =>
              intro off hoff l hl
              rw [funext hop]
              rw [Bool.and_eq_true] at hbr
              have hitem := (List.all_eq_true.mp hbr.2) off hoff
              simp only [Bool.and_eq_true] at hitem
              have hlt : ∀ i, amdSiteAddrFn va off i < 2 ^ 31 := by
                have h' := hitem.1.1
                simp only [List.all_eq_true, List.mem_finRange, decide_eq_true_eq, forall_const] at h'
                exact h'
              have hlAbs := hmaskMono l hl
              have hball := (List.all_eq_true.mp hitem.1.2) l (List.mem_finRange l)
              simp only [hlAbs, ite_true, decide_eq_true_eq] at hball
              rw [amdSiteAddrFn_add_shift, Nat.mod_eq_of_lt (by have := hlt l; omega)]
              omega
        · intro hst off hoff
          subst hst
          cases absAddr with
          | top | uniform | aligned _ _ => cases hbr
          | exact va =>
              rw [funext hop]
              have hitem := (List.all_eq_true.mp hbr) off hoff
              have hstEq : (AccessKind.store == AccessKind.store) = true := rfl
              simp only [Bool.and_eq_true, hstEq, ite_true, Bool.or_eq_true] at hitem
              apply maskedAmdLdsWriteCollisionFree_mono w dynMask absMask _ hmaskMono
              rcases hitem.2 with hone | hr
              · exact maskedAmdLdsWriteCollisionFree_of_isAtMostOneLane64 w absMask _ hone
              · exact (checkMaskedAmdLdsWriteCollisionFree_eq_true_iff w absMask _).mp hr
          | shifted va =>
              rw [funext hop]
              rw [Bool.and_eq_true] at hbr
              have hitem := (List.all_eq_true.mp hbr.2) off hoff
              have hstEq : (AccessKind.store == AccessKind.store) = true := rfl
              simp only [Bool.and_eq_true, hstEq, ite_true, Bool.or_eq_true] at hitem
              have hlt : ∀ i, amdSiteAddrFn va off i < 2 ^ 31 := by
                have h' := hitem.1.1
                simp only [List.all_eq_true, List.mem_finRange, decide_eq_true_eq, forall_const] at h'
                exact h'
              apply maskedAmdLdsWriteCollisionFree_mono w dynMask absMask _ hmaskMono
              rcases hitem.2 with hone | hr
              · exact maskedAmdLdsWriteCollisionFree_of_isAtMostOneLane64 w absMask _ hone
              · exact (maskedAmdLdsWriteCollisionFree_amdSite_shifted w absMask va off base h256 hbase hlt).mpr
                  ((checkMaskedAmdLdsWriteCollisionFree_eq_true_iff w absMask _).mp hr)

/-- Fail-closed executable safety verifier for parsed AMDGPU ASTs (`List AmdInstr`):
    verifies bank-conflict freedom + static LDS bounds (`ldsLimitBytes`) + intra-wavefront
    dword write-collision freedom for every `dsMem` instruction. -/
def checkAmdAstSafe (arch : AmdGpuArch) (ldsLimitBytes : Nat) (maxBaseBytes : Nat := 0) :
    AbsAmdState → List AmdInstr → Bool
  | _, [] => true
  | st, ins :: rest =>
      let okHere :=
        match ins with
        | .dsMem _ w kind addrOp offs _ =>
            checkAmdDsSiteSafe arch ldsLimitBytes maxBaseBytes kind w offs
              st.effExecMask (st.evalOperand addrOp)
        | _ => true
      okHere && checkAmdAstSafe arch ldsLimitBytes maxBaseBytes (stepAbsAmdInstr st ins) rest

/-- **End-to-End AMDGPU AST Safety Theorem (`checkAmdAstSafe_sound`):**
    If `checkAmdAstSafe arch ldsLimitBytes maxBaseBytes abs prog = true` (with
    `8 ≤ abs.alignBits ≤ 31`), then for EVERY `2^alignBits`-aligned base `base : UInt32`
    (`base.toNat < 2^31`, `base.toNat ≤ maxBaseBytes`) and EVERY concretizing wavefront state
    `dyn`, EVERY `dsMem` instruction reached during execution simultaneously satisfies
    `MaskedAmdLdsConflictFree` / `MaskedAmdDualLdsConflictFree`, `MaskedAmdLdsInBounds`, and
    (for stores) `MaskedAmdLdsWriteCollisionFree`. -/
theorem checkAmdAstSafe_sound (arch : AmdGpuArch) (ldsLimitBytes : Nat) (maxBaseBytes : Nat := 0)
    (abs : AbsAmdState) (prog : List AmdInstr)
    (hlo : 8 ≤ abs.alignBits) (hhi : abs.alignBits ≤ 31)
    (hchk : checkAmdAstSafe arch ldsLimitBytes maxBaseBytes abs prog = true) :
    ∀ (base : UInt32),
      base.toNat % 2 ^ abs.alignBits = 0 →
      base.toNat < 2 ^ 31 →
      base.toNat ≤ maxBaseBytes →
    ∀ (dyn : AmdWaveState), abs.Concretizes base dyn →
      AllAmdSitesSafe arch ldsLimitBytes dyn prog := by
  induction prog generalizing abs with
  | nil => intro _ _ _ _ _ _; trivial
  | cons ins rest ih =>
      intro base halign hbase hbaseMax dyn hrel
      simp only [checkAmdAstSafe, Bool.and_eq_true] at hchk
      rcases hchk with ⟨hhere, hrest⟩
      unfold AllAmdSitesSafe
      constructor
      · cases ins with
        | dsMem _ w kind addrOp offs _ =>
            exact checkAmdDsSiteSafe_sound arch ldsLimitBytes maxBaseBytes kind w offs _ _ _ _ base
              (by simpa using mod_pow2_of_ge hlo halign) hbase hbaseMax
              (abs.effExecMask_mono dyn base hrel) hhere
              (abs.evalOperand_sound dyn base addrOp hrel)
        | _ => trivial
      · have hbits' : (stepAbsAmdInstr abs ins).alignBits = abs.alignBits :=
          stepAbsAmdInstr_alignBits abs ins
        exact ih (stepAbsAmdInstr abs ins) (by omega) (by omega) hrest base
          (by rw [hbits']; exact halign) hbase hbaseMax (stepAmdInstr dyn ins)
          (stepAbsAmdInstr_sound abs dyn base ins (by omega) halign hrel)

/-! #### 9C. String-Free Certificate Safety Checkers & Kernel-Checked Smoke Theorems -/

def checkPtxCertAstSafe (smemLimitBytes : Nat) (maxBaseBytes : Nat := 0) :
    PtxCertAbsState → List PtxCertInstr → Bool
  | _, [] => true
  | st, ins :: rest =>
      let okHere :=
        match ins with
        | .smemMem w kind guard addrOp off =>
            checkPtxSiteSafe smemLimitBytes maxBaseBytes kind w off
              (st.evalGuardMaskExact guard) (st.evalOperand addrOp)
        | _ => true
      okHere && checkPtxCertAstSafe smemLimitBytes maxBaseBytes (stepPtxCertAbs st ins) rest

def PtxCertAstSafeSound (smemLimitBytes maxBaseBytes : Nat) (abs : PtxCertAbsState)
    (prog : List PtxCertInstr) : Prop :=
  ∀ (nm : PtxNameMap) (base : UInt32),
    base.toNat % 2 ^ abs.alignBits = 0 → base.toNat < 2 ^ 31 → base.toNat ≤ maxBaseBytes →
    ∀ (dyn : PtxWarpState), abs.Concretizes nm base dyn →
      AllPtxSitesSafe smemLimitBytes dyn (prog.map (PtxCertInstr.toPtxInstr nm))

theorem ptx_ast_safe_cert_theorem (smemLimitBytes maxBaseBytes : Nat)
    (abs : PtxCertAbsState) (prog : List PtxCertInstr)
    (hlo : 7 ≤ abs.alignBits := by decide) (hhi : abs.alignBits ≤ 31 := by decide)
    (hchk : checkPtxCertAstSafe smemLimitBytes maxBaseBytes abs prog = true) :
    PtxCertAstSafeSound smemLimitBytes maxBaseBytes abs prog := by
  induction prog generalizing abs with
  | nil => intro _ _ _ _ _ _ _; trivial
  | cons ins rest ih =>
      intro nm base halign hbase hbaseMax dyn hrel
      simp only [checkPtxCertAstSafe, Bool.and_eq_true] at hchk
      rcases hchk with ⟨hhere, hrest⟩
      simp only [List.map_cons]
      unfold AllPtxSitesSafe
      constructor
      · cases ins with
        | smemMem w kind guard addrOp off =>
            exact checkPtxSiteSafe_sound smemLimitBytes maxBaseBytes kind w off _ _ _ _ base
              (by simpa using mod_pow2_of_ge hlo halign) hbase hbaseMax
              (abs.evalGuardMaskExact_sound nm dyn base guard hrel)
              (abs.evalOperand_sound nm dyn base addrOp hrel) hhere
        | _ => trivial
      · have hbits' : (stepPtxCertAbs abs ins).alignBits = abs.alignBits :=
          stepPtxCertAbs_alignBits abs ins
        exact ih (stepPtxCertAbs abs ins) (by omega) (by omega) hrest nm base
          (by rw [hbits']; exact halign) hbase hbaseMax (stepPtxInstr dyn (ins.toPtxInstr nm))
          (stepPtxCertAbs_sound nm abs dyn base ins (by omega) halign hrel)

def checkAmdCertAstSafe (arch : AmdGpuArch) (ldsLimitBytes : Nat) (maxBaseBytes : Nat := 0) :
    AmdCertAbsState → List AmdCertInstr → Bool
  | _, [] => true
  | st, ins :: rest =>
      let okHere :=
        match ins with
        | .dsMem w kind addrOp offs _ =>
            checkAmdDsSiteSafe arch ldsLimitBytes maxBaseBytes kind w offs
              st.effExecMask (st.evalOperand addrOp)
        | _ => true
      okHere && checkAmdCertAstSafe arch ldsLimitBytes maxBaseBytes (stepAmdCertAbs st ins) rest

def AmdCertAstSafeSound (arch : AmdGpuArch) (ldsLimitBytes maxBaseBytes : Nat)
    (abs : AmdCertAbsState) (prog : List AmdCertInstr) : Prop :=
  ∀ (base : UInt32),
    base.toNat % 2 ^ abs.alignBits = 0 → base.toNat < 2 ^ 31 → base.toNat ≤ maxBaseBytes →
    ∀ (dyn : AmdWaveState), abs.Concretizes base dyn →
      AllAmdSitesSafe arch ldsLimitBytes dyn (prog.map AmdCertInstr.toAmdInstr)

theorem amd_ast_safe_cert_theorem (arch : AmdGpuArch) (ldsLimitBytes maxBaseBytes : Nat)
    (abs : AmdCertAbsState) (prog : List AmdCertInstr)
    (hlo : 8 ≤ abs.alignBits := by decide) (hhi : abs.alignBits ≤ 31 := by decide)
    (hchk : checkAmdCertAstSafe arch ldsLimitBytes maxBaseBytes abs prog = true) :
    AmdCertAstSafeSound arch ldsLimitBytes maxBaseBytes abs prog := by
  induction prog generalizing abs with
  | nil => intro _ _ _ _ _ _; trivial
  | cons ins rest ih =>
      intro base halign hbase hbaseMax dyn hrel
      simp only [checkAmdCertAstSafe, Bool.and_eq_true] at hchk
      rcases hchk with ⟨hhere, hrest⟩
      simp only [List.map_cons]
      unfold AllAmdSitesSafe
      constructor
      · cases ins with
        | dsMem w kind addrOp offs _ =>
            exact checkAmdDsSiteSafe_sound arch ldsLimitBytes maxBaseBytes kind w offs _ _ _ _ base
              (by simpa using mod_pow2_of_ge hlo halign) hbase hbaseMax
              (abs.effExecMask_mono dyn base hrel) hhere
              (abs.evalOperand_sound dyn base addrOp hrel)
        | _ => trivial
      · have hbits' : (stepAmdCertAbs abs ins).alignBits = abs.alignBits :=
          stepAmdCertAbs_alignBits abs ins
        exact ih (stepAmdCertAbs abs ins) (by omega) (by omega) hrest base
          (by rw [hbits']; exact halign) hbase hbaseMax (stepAmdInstr dyn ins.toAmdInstr)
          (stepAmdCertAbs_sound abs dyn base ins (by omega) halign hrel)

/-- Sample NVPTX store + load program verified simultaneously for bank-conflict freedom,
    48 KiB SMEM bounds safety (`base ≤ 16384`), and intra-warp byte write-race freedom. -/
def samplePtxSafeProg : List PtxCertInstr :=
  [ .mad 1 .laneId (.lit 16) (.reg 0)
  , .smemMem .b128 .store .none (.reg 1) 0
  , .smemMem .b128 .load .none (.reg 1) 0 ]

set_option maxRecDepth 8192 in
theorem samplePtxSafeProg_sound :
    PtxCertAstSafeSound 49152 16384 ((PtxCertAbsState.init 7).withBaseReg 0) samplePtxSafeProg :=
  ptx_ast_safe_cert_theorem 49152 16384 ((PtxCertAbsState.init 7).withBaseReg 0) samplePtxSafeProg
    (by decide) (by decide) (by decide)

/-- Sample AMDGPU CDNA4 store + load program verified simultaneously for 64-bank conflict freedom,
    160 KiB LDS bounds safety (`base ≤ 65536`), and intra-wavefront write-collision freedom. -/
def sampleAmdSafeProg : List AmdCertInstr :=
  [ .triOp .lshlAdd ⟨.vgpr, 3⟩ (.reg ⟨.vgpr, 0⟩) (.lit 4) (.reg ⟨.vgpr, 10⟩)
  , .dsMem .b128 .store (.reg ⟨.vgpr, 3⟩) [0] none
  , .dsMem .b128 .load (.reg ⟨.vgpr, 3⟩) [0] (some ⟨.vgpr, 4, 7⟩) ]

set_option maxRecDepth 8192 in
theorem sampleAmdSafeProg_cdna4_sound :
    AmdCertAstSafeSound .cdna4 (160 * 1024) 65536
      ((AmdCertAbsState.init 8).withBaseReg ⟨.vgpr, 10⟩) sampleAmdSafeProg :=
  amd_ast_safe_cert_theorem .cdna4 (160 * 1024) 65536
    ((AmdCertAbsState.init 8).withBaseReg ⟨.vgpr, 10⟩) sampleAmdSafeProg
    (by decide) (by decide) (by decide)


end TileCert.Isa
