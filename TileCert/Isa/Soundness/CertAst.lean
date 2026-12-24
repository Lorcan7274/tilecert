/-
  TileCert.Isa.Soundness.CertAst
  ==============================
  String-free indexed certificate ASTs (`PtxCertInstr`, `AmdCertInstr`),
  `ptx_ast_cert_theorem`, `amd_ast_cert_theorem`, and kernel-checked smoke proofs.
-/

import TileCert.Isa.Soundness.Core

namespace TileCert.Isa

open TileCert.Hardware

/-! ### 6. String-Free Indexed Certificate ASTs (`PtxCertInstr`, `AmdCertInstr`) for Fast Kernel `by decide` -/

/-! #### 6A. NVPTX String-Free Certificate AST (`Nat` Register & Predicate IDs) -/

/-- String-free NVPTX operand using `Nat` register IDs (zero `String` evaluation in `by decide`). -/
inductive PtxCertOperand where
  | reg (id : Nat)
  | lit (val : UInt32)
  | laneId
  | tidX
  | zero
  | unknown
  deriving Repr, BEq, DecidableEq

/-- String-free NVPTX predicate guard using `Nat` predicate IDs. -/
inductive PtxCertPredGuard where
  | none
  | pos (pid : Nat)
  | neg (pid : Nat)
  deriving Repr, BEq, DecidableEq

/-- String-free NVPTX certificate instruction AST for standalone `--emit-cert` proofs. -/
inductive PtxCertInstr where
  | mov (dst : Nat) (src : PtxCertOperand)
  | binOp (op : PtxBinOp) (dst : Nat) (a b : PtxCertOperand)
  | mad (dst : Nat) (a b c : PtxCertOperand)
  | lop3 (dst : Nat) (a b c : PtxCertOperand) (imm : Nat)
  | electSync (dstPred : Nat)
  | movPred (dst : Nat) (src : Nat)
  | movPredConst (dst : Nat) (val : Bool)
  | notPred (dst : Nat) (src : Nat)
  | predBinOp (op : PtxPredBinOp) (dst a b : Nat)
  | setp (op : PtxCmpOp) (signed : Bool) (dst : Nat) (dstNeg? : Option Nat) (a b : PtxCertOperand)
  | smemMem (width : AccessWidth) (kind : AccessKind) (guard : PtxCertPredGuard)
            (addr : PtxCertOperand) (offset : Int)
  | invalidate (dst : Nat)
  | nop
  deriving Repr, BEq, Inhabited

/-- Any injective mapping from `Nat` register/predicate IDs to NVPTX `String` names. -/
structure PtxNameMap where
  regName    : Nat → String
  predName   : Nat → String
  regInj     : ∀ i j, regName i = regName j → i = j
  predInj    : ∀ i j, predName i = predName j → i = j
  predNotLit : ∀ i, predName i ≠ "1" ∧ predName i ≠ "true" ∧ predName i ≠ "0" ∧ predName i ≠ "false"

def PtxCertOperand.toPtxOperand (nm : PtxNameMap) : PtxCertOperand → PtxOperand
  | .reg id  => .reg (nm.regName id)
  | .lit v   => .lit v
  | .laneId  => .laneId
  | .tidX    => .tidX
  | .zero    => .zero
  | .unknown => .unknown

def PtxCertPredGuard.toPtxPredGuard (nm : PtxNameMap) : PtxCertPredGuard → PtxPredGuard
  | .none    => .none
  | .pos pid => .pos (nm.predName pid)
  | .neg pid => .neg (nm.predName pid)

/-- Faithful embedding of a string-free `PtxCertInstr` into the full `PtxInstr` AST. -/
def PtxCertInstr.toPtxInstr (nm : PtxNameMap) : PtxCertInstr → PtxInstr
  | .mov dst src => .mov (nm.regName dst) (src.toPtxOperand nm)
  | .binOp op dst a b => .binOp op (nm.regName dst) (a.toPtxOperand nm) (b.toPtxOperand nm)
  | .mad dst a b c => .mad (nm.regName dst) (a.toPtxOperand nm) (b.toPtxOperand nm) (c.toPtxOperand nm)
  | .lop3 dst a b c imm => .lop3 (nm.regName dst) (a.toPtxOperand nm) (b.toPtxOperand nm) (c.toPtxOperand nm) imm
  | .electSync dp => .electSync (nm.predName dp)
  | .movPred dst src => .movPred (nm.predName dst) (nm.predName src)
  | .movPredConst dst val => .movPred (nm.predName dst) (if val then "1" else "0")
  | .notPred dst src => .notPred (nm.predName dst) (nm.predName src)
  | .predBinOp op dst a b => .predBinOp op (nm.predName dst) (nm.predName a) (nm.predName b)
  | .setp op sg dst dn? a b =>
      .setp op sg (nm.predName dst) (dn?.map nm.predName) (a.toPtxOperand nm) (b.toPtxOperand nm)
  | .smemMem w k g a off =>
      .smemMem "" w k (g.toPtxPredGuard nm) (a.toPtxOperand nm) off
  | .invalidate dst => .invalidate (nm.regName dst)
  | .nop => .nop

/-- String-free abstract NVPTX state (`Nat`-indexed registers and predicates). -/
structure PtxCertAbsState where
  alignBits : Nat := 7
  regs      : Nat → AbsLaneVal 32
  preds     : Nat → Option Nat

def PtxCertAbsState.init (alignBits : Nat := 7) : PtxCertAbsState := {
  alignBits := alignBits
  regs      := fun _ => .top
  preds     := fun _ => none
}

@[inline] def PtxCertAbsState.setReg (st : PtxCertAbsState) (r : Nat) (v : AbsLaneVal 32) : PtxCertAbsState :=
  { st with regs := fun k => if k == r then v else st.regs k }

@[inline] def PtxCertAbsState.setPred (st : PtxCertAbsState) (p : Nat) (m : Option Nat) : PtxCertAbsState :=
  { st with preds := fun k => if k == p then m else st.preds k }

@[inline] def PtxCertAbsState.withBaseReg (st : PtxCertAbsState) (r : Nat) : PtxCertAbsState :=
  st.setReg r (.shifted (laneVec32Const 0))

@[inline] def PtxCertAbsState.withUniformReg (st : PtxCertAbsState) (r : Nat) : PtxCertAbsState :=
  st.setReg r .uniform

@[inline] def PtxCertAbsState.evalOperand (st : PtxCertAbsState) : PtxCertOperand → AbsLaneVal 32
  | .reg id  => st.regs id
  | .lit v   => .exact (laneVec32Const v)
  | .laneId  => .exact laneVec32Id
  | .tidX    => .aligned 5 laneVec32Id
  | .zero    => .exact (laneVec32Const 0)
  | .unknown => .top

@[inline] def PtxCertAbsState.evalGuardMask (st : PtxCertAbsState) : PtxCertPredGuard → Nat
  | .none => fullWarpMask32
  | .pos p => (st.preds p).getD fullWarpMask32
  | .neg p =>
      match st.preds p with
      | some m => fullWarpMask32 ^^^ (m &&& fullWarpMask32)
      | none   => fullWarpMask32

@[inline] def PtxCertAbsState.evalGuardMaskExact (st : PtxCertAbsState) : PtxCertPredGuard → Option Nat
  | .none => some fullWarpMask32
  | .pos p => st.preds p
  | .neg p => (st.preds p).map fun m => fullWarpMask32 ^^^ (m &&& fullWarpMask32)

def PtxCertAbsState.Concretizes (nm : PtxNameMap) (base : UInt32)
    (abs : PtxCertAbsState) (dyn : PtxWarpState) : Prop :=
  (∀ r : Nat, (abs.regs r).Concretizes base (dyn.regs (nm.regName r))) ∧
  (∀ p : Nat, AbsPredConcretizes (abs.preds p) (dyn.preds (nm.predName p)))

def stepPtxCertAbs (st : PtxCertAbsState) (ins : PtxCertInstr) : PtxCertAbsState :=
  match ins with
  | .nop | .smemMem _ _ _ _ _ => st
  | .invalidate dst => st.setReg dst .top
  | .mov dst src => st.setReg dst (st.evalOperand src)
  | .binOp op dst a b =>
      st.setReg dst (evalAbsPtxBinOp st.alignBits op (st.evalOperand a) (st.evalOperand b))
  | .mad dst a b c =>
      let res := match st.evalOperand a, st.evalOperand b, st.evalOperand c with
        | .exact va, .exact vb, .exact vc   => .exact (fun l => va l * vb l + vc l)
        | .exact va, .exact vb, .shifted vc => .shifted (fun l => va l * vb l + vc l)
        | .exact va, .exact vb, .aligned kc vc => .aligned kc (fun l => va l * vb l + vc l)
        | _, _, _ => .top
      st.setReg dst res
  | .lop3 dst a b c imm =>
      let res := match st.evalOperand a, st.evalOperand b, st.evalOperand c with
        | .exact va, .exact vb, .exact vc => .exact (fun l => evalPtxLop3U32 (va l) (vb l) (vc l) imm)
        | _, _, _ => .top
      st.setReg dst res
  | .electSync dp => st.setPred dp (some 1)
  | .movPred dst src => st.setPred dst (st.preds src)
  | .movPredConst dst val => st.setPred dst (some (if val then fullWarpMask32 else 0))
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

/-- Fast string-free executable verifier for `List PtxCertInstr` (zero `String` ops in `by decide`). -/
def checkPtxCertAstBcf : PtxCertAbsState → List PtxCertInstr → Bool
  | _, [] => true
  | st, ins :: rest =>
      let okHere :=
        match ins with
        | .smemMem w kind guard addrOp off =>
            checkPtxSiteOk kind w off (st.evalGuardMaskExact guard) (st.evalOperand addrOp)
        | _ => true
      okHere && checkPtxCertAstBcf (stepPtxCertAbs st ins) rest

private theorem PtxCertAbsState.concretizes_setReg {nm : PtxNameMap} {base : UInt32}
    {abs : PtxCertAbsState} {dyn : PtxWarpState}
    (h : abs.Concretizes nm base dyn) (r : Nat) (v : AbsLaneVal 32) (dv : Option LaneVec32)
    (hv : v.Concretizes base dv) :
    (abs.setReg r v).Concretizes nm base (dyn.setReg (nm.regName r) dv) := by
  refine ⟨fun k => ?_, h.2⟩
  unfold PtxCertAbsState.setReg PtxWarpState.setReg
  dsimp only
  by_cases hkr : k = r
  · subst hkr; simp [hv]
  · have hne : nm.regName k ≠ nm.regName r := fun heq => hkr (nm.regInj k r heq)
    have hb1 : (k == r) = false := beq_eq_false_iff_ne.mpr hkr
    have hb2 : (nm.regName k == nm.regName r) = false := beq_eq_false_iff_ne.mpr hne
    simp [hb1, hb2, h.1 k]

private theorem PtxCertAbsState.concretizes_setPred {nm : PtxNameMap} {base : UInt32}
    {abs : PtxCertAbsState} {dyn : PtxWarpState}
    (h : abs.Concretizes nm base dyn) (p : Nat) (m dm : Option Nat)
    (hm : AbsPredConcretizes m dm) :
    (abs.setPred p m).Concretizes nm base (dyn.setPred (nm.predName p) dm) := by
  refine ⟨h.1, fun k => ?_⟩
  unfold PtxCertAbsState.setPred PtxWarpState.setPred
  dsimp only
  by_cases hkp : k = p
  · subst hkp; simp [hm]
  · have hne : nm.predName k ≠ nm.predName p := fun heq => hkp (nm.predInj k p heq)
    have hb1 : (k == p) = false := beq_eq_false_iff_ne.mpr hkp
    have hb2 : (nm.predName k == nm.predName p) = false := beq_eq_false_iff_ne.mpr hne
    simp [hb1, hb2, h.2 k]

theorem PtxCertAbsState.evalOperand_sound (nm : PtxNameMap) (abs : PtxCertAbsState)
    (dyn : PtxWarpState) (base : UInt32) (op : PtxCertOperand)
    (h : abs.Concretizes nm base dyn) :
    (abs.evalOperand op).Concretizes base (dyn.evalOperand (op.toPtxOperand nm)) := by
  cases op with
  | reg id => exact h.1 id
  | lit _ => intro _; rfl
  | laneId => intro _; rfl
  | tidX =>
      refine ⟨by decide, dyn.warpX * 32, ?_, fun _ => rfl⟩
      have h32 : (32 : UInt32).toNat = 32 := rfl
      rw [UInt32.toNat_mul, h32]
      omega
  | zero => intro _; rfl
  | unknown => trivial

theorem PtxCertAbsState.evalGuardMask_mono (nm : PtxNameMap) (abs : PtxCertAbsState)
    (dyn : PtxWarpState) (base : UInt32) (guard : PtxCertPredGuard)
    (h : abs.Concretizes nm base dyn) :
    ∀ l : Fin 32, laneActive32 (dyn.evalGuardMask (guard.toPtxPredGuard nm)) l = true →
      laneActive32 (abs.evalGuardMask guard) l = true := by
  intro l hl
  cases guard with
  | none => exact hl
  | pos p =>
      have hp := h.2 p
      dsimp only [PtxCertAbsState.evalGuardMask]
      dsimp only [PtxCertPredGuard.toPtxPredGuard, PtxWarpState.evalGuardMask] at hl
      cases ha : abs.preds p with
      | none => simp only [Option.getD_none]; exact laneActive32_full l
      | some m =>
          rw [ha] at hp
          cases hd : dyn.preds (nm.predName p) with
          | none => rw [hd] at hp; exact False.elim hp
          | some m' => rw [hd] at hp hl; subst hp; exact hl
  | neg p =>
      have hp := h.2 p
      dsimp only [PtxCertAbsState.evalGuardMask]
      dsimp only [PtxCertPredGuard.toPtxPredGuard, PtxWarpState.evalGuardMask] at hl
      cases ha : abs.preds p with
      | none => exact laneActive32_full l
      | some m =>
          rw [ha] at hp
          cases hd : dyn.preds (nm.predName p) with
          | none => rw [hd] at hp; exact False.elim hp
          | some m' => rw [hd] at hp hl; subst hp; exact hl

theorem PtxCertAbsState.evalGuardMaskExact_sound (nm : PtxNameMap) (abs : PtxCertAbsState)
    (dyn : PtxWarpState) (base : UInt32) (guard : PtxCertPredGuard)
    (h : abs.Concretizes nm base dyn) :
    ∀ m, abs.evalGuardMaskExact guard = some m →
      ∀ l : Fin 32, laneActive32 (dyn.evalGuardMask (guard.toPtxPredGuard nm)) l = laneActive32 m l := by
  intro m hm l
  cases guard with
  | none =>
      simp only [PtxCertAbsState.evalGuardMaskExact, Option.some.injEq] at hm
      subst hm; rfl
  | pos p =>
      have hp := h.2 p
      dsimp only [PtxCertAbsState.evalGuardMaskExact] at hm
      rw [hm] at hp
      cases hd : dyn.preds (nm.predName p) with
      | none => rw [hd] at hp; exact False.elim hp
      | some m' =>
          rw [hd] at hp; subst hp
          simp [PtxCertPredGuard.toPtxPredGuard, PtxWarpState.evalGuardMask, hd]
  | neg p =>
      have hp := h.2 p
      dsimp only [PtxCertAbsState.evalGuardMaskExact] at hm
      cases ha : abs.preds p with
      | none => rw [ha] at hm; cases hm
      | some ma =>
          rw [ha] at hm hp
          simp only [Option.map_some, Option.some.injEq] at hm
          subst hm
          cases hd : dyn.preds (nm.predName p) with
          | none => rw [hd] at hp; exact False.elim hp
          | some m' =>
              rw [hd] at hp; subst hp
              simp [PtxCertPredGuard.toPtxPredGuard, PtxWarpState.evalGuardMask, hd]

theorem stepPtxCertAbs_alignBits (st : PtxCertAbsState) (ins : PtxCertInstr) :
    (stepPtxCertAbs st ins).alignBits = st.alignBits := by
  cases ins <;> dsimp [stepPtxCertAbs]
  all_goals first
    | rfl
    | (split <;> rfl)
    | (split <;> first | rfl | (split <;> rfl))

theorem stepPtxCertAbs_sound (nm : PtxNameMap) (abs : PtxCertAbsState) (dyn : PtxWarpState)
    (base : UInt32) (ins : PtxCertInstr)
    (hbits : abs.alignBits ≤ 32)
    (halign : base.toNat % 2 ^ abs.alignBits = 0)
    (hrel : abs.Concretizes nm base dyn) :
    (stepPtxCertAbs abs ins).Concretizes nm base (stepPtxInstr dyn (ins.toPtxInstr nm)) := by
  cases ins with
  | nop | smemMem _ _ _ _ _ => exact hrel
  | invalidate dst =>
      exact PtxCertAbsState.concretizes_setReg hrel dst .top none trivial
  | mov dst src =>
      exact PtxCertAbsState.concretizes_setReg hrel dst _ _
        (abs.evalOperand_sound nm dyn base src hrel)
  | binOp op dst a b =>
      have ha := abs.evalOperand_sound nm dyn base a hrel
      have hb := abs.evalOperand_sound nm dyn base b hrel
      dsimp only [stepPtxCertAbs, PtxCertInstr.toPtxInstr, stepPtxInstr]
      cases hda : dyn.evalOperand (a.toPtxOperand nm) <;>
      cases hdb : dyn.evalOperand (b.toPtxOperand nm) <;>
      (rw [hda] at ha; rw [hdb] at hb;
       exact PtxCertAbsState.concretizes_setReg hrel dst _ _
         (evalAbsPtxBinOp_sound abs.alignBits op _ _ _ _ base hbits halign ha hb))
  | mad dst a b c =>
      have ha := abs.evalOperand_sound nm dyn base a hrel
      have hb := abs.evalOperand_sound nm dyn base b hrel
      have hc := abs.evalOperand_sound nm dyn base c hrel
      dsimp only [stepPtxCertAbs, PtxCertInstr.toPtxInstr, stepPtxInstr]
      cases hea : abs.evalOperand a <;> cases heb : abs.evalOperand b <;> cases hec : abs.evalOperand c
      all_goals try (cases dyn.evalOperand (a.toPtxOperand nm) <;> cases dyn.evalOperand (b.toPtxOperand nm) <;> cases dyn.evalOperand (c.toPtxOperand nm) <;>
        exact PtxCertAbsState.concretizes_setReg hrel dst .top _ trivial)
      · rw [hea] at ha; rw [heb] at hb; rw [hec] at hc
        rw [abs_exact_eq ha, abs_exact_eq hb, abs_exact_eq hc]
        exact PtxCertAbsState.concretizes_setReg hrel dst _ _ (fun _ => rfl)
      · rw [hea] at ha; rw [heb] at hb; rw [hec] at hc
        rw [abs_exact_eq ha, abs_exact_eq hb, abs_shifted_eq hc]
        exact PtxCertAbsState.concretizes_setReg hrel dst _ _ (fun l => (uint32_add_assoc _ _ base).symm)
      · rw [hea] at ha; rw [heb] at hb; rw [hec] at hc
        rw [abs_exact_eq ha, abs_exact_eq hb]
        cases hdc : dyn.evalOperand (c.toPtxOperand nm) with
        | none => rw [hdc] at hc; exact False.elim hc
        | some dc =>
            rw [hdc] at hc
            rcases hc with ⟨hkc, uc, hucAl, huc⟩
            exact PtxCertAbsState.concretizes_setReg hrel dst _ _
              ⟨hkc, uc, hucAl, fun l => by dsimp only; rw [huc l, ← uint32_add_assoc]⟩
  | lop3 dst a b c imm =>
      have ha := abs.evalOperand_sound nm dyn base a hrel
      have hb := abs.evalOperand_sound nm dyn base b hrel
      have hc := abs.evalOperand_sound nm dyn base c hrel
      dsimp only [stepPtxCertAbs, PtxCertInstr.toPtxInstr, stepPtxInstr]
      cases hea : abs.evalOperand a <;> cases heb : abs.evalOperand b <;> cases hec : abs.evalOperand c
      all_goals try (cases dyn.evalOperand (a.toPtxOperand nm) <;> cases dyn.evalOperand (b.toPtxOperand nm) <;> cases dyn.evalOperand (c.toPtxOperand nm) <;>
        exact PtxCertAbsState.concretizes_setReg hrel dst .top _ trivial)
      rw [hea] at ha; rw [heb] at hb; rw [hec] at hc
      rw [abs_exact_eq ha, abs_exact_eq hb, abs_exact_eq hc]
      exact PtxCertAbsState.concretizes_setReg hrel dst _ _ (fun _ => rfl)
  | electSync dp =>
      exact PtxCertAbsState.concretizes_setPred hrel dp (some 1) (some 1) rfl
  | movPred dst src =>
      dsimp only [stepPtxCertAbs, PtxCertInstr.toPtxInstr, stepPtxInstr]
      rcases nm.predNotLit src with ⟨hn1, hnt, hn0, hnf⟩
      have hb1 : (nm.predName src == "1") = false := beq_eq_false_iff_ne.mpr hn1
      have hbt : (nm.predName src == "true") = false := beq_eq_false_iff_ne.mpr hnt
      have hb0 : (nm.predName src == "0") = false := beq_eq_false_iff_ne.mpr hn0
      have hbf : (nm.predName src == "false") = false := beq_eq_false_iff_ne.mpr hnf
      simp only [hb1, hbt, hb0, hbf, Bool.or_false, Bool.false_eq_true, ite_false]
      exact PtxCertAbsState.concretizes_setPred hrel dst _ _ (hrel.2 src)
  | movPredConst dst val =>
      dsimp only [stepPtxCertAbs, PtxCertInstr.toPtxInstr, stepPtxInstr]
      cases val <;> exact PtxCertAbsState.concretizes_setPred hrel dst _ _ rfl
  | notPred dst src =>
      dsimp only [stepPtxCertAbs, PtxCertInstr.toPtxInstr, stepPtxInstr]
      have hs := hrel.2 src
      cases ha : abs.preds src with
      | none => cases dyn.preds (nm.predName src) <;> exact PtxCertAbsState.concretizes_setPred hrel dst none _ trivial
      | some m => rw [ha] at hs; rw [abs_pred_some_eq hs]; exact PtxCertAbsState.concretizes_setPred hrel dst _ _ rfl
  | predBinOp op dst a b =>
      dsimp only [stepPtxCertAbs, PtxCertInstr.toPtxInstr, stepPtxInstr]
      have ha := hrel.2 a; have hb := hrel.2 b
      cases hpa : abs.preds a <;> cases hpb : abs.preds b
      all_goals try (cases dyn.preds (nm.predName a) <;> cases dyn.preds (nm.predName b) <;>
        exact PtxCertAbsState.concretizes_setPred hrel dst none _ trivial)
      rw [hpa] at ha; rw [hpb] at hb; rw [abs_pred_some_eq ha, abs_pred_some_eq hb]
      exact PtxCertAbsState.concretizes_setPred hrel dst _ _ rfl
  | setp op signed dst dstNeg? a b =>
      have ha := abs.evalOperand_sound nm dyn base a hrel
      have hb := abs.evalOperand_sound nm dyn base b hrel
      dsimp only [stepPtxCertAbs, PtxCertInstr.toPtxInstr, stepPtxInstr]
      have hdrop : ∀ (da db : Option LaneVec32),
          (match dstNeg? with | some dn => (abs.setPred dst none).setPred dn none | none => abs.setPred dst none).Concretizes nm base
            (match da, db with
             | some va, some vb =>
                 let m := evalPtxCmpMask32 op signed va vb
                 let st1 := dyn.setPred (nm.predName dst) (some m)
                 match dstNeg?.map nm.predName with | some dn => st1.setPred dn (some (fullWarpMask32 ^^^ (m &&& fullWarpMask32))) | none => st1
             | _, _ =>
                 let st1 := dyn.setPred (nm.predName dst) none
                 match dstNeg?.map nm.predName with | some dn => st1.setPred dn none | none => st1) := by
        intro da db
        cases da with
        | none =>
            have h1 := PtxCertAbsState.concretizes_setPred hrel dst none none trivial
            cases dstNeg? with
            | none => exact h1
            | some dn => exact PtxCertAbsState.concretizes_setPred h1 dn none none trivial
        | some va =>
            cases db with
            | none =>
                have h1 := PtxCertAbsState.concretizes_setPred hrel dst none none trivial
                cases dstNeg? with
                | none => exact h1
                | some dn => exact PtxCertAbsState.concretizes_setPred h1 dn none none trivial
            | some vb =>
                let m := evalPtxCmpMask32 op signed va vb
                have h1 := PtxCertAbsState.concretizes_setPred hrel dst none (some m) trivial
                cases dstNeg? with
                | none => exact h1
                | some dn => exact PtxCertAbsState.concretizes_setPred h1 dn none (some (fullWarpMask32 ^^^ (m &&& fullWarpMask32))) trivial
      cases hea : abs.evalOperand a <;> cases heb : abs.evalOperand b
      all_goals try exact hdrop _ _
      rename_i va vb
      rw [hea] at ha; rw [heb] at hb; rw [abs_exact_eq ha, abs_exact_eq hb]
      let m := evalPtxCmpMask32 op signed va vb
      have h1 := PtxCertAbsState.concretizes_setPred hrel dst (some m) (some m) rfl
      cases dstNeg? with
      | none => exact h1
      | some dn => exact PtxCertAbsState.concretizes_setPred h1 dn (some _) (some _) rfl

/-- End-to-end semantic soundness specification for a string-free NVPTX certificate AST:
    for EVERY injective register/predicate naming `nm`, EVERY `2^alignBits`-aligned runtime
    base offset `base < 2^31`, and EVERY concretizing `PtxWarpState`, EVERY `smemMem` site
    reached during exact 32-lane NVPTX execution satisfies `MaskedBankConflictFree`. -/
def PtxCertAstSound (abs : PtxCertAbsState) (prog : List PtxCertInstr) : Prop :=
  ∀ (nm : PtxNameMap) (base : UInt32),
    base.toNat % 2 ^ abs.alignBits = 0 → base.toNat < 2 ^ 31 →
    ∀ (dyn : PtxWarpState), abs.Concretizes nm base dyn →
      AllPtxSitesBcf dyn (prog.map (PtxCertInstr.toPtxInstr nm))

/-- **One-Line Certificate Theorem Wrapper (`ptx_ast_cert_theorem`, for `--emit-cert`):**
    Proves `PtxCertAstSound abs prog` via kernel-checked `by decide` with ZERO `String` ops. -/
theorem ptx_ast_cert_theorem (abs : PtxCertAbsState) (prog : List PtxCertInstr)
    (hlo : 7 ≤ abs.alignBits := by decide) (hhi : abs.alignBits ≤ 31 := by decide)
    (hchk : checkPtxCertAstBcf abs prog = true) :
    PtxCertAstSound abs prog := by
  induction prog generalizing abs with
  | nil => intro _ _ _ _ _ _; trivial
  | cons ins rest ih =>
      intro nm base halign hbase dyn hrel
      simp only [checkPtxCertAstBcf, Bool.and_eq_true] at hchk
      rcases hchk with ⟨hhere, hrest⟩
      simp only [List.map_cons]
      unfold AllPtxSitesBcf
      constructor
      · cases ins with
        | smemMem w kind guard addrOp off =>
            exact checkPtxSiteBcf_sound kind w off _ _ _ _ base
              (by simpa using mod_pow2_of_ge hlo halign) hbase
              (abs.evalGuardMaskExact_sound nm dyn base guard hrel)
              (abs.evalOperand_sound nm dyn base addrOp hrel) hhere
        | _ => trivial
      · have hbits' : (stepPtxCertAbs abs ins).alignBits = abs.alignBits :=
          stepPtxCertAbs_alignBits abs ins
        exact ih (stepPtxCertAbs abs ins) (by omega) (by omega) hrest nm base
          (by rw [hbits']; exact halign) hbase (stepPtxInstr dyn (ins.toPtxInstr nm))
          (stepPtxCertAbs_sound nm abs dyn base ins (by omega) halign hrel)

/-! #### 6B. AMDGPU String-Free Certificate AST (CDNA3 & CDNA4) -/

/-- String-free AMDGPU certificate instruction AST (zero `String` fields or ops in `by decide`). -/
inductive AmdCertInstr where
  | mbcntLo (dst : AmdReg)
  | mbcntHi (dst : AmdReg) (src2 : AmdOperand)
  | mov (dst : AmdReg) (src : AmdOperand)
  | readfirstlane (dst : AmdReg) (src : AmdOperand)
  | binOp (op : AmdBinOp) (dst : AmdReg) (a b : AmdOperand)
  | triOp (op : AmdTriOp) (dst : AmdReg) (a b c : AmdOperand)
  | cmpxExec (op : AmdCmpOp) (signed : Bool) (a b : AmdOperand)
  | movExecHalf (isHi : Bool) (val : UInt32)
  | dsMem (width : AmdLdsWidth) (kind : AccessKind)
          (addr : AmdOperand) (offsets : List Nat) (dstInv? : Option AmdRegRange)
  | invalidate (rng : AmdRegRange)
  | nop
  deriving Repr, BEq, Inhabited

/-- Faithful embedding of `AmdCertInstr` into the full `AmdInstr` AST. -/
def AmdCertInstr.toAmdInstr : AmdCertInstr → AmdInstr
  | .mbcntLo dst              => .mbcntLo dst
  | .mbcntHi dst src2         => .mbcntHi dst src2
  | .mov dst src              => .mov dst src
  | .readfirstlane dst src    => .readfirstlane dst src
  | .binOp op dst a b         => .binOp op dst a b
  | .triOp op dst a b c       => .triOp op dst a b c
  | .cmpxExec op sg a b       => .cmp true op sg "exec" a b
  | .movExecHalf isHi val     => .movExecHalf isHi val
  | .dsMem w k a offs inv?    => .dsMem "" w k a offs inv?
  | .invalidate rng           => .invalidate rng
  | .nop                      => .nop

/-- String-free abstract 64-lane AMDGPU state (`Nat`-indexed VGPRs/SGPRs + `Option Nat` `EXEC`). -/
structure AmdCertAbsState where
  alignBits : Nat := 8
  vregs     : Nat → AbsLaneVal 64
  sregs     : Nat → AbsLaneVal 64
  execMask  : Option Nat

def AmdCertAbsState.init (alignBits : Nat := 8) : AmdCertAbsState := {
  alignBits := alignBits
  vregs     := fun i =>
    if i == 0 then .exact laneVecId
    else if i == 1 || i == 2 then .exact (laneVecConst 0)
    else .top
  sregs     := fun _ => .top
  execMask  := some fullWaveMask64
}

@[inline] def AmdCertAbsState.getReg (st : AmdCertAbsState) (r : AmdReg) : AbsLaneVal 64 :=
  match r.kind with
  | .vgpr => st.vregs r.idx
  | .sgpr => st.sregs r.idx

@[inline] def AmdCertAbsState.setReg (st : AmdCertAbsState) (r : AmdReg) (v : AbsLaneVal 64) : AmdCertAbsState :=
  match r.kind with
  | .vgpr => { st with vregs := fun i => if i == r.idx then v else st.vregs i }
  | .sgpr => { st with sregs := fun i => if i == r.idx then v else st.sregs i }

@[inline] def AmdCertAbsState.invRange (st : AmdCertAbsState) (rng : AmdRegRange) : AmdCertAbsState :=
  match rng.kind with
  | .vgpr => { st with vregs := fun i => if rng.lo ≤ i && i ≤ rng.hi then .top else st.vregs i }
  | .sgpr => { st with sregs := fun i => if rng.lo ≤ i && i ≤ rng.hi then .top else st.sregs i }

@[inline] def AmdCertAbsState.withBaseReg (st : AmdCertAbsState) (r : AmdReg) : AmdCertAbsState :=
  st.setReg r (.shifted (laneVecConst 0))

@[inline] def AmdCertAbsState.evalOperand (st : AmdCertAbsState) : AmdOperand → AbsLaneVal 64
  | .reg r    => st.getReg r
  | .lit v    => .exact (laneVecConst v)
  | .execHalf => .exact (laneVecConst 0xFFFFFFFF)
  | .unknown  => .top

@[inline] def AmdCertAbsState.effExecMask (st : AmdCertAbsState) : Nat :=
  st.execMask.getD fullWaveMask64

def AmdCertAbsState.Concretizes (base : UInt32) (abs : AmdCertAbsState) (dyn : AmdWaveState) : Prop :=
  (∀ i : Nat, (abs.vregs i).Concretizes base (dyn.vregs i)) ∧
  (∀ i : Nat, (abs.sregs i).Concretizes base (dyn.sregs i)) ∧
  (match abs.execMask with
   | some m => ∀ l : Fin 64, laneActive64 dyn.execMask l = true → laneActive64 m l = true
   | none   => True)

def stepAmdCertAbs (st : AmdCertAbsState) (ins : AmdCertInstr) : AmdCertAbsState :=
  match ins with
  | .nop => st
  | .mbcntLo dst =>
      st.setReg dst (.exact fun l => UInt32.ofNat (min l.val 32))
  | .mbcntHi dst src2 =>
      match st.evalOperand src2 with
      | .exact v2   => st.setReg dst (.exact fun l => v2 l + UInt32.ofNat (l.val - 32))
      | .shifted v2 => st.setReg dst (.shifted fun l => v2 l + UInt32.ofNat (l.val - 32))
      | .aligned _ _ | .uniform | .top => st.setReg dst .top
  | .mov dst src => st.setReg dst (st.evalOperand src)
  | .readfirstlane dst src =>
      match st.evalOperand src with
      | .exact v   => st.setReg dst (.exact (laneVecConst (v ⟨0, by decide⟩)))
      | .shifted v => st.setReg dst (.shifted (laneVecConst (v ⟨0, by decide⟩)))
      | .aligned _ _ | .uniform | .top => st.setReg dst .top
  | .binOp op dst a b =>
      st.setReg dst (evalAbsAmdBinOp st.alignBits op (st.evalOperand a) (st.evalOperand b))
  | .triOp op dst a b c =>
      st.setReg dst (evalAbsAmdTriOp op (st.evalOperand a) (st.evalOperand b) (st.evalOperand c))
  | .cmpxExec op signed a b =>
      match st.execMask, st.evalOperand a, st.evalOperand b with
      | some em, .exact va, .exact vb =>
          { st with execMask := some (em &&& evalCmpMask64 op signed va vb) }
      | _, _, _ => { st with execMask := none }
  | .movExecHalf isHi val =>
      match st.execMask with
      | some em =>
          let lo32 := em &&& 0xFFFFFFFF
          let hi32 := (em >>> 32) &&& 0xFFFFFFFF
          let newE := if isHi then lo32 ||| (val.toNat <<< 32) else val.toNat ||| (hi32 <<< 32)
          { st with execMask := some newE }
      | none => st
  | .dsMem _ kind _ _ dstInv? =>
      match kind, dstInv? with
      | .load, some rng | .atomic, some rng => st.invRange rng
      | _, _ => st
  | .invalidate rng => st.invRange rng

/-- Fast string-free executable verifier for `List AmdCertInstr` (zero `String` ops in `by decide`). -/
def checkAmdCertAstBcf (arch : AmdGpuArch) : AmdCertAbsState → List AmdCertInstr → Bool
  | _, [] => true
  | st, ins :: rest =>
      let okHere :=
        match ins with
        | .dsMem w kind addrOp offs _ =>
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
                  | .aligned _ _ | .uniform | .top => false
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
                  | .aligned _ _ | .uniform | .top => false
        | _ => true
      okHere && checkAmdCertAstBcf arch (stepAmdCertAbs st ins) rest

theorem AmdCertAbsState.evalOperand_sound (abs : AmdCertAbsState) (dyn : AmdWaveState)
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

theorem AmdCertAbsState.effExecMask_mono (abs : AmdCertAbsState) (dyn : AmdWaveState)
    (base : UInt32) (h : abs.Concretizes base dyn) :
    ∀ l : Fin 64, laneActive64 dyn.execMask l = true →
      laneActive64 abs.effExecMask l = true := by
  intro l hl
  have hm := h.2.2
  unfold AmdCertAbsState.effExecMask
  cases hem : abs.execMask with
  | none => simp only [Option.getD_none]; exact laneActive64_full l
  | some m => rw [hem] at hm; exact hm l hl

private theorem AmdCertAbsState.concretizes_setReg {base : UInt32} {abs : AmdCertAbsState}
    {dyn : AmdWaveState} (h : abs.Concretizes base dyn) (r : AmdReg)
    (v : AbsLaneVal 64) (dv : Option LaneVec64) (hv : v.Concretizes base dv) :
    (abs.setReg r v).Concretizes base (dyn.setReg r dv) := by
  cases r with
  | mk kind idx =>
      cases kind with
      | vgpr =>
          refine ⟨fun i => ?_, h.2.1, h.2.2⟩
          dsimp only [AmdCertAbsState.setReg, AmdWaveState.setReg]
          by_cases hi : (i == idx) = true
          · simp [hi, hv]
          · simp [hi, h.1 i]
      | sgpr =>
          refine ⟨h.1, fun i => ?_, h.2.2⟩
          dsimp only [AmdCertAbsState.setReg, AmdWaveState.setReg]
          by_cases hi : (i == idx) = true
          · simp [hi, hv]
          · simp [hi, h.2.1 i]

private theorem AmdCertAbsState.concretizes_invRange {base : UInt32} {abs : AmdCertAbsState}
    {dyn : AmdWaveState} (h : abs.Concretizes base dyn) (rng : AmdRegRange) :
    (abs.invRange rng).Concretizes base (dyn.invRange rng) := by
  cases rng with
  | mk kind lo hi =>
      cases kind with
      | vgpr =>
          refine ⟨fun i => ?_, h.2.1, h.2.2⟩
          dsimp only [AmdCertAbsState.invRange, AmdWaveState.invRange]
          by_cases hr : (lo ≤ i && i ≤ hi) = true
          · simp [hr, AbsLaneVal.Concretizes]
          · simp [hr, h.1 i]
      | sgpr =>
          refine ⟨h.1, fun i => ?_, h.2.2⟩
          dsimp only [AmdCertAbsState.invRange, AmdWaveState.invRange]
          by_cases hr : (lo ≤ i && i ≤ hi) = true
          · simp [hr, AbsLaneVal.Concretizes]
          · simp [hr, h.2.1 i]

private theorem AmdCertAbsState.setReg_alignBits (st : AmdCertAbsState) (r : AmdReg)
    (v : AbsLaneVal 64) : (st.setReg r v).alignBits = st.alignBits := by
  cases r with
  | mk kind _ => cases kind <;> rfl

private theorem AmdCertAbsState.invRange_alignBits (st : AmdCertAbsState) (rng : AmdRegRange) :
    (st.invRange rng).alignBits = st.alignBits := by
  cases rng with
  | mk kind _ _ => cases kind <;> rfl

theorem stepAmdCertAbs_alignBits (st : AmdCertAbsState) (ins : AmdCertInstr) :
    (stepAmdCertAbs st ins).alignBits = st.alignBits := by
  cases ins <;> dsimp only [stepAmdCertAbs]
  all_goals repeat split
  all_goals first
    | rfl
    | exact AmdCertAbsState.setReg_alignBits _ _ _
    | exact AmdCertAbsState.invRange_alignBits _ _

theorem stepAmdCertAbs_sound (abs : AmdCertAbsState) (dyn : AmdWaveState)
    (base : UInt32) (ins : AmdCertInstr)
    (hbits : abs.alignBits ≤ 32)
    (halign : base.toNat % 2 ^ abs.alignBits = 0)
    (hrel : abs.Concretizes base dyn) :
    (stepAmdCertAbs abs ins).Concretizes base (stepAmdInstr dyn ins.toAmdInstr) := by
  cases ins with
  | nop => exact hrel
  | mbcntLo dst =>
      exact AmdCertAbsState.concretizes_setReg hrel dst _ _ (fun _ => rfl)
  | mbcntHi dst src2 =>
      have hs := abs.evalOperand_sound dyn base src2 hrel
      dsimp only [stepAmdCertAbs, AmdCertInstr.toAmdInstr, stepAmdInstr]
      cases hea : abs.evalOperand src2 with
      | top | uniform | aligned _ _ => cases dyn.evalOperand src2 <;> exact AmdCertAbsState.concretizes_setReg hrel dst .top _ trivial
      | exact v2 => rw [hea] at hs; rw [abs_exact_eq hs]; exact AmdCertAbsState.concretizes_setReg hrel dst _ _ (fun _ => rfl)
      | shifted v2 =>
          rw [hea] at hs; rw [abs_shifted_eq hs]
          exact AmdCertAbsState.concretizes_setReg hrel dst _ _ (fun l => by dsimp only; rw [uint32_add_assoc, uint32_add_comm base, ← uint32_add_assoc])
  | mov dst src =>
      exact AmdCertAbsState.concretizes_setReg hrel dst _ _ (abs.evalOperand_sound dyn base src hrel)
  | readfirstlane dst src =>
      have hs := abs.evalOperand_sound dyn base src hrel
      dsimp only [stepAmdCertAbs, AmdCertInstr.toAmdInstr, stepAmdInstr]
      cases hea : abs.evalOperand src with
      | top | uniform | aligned _ _ => cases dyn.evalOperand src <;> exact AmdCertAbsState.concretizes_setReg hrel dst .top _ trivial
      | exact v => rw [hea] at hs; rw [abs_exact_eq hs]; exact AmdCertAbsState.concretizes_setReg hrel dst _ _ (fun _ => rfl)
      | shifted v => rw [hea] at hs; rw [abs_shifted_eq hs]; exact AmdCertAbsState.concretizes_setReg hrel dst _ _ (fun _ => rfl)
  | binOp op dst a b =>
      have ha := abs.evalOperand_sound dyn base a hrel
      have hb := abs.evalOperand_sound dyn base b hrel
      dsimp only [stepAmdCertAbs, AmdCertInstr.toAmdInstr, stepAmdInstr]
      cases hda : dyn.evalOperand a <;> cases hdb : dyn.evalOperand b <;>
      (rw [hda] at ha; rw [hdb] at hb;
       exact AmdCertAbsState.concretizes_setReg hrel dst _ _
         (evalAbsAmdBinOp_sound abs.alignBits op _ _ _ _ base hbits halign ha hb))
  | triOp op dst a b c =>
      have ha := abs.evalOperand_sound dyn base a hrel
      have hb := abs.evalOperand_sound dyn base b hrel
      have hc := abs.evalOperand_sound dyn base c hrel
      dsimp only [stepAmdCertAbs, AmdCertInstr.toAmdInstr, stepAmdInstr]
      cases hda : dyn.evalOperand a <;> cases hdb : dyn.evalOperand b <;> cases hdc : dyn.evalOperand c <;>
      (rw [hda] at ha; rw [hdb] at hb; rw [hdc] at hc;
       exact AmdCertAbsState.concretizes_setReg hrel dst _ _
         (evalAbsAmdTriOp_sound op _ _ _ _ _ _ base ha hb hc))
  | cmpxExec op signed a b =>
      have ha := abs.evalOperand_sound dyn base a hrel
      have hb := abs.evalOperand_sound dyn base b hrel
      have hm := hrel.2.2
      dsimp only [stepAmdCertAbs, AmdCertInstr.toAmdInstr, stepAmdInstr]
      have hne : (("exec" : String) != "exec") = false := by decide
      simp only [hne, Bool.false_eq_true, ite_true, ite_false]
      cases hem : abs.execMask with
      | none =>
          cases dyn.evalOperand a <;> cases dyn.evalOperand b <;>
          exact ⟨hrel.1, hrel.2.1, trivial⟩
      | some em =>
          rw [hem] at hm
          cases hea : abs.evalOperand a <;> cases heb : abs.evalOperand b
          all_goals try (cases dyn.evalOperand a <;> cases dyn.evalOperand b <;> exact ⟨hrel.1, hrel.2.1, trivial⟩)
          rw [hea] at ha; rw [heb] at hb; rw [abs_exact_eq ha, abs_exact_eq hb]
          refine ⟨hrel.1, hrel.2.1, ?_⟩
          intro l hl
          unfold laneActive64 at hl ⊢
          rw [Nat.testBit_and, Bool.and_eq_true] at hl ⊢
          exact ⟨hm l hl.1, hl.2⟩
  | movExecHalf isHi val =>
      have hm := hrel.2.2
      dsimp only [stepAmdCertAbs, AmdCertInstr.toAmdInstr, stepAmdInstr]
      cases hem : abs.execMask with
      | none =>
          refine ⟨hrel.1, hrel.2.1, ?_⟩
          dsimp only; rw [hem]; trivial
      | some em =>
          rw [hem] at hm
          refine ⟨hrel.1, hrel.2.1, ?_⟩
          intro l hl
          cases isHi with
          | true =>
              simp only [ite_true] at hl ⊢
              unfold laneActive64 at hl ⊢
              rw [Nat.testBit_or, Bool.or_eq_true] at hl ⊢
              rcases hl with hlo | hhi
              · left
                rw [Nat.testBit_and, Bool.and_eq_true] at hlo ⊢
                exact ⟨hm l hlo.1, hlo.2⟩
              · right; exact hhi
          | false =>
              simp only [Bool.false_eq_true, ite_false] at hl ⊢
              unfold laneActive64 at hl ⊢
              rw [Nat.testBit_or, Bool.or_eq_true] at hl ⊢
              rcases hl with hlo | hhi
              · left; exact hlo
              · right
                rw [Nat.testBit_shiftLeft, Bool.and_eq_true] at hhi ⊢
                refine ⟨hhi.1, ?_⟩
                rw [Nat.testBit_and, Bool.and_eq_true] at hhi ⊢
                refine ⟨?_, hhi.2.2⟩
                rw [Nat.testBit_shiftRight] at hhi ⊢
                have hge : 32 ≤ l.val := decide_eq_true_eq.mp hhi.1
                have heq : 32 + (l.val - 32) = l.val := by omega
                rw [heq] at hhi ⊢
                exact hm l hhi.2.1
  | dsMem _ kind _ _ dstInv? =>
      dsimp only [stepAmdCertAbs, AmdCertInstr.toAmdInstr, stepAmdInstr]
      cases kind with
      | store => exact hrel
      | load | atomic =>
          cases dstInv? with
          | none => exact hrel
          | some rng => exact AmdCertAbsState.concretizes_invRange hrel rng
  | invalidate rng =>
      exact AmdCertAbsState.concretizes_invRange hrel rng

/-- End-to-end semantic soundness specification for a string-free AMDGPU certificate AST. -/
def AmdCertAstSound (arch : AmdGpuArch) (abs : AmdCertAbsState) (prog : List AmdCertInstr) : Prop :=
  ∀ (base : UInt32),
    base.toNat % 2 ^ abs.alignBits = 0 → base.toNat < 2 ^ 31 →
    ∀ (dyn : AmdWaveState), abs.Concretizes base dyn →
      AllSlicedSitesBcf arch dyn (prog.map AmdCertInstr.toAmdInstr)

/-- **One-Line Certificate Theorem Wrapper (`amd_ast_cert_theorem`, for `--emit-cert`):**
    Proves `AmdCertAstSound arch abs prog` via kernel-checked `by decide` with ZERO `String` ops. -/
theorem amd_ast_cert_theorem (arch : AmdGpuArch) (abs : AmdCertAbsState) (prog : List AmdCertInstr)
    (hlo : 8 ≤ abs.alignBits := by decide) (hhi : abs.alignBits ≤ 31 := by decide)
    (hchk : checkAmdCertAstBcf arch abs prog = true) :
    AmdCertAstSound arch abs prog := by
  induction prog generalizing abs with
  | nil => intro _ _ _ _ _; trivial
  | cons ins rest ih =>
      intro base halign hbase dyn hrel
      simp only [checkAmdCertAstBcf, Bool.and_eq_true] at hchk
      rcases hchk with ⟨hhere, hrest⟩
      simp only [List.map_cons]
      unfold AllSlicedSitesBcf
      constructor
      · cases ins with
        | dsMem w kind addrOp offs _ =>
            exact checkAmdDsSiteBcf_sound arch kind w offs _ _ _ _ base
              (by simpa using mod_pow2_of_ge hlo halign) hbase
              (abs.effExecMask_mono dyn base hrel) hhere
              (abs.evalOperand_sound dyn base addrOp hrel)
        | _ => trivial
      · have hbits' : (stepAmdCertAbs abs ins).alignBits = abs.alignBits :=
          stepAmdCertAbs_alignBits abs ins
        exact ih (stepAmdCertAbs abs ins) (by omega) (by omega) hrest base
          (by rw [hbits']; exact halign) hbase (stepAmdInstr dyn ins.toAmdInstr)
          (stepAmdCertAbs_sound abs dyn base ins (by omega) halign hrel)

/-! ### 7. Kernel-Checked End-to-End Certificate Smoke Theorems (Zero `String`s) -/

/-- Sample string-free NVPTX certificate AST:
    Computes `addr = base + (lane * 16)` (via `mad` with symbolic 128B-aligned `base` in `r0`),
    issues `ld.shared.b128 [addr]`, and also exercises an `elect.sync`-guarded unknown-address
    store (`st.shared.b32 [r99]`). -/
def samplePtxCertProg : List PtxCertInstr :=
  [ .mad 1 .laneId (.lit 16) (.reg 0)
  , .smemMem .b128 .load .none (.reg 1) 0
  , .electSync 0
  , .smemMem .b32 .store (.pos 0) (.reg 99) 0 ]

set_option maxRecDepth 8192 in
/-- End-to-end kernel-checked NVPTX AST soundness proof (zero `String`s, standard axioms only). -/
theorem samplePtxCertProg_sound :
    PtxCertAstSound ((PtxCertAbsState.init 7).withBaseReg 0) samplePtxCertProg :=
  ptx_ast_cert_theorem ((PtxCertAbsState.init 7).withBaseReg 0) samplePtxCertProg
    (by decide) (by decide) (by decide)

/-- Sample string-free AMDGPU certificate AST:
    Computes `v3 = (v0 << 4) + v10` (symbolic 256B-aligned LDS base in `v10`) and issues
    `ds_read_b128 v[4:7], v3`. -/
def sampleAmdCertProg : List AmdCertInstr :=
  [ .triOp .lshlAdd ⟨.vgpr, 3⟩ (.reg ⟨.vgpr, 0⟩) (.lit 4) (.reg ⟨.vgpr, 10⟩)
  , .dsMem .b128 .load (.reg ⟨.vgpr, 3⟩) [0] (some ⟨.vgpr, 4, 7⟩) ]

set_option maxRecDepth 8192 in
/-- End-to-end kernel-checked AMDGPU CDNA3 & CDNA4 AST soundness proofs (zero `String`s). -/
theorem sampleAmdCertProg_sound_cdna3_cdna4 :
    AmdCertAstSound .cdna3 ((AmdCertAbsState.init 8).withBaseReg ⟨.vgpr, 10⟩) sampleAmdCertProg ∧
    AmdCertAstSound .cdna4 ((AmdCertAbsState.init 8).withBaseReg ⟨.vgpr, 10⟩) sampleAmdCertProg :=
  ⟨amd_ast_cert_theorem .cdna3 ((AmdCertAbsState.init 8).withBaseReg ⟨.vgpr, 10⟩) sampleAmdCertProg
     (by decide) (by decide) (by decide),
   amd_ast_cert_theorem .cdna4 ((AmdCertAbsState.init 8).withBaseReg ⟨.vgpr, 10⟩) sampleAmdCertProg
     (by decide) (by decide) (by decide)⟩


end TileCert.Isa
