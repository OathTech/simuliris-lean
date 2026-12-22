/-
Copyright (c) Iris developers and Simuliris developers
Released under the BSD 3-Clause license as described in LICENSE.
Port of simuliris/theories/stacked_borrows/log_rel_structural.v at 669e5f6.
-/
module

public import Simuliris.Simulation.Slsls
public import Simuliris.Simulation.Lifting
public import Simuliris.Simulation.GenLogRel
public import Simuliris.StackedBorrows.Proofmode
public import Simuliris.StackedBorrows.Tactics
public import Simuliris.StackedBorrows.PrimitiveLaws
public import Simuliris.StackedBorrows.Wf
public import Simuliris.StackedBorrows.ParallelSubst
public import Simuliris.Std.FiniteMapZip

/-! Structural closure of a logical relation under expression heads,
evaluation contexts and arbitrary contexts. -/

@[expose] public section

namespace Simuliris.StackedBorrows
open BorLang Iris Iris.BI BigSepL2 BigSepL GMap
open scoped SimProof

section Structural
variable {GF : BundledGFunctors} [SBorGS GF]
variable (exprHeadWf : ExprHead → Prop)
local stepindex Nat
local bi (IProp GF)

local notation "lrel" => logRel (GF := GF)

@[rocq_alias simuliris.stacked_borrows.log_rel_structural.log_rel_structural]
def LogRelStructural : Prop := ∀ eₜ eₛ : Expr,
  let headₜ := exprSplitHead eₜ
  let headₛ := exprSplitHead eₛ
  exprHeadWf headₛ.1 →
  headₛ.1 = headₜ.1 →
  ⊢ ([∗list] _i ↦ t;s ∈ headₜ.2;headₛ.2, lrel t s) -∗ lrel eₜ eₛ

namespace LogRelStructural

@[rocq_alias simuliris.stacked_borrows.log_rel_structural.log_rel_refl]
theorem logRel_refl (e : Expr) (he : LogRelStructural (GF := GF) exprHeadWf)
    (hw : GenExprWf exprHeadWf e) : ⊢ lrel e e := by
  induction e using expr_ind
  all_goals
    rw [GenExprWf] at hw
    obtain ⟨hh, hw⟩ := hw
    refine .trans ?_ (wand_entails (he _ _ hh rfl))
    simp only [exprSplitHead, bigSepL2_cons.to_eq, bigSepL2_nil.to_eq, sep_emp.to_eq]
  all_goals repeat' apply sep_intro_emp_valid_left
  all_goals try first | exact .rfl | (apply_assumption; grind only)

  rename_i e es _ ih
  have ihs : ⊢ [∗list] x ∈ es, ⌜GenExprWf exprHeadWf x⌝ -∗ lrel x x := by
    apply bigSepL_intro
    intro i x hi
    iintro - %hx
    iapply ih x (List.mem_of_getElem? hi) hx
  iintro -
  iapply (bigSepL2_forall (Φ := fun _ x y => lrel x y) (fun _ _ _ => inferInstance)).mpr
  isplit
  · exact pure_intro rfl
  iintro %i %a %b %ha %hb
  cases Option.some.inj (ha.symm.trans hb)
  ihave H := ihs
  ihave Hx := bigSepL_lookup ha $$ H
  iapply Hx $$ %(hw.2 _ (List.mem_map_of_mem (List.mem_of_getElem? ha)))

@[rocq_alias simuliris.stacked_borrows.log_rel_structural.log_rel_ectx]
theorem logRel_ectx (K : Ectx) (eₜ eₛ : Expr)
    (he : LogRelStructural (GF := GF) exprHeadWf) (hw : GenEctxWf exprHeadWf K) :
    ⊢ lrel eₜ eₛ -∗ lrel (fill K eₜ) (fill K eₛ) := by
  induction K using FromMathlib.List.reverseRec with
  | nil => exact entails_wand .rfl
  | append_singleton K Ki ih =>
    obtain ⟨hw, hh, hi⟩ := (genEctxWf_snoc _ _ _).mp hw
    rw [fill_app, fill_app]
    refine entails_wand ((wand_entails (ih hw)).trans ?_)
    change _ ⊢ lrel (fillItem Ki (fill K eₜ)) (fillItem Ki (fill K eₛ))
    have hr : ∀ e ∈ (ectxiSplitHead Ki).2, ⊢ lrel e e :=
      fun e h => logRel_refl _ _ he (hi e h)
    cases Ki
    all_goals
      refine .trans ?_ (wand_entails (he _ _ hh rfl))
      simp only [fillItem, exprSplitHead, bigSepL2_cons.to_eq, bigSepL2_nil.to_eq, sep_emp.to_eq]
      simp only [ectxiSplitHead, List.forall_mem_cons, List.not_mem_nil, false_implies,
        implies_true, and_true] at hr
    all_goals try with_reducible
      first
      | exact .rfl
      | exact sep_intro_emp_valid_left hr .rfl
      | exact sep_intro_emp_valid_right .rfl hr
    case case_ =>
      refine sep_intro_emp_valid_right .rfl ?_
      iapply (bigSepL2_forall (Φ := fun _ x y => lrel x y) (fun _ _ _ => inferInstance)).mpr
      isplit
      · exact pure_intro rfl
      iintro %i %a %b %ha %hb
      cases Option.some.inj (ha.symm.trans hb)
      iapply hr a (List.mem_of_getElem? ha)

@[rocq_alias simuliris.stacked_borrows.log_rel_structural.log_rel_ctx]
theorem logRel_ctx (C : Ctx) (eₜ eₛ : Expr)
    (he : LogRelStructural (GF := GF) exprHeadWf) (hw : GenCtxWf exprHeadWf C) :
    ⊢ lrel eₜ eₛ -∗ lrel (fillCtx C eₜ) (fillCtx C eₛ) := by
  induction C using FromMathlib.List.reverseRec with
  | nil => exact entails_wand .rfl
  | append_singleton C Ci ih =>
    obtain ⟨hw, hh, hi⟩ := (genCtxWf_snoc _ _ _).mp hw
    rw [fillCtx_app, fillCtx_app]
    refine entails_wand ((wand_entails (ih hw)).trans ?_)
    change _ ⊢ lrel (fillCtxItem Ci (fillCtx C eₜ)) (fillCtxItem Ci (fillCtx C eₛ))
    have hr : ∀ e ∈ (ctxiSplitHead Ci).2, ⊢ lrel e e :=
      fun e h => logRel_refl _ _ he (hi e h)
    cases Ci
    all_goals
      refine .trans ?_ (wand_entails (he _ _ hh rfl))
      simp only [fillCtxItem, exprSplitHead, bigSepL2_cons.to_eq, bigSepL2_nil.to_eq, sep_emp.to_eq]
      simp only [ctxiSplitHead, List.forall_mem_cons, List.not_mem_nil, false_implies,
        implies_true, and_true] at hr
    all_goals try with_reducible
      first
      | exact .rfl
      | exact sep_intro_emp_valid_left hr .rfl
      | exact sep_intro_emp_valid_right .rfl hr
    case caseL =>
      refine sep_intro_emp_valid_right .rfl ?_
      iapply (bigSepL2_forall (Φ := fun _ x y => lrel x y) (fun _ _ _ => inferInstance)).mpr
      isplit
      · exact pure_intro rfl
      iintro %i %a %b %ha %hb
      cases Option.some.inj (ha.symm.trans hb)
      iapply hr a (List.mem_of_getElem? ha)
    case caseR e es₁ es₂ =>
      rw [List.forall_mem_append, List.forall_mem_cons] at hr
      obtain ⟨⟨he, h₁⟩, h₂⟩ := hr
      refine sep_intro_emp_valid_left he ?_
      rw [(bigSepL2_append (l1a := es₁) (l2a := es₁) (.inl rfl)).to_eq,
        bigSepL2_cons.to_eq]
      refine sep_intro_emp_valid_left ?_ (sep_intro_emp_valid_right .rfl ?_)
      all_goals
        iapply (bigSepL2_forall (Φ := fun _ x y => lrel x y) (fun _ _ _ => inferInstance)).mpr
        isplit
        · exact pure_intro rfl
        iintro %i %a %b %ha %hb
        cases Option.some.inj (ha.symm.trans hb)
        first | iapply h₁ a (List.mem_of_getElem? ha) | iapply h₂ a (List.mem_of_getElem? ha)

@[rocq_alias simuliris.stacked_borrows.log_rel_structural.sim_refl]
theorem sim_refl (π : ThreadId) (m₁ m₂ : GMap Ident Result) (e : Expr)
    (Φ : Expr → Expr → IProp GF) (hdom : dom m₁ = dom m₂)
    (hfree : freeVars e ⊆ dom m₁) (he : LogRelStructural (GF := GF) exprHeadWf)
    (hw : GenExprWf exprHeadWf e) :
    ⊢ substMapRel (Λ := borLang) rrel (dom m₁) (mapZip m₁ m₂) -∗
      (∀ vₜ vₛ, rrel vₜ vₛ -∗ Φ (ofResult vₜ) (ofResult vₛ)) -∗
      simExpr (Λ := borLang) Φ π (substMap m₁ e) (substMap m₂ e) := by
  iintro Hrel HΦ
  iapply simExpr_wand (Λ := borLang) _ _
    (liftPost (Λ := borLang) (fun t s => iprop(True ∗ rrel t s))) Φ π $$ [Hrel]
  · ihave #Hlog := logRel_refl _ e he hw
    unfold logRel genLogRel
    ispecialize Hlog $$ %π %(mapZip m₁ m₂)
    have h₁ : ∀ k : Ident, m₁[k]?.isSome → m₂[k]?.isSome := by
      intro k
      rw [← mem_dom, ← mem_dom, hdom]
      exact id
    have h₂ : ∀ k : Ident, m₂[k]?.isSome → m₁[k]?.isSome := by
      intro k
      rw [← mem_dom, ← mem_dom, hdom]
      exact id
    rw [fst_mapZip m₁ m₂ h₁, snd_mapZip m₁ m₂ h₂]
    sim_finish
    iapply Hlog $$ [Hrel] []
    · iapply substMapRel_weaken (Λ := borLang) _ _ _ _ ?_ $$ Hrel
      intro x hx
      exact hfree x ((Iris.Std.LawfulSet.mem_union.mp hx).elim id id)
    · itrivial
  · unfold liftPost
    iintro %t %s ⟨%vₜ, %vₛ, %ht, %hs, -, Hv⟩
    change t = ofResult vₜ at ht
    change s = ofResult vₛ at hs
    subst t s
    iapply HΦ $$ Hv

end LogRelStructural

end Structural
end Simuliris.StackedBorrows
