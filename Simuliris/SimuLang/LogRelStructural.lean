/-
Copyright (c) Iris developers and Simuliris developers
Released under the BSD 3-Clause license as described in LICENSE.
Port of simuliris/theories/simulang/log_rel_structural.v at 669e5f6.
-/
module

public import Simuliris.Simulation.Slsls
public import Simuliris.Simulation.Lifting
public import Simuliris.Simulation.GenLogRel
public import Simuliris.SimuLang.Proofmode
public import Simuliris.SimuLang.Tactics
public import Simuliris.SimuLang.PrimitiveLaws
public import Simuliris.SimuLang.Wf
public import Simuliris.SimuLang.GenValRel
public import Simuliris.Std.FiniteMapZip

/-! Structural closure of a logical relation under expression heads,
evaluation contexts and arbitrary contexts. -/

@[expose] public section

namespace Simuliris.SimuLang
open SimpLang Iris Iris.BI BigSepL2 GMap

section LogRelStructural
variable {GF : BundledGFunctors} [SHeapGS GF] [SHeapInv GF]
variable (locRel : Loc → Loc → IProp GF) (threadOwn : ThreadId → IProp GF)
variable (exprHeadWf : ExprHead → Prop)
local stepindex Nat
local bi (IProp GF)

local notation "vrel" => genValRel locRel
local notation "lrel" => genLogRel (Λ := simpLang) vrel threadOwn

@[rocq_alias simuliris.simulang.log_rel_structural.log_rel_structural]
def LogRelStructural : Prop := ∀ eₜ eₛ : Expr,
  let headₜ := exprSplitHead eₜ
  let headₛ := exprSplitHead eₛ
  exprHeadWf headₛ.1 →
  headₛ.1 = headₜ.1 →
  ⊢ ([∗list] _i ↦ t;s ∈ headₜ.2;headₛ.2, lrel t s) -∗ lrel eₜ eₛ

@[rocq_alias simuliris.simulang.log_rel_structural.gen_log_rel_refl]
theorem genLogRel_refl (e : Expr) (he : LogRelStructural locRel threadOwn exprHeadWf)
    (hw : GenExprWf exprHeadWf e) : ⊢ lrel e e := by
  induction e
  all_goals
    rw [GenExprWf] at hw
    obtain ⟨hh, hw⟩ := hw
    refine .trans ?_ (wand_entails (he _ _ hh rfl))
    simp only [exprSplitHead, bigSepL2_cons.to_eq, bigSepL2_nil.to_eq, sep_emp.to_eq]
  all_goals repeat' apply sep_intro_emp_valid_left
  all_goals first | exact .rfl | (apply_assumption; grind only)

@[rocq_alias simuliris.simulang.log_rel_structural.gen_log_rel_ectx]
theorem genLogRel_ectx (K : Ectx) (eₜ eₛ : Expr)
    (he : LogRelStructural locRel threadOwn exprHeadWf) (hw : GenEctxWf exprHeadWf K) :
    ⊢ lrel eₜ eₛ -∗ lrel (fill K eₜ) (fill K eₛ) := by
  induction K using FromMathlib.List.reverseRec with
  | nil => exact entails_wand .rfl
  | append_singleton K Ki ih =>
    obtain ⟨hw, hh, hi⟩ := (genEctxWf_snoc _ _ _).mp hw
    rw [fill_append, fill_append]
    refine entails_wand ((wand_entails (ih hw)).trans ?_)
    change _ ⊢ lrel (fillItem Ki (fill K eₜ)) (fillItem Ki (fill K eₛ))
    have hr : ∀ e ∈ (ectxiSplitHead Ki).2, ⊢ lrel e e :=
      fun e h => genLogRel_refl _ _ _ _ he (hi e h)
    cases Ki
    all_goals
      refine .trans ?_ (wand_entails (he _ _ hh rfl))
      simp only [fillItem, exprSplitHead, bigSepL2_cons.to_eq, bigSepL2_nil.to_eq, sep_emp.to_eq]
      simp only [ectxiSplitHead, List.forall_mem_cons, List.not_mem_nil, false_implies,
        implies_true, and_true] at hr
    all_goals with_reducible
      first
      | exact .rfl
      | exact sep_intro_emp_valid_left hr .rfl
      | exact sep_intro_emp_valid_right .rfl hr
      | obtain ⟨h₁, h₂⟩ := hr
        exact sep_intro_emp_valid_right .rfl (sep_intro_emp_valid_left h₁ h₂)

@[rocq_alias simuliris.simulang.log_rel_structural.gen_log_rel_ctx]
theorem genLogRel_ctx (C : Ctx) (eₜ eₛ : Expr)
    (he : LogRelStructural locRel threadOwn exprHeadWf) (hw : GenCtxWf exprHeadWf C) :
    ⊢ lrel eₜ eₛ -∗ lrel (fillCtx C eₜ) (fillCtx C eₛ) := by
  induction C using FromMathlib.List.reverseRec with
  | nil => exact entails_wand .rfl
  | append_singleton C Ci ih =>
    obtain ⟨hw, hh, hi⟩ := (genCtxWf_snoc _ _ _).mp hw
    rw [fillCtx_append, fillCtx_append]
    refine entails_wand ((wand_entails (ih hw)).trans ?_)
    change _ ⊢ lrel (fillCtxItem Ci (fillCtx C eₜ)) (fillCtxItem Ci (fillCtx C eₛ))
    have hr : ∀ e ∈ (ctxiSplitHead Ci).2, ⊢ lrel e e :=
      fun e h => genLogRel_refl _ _ _ _ he (hi e h)
    cases Ci
    all_goals
      refine .trans ?_ (wand_entails (he _ _ hh rfl))
      simp only [fillCtxItem, exprSplitHead, bigSepL2_cons.to_eq, bigSepL2_nil.to_eq, sep_emp.to_eq]
      simp only [ctxiSplitHead, List.forall_mem_cons, List.not_mem_nil, false_implies,
        implies_true, and_true] at hr
    all_goals with_reducible
      first
      | exact .rfl
      | exact sep_intro_emp_valid_left hr .rfl
      | exact sep_intro_emp_valid_right .rfl hr
      | obtain ⟨h₁, h₂⟩ := hr
        first
        | exact sep_intro_emp_valid_right .rfl (sep_intro_emp_valid_left h₁ h₂)
        | exact sep_intro_emp_valid_left h₁ (sep_intro_emp_valid_right .rfl h₂)
        | exact sep_intro_emp_valid_left h₁ (sep_intro_emp_valid_left h₂ .rfl)

@[rocq_alias simuliris.simulang.log_rel_structural.sim_refl']
theorem sim_refl' (π : ThreadId) (m₁ m₂ : GMap Ident Val) (e : Expr)
    (Φ : Expr → Expr → IProp GF) (hdom : dom m₁ = dom m₂)
    -- Retained from sim_refl'. Only the corollary below needs it to weaken the domain.
    (_hfree : freeVars e ⊆ dom m₁) (he : LogRelStructural locRel threadOwn exprHeadWf)
    (hw : GenExprWf exprHeadWf e) :
    ⊢ substMapRel (Λ := simpLang) vrel (freeVars e) (mapZip m₁ m₂) -∗
      threadOwn π -∗
      (∀ vₜ vₛ, threadOwn π -∗ vrel vₜ vₛ -∗ Φ (.val vₜ) (.val vₛ)) -∗
      simExpr (Λ := simpLang) Φ π (substMap m₁ e) (substMap m₂ e) := by
  iintro Hrel Ht HΦ
  iapply simExpr_wand (Λ := simpLang) _ _
    (liftPost (Λ := simpLang) (fun t s => iprop(threadOwn π ∗ vrel t s))) Φ π $$ [Hrel Ht]
  · ihave #Hlog := genLogRel_refl _ _ _ e he hw
    unfold genLogRel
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
    iapply Hlog $$ [Hrel] Ht
    iapply substMapRel_weaken (Λ := simpLang) _ _ _ _ ?_ $$ Hrel
    intro x hx
    exact (Iris.Std.LawfulSet.mem_union.mp hx).elim id id
  · unfold liftPost
    iintro %t %s ⟨%vₜ, %vₛ, %ht, %hs, Ht, Hv⟩
    change t = Expr.val vₜ at ht
    change s = Expr.val vₛ at hs
    subst t s
    iapply HΦ $$ Ht Hv

@[rocq_alias simuliris.simulang.log_rel_structural.sim_refl]
theorem sim_refl (π : ThreadId) (m₁ m₂ : GMap Ident Val) (e : Expr)
    (Φ : Expr → Expr → IProp GF) (hdom : dom m₁ = dom m₂)
    (hfree : freeVars e ⊆ dom m₁) (he : LogRelStructural locRel threadOwn exprHeadWf)
    (hw : GenExprWf exprHeadWf e) :
    ⊢ substMapRel (Λ := simpLang) vrel (dom m₁) (mapZip m₁ m₂) -∗
      threadOwn π -∗
      (∀ vₜ vₛ, threadOwn π -∗ vrel vₜ vₛ -∗ Φ (.val vₜ) (.val vₛ)) -∗
      simExpr (Λ := simpLang) Φ π (substMap m₁ e) (substMap m₂ e) := by
  iintro Hrel Ht HΦ
  iapply sim_refl' _ _ _ π m₁ m₂ e Φ hdom hfree he hw $$ [Hrel] Ht HΦ
  iapply substMapRel_weaken (Λ := simpLang) _ _ _ _ hfree $$ Hrel

end LogRelStructural
end Simuliris.SimuLang
