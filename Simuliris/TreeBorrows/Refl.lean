/-
Copyright (c) Iris developers and Simuliris developers
Released under the BSD 3-Clause license as described in LICENSE.
Port of simuliris/theories/tree_borrows/refl.v at 669e5f6.
-/
module

public import Simuliris.Simulation.Slsls
public import Simuliris.Simulation.Lifting
public import Simuliris.TreeBorrows.EarlyProofmode
public import Simuliris.TreeBorrows.Tactics
public import Simuliris.TreeBorrows.ParallelSubst
public import Simuliris.TreeBorrows.PrimitiveLaws
public import Simuliris.TreeBorrows.LogRelStructural
public import Simuliris.TreeBorrows.Wf
public import Simuliris.TreeBorrows.Behavior

import Simuliris.TreeBorrows.StepLaws.StepsRefl
import Simuliris.TreeBorrows.StepLaws.StepsReflDelete
import Simuliris.TreeBorrows.StepLaws.StepsReflEndcall
import Simuliris.TreeBorrows.StepLaws.StepsRetag
import Simuliris.TreeBorrows.StepLaws.StepsReadWriteSimple

/-! Structural compatibility and reflexivity for Tree Borrows. -/

@[expose] public section

namespace Simuliris.TreeBorrows

open BorLang Stdpp GMap Iris Iris.BI Iris.Std Iris.Std.LawfulSet BigSepL BigSepL2
open scoped SimProof

local stepindex Nat
local bi (IProp GF)

variable {GF : BundledGFunctors} [SBorGS GF]

local notation "simV" => sim (Λ := borLang)
local notation "simE" => simExpr (Λ := borLang)

section LogRel

@[rocq_alias simuliris.tree_borrows.refl.log_rel_func]
theorem logRel_func (x : Ident) (eₜ eₛ : Expr) (hv : freeVars eₜ ∪ freeVars eₛ ⊆ {x}) :
    ⊢ logRel eₜ eₛ -∗ funcRel (Λ := borLang) (x, eₜ) (x, eₛ) := by
  unfold funcRel
  iintro Hlog %t %s %π Hval
  dsimp only [extRel, sborGS_simulirisGS]
  iapply sim_wand (Λ := borLang) _ _ (fun t s => iprop(True ∗ rrel t s)) $$ [Hlog Hval]
  · dsimp only [borLang, applyFunc]
    rw [← substMap_singleton, ← substMap_singleton]
    iapply genLogRel_singleton (Λ := borLang) rrel (fun _ => iprop(True))
      eₜ eₛ t s x π hv $$ Hlog Hval []
    itrivial
  iintro %u %v ⟨-, H⟩
  iexact H

@[rocq_alias simuliris.tree_borrows.refl.scalar_wf_sound]
theorem scalarWf_sound (sc : Scalar) (hw : ScalarWf sc) : ⊢ scRel sc sc := by
  cases sc <;> first | contradiction | exact pure_intro rfl | exact pure_intro trivial

@[rocq_alias simuliris.tree_borrows.refl.value_wf_sound]
theorem valueWf_sound (v : Value) (hw : ValueWf v) : ⊢ valueRel v v := by
  induction v with
  | nil => exact valueRel_empty
  | cons sc v ih =>
    obtain ⟨hsc, hv⟩ := List.forall_mem_cons.mp hw
    unfold valueRel
    rw [bigSepL2_cons.to_eq]
    exact sep_intro_emp_valid_left (scalarWf_sound _ hsc) (ih hv)

@[rocq_alias simuliris.tree_borrows.refl.log_rel_var]
theorem logRel_var (x : Ident) : ⊢ logRel (.var x) (.var x) := by
  unfold logRel genLogRel
  iintro !> %π %xs Hs -
  dsimp only [Language.substMap, Language.freeVars, borLang, freeVars, substMap]
  icases substMapRel_lookup (Λ := borLang) _ x ?_ $$ Hs with ⟨%t, %s, %h, Hv⟩
  · simp only [mem_union, mem_singleton, or_self]
  simp only [lookup_fmap, h, Option.map_some]
  sim_val
  imodintro
  iframe Hv

open Iris.ProofMode in
local macro (name := smartSimBind) "smart_sim_bind " t:term:max s:term:max h:pmTerm : tactic =>
  `(tactic| (
    sim_bind_val $t $s
    iapply sim_wand $$ ($h:pmTerm)))

attribute [rocq_alias simuliris.tree_borrows.refl.smart_sim_bind] smartSimBind

@[rocq_alias simuliris.tree_borrows.refl.log_rel_let]
theorem logRel_let (x : Binder) (t₁ s₁ t₂ s₂ : Expr) :
    ⊢ logRel t₁ s₁ -∗ logRel t₂ s₂ -∗ logRel (.let_ x t₁ t₂) (.let_ x s₁ s₂) := by
  unfold logRel genLogRel
  iintro #IH₁ #IH₂ !> %π %xs #Hs -
  dsimp only [Language.substMap, Language.freeVars, borLang, freeVars, substMap]
  smart_sim_bind (substMap _ t₁) (substMap _ s₁) IH₁ $$ %π %xs [] []
  · iapply substMapRel_weaken (Λ := borLang) _ _ _ _ ?_ $$ Hs
    intro k hk
    simp only [mem_union] at hk ⊢
    grind only
  · itrivial
  iintro %t %s ⟨-, #Hv⟩
  sim_pures
  rw [subst'_substMap, subst'_substMap, ← binderInsert_fmap Prod.fst (t, s),
    ← binderInsert_fmap Prod.snd (t, s)]
  iapply IH₂ $$ %π %(binderInsert x (t, s) xs) [] []
  · iapply substMapRel_insert (Λ := borLang) _ _ x t s xs $$ [] Hv
    iapply substMapRel_weaken (Λ := borLang) _ _ _ _ ?_ $$ Hs
    intro k hk
    cases x <;> simp only [binderDeleteGSet, freeVars.binderToCtx, mem_union,
      mem_diff, mem_singleton, mem_empty] at hk ⊢ <;> grind only
  · itrivial

local macro (name := solveRrelRefl) "solve_rrel_refl" : tactic =>
  `(tactic| (
    sim_val
    try imodintro
    try (isplit; · itrivial)
    first
    | iapply (rrel_valueRel ..).mpr
      try dsimp only [scOfBool]
      first
      | iapply valueRel_poison
      | iapply valueRel_int
      | iapply valueRel_fnPtr
      | iapply valueRel_callId
      | iapply valueRel_ptr
      | iapply (valueRel_singleton ..).mpr
    | iapply rrel_place
    all_goals try iassumption))

attribute [rocq_alias simuliris.tree_borrows.refl.solve_rrel_refl] solveRrelRefl

scoped syntax (name := scDiscrTarget) "sc_discr_target " ident : tactic
attribute [rocq_alias simuliris.tree_borrows.refl.sc_discr_target] scDiscrTarget
macro_rules
  | `(tactic| sc_discr_target $h:ident) =>
    `(tactic| (first
      | icases scRel_ptr_target $$ $h:ident with ⟨⟨%he, _⟩|%he⟩
      | icases scRel_fnPtr_target $$ $h:ident with ⟨%he|%he⟩
      | icases scRel_int_target $$ $h:ident with ⟨%he|%he⟩
      | icases scRel_cid_target $$ $h:ident with ⟨⟨%he, _⟩|%he⟩
      | icases scRel_poison_target $$ $h:ident with %hsc) <;> subst_vars)

scoped syntax (name := scDiscrSource) "sc_discr_source " ident : tactic
attribute [rocq_alias simuliris.tree_borrows.refl.sc_discr_source] scDiscrSource
macro_rules
  | `(tactic| sc_discr_source $h:ident) =>
    `(tactic| (first
      | icases scRel_ptr_source $$ $h:ident with ⟨%he, _⟩
      | icases scRel_fnPtr_source $$ $h:ident with %he
      | icases scRel_int_source $$ $h:ident with %he
      | icases scRel_cid_source $$ $h:ident with ⟨%he, _⟩
      | icases scRel_poison_target $$ $h:ident with %hsc) <;> subst_vars)

scoped syntax (name := valDiscrSource) (priority := high) "val_discr_source " ident : tactic
attribute [rocq_alias simuliris.tree_borrows.refl.val_discr_source] valDiscrSource
macro_rules
  | `(tactic| val_discr_source $h:ident) =>
    `(tactic| (first
      | icases rrel_singleton_source $$ $h:ident with ⟨%_, %he, #$h:ident⟩
        sc_discr_source $h:ident
      | icases rrel_place_source $$ $h:ident with ⟨%he, $h:ident⟩
      | icases rrel_value_source $$ $h:ident with ⟨%_, %he, #$h:ident⟩) <;>
      subst_vars <;> simp (config := { failIfUnchanged := false }) only [ofResult.eq_1, ofResult.eq_2])

@[rocq_alias simuliris.tree_borrows.refl.log_rel_call]
theorem logRel_call (t₁ s₁ t₂ s₂ : Expr) :
    ⊢ logRel t₁ s₁ -∗ logRel t₂ s₂ -∗ logRel (.call t₁ t₂) (.call s₁ s₂) := by
  unfold logRel genLogRel
  iintro #IH₁ #IH₂ !> %π %xs #Hs -
  dsimp only [Language.substMap, Language.freeVars, borLang, freeVars, substMap]
  smart_sim_bind (substMap _ t₂) (substMap _ s₂) IH₂ $$ %π %xs [] []
  · iapply substMapRel_weaken (Λ := borLang) _ _ _ _ ?_ $$ Hs
    intro k hk
    simp only [mem_union] at hk ⊢
    grind only
  · itrivial
  iintro %u₁ %v₁ ⟨-, #Hv₁⟩
  smart_sim_bind (substMap _ t₁) (substMap _ s₁) IH₁ $$ %π %xs [] []
  · iapply substMapRel_weaken (Λ := borLang) _ _ _ _ ?_ $$ Hs
    intro k hk
    simp only [mem_union] at hk ⊢
    grind only
  · itrivial
  iintro %u₂ %v₂ ⟨-, #Hv₂⟩
  discr_source
  discr_source
  val_discr_source Hv₂
  iapply sim_call $$ Hv₁
  iintro %r %s Hr
  have hl : ⊢ True ∗ rrel r s -∗
      liftPost (Λ := borLang) (fun t u => iprop(True ∗ rrel t u)) (ofResult r) (ofResult s) :=
    liftPost_val (Λ := borLang) (fun t u => iprop(True ∗ rrel t u)) r s
  iapply hl
  iframe Hr

@[rocq_alias simuliris.tree_borrows.refl.log_rel_initcall]
theorem logRel_initcall : ⊢ logRel .initCall .initCall := by
  unfold logRel genLogRel
  iintro !> %π %xs #Hs -
  dsimp only [Language.substMap, Language.freeVars, borLang, freeVars, substMap]
  to_sim
  iapply sim_init_call
  iintro %c Hc
  iapply sim_cid_make_public $$ Hc
  iintro #Hsc
  solve_rrel_refl
  rw [scRel]
  icases Hsc with ⟨-, H⟩
  iexact H

@[rocq_alias simuliris.tree_borrows.refl.log_rel_endcall]
theorem logRel_endcall (eₜ eₛ : Expr) :
    logRel eₜ eₛ ⊢ logRel (.endCall eₜ) (.endCall eₛ) := by
  unfold logRel genLogRel
  iintro #IH !> %π %xs #Hs -
  dsimp only [Language.substMap, Language.freeVars, borLang, freeVars, substMap]
  smart_sim_bind (substMap _ eₜ) (substMap _ eₛ) IH $$ %π %xs [] []
  · iapply substMapRel_weaken (Λ := borLang) _ _ _ _ (fun _ h => h) $$ Hs
  · itrivial
  iintro %t %s ⟨-, #Hv⟩
  discr_source
  val_discr_source Hv
  iapply sim_endcall $$ Hv
  sim_finish
  sim_val
  imodintro
  isplit
  · itrivial
  dsimp only [rrel]
  iapply valueRel_poison

@[rocq_alias simuliris.tree_borrows.refl.bor_interp_scalar_eq_source]
theorem borInterp_scalar_eq_source (σₜ σₛ : State) (t₁ s₁ t₂ s₂ : Scalar)
    (he : ScalarEq σₛ.shp s₁ s₂) :
    ⊢ scRel t₁ s₁ -∗ scRel t₂ s₂ -∗ borInterp scRel σₜ σₛ -∗
      ⌜ScalarEq σₜ.shp t₁ t₂⌝ := by
  iintro H₁ H₂ Hbor
  ihave %hp := borInterp_get_pure $$ Hbor
  have hd := hp.2.2.2.2.2.2
  have hn (l : Loc) : σₛ.shp[l]? = none → σₜ.shp[l]? = none := by
    rw [← Option.not_isSome_iff_eq_none, ← Option.not_isSome_iff_eq_none,
      ← mem_dom, ← mem_dom, hd]
    exact id
  cases he <;> sc_discr_source H₁
  all_goals sc_discr_source H₂
  all_goals ipureintro
  · exact .intRefl _
  · exact .locRefl _ _ _
  · exact .locUnallocL _ _ _ _ (hn _ (by assumption))
  · exact .locUnallocR _ _ _ _ (hn _ (by assumption))

@[rocq_alias simuliris.tree_borrows.refl.scalar_neq_source]
theorem scalar_neq_source (t₁ s₁ t₂ s₂ : Scalar)
    (he : ScalarNeq s₁ s₂) :
    ⊢ scRel t₁ s₁ -∗ scRel t₂ s₂ -∗ ⌜ScalarNeq t₁ t₂⌝ := by
  iintro H₁ H₂
  cases he <;> sc_discr_source H₁
  all_goals sc_discr_source H₂
  all_goals ipureintro
  · exact .intNeq _ _ (by assumption)
  · exact .locNeq _ _ _ _ (by assumption)
  · exact .locNeqNullR _ _
  · exact .locNeqNullL _ _

@[rocq_alias simuliris.tree_borrows.refl.bor_interp_scalar_eq_target]
theorem borInterp_scalar_eq_target (σₜ σₛ : State) (t₁ s₁ t₂ s₂ : Scalar)
    (h₁ : s₁ ≠ .poison) (h₂ : s₂ ≠ .poison) (he : ScalarEq σₜ.shp t₁ t₂) :
    ⊢ scRel t₁ s₁ -∗ scRel t₂ s₂ -∗ borInterp scRel σₜ σₛ -∗
      ⌜ScalarEq σₛ.shp s₁ s₂⌝ := by
  iintro H₁ H₂ Hbor
  ihave %hp := borInterp_get_pure $$ Hbor
  have hd := hp.2.2.2.2.2.2
  have hn (l : Loc) : σₜ.shp[l]? = none → σₛ.shp[l]? = none := by
    rw [← Option.not_isSome_iff_eq_none, ← Option.not_isSome_iff_eq_none,
      ← mem_dom, ← mem_dom, hd]
    exact id
  cases he <;> sc_discr_target H₁ <;> try contradiction
  all_goals sc_discr_target H₂ <;> try contradiction
  all_goals ipureintro
  · exact .intRefl _
  · exact .locRefl _ _ _
  · exact .locUnallocL _ _ _ _ (hn _ (by assumption))
  · exact .locUnallocR _ _ _ _ (hn _ (by assumption))

@[rocq_alias simuliris.tree_borrows.refl.scalar_neq_target]
theorem scalar_neq_target (t₁ s₁ t₂ s₂ : Scalar)
    (h₁ : s₁ ≠ .poison) (h₂ : s₂ ≠ .poison) (he : ScalarNeq t₁ t₂) :
    ⊢ scRel t₁ s₁ -∗ scRel t₂ s₂ -∗ ⌜ScalarNeq s₁ s₂⌝ := by
  iintro H₁ H₂
  cases he <;> sc_discr_target H₁ <;> try contradiction
  all_goals sc_discr_target H₂ <;> try contradiction
  all_goals ipureintro
  · exact .intNeq _ _ (by assumption)
  · exact .locNeq _ _ _ _ (by assumption)
  · exact .locNeqNullR _ _
  · exact .locNeqNullL _ _

@[rocq_alias simuliris.tree_borrows.refl.sim_eq_op]
theorem sim_eq_op (t₁ s₁ t₂ s₂ : Result) (Φ : Expr → Expr → IProp GF) (π : ThreadId) :
    ⊢ rrel t₁ s₁ -∗ rrel t₂ s₂ -∗
      (∀ x y, scRel x y -∗ simE Φ π (.val [x]) (.val [y])) -∗
      simE Φ π (.binOp .eq (ofResult t₁) (ofResult t₂))
        (.binOp .eq (ofResult s₁) (ofResult s₂)) := by
  iintro #Hr₁ #Hr₂ Hsim
  iapply sim_lift_base_step_both (Λ := borLang)
  dsimp only [stateInterp, sborGS_simulirisGS]
  iintro %Pₜ %Pₛ %σₜ %σₛ %pool %K ⟨⟨HPt, HPs, Hbor⟩, %hsafe⟩
  imodintro
  obtain ⟨hpool, hsafe⟩ := hsafe
  obtain ⟨y₁, y₂, rfl, rfl, he⟩ :=
    pool_safe_implies (hi := safe_implies_eq s₁ s₂ Pₛ σₛ) hsafe hpool
  val_discr_source Hr₁
  val_discr_source Hr₂
  have hy₁ : y₁ ≠ .poison := by
    rintro rfl
    rcases he with h|h <;> cases h
  have hy₂ : y₂ ≠ .poison := by
    rintro rfl
    rcases he with h|h <;> cases h
  icases valueRel_singleton_source $$ Hr₁ with ⟨%x₁, %he₁, #H₁⟩
  icases valueRel_singleton_source $$ Hr₂ with ⟨%x₂, %he₂, #H₂⟩
  subst_vars
  iclear Hr₁ Hr₂
  rcases he with he|hne
  · ihave %het := borInterp_scalar_eq_source σₜ σₛ x₁ y₁ x₂ y₂ he $$ H₁ H₂ Hbor
    isplitr
    · exact pure_intro ⟨_, _, _, BaseStep.headPure (P := Pₜ) σₜ _ _ _
        (.binOp _ _ _ _ (.eqTrue _ _ het))⟩
    iintro %eₜ' %efsₜ %σₜ' %ht
    inv_base_step
    · imodintro
      iexists Expr.val [scOfBool true], ([] : List Expr), σₛ
      isplitr
      · exact pure_intro (BaseStep.headPure (P := Pₛ) σₛ _ _ _ (.binOp _ _ _ _ (.eqTrue _ _ he)))
      iframe HPt HPs Hbor
      isplitl
      · iapply Hsim
        exact pure_intro rfl
      iapply bigSepL2_nil.mpr
      itrivial
    · imodintro
      iexists Expr.val [scOfBool false], ([] : List Expr), σₛ
      ihave %hne := scalar_neq_target x₁ y₁ x₂ y₂ hy₁ hy₂ (by assumption) $$ H₁ H₂
      isplitr
      · exact pure_intro (BaseStep.headPure (P := Pₛ) σₛ _ _ _ (.binOp _ _ _ _ (.eqFalse _ _ hne)))
      iframe HPt HPs Hbor
      isplitl
      · iapply Hsim
        exact pure_intro rfl
      iapply bigSepL2_nil.mpr
      itrivial
  · ihave %hnet := scalar_neq_source x₁ y₁ x₂ y₂ hne $$ H₁ H₂
    isplitr
    · exact pure_intro ⟨_, _, _, BaseStep.headPure (P := Pₜ) σₜ _ _ _
        (.binOp _ _ _ _ (.eqFalse _ _ hnet))⟩
    iintro %eₜ' %efsₜ %σₜ' %ht
    inv_base_step
    · imodintro
      iexists Expr.val [scOfBool true], ([] : List Expr), σₛ
      ihave %he := borInterp_scalar_eq_target σₜ σₛ x₁ y₁ x₂ y₂ hy₁ hy₂ (by assumption) $$ H₁ H₂ Hbor
      isplitr
      · exact pure_intro (BaseStep.headPure (P := Pₛ) σₛ _ _ _ (.binOp _ _ _ _ (.eqTrue _ _ he)))
      iframe HPt HPs Hbor
      isplitl
      · iapply Hsim
        exact pure_intro rfl
      iapply bigSepL2_nil.mpr
      itrivial
    · imodintro
      iexists Expr.val [scOfBool false], ([] : List Expr), σₛ
      isplitr
      · exact pure_intro (BaseStep.headPure (P := Pₛ) σₛ _ _ _ (.binOp _ _ _ _ (.eqFalse _ _ hne)))
      iframe HPt HPs Hbor
      isplitl
      · iapply Hsim
        exact pure_intro rfl
      iapply bigSepL2_nil.mpr
      itrivial

@[rocq_alias simuliris.tree_borrows.refl.log_rel_binop]
theorem logRel_binop (t₁ s₁ t₂ s₂ : Expr) (o : BinOp) :
    ⊢ logRel t₁ s₁ -∗ logRel t₂ s₂ -∗ logRel (.binOp o t₁ t₂) (.binOp o s₁ s₂) := by
  unfold logRel genLogRel
  iintro #IH₁ #IH₂ !> %π %xs #Hs -
  dsimp only [Language.substMap, Language.freeVars, borLang, freeVars, substMap]
  smart_sim_bind (substMap _ t₂) (substMap _ s₂) IH₂ $$ %π %xs [] []
  · iapply substMapRel_weaken (Λ := borLang) _ _ _ _ ?_ $$ Hs
    intro k hk
    simp only [mem_union] at hk ⊢
    grind only
  · itrivial
  iintro %u₁ %v₁ ⟨-, #Hv₁⟩
  smart_sim_bind (substMap _ t₁) (substMap _ s₁) IH₁ $$ %π %xs [] []
  · iapply substMapRel_weaken (Λ := borLang) _ _ _ _ ?_ $$ Hs
    intro k hk
    simp only [mem_union] at hk ⊢
    grind only
  · itrivial
  iintro %u₂ %v₂ ⟨-, #Hv₂⟩
  cases o
  case eq =>
    iapply sim_eq_op $$ Hv₂ Hv₁
    iintro %x %y Hsc
    solve_rrel_refl
  all_goals
    sim_pures
    discr_source
    val_discr_source Hv₂
    val_discr_source Hv₁
    sim_pures
    solve_rrel_refl

@[rocq_alias simuliris.tree_borrows.refl.log_rel_proj]
theorem logRel_proj (t₁ s₁ t₂ s₂ : Expr) :
    ⊢ logRel t₁ s₁ -∗ logRel t₂ s₂ -∗ logRel (.proj t₁ t₂) (.proj s₁ s₂) := by
  unfold logRel genLogRel
  iintro #IH₁ #IH₂ !> %π %xs #Hs -
  dsimp only [Language.substMap, Language.freeVars, borLang, freeVars, substMap]
  smart_sim_bind (substMap _ t₂) (substMap _ s₂) IH₂ $$ %π %xs [] []
  · iapply substMapRel_weaken (Λ := borLang) _ _ _ _ ?_ $$ Hs
    intro k hk
    simp only [mem_union] at hk ⊢
    grind only
  · itrivial
  iintro %u₁ %v₁ ⟨-, #Hv₁⟩
  smart_sim_bind (substMap _ t₁) (substMap _ s₁) IH₁ $$ %π %xs [] []
  · iapply substMapRel_weaken (Λ := borLang) _ _ _ _ ?_ $$ Hs
    intro k hk
    simp only [mem_union] at hk ⊢
    grind only
  · itrivial
  iintro %u₂ %v₂ ⟨-, #Hv₂⟩
  discr_source
  val_discr_source Hv₁
  val_discr_source Hv₂
  rename_i v i sc hi hlook w
  ihave %hlen := valueRel_length $$ Hv₂
  have hb : i.toNat < w.length := hlen.symm ▸ (List.getElem?_eq_some_iff.mp hlook).choose
  icases valueRel_lookup w v i.toNat hb $$ Hv₂ with ⟨%x, %y, %ht, %hs, Hsc⟩
  target_proj
  source_proj
  solve_rrel_refl

@[rocq_alias simuliris.tree_borrows.refl.log_rel_conc]
theorem logRel_conc (t₁ s₁ t₂ s₂ : Expr) :
    ⊢ logRel t₁ s₁ -∗ logRel t₂ s₂ -∗ logRel (.conc t₁ t₂) (.conc s₁ s₂) := by
  unfold logRel genLogRel
  iintro #IH₁ #IH₂ !> %π %xs #Hs -
  dsimp only [Language.substMap, Language.freeVars, borLang, freeVars, substMap]
  smart_sim_bind (substMap _ t₂) (substMap _ s₂) IH₂ $$ %π %xs [] []
  · iapply substMapRel_weaken (Λ := borLang) _ _ _ _ ?_ $$ Hs
    intro k hk
    simp only [mem_union] at hk ⊢
    grind only
  · itrivial
  iintro %u₁ %v₁ ⟨-, #Hv₁⟩
  smart_sim_bind (substMap _ t₁) (substMap _ s₁) IH₁ $$ %π %xs [] []
  · iapply substMapRel_weaken (Λ := borLang) _ _ _ _ ?_ $$ Hs
    intro k hk
    simp only [mem_union] at hk ⊢
    grind only
  · itrivial
  iintro %u₂ %v₂ ⟨-, #Hv₂⟩
  discr_source
  val_discr_source Hv₁
  val_discr_source Hv₂
  sim_pures
  sim_val
  imodintro
  isplit
  · itrivial
  iapply (rrel_valueRel ..).mpr
  iapply valueRel_app $$ Hv₂ Hv₁

@[rocq_alias simuliris.tree_borrows.refl.log_rel_deref]
theorem logRel_deref (eₜ eₛ : Expr) (T : Nat) :
    ⊢ logRel eₜ eₛ -∗ logRel (.deref eₜ T) (.deref eₛ T) := by
  unfold logRel genLogRel
  iintro #IH !> %π %xs #Hs -
  dsimp only [Language.substMap, Language.freeVars, borLang, freeVars, substMap]
  smart_sim_bind (substMap _ eₜ) (substMap _ eₛ) IH $$ %π %xs [] []
  · iapply substMapRel_weaken (Λ := borLang) _ _ _ _ (fun _ h => h) $$ Hs
  · itrivial
  iintro %t %s ⟨-, #Hv⟩
  discr_source
  val_discr_source Hv
  sim_pures
  solve_rrel_refl

@[rocq_alias simuliris.tree_borrows.refl.log_rel_ref]
theorem logRel_ref (eₜ eₛ : Expr) :
    ⊢ logRel eₜ eₛ -∗ logRel (.ref eₜ) (.ref eₛ) := by
  unfold logRel genLogRel
  iintro #IH !> %π %xs #Hs -
  dsimp only [Language.substMap, Language.freeVars, borLang, freeVars, substMap]
  smart_sim_bind (substMap _ eₜ) (substMap _ eₛ) IH $$ %π %xs [] []
  · iapply substMapRel_weaken (Λ := borLang) _ _ _ _ (fun _ h => h) $$ Hs
  · itrivial
  iintro %t %s ⟨-, #Hv⟩
  discr_source
  val_discr_source Hv
  sim_pures
  solve_rrel_refl

@[rocq_alias simuliris.tree_borrows.refl.log_rel_copy]
theorem logRel_copy (eₜ eₛ : Expr) :
    ⊢ logRel eₜ eₛ -∗ logRel (.copy eₜ) (.copy eₛ) := by
  unfold logRel genLogRel
  iintro #IH !> %π %xs #Hs -
  dsimp only [Language.substMap, Language.freeVars, borLang, freeVars, substMap]
  smart_sim_bind (substMap _ eₜ) (substMap _ eₛ) IH $$ %π %xs [] []
  · iapply substMapRel_weaken (Λ := borLang) _ _ _ _ (fun _ h => h) $$ Hs
  · itrivial
  iintro %t %s ⟨-, #Hv⟩
  discr_source
  val_discr_source Hv
  iapply sim_copy_public $$ []
  · iapply rrel_place
    iassumption
  iintro %vₜ %vₛ H
  sim_val
  imodintro
  isplit
  · itrivial
  iapply (rrel_valueRel ..).mpr $$ H

@[rocq_alias simuliris.tree_borrows.refl.log_rel_write]
theorem logRel_write (t₁ s₁ t₂ s₂ : Expr) :
    ⊢ logRel t₁ s₁ -∗ logRel t₂ s₂ -∗ logRel (.write t₁ t₂) (.write s₁ s₂) := by
  unfold logRel genLogRel
  iintro #IH₁ #IH₂ !> %π %xs #Hs -
  dsimp only [Language.substMap, Language.freeVars, borLang, freeVars, substMap]
  smart_sim_bind (substMap _ t₂) (substMap _ s₂) IH₂ $$ %π %xs [] []
  · iapply substMapRel_weaken (Λ := borLang) _ _ _ _ ?_ $$ Hs
    intro k hk
    simp only [mem_union] at hk ⊢
    grind only
  · itrivial
  iintro %u₁ %v₁ ⟨-, #Hv₁⟩
  smart_sim_bind (substMap _ t₁) (substMap _ s₁) IH₁ $$ %π %xs [] []
  · iapply substMapRel_weaken (Λ := borLang) _ _ _ _ ?_ $$ Hs
    intro k hk
    simp only [mem_union] at hk ⊢
    grind only
  · itrivial
  iintro %u₂ %v₂ ⟨-, #Hv₂⟩
  discr_source
  val_discr_source Hv₂
  val_discr_source Hv₁
  iapply sim_write_public $$ [] Hv₁
  · iapply rrel_place
    iassumption
  solve_rrel_refl

@[rocq_alias simuliris.tree_borrows.refl.log_rel_retag]
theorem logRel_retag (t₁ s₁ t₂ s₂ : Expr) (pk : PointerKind) (im : InteriorMut) (T : Nat) (k : RetagKind) :
    ⊢ logRel t₁ s₁ -∗ logRel t₂ s₂ -∗ logRel (.retag t₁ t₂ pk im T k) (.retag s₁ s₂ pk im T k) := by
  unfold logRel genLogRel
  iintro #IH₁ #IH₂ !> %π %xs #Hs -
  dsimp only [Language.substMap, Language.freeVars, borLang, freeVars, substMap]
  smart_sim_bind (substMap _ t₂) (substMap _ s₂) IH₂ $$ %π %xs [] []
  · iapply substMapRel_weaken (Λ := borLang) _ _ _ _ ?_ $$ Hs
    intro k hk
    simp only [mem_union] at hk ⊢
    grind only
  · itrivial
  iintro %u₁ %v₁ ⟨-, #Hv₁⟩
  smart_sim_bind (substMap _ t₁) (substMap _ s₁) IH₁ $$ %π %xs [] []
  · iapply substMapRel_weaken (Λ := borLang) _ _ _ _ ?_ $$ Hs
    intro k hk
    simp only [mem_union] at hk ⊢
    grind only
  · itrivial
  iintro %u₂ %v₂ ⟨-, #Hv₂⟩
  discr_source
  val_discr_source Hv₂
  val_discr_source Hv₁
  iapply sim_retag_public $$ []
  · iapply valueRel_ptr
    iassumption
  iintro %t H
  sim_val
  imodintro
  isplit
  · itrivial
  iapply (rrel_valueRel ..).mpr $$ H

@[rocq_alias simuliris.tree_borrows.refl.sim_case]
private theorem sim_case (π : ThreadId) (eₜ eₛ : Expr) (ts ss : List Expr)
    (Ψ : Expr → Expr → IProp GF) :
    ⊢ simV rrel π eₜ eₛ -∗
      ([∗list] t; s ∈ ts; ss, simE Ψ π t s) -∗
      simE Ψ π (.case_ eₜ ts) (.case_ eₛ ss) := by
  iintro He Hel
  smart_sim_bind eₜ eₛ He
  iintro %t %s Hv
  discr_source
  val_discr_source Hv
  rename_i i es hi hs
  ihave %hlen := bigSepL2_length $$ Hel
  have hb : i.toNat < ts.length := hlen.symm ▸ (List.getElem?_eq_some_iff.mp hs).choose
  have ht := List.getElem?_eq_getElem hb
  target_case
  source_case
  sim_pures
  iapply bigSepL2_lookup ht hs $$ Hel

@[rocq_alias simuliris.tree_borrows.refl.log_rel_case]
theorem logRel_case (eₜ eₛ : Expr) (ts ss : List Expr) :
    ⊢ logRel eₜ eₛ -∗ ([∗list] t; s ∈ ts; ss, logRel t s) -∗
      logRel (.case_ eₜ ts) (.case_ eₛ ss) := by
  unfold logRel genLogRel
  iintro #IH₁ #IH₂ !> %π %xs #Hs -
  dsimp only [Language.substMap, Language.freeVars, borLang, substMap]
  to_sim
  iapply sim_case
  · simp only [true_sep.to_eq]
    iapply IH₁ $$ %π %xs [] []
    · iapply substMapRel_weaken (Λ := borLang) _ _ _ _ ?_ $$ Hs
      intro k hk
      simp only [mem_union] at hk ⊢
      exact hk.imp (freeVars_case_1 eₜ ts k) (freeVars_case_1 eₛ ss k)
    · itrivial
  simp only [substMapList_eq_map, (bigSepL2_map _ _).to_eq]
  iapply bigSepL2_impl $$ IH₂
  iintro !> %i %t %s %ht %hs #He
  sim_finish
  iapply He $$ %π %xs [] []
  · iapply substMapRel_weaken (Λ := borLang) _ _ _ _ ?_ $$ Hs
    intro k hk
    simp only [mem_union] at hk ⊢
    exact hk.imp (freeVars_case_2 _ _ _ (List.mem_of_getElem? ht) k)
      (freeVars_case_2 _ _ _ (List.mem_of_getElem? hs) k)
  · itrivial

@[rocq_alias simuliris.tree_borrows.refl.log_rel_while]
theorem logRel_while (t₁ s₁ t₂ s₂ : Expr) :
    ⊢ logRel t₁ s₁ -∗ logRel t₂ s₂ -∗ logRel (.while_ t₁ t₂) (.while_ s₁ s₂) := by
  unfold logRel genLogRel
  iintro #IH₁ #IH₂ !> %π %xs #Hs -
  dsimp only [Language.substMap, Language.freeVars, borLang, freeVars, substMap]
  to_sim
  iapply sim_while_while iprop(emp) $$ []
  · itrivial
  iintro !> -
  iapply sim_case
  · simp only [true_sep.to_eq]
    iapply IH₁ $$ %π %xs [] []
    · iapply substMapRel_weaken (Λ := borLang) _ _ _ _ ?_ $$ Hs
      intro k hk
      simp only [mem_union] at hk ⊢
      grind only
    · itrivial
  iapply bigSepL2_cons.mpr
  isplitl
  · iapply simExpr_base
    ileft
    have hl : ⊢ True ∗ rrel (.val [.poison]) (.val [.poison]) -∗
        liftPost (Λ := borLang) (fun t u => iprop(True ∗ rrel t u)) (.val [.poison]) (.val [.poison]) :=
      liftPost_val (Λ := borLang) (fun t u => iprop(True ∗ rrel t u)) (.val [.poison]) (.val [.poison])
    iapply hl
    isplit
    · itrivial
    iapply (rrel_valueRel ..).mpr
    iapply valueRel_poison
  iapply bigSepL2_singleton.mpr
  smart_sim_bind (substMap _ t₂) (substMap _ s₂) IH₂ $$ %π %xs [] []
  · iapply substMapRel_weaken (Λ := borLang) _ _ _ _ ?_ $$ Hs
    intro k hk
    simp only [mem_union] at hk ⊢
    grind only
  · itrivial
  iintro %t %s -
  sim_pures
  iapply simExpr_base
  iright
  isplit
  · exact pure_intro rfl
  isplit
  · exact pure_intro rfl
  itrivial

@[rocq_alias simuliris.tree_borrows.refl.log_rel_fork]
theorem logRel_fork (eₜ eₛ : Expr) :
    logRel eₜ eₛ ⊢ logRel (.fork eₜ) (.fork eₛ) := by
  unfold logRel genLogRel
  iintro #IH !> %π %xs #Hs -
  dsimp only [Language.substMap, Language.freeVars, borLang, freeVars, substMap]
  to_sim
  iapply sim_fork $$ []
  · solve_rrel_refl
  iintro %π'
  simp only [true_sep.to_eq]
  iapply IH $$ %π' %xs Hs []
  itrivial

@[rocq_alias simuliris.tree_borrows.refl.log_rel_alloc]
theorem logRel_alloc (T : Nat) : ⊢ logRel (.alloc T) (.alloc T) := by
  unfold logRel genLogRel
  iintro !> %π %xs #Hs -
  dsimp only [Language.substMap, Language.freeVars, borLang, freeVars, substMap]
  to_sim
  iapply sim_alloc_public
  iintro %t %l Hp Hr
  sim_val
  imodintro
  iframe Hr

@[rocq_alias simuliris.tree_borrows.refl.log_rel_free]
theorem logRel_free (eₜ eₛ : Expr) :
    logRel eₜ eₛ ⊢ logRel (.free eₜ) (.free eₛ) := by
  unfold logRel genLogRel
  iintro #IH !> %π %xs #Hs -
  dsimp only [Language.substMap, Language.freeVars, borLang, freeVars, substMap]
  smart_sim_bind (substMap _ eₜ) (substMap _ eₛ) IH $$ %π %xs [] []
  · iapply substMapRel_weaken (Λ := borLang) _ _ _ _ (fun _ h => h) $$ Hs
  · itrivial
  iintro %t %s ⟨-, #Hv⟩
  discr_source
  val_discr_source Hv
  iapply sim_free_public $$ []
  · iapply rrel_place
    iassumption
  solve_rrel_refl

@[rocq_alias simuliris.tree_borrows.refl.log_rel_result]
theorem logRel_result (t s : Result) : rrel t s ⊢ logRel (ofResult t) (ofResult s) := by
  unfold logRel genLogRel
  iintro #Hv !> %π %xs #Hs -
  dsimp only [Language.substMap, borLang]
  rw [substMap_ofResult, substMap_ofResult]
  sim_val
  imodintro
  iframe Hv

end LogRel

section Refl

@[rocq_alias simuliris.tree_borrows.refl.sb_log_rel_structural]
theorem sb_logRelStructural : LogRelStructural (GF := GF) TreeBorrowsWf := by
  intro t s ht hs hw he
  dsimp only [ht, hs] at he hw ⊢
  clear ht hs
  cases s <;> cases t <;> cases he
  all_goals
    simp only [exprSplitHead, bigSepL2_cons.to_eq, bigSepL2_nil.to_eq, sep_emp.to_eq]
    iintro IH
    try icases IH with ⟨IH, IH₁⟩
  · rename_i v
    have hv : valueRel v v ⊢ logRel (.val v) (.val v) := logRel_result (.val v) (.val v)
    iapply hv
    iapply valueWf_sound v hw
  · iapply logRel_var
  · iapply logRel_call $$ IH IH₁
  · iapply logRel_initcall
  · iapply logRel_endcall $$ IH
  · iapply logRel_proj $$ IH IH₁
  · iapply logRel_conc $$ IH IH₁
  · iapply logRel_binop $$ IH IH₁
  · exact False.elim hw
  · iapply logRel_deref $$ IH
  · iapply logRel_ref $$ IH
  · iapply logRel_copy $$ IH
  · iapply logRel_write $$ IH IH₁
  · iapply logRel_alloc
  · iapply logRel_free $$ IH
  · iapply logRel_retag $$ IH IH₁
  · iapply logRel_let $$ IH IH₁
  · iapply logRel_case $$ IH IH₁
  · iapply logRel_fork $$ IH
  · iapply logRel_while $$ IH IH₁

@[rocq_alias simuliris.tree_borrows.refl.log_rel_refl]
theorem logRel_refl (e : Expr) (hw : ExprWf e) : ⊢ logRel e e :=
  LogRelStructural.logRel_refl TreeBorrowsWf e sb_logRelStructural hw

@[rocq_alias simuliris.tree_borrows.refl.log_rel_ctx]
theorem logRel_ctx (C : Ctx) (t s : Expr) (hw : CtxWf C) :
    ⊢ logRel t s -∗ logRel (fillCtx C t) (fillCtx C s) :=
  LogRelStructural.logRel_ctx TreeBorrowsWf C t s sb_logRelStructural hw

@[rocq_alias simuliris.tree_borrows.refl.log_rel_ectx]
theorem logRel_ectx (K : Ectx) (t s : Expr) (hw : EctxWf K) :
    ⊢ logRel t s -∗ logRel (fill K t) (fill K s) :=
  LogRelStructural.logRel_ectx TreeBorrowsWf K t s sb_logRelStructural hw

@[rocq_alias simuliris.tree_borrows.refl.log_rel_closed_1]
theorem logRel_closed_1 (t s : Expr) (π : ThreadId) (h : freeVars t ∪ freeVars s = ∅) :
    logRel t s ⊢ simV (fun x y => rrel x y) π t s := by
  iintro #Hrel
  iapply sim_mono (Λ := borLang) (fun x y => iprop(True ∗ rrel x y)) _ π $$ []
  · iintro %x %y ⟨-, H⟩
    iexact H
  iapply genLogRel_closed_1 (Λ := borLang) rrel (fun _ => iprop(True)) t s π h $$ Hrel []
  itrivial

end Refl
end Simuliris.TreeBorrows
