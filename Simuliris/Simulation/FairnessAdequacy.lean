/-
Copyright (c) Iris developers and Simuliris developers
Released under the BSD 3-Clause license as described in LICENSE.
Port of simuliris/theories/simulation/fairness_adequacy.v at 669e5f6.
-/
module

public import Iris.Algebra.GenMap
public import Iris.Algebra.LeibnizSet
public import Iris.Algebra.List
public import Iris.BI.Lib.Fixpoint
public import Iris.ProofMode
public import Simuliris.Simulation.Language
public import Simuliris.Simulation.Fairness
public import Simuliris.Simulation.Slsls
public import Simuliris.Simulation.ClosedSim
public import Simuliris.Logic.Satisfiable

/-! Fairness adequacy for the closed simulation on paired thread pools. -/

@[expose] public section

namespace Simuliris
open Iris Iris.BI Iris.OFE Stdpp BigSepL BigSepL2
open Iris.Std (LawfulSet FiniteSet)
local stepindex Nat

section FixLang
variable {PROP : Type _} [BI PROP] [upd : BIUpdate PROP] [aff : BIAffine PROP]
variable [pf : BIPersistentlyForall PROP] {Λ : Language} [s : SimulirisGS PROP Λ]
local bi PROP

abbrev PairPool (Λ : Language) := List (Λ.expr × Λ.expr)
abbrev PairPool.tgt (P : PairPool Λ) : TPool Λ := P.map Prod.fst
abbrev PairPool.src (P : PairPool Λ) : TPool Λ := P.map Prod.snd

@[rocq_alias simuliris.simulation.fairness_adequacy.all_values]
def AllValues (O : GSet Nat) (P : PairPool Λ) : Prop :=
  ∀ i : Nat, i ∈ O → ∃ vₜ vₛ, P[i]? = some (ofVal vₜ, ofVal vₛ)

abbrev MustStepFunc (PROP : Type _) (Λ : Language) := PairPool Λ → GSet Nat → Delays → PROP

@[rocq_alias simuliris.simulation.fairness_adequacy.must_step_inner]
def mustStepInner (post : PairPool Λ → PROP) (mustStep : MustStepFunc PROP Λ)
    (P : PairPool Λ) (O : GSet Nat) (D : Delays) : PROP :=
  iprop(∀ pₜ σₜ pₛ σₛ, stateInterp pₜ σₜ pₛ σₛ P.src ∗
    ⌜PoolSafe pₛ P.src σₛ⌝ ∗ ⌜DelaysFor P.tgt D⌝ ==∗ (
    -- Every thread still owing a step is a value on both sides.
    (⌜AllValues O P⌝ ∗ stateInterp pₜ σₜ pₛ σₛ P.src ∗ post P) ∨
    -- An arbitrary finite source execution while the target stays still.
    (∃ (P' : PairPool Λ), ∃ σₛ' I, ⌜PoolSteps pₛ P.src σₛ I P'.src σₛ'⌝ ∗
      ⌜P'.tgt = P.tgt⌝ ∗ stateInterp pₜ σₜ pₛ σₛ' P'.src ∗
      mustStep P' (O \ LawfulSet.ofList I) D) ∨
    -- Every fair target step can be matched. No target reducibility premise.
    (∀ Tₜ' D' i σₜ', ⌜FairPoolStep pₜ P.tgt D σₜ i Tₜ' D' σₜ'⌝ ==∗
      ∃ (P' : PairPool Λ), ∃ σₛ' I, ⌜P'.tgt = Tₜ'⌝ ∗ ⌜PoolSteps pₛ P.src σₛ I P'.src σₛ'⌝ ∗
        stateInterp pₜ σₜ' pₛ σₛ' P'.src ∗ mustStep P' (O \ LawfulSet.ofList I) D')))

-- Use the discrete set OFE on the existing carrier, as in Iris's TotalAdequacy.
local instance : OFE (GSet Nat) := OFE.ofDiscrete _
local instance : OFE.Discrete (GSet Nat) := ⟨fun h => h⟩

abbrev MustStepArg (Λ : Language) := (PairPool Λ × GSet Nat) × Delays

@[rocq_alias simuliris.simulation.fairness_adequacy.must_step]
def mustStep (post : PairPool Λ → PROP) : MustStepFunc PROP Λ :=
  curry3 (bi_least_fixpoint (fun R : MustStepArg Λ → PROP =>
    uncurry3 (mustStepInner post (curry3 R))))

@[rocq_alias simuliris.simulation.fairness_adequacy.sim_pool_inner]
def simPoolInner (simPool : PairPool Λ → PROP) (P : PairPool Λ) : PROP :=
  iprop(∀ D, mustStep simPool P (threads P.tgt) D)

@[rocq_alias simuliris.simulation.fairness_adequacy.sim_pool]
def simPool : PairPool Λ → PROP := bi_greatest_fixpoint simPoolInner

@[rocq_alias simuliris.simulation.fairness_adequacy.must_step_inner_mono]
theorem mustStepInner_mono {PROP : Type _} [BI PROP] [BIUpdate PROP] [BIAffine PROP] [BIPersistentlyForall PROP]
    {Λ : Language} [SimulirisGS PROP Λ]
    (pool pool' : PairPool Λ → PROP) (R R' : MustStepFunc PROP Λ) (P O D) :
    ⊢ (∀ P, pool P -∗ pool' P) -∗
      (∀ P O D, R P O D -∗ (∀ P, pool P -∗ pool' P) -∗ R' P O D) -∗
      mustStepInner pool R P O D -∗ mustStepInner pool' R' P O D := by
  iintro Hpool Hrec
  unfold mustStepInner
  iintro Hinner %pₜ %σₜ %pₛ %σₛ H
  imod Hinner $$ H with ⟨Hval|⟨Hstutter|Hstep⟩⟩
  · imodintro
    ileft
    icases Hval with ⟨$, $, Hsim⟩
    iapply Hpool $$ Hsim
  · imodintro
    iright
    ileft
    icases Hstutter with ⟨%P', %σ, %I, Hsteps, Heq, HP, Hr⟩
    iexists P', σ, I
    iframe Hsteps Heq HP
    iapply Hrec $$ Hr Hpool
  · imodintro
    iright
    iright
    iintro %Tₜ' %D' %i %σₜ' Hfair
    imod Hstep $$ Hfair with ⟨%P', %σₛ', %I, Heq, Hsteps, Hsi, Hr⟩
    imodintro
    iexists P', σₛ', I
    iframe Heq Hsteps Hsi
    iapply Hrec $$ Hr Hpool

@[rocq_alias simuliris.simulation.fairness_adequacy.free_discrete_prod_ne]
local instance freeDiscreteProd_ne {PROP : Type _} [BI PROP] [BIUpdate PROP] [BIAffine PROP] [BIPersistentlyForall PROP]
    {Λ : Language} [SimulirisGS PROP Λ]
    (Φ : MustStepArg Λ → PROP) : NonExpansive Φ where
  ne _ _ _ h := .of_eq (congrArg Φ (discrete h))

@[rocq_alias simuliris.simulation.fairness_adequacy.free_discrete_expr_ne]
local instance freeDiscreteExpr_ne {PROP : Type _} [BI PROP] [BIUpdate PROP] [BIAffine PROP] [BIPersistentlyForall PROP]
    {Λ : Language} [SimulirisGS PROP Λ]
    (Φ : PairPool Λ → PROP) : NonExpansive Φ where
  ne _ _ _ h := .of_eq (congrArg Φ (discrete h))

@[rocq_alias simuliris.simulation.fairness_adequacy.must_step_body_mono]
local instance mustStepBody_mono {PROP : Type _} [BI PROP] [BIUpdate PROP] [BIAffine PROP] [BIPersistentlyForall PROP]
    {Λ : Language} [SimulirisGS PROP Λ]
    (post : PairPool Λ → PROP) :
    BIMonoPred (fun R : MustStepArg Λ → PROP => uncurry3 (mustStepInner post (curry3 R))) where
  mono_pred {_ _} _ _ := by
    iintro #H %x
    obtain ⟨⟨P, O⟩, D⟩ := x
    unfold uncurry3
    iapply mustStepInner_mono $$ [] []
    · iintro %_ H'
      iexact H'
    · iintro %Q %U %E H' _
      iapply H $$ %((Q, U), E) H'
  mono_pred_ne := inferInstance

@[rocq_alias simuliris.simulation.fairness_adequacy.must_step_mono]
theorem mustStep_mono {PROP : Type _} [BI PROP] [BIUpdate PROP] [BIAffine PROP] [BIPersistentlyForall PROP]
    {Λ : Language} [SimulirisGS PROP Λ]
    (pool pool' : PairPool Λ → PROP) (P O D) :
    ⊢ (∀ P, pool P -∗ pool' P) -∗ mustStep pool P O D -∗ mustStep pool' P O D := by
  unfold mustStep
  iintro Hmon Hmust
  irevert Hmon
  iapply least_fixpoint_ind _ (fun x : MustStepArg Λ => iprop(
    (∀ P, pool P -∗ pool' P) -∗ bi_least_fixpoint
      (fun R => uncurry3 (mustStepInner pool' (curry3 R))) x)) $$ [] Hmust
  clear P O D
  iintro !> %x Hinner Hmon
  obtain ⟨⟨P, O⟩, D⟩ := x
  rw [least_fixpoint_unfold (fun R => uncurry3 (mustStepInner pool' (curry3 R)))
    (x := ((P, O), D))]
  unfold uncurry3
  iapply mustStepInner_mono $$ Hmon [] Hinner
  iintro %Q %U %E Hpost Hmon
  ihave Hpost := and_elim_l $$ Hpost
  iapply Hpost $$ Hmon

@[rocq_alias simuliris.simulation.fairness_adequacy.sim_pool_body_mono]
instance simPoolBody_mono {PROP : Type _} [BI PROP] [BIUpdate PROP] [BIAffine PROP] [BIPersistentlyForall PROP]
    {Λ : Language} [SimulirisGS PROP Λ] :
    BIMonoPred (simPoolInner (PROP := PROP) (Λ := Λ)) where
  mono_pred {_ _} _ _ := by
    iintro #H %L
    unfold simPoolInner
    iintro Hi %D
    iapply mustStep_mono $$ H Hi
  mono_pred_ne := inferInstance

@[rocq_alias simuliris.simulation.fairness_adequacy.must_step_ind]
theorem mustStep_ind {PROP : Type _} [BI PROP] [BIUpdate PROP] [BIAffine PROP] [BIPersistentlyForall PROP]
    {Λ : Language} [SimulirisGS PROP Λ]
    (F : MustStepFunc PROP Λ) (pool : PairPool Λ → PROP) (P O D) :
    ⊢ (□ ∀ P O D, mustStepInner pool F P O D -∗ F P O D) -∗
      mustStep pool P O D -∗ F P O D := by
  iintro #IH HM
  unfold mustStep
  iapply least_fixpoint_iter _ (Φ := uncurry3 F) $$ [] HM
  iintro !> %x
  obtain ⟨⟨Q, U⟩, E⟩ := x
  rw [curry3_uncurry3]
  iintro H
  iapply IH $$ H

@[rocq_alias simuliris.simulation.fairness_adequacy.must_step_unfold]
theorem mustStep_unfold {PROP : Type _} [BI PROP] [BIUpdate PROP] [BIAffine PROP] [BIPersistentlyForall PROP]
    {Λ : Language} [SimulirisGS PROP Λ]
    (R : PairPool Λ → PROP) (P O D) :
    mustStep R P O D = mustStepInner R (mustStep R) P O D :=
  least_fixpoint_unfold (fun r => uncurry3 (mustStepInner R (curry3 r))) (x := ((P, O), D))

@[rocq_alias simuliris.simulation.fairness_adequacy.sim_pool_coind]
theorem simPool_coind {PROP : Type _} [BI PROP] [BIUpdate PROP] [BIAffine PROP] [BIPersistentlyForall PROP]
    {Λ : Language} [SimulirisGS PROP Λ]
    (F : PairPool Λ → PROP) (P) :
    ⊢ (□ ∀ (P : PairPool Λ), ∀ D, F P -∗ mustStep F P (threads P.tgt) D) -∗
      F P -∗ simPool P := by
  iintro #IH HF
  unfold simPool
  iapply greatest_fixpoint_coiter _ F $$ [] HF
  iintro !> %L HF
  unfold simPoolInner
  iintro %D
  iapply IH $$ HF

@[rocq_alias simuliris.simulation.fairness_adequacy.sim_pool_unfold]
theorem simPool_unfold {PROP : Type _} [BI PROP] [BIUpdate PROP] [BIAffine PROP] [BIPersistentlyForall PROP]
    {Λ : Language} [SimulirisGS PROP Λ]
    (P : PairPool Λ) :
    simPool (PROP := PROP) P = iprop(∀ D, mustStep simPool P (threads P.tgt) D) :=
  greatest_fixpoint_unfold simPoolInner (x := P)

/-! The outer coinduction uses all the thread simulations. Its step
inducts on the threads owing a step, the selected thread's least
fixpoint and finally the thread's delay. -/

@[rocq_alias simuliris.simulation.fairness_adequacy.csim_expr_all]
def csimExprAll (π : Nat) (P : PairPool Λ) : PROP :=
  iprop([∗list] i ↦ p ∈ P, csimExpr (liftPost (extRel (π + i))) (π + i) p.1 p.2)

@[rocq_alias simuliris.simulation.fairness_adequacy.must_step_all]
abbrev mustStepAll (π : Nat) : MustStepFunc PROP Λ := mustStep (csimExprAll π)

theorem PairPool.lookup_pair {P : PairPool Λ} {i : Nat} {t u : Λ.expr}
    (ht : P.tgt[i]? = some t) (hu : P.src[i]? = some u) : P[i]? = some (t, u) := by
  simp only [PairPool.tgt, PairPool.src, List.getElem?_map] at ht hu
  cases h : P[i]? with
  | none => simp [h] at ht
  | some pair =>
    simp [h] at ht hu
    rw [← ht, ← hu]

@[rocq_alias simuliris.simulation.fairness_adequacy.must_step_all_add_values]
theorem mustStepAll_add_values (P : PairPool Λ) (O O' : GSet Nat) (D : Delays) (π : Nat)
    (hall : ∀ i : Nat, i ∈ O' → i ∈ O ∨ ∃ vₜ vₛ, P[i]? = some (ofVal vₜ, ofVal vₛ)) :
    ⊢ mustStepAll π P O D -∗ mustStepAll π P O' D := by
  iintro Hopen
  unfold mustStepAll
  iapply mustStep_ind (fun P O D => iprop(∀ (O' : GSet Nat),
    ⌜∀ i : Nat, i ∈ O' → i ∈ O ∨ ∃ vₜ vₛ, P[i]? = some (ofVal vₜ, ofVal vₛ)⌝ -∗
      mustStep (csimExprAll π) P O' D)) (csimExprAll π) $$ [] Hopen %O' %hall
  clear hall P O O' D
  iintro !> %P %O %D Hinner %O' %hel
  rw [mustStep_unfold _ P O' D]
  unfold mustStepInner
  iintro %pₜ %σₜ %pₛ %σₛ H
  imod Hinner $$ H with ⟨Hbase|⟨Hstutter|Hstep⟩⟩
  · imodintro
    ileft
    icases Hbase with ⟨%hb, $⟩
    ipureintro
    intro i hi
    exact (hel i hi).elim (hb i) id
  · imodintro
    iright
    ileft
    icases Hstutter with ⟨%P', %σₛ', %I, %hs, %ht, Hsi, IH⟩
    iexists P', σₛ', I
    iframe Hsi
    isplitr
    · ipureintro
      exact hs
    isplitr
    · ipureintro
      exact ht
    iapply IH
    ipureintro
    intro i hi
    obtain ⟨hi, hn⟩ := LawfulSet.mem_diff.mp hi
    rcases hel i hi with ho | ⟨vₜ, vₛ, hlook⟩
    · exact .inl (LawfulSet.mem_diff.mpr ⟨ho, hn⟩)
    · have hs' := pool_steps_value_preservation pₛ vₛ _ _ i _ _ _ hs
        (by simp [PairPool.src, hlook])
      have ht' : P'.tgt[i]? = some (ofVal vₜ) := by rw [ht]; simp [PairPool.tgt, hlook]
      exact .inr ⟨vₜ, vₛ, PairPool.lookup_pair ht' hs'⟩
  · imodintro
    iright
    iright
    iintro %Tₜ' %D' %i %σₜ' %hfair
    imod Hstep $$ %Tₜ' %D' %i %σₜ' %hfair with ⟨%P', %σₛ', %I, %heq, %hs, Hsi, IH⟩
    imodintro
    iexists P', σₛ', I
    iframe Hsi
    isplitr
    · ipureintro
      exact heq
    isplitr
    · ipureintro
      exact hs
    iapply IH
    ipureintro
    intro j hj
    obtain ⟨hj, hn⟩ := LawfulSet.mem_diff.mp hj
    rcases hel j hj with ho | ⟨vₜ, vₛ, hlook⟩
    · exact .inl (LawfulSet.mem_diff.mpr ⟨ho, hn⟩)
    · have hs' := pool_steps_value_preservation pₛ vₛ _ _ j _ _ _ hs
        (by simp [PairPool.src, hlook])
      rw [← heq] at hfair
      obtain ⟨hp, _⟩ := (fair_pool_step_iff _ _ _ _ _ _ _ _).mp hfair
      have ht' := pool_step_value_preservation pₜ vₜ _ _ j _ _ _ hp
        (by simp [PairPool.tgt, hlook])
      exact .inr ⟨vₜ, vₛ, PairPool.lookup_pair ht' hs'⟩

@[rocq_alias simuliris.simulation.fairness_adequacy.must_step_all_weaken]
theorem mustStepAll_weaken (P : PairPool Λ) (O O' : GSet Nat) (D : Delays) (π : Nat)
    (hsub : O' ⊆ O) :
    ⊢ mustStepAll π P O D -∗ mustStepAll π P O' D :=
  mustStepAll_add_values P O O' D π (fun i h => .inl (hsub i h))

@[rocq_alias simuliris.simulation.fairness_adequacy.must_step_all_delays_for]
theorem mustStepAll_delays_for (P : PairPool Λ) (O : GSet Nat) (D : Delays) (π : Nat) :
    ⊢ (⌜DelaysFor P.tgt D⌝ -∗ mustStepAll π P O D) -∗ mustStepAll π P O D := by
  unfold mustStepAll
  rw [mustStep_unfold]
  unfold mustStepInner
  iintro Hsim %pₜ %σₜ %pₛ %σₛ ⟨Hsi, Hsafe, %hdel⟩
  iapply Hsim $$ %hdel %pₜ %σₜ %pₛ %σₛ [Hsi Hsafe]
  iframe Hsi Hsafe
  ipureintro
  exact hdel

@[rocq_alias simuliris.simulation.fairness_adequacy.csim_expr_all_wo]
def csimExprAllWo (π : Nat) (P : PairPool Λ) (O : GSet Nat) : PROP :=
  iprop([∗list] k ↦ p ∈ P, if k ∈ O then emp else
    csimExpr (liftPost (extRel (π + k))) (π + k) p.1 p.2)

@[rocq_alias simuliris.simulation.fairness_adequacy.csim_expr_all_to_wo]
theorem csimExprAll_to_wo (P : PairPool Λ) (π : Nat) :
    csimExprAll (PROP := PROP) π P = csimExprAllWo π P ∅ := by
  unfold csimExprAll csimExprAllWo
  simp only [ite_eq_right LawfulSet.mem_empty]

@[rocq_alias simuliris.simulation.fairness_adequacy.csim_expr_all_wo_split]
theorem csimExprAllWo_split (P : PairPool Λ) (O : GSet Nat) (i : Nat) (eₜ eₛ : Λ.expr) (π : Nat)
    (hlook : P[i]? = some (eₜ, eₛ)) (hel : i ∉ O) :
    csimExprAllWo (PROP := PROP) π P O =
      iprop(csimExpr (liftPost (extRel (π + i))) (π + i) eₜ eₛ ∗ csimExprAllWo π P (O ∪ {i})) := by
  unfold csimExprAllWo
  rw [(bigSepL_delete_cond hlook).to_eq, ite_eq_right hel]
  congr 2
  funext k p
  by_cases h : k = i
  · simp [h, LawfulSet.mem_union]
  · simp [h, Ne.symm h, LawfulSet.mem_union]

@[rocq_alias simuliris.simulation.fairness_adequacy.csim_expr_all_wo_insert]
theorem csimExprAllWo_insert (i : Nat) (O : GSet Nat) (P : PairPool Λ) (eₜ eₛ : Λ.expr)
    (π : Nat) (hel : i ∈ O) :
    csimExprAllWo (PROP := PROP) π P O = csimExprAllWo π (P.set i (eₜ, eₛ)) O := by
  cases hlook : P[i]? with
  | none => rw [List.set_eq_of_length_le (List.getElem?_eq_none_iff.mp hlook)]
  | some pair =>
    unfold csimExprAllWo
    apply BIBase.BiEntails.to_eq
    constructor
    · iintro H
      icases bigSepL_insert_acc hlook $$ H with ⟨_, H⟩
      ispecialize H $$ %(eₜ, eₛ)
      simp only [ite_eq_left hel]
      iapply H
      itrivial
    · iintro H
      have h' : (P.set i (eₜ, eₛ))[i]? = some (eₜ, eₛ) :=
        List.getElem?_set_self (List.getElem?_eq_some_iff.mp hlook).choose
      icases bigSepL_insert_acc h' $$ H with ⟨_, H⟩
      ispecialize H $$ %pair
      simp only [ite_eq_left hel, List.set_set, list_insert_id hlook]
      iapply H
      itrivial

@[rocq_alias simuliris.simulation.fairness_adequacy.csim_expr_all_wo_app]
theorem csimExprAllWo_app (O : GSet Nat) (P₁ P₂ : PairPool Λ)
    (hlt : ∀ i : Nat, i ∈ O → i < P₁.length) :
    iprop(csimExprAllWo (PROP := PROP) 0 P₁ O ∗ csimExprAll P₁.length P₂) =
      csimExprAllWo 0 (P₁ ++ P₂) O := by
  unfold csimExprAllWo csimExprAll
  rw [bigSepL_append.to_eq]
  congr 2
  funext k p
  have hn : k + P₁.length ∉ O := fun h => (Nat.not_lt_of_le (Nat.le_add_left _ _)) (hlt _ h)
  rw [ite_eq_right hn, Nat.zero_add, Nat.add_comm k]

@[rocq_alias simuliris.simulation.fairness_adequacy.csim_expr_all_app]
theorem csimExprAll_app (P₁ P₂ : PairPool Λ) :
    csimExprAll (PROP := PROP) 0 (P₁ ++ P₂) = iprop(csimExprAll 0 P₁ ∗ csimExprAll P₁.length P₂) := by
  rw [csimExprAll_to_wo, ← csimExprAllWo_app _ _ _ (fun _ h => (LawfulSet.mem_empty h).elim),
    csimExprAll_to_wo P₁]

@[rocq_alias simuliris.simulation.fairness_adequacy.csim_expr_target_step_unfold]
theorem csimExpr_target_step_unfold (T : TPool Λ) (i : Nat) (pₜ pₛ : Prog Λ)
    (σₜ σₛ eₜ eₛ eₜ' σₜ' efsₜ)
    (hlook : T[i]? = some eₛ) (hprim : PrimStep pₜ eₜ σₜ eₜ' σₜ' efsₜ)
    (hsafe : PoolSafe pₛ T σₛ) :
    ⊢ stateInterp pₜ σₜ pₛ σₛ T -∗ csimExpr (liftPost (extRel i)) i eₜ eₛ ==∗
      ∃ eₛ' σₛ' efsₛ I, csimExpr (liftPost (extRel i)) i eₜ' eₛ' ∗
        stateInterp pₜ σₜ' pₛ σₛ' (T.set i eₛ' ++ efsₛ) ∗
        ⌜PoolSteps pₛ T σₛ I (T.set i eₛ' ++ efsₛ) σₛ'⌝ ∗
        ⌜efsₜ.length = efsₛ.length⌝ ∗ csimExprAll T.length (efsₜ.zip efsₛ) := by
  iintro Hsi Hsim
  ihave Hsim := (csimExpr_unfold ..).mp $$ Hsim
  imod Hsim $$ %pₜ %σₜ %pₛ %σₛ %T %Λ.emptyEctx [Hsi] with ⟨Hval|Hstep⟩
  · iframe Hsi
    ipureintro
    rw [fill_empty]
    exact ⟨hlook, hsafe⟩
  · icases Hval with ⟨%u, %σ', %_, _, Hpost⟩
    unfold liftPost
    icases Hpost with ⟨%vₜ, %_, %he, _⟩
    subst eₜ
    exact (val_prim_step _ _ _ _ _ _ hprim).elim
  icases Hstep with ⟨_, Hstep⟩
  imod Hstep $$ %eₜ' %efsₜ %σₜ' %hprim with ⟨Hstutter|Hproper⟩
  · imodintro
    icases Hstutter with ⟨%hefs, Hsi, Hsim⟩
    subst efsₜ
    iexists eₛ, σₛ, ([] : TPool Λ), ([] : List Nat)
    rw [List.append_nil, list_insert_id hlook]
    iframe Hsi Hsim
    isplitr
    · ipureintro
      exact .refl _ _
    isplitr
    · ipureintro
      rfl
    unfold csimExprAll
    rw [List.zip_nil_left]
    iapply bigSepL_nil.mpr
    itrivial
  · icases Hproper with ⟨%u', %u'', %σ', %σ'', %efsₛ, %hnfs, %hp, Hsi, Hsim, Hall⟩
    ihave %hlen := bigSepL2_length $$ Hall
    imodintro
    obtain ⟨I, hs, _⟩ := no_forks_then_prim_step_pool_steps T i pₛ _ _ _ _ _ _ _ hnfs hp hlook
    iexists u'', σ'', efsₛ, I
    rw [fill_empty]
    iframe Hsi Hsim
    isplitr
    · ipureintro
      exact hs
    isplitr
    · ipureintro
      exact hlen
    unfold csimExprAll
    ihave H := bigSepL2_alt.mp $$ Hall
    iapply and_elim_r $$ H

theorem PairPool.tgt_set (P : PairPool Λ) (i : Nat) (t u) :
    PairPool.tgt (Λ := Λ) (P.set i (t, u)) = P.tgt.set i t := List.map_set

theorem PairPool.src_set (P : PairPool Λ) (i : Nat) (t u) :
    PairPool.src (Λ := Λ) (P.set i (t, u)) = P.src.set i u := List.map_set

theorem PairPool.tgt_append_zip (P : PairPool Λ) {ts us : TPool Λ} (h : ts.length = us.length) :
    PairPool.tgt (Λ := Λ) (P ++ ts.zip us) = P.tgt ++ ts := by
  rw [PairPool.tgt, List.map_append, List.map_fst_zip (Nat.le_of_eq h)]

theorem PairPool.src_append_zip (P : PairPool Λ) {ts us : TPool Λ} (h : ts.length = us.length) :
    PairPool.src (Λ := Λ) (P ++ ts.zip us) = P.src ++ us := by
  rw [PairPool.src, List.map_append, List.map_snd_zip (Nat.le_of_eq h.symm)]

@[rocq_alias simuliris.simulation.fairness_adequacy.csim_expr_must_step_all_core_ind]
theorem csimExpr_mustStepAll_core_ind (P : PairPool Λ) (O : GSet Nat) (D : Delays) (i : Nat)
    (hel : i ∈ O) (hsub : O ⊆ threads P.tgt) :
    ⊢ (□ ∀ j D P', ⌜j ∈ O⌝ -∗ ⌜O \ {j} ⊆ threads (PairPool.tgt (Λ := Λ) P')⌝ -∗
        csimExprAll 0 P' -∗ mustStepAll 0 P' (O \ {j}) D) -∗
      csimExprAll 0 P -∗ mustStepAll 0 P O D := by
  iintro #IHO Hall
  obtain ⟨e, hmap⟩ := (threads_spec _ _).mp (hsub _ hel)
  rw [PairPool.tgt, List.getElem?_map] at hmap
  obtain ⟨⟨eₜ, eₛ⟩, hlook, rfl⟩ := Option.map_eq_some_iff.mp hmap
  clear hmap
  have hempty : (∅ : GSet Nat) ∪ {i} = {i} := by
    apply LawfulSet.ext
    intro k
    simp
  rw [csimExprAll_to_wo P, csimExprAllWo_split _ _ _ _ _ _ hlook LawfulSet.mem_empty,
    hempty, Nat.zero_add]
  icases Hall with ⟨Hsim, Hall⟩
  simp only [csimExpr_eq, closedGreatestDef_unfold]
  let F : SimFunc PROP Λ := fun Ψ π t u => iprop(∀ (P : PairPool Λ), ∀ D,
    ⌜P[i]? = some (t, u)⌝ -∗ ⌜i = π⌝ -∗ ⌜O ⊆ threads P.tgt⌝ -∗
    csimExprAllWo 0 P {i} -∗
    (∀ t u, Ψ t u -∗ liftPost (extRel i) t u) -∗ mustStepAll 0 P O D)
  have hne : NonExpansive F := by
    constructor
    intro n Ψ Ψ' h π t u
    refine forall_ne fun P => forall_ne fun D => ?_
    iterate 4 refine wand_ne.ne .rfl ?_
    exact wand_ne.ne (forall_ne fun t => forall_ne fun u => wand_ne.ne (h t u) .rfl) .rfl
  iapply closedLeastDef_strong_ind F closedGreatestDef closedGreatestDef_ne hne
    $$ [] Hsim %P %D %hlook %rfl %hsub Hall []
  rotate_left
  · iintro %_ %_ H
    iexact H
  clear hsub hlook P D eₜ eₛ
  iintro !> %Ψ %π %eₜ %eₛ Hsim
  unfold F
  iintro %P %D %hlook %heq %hsub Hall Hpost
  subst π
  have hit : P.tgt[i]? = some eₜ := by simp [PairPool.tgt, hlook]
  have his : P.src[i]? = some eₛ := by simp [PairPool.src, hlook]
  have hi := (List.getElem?_eq_some_iff.mp hlook).choose
  cases hval : toVal eₜ with
  | some vₜ =>
    unfold mustStepAll
    rw [mustStep_unfold]
    unfold csimExprInner mustStepInner
    iintro %pₜ %σₜ %pₛ %σₛ ⟨Hsi, %hsafe, %hdel⟩
    imod Hsim $$ %pₜ %σₜ %pₛ %σₛ %P.src %Λ.emptyEctx [Hsi] with ⟨Hval|Hstep⟩
    · iframe Hsi
      ipureintro
      rw [fill_empty]
      exact ⟨his, hsafe⟩
    · icases Hval with ⟨%u, %σₛ', %hnfs, Hsi, HΨ⟩
      ispecialize Hpost $$ HΨ
      unfold liftPost
      icases Hpost with ⟨%vₜ', %vₛ, %ht, %hu, Hval⟩
      rw [ht, to_of_val] at hval
      obtain rfl := Option.some.inj hval
      imodintro
      iright
      ileft
      obtain ⟨I, hs, _⟩ := no_forks_pool_steps P.src i pₛ _ _ _ _ hnfs his
      iexists (P.set i (eₜ, u)), σₛ', I
      rw [fill_empty, PairPool.src_set, PairPool.tgt_set, list_insert_id hit]
      isplitr
      · ipureintro
        exact hs
      isplitr
      · ipureintro
        rfl
      iframe Hsi
      iapply mustStepAll_weaken _ O _ _ _ (fun _ h => (LawfulSet.mem_diff.mp h).1)
      iapply mustStepAll_add_values _ (O \ {i}) _ _ _ (by
        intro j hj
        by_cases hji : j = i
        · subst j
          right
          exact ⟨_, _, by rw [List.getElem?_set_self hi, ht, hu]⟩
        · exact .inl (LawfulSet.mem_diff.mpr ⟨hj, mt LawfulSet.mem_singleton.mp hji⟩))
      iapply IHO $$ %i %D %(P.set i (eₜ, u)) %hel [] [Hall Hval]
      · ipureintro
        rw [PairPool.tgt_set]
        exact fun j hj => threads_insert _ _ _ j (hsub j (LawfulSet.mem_diff.mp hj).1)
      rw [csimExprAll_to_wo, csimExprAllWo_split _ _ _ _ _ _ (List.getElem?_set_self hi)
        LawfulSet.mem_empty, hempty, Nat.zero_add,
        ← csimExprAllWo_insert _ _ _ _ _ _ (LawfulSet.mem_singleton.mpr rfl)]
      iframe Hall
      iapply csimExpr_base
      unfold liftPost
      iexists vₜ', vₛ
      iframe Hval
      isplit
      · ipureintro
        exact ht
      · ipureintro
        exact hu
    · icases Hstep with ⟨%hred, _⟩
      obtain ⟨t', σₜ', efs, hp⟩ := hred
      rw [← of_to_val _ _ hval] at hp
      exact (val_prim_step _ _ _ _ _ _ hp).elim
  | none =>
    have hact : i ∈ activeThreads P.tgt := (activeThreads_spec _ _).mpr ⟨eₜ, hit, hval⟩
    iapply mustStepAll_delays_for
    iintro %hdel
    obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp (hdel i hact)
    clear hdel hact hit his hi
    irevert %P %D %hd %hlook %hsub Hall
    iinduction d using Nat.strongRecOn with
    | ind d IHd =>
      iintro %P %D %hd %hlook %hsub Hall
      have hi := (List.getElem?_eq_some_iff.mp hlook).choose
      unfold mustStepAll
      rw [mustStep_unfold _ P O D]
      unfold mustStepInner
      iintro %pₜ %σₜ %pₛ %σₛ ⟨Hsi, %hsafe, %hdel⟩
      imodintro
      iright
      iright
      iintro %Tₜ' %D' %j %σₜ' %hstep
      by_cases hji : j = i
      · subst j
        iclear IHd
        have his : P.src[i]? = some eₛ := by simp [PairPool.src, hlook]
        unfold csimExprInner
        imod Hsim $$ %pₜ %σₜ %pₛ %σₛ %P.src %Λ.emptyEctx [Hsi] with ⟨Hval|Hstep⟩
        · iframe Hsi
          ipureintro
          rw [fill_empty]
          exact ⟨his, hsafe⟩
        · icases Hval with ⟨%u, %σ', %_, _, HΨ⟩
          ispecialize Hpost $$ HΨ
          unfold liftPost
          icases Hpost with ⟨%vₜ, %_, %ht, _⟩
          rw [ht, to_of_val] at hval
          contradiction
        icases Hstep with ⟨_, Hstep⟩
        obtain ⟨e, t', efsₜ, hp, ht, hupd, _⟩ :=
          fair_pool_step_inv _ _ _ _ _ _ _ _ hstep
        simp [PairPool.tgt, hlook] at ht
        subst e
        imod Hstep $$ %t' %efsₜ %σₜ' %hp with ⟨Hstutter|Hproper⟩
        · icases Hstutter with ⟨%hefs, Hsi, Hupd⟩
          subst efsₜ
          imodintro
          iexists (P.set i (t', eₛ)), σₛ, ([] : List Nat)
          rw [PairPool.src_set, list_insert_id his]
          iframe Hsi
          isplitr
          · ipureintro
            rw [hupd, List.append_nil, PairPool.tgt_set]
          isplitr
          · ipureintro
            exact .refl _ _
          ihave Hupd := and_elim_l $$ Hupd
          rw [LawfulSet.ofList_nil, LawfulSet.diff_empty]
          iapply Hupd $$ %(P.set i (t', eₛ)) %D' %(List.getElem?_set_self hi) %rfl [] [Hall] Hpost
          · ipureintro
            rw [PairPool.tgt_set]
            exact fun j hj => threads_insert _ _ _ j (hsub j hj)
          · rw [← csimExprAllWo_insert _ _ _ _ _ _ (LawfulSet.mem_singleton.mpr rfl)]
            iexact Hall
        · icases Hproper with ⟨%u', %u'', %σ', %σ'', %efsₛ, %hnfs, %hp', Hsi, Hsim, Hfrks⟩
          ihave %hlen := bigSepL2_length $$ Hfrks
          imodintro
          obtain ⟨I, hs, heq⟩ := no_forks_then_prim_step_pool_steps P.src i pₛ _ _ _ _ _ _ _
            hnfs hp' his
          iexists (P.set i (t', u'') ++ efsₜ.zip efsₛ), σ'', I
          isplitr
          · ipureintro
            rw [PairPool.tgt_append_zip _ hlen, PairPool.tgt_set, hupd]
          isplitr
          · ipureintro
            rw [PairPool.src_append_zip _ hlen, PairPool.src_set]
            exact hs
          rw [fill_empty, PairPool.src_append_zip _ hlen, PairPool.src_set]
          iframe Hsi
          rw [heq]
          iapply IHO $$ %i %D' %(P.set i (t', u'') ++ efsₜ.zip efsₛ) %hel []
          · ipureintro
            rw [PairPool.tgt_append_zip _ hlen, PairPool.tgt_set]
            exact fun j hj => threads_prim_step _ _ _ _ j (hsub j (LawfulSet.mem_diff.mp hj).1)
          rw [csimExprAll_app]
          isplitr [Hfrks]
          · rw [csimExprAll_to_wo, csimExprAllWo_split _ _ _ _ _ _ (List.getElem?_set_self hi)
              LawfulSet.mem_empty, hempty, Nat.zero_add,
              ← csimExprAllWo_insert _ _ _ _ _ _ (LawfulSet.mem_singleton.mpr rfl)]
            iframe Hall
            iapply csimExpr_mono $$ Hpost
            rw [csimExpr_eq]
            iexact Hsim
          · ihave H := bigSepL2_alt.mp $$ Hfrks
            unfold csimExprAll
            simp only [csimExpr_eq, PairPool.src, List.length_set, List.length_map]
            iapply and_elim_r $$ H
      · obtain ⟨e, t', efsₜ, hp, ht, hupd, hdecr⟩ :=
          fair_pool_step_inv _ _ _ _ _ _ _ _ hstep
        rw [PairPool.tgt, List.getElem?_map] at ht
        obtain ⟨⟨t, u⟩, hj, rfl⟩ := Option.map_eq_some_iff.mp ht
        obtain ⟨d', rfl, hd'⟩ := hdecr i d (Ne.symm hji) hd
        ispecialize IHd $$ %d' %(Nat.lt_succ_self d') Hsim Hpost
        have hjn : j ∉ ({i} : GSet Nat) := mt LawfulSet.mem_singleton.mp hji
        rw [csimExprAllWo_split _ _ _ _ _ _ hj hjn, Nat.zero_add]
        icases Hall with ⟨Hsim, Hall⟩
        have hjs : P.src[j]? = some u := by simp [PairPool.src, hj]
        imod csimExpr_target_step_unfold P.src j pₜ pₛ _ _ _ _ _ _ _ hjs hp hsafe
          $$ Hsi Hsim with ⟨%u', %σₛ', %efsₛ, %I, Hsim, Hsi, %hs, %hlen, Hfrks⟩
        imodintro
        iexists (P.set j (t', u') ++ efsₜ.zip efsₛ), σₛ', I
        rw [PairPool.tgt_append_zip _ hlen, PairPool.tgt_set, PairPool.src_append_zip _ hlen,
          PairPool.src_set]
        iframe Hsi
        isplitr
        · ipureintro
          exact hupd.symm
        isplitr
        · ipureintro
          exact hs
        iapply mustStepAll_weaken _ O _ _ _ (fun _ h => (LawfulSet.mem_diff.mp h).1)
        iapply IHd $$ %(P.set j (t', u') ++ efsₜ.zip efsₛ) %D' %hd' [] []
        · ipureintro
          rw [List.getElem?_append_left (by rw [List.length_set]; exact hi),
            List.getElem?_set_ne hji]
          exact hlook
        · ipureintro
          rw [PairPool.tgt_append_zip _ hlen, PairPool.tgt_set]
          exact fun k hk => threads_prim_step _ _ _ _ k (hsub k hk)
        have hjlt := (List.getElem?_eq_some_iff.mp hj).choose
        have hlook' : (P.set j (t', u') ++ efsₜ.zip efsₛ)[j]? = some (t', u') := by
          rw [List.getElem?_append_left (by rw [List.length_set]; exact hjlt),
            List.getElem?_set_self hjlt]
        rw [csimExprAllWo_split _ _ _ _ _ _ hlook' hjn, Nat.zero_add]
        iframe Hsim
        rw [← csimExprAllWo_app]
        · rw [List.length_set, PairPool.src, List.length_map]
          iframe Hfrks
          rw [csimExprAllWo_insert j _ P t' u' _ (LawfulSet.mem_union.mpr
            (.inr (LawfulSet.mem_singleton.mpr rfl)))]
          iexact Hall
        · intro k hk
          rw [List.length_set]
          rcases LawfulSet.mem_union.mp hk with h | h
          · exact LawfulSet.mem_singleton.mp h ▸ hi
          · exact LawfulSet.mem_singleton.mp h ▸ hjlt

@[rocq_alias simuliris.simulation.fairness_adequacy.csim_expr_must_step_all]
theorem csimExpr_mustStepAll (P : PairPool Λ) (O : GSet Nat) (D : Delays)
    (hsub : O ⊆ threads P.tgt) :
    ⊢ csimExprAll 0 P -∗ mustStepAll 0 P O D := by
  induction O using (FiniteSet.set_wf (S := GSet Nat) (A := Nat)).induction generalizing D P with
  | h O ih =>
    iintro Hall
    by_cases hempty : O = ∅
    · subst O
      unfold mustStepAll
      rw [mustStep_unfold]
      unfold mustStepInner
      iintro %pₜ %σₜ %pₛ %σₛ ⟨Hsi, %hsafe, %hdel⟩
      imodintro
      ileft
      iframe Hsi Hall
      ipureintro
      exact fun _ h => (LawfulSet.mem_empty h).elim
    obtain ⟨i, hel⟩ := FiniteSet.set_choose O (mt FiniteSet.size_empty.mp hempty)
    iapply csimExpr_mustStepAll_core_ind P O D i hel hsub $$ [] Hall
    iintro !> %j %D' %P' %hj %hsub' Hall
    have hlt : O \ {j} ⊂ O := by
      apply LawfulSet.ssubset_subset.mpr
      refine ⟨fun _ h => (LawfulSet.mem_diff.mp h).1, fun he => ?_⟩
      have hn : j ∈ O \ {j} := he.symm ▸ hj
      exact (LawfulSet.mem_diff.mp hn).2 (LawfulSet.mem_singleton.mpr rfl)
    iapply ih _ hlt P' D' hsub' $$ Hall

@[rocq_alias simuliris.simulation.fairness_adequacy.csim_expr_to_pool]
theorem csimExpr_to_pool (P : PairPool Λ) : ⊢ csimExprAll 0 P -∗ simPool P := by
  iintro H
  iapply simPool_coind (csimExprAll 0) P $$ [] H
  iintro !> %Q %D Hall
  iapply csimExpr_mustStepAll _ _ _ LawfulSet.subset_refl $$ Hall

/-! Fair termination. Even the first five pure facts retain the section
parameters in the upstream types. -/

section FairTermination
variable {sat : PROP → Prop} [Sat : Satisfiable sat]

@[rocq_alias simuliris.simulation.fairness_adequacy.no_magic_values_step]
theorem no_magic_values_step {PROP : Type _} [BI PROP] [BIUpdate PROP] [BIAffine PROP] [BIPersistentlyForall PROP]
    {Λ : Language} [SimulirisGS PROP Λ] {sat : PROP → Prop} [Satisfiable sat]
    (i : Nat) (p : Prog Λ) (T σ j T' σ')
    (hs : PoolStep p T σ j T' σ') (ha : i ∈ activeThreads T) (hn : i ∉ activeThreads T') :
    i = j := by
  obtain ⟨e, e', efs, _, _, rfl⟩ := (pool_step_iff _ _ _ _ _ _).mp hs
  obtain ⟨u, hlook, hv⟩ := (activeThreads_spec _ _).mp ha
  by_cases hij : i = j
  · exact hij
  exfalso
  apply hn
  apply (activeThreads_spec _ _).mpr
  refine ⟨u, ?_, hv⟩
  rw [List.getElem?_append_left (by rw [List.length_set]
                                    exact (List.getElem?_eq_some_iff.mp hlook).choose),
    List.getElem?_set_ne (Ne.symm hij)]
  exact hlook

@[rocq_alias simuliris.simulation.fairness_adequacy.no_magic_values_steps]
theorem no_magic_values_steps {PROP : Type _} [BI PROP] [BIUpdate PROP] [BIAffine PROP] [BIPersistentlyForall PROP]
    {Λ : Language} [SimulirisGS PROP Λ] {sat : PROP → Prop} [Satisfiable sat]
    (i : Nat) (p : Prog Λ) (T σ I T' σ') (hs : PoolSteps p T σ I T' σ')
    (ha : i ∈ activeThreads T) (hn : i ∉ activeThreads T') :
    i ∈ (LawfulSet.ofList I : GSet Nat) := by
  induction hs with
  | refl => exact (hn ha).elim
  | step T T' T'' σ σ' σ'' j I hp _ ih =>
    rw [← LawfulSet.mem_ofList, List.mem_cons]
    by_cases h : i ∈ activeThreads T'
    · exact .inr (LawfulSet.mem_ofList.mpr (ih h hn))
    · exact .inl (no_magic_values_step (sat := sat) _ _ _ _ _ _ _ hp ha h)

@[rocq_alias simuliris.simulation.fairness_adequacy.threads_src_tgt]
theorem threads_src_tgt {PROP : Type _} [BI PROP] [BIUpdate PROP] [BIAffine PROP] [BIPersistentlyForall PROP]
    {Λ : Language} [SimulirisGS PROP Λ] {sat : PROP → Prop} [Satisfiable sat]
    (P : PairPool Λ) : threads P.src = threads P.tgt := by
  simp only [threads, PairPool.src, PairPool.tgt, List.length_map]

@[rocq_alias simuliris.simulation.fairness_adequacy.fair_div_must_take_steps]
theorem fair_div_must_take_steps {PROP : Type _} [BI PROP] [BIUpdate PROP] [BIAffine PROP] [BIPersistentlyForall PROP]
    {Λ : Language} [SimulirisGS PROP Λ] {sat : PROP → Prop} [Satisfiable sat]
    (pₜ pₛ : Prog Λ) (σₜ σₛ σₛ') (P P' : PairPool Λ) (D I)
    (hfair : FairDivDelay pₜ P'.tgt D σₜ) (hs : PoolSteps pₛ P.src σₛ I P'.src σₛ')
    (hvalues : AllValues (threads P.src \ LawfulSet.ofList I) P') :
    ∃ j, j ∈ I := by
  cases I with
  | cons j I => exact ⟨j, List.mem_cons_self⟩
  | nil =>
    generalize heq : P'.src = T' at hs
    cases hs
    cases hfair with
    | step j _ _ _ hstep _ _ =>
      obtain ⟨e, e', efs, hp, hlook, _, _⟩ := fair_pool_step_inv _ _ _ _ _ _ _ _ hstep
      obtain ⟨vₜ, vₛ, hlook'⟩ := hvalues j (by
        rw [← heq, threads_src_tgt (sat := sat), LawfulSet.ofList_nil, LawfulSet.diff_empty]
        exact (threads_spec _ _).mpr ⟨_, hlook⟩)
      simp [PairPool.tgt, hlook'] at hlook
      subst e
      exact (val_prim_step _ _ _ _ _ _ hp).elim

@[rocq_alias simuliris.simulation.fairness_adequacy.fair_div_forces_active_source]
theorem fair_div_forces_active_source {PROP : Type _} [BI PROP] [BIUpdate PROP] [BIAffine PROP] [BIPersistentlyForall PROP]
    {Λ : Language} [SimulirisGS PROP Λ] {sat : PROP → Prop} [Satisfiable sat]
    (pₜ pₛ : Prog Λ) (σₜ σₛ σₛ') (P P' : PairPool Λ) (D I)
    (hfair : FairDivDelay pₜ P'.tgt D σₜ) (hs : PoolSteps pₛ P.src σₛ I P'.src σₛ')
    (hvalues : AllValues (threads P.src \ LawfulSet.ofList I) P') :
    ∃ j, j ∈ activeThreads P.src := by
  obtain ⟨i, hi⟩ := fair_div_must_take_steps (sat := sat) _ _ _ _ _ _ _ _ _ hfair hs hvalues
  generalize heq : P'.src = T' at hs
  cases hs with
  | refl => contradiction
  | step _ _ _ _ _ _ j _ hp _ =>
    obtain ⟨e, e', efs, hprim, hlook, _⟩ := (pool_step_iff _ _ _ _ _ _).mp hp
    refine ⟨j, (activeThreads_spec _ _).mpr ⟨e, hlook, ?_⟩⟩
    cases hv : toVal e with
    | none => rfl
    | some v =>
      rw [← of_to_val _ _ hv] at hprim
      exact (val_prim_step _ _ _ _ _ _ hprim).elim

@[rocq_alias simuliris.simulation.fairness_adequacy.must_step_sat]
theorem mustStep_sat {PROP : Type _} [BI PROP] [BIUpdate PROP] [BIAffine PROP] [BIPersistentlyForall PROP]
    {Λ : Language} [SimulirisGS PROP Λ] {sat : PROP → Prop} [Satisfiable sat]
    (R : PairPool Λ → PROP) (pₛ pₜ : Prog Λ) (P : PairPool Λ) (O : GSet Nat) (D σₛ σₜ)
    (hdiv : FairDivDelay pₜ P.tgt D σₜ) (hsafe : PoolSafe pₛ P.src σₛ)
    (hsat : sat iprop(stateInterp pₜ σₜ pₛ σₛ P.src ∗ mustStep R P O D)) :
    ∃ (P' : PairPool Λ), ∃ D' σₜ' σₛ' I,
      sat iprop(stateInterp pₜ σₜ' pₛ σₛ' P'.src ∗ R P') ∧
      FairDivDelay pₜ P'.tgt D' σₜ' ∧ PoolSteps pₛ P.src σₛ I P'.src σₛ' ∧
      AllValues (O \ LawfulSet.ofList I) P' ∧
      FiniteSet.filter (fun i => decide (i ∈ activeThreads P.src)) O ⊆ LawfulSet.ofList I := by
  let Post := fun (P : PairPool Λ) (O : GSet Nat) (σₛ : Λ.state) => iprop(
    ∃ (P' : PairPool Λ), ∃ D' σₜ' σₛ' I,
      (stateInterp pₜ σₜ' pₛ σₛ' P'.src ∗ R P') ∗
      ⌜FairDivDelay pₜ P'.tgt D' σₜ'⌝ ∗ ⌜PoolSteps pₛ P.src σₛ I P'.src σₛ'⌝ ∗
      ⌜AllValues (O \ LawfulSet.ofList I) P'⌝ ∗
      ⌜FiniteSet.filter (fun i => decide (i ∈ activeThreads P.src)) O ⊆ LawfulSet.ofList I⌝)
  suffices h : sat (Post P O σₛ) by
    unfold Post at h
    obtain ⟨P', h⟩ := sat_exists _ h
    obtain ⟨D', h⟩ := sat_exists _ h
    obtain ⟨σₜ', h⟩ := sat_exists _ h
    obtain ⟨σₛ', h⟩ := sat_exists _ h
    obtain ⟨I, h⟩ := sat_exists _ h
    obtain ⟨hpost, h⟩ := sat_sep _ _ h
    obtain ⟨hd, h⟩ := sat_sep _ _ h
    obtain ⟨hs, h⟩ := sat_sep _ _ h
    obtain ⟨hv, hf⟩ := sat_sep _ _ h
    exact ⟨P', D', σₜ', σₛ', I, hpost, sat_elim _ hd, sat_elim _ hs, sat_elim _ hv, sat_elim _ hf⟩
  refine sat_bupd _ (sat_mono _ _ ?_ hsat)
  clear hsat
  iintro ⟨Hsi, Hmust⟩
  irevert %σₜ %σₛ %hdiv %hsafe Hsi
  iapply mustStep_ind (fun P O D => iprop(∀ σₜ σₛ, ⌜FairDivDelay pₜ P.tgt D σₜ⌝ -∗
    ⌜PoolSafe pₛ P.src σₛ⌝ -∗ stateInterp pₜ σₜ pₛ σₛ P.src ==∗ Post P O σₛ)) R $$ [] Hmust
  clear P O D
  iintro !> %P %O %D Hmust %σₜ %σₛ %hdiv %hsafe Hsi
  have hdel := fair_div_delays_for _ _ _ _ hdiv
  -- Both non-base branches prepend a finite source execution to the next trace.
  have hjoin {P' P'' : PairPool Λ} {σₛ' σₛ'' I J}
      (hs : PoolSteps pₛ P.src σₛ I P'.src σₛ')
      (hs' : PoolSteps pₛ P'.src σₛ' J P''.src σₛ'')
      (hv : AllValues ((O \ LawfulSet.ofList I) \ LawfulSet.ofList J) P'')
      (hf : FiniteSet.filter (fun i => decide (i ∈ activeThreads P'.src))
        (O \ LawfulSet.ofList I) ⊆ LawfulSet.ofList J) :
      PoolSteps pₛ P.src σₛ (I ++ J) P''.src σₛ'' ∧
      AllValues (O \ LawfulSet.ofList (I ++ J)) P'' ∧
      FiniteSet.filter (fun i => decide (i ∈ activeThreads P.src)) O ⊆ LawfulSet.ofList (I ++ J) := by
    refine ⟨pool_steps_trans _ _ _ _ _ _ _ _ _ hs hs', ?_, ?_⟩
    · have heq : O \ LawfulSet.ofList (I ++ J) = (O \ LawfulSet.ofList I) \ LawfulSet.ofList J := by
        apply LawfulSet.ext
        intro k
        rw [LawfulSet.mem_diff, LawfulSet.mem_diff, LawfulSet.mem_diff,
          ← LawfulSet.mem_ofList, ← LawfulSet.mem_ofList, ← LawfulSet.mem_ofList,
          List.mem_append, not_or, and_assoc]
      rw [heq]
      exact hv
    · intro j hj
      rw [← LawfulSet.mem_ofList, List.mem_append]
      obtain ⟨ho, hact⟩ := (FiniteSet.mem_filter _ _ _).mp hj
      by_cases hmem : j ∈ (LawfulSet.ofList I : GSet Nat)
      · exact .inl (LawfulSet.mem_ofList.mpr hmem)
      by_cases ha : j ∈ activeThreads P'.src
      · exact .inr (LawfulSet.mem_ofList.mpr (hf j ((FiniteSet.mem_filter _ _ _).mpr
          ⟨LawfulSet.mem_diff.mpr ⟨ho, hmem⟩, decide_eq_true ha⟩)))
      · exact .inl (LawfulSet.mem_ofList.mpr (no_magic_values_steps (sat := sat)
          _ _ _ _ _ _ _ hs (of_decide_eq_true hact) ha))
  unfold mustStepInner Post
  imod Hmust $$ %pₜ %σₜ %pₛ %σₛ [Hsi] with ⟨Hbase|⟨Hstutter|Hstep⟩⟩
  · iframe Hsi
    isplit
    · ipureintro
      exact hsafe
    · ipureintro
      exact hdel
  · icases Hbase with ⟨%hvalues, Hsi, Hpost⟩
    imodintro
    iexists P, D, σₜ, σₛ, ([] : List Nat)
    iframe Hsi Hpost
    isplitr
    · ipureintro
      exact hdiv
    isplitr
    · ipureintro
      exact .refl _ _
    isplit
    · ipureintro
      rw [LawfulSet.ofList_nil, LawfulSet.diff_empty]
      exact hvalues
    · ipureintro
      intro j hj
      obtain ⟨ho, hact⟩ := (FiniteSet.mem_filter _ _ _).mp hj
      obtain ⟨e, hlook, hnv⟩ := (activeThreads_spec _ _).mp (of_decide_eq_true hact)
      obtain ⟨vₜ, vₛ, hlook'⟩ := hvalues _ ho
      simp [PairPool.src, hlook'] at hlook
      subst e
      rw [to_of_val] at hnv
      contradiction
  · icases Hstutter with ⟨%P', %σₛ', %I, %hs, %heq, Hsi, Hpost⟩
    have hd : FairDivDelay pₜ P'.tgt D σₜ := by rw [heq]; exact hdiv
    imod Hpost $$ %σₜ %σₛ' %hd %(pool_steps_safe _ _ _ _ _ _ hs hsafe) Hsi
      with ⟨%P'', %D'', %σₜ'', %σₛ'', %J, HR, %hd', %hs', %hv, %hf⟩
    imodintro
    iexists P'', D'', σₜ'', σₛ'', (I ++ J)
    iframe HR
    obtain ⟨htrace, hvals, hfilter⟩ := hjoin (P' := P') (P'' := P'') hs hs' hv hf
    isplitr
    · ipureintro
      exact hd'
    isplitr
    · ipureintro
      exact htrace
    isplit
    · ipureintro
      exact hvals
    · ipureintro
      exact hfilter
  · cases hdiv with
    | step i Tₜ' D' σₜ' hfair _ hdiv' =>
      imod Hstep $$ %Tₜ' %D' %i %σₜ' %hfair with ⟨%P', %σₛ', %I, %heq, %hs, Hsi, Hstep⟩
      have hd : FairDivDelay pₜ P'.tgt D' σₜ' := by rw [heq]; exact hdiv'
      imod Hstep $$ %σₜ' %σₛ' %hd %(pool_steps_safe _ _ _ _ _ _ hs hsafe) Hsi
        with ⟨%P'', %D'', %σₜ'', %σₛ'', %J, HR, %hd', %hs', %hv, %hf⟩
      imodintro
      iexists P'', D'', σₜ'', σₛ'', (I ++ J)
      iframe HR
      obtain ⟨htrace, hvals, hfilter⟩ := hjoin (P' := P') (P'' := P'') hs hs' hv hf
      isplitr
      · ipureintro
        exact hd'
      isplitr
      · ipureintro
        exact htrace
      isplit
      · ipureintro
        exact hvals
      · ipureintro
        exact hfilter

@[rocq_alias simuliris.simulation.fairness_adequacy.sim_pool_sat_unfold]
theorem simPool_sat_unfold (pₛ pₜ : Prog Λ) (P : PairPool Λ) (D σₛ σₜ)
    (hfair : FairDivDelay pₜ P.tgt D σₜ) (hsafe : PoolSafe pₛ P.src σₛ)
    (hsat : sat iprop(stateInterp pₜ σₜ pₛ σₛ P.src ∗ simPool P)) :
    ∃ (P' : PairPool Λ), ∃ D' σₜ' σₛ' I,
      sat iprop(stateInterp pₜ σₜ' pₛ σₛ' P'.src ∗ simPool P') ∧
      FairDivDelay pₜ P'.tgt D' σₜ' ∧ PoolSteps pₛ P.src σₛ I P'.src σₛ' ∧
      ∅ ⊂ activeThreads P.src ∧ activeThreads P.src ⊆ LawfulSet.ofList I := by
  have hsat := (sat_equiv (sep_congr_right (simPool_unfold P).to_bi).to_eq).mp hsat
  have hm : sat iprop(stateInterp pₜ σₜ pₛ σₛ P.src ∗ mustStep simPool P (threads P.tgt) D) := by
    refine sat_mono _ _ ?_ hsat
    iintro ⟨Hsi, Hmust⟩
    ispecialize Hmust $$ %D
    iframe
  obtain ⟨P', D', σₜ', σₛ', I, hsat', hfair', hp, hvals, hf⟩ :=
    mustStep_sat simPool _ _ _ _ _ _ _ hfair hsafe hm
  refine ⟨P', D', σₜ', σₛ', I, hsat', hfair', hp, ?_⟩
  have heq : FiniteSet.filter (fun i => decide (i ∈ activeThreads P.src)) (threads P.src) =
      activeThreads P.src := by
    apply LawfulSet.ext
    intro j
    rw [FiniteSet.mem_filter, decide_eq_true_eq, threads_spec, activeThreads_spec]
    exact ⟨And.right, fun ⟨e, h, hn⟩ => ⟨⟨e, h⟩, e, h, hn⟩⟩
  rw [← threads_src_tgt (sat := sat), heq] at hf
  refine ⟨?_, hf⟩
  rw [← threads_src_tgt (sat := sat)] at hvals
  obtain ⟨j, hj⟩ := fair_div_forces_active_source (sat := sat) _ _ _ _ _ _ _ _ _ hfair' hp hvals
  refine LawfulSet.ssubset_subset.mpr ⟨LawfulSet.empty_subset, fun he => ?_⟩
  rw [← he] at hj
  exact LawfulSet.mem_empty hj

@[rocq_alias simuliris.simulation.fairness_adequacy.sim_pool_preserves_fair_termination]
theorem simPool_preserves_fair_termination (pₛ pₜ : Prog Λ) (P : PairPool Λ) (D σₛ σₜ)
    (hfair : FairDivDelay pₜ P.tgt D σₜ) (hsafe : PoolSafe pₛ P.src σₛ)
    (hsat : sat iprop(stateInterp pₜ σₜ pₛ σₛ P.src ∗ simPool P)) :
    FairDivCoind pₛ P.src σₛ := by
  refine FairDivCoind.coinduct pₛ (fun T σ =>
    ∃ (p : Prog Λ) (Q : PairPool Λ), ∃ E τ, T = Q.src ∧ FairDivDelay p Q.tgt E τ ∧
      PoolSafe pₛ Q.src σ ∧ sat iprop(stateInterp p τ pₛ σ Q.src ∗ simPool Q))
    ?_ P.src σₛ ⟨pₜ, P, D, σₜ, rfl, hfair, hsafe, hsat⟩
  rintro T σ ⟨p, Q, E, τ, rfl, hd, hs, h⟩
  obtain ⟨Q', E', τ', σ', I, h', hd', hsteps, hsub⟩ := simPool_sat_unfold _ _ _ _ _ _ hd hs h
  exact ⟨Q'.src, σ', I, hsteps, hsub, p, Q', E', τ', rfl, hd',
    pool_steps_safe _ _ _ _ _ _ hsteps hs, h'⟩

end FairTermination
end FixLang
end Simuliris
