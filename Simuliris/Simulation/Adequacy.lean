/-
Copyright (c) Iris developers and Simuliris developers
Released under the BSD 3-Clause license as described in LICENSE.
Port of simuliris/theories/simulation/adequacy.v at 669e5f6.
-/
module

public import Iris.BI
public import Iris.ProofMode
public import Simuliris.Logic.Satisfiable
public import Simuliris.Simulation.Fairness
public import Simuliris.Simulation.Language
public import Simuliris.Simulation.Behavior
public import Simuliris.Simulation.ClosedSim
public import Simuliris.Simulation.FairnessAdequacy

/-! From local simulations to whole-program refinement. -/

@[expose] public section

namespace Simuliris
open Iris Iris.BI BigSepL2 Stdpp
open Iris.Std (LawfulSet FiniteSet)

section MetaLevelSimulation

variable {PROP : Type _} [BI PROP] {Λ : Language} [s : SimulirisGS PROP Λ]
variable [upd : BIUpdate PROP] [aff : BIAffine PROP] [pf : BIPersistentlyForall PROP]
variable {sat : PROP → Prop} [Sat : Satisfiable sat] (pₜ pₛ : Prog Λ)
local bi PROP

/-- The set V tracks which threads are known to be values on both sides. -/
@[rocq_alias simuliris.simulation.adequacy.msim]
def msim (Tₜ : TPool Λ) (σₜ : Λ.state) (Tₛ : TPool Λ) (σₛ : Λ.state) (V : GSet Nat) : Prop :=
  sat iprop(stateInterp pₜ σₜ pₛ σₛ Tₛ ∗
      ⌜∀ i : Nat, i ∈ V → ∃ vₜ vₛ, Tₜ[i]? = some (ofVal vₜ) ∧ Tₛ[i]? = some (ofVal vₛ)⌝ ∗
      [∗list] i ↦ t;u ∈ Tₜ;Tₛ, csimExpr (liftPost (extRel i)) i t u)

@[rocq_alias simuliris.simulation.adequacy.msim_length]
theorem msim_length (Tₜ Tₛ : TPool Λ) (σₜ σₛ V)
    (hsim : msim (sat := sat) pₜ pₛ Tₜ σₜ Tₛ σₛ V) : Tₜ.length = Tₛ.length := by
  unfold msim at hsim
  refine sat_elim _ (sat_mono _ _ ?_ hsim)
  iintro ⟨_, _, Hsims⟩
  ihave H := bigSepL2_alt.mp $$ Hsims
  iapply and_elim_l $$ H

@[rocq_alias simuliris.simulation.adequacy.msim_add_val]
theorem msim_add_val (vₜ : Λ.val) (Tₜ Tₛ : TPool Λ) (σₜ σₛ : Λ.state) (i : Nat) (V : GSet Nat)
    (hsim : msim (sat := sat) pₜ pₛ Tₜ σₜ Tₛ σₛ V) (hsafe : PoolSafe pₛ Tₛ σₛ)
    (hlook : Tₜ[i]? = some (ofVal vₜ)) :
    ∃ Tₛ' σₛ' I, PoolSteps pₛ Tₛ σₛ I Tₛ' σₛ' ∧
      msim (sat := sat) pₜ pₛ Tₜ σₜ Tₛ' σₛ' (V ∪ {i}) := by
  have hlen := msim_length pₜ pₛ _ _ _ _ _ hsim
  have hi : i < Tₛ.length := by
    rw [← hlen]
    exact (List.getElem?_eq_some_iff.mp hlook).choose
  obtain ⟨eₛ, hlook'⟩ : ∃ eₛ, Tₛ[i]? = some eₛ := ⟨Tₛ[i], List.getElem?_eq_getElem hi⟩
  suffices h : sat iprop(|==> ∃ Tₛ' σₛ' I, ⌜PoolSteps pₛ Tₛ σₛ I Tₛ' σₛ'⌝ ∗
      stateInterp pₜ σₜ pₛ σₛ' Tₛ' ∗
      ⌜∀ j : Nat, j ∈ V ∪ {i} → ∃ vₜ vₛ, Tₜ[j]? = some (ofVal vₜ) ∧ Tₛ'[j]? = some (ofVal vₛ)⌝ ∗
      [∗list] i ↦ t;u ∈ Tₜ;Tₛ', csimExpr (liftPost (extRel i)) i t u) by
    obtain ⟨Tₛ', h⟩ := sat_exists _ (sat_bupd _ h)
    obtain ⟨σₛ', h⟩ := sat_exists _ h
    obtain ⟨I, h⟩ := sat_exists _ h
    obtain ⟨hdone, h⟩ := sat_sep _ _ h
    exact ⟨Tₛ', σₛ', I, sat_elim _ hdone, h⟩
  unfold msim at hsim
  refine sat_mono _ _ ?_ hsim
  clear hsim
  iintro ⟨Hsi, %hvals, Hsims⟩
  icases bigSepL2_insert_acc hlook hlook' $$ Hsims with ⟨Hsim, Hpost⟩
  ihave Hsim := (csimExpr_unfold ..).mp $$ Hsim
  imod Hsim $$ %pₜ %σₜ %pₛ %σₛ %Tₛ %Λ.emptyEctx [Hsi] with ⟨Hval|Hstep⟩
  · iframe Hsi
    ipureintro
    rw [fill_empty]
    exact ⟨hlook', hsafe⟩
  · icases Hval with ⟨%u, %σₛ', %hnfs, Hsi, Hval⟩
    unfold liftPost
    icases Hval with ⟨%vₜ', %vₛ, %ht, %hu, Hval⟩
    rw [fill_empty]
    obtain rfl := ofVal_inj ht
    subst u
    obtain ⟨I, hp, _⟩ := no_forks_pool_steps _ _ _ _ _ _ _ hnfs hlook'
    imodintro
    iexists (Tₛ.set i (ofVal vₛ)), σₛ', I
    isplitr
    · ipureintro
      exact hp
    iframe Hsi
    isplitr
    · ipureintro
      intro j hj
      by_cases hji : j = i
      · subst j
        exact ⟨_, vₛ, hlook, List.getElem?_set_self hi⟩
      · have hj' := (LawfulSet.mem_union.mp hj).resolve_right (mt LawfulSet.mem_singleton.mp hji)
        rw [List.getElem?_set_ne (Ne.symm hji)]
        exact hvals j hj'
    ispecialize Hpost $$ %(ofVal vₜ) %(ofVal vₛ)
    rw [list_insert_id hlook]
    iapply Hpost
    iapply csimExpr_base
    iexists vₜ, vₛ
    iframe Hval
    isplit <;> ipureintro <;> rfl
  · icases Hstep with ⟨%hred, _⟩
    obtain ⟨t, σ', efs, hp⟩ := hred
    exact (val_prim_step _ _ _ _ _ _ hp).elim

@[rocq_alias simuliris.simulation.adequacy.msim_proj_val]
theorem msim_proj_val (Tₜ Tₛ : TPool Λ) (σₜ σₛ : Λ.state) (i : ThreadId) (V : GSet Nat)
    (hel : i ∈ V) (hsafe : PoolSafe pₛ Tₛ σₛ)
    (hsim : msim (sat := sat) pₜ pₛ Tₜ σₜ Tₛ σₛ V) :
    ∃ vₜ vₛ, Tₜ[i]? = some (ofVal vₜ) ∧ Tₛ[i]? = some (ofVal vₛ) ∧
      sat iprop(stateInterp pₜ σₜ pₛ σₛ Tₛ ∗ extRel i vₜ vₛ) := by
  unfold msim at hsim
  suffices h : sat iprop(|==> ∃ vₜ vₛ,
      ⌜Tₜ[i]? = some (ofVal vₜ)⌝ ∗ ⌜Tₛ[i]? = some (ofVal vₛ)⌝ ∗
      stateInterp pₜ σₜ pₛ σₛ Tₛ ∗ extRel i vₜ vₛ) by
    obtain ⟨vₜ, h⟩ := sat_exists _ (sat_bupd _ h)
    obtain ⟨vₛ, h⟩ := sat_exists _ h
    obtain ⟨ht, h⟩ := sat_sep _ _ h
    obtain ⟨hs, h⟩ := sat_sep _ _ h
    exact ⟨vₜ, vₛ, sat_elim _ ht, sat_elim _ hs, h⟩
  refine sat_mono _ _ ?_ hsim
  iintro ⟨Hsi, %hvals, Hsims⟩
  obtain ⟨vₜ, vₛ, hlook, hlook'⟩ := hvals i hel
  icases bigSepL2_insert_acc hlook hlook' $$ Hsims with ⟨Hsim, _⟩
  ihave Hsim := (csimExpr_unfold ..).mp $$ Hsim
  imod Hsim $$ %pₜ %σₜ %pₛ %σₛ %Tₛ %Λ.emptyEctx [Hsi] with ⟨Hval|Hstep⟩
  · iframe Hsi
    ipureintro
    rw [fill_empty]
    exact ⟨hlook', hsafe⟩
  · icases Hval with ⟨%u, %σₛ', %hnfs, Hsi, Hpost⟩
    rw [fill_empty]
    imodintro
    iexists vₜ, vₛ
    isplitr
    · ipureintro
      exact hlook
    isplitr
    · ipureintro
      exact hlook'
    cases hnfs with
    | refl =>
      rw [list_insert_id hlook']
      iframe Hsi
      unfold liftPost
      icases Hpost with ⟨%vₜ', %vₛ', %ht, %hs, Hval⟩
      obtain rfl := ofVal_inj ht
      obtain rfl := ofVal_inj hs
      iexact Hval
    | step _ _ _ _ _ _ hp _ => exact (val_prim_step _ _ _ _ _ _ hp).elim
  · icases Hstep with ⟨%hred, _⟩
    obtain ⟨t, σ', efs, hp⟩ := hred
    exact (val_prim_step _ _ _ _ _ _ hp).elim

@[rocq_alias simuliris.simulation.adequacy.msim_step]
theorem msim_step (Tₜ Tₜ' Tₛ : TPool Λ) (σₜ σₜ' σₛ : Λ.state) (i : Nat) (V : GSet Nat)
    (hsim : msim (sat := sat) pₜ pₛ Tₜ σₜ Tₛ σₛ V) (hsafe : PoolSafe pₛ Tₛ σₛ)
    (hstep : PoolStep pₜ Tₜ σₜ i Tₜ' σₜ') :
    ∃ Tₛ' σₛ' J, PoolSteps pₛ Tₛ σₛ J Tₛ' σₛ' ∧
      msim (sat := sat) pₜ pₛ Tₜ' σₜ' Tₛ' σₛ' V := by
  obtain ⟨eₜ, eₜ', efs, hprim, hlook, hupd⟩ := (pool_step_iff _ _ _ _ _ _).mp hstep
  have hlen := msim_length pₜ pₛ _ _ _ _ _ hsim
  have hi : i < Tₛ.length := by
    rw [← hlen]
    exact (List.getElem?_eq_some_iff.mp hlook).choose
  obtain ⟨eₛ, hlook'⟩ : ∃ eₛ, Tₛ[i]? = some eₛ := ⟨Tₛ[i], List.getElem?_eq_getElem hi⟩
  suffices h : sat iprop(|==> ∃ Tₛ' σₛ' I, ⌜PoolSteps pₛ Tₛ σₛ I Tₛ' σₛ'⌝ ∗
      stateInterp pₜ σₜ' pₛ σₛ' Tₛ' ∗
      ⌜∀ i : Nat, i ∈ V → ∃ vₜ vₛ, Tₜ'[i]? = some (ofVal vₜ) ∧ Tₛ'[i]? = some (ofVal vₛ)⌝ ∗
      [∗list] i ↦ t;u ∈ Tₜ';Tₛ', csimExpr (liftPost (extRel i)) i t u) by
    obtain ⟨Tₛ', h⟩ := sat_exists _ (sat_bupd _ h)
    obtain ⟨σₛ', h⟩ := sat_exists _ h
    obtain ⟨I, h⟩ := sat_exists _ h
    obtain ⟨hdone, h⟩ := sat_sep _ _ h
    exact ⟨Tₛ', σₛ', I, sat_elim _ hdone, h⟩
  unfold msim at hsim
  refine sat_mono _ _ ?_ hsim
  clear hsim
  iintro ⟨Hsi, %hvals, Hsims⟩
  icases bigSepL2_insert_acc hlook hlook' $$ Hsims with ⟨Hsim, Hpost⟩
  ihave Hsim := (csimExpr_unfold ..).mp $$ Hsim
  imod Hsim $$ %pₜ %σₜ %pₛ %σₛ %Tₛ %Λ.emptyEctx [Hsi] with ⟨Hval|Hstep⟩
  · iframe Hsi
    ipureintro
    rw [fill_empty]
    exact ⟨hlook', hsafe⟩
  · icases Hval with ⟨%u, %σ', %_, _, Hval⟩
    unfold liftPost
    icases Hval with ⟨%vₜ, %vₛ, %ht, _⟩
    subst eₜ
    exact (val_prim_step _ _ _ _ _ _ hprim).elim
  icases Hstep with ⟨_, Hstep⟩
  imod Hstep $$ %eₜ' %efs %σₜ' %hprim with ⟨⟨%hefs, Hsi, Hsim⟩|Hproper⟩
  · subst efs
    imodintro
    iexists Tₛ, σₛ, ([] : List Nat)
    isplitr
    · ipureintro
      exact .refl _ _
    iframe Hsi
    rw [hupd, List.append_nil]
    isplitr
    · ipureintro
      intro j hj
      obtain ⟨vₜ, vₛ, ht, hs⟩ := hvals j hj
      rw [hupd, List.append_nil] at hstep
      exact ⟨vₜ, vₛ, pool_step_value_preservation _ _ _ _ _ _ _ _ hstep ht, hs⟩
    ispecialize Hpost $$ %eₜ' %eₛ Hsim
    rw [list_insert_id hlook']
    iexact Hpost
  · icases Hproper with ⟨%u', %u'', %σ', %σ'', %efsₛ, %hnfs, %hp, Hsi, Hsim, Hforks⟩
    rw [fill_empty]
    obtain ⟨J, hs, _⟩ := no_forks_then_prim_step_pool_steps Tₛ i pₛ _ _ _ _ _ _ _ hnfs hp hlook'
    imodintro
    iexists (Tₛ.set i u'' ++ efsₛ), σ'', J
    isplitr
    · ipureintro
      exact hs
    iframe Hsi
    isplitr
    · ipureintro
      intro j hj
      obtain ⟨vₜ, vₛ, ht, hu⟩ := hvals j hj
      exact ⟨vₜ, vₛ, pool_step_value_preservation _ _ _ _ _ _ _ _ hstep ht,
        pool_steps_value_preservation _ _ _ _ _ _ _ _ hs hu⟩
    ispecialize Hpost $$ %eₜ' %u'' Hsim
    rw [hupd]
    iapply bigSepL2_app_wand $$ Hpost
    simp only [List.length_set, hlen, Nat.add_comm _ Tₛ.length]
    iexact Hforks

@[rocq_alias simuliris.simulation.adequacy.msim_not_stuck]
theorem msim_not_stuck (Tₜ Tₛ : TPool Λ) (σₜ σₛ : Λ.state) (V : GSet Nat) (i : Nat) (eₜ)
    (hsim : msim (sat := sat) pₜ pₛ Tₜ σₜ Tₛ σₛ V) (hsafe : PoolSafe pₛ Tₛ σₛ)
    (hlook : Tₜ[i]? = some eₜ) : NotStuck pₜ eₜ σₜ := by
  have hlen := msim_length pₜ pₛ _ _ _ _ _ hsim
  have hi : i < Tₛ.length := by
    rw [← hlen]
    exact (List.getElem?_eq_some_iff.mp hlook).choose
  obtain ⟨eₛ, hlook'⟩ : ∃ eₛ, Tₛ[i]? = some eₛ := ⟨Tₛ[i], List.getElem?_eq_getElem hi⟩
  unfold msim at hsim
  refine sat_elim _ (sat_bupd _ (sat_mono _ _ ?_ hsim))
  iintro ⟨Hsi, _, Hsims⟩
  icases bigSepL2_insert_acc hlook hlook' $$ Hsims with ⟨Hsim, _⟩
  ihave Hsim := (csimExpr_unfold ..).mp $$ Hsim
  imod Hsim $$ %pₜ %σₜ %pₛ %σₛ %Tₛ %Λ.emptyEctx [Hsi] with ⟨Hval|Hstep⟩
  · iframe Hsi
    ipureintro
    rw [fill_empty]
    exact ⟨hlook', hsafe⟩
  · icases Hval with ⟨%u, %σ', %_, _, Hpost⟩
    unfold liftPost
    icases Hpost with ⟨%vₜ, %vₛ, %ht, _⟩
    imodintro
    ipureintro
    left
    rw [ht, to_of_val]
    rfl
  · icases Hstep with ⟨%hred, _⟩
    imodintro
    ipureintro
    exact .inr hred

@[rocq_alias simuliris.simulation.adequacy.msim_sim_pool]
theorem msim_simPool (Tₜ : TPool Λ) (σₜ : Λ.state) (Tₛ : TPool Λ) (σₛ V)
    (hsim : msim (sat := sat) pₜ pₛ Tₜ σₜ Tₛ σₛ V) :
    sat iprop(stateInterp pₜ σₜ pₛ σₛ Tₛ ∗ simPool (Tₜ.zip Tₛ)) := by
  unfold msim at hsim
  refine sat_mono _ _ ?_ hsim
  iintro ⟨$, _, Hsims⟩
  ihave H := bigSepL2_alt.mp $$ Hsims
  iapply csimExpr_to_pool
  unfold csimExprAll
  simp only [Nat.zero_add]
  iapply and_elim_r $$ H

/-! Derived lemmas. -/

@[rocq_alias simuliris.simulation.adequacy.msim_steps]
theorem msim_steps (Tₜ Tₛ : TPool Λ) (σₜ σₛ Tₜ' σₜ' I V)
    (hsim : msim (sat := sat) pₜ pₛ Tₜ σₜ Tₛ σₛ V) (hsafe : PoolSafe pₛ Tₛ σₛ)
    (hsteps : PoolSteps pₜ Tₜ σₜ I Tₜ' σₜ') :
    ∃ Tₛ' σₛ' J, PoolSteps pₛ Tₛ σₛ J Tₛ' σₛ' ∧
      msim (sat := sat) pₜ pₛ Tₜ' σₜ' Tₛ' σₛ' V := by
  induction hsteps generalizing Tₛ σₛ with
  | refl => exact ⟨Tₛ, σₛ, [], .refl _ _, hsim⟩
  | step _ _ _ _ _ _ _ _ hs _ ih =>
    obtain ⟨Tₛ', σₛ', J₁, hsrc, hsim'⟩ := msim_step pₜ pₛ _ _ _ _ _ _ _ _ hsim hsafe hs
    obtain ⟨Tₛ'', σₛ'', J₂, hsrc', hsim''⟩ :=
      ih Tₛ' σₛ' hsim' (pool_steps_safe _ _ _ _ _ _ hsrc hsafe)
    exact ⟨Tₛ'', σₛ'', J₁ ++ J₂, pool_steps_trans _ _ _ _ _ _ _ _ _ hsrc hsrc', hsim''⟩

@[rocq_alias simuliris.simulation.adequacy.msim_safety]
theorem msim_safety (Tₜ Tₛ : TPool Λ) (σₜ σₛ V)
    (hsim : msim (sat := sat) pₜ pₛ Tₜ σₜ Tₛ σₛ V) (hsafe : PoolSafe pₛ Tₛ σₛ) :
    PoolSafe pₜ Tₜ σₜ := by
  intro Tₜ' σₜ' I hsteps eₜ i hlook
  obtain ⟨Tₛ', σₛ', J, hsrc, hsim'⟩ := msim_steps pₜ pₛ _ _ _ _ _ _ _ _ hsim hsafe hsteps
  exact msim_not_stuck pₜ pₛ _ _ _ _ _ _ _ hsim' (pool_steps_safe _ _ _ _ _ _ hsrc hsafe) hlook

@[rocq_alias simuliris.simulation.adequacy.msim_fair_divergence]
theorem msim_fair_divergence (Tₜ Tₛ : TPool Λ) (σₜ σₛ V)
    (hsim : msim (sat := sat) pₜ pₛ Tₜ σₜ Tₛ σₛ V) (hsafe : PoolSafe pₛ Tₛ σₛ)
    (hfair : FairDiv pₜ Tₜ σₜ) : FairDiv pₛ Tₛ σₛ := by
  have hlen := msim_length pₜ pₛ _ _ _ _ _ hsim
  have hc := (fair_div_traditional_coind _ _ _ (msim_safety pₜ pₛ _ _ _ _ _ hsim hsafe)).mp hfair
  obtain ⟨D, hd⟩ := (fair_div_coind_delay_iff _ _ _).mp hc
  have hp := msim_simPool pₜ pₛ _ _ _ _ _ hsim
  apply fair_div_coind_traditional
  have heq : PairPool.src (Λ := Λ) (Tₜ.zip Tₛ) = Tₛ := List.map_snd_zip (Nat.le_of_eq hlen.symm)
  rw [← heq]
  apply simPool_preserves_fair_termination (sat := sat) pₛ pₜ _ D _ σₜ
  · rwa [PairPool.tgt, List.map_fst_zip (Nat.le_of_eq hlen)]
  · rwa [heq]
  · rwa [heq]

@[rocq_alias simuliris.simulation.adequacy.msim_finish_source]
theorem msim_finish_source (Tₜ Tₛ : TPool Λ) (σₜ σₛ : Λ.state) (U V : GSet Nat)
    (hsub : ∀ i : Nat, i ∈ U → ∃ vₜ, Tₜ[i]? = some (ofVal vₜ))
    (hsim : msim (sat := sat) pₜ pₛ Tₜ σₜ Tₛ σₛ V) (hsafe : PoolSafe pₛ Tₛ σₛ) :
    ∃ Tₛ' σₛ' I, PoolSteps pₛ Tₛ σₛ I Tₛ' σₛ' ∧
      msim (sat := sat) pₜ pₛ Tₜ σₜ Tₛ' σₛ' (V ∪ U) := by
  induction U using (FiniteSet.set_wf (S := GSet Nat) (A := Nat)).induction
      generalizing V Tₛ σₜ σₛ with
  | h U ih =>
    by_cases hempty : U = ∅
    · subst U
      refine ⟨Tₛ, σₛ, [], .refl _ _, ?_⟩
      simpa using hsim
    obtain ⟨i, hi⟩ := FiniteSet.set_choose U (mt FiniteSet.size_empty.mp hempty)
    obtain ⟨vₜ, hlook⟩ := hsub i hi
    obtain ⟨Tₛ', σₛ', I, hs, hsim'⟩ :=
      msim_add_val pₜ pₛ vₜ _ _ _ _ _ _ hsim hsafe hlook
    have hlt : U \ {i} ⊂ U := by
      apply LawfulSet.ssubset_subset.mpr
      refine ⟨fun _ h => (LawfulSet.mem_diff.mp h).1, fun he => ?_⟩
      have hn : i ∈ U \ {i} := he.symm ▸ hi
      exact (LawfulSet.mem_diff.mp hn).2 (LawfulSet.mem_singleton.mpr rfl)
    obtain ⟨Tₛ'', σₛ'', J, hs', hsim''⟩ :=
      ih _ hlt Tₛ' σₜ σₛ' (V ∪ {i}) (fun j hj => hsub _ (LawfulSet.mem_diff.mp hj).1)
        hsim' (pool_steps_safe _ _ _ _ _ _ hs hsafe)
    refine ⟨Tₛ'', σₛ'', I ++ J, pool_steps_trans _ _ _ _ _ _ _ _ _ hs hs', ?_⟩
    have heq : V ∪ {i} ∪ (U \ {i}) = V ∪ U := by
      apply LawfulSet.ext
      intro j
      rw [LawfulSet.mem_union, LawfulSet.mem_union, LawfulSet.mem_diff, LawfulSet.mem_union,
        LawfulSet.mem_singleton]
      by_cases hj : j = i
      · simp [hj, hi]
      · simp [hj]
    rw [heq] at hsim''
    exact hsim''

@[rocq_alias simuliris.simulation.adequacy.msim_return]
theorem msim_return (Tₜ Tₜ' Tₛ : TPool Λ) (σₜ σₛ σₜ' I V)
    (hsim : msim (sat := sat) pₜ pₛ Tₜ σₜ Tₛ σₛ V) (hsafe : PoolSafe pₛ Tₛ σₛ)
    (htgt : PoolSteps pₜ Tₜ σₜ I Tₜ' σₜ') :
    ∃ Tₛ' σₛ' J U, PoolSteps pₛ Tₛ σₛ J Tₛ' σₛ' ∧
      msim (sat := sat) pₜ pₛ Tₜ' σₜ' Tₛ' σₛ' U ∧
      (∀ (i : ThreadId) vₜ, Tₜ'[i]? = some (ofVal vₜ) →
        ∃ vₛ, Tₛ'[i]? = some (ofVal vₛ) ∧
          sat iprop(stateInterp pₜ σₜ' pₛ σₛ' Tₛ' ∗ extRel i vₜ vₛ)) := by
  -- First execute the simulation, then finish every thread whose target is a value.
  obtain ⟨Tₛ', σₛ', J₁, hsrc, hsim'⟩ := msim_steps pₜ pₛ _ _ _ _ _ _ _ _ hsim hsafe htgt
  have hsafe' := pool_steps_safe _ _ _ _ _ _ hsrc hsafe
  have hsub : ∀ i : Nat, i ∈ threads Tₜ' \ activeThreads Tₜ' → ∃ vₜ, Tₜ'[i]? = some (ofVal vₜ) := by
    intro i hi
    obtain ⟨ht, hn⟩ := LawfulSet.mem_diff.mp hi
    obtain ⟨e, hlook⟩ := (threads_spec _ _).mp ht
    cases he : toVal e with
    | some v => exact ⟨v, by rw [of_to_val _ _ he]; exact hlook⟩
    | none => exact (hn ((activeThreads_spec _ _).mpr ⟨e, hlook, he⟩)).elim
  obtain ⟨Tₛ'', σₛ'', J₂, hsrc', hsim''⟩ :=
    msim_finish_source pₜ pₛ _ _ _ _ _ _ hsub hsim' hsafe'
  refine ⟨Tₛ'', σₛ'', J₁ ++ J₂, V ∪ (threads Tₜ' \ activeThreads Tₜ'),
    pool_steps_trans _ _ _ _ _ _ _ _ _ hsrc hsrc', hsim'', ?_⟩
  intro i vₜ hlook
  have hi : i ∈ V ∪ (threads Tₜ' \ activeThreads Tₜ') := by
    refine LawfulSet.mem_union.mpr (.inr (LawfulSet.mem_diff.mpr
      ⟨(threads_spec _ _).mpr ⟨_, hlook⟩, fun ha => ?_⟩))
    obtain ⟨e, he, hn⟩ := (activeThreads_spec _ _).mp ha
    obtain rfl := Option.some.inj (he.symm.trans hlook)
    rw [to_of_val] at hn
    contradiction
  obtain ⟨vₜ', vₛ, ht, hs, hsat⟩ := msim_proj_val pₜ pₛ _ _ _ _ _ _ hi
    (pool_steps_safe _ _ _ _ _ _ hsrc' hsafe') hsim''
  obtain rfl := ofVal_inj (Option.some.inj (ht.symm.trans hlook))
  exact ⟨vₛ, hs, hsat⟩

end MetaLevelSimulation

section AdequacyStatement

variable {PROP : Type _} [BI PROP] [BIUpdate PROP] [BIAffine PROP] [BIPersistentlyForall PROP]
variable {Λ : Language} {sat : PROP → Prop} [Satisfiable sat]
variable (I : Λ.state → Λ.state → Prop) (main : Ident) (u : Λ.val) (O : Λ.val → Λ.val → Prop)
local bi PROP

/-- The simulation parameters may be chosen after the initial states and under the update. -/
@[rocq_alias simuliris.simulation.adequacy.slsls_adequacy]
theorem slsls_adequacy (pₜ pₛ : Prog Λ)
    (hsat : sat iprop(∀ σₜ σₛ, ⌜I σₜ σₛ⌝ -∗ |==> ∃ (simG : SimulirisGS PROP Λ),
      progRel pₜ pₛ ∗
      simG.stateInterp pₜ σₜ pₛ σₛ [ofCall main u] ∗
      progsAre pₜ pₛ ∗
      extRel 0 u u ∗
      ∀ vₛ vₜ, extRel 0 vₜ vₛ -∗ ⌜O vₜ vₛ⌝)) :
    ProgRef I main u O pₜ pₛ := by
  intro σₜ σₛ hI hsafe
  obtain ⟨fnₛ, hlook⟩ := safe_call_in_prg pₛ Λ.emptyEctx _ _ σₛ main u hsafe
    (by rw [fill_empty]; exact .refl _ _)
  have ht := sat_forall _ σₜ hsat
  have hs := sat_forall _ σₛ ht
  have hu := sat_wand _ _ (pure_intro hI) hs
  obtain ⟨simG, h⟩ := sat_exists _ (sat_bupd _ hu)
  let obs : PROP := iprop(∀ vₛ vₜ, extRel 0 vₜ vₛ -∗ ⌜O vₜ vₛ⌝)
  have hsim : msim (sat := satFrame (sat := sat) obs) pₜ pₛ [ofCall main u] σₜ
      [ofCall main u] σₛ ∅ := by
    unfold msim satFrame obs
    refine sat_mono _ _ ?_ h
    iintro ⟨Hloc, Hsi, Hprogs, Hunit, $⟩
    iframe Hsi
    isplitr
    · ipureintro
      exact fun _ hi => (LawfulSet.mem_empty hi).elim
    iapply bigSepL2_singleton.mpr
    iapply open_to_closed_call pₜ pₛ main u u 0 (Option.isSome_iff_exists.mpr ⟨fnₛ, hlook⟩)
      $$ Hloc Hprogs Hunit
  refine ⟨?_, ?_, ?_⟩
  · intro hfair
    exact msim_fair_divergence pₜ pₛ _ _ _ _ _ hsim hsafe hfair
  · intro vₜ Tₜ σₜ' J hsteps
    obtain ⟨Tₛ, σₛ', J', U, hs', _, hvals⟩ := msim_return pₜ pₛ _ _ _ _ _ _ _ _ hsim hsafe hsteps
    obtain ⟨vₛ, hlook', hsat'⟩ := hvals 0 vₜ rfl
    cases Tₛ with
    | nil => contradiction
    | cons e Tₛ =>
      obtain rfl := Option.some.inj hlook'
      refine ⟨vₛ, Tₛ, σₛ', J', hs', ?_⟩
      unfold satFrame obs at hsat'
      refine sat_elim _ (sat_mono _ _ ?_ hsat')
      iintro ⟨Hobs, _, Hval⟩
      iapply Hobs $$ Hval
  · exact msim_safety pₜ pₛ _ _ _ _ _ hsim hsafe

end AdequacyStatement
end Simuliris
