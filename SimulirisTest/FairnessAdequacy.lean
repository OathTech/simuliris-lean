module

import Simuliris.Simulation.FairnessAdequacy

open Iris Iris.BI Iris.BI.BigSepL2 Simuliris

variable {PROP : Type _} [BI PROP] [BIUpdate PROP] [BIAffine PROP] [BIPersistentlyForall PROP]
    {Λ : Language} [SimulirisGS PROP Λ] {sat : PROP → Prop} [Satisfiable sat]
local bi PROP

-- The paired-list conversion and the final step of msim_fair_divergence.
-- Use a frame so that the observation relation can stay outside the pool.
example (F : PROP) (pₜ pₛ : Prog Λ) (Tₜ Tₛ : TPool Λ) (D σₜ σₛ)
    (hlen : Tₜ.length = Tₛ.length)
    (hf : FairDivDelay pₜ Tₜ D σₜ) (hs : PoolSafe pₛ Tₛ σₛ)
    (h : satFrame (sat := sat) F iprop(stateInterp pₜ σₜ pₛ σₛ Tₛ ∗
      [∗list] i ↦ t;u ∈ Tₜ;Tₛ, csimExpr (liftPost (extRel i)) i t u)) :
    FairDiv pₛ Tₛ σₛ := by
  have hp : satFrame (sat := sat) F iprop(stateInterp pₜ σₜ pₛ σₛ Tₛ ∗ simPool (Tₜ.zip Tₛ)) := by
    refine sat_mono _ _ ?_ h
    iintro ⟨$, Hsims⟩
    iapply csimExpr_to_pool
    ihave H := bigSepL2_alt.mp $$ Hsims
    unfold csimExprAll
    simp only [Nat.zero_add]
    iapply and_elim_r $$ H
  apply fair_div_coind_traditional
  have heq : PairPool.src (Λ := Λ) (Tₜ.zip Tₛ) = Tₛ := List.map_snd_zip (Nat.le_of_eq hlen.symm)
  rw [← heq]
  apply simPool_preserves_fair_termination (sat := satFrame (sat := sat) F) pₛ pₜ _ D _ σₜ
  · rwa [PairPool.tgt, List.map_fst_zip (Nat.le_of_eq hlen)]
  · rwa [heq]
  · rwa [heq]

#print axioms mustStep_ind
#print axioms simPool_coind
#print axioms mustStepAll_add_values
#print axioms csimExpr_target_step_unfold
#print axioms csimExpr_mustStepAll_core_ind
#print axioms csimExpr_to_pool
#print axioms mustStep_sat
#print axioms simPool_sat_unfold
#print axioms simPool_preserves_fair_termination
