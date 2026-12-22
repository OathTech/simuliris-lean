module

import Simuliris.Simulation.Fairness

open Simuliris

variable {Λ : Language}

-- The fairness conversions on the two sides of msim_fair_divergence
-- (simulation/adequacy.v:223–227). The simulation itself is a separate proof.
example (pₜ pₛ : Prog Λ) (Tₜ Tₛ σₜ σₛ) (hsafe : PoolSafe pₜ Tₜ σₜ)
    (transfer : ∀ D, FairDivDelay pₜ Tₜ D σₜ → FairDivCoind pₛ Tₛ σₛ)
    (h : FairDiv pₜ Tₜ σₜ) : FairDiv pₛ Tₛ σₛ := by
  have hc := (fair_div_traditional_coind pₜ Tₜ σₜ hsafe).mp h
  obtain ⟨D, hd⟩ := (fair_div_coind_delay_iff pₜ Tₜ σₜ).mp hc
  exact fair_div_coind_traditional pₛ Tₛ σₛ (transfer D hd)

-- Consume the facts carried by the opaque witnesses.
example {p : Prog Λ} {T σ} (h : FairDivCoind p T σ) :
    ∃ T' σ', PoolSteps p T σ (fairDivCoindTraceStrong h).val T' σ' ∧ FairDivCoind p T' σ' := by
  fail_if_success unfold fairDivCoindTraceStrong
  obtain ⟨T', σ', _, hs, hf⟩ := (fairDivCoindTraceStrong h).property
  exact ⟨T', σ', hs, hf⟩

example {p : Prog Λ} {T σ D} (h : FairDivDelay p T D σ) :
    StepDecr (fairDivDelayStepInvStrong h).val.1.id D (fairDivDelayStepInvStrong h).val.2 := by
  fail_if_success unfold fairDivDelayStepInvStrong
  exact (fairDivDelayStepInvStrong h).property.2.2.1

-- A thread with zero delay must be the one that steps.
example (i j : Nat) (D D' : Delays) (h : StepDecr i D D') (hj : D[j]? = some 0) : j = i := by
  by_cases he : j = i
  · exact he
  · obtain ⟨_, hf, _⟩ := h j 0 he hj
    contradiction

-- Repetition resets the delay at the first occurrence.
example (D : Delays) : (delaysForTrace [0, 1, 0] D)[1]? = some 1 := by
  rw [delaysForTrace, GMap.lookup_insert_ne (by decide), Std.ExtTreeMap.getElem?_map,
    delaysForTrace, Std.ExtTreeMap.getElem?_insert_self]
  rfl

#print axioms fair_div_to_fair_div_coind
#print axioms fair_div_delay_tc_fair_div_delay
#print axioms fair_div_delay_active_threads_steps
#print axioms fair_div_coind_unfold
#print axioms fairDivCoindTraceStrong
#print axioms fairDivDelayStepInvStrong
#print axioms fairDivDelayToExec_steps
#print axioms fairDivDelayToExec_fair
#print axioms fair_div_coind_delay_iff
#print axioms fair_div_traditional_coind
