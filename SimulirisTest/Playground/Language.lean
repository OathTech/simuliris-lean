module

import Simuliris.Playground.Language

namespace Simuliris.Playground.Test

private instance looping : Language where
  expr := Bool
  step x y fs := x = false ∧ y = false ∧ fs = []
  val x := x = true
  isVal x := inferInstanceAs (Decidable (x = true))
  val_no_step _ hv := by
    rintro ⟨_, _, he, _⟩
    exact Bool.noConfusion (hv.symm.trans he)

-- Filtering retains the original thread indices, even for equal expressions.
example : 2 ∈ activeThreads (Λ := looping) [false, true, false] ∧
    1 ∉ activeThreads (Λ := looping) [false, true, false] := by
  rw [activeThreads_spec, activeThreads_spec]
  exact ⟨⟨false, rfl, by decide⟩, by rintro ⟨_, h, hv⟩; cases h; exact hv rfl⟩

private theorem round : FairDivAlt (Λ := looping) [false] := by
  refine FairDivAlt.coinduct (fun t => t = [false]) ?_ _ rfl
  rintro t rfl
  refine ⟨[false], [0], pool_steps_single _ _ _ ?_, ⟨?_, ?_⟩, rfl⟩
  · exact .takePoolStep 0 [] false false [] [] ⟨rfl, rfl, rfl⟩ rfl
  · apply Iris.Std.LawfulSet.ssubset_subset.mpr
    refine ⟨Iris.Std.LawfulSet.empty_subset, fun he => ?_⟩
    have h : 0 ∈ activeThreads (Λ := looping) [false] :=
      (activeThreads_spec ..).mpr ⟨false, rfl, by decide⟩
    exact Iris.Std.LawfulSet.mem_empty (he.symm ▸ h)
  · intro i hi
    obtain ⟨e, h, _⟩ := (activeThreads_spec ..).mp hi
    cases i with
    | zero => exact Iris.Std.LawfulSet.mem_ofList.mp (by simp)
    | succ i => simp at h

example : ∃ T', PoolSteps (Λ := looping) [false] (fairDivAltTraceStrong _ round).val T' ∧
    FairDivAlt T' := by
  fail_if_success unfold fairDivAltTraceStrong
  obtain ⟨T', _, hs, hf⟩ := (fairDivAltTraceStrong _ round).property
  exact ⟨T', hs, hf⟩

private theorem oneDelay : ∃ D, FairDiv (Λ := looping) [false] D :=
  (fair_div_iff _).mp round

private theorem noRound : ¬ FairDivAlt (Λ := looping) [true] := by
  intro h
  obtain ⟨D, hd⟩ := (fair_div_iff _).mp h
  cases hd with
  | step _ _ _ hs _ _ =>
    obtain ⟨e, _, _, hstep, hl, _⟩ := fair_pool_step_inv _ _ _ _ _ hs
    rw [List.getElem?_singleton] at hl
    split at hl <;> cases hl
    exact Bool.noConfusion hstep.1

#print axioms pool_step_iff
#print axioms fair_div_active_threads_steps
#print axioms fairDivAltTraceStrong
#print axioms fair_div_alt_inv
#print axioms fair_div_iff
#print axioms oneDelay
#print axioms noRound

end Simuliris.Playground.Test
