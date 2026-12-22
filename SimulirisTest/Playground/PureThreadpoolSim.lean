module

import Simuliris.Playground.PureThreadpoolSim

namespace Simuliris.Playground.Test

-- One self-loop. A fair schedule exists, so transfer exercises the terminal
-- theorem with a real divergence proof and a concrete per-thread simulation.
private instance spinLanguage : Language where
  expr := Unit
  step _ _ fs := fs = []
  val _ := False
  isVal _ := inferInstanceAs (Decidable False)
  val_no_step _ h := h.elim

private theorem spinSim : SimExpr (Λ := spinLanguage) () () := by
  let R : Unit → Unit → Prop := fun _ _ => True
  have post := gfp_greatest_post_fixpoint (SimExprBody (Λ := spinLanguage)) R
  refine post ?_ () () trivial
  intro t s _
  apply (lfp_fixpoint (SimExprInner (Λ := spinLanguage) R) t s).mpr
  refine .inr ⟨⟨(), [], rfl⟩, ?_⟩
  intro u fs h
  change fs = [] at h
  subst fs
  exact .inr ⟨s, s, [], FromMathlib.Relation.ReflTransGen.refl, rfl, rfl, fun _ _ _ => trivial⟩

private theorem spinTransfer : ∃ D, FairDiv (Λ := spinLanguage) [()] D := by
  let P : Pool spinLanguage := [((), ())]
  have h : FairDivAlt (Λ := spinLanguage) [()] := by
    refine FairDivAlt.coinduct (fun t => t = [()]) ?_ _ rfl
    rintro t rfl
    refine ⟨[()], [0], pool_steps_single _ _ _ ?_, ⟨?_, ?_⟩, rfl⟩
    · exact .takePoolStep 0 [] () () [] [] rfl rfl
    · refine Iris.Std.LawfulSet.ssubset_subset.mpr ⟨Iris.Std.LawfulSet.empty_subset, fun he => ?_⟩
      have hi : 0 ∈ activeThreads (Λ := spinLanguage) [()] :=
        (activeThreads_spec ..).mpr ⟨(), rfl, id⟩
      exact Iris.Std.LawfulSet.mem_empty (he.symm ▸ hi)
    · intro i hi
      obtain ⟨_, hl, _⟩ := (activeThreads_spec ..).mp hi
      cases i with
      | zero => exact Iris.Std.LawfulSet.mem_ofList.mp (by simp)
      | succ i => simp at hl
  obtain ⟨D, hd⟩ := (fair_div_iff _).mp h
  exact simExprAll_preserves_fair_termination P D hd fun _ _ _ => spinSim

#print axioms simExpr_fixpoint
#print axioms simExpr_to_pool
#print axioms simPool_unfold_fair_div
#print axioms simPool_preserves_fair_termination
#print axioms simExprAll_preserves_fair_termination
#print axioms spinTransfer

end Simuliris.Playground.Test
