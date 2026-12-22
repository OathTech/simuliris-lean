module

import Simuliris.StackedBorrows.StepsInv

namespace Simuliris.StackedBorrows.Test
open BorLang

theorem failureDeterminesCopy (P : Prog) (l : Loc) (t : Tag) (T : Ty) (σ σ' : State)
    (e : Expr) (efs : List Expr)
    (h : BaseStep P (.copy (.place l t T)) σ e σ' efs)
    (denied : memoryRead σ.sst σ.scs l t (tsize T) = none) :
    e = .val (List.replicate (tsize T) .poison) ∧ σ' = σ ∧ efs = [] := by
  obtain ⟨noFork, hcases⟩ := head_copy_inv _ _ _ _ _ _ _ _ h
  rcases hcases with ⟨v, a, _, ok, _⟩ | ⟨he, _, hs⟩
  · rw [denied] at ok
    contradiction
  · exact ⟨he, hs, noFork⟩

example (P : Prog) (e : Expr) (σ σ' : State) (efs : List Expr) (c : CallId)
    (h : BaseStep P (.endCall sb(#[.callId c])) σ e σ' efs) : c ∈ σ.scs ∧ c ∉ σ'.scs := by
  obtain ⟨hc, _, _, rfl⟩ := head_endCall_inv _ _ _ _ _ _ h
  exact ⟨hc, fun h' => (Iris.Std.mem_diff.mp h').2 (Iris.Std.mem_singleton.mpr rfl)⟩

#print axioms head_free_inv
#print axioms head_copy_inv
#print axioms head_write_inv
#print axioms head_retag_inv
#print axioms head_initCall_inv
#print axioms head_endCall_inv
#print axioms head_alloc_inv
#print axioms failureDeterminesCopy

end Simuliris.StackedBorrows.Test
