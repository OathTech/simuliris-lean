module

import Simuliris.TreeBorrows.ReadReadReorder.EquivalenceDef

namespace Simuliris.TreeBorrows.Test
open BorLang ReadReadReorder

example (P : Prog) (e : Expr) (σ : State) (e' : Expr) (σ' : State) :
    NSteps P e σ e' σ' 0 ↔ e = e' ∧ σ = σ' := Iff.rfl

example (P : Prog) (e : Expr) (σ : State) (e' : Expr) (σ' : State) :
    NSteps P e σ e' σ' 1 ↔
      ∃ e₁ σ₁, PrimStep (Λ := borLang) P e σ e₁ σ₁ [] ∧ e₁ = e' ∧ σ₁ = σ' := Iff.rfl

example (P : Prog) (e : Expr) : EventuallyEqual P e e :=
  ⟨0, fun σ _ => ⟨.noStepsLeft _ σ, .noStepsLeft _ σ, fun _ _ h => h, fun _ _ h => h⟩⟩

#print axioms EventuallyEqual

end Simuliris.TreeBorrows.Test
