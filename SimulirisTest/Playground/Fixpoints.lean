module

import Simuliris.Playground.Fixpoints

namespace Simuliris.Playground.Test

section TwoOrders
variable {L : Type} [HasEquiv.{_,0} L] {r s : L → L → Prop}
    [lr : Lattice L r] [ls : Lattice L s]
include lr ls

example : (inferInstance : Lattice L r) = lr := rfl
example : (inferInstance : Lattice L s) = ls := rfl
example (P : L → Prop) : Lattice.sup (leq := r) P = lr.sup P := rfl
example (x : L) : r x (top (leq := r)) := top_upper_bound x
example (x : L) : s x (top (leq := s)) := top_upper_bound (leq := s) x

example (f : L → L) [Mono (leq := r) f] :
    gfp (leq := r) f ≈ f (gfp (leq := r) f) :=
  gfp_fixpoint (leq := r) f

end TwoOrders

private def next (r : Nat → Nat → Prop) (x y : Nat) := x = y ∨ r (x+1) (y+1)

private instance : Mono next where
  mono _ _ h x y := Or.imp_right (h (x+1) (y+1))

private theorem unfoldRel (x y : Nat) :
    gfp next x y ↔ x = y ∨ gfp next (x+1) (y+1) :=
  gfp_fixpoint next x y

private theorem inductiveEq : lfp next ⪯ (fun x y => x = y) := by
  apply lfp_strong_ind
  intro x y h
  rcases h with he | hr
  · exact he
  · have h := meet_left (fun x y : Nat => x = y) (lfp next)
    exact Nat.succ.inj (h (x+1) (y+1) hr)

private theorem coinductiveAll : (fun _ _ : Nat => True) ⪯ gfp next := by
  apply (gfp_parametric_coind next _).mpr
  intro x y _
  right
  let all := fun _ _ : Nat => True
  have h := gfp_greatest_post_fixpoint (fun r => join all (next r)) all
    (join_left all (next all))
  exact h (x+1) (y+1) trivial

#print axioms gfp_parametric_coind
#print axioms lfp_parametric_ind
#print axioms lfp_mono
#print axioms gfp_mono
#print axioms unfoldRel
#print axioms inductiveEq
#print axioms coinductiveAll

end Simuliris.Playground.Test
