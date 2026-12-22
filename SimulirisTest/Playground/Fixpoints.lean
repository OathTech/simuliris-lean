module

import Simuliris.Playground.Fixpoints

namespace Simuliris.Playground.Test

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
  · exact Nat.succ.inj (meet_left (fun x y : Nat => x = y) (lfp next) (x+1) (y+1) hr)

private theorem coinductiveAll : (fun _ _ : Nat => True) ⪯ gfp next := by
  apply (gfp_parametric_coind next _).mpr
  intro x y _
  right
  let all := fun _ _ : Nat => True
  exact gfp_greatest_post_fixpoint (fun r => join all (next r)) all
    (join_left all (next all)) (x+1) (y+1) trivial

#print axioms gfp_parametric_coind
#print axioms lfp_parametric_ind
#print axioms lfp_mono
#print axioms gfp_mono
#print axioms unfoldRel
#print axioms inductiveEq
#print axioms coinductiveAll

end Simuliris.Playground.Test
