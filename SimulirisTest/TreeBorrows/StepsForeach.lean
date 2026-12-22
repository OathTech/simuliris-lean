module

import Simuliris.TreeBorrows.StepsForeach

namespace Simuliris.TreeBorrows.Test
open GMap

theorem otherBlock (ts ts' : Trees) (a b : Block) (ha : a ≠ b)
    (f : Tree Item → Option (Tree Item)) (h : applyWithinTrees f a ts = some ts') :
    ts'[b]? = ts[b]? :=
  ((apply_within_trees_lookup _ _ _ _ h).2 b ha).symm

theorem freshRead (b : Block) (h : Mem) (hf : ∀ z : Int, (b, z) ∉ dom h)
    (z : Int) (n : Nat) (s : Scalar) (he : (initMem (b, 0) n h)[(b, z)]? = some s) :
    s = .poison ∧ 0 ≤ z ∧ z < n := by
  rcases initMem_lookup_fresh_inv _ _ _ _ _ _ hf he with ⟨h, _, hz⟩ | ⟨h, _⟩ | ⟨_, h⟩
  · exact ⟨Option.some.inj h, hz⟩
  · contradiction
  · exact (h rfl).elim

#print axioms initMem_foldr
#print axioms freeMem_foldr
#print axioms initMem_dom
#print axioms apply_within_trees_lookup
#print axioms initMem_lookup_empty
#print axioms freeMem_dom_inv
#print axioms initMem_lookup_fresh_inv
#print axioms freshRead

end Simuliris.TreeBorrows.Test
