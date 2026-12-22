module

import Simuliris.StackedBorrows.StepsForeach

namespace Simuliris.StackedBorrows.Test
open GMap

theorem readDomain (α α' : Stacks) (l : Loc) (n : Nat) (cs : CallIdSet) (tg : Tag)
    (h : memoryRead α cs l tg n = some α') : dom α = dom α' :=
  forEach_dom α l n _ α' h

theorem deallocateRange (α α' : Stacks) (l : Loc) (n : Nat) (cs : CallIdSet) (tg : Tag)
    (h : memoryDeallocated α cs l tg n = some α') (i : Nat) (hi : i < n) :
    α'[l +ₗ i]? = none := by
  obtain ⟨_, _, _, hr, _⟩ := (forEach_true_lookup_case_2 α l n _ α' h).1 i hi
  exact hr

theorem independentBlocks (l l' : Loc) (n : Nat) (h : Mem) (hne : l'.1 ≠ l.1) :
    (initMem l n h)[l']? = h[l']? :=
  (initMem_lookup l n h).2 l' fun _ _ he => hne (by rw [he]; rfl)

#print axioms initMem_foldr
#print axioms freeMem_foldr
#print axioms initStacks_foldr
#print axioms initMem_dom
#print axioms forEach_lookup_case
#print axioms forEach_lookup_case_2
#print axioms initMem_lookup_empty
#print axioms initStacks_lookup_case_2
#print axioms readDomain
#print axioms deallocateRange
#print axioms independentBlocks

end Simuliris.StackedBorrows.Test
