module

import Simuliris.TreeBorrows.LangBase

namespace Simuliris.TreeBorrows.Test

example : (inferInstance : DecidableEq AccessKind) = instDecidableEqAccessKind := rfl

example (i : Int) (p : Permission) :
    itemLookup ⟨0, none, p, ∅⟩ i = ⟨.lazy, p⟩ := by
  simp [itemLookup]

example (it : Item) (i : Int) (p : Permission) :
    itemLookup { it with iperm := it.iperm.insert i ⟨.init, p⟩ } i = ⟨.init, p⟩ := by
  simp [itemLookup]

example (fn : FName) (l : Loc) (t : Tag) (n : Nat) :
    toCall (ofCall fn (.place l t n)) = some (fn, .place l t n) := rfl

example (p : PermInit) : mostInit .init p = .init := rfl

#print axioms permissionCountable
#print axioms protectorCountable
#print axioms instDecidableEqItem
#print axioms pointerKindCountable
#print axioms isClosedList_eq_all
#print axioms list_forall_toValue

end Simuliris.TreeBorrows.Test
