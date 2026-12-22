module

import Simuliris.TreeBorrows.TreesEqual.TreesEqualInitcall

namespace Simuliris.TreeBorrows.Test
open BorLang

-- steps_refl.v, inside the update to the state relation.
theorem initCallEqual {σₛ σₜ : State}
    (hwₛ : StateWf σₛ) (hwₜ : StateWf σₜ) (hp : σₛ.snp = σₜ.snp) (hc : σₛ.snc = σₜ.snc)
    (he : TreesEqual σₛ.scs .forwards σₛ.strs σₜ.strs) :
    TreesEqual ({σₛ.snc} ∪ σₛ.scs) .forwards σₛ.strs σₜ.strs := by
  rw [Iris.Std.LawfulSet.union_comm]
  exact trees_equal_mono _ _ _ _ _ _ hwₛ.treeCompat (by rw [hp, hc]; exact hwₜ.treeCompat)
    hwₛ.treeUnq hwₜ.treeUnq he

#print axioms protector_not_active_extend
#print axioms disabled_tag_mono
#print axioms perm_eq_up_to_C_mono
#print axioms trees_equal_mono
#print axioms initCallEqual

end Simuliris.TreeBorrows.Test
