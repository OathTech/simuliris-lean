module

import Simuliris.TreeBorrows.TreesEqual.TreesEqualEndcallLaw

namespace Simuliris.TreeBorrows.Test
open BorLang

-- Remove a completed call from the two post-access trees (steps_refl_endcall.v).
theorem endCallRelation {s t : State} {c : CallId} {s' t' : Trees}
    (hs : StateWf s) (ht : StateWf t) (hcs : s.scs = t.scs)
    (hp : s.snp = t.snp) (hn : s.snc = t.snc) (hc : c ∈ s.scs)
    (h₁ : treesAccessAllProtectedInitialized s.scs c s.strs = some s')
    (h₂ : treesAccessAllProtectedInitialized s.scs c t.strs = some t')
    (he : TreesEqual s.scs .forwards s' t') : TreesEqual (s.scs \ {c}) .forwards s' t' :=
  trees_equal_remove_call _ _ _ _ _ _ _ _ hs.treeUnq ht.treeUnq hs.treeMoreInit ht.treeMoreInit
    hs.treeCompat (by rw [hp, hn]; exact ht.treeCompat) hs.treeMoreActive ht.treeMoreActive
    hs.treeNoActiveCousins (by rw [hcs]; exact ht.treeNoActiveCousins)
    hs.treeNotDisabled (by rw [hcs]; exact ht.treeNotDisabled) hc h₁ h₂ he

#print axioms tree_access_many_pseudo_confl_becomes_real
#print axioms tree_access_many_pseudo_dis_becomes_real
#print axioms tree_get_all_protected_initialized_idemp
#print axioms disabled_tag_remove_call
#print axioms endCallRelation

end Simuliris.TreeBorrows.Test
