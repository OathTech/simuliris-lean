module

import Simuliris.TreeBorrows.TreesEqual.TreesEqualEndcallLaw2
import Simuliris.TreeBorrows.TreesEqual.TreesEqualEndcallLaw

namespace Simuliris.TreeBorrows.Test

open BorLang

-- Match the end-call scan and remove the protector in the order used by sim_endcall.
theorem matchEndCall {s t : State} {c : CallId} {s' : Trees}
    (hs : StateWf s) (ht : StateWf t) (hcs : s.scs = t.scs)
    (hp : s.snp = t.snp) (hn : s.snc = t.snc) (hc : c ∈ s.scs)
    (he : TreesEqual s.scs .forwards s.strs t.strs)
    (h₁ : treesAccessAllProtectedInitialized s.scs c s.strs = some s') :
    ∃ t', treesAccessAllProtectedInitialized s.scs c t.strs = some t' ∧
      TreesEqual (s.scs \ {c}) .forwards s' t' := by
  obtain ⟨t', h₂, he'⟩ := trees_equal_access_all_protected_initialized _ _ _ _ _ _ _
    hs.treeUnq ht.treeUnq ht.treeMoreInit hs.treeMoreActive ht.treeMoreActive
    hs.treeNotDisabled (by rw [hcs]; exact ht.treeNotDisabled)
    hs.treeNoActiveCousins (by rw [hcs]; exact ht.treeNoActiveCousins)
    hs.treeCompat (by rw [hp, hn]; exact ht.treeCompat) hc he h₁
  exact ⟨t', h₂, trees_equal_remove_call _ _ _ _ _ _ _ _ hs.treeUnq ht.treeUnq
    hs.treeMoreInit ht.treeMoreInit hs.treeCompat (by rw [hp, hn]; exact ht.treeCompat)
    hs.treeMoreActive ht.treeMoreActive hs.treeNoActiveCousins (by rw [hcs]; exact ht.treeNoActiveCousins)
    hs.treeNotDisabled (by rw [hcs]; exact ht.treeNotDisabled) hc h₁ h₂ he'⟩

#print axioms tree_equals_protected_initialized
#print axioms trees_equal_access_all_protected_initialized
#print axioms disabled_tag_access_all_protected_initialized
#print axioms matchEndCall

end Simuliris.TreeBorrows.Test
