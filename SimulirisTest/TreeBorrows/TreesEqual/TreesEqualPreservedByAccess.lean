module

import Simuliris.TreeBorrows.TreesEqual.TreesEqualPreservedByAccess
import Simuliris.TreeBorrows.TreesEqual.TreesEqualMoreAccess

namespace Simuliris.TreeBorrows.Test
open BorLang

-- Success transfer followed by preservation (steps_read_write_simple.v:121–125).
theorem pairedPublicAccess {s t : State} {b : Block} {a : Tag} {r : Range'} {s' : Trees}
    (hs : StateWf s) (ht : StateWf t) (hc : s.scs = t.scs)
    (he : TreesEqual s.scs .forwards s.strs t.strs) (ha : TreesContain a s.strs b)
    (k : AccessKind) (h : applyWithinTrees (memoryAccess k s.scs a r) b s.strs = some s') :
    ∃ t', applyWithinTrees (memoryAccess k t.scs a r) b t.strs = some t' ∧
      TreesEqual s.scs .forwards s' t' := by
  obtain ⟨t', ht'⟩ := Option.isSome_iff_exists.mp (trees_equal_allows_more_access _ _ _ _ _ _ _ _ he
    hs.treeUnq ht.treeUnq (by rw [hc]; exact ht.treeNotDisabled) ht.treeMoreInit ha
    (fun _ => rfl) (Option.isSome_iff_exists.mpr ⟨_, h⟩))
  exact ⟨t', by rw [← hc]; exact ht', trees_equal_preserved_by_access _ hs.treeUnq ht.treeUnq
    hs.treeMoreActive ht.treeMoreActive hs.treeNoActiveCousins
    (by rw [hc]; exact ht.treeNoActiveCousins) he ha h ht'⟩

#print axioms access_preserves_pseudo_conflicted_activable
#print axioms item_apply_access_effect_on_initialized
#print axioms perm_eq_up_to_C_preserved_by_access
#print axioms tree_equal_preserved_by_memory_access
#print axioms tree_equal_preserved_by_memory_access_nonchildren_only
#print axioms tree_equal_memory_deallocate
#print axioms trees_equal_preserved_by_access
#print axioms pairedPublicAccess

end Simuliris.TreeBorrows.Test
