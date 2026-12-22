module

import Simuliris.TreeBorrows.TreesEqual.TreesEqualDealloc
import Simuliris.TreeBorrows.TreesEqual.TreesEqualPreservedByAccess

namespace Simuliris.TreeBorrows.Test
open BorLang

-- Match the two deallocations before deleting the block (steps_refl_delete.v).
theorem pairedDeallocation {s t : State} {b : Block} {a : Tag} {r : Range'} {s' : Trees}
    (hs : StateWf s) (ht : StateWf t) (hcs : s.scs = t.scs)
    (he : TreesEqual s.scs .forwards s.strs t.strs) (hc : TreesContain a s.strs b)
    (ha : applyWithinTrees (memoryDeallocate s.scs a r) b s.strs = some s') :
    ∃ t', applyWithinTrees (memoryDeallocate s.scs a r) b t.strs = some t' ∧
      TreesEqual s.scs .forwards s' t' := by
  refine apply_within_trees_equal _ _ _ _ _ _ _ ?_ ha he
  intro tr₁ tr₁' tr₂ ha₁ he' hl₁ _ hl₂
  have hc₁ : TreeContains a tr₁ := by
    unfold TreesContain TreesAtBlock at hc
    rw [hl₁] at hc
    exact hc
  have hu₁ := hs.treeUnq.1 _ _ hl₁
  have hu₂ := ht.treeUnq.1 _ _ hl₂
  have hn₁ := hs.treeNoActiveCousins _ _ hl₁
  have hn₂ : NoActiveCousins s.scs tr₂ := by rw [hcs]; exact ht.treeNoActiveCousins _ _ hl₂
  have hm₁ := hs.treeMoreActive _ _ hl₁
  have hm₂ := ht.treeMoreActive _ _ hl₂
  obtain ⟨tr₂', ha₂⟩ := Option.isSome_iff_exists.mp (tree_equal_allows_more_deallocation _ hu₁ hu₂
    (by rw [hcs]; exact ht.treeNotDisabled _ _ hl₂) hn₁ hn₂ hm₁ hm₂ (ht.treeMoreInit _ _ hl₂)
    he' (hu₁ _ hc₁) (Option.isSome_iff_exists.mpr ⟨_, ha₁⟩))
  exact ⟨tr₂', ha₂, tree_equal_memory_deallocate _ hu₁ hu₂ hm₁ hn₁ hm₂ hn₂ he' hc₁ ha₁ ha₂⟩

#print axioms trees_equal_same_protector_end_action
#print axioms tree_equal_allows_more_deallocation
#print axioms pairedDeallocation

end Simuliris.TreeBorrows.Test
