module

import Simuliris.TreeBorrows.TreesEqual.DisabledTagRejectsReadPrecisely

namespace Simuliris.TreeBorrows.Test

-- The uses in steps_source_only.v:54 and steps_unique.v:72 are commented
-- out. This client separately checks the nonchildren-only specialization.
theorem readFailsIff (C : CallIdSet) (t : Tag) (it : Item) (r : Range') (tr : Tree Item)
    (hw : WfTree tr) (hn : ProtectedParentsNotDisabled C tr) (ha : NoActiveCousins C tr)
    (hl : TreeLookup tr t it) (hp : ∀ l, Range'Contains r l →
      (itemLookup it l).perm ≠ .reservedIM ∧ (itemLookup it l).perm ≠ .cell) :
    memoryAccessMaybeNonchildrenOnly true .read C t r tr = none ↔
      ∃ l, Range'Contains r l ∧ DisabledTagAt C tr t l := by
  constructor
  · intro he
    obtain ⟨l, hr, hd | ⟨_, hf⟩⟩ := read_fails_disabled_tag_or_prot_act_child C true t it r tr
      hw hn ha hl hp he
    · exact ⟨l, hr, hd⟩
    · cases hf
  · rintro ⟨l, hr, hd⟩
    exact disabled_tag_no_access C true tr .read t l r hw hd hr

#print axioms pseudo_disabled_no_child_access
#print axioms disabled_tag_no_access
#print axioms read_fails_disabled_tag_or_prot_act_child
#print axioms readFailsIff

end Simuliris.TreeBorrows.Test
