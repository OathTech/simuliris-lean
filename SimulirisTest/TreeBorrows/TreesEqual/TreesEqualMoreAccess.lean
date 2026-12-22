module

import Simuliris.TreeBorrows.TreesEqual.TreesEqualMoreAccess

namespace Simuliris.TreeBorrows.Test
open BorLang

-- The two applications in steps_read_write_simple.v:121,240.
theorem transferPublicAccess {s t : State} {b : Block} {a : Tag} {r : Range'} {s' : Trees}
    (hs : StateWf s) (ht : StateWf t) (hc : s.scs = t.scs)
    (he : TreesEqual s.scs .forwards s.strs t.strs) (ha : TreesContain a s.strs b)
    (k : AccessKind) (h : applyWithinTrees (memoryAccess k s.scs a r) b s.strs = some s') :
    ∃ t', applyWithinTrees (memoryAccess k t.scs a r) b t.strs = some t' := by
  rw [← hc]
  exact Option.isSome_iff_exists.mp (trees_equal_allows_more_access _ _ _ _ _ _ _ _ he
    hs.treeUnq ht.treeUnq (by rw [hc]; exact ht.treeNotDisabled) ht.treeMoreInit ha
    (fun _ => rfl) (Option.isSome_iff_exists.mpr ⟨_, h⟩))

-- Reads can also use the reverse direction.
example {C d s t a r} (hs : WfTree s) (ht : WfTree t)
    (he : TreeEqual C d s t) (ha : TreeUnique a t)
    (hnd : ProtectedParentsNotDisabled C s) (hmi : ParentsMoreInit s)
    (h : (memoryAccessNonchildrenOnly .read C a r t).isSome) :
    (memoryAccessNonchildrenOnly .read C a r s).isSome :=
  tree_equal_allows_more_access_nonchildren_only C ht hs hnd hmi (by intro h; cases h)
    (tree_equal_sym C _ _ he) ha h

#print axioms pseudo_conflicted_allows_more_access
#print axioms pseudo_disabled_allows_more_access
#print axioms frozen_in_practice_rejects_child_write
#print axioms loc_eq_up_to_C_allows_more_access
#print axioms tree_equal_allows_more_access_nonchildren_only
#print axioms trees_equal_allows_more_access
#print axioms transferPublicAccess

end Simuliris.TreeBorrows.Test
