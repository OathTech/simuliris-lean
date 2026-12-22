module

import Simuliris.TreeBorrows.TreeAccessLaws

namespace Simuliris.TreeBorrows.Test
open BorLang

-- Read through either visibility policy. The forward lookup transports
-- a frozen permission and preserves the node metadata.
theorem readKeepsFrozen (b : Bool) (C : CallIdSet) (trs trs' : Trees)
    (blk : Block) (z : Int) (n : Nat) (acc tg : Tag) (it : Item)
    (ha : applyWithinTrees (memoryAccessMaybeNonchildrenOnly b .read C acc (z, n))
      blk trs = some trs') (hw : WfTrees trs) (hl : TreesLookup trs blk tg it)
    (hp : (itemLookup it z).perm = .frozen) (hn : 0 < n) :
    ∃ it', TreesLookup trs' blk tg it' ∧ it.iprot = it'.iprot ∧
      (itemLookup it' z).perm = .frozen := by
  obtain ⟨it', hl', _, he, h⟩ :=
    apply_trees_access_lookup_general _ z _ _ _ _ _ _ _ _ _ _ ha hw (by omega) hl
  exact ⟨it', hl', he, apply_access_perm_read_frozen _ _ _ _ _ h hp⟩

-- Even for a zero-length range the reverse direction needs a post-lookup.
example (tr tr' : Tree Item) (tg acc : Tag) (it : Item) (C : CallIdSet) (z : Int)
    (hw : WfTree tr) (hl : TreeLookup tr' tg it)
    (ha : memoryAccess .write C acc (z, 0) tr = some tr') :
    ∃ it', TreeLookup tr tg it' ∧ itemLookup it' z = itemLookup it z := by
  obtain ⟨it', hl', _, _, he⟩ :=
    tree_access_lookup_outside_rev z _ _ _ _ _ _ _ _ _ false ha hw (by omega) hl
  exact ⟨it', hl', he⟩

#print axioms apply_trees_access_lookup_inout
#print axioms apply_trees_access_lookup_general_rev
#print axioms tree_access_lookup_outside_rev
#print axioms readKeepsFrozen
#print axioms rel_dec_concat_foreign
#print axioms priv_loc_access_must_use_same_tag
#print axioms create_then_access_implies_earlier_access_trees
#print axioms local_access_preserves_unchanged

end Simuliris.TreeBorrows.Test
