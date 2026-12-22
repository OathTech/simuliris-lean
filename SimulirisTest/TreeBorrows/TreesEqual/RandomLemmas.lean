module

import Simuliris.TreeBorrows.TreesEqual.RandomLemmas

namespace Simuliris.TreeBorrows.Test

variable {tr tr' : Tree Item} {tg : Tag} {it : Item} {C : CallIdSet}

theorem transferSource {d : Direction} (he : TreeEqual C d tr tr') (hl : TreeLookup tr' tg it) :
    ∃ src, TreeLookup tr tg src ∧ src.iprot = it.iprot ∧
      ∀ off, (itemLookup src off).initialized = (itemLookup it off).initialized := by
  obtain ⟨src, hs, hi⟩ := tree_equal_transfer_lookup_2 C he hl
  exact ⟨src, hs, item_eq_up_to_C_same_iprot C _ _ _ _ _ _ hi, fun off =>
    perm_eq_up_to_C_same_init C _ _ _ _ _ _ _ _ (hi off).2⟩

theorem matchedTagCannotBeStrictAncestor {other : Tag} (hl : TreeLookup tr tg it)
    (hx : TreeContains other tr) (hr : relDec tr tg other = .child .this) :
    ¬StrictParentChildIn tg other tr := by
  have he := rel_this_antisym hl.1 hx hr
  subst other
  exact strict_parent_self_impossible hl.1

example {x y : Item} (h : TreeLookup tr tg x) (h' : TreeLookup tr tg y) : x = y :=
  RandomLemmas.tree_lookup_unique _ _ _ _ h h'

#print axioms every_node_iff_every_lookup
#print axioms tree_equal_transfer_lookup_2
#print axioms mutual_parent_child_both_or_neither
#print axioms child_of_this_is_foreign_for_cousin
#print axioms tree_apply_access_preserves_protector
#print axioms tree_all_protected_initialized_elem_of
#print axioms parents_not_disabled_child_not_active
#print axioms transferSource
#print axioms matchedTagCannotBeStrictAncestor

end Simuliris.TreeBorrows.Test
