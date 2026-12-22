module

import Simuliris.TreeBorrows.BorLemmas

namespace Simuliris.TreeBorrows.Test

theorem lookupAfterReborrow {tr tr' : Tree Item} {p t : Tag} {pk : PointerKind} {im : InteriorMut}
    {rk : RetagKind} {cid : CallId} {C : CallIdSet} (hu : TreeUnique p tr) (hf : ¬TreeContains t tr)
    (h : createChild C p t pk im rk cid tr = some tr') :
    ∃ it, TreeLookup tr' t it ∧ ImmediateParentChildIn p t tr' ∧
      ∀ other, TreeLookup tr' t other → it = other := by
  obtain ⟨it, hi, rfl⟩ := create_child_isSome _ _ _ _ _ _ _ _ _ h
  have ht : it.itag = t := new_item_has_tag _ _ _ _ _ _ hi
  subst t
  have hn : ¬IsTag p it := fun he => hf ((show it.itag = p from he).symm ▸ unique_exists hu)
  have hu' := inserted_unique p it.itag it tr rfl hf hu
  obtain ⟨new, hnew⟩ := unique_implies_lookup hu'
  exact ⟨new, hnew, insert_produces_ImmediateParentChild p it tr hn,
    fun other ho => tree_lookup_unique _ _ new other hnew ho⟩

theorem commonChildExcludesCousins {tr : Tree Item} {a b t : Tag}
    (ha : TreeUnique a tr) (hb : TreeUnique b tr) (ht : TreeUnique t tr)
    (h : ParentChildIn a t tr) (h' : ParentChildIn b t tr) :
    relDec tr a b ≠ .foreign .cousin :=
  fun hr => cousins_have_disjoint_children a b ht ha hb hr h h'

theorem childPropertyAtLookup {tr : Tree Item} {p t : Tag} {parent child : Item}
    (hu : ∀ k, TreeContains k tr → TreeUnique k tr) (hp : TreeLookup tr p parent)
    (hc : TreeLookup tr t child) (hr : ParentChildIn p t tr) (P : Item → Item → Prop)
    (he : EveryChild p P tr) : P parent child := by
  have ha := (every_child_ParentChildIn p P tr hu (hu p hp.1)).mp he parent hp.2 t (hu t hc.1) hr
  rw [everyNode_eqv_universal] at ha
  exact ha child (tree_lookup_to_exists_node _ _ _ hc) (tree_lookup_correct_tag hc)

#print axioms unique_lookup
#print axioms ImmediateParentChild_of_insert_is_parent
#print axioms join_map_eqv_imm_rel
#print axioms StrictParentChild_transitive
#print axioms insert_produces_minimal_ParentChild
#print axioms inserted_not_strict_parent
#print axioms create_child_determined
#print axioms create_child_preserves_count
#print axioms unique_only_one_subtree
#print axioms cousins_find_common_ancestor
#print axioms cousins_have_disjoint_children
#print axioms tree_count_tg_decompose
#print axioms immediate_sandwich
#print axioms immediate_not_transitive_strong_2
#print axioms every_child_ParentChildIn
#print axioms find_highest_parent_with_property
#print axioms tree_lookup_unique
#print axioms create_child_same_rel_dec
#print axioms lookupAfterReborrow
#print axioms commonChildExcludesCousins
#print axioms childPropertyAtLookup

end Simuliris.TreeBorrows.Test
