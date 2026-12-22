module

import Simuliris.TreeBorrows.TreeLemmas

namespace Simuliris.TreeBorrows.Test

example (f : Nat → Bool) (g : Bool → String) (t : Tree Nat) :
    mapNodes g (mapNodes f t) = mapNodes (g ∘ f) t :=
  @mapNodes_compose Nat Bool String f g t

theorem stepSuccess (o : Option Nat) (f g : Nat → Option Nat) (v : Nat)
    (h : some v = (o.bind f).bind g) :
    ∃ x y, o = some x ∧ f x = some y ∧ g y = some v := by
  option step in h as y : h₁
  option step in h₁ as x : h₂
  exact ⟨x, y, h₂, h₁, h⟩

example (o : Option Nat) (f g : Nat → Option Nat) (h : ((o.bind f).bind g).isSome) :
    o.isSome := by
  option step in h as ? : h₁
  option step in h₁ as ? : ?
  exact Option.isSome_iff_exists.mpr ⟨_, by assumption⟩

example (o : Option Nat) (f : Nat → Option Nat) (v : Nat) (h : o.bind f = some v) :
    ∃ x, f x = some v := by
  option step in h as x : ?
  exact ⟨x, h⟩

theorem onlyFreshAfterMatch (tr : Tree Nat) (n : Nat) (hn : EveryNode (fun k => n ≠ k) tr)
    (h : ExistsNode (Eq n) (insertChildAt tr n (· = 0))) : ExistsNode (· = 0) tr :=
  exists_insert_requires_parent n (· = 0) (Eq n) tr hn h

theorem oneChildList (tr : Tree Nat) (h : countNodes (· == 7) tr = 1) :
    (foldImmediateChildrenAt (· == 7) [] List.cons tr).length = 1 := by
  rw [foldImmediateChildrenAt_count, h]

#print axioms stepSuccess
#print axioms join_joinNodes
#print axioms joinNodes_delay
#print axioms join_success_condition
#print axioms join_fail_condition
#print axioms everySubtree_eqv_universal
#print axioms existsNode_eqv_existential
#print axioms insert_false_infer_exists
#print axioms existsSibling_insert
#print axioms everySubtree_transitive
#print axioms existsNode_transitive
#print axioms join_project_exists
#print axioms join_project_every
#print axioms join_map_preserves_exists_sibling
#print axioms foldImmediateChildrenAt_count
#print axioms onlyFreshAfterMatch
#print axioms oneChildList

end Simuliris.TreeBorrows.Test
