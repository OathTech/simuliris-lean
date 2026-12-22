module

import Simuliris.TreeBorrows.TreesEqual.TreesEqualBase

namespace Simuliris.TreeBorrows.Test

variable (C : CallIdSet)

theorem directionalRead (tr₁ tr₂ : Tree Item) (tg : Tag) (l : Int)
    (p : Option Protector) (hn : ¬ProtectorIsActive p C) :
    PermEqUpToC C tr₂ tr₁ tg l p .backwards ⟨.init, .active⟩ ⟨.init, .frozen⟩ := by
  apply perm_eq_up_to_C_sym C (d := .forwards)
  exact .directional _ _ _ (OneSidedSim.active _ hn)

example : ¬DirectionalSimulation .backwards False .frozen .active := by
  intro h
  change OneSidedSim False .active .frozen at h
  cases h

theorem initializeAndFlip (d : Direction) (s t : Trees) (tag : Tag) (b : Block)
    (off : Int) (sz : Nat) (he : TreesEqual C d s t) (tg : Tag) :
    TreesContain tg (extendTrees tag b off sz t) b ↔
      TreesContain tg (extendTrees tag b off sz s) b :=
  trees_equal_same_tags C _ _ _ _ _ (trees_equal_sym C _ _
    (trees_equal_init_trees C d _ _ tag b off sz he))

theorem matchTreeStep {s s' t : Trees} {b : Block} {fn : Tree Item → Option (Tree Item)}
    (he : TreesEqual C .forwards s t) (ha : applyWithinTrees fn b s = some s')
    (hf : ∀ x x' y, fn x = some x' → TreeEqual C .forwards x y →
       ∃ y', fn y = some y' ∧ TreeEqual C .forwards x' y') :
    ∃ t', applyWithinTrees fn b t = some t' ∧ TreesEqual C .backwards t' s' := by
  obtain ⟨t', ht, he'⟩ := apply_within_trees_equal C _ _ _ _ _ _
    (fun x x' y hx he _ _ _ => hf x x' y hx he) ha he
  exact ⟨t', ht, trees_equal_sym C _ _ he'⟩

#print axioms tree_equal_reflexive
#print axioms trees_equal_same_tags
#print axioms perm_eq_up_to_C_sym
#print axioms trees_equal_sym
#print axioms apply_within_trees_equal
#print axioms apply_within_trees_lift
#print axioms perm_eq_up_to_C_same_init
#print axioms directionalRead
#print axioms initializeAndFlip
#print axioms matchTreeStep

end Simuliris.TreeBorrows.Test
