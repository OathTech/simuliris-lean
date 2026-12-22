module

import Simuliris.TreeBorrows.TreesEqual.TreesEqualTransitivity

namespace Simuliris.TreeBorrows.Test
open BorLang

example : PseudoDisabled ∅ .empty 0 0 .disabled none := by decide
example : ¬IsDisabled ∅ .empty 0 0 ⟨.lazy, .frozen⟩ none := by decide
example : IsDisabled ∅ .empty 0 0 ⟨.init, .disabled⟩ none := by decide

-- A protected, initialized active sibling is the disabling witness.
private def siblings : Tree Item :=
  .branch (initialItem 0 0 1)
    (.branch { initialItem 1 0 1 with iprot := some ⟨.strong, 0⟩ } .empty .empty) .empty

example : PseudoDisabled {0} siblings 0 0 .frozen none := by decide
example : ¬PseudoDisabled ∅ siblings 0 0 .frozen none := by decide
example : ¬PseudoDisabled {0} siblings 0 0 .cell none := by decide

-- steps_prot.v:62–70. Compose an asymmetric read on the target
-- with the relation before the step.
theorem composeTargetAccess {s t : State} {t' : Trees} {b : Block}
    {f : Tree Item → Option (Tree Item)} (hs : StateWf s) (ht : StateWf t)
    (hc : s.scs = t.scs) (he : TreesEqual s.scs .forwards s.strs t.strs)
    (ha : applyWithinTrees f b t.strs = some t')
    (hl : ∀ tr tr', t.strs[b]? = some tr → t'[b]? = some tr' → f tr = some tr' →
      TreeEqual t.scs .forwards tr tr') :
    TreesEqual s.scs .forwards s.strs t' :=
  trees_equal_trans _ _ _ _ (by rw [hc]; exact ht.treeNotDisabled)
    hs.treeUnq ht.treeUnq hs.treeMoreActive ht.treeMoreActive hs.treeNoActiveCousins
    (by rw [hc]; exact ht.treeNoActiveCousins) he
    (by rw [hc]; exact apply_within_trees_lift _ _ _ _ _ _ ht.treeUnq ha hl)

#print axioms pseudoDisabledDec
#print axioms isDisabledDec
#print axioms trees_equal_decide_disabled_in_practice
#print axioms trees_equal_transfer_disabled_in_practice_twice
#print axioms trees_equal_transfer_frozen_in_practice_many
#print axioms perm_eq_up_to_C_trans
#print axioms trees_equal_trans
#print axioms composeTargetAccess

end Simuliris.TreeBorrows.Test
