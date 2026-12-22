module

import Simuliris.TreeBorrows.TreesEqual.DisabledInPractice

namespace Simuliris.TreeBorrows.Test

variable (C : CallIdSet) (tr : Tree Item) (tg : Tag) (l : Int)

-- The witness may be the node itself.
theorem disabledAtSelf (it : Item) (hl : TreeLookup tr tg it)
    (hd : itemLookup it l = ⟨.lazy, .disabled⟩) : DisabledTagAt C tr tg l := by
  refine ⟨tg, .parent it .this ?_ hl ?_⟩
  · simp [relDec, ParentChildIn]
  · rw [hd]
    exact .pseudo _ _ (.disabled _)

theorem cousinCannotDisableCell (prot : Option Protector) :
    ¬IsDisabled C tr tg l ⟨.lazy, .cell⟩ prot := by
  intro h
  cases h with
  | pseudo _ _ h => cases h with
    | cousinActive _ _ _ _ _ _ _ _ _ hn => exact hn rfl

example (l : Loc) (n : Tag) : DisabledTag C ∅ n tg l ↔ tg < n := by
  simp [DisabledTag]

-- The relation in disabled_in_practice.v quantifies over Z.
example (trs : Trees) (l : Loc) (n : Int) (hn : n < 0) : ¬DisabledTag C trs n tg l := by
  intro hd
  have h := hd.1
  omega

#print axioms disabledAtSelf
#print axioms cousinCannotDisableCell

end Simuliris.TreeBorrows.Test
