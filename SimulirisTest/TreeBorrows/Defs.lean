module

import Simuliris.TreeBorrows.Defs

namespace Simuliris.TreeBorrows.Test
open BorLang

theorem negativeBoundExcludesPointers (l : Loc) (tg : Tag) : ¬WfScalar (-1) (.ptr l tg) := by
  intro h
  have ht := h tg l rfl
  omega

theorem protectedExcludesReservedIM (it : Item) (p : Protector) (nt nc : Nat) (z : Int)
    (hw : ItemWf it nt nc) (hp : it.iprot = some p) : (itemLookup it z).perm ≠ .reservedIM :=
  hw.permsReservedIMProtected (by rw [hp]; rfl) z

theorem rootWithNoSibling (σ : State) (h : StateWf σ) (blk : Block) (it : Item)
    (s c : Tree Item) (hf : σ.strs[blk]? = some (.branch it s c)) :
    RootInvariant blk it σ.shp ∧ s = Tree.empty := h.rootsActive _ _ hf

example : (TagKind.unq .res) ≠ .unq .act := by decide

example (s : State) (f : Trees → Trees) : (stateUpdTrees f s).scs = s.scs := rfl

#print axioms negativeBoundExcludesPointers
#print axioms protectedExcludesReservedIM
#print axioms rootWithNoSibling
#print axioms NoActiveCousins
#print axioms StateWf
#print axioms initState

end Simuliris.TreeBorrows.Test
