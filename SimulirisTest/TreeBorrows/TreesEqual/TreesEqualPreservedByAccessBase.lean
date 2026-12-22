module

import Simuliris.TreeBorrows.TreesEqual.TreesEqualPreservedByAccessBase
import Simuliris.TreeBorrows.LogicalState

namespace Simuliris.TreeBorrows.Test
open BorLang Iris Iris.BI
local stepindex Nat
local bi (IProp GF)
variable {GF : BundledGFunctors} [BorStateGS GF]

-- Re-establish the tainted tag interpretation as in steps_read_write_simple.v.
theorem taintAfterAccess {σ : State} {k a r blk ts}
    (hw : StateWf σ) (hc : TreesContain a σ.strs blk)
    (ha : applyWithinTrees (memoryAccess k σ.scs a r) blk σ.strs = some ts) :
    ⊢ tagTaintedInterp σ -∗ tagTaintedInterp {σ with strs := ts} := by
  unfold tagTaintedInterp
  iintro ⟨%M, Hm, Ht⟩
  iexists M
  iframe Hm
  iintro %t %l %hl
  icases Ht $$ %t %l %hl with ⟨Htoken, %hd⟩
  iframe Htoken
  exact pure_intro (disabled_tag_tree_apply_access_irreversible _ (b := false) hd hc hw.treeUnq ha)

#print axioms access_preserves_pseudo_disabled
#print axioms is_disabled_tree_apply_access_child
#print axioms is_disabled_tree_apply_access_irreversible
#print axioms becomes_not_both
#print axioms cell_tree_apply_access_irreversible
#print axioms frozen_tree_apply_access_irreversible
#print axioms parent_has_perm_similarly_disabled_after_access
#print axioms disabled_tag_tree_apply_access_irreversible
#print axioms taintAfterAccess

end Simuliris.TreeBorrows.Test
