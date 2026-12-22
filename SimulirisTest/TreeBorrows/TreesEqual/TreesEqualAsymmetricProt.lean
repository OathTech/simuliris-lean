module

import Simuliris.TreeBorrows.TreesEqual.TreesEqualAsymmetricProt

namespace Simuliris.TreeBorrows.Test

theorem bothDirections (C : CallIdSet) (tr tr' : Tree Item) (t : Tag) (it : Item)
    (r : Range') (mode : Bool) (hu : ∀ tg, TreeContains tg tr → TreeUnique tg tr)
    (hl : TreeLookup tr t it) (hp : ProtectorIsActive it.iprot C)
    (hpre : TreeEqualAsymmetricReadPreProtected tr r it t mode)
    (ha : memoryAccess .read C t r tr = some tr') :
    TreeEqual C .forwards tr tr' ∧ TreeEqual C .backwards tr tr' :=
  ⟨tree_equal_asymmetric_read_protected C mode hu hl hp hpre ha,
   tree_equal_asymmetric_read_protected C mode hu hl hp hpre ha⟩

#print axioms tree_equal_asymmetric_read_protected
#print axioms disabled_is_disabled
#print axioms tree_equal_asymmetric_write_protected
#print axioms bothDirections

end Simuliris.TreeBorrows.Test
