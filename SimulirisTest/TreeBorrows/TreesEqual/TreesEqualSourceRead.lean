module

import Simuliris.TreeBorrows.TreesEqual.TreesEqualSourceRead

namespace Simuliris.TreeBorrows.Test

-- The new source must go on the left of forward transitivity.
theorem newBeforeOld (C : CallIdSet) (tr tr' : Tree Item) (t : Tag) (it : Item)
    (r : Range') (hu : ∀ tg, TreeContains tg tr → TreeUnique tg tr)
    (hl : TreeLookup tr t it) (hpre : TreeEqualAsymmetricReadPreSource tr r it t)
    (ha : memoryAccess .read C t r tr = some tr') : TreeEqual C .forwards tr' tr :=
  tree_equal_sym C _ _ (tree_equal_asymmetric_read_source C hu hl hpre ha)

#print axioms tree_equal_asymmetric_read_source
#print axioms newBeforeOld

end Simuliris.TreeBorrows.Test
