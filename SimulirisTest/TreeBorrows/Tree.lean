module

import Simuliris.TreeBorrows.Tree

namespace Simuliris.TreeBorrows.Test

-- Node 0 has children 1 and 2. Node 3 is under 1. Node 4 is a sibling of 0.
def family : TBranch Nat :=
  ((0, .branch 4 .empty .empty), .branch 1 (.branch 2 .empty .empty) (.branch 3 .empty .empty))

example : ExistsStrictChild (· = 3) family := by decide
example : ¬ ExistsImmediateChild (· = 3) family := by decide
example : ExistsImmediateChild (· = 2) family := by decide
example : ¬ ExistsStrictChild (· = 4) family := by decide
example : EveryNode (· < 5) (ofBranch family) := by decide
example : ExistsSubtree (fun br => root br = 2) (ofBranch family) := by decide

theorem immediateOrder :
    foldImmediateChildrenAt (fun _ => true) [] List.cons (ofBranch family) =
      [[1, 2], [], [3], [], []] := rfl

theorem insertEveryMatch :
    countNodes (· == 9) (insertChildAt (ofBranch family) 9 (· ≤ 2)) = 3 := rfl

example : joinNodes (mapNodes (fun n => if n = 3 then none else some n) (ofBranch family)) = none := rfl

#print axioms option_bind_inv
#print axioms existsStrictChildDec
#print axioms everySubtreeDec
#print axioms immediateOrder
#print axioms insertEveryMatch

end Simuliris.TreeBorrows.Test
