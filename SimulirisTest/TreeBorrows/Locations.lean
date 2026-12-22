module

import Simuliris.TreeBorrows.Locations

namespace Simuliris.TreeBorrows.Test

example (b : Block) (i : Loc') (n : Nat) : (b, i, n) = ((b, (i, n)) : Range) := rfl

example (l : Loc) : l +ₗ (-2) +ₗ 2 = l := by
  rw [shiftLoc_assoc, show (-2 : Int) + 2 = 0 from rfl, shiftLoc_zero]

example (l : Loc) (i j : Nat) (h : l +ₗ i = l +ₗ j) : i = j :=
  Int.ofNat_inj.mp (shiftLoc_inj l h)

-- The product instance at the pin chooses a fresh offset in the default block.
example : Stdpp.Infinite.fresh [(.xH, 0)] = ((.xH, 1) : Loc) := rfl
example : Stdpp.Infinite.fresh [(.xO .xH, 7), (.xH, -1)] =
    ((.xH, 8) : Loc) := rfl

example : Std.TransOrd Loc := inferInstance
example : Std.LawfulEqOrd Loc := inferInstance

#print axioms locCountable
#print axioms locInfinite
#print axioms shiftLoc_assoc_nat
#print axioms shiftLoc_inj

end Simuliris.TreeBorrows.Test
