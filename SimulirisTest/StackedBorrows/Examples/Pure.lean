module

import Simuliris.StackedBorrows.Examples.Pure

namespace Simuliris.StackedBorrows.Examples.Test
open BorLang Iris Iris.BI
local stepindex Nat

local bi (IProp GF)

example {GF : BundledGFunctors} (x y : Result) :
    valRel x y ⊣⊢ ⌜x = y⌝ := .rfl

example {GF : BundledGFunctors} [SBorGS GF] :
    ⊢ sim (Λ := borLang) valRel 3 sb(let: x := #[.int 5] + #[.int 5] in x) sb(#[.int 10]) :=
  test1 3

#print axioms test1

end Simuliris.StackedBorrows.Examples.Test
