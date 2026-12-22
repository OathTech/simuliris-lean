module

import Simuliris.SimuLang.NaInv.Examples.ProgramTransformationsInWeakMemoryModels

namespace Simuliris.SimuLang.NaInv.Examples.Test
open SimpLang ProgramTransformationsInWeakMemoryModels Iris Iris.BI

variable {GF : BundledGFunctors} [NaGS GF]
local stepindex Nat
local bi (IProp GF)

-- Overlap is permitted for two reads, in either order of SC and NA.
example (x : Ident) :
    ⊢ log_rel (R_RR_t .sc .na1 x x) (R_RR_s .sc .na1 x x) :=
  R_RR_sim _ _ x x (by decide) (by decide) (.inr rfl)

example (x : Ident) :
    ⊢ log_rel (R_RR_t .na1 .sc x x) (R_RR_s .na1 .sc x x) :=
  R_RR_sim _ _ x x (by decide) (by decide) (.inl rfl)

example (x y : Ident) (h : x ≠ y) :
    ⊢ log_rel (R_WR_t .sc .na1 x y) (R_WR_s .sc .na1 x y) :=
  R_WR_sim _ _ x y h (by decide) (by decide) (.inr rfl)

#print axioms E_RaR_sim
#print axioms E_RaW_sim
#print axioms E_WaR_sim
#print axioms E_WbW_sim
#print axioms E_IR_sim
#print axioms R_RR_sim
#print axioms R_WW_sim
#print axioms R_WR_sim
#print axioms R_RW_sim

end Simuliris.SimuLang.NaInv.Examples.Test
