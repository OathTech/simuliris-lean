module

import Simuliris.SimuLang.SimpleInv.Examples.While

namespace Simuliris.SimuLang.SimpleInv.Examples.Test
open SimpLang While Iris Iris.BI
variable {GF : BundledGFunctors} [SimpleGS GF]
local stepindex Nat
local bi (IProp GF)

example : loop_test (.bool true) =
    sl(let: n := ref #true in while: #0 < !n do n <- !n - #1 od) := rfl

example (π : ThreadId) :
    ⊢ sim (Λ := simpLang) val_rel π (mul_loop sl(#7) sl(#8)) sl(#7 * #8) :=
  mul_sim 7 8 π

example (π : ThreadId) :
    ⊢ sim (Λ := simpLang) val_rel π sl(#56) (mul_loop sl(#7) sl(#8)) :=
  mul_sim' 7 8 π

#print axioms loop
#print axioms loop_lem
#print axioms mul_sim
#print axioms loop_lem'
#print axioms mul_sim'
#print axioms loop_rec
#print axioms loop_rec'
end Simuliris.SimuLang.SimpleInv.Examples.Test
