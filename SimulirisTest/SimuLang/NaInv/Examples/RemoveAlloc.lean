module

import Simuliris.SimuLang.NaInv.Examples.RemoveAlloc

namespace Simuliris.SimuLang.NaInv.Examples.Test
open SimpLang RemoveAlloc Iris Iris.BI Iris.Std

variable {GF : BundledGFunctors} [NaGS GF]
local stepindex Nat
local bi (IProp GF)

-- The last expression can store through n, even though it cannot
-- access the freshly allocated slot.
example :
    ⊢ log_rel (remove_alloc_opt sl(#()) sl(!n) sl(n <- #5))
      (remove_alloc sl(#()) sl(!n) sl(n <- #5)) := by
  apply remove_alloc_sim
  · intro k hk
    simp [freeVars] at hk
  · intro k hk
    apply LawfulSet.mem_ofList.mp
    exact List.mem_singleton.mpr (LawfulSet.mem_singleton.mp hk)
  · intro k hk
    apply LawfulSet.mem_ofList.mp
    apply List.mem_singleton.mpr
    simpa only [freeVars, LawfulSet.mem_union, LawfulSet.mem_empty, LawfulSet.mem_singleton,
      _root_.or_false] using hk
  all_goals simp [ExprWf, GenExprWf, SimulangWf, exprSplitHead, ValWf]

#print axioms remove_alloc_sim
end Simuliris.SimuLang.NaInv.Examples.Test
