module

import Simuliris.SimuLang.NaInv.Examples.DataRaces

namespace Simuliris.SimuLang.NaInv.Examples.Test
open SimpLang DataRaces Iris.Std

-- The guard reads both of the variables permitted by the theorem.
example : CtxRef (hoist_load_unknown_t sl(!i < !n)) (hoist_load_unknown_s sl(!i < !n)) := by
  apply hoist_load_unknown_ctx
  · intro k hk
    simp only [freeVars, LawfulSet.mem_union, LawfulSet.mem_singleton] at hk
    apply LawfulSet.mem_ofList.mp
    rcases hk with rfl | rfl <;> simp
  · simp [GenExprWf, ReadonlyWf, exprSplitHead]

example : ¬ GenExprWf ReadonlyWf sl(i <- #1) := by
  simp [GenExprWf, ReadonlyWf, exprSplitHead]

#print axioms remove_load_sim
#print axioms hoist_load_both_sim
#print axioms hoist_load_sim
#print axioms hoist_load_unknown_sim
#print axioms hoist_load_ctx
#print axioms hoist_load_both_ctx
#print axioms hoist_load_unknown_ctx

end Simuliris.SimuLang.NaInv.Examples.Test
