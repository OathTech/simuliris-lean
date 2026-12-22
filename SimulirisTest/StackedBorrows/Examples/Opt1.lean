module

import Simuliris.StackedBorrows.Examples.Opt1

namespace Simuliris.StackedBorrows.Examples.Test
open BorLang Iris Iris.BI
local stepindex Nat

theorem forwardConstant : CtxRef ex1Opt ex1Unopt := by
  apply logRel_adequacy (GFunctors.bundle sborSig)
  intro g
  exact sim_opt1

example : ex1Opt ≠ ex1Opt' := by decide

#print axioms sim_opt1
#print axioms sim_opt1'
#print axioms sim_opt1'_ctx
#print axioms forwardConstant

end Simuliris.StackedBorrows.Examples.Test
