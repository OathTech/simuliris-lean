module

import Simuliris.StackedBorrows.Examples.Opt2

namespace Simuliris.StackedBorrows.Examples.Test
open BorLang Iris Iris.BI
local stepindex Nat

theorem protectedSharedRead : CtxRef ex2Opt ex2Unopt := by
  apply logRel_adequacy (GFunctors.bundle sborSig)
  intro g
  exact sim_opt2

example : ex2Unopt ≠ ex2Unopt' := by decide
example : ex2Opt ≠ ex2Opt' := by decide

#print axioms sim_opt2
#print axioms sim_opt2'
#print axioms sim_opt2'_ctx
#print axioms protectedSharedRead

end Simuliris.StackedBorrows.Examples.Test
