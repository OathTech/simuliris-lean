module

import Simuliris.SimuLang.NaInv.Adequacy

namespace Simuliris.SimuLang.NaInv.Test
open SimpLang Iris

-- Independent of the ghost name selected when the initial thread is allocated.
private theorem readOpen (x : Ident) :
    CtxRef (.load .na1 (.var x)) (.load .na1 (.var x)) := by
  apply logRel_adequacy (GFunctors.bundle naSig)
  intro g
  apply logRel_refl
  simp [ExprWf, GenExprWf, exprSplitHead, SimulangWf]

#print axioms progRel_adequacy
#print axioms logRel_adequacy
#print axioms readOpen

end Simuliris.SimuLang.NaInv.Test
