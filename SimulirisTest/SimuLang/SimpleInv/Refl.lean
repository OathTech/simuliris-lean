module

import Simuliris.SimuLang.SimpleInv.Refl

namespace Simuliris.SimuLang.SimpleInv.Test
open SimpLang Iris Iris.BI
variable {GF : BundledGFunctors} [SimpleGS GF]
local stepindex Nat
local bi (IProp GF)

private theorem callAfterFork (f : Ident) :
    ⊢ log_rel (.fork (.call sl(f#f) sl(#()))) (.fork (.call sl(f#f) sl(#()))) := by
  apply logRel_refl
  simp [ExprWf, GenExprWf, exprSplitHead, SimulangWf, ValWf]

example (l : Loc) : ¬ ExprWf (.load .na2 sl(#l)) := by
  intro h
  exact h.1 rfl

#print axioms simple_logRel_structural
#print axioms logRel_refl
#print axioms logRel_ctx
#print axioms logRel_func
#print axioms callAfterFork

end Simuliris.SimuLang.SimpleInv.Test
