module

import Simuliris.SimuLang.NaInv.Refl

namespace Simuliris.SimuLang.NaInv.Test
open SimpLang Iris Iris.BI
local stepindex Nat
local bi (IProp GF)
variable {GF : BundledGFunctors} [NaGS GF]

private theorem forkRefl (e : Expr) (h : ExprWf e) :
    ⊢ log_rel (.fork e) (.fork e) := by
  apply logRel_refl
  rw [ExprWf, GenExprWf]
  exact ⟨trivial, h⟩

#print axioms na_logRel_structural
#print axioms logRel_refl
#print axioms logRel_ctx
#print axioms logRel_func
#print axioms forkRefl

end Simuliris.SimuLang.NaInv.Test
