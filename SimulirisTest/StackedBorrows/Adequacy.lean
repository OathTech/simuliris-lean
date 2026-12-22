module

import Simuliris.StackedBorrows.Adequacy

namespace Simuliris.StackedBorrows.Test
open BorLang Iris Iris.BI
local stepindex Nat

/-- Instantiating the theorem with this signature uses the source poison clause. -/
theorem refinePoison (n : Int) : CtxRef (.val [.int n]) (.val [.poison]) := by
  apply logRel_adequacy (GFunctors.bundle sborSig)
  intro g
  refine .trans ?_ (logRel_result (.val [.int n]) (.val [.poison]))
  exact .trans (pure_intro trivial) (valueRel_singleton (.int n) .poison).mpr

theorem selfInContext (e : Expr) (hw : ExprWf e) : CtxRef e e := by
  apply logRel_adequacy (GFunctors.bundle sborSig)
  intro g
  exact logRel_refl e hw

#print axioms scRel_obs
#print axioms rrel_obs
#print axioms progRel_adequacy
#print axioms logRel_adequacy
#print axioms refinePoison
#print axioms selfInContext

end Simuliris.StackedBorrows.Test
