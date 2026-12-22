module

import Simuliris.SimuLang.SimpleInv.Examples.Paper

namespace Simuliris.SimuLang.SimpleInv.Examples.Test
open SimpLang Paper Iris.Std

-- Keep the first occurrence unchanged. The program context selects the
-- second occurrence under a fork, beyond the evaluation-context grammar.
theorem secondUnderFork (f x : Ident) (p : SimpLang.Prog)
    (hp : GMap.Forall (fun _ fn => ExprWf fn.2 ∧ freeVars fn.2 ⊆ {fn.1}) p) :
    ProgRef (p.insert f (x, .fork (.pair ex_2_1_unopt ex_2_1_opt)))
      (p.insert f (x, .fork (.pair ex_2_1_unopt ex_2_1_unopt))) := by
  let C : Ctx := [.pairR ex_2_1_unopt, .fork]
  have hw : ExprWf (.fork (.pair ex_2_1_unopt ex_2_1_unopt)) := by
    simp [ExprWf, ex_2_1_unopt, GenExprWf, exprSplitHead, SimulangWf, ValWf]
  have hc := ((expr_genCtxWf_fill SimulangWf ex_2_1_unopt C).mp hw).2
  refine ex_2_1_ctx C f x p hp hc ?_
  have ht : freeVars (Expr.fork (.pair ex_2_1_unopt ex_2_1_opt)) = ∅ := by
    unfold ex_2_1_unopt ex_2_1_opt
    solve_is_closed
  have hs : freeVars (Expr.fork (.pair ex_2_1_unopt ex_2_1_unopt)) = ∅ := by
    unfold ex_2_1_unopt
    solve_is_closed
  change freeVars (Expr.fork (.pair ex_2_1_unopt ex_2_1_opt)) ∪
    freeVars (Expr.fork (.pair ex_2_1_unopt ex_2_1_unopt)) ⊆ {x}
  rw [ht, hs, LawfulSet.union_empty_left]
  exact LawfulSet.empty_subset

#print axioms ex_2_1
#print axioms ex_2_1_log
#print axioms ex_2_1_ctx
#print axioms ex_2_2_1
#print axioms ex_2_2_1_log
#print axioms ex_2_2_1_ctx
#print axioms ex_2_2_2
#print axioms ex_2_2_2_log
#print axioms ex_2_2_2_ctx
#print axioms ex_2_3
#print axioms ex_2_3_log
#print axioms ex_2_3_ctx
#print axioms ex_2_4
#print axioms ex_2_4_log
#print axioms ex_2_4_ctx
#print axioms secondUnderFork

end Simuliris.SimuLang.SimpleInv.Examples.Test
