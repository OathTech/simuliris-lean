module

import Simuliris.StackedBorrows.Wf

namespace Simuliris.StackedBorrows.Test

example (l : Loc) : ¬ ValueWf [.poison, .ptr l .untagged] :=
  fun h => h _ (List.mem_cons_of_mem _ List.mem_cons_self)

example (c : CallId) : ¬ ValueWf [.callId c] :=
  fun h => h _ List.mem_cons_self

theorem caseBranch (head : ExprHead → Prop) (scrutinee a b e : Expr) :
    GenExprWf head (.fork (.case_ scrutinee [a, e, b])) ↔
    GenExprWf head e ∧ GenCtxWf head [.caseR scrutinee [a] [b], .fork] :=
  expr_genCtxWf_fill head e [.caseR scrutinee [a] [b], .fork]

#print axioms expr_genCtxWf_fill
#print axioms expr_genEctxWf_fill
#print axioms caseBranch

end Simuliris.StackedBorrows.Test
