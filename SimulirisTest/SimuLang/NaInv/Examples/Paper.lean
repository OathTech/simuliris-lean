module

public import Simuliris.SimuLang.NaInv.Examples.Paper
public import Simuliris.SimuLang.SimpleInv.Examples.Paper

namespace Simuliris.SimuLang.NaInv.Examples.Test
open SimpLang Paper Iris.Std
open Simuliris.SimuLang.SimpleInv.Examples.Paper

-- First optimize the intervening expression, then use its read-only
-- evidence to eliminate the final load. Both steps use the same table.
public theorem composeLoads (f : Ident) (p : SimpLang.Prog)
    (hp : GMap.Forall (fun _ fn => ExprWf fn.2 ∧ freeVars fn.2 ⊆ {fn.1}) p) :
    ProgRef (p.insert f (Ident.ofString "x", load_na_opt ex_2_1_opt))
      (p.insert f (Ident.ofString "x", load_na_unopt ex_2_1_unopt)) := by
  let C : Ctx := [.letL .anon sl(!x), .letR .anon sl(x <- #42)]
  have hro : GenExprWf ReadonlyWf ex_2_1_opt := by
    simp [GenExprWf, ReadonlyWf, exprSplitHead, ValWf, ex_2_1_opt]
  have hw : ExprWf (load_na_unopt ex_2_1_unopt) := by
    simp [ExprWf, GenExprWf, SimulangWf, exprSplitHead, ValWf, load_na_unopt, ex_2_1_unopt]
  have hc := ((expr_genCtxWf_fill SimulangWf ex_2_1_unopt C).mp hw).2
  refine prog_ref_trans _ (p.insert f (Ident.ofString "x", load_na_unopt ex_2_1_opt)) _
    (load_na_ctx ex_2_1_opt hro [] f _ p hp ?_ ?_) (ex_2_1_ctx C f _ p hp hc ?_)
  · simp [CtxWf, GenCtxWf]
  all_goals
    intro y hy
    simp [C, fillCtx, flip, fillCtxItem, load_na_opt, load_na_unopt, ex_2_1_opt, ex_2_1_unopt,
      freeVars, freeVars.binderToCtx, LawfulSet.mem_union, LawfulSet.mem_diff,
      LawfulSet.mem_empty] at hy ⊢
    exact hy

#print axioms load_na_sc_sim
#print axioms load_na_sc_log
#print axioms load_na_log
#print axioms hoist_load_both_log
#print axioms load_na_sc_ctx
#print axioms load_na_ctx
#print axioms hoist_load_both_ctx
#print axioms composeLoads

end Simuliris.SimuLang.NaInv.Examples.Test
