module

import Simuliris.SimuLang.SimpleInv.Examples.ReorderMalloc

namespace Simuliris.SimuLang.SimpleInv.Examples.Test
open SimpLang ReorderMalloc Iris.Std

private def initArgs : Ctx :=
  [.letR (.named (Ident.ofString "v2")) sl(#9), .letR (.named (Ident.ofString "v1")) sl(#7)]

-- The caller supplies both initial values. Only the continuation remains free.
theorem reorderInCaller (f : Ident) (p : SimpLang.Prog)
    (hp : GMap.Forall (fun _ fn => ExprWf fn.2 ∧ freeVars fn.2 ⊆ {fn.1}) p) :
    ProgRef (p.insert f (Ident.ofString "cont", fillCtx initArgs alloc2_and_cont))
      (p.insert f (Ident.ofString "cont", fillCtx initArgs alloc2_and_cont')) := by
  apply alloc2_reorder_ctx initArgs f _ p hp
  · simp [CtxWf, initArgs, ctxiSplitHead, GenCtxWf, GenCtxiWf, SimulangWf, GenExprWf,
      exprSplitHead, ValWf]
  · intro k hk
    simp only [initArgs, fillCtx, flip, List.foldl, fillCtxItem, alloc2_and_cont,
      alloc2_and_cont', freeVars, freeVars.binderToCtx, LawfulSet.mem_empty,
      LawfulSet.mem_union, LawfulSet.mem_diff, LawfulSet.mem_singleton] at hk ⊢
    grind

#print axioms alloc2_reorder
#print axioms alloc2_reorder_ctx
#print axioms reorderInCaller
end Simuliris.SimuLang.SimpleInv.Examples.Test
