module

import Simuliris.TreeBorrows.Examples.Unprotected.SharedDeleteReadEscaped

namespace Simuliris.TreeBorrows.Examples.Test
open BorLang

theorem withEscapingPointer (env : Value) (hw : ValueWf env)
    (p : Prog) (name : Ident)
    (hp : GMap.Forall (fun _ fn => ExprWf fn.2 ∧ freeVars fn.2 ⊆ {fn.1}) p) :
    let callCtx : Ctx := [.letR tbBinder(f_closure_env) (.val env)]
    ProgRef (p.insert name (Ident.ofString "i", fillCtx callCtx unprotSharedDeleteReadEscapedOpt))
      (p.insert name (Ident.ofString "i", fillCtx callCtx unprotSharedDeleteReadEscapedUnopt)) := by
  intro callCtx
  apply unprotSharedDeleteReadEscaped_ctx _ name _ p hp
  · have he : GenExprWf TreeBorrowsWf (.val env) := by
      rw [GenExprWf.eq_def]
      exact ⟨hw, trivial⟩
    simp [CtxWf, callCtx, GenCtxWf, GenCtxiWf, ctxiSplitHead, he, TreeBorrowsWf]
  · intro x hx
    simp [callCtx, fillCtx, flip, fillCtxItem, unprotSharedDeleteReadEscapedOpt, unprotSharedDeleteReadEscapedUnopt,
      newPlace, retagPlace, freeVars, freeVars.binderToCtx, Iris.Std.LawfulSet.mem_union,
      Iris.Std.LawfulSet.mem_diff] at hx ⊢
    grind only

#print axioms unprotSharedDeleteReadEscaped
#print axioms unprotSharedDeleteReadEscaped_ctx
#print axioms withEscapingPointer

end Simuliris.TreeBorrows.Examples.Test
