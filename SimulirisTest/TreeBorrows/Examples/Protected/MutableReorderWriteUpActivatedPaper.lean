module

import Simuliris.TreeBorrows.Examples.Protected.MutableReorderWriteUpActivatedPaper

namespace Simuliris.TreeBorrows.Examples.Test
open BorLang

def withClosures (vf vg : Value) : Ctx :=
  [.letR tbBinder(g_closure_arg) (.val vg), .letR tbBinder(f_closure_arg) (.val vf)]

theorem paperWithClosures (vf vg : Value) (hf : ValueWf vf) (hg : ValueWf vg)
    (p : Prog) (name : Ident)
    (hp : GMap.Forall (fun _ fn => ExprWf fn.2 ∧ freeVars fn.2 ⊆ {fn.1}) p) :
    ProgRef (p.insert name (Ident.ofString "i", fillCtx (withClosures vf vg) protMutableReorderWriteUpActivatedPaperOpt))
      (p.insert name (Ident.ofString "i", fillCtx (withClosures vf vg) protMutableReorderWriteUpActivatedPaperUnopt)) := by
  apply protMutableReorderWriteUpActivatedPaper_ctx _ name _ p hp
  · have hval (v : Value) (hv : ValueWf v) : GenExprWf TreeBorrowsWf (.val v) := by
      rw [GenExprWf.eq_def]
      exact ⟨hv, trivial⟩
    simp [CtxWf, withClosures, GenCtxWf, GenCtxiWf, ctxiSplitHead, hval vf hf, hval vg hg,
      TreeBorrowsWf]
  · intro x hx
    simp [withClosures, fillCtx, flip, fillCtxItem, protMutableReorderWriteUpActivatedPaperOpt, protMutableReorderWriteUpActivatedPaperUnopt, newPlace,
      retagPlace, freeVars, freeVars.binderToCtx,
      Iris.Std.LawfulSet.mem_union, Iris.Std.LawfulSet.mem_diff] at hx ⊢
    grind only

#print axioms protMutableReorderWriteUpActivatedPaper
#print axioms protMutableReorderWriteUpActivatedPaper_ctx
#print axioms paperWithClosures

end Simuliris.TreeBorrows.Examples.Test
