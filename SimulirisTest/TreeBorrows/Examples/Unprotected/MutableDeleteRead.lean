module

import Simuliris.TreeBorrows.Examples.Unprotected.MutableDeleteRead

namespace Simuliris.TreeBorrows.Examples.Test
open BorLang

theorem unprotMutableDeleteRead_function (p : Prog) (name : Ident)
    (hp : GMap.Forall (fun _ fn => ExprWf fn.2 ∧ freeVars fn.2 ⊆ {fn.1}) p) :
    ProgRef (p.insert name (Ident.ofString "i", unprotMutableDeleteReadOpt))
      (p.insert name (Ident.ofString "i", unprotMutableDeleteReadUnopt)) := by
  apply unprotMutableDeleteRead_ctx [] name _ p hp
  · exact fun _ h => False.elim (List.not_mem_nil h)
  · intro x hx
    change x ∈ freeVars unprotMutableDeleteReadOpt ∪ freeVars unprotMutableDeleteReadUnopt at hx
    simp [unprotMutableDeleteReadOpt, unprotMutableDeleteReadUnopt, newPlace, retagPlace, freeVars, freeVars.binderToCtx,
      Iris.Std.LawfulSet.mem_union, Iris.Std.LawfulSet.mem_diff] at hx ⊢
    grind only

#print axioms unprotMutableDeleteRead
#print axioms unprotMutableDeleteRead_ctx
#print axioms unprotMutableDeleteRead_function

end Simuliris.TreeBorrows.Examples.Test
