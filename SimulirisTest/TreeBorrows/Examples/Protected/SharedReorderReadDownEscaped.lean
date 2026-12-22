module

import Simuliris.TreeBorrows.Examples.Protected.SharedReorderReadDownEscaped

namespace Simuliris.TreeBorrows.Examples.Test
open BorLang

theorem protSharedReorderReadDownEscaped_function (p : Prog) (name : Ident)
    (hp : GMap.Forall (fun _ fn => ExprWf fn.2 ∧ freeVars fn.2 ⊆ {fn.1}) p) :
    ProgRef (p.insert name (Ident.ofString "i", protSharedReorderReadDownEscapedOpt))
      (p.insert name (Ident.ofString "i", protSharedReorderReadDownEscapedUnopt)) := by
  apply protSharedReorderReadDownEscaped_ctx [] name _ p hp
  · exact fun _ h => False.elim (List.not_mem_nil h)
  · intro x hx
    change x ∈ freeVars protSharedReorderReadDownEscapedOpt ∪ freeVars protSharedReorderReadDownEscapedUnopt at hx
    simp [protSharedReorderReadDownEscapedOpt, protSharedReorderReadDownEscapedUnopt, newPlace, retagPlace, freeVars, freeVars.binderToCtx,
      Iris.Std.LawfulSet.mem_union, Iris.Std.LawfulSet.mem_diff] at hx ⊢
    grind only

#print axioms protSharedReorderReadDownEscaped
#print axioms protSharedReorderReadDownEscaped_ctx
#print axioms protSharedReorderReadDownEscaped_function

end Simuliris.TreeBorrows.Examples.Test
