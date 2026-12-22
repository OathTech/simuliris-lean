module

import Simuliris.TreeBorrows.Examples.Protected.MutableReorderReadDown

namespace Simuliris.TreeBorrows.Examples.Test
open BorLang

theorem protMutableReorderReadDown_function (p : Prog) (name : Ident)
    (hp : GMap.Forall (fun _ fn => ExprWf fn.2 ∧ freeVars fn.2 ⊆ {fn.1}) p) :
    ProgRef (p.insert name (Ident.ofString "i", protMutableReorderReadDownOpt))
      (p.insert name (Ident.ofString "i", protMutableReorderReadDownUnopt)) := by
  apply protMutableReorderReadDown_ctx [] name _ p hp
  · exact fun _ h => False.elim (List.not_mem_nil h)
  · intro x hx
    change x ∈ freeVars protMutableReorderReadDownOpt ∪ freeVars protMutableReorderReadDownUnopt at hx
    simp [protMutableReorderReadDownOpt, protMutableReorderReadDownUnopt, newPlace, retagPlace, freeVars, freeVars.binderToCtx,
      Iris.Std.LawfulSet.mem_union, Iris.Std.LawfulSet.mem_diff] at hx ⊢
    grind only

#print axioms protMutableReorderReadDown
#print axioms protMutableReorderReadDown_ctx
#print axioms protMutableReorderReadDown_function

end Simuliris.TreeBorrows.Examples.Test
