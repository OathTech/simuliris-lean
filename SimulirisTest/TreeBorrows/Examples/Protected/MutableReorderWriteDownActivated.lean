module

import Simuliris.TreeBorrows.Examples.Protected.MutableReorderWriteDownActivated

namespace Simuliris.TreeBorrows.Examples.Test
open BorLang

theorem protMutableReorderWriteDownActivated_function (p : Prog) (name : Ident)
    (hp : GMap.Forall (fun _ fn => ExprWf fn.2 ∧ freeVars fn.2 ⊆ {fn.1}) p) :
    ProgRef (p.insert name (Ident.ofString "i", protMutableReorderWriteDownActivatedOpt))
      (p.insert name (Ident.ofString "i", protMutableReorderWriteDownActivatedUnopt)) := by
  apply protMutableReorderWriteDownActivated_ctx [] name _ p hp
  · exact fun _ h => False.elim (List.not_mem_nil h)
  · intro x hx
    change x ∈ freeVars protMutableReorderWriteDownActivatedOpt ∪ freeVars protMutableReorderWriteDownActivatedUnopt at hx
    simp [protMutableReorderWriteDownActivatedOpt, protMutableReorderWriteDownActivatedUnopt, newPlace, retagPlace, freeVars, freeVars.binderToCtx,
      Iris.Std.LawfulSet.mem_union, Iris.Std.LawfulSet.mem_diff] at hx ⊢
    grind only

#print axioms protMutableReorderWriteDownActivated
#print axioms protMutableReorderWriteDownActivated_ctx
#print axioms protMutableReorderWriteDownActivated_function

end Simuliris.TreeBorrows.Examples.Test
