module

import Simuliris.TreeBorrows.Examples.Protected.MutableReorderWriteUpActivated

namespace Simuliris.TreeBorrows.Examples.Test
open BorLang

theorem protMutableReorderWriteUpActivated_function (p : Prog) (name : Ident)
    (hp : GMap.Forall (fun _ fn => ExprWf fn.2 ∧ freeVars fn.2 ⊆ {fn.1}) p) :
    ProgRef (p.insert name (Ident.ofString "i", protMutableReorderWriteUpActivatedOpt))
      (p.insert name (Ident.ofString "i", protMutableReorderWriteUpActivatedUnopt)) := by
  apply protMutableReorderWriteUpActivated_ctx [] name _ p hp
  · exact fun _ h => False.elim (List.not_mem_nil h)
  · intro x hx
    change x ∈ freeVars protMutableReorderWriteUpActivatedOpt ∪ freeVars protMutableReorderWriteUpActivatedUnopt at hx
    simp [protMutableReorderWriteUpActivatedOpt, protMutableReorderWriteUpActivatedUnopt, newPlace, retagPlace, freeVars, freeVars.binderToCtx,
      Iris.Std.LawfulSet.mem_union, Iris.Std.LawfulSet.mem_diff] at hx ⊢
    grind only

#print axioms protMutableReorderWriteUpActivated
#print axioms protMutableReorderWriteUpActivated_ctx
#print axioms protMutableReorderWriteUpActivated_function

end Simuliris.TreeBorrows.Examples.Test
