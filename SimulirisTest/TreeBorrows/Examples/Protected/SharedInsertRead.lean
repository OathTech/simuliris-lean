module

import Simuliris.TreeBorrows.Examples.Protected.SharedInsertRead

namespace Simuliris.TreeBorrows.Examples.Test
open BorLang

theorem protSharedInsertRead_function (p : Prog) (name : Ident)
    (hp : GMap.Forall (fun _ fn => ExprWf fn.2 ∧ freeVars fn.2 ⊆ {fn.1}) p) :
    ProgRef (p.insert name (Ident.ofString "i", protSharedInsertReadOpt))
      (p.insert name (Ident.ofString "i", protSharedInsertReadUnopt)) := by
  apply protSharedInsertRead_ctx [] name _ p hp
  · exact fun _ h => False.elim (List.not_mem_nil h)
  · intro x hx
    change x ∈ freeVars protSharedInsertReadOpt ∪ freeVars protSharedInsertReadUnopt at hx
    simp [protSharedInsertReadOpt, protSharedInsertReadUnopt, newPlace, retagPlace, freeVars, freeVarsList, freeVars.binderToCtx,
      Iris.Std.LawfulSet.mem_union, Iris.Std.LawfulSet.mem_diff] at hx ⊢
    grind only

#print axioms protSharedInsertRead
#print axioms protSharedInsertRead_ctx
#print axioms protSharedInsertRead_function

end Simuliris.TreeBorrows.Examples.Test
