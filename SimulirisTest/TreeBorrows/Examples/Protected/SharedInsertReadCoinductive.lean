module

import Simuliris.TreeBorrows.Examples.Protected.SharedInsertReadCoinductive

namespace Simuliris.TreeBorrows.Examples.Test
open BorLang

theorem protSharedInsertReadCoinductive_function (p : Prog) (name : Ident)
    (hp : GMap.Forall (fun _ fn => ExprWf fn.2 ∧ freeVars fn.2 ⊆ {fn.1}) p) :
    ProgRef (p.insert name (Ident.ofString "p", protSharedInsertReadCoinductiveOpt))
      (p.insert name (Ident.ofString "p", protSharedInsertReadCoinductiveUnopt)) := by
  apply protSharedInsertReadCoinductive_ctx [] name _ p hp
  · exact fun _ h => False.elim (List.not_mem_nil h)
  · intro x hx
    change x ∈ freeVars protSharedInsertReadCoinductiveOpt ∪ freeVars protSharedInsertReadCoinductiveUnopt at hx
    simp [protSharedInsertReadCoinductiveOpt, protSharedInsertReadCoinductiveUnopt, newPlace, retagPlace, freeVars, freeVars.binderToCtx,
      Iris.Std.LawfulSet.mem_union, Iris.Std.LawfulSet.mem_diff] at hx ⊢
    grind only

#print axioms protSharedInsertReadCoinductive
#print axioms protSharedInsertReadCoinductive_ctx
#print axioms protSharedInsertReadCoinductive_function

end Simuliris.TreeBorrows.Examples.Test
