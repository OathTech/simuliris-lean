module

import Simuliris.TreeBorrows.Examples.Protected.SharedInsertReadCoinductive

namespace Simuliris.TreeBorrows.Examples.Test
open BorLang

theorem unprotSharedInsertReadCoinductive_function (p : Prog) (name : Ident)
    (hp : GMap.Forall (fun _ fn => ExprWf fn.2 ∧ freeVars fn.2 ⊆ {fn.1}) p) :
    ProgRef (p.insert name (Ident.ofString "p", unprotSharedInsertReadCoinductiveOpt))
      (p.insert name (Ident.ofString "p", unprotSharedInsertReadCoinductiveUnopt)) := by
  apply unprotSharedInsertReadCoinductive_ctx [] name _ p hp
  · exact fun _ h => False.elim (List.not_mem_nil h)
  · intro x hx
    change x ∈ freeVars unprotSharedInsertReadCoinductiveOpt ∪ freeVars unprotSharedInsertReadCoinductiveUnopt at hx
    simp [unprotSharedInsertReadCoinductiveOpt, unprotSharedInsertReadCoinductiveUnopt, newPlace, retagPlace, freeVars, freeVars.binderToCtx,
      Iris.Std.LawfulSet.mem_union, Iris.Std.LawfulSet.mem_diff] at hx ⊢
    grind only

#print axioms unprotSharedInsertReadCoinductive
#print axioms unprotSharedInsertReadCoinductive_ctx
#print axioms unprotSharedInsertReadCoinductive_function

end Simuliris.TreeBorrows.Examples.Test
