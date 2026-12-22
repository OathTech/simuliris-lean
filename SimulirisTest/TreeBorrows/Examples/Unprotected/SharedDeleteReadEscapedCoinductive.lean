module

import Simuliris.TreeBorrows.Examples.Unprotected.SharedDeleteReadEscapedCoinductive

namespace Simuliris.TreeBorrows.Examples.Test
open BorLang

theorem unprotSharedDeleteReadEscapedCoinductive_function (p : Prog) (name : Ident)
    (hp : GMap.Forall (fun _ fn => ExprWf fn.2 ∧ freeVars fn.2 ⊆ {fn.1}) p) :
    ProgRef (p.insert name (Ident.ofString "p", unprotSharedDeleteReadEscapedCoinductiveOpt))
      (p.insert name (Ident.ofString "p", unprotSharedDeleteReadEscapedCoinductiveUnopt)) := by
  apply unprotSharedDeleteReadEscapedCoinductive_ctx [] name _ p hp
  · exact fun _ h => False.elim (List.not_mem_nil h)
  · intro x hx
    change x ∈ freeVars unprotSharedDeleteReadEscapedCoinductiveOpt ∪ freeVars unprotSharedDeleteReadEscapedCoinductiveUnopt at hx
    simp [unprotSharedDeleteReadEscapedCoinductiveOpt, unprotSharedDeleteReadEscapedCoinductiveUnopt, newPlace, retagPlace, freeVars, freeVars.binderToCtx,
      Iris.Std.LawfulSet.mem_union, Iris.Std.LawfulSet.mem_diff] at hx ⊢
    grind only

#print axioms unprotSharedDeleteReadEscapedCoinductive
#print axioms unprotSharedDeleteReadEscapedCoinductive_ctx
#print axioms unprotSharedDeleteReadEscapedCoinductive_function

end Simuliris.TreeBorrows.Examples.Test
