module

import Simuliris.StackedBorrows.Examples.Opt3

namespace Simuliris.StackedBorrows.Examples.Test
open BorLang Iris Iris.BI
local stepindex Nat

theorem earlyWriteMain :
    let main := Ident.ofString "main"
    let arg := Ident.ofString "i"
    ProgRef ((∅ : Prog).insert main (arg, ex3Opt))
      ((∅ : Prog).insert main (arg, ex3Unopt)) := by
  intro main arg
  apply sim_opt3_ctx [] main arg ∅
  · intro f fn hf
    rw [Std.ExtTreeMap.getElem?_empty] at hf
    contradiction
  · exact fun _ h => False.elim (List.not_mem_nil h)
  · intro x hx
    change x ∈ freeVars ex3Opt ∪ freeVars ex3Unopt at hx
    simp [ex3Opt, ex3Unopt, newPlace, retagPlace, freeVars, freeVars.binderToCtx,
      Iris.Std.LawfulSet.mem_union, Iris.Std.LawfulSet.mem_diff, arg] at hx ⊢
    grind only

#print axioms sim_opt3
#print axioms sim_opt3_ctx
#print axioms earlyWriteMain

end Simuliris.StackedBorrows.Examples.Test
