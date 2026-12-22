module

import Simuliris.StackedBorrows.Examples.Opt3Down

namespace Simuliris.StackedBorrows.Examples.Test
open BorLang Iris Iris.BI
local stepindex Nat

theorem delayedWriteMain :
    let main := Ident.ofString "main"
    let arg := Ident.ofString "i"
    ProgRef ((∅ : Prog).insert main (arg, ex3DownOpt))
      ((∅ : Prog).insert main (arg, ex3DownUnopt)) := by
  intro main arg
  apply sim_opt3_down_ctx [] main arg ∅
  · intro f fn hf
    rw [Std.ExtTreeMap.getElem?_empty] at hf
    contradiction
  · exact fun _ h => False.elim (List.not_mem_nil h)
  · intro x hx
    change x ∈ freeVars ex3DownOpt ∪ freeVars ex3DownUnopt at hx
    simp [ex3DownOpt, ex3DownUnopt, newPlace, retagPlace, freeVars, freeVars.binderToCtx,
      Iris.Std.LawfulSet.mem_union, Iris.Std.LawfulSet.mem_diff, arg] at hx ⊢
    grind only

#print axioms sim_opt3_down
#print axioms sim_opt3_down_ctx
#print axioms delayedWriteMain

end Simuliris.StackedBorrows.Examples.Test
