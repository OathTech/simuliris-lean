module

import Simuliris.StackedBorrows.Examples.Opt1Down

namespace Simuliris.StackedBorrows.Examples.Test
open BorLang Iris Iris.BI
local stepindex Nat

theorem lateReadMain :
    let main := Ident.ofString "main"
    let arg := Ident.ofString "i"
    ProgRef ((∅ : Prog).insert main (arg, ex1DownOpt))
      ((∅ : Prog).insert main (arg, ex1DownUnopt)) := by
  intro main arg
  apply sim_opt1_down_ctx [] main arg ∅
  · intro f fn hf
    rw [Std.ExtTreeMap.getElem?_empty] at hf
    contradiction
  · exact fun _ h => False.elim (List.not_mem_nil h)
  · intro x hx
    change x ∈ freeVars ex1DownOpt ∪ freeVars ex1DownUnopt at hx
    simp [ex1DownOpt, ex1DownUnopt, newPlace, retagPlace, freeVars, freeVars.binderToCtx,
      Iris.Std.LawfulSet.mem_union, Iris.Std.LawfulSet.mem_diff, arg] at hx ⊢
    grind only

#print axioms sim_opt1_down
#print axioms sim_opt1_down_ctx
#print axioms lateReadMain

end Simuliris.StackedBorrows.Examples.Test
