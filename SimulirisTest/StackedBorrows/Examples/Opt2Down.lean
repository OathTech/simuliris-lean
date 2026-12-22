module

import Simuliris.StackedBorrows.Examples.Opt2Down

namespace Simuliris.StackedBorrows.Examples.Test
open BorLang Iris Iris.BI
local stepindex Nat

theorem lateSharedReadMain :
    let main := Ident.ofString "main"
    let arg := Ident.ofString "i"
    ProgRef ((∅ : Prog).insert main (arg, ex2DownOpt))
      ((∅ : Prog).insert main (arg, ex2DownUnopt)) := by
  intro main arg
  apply sim_opt2_down_ctx [] main arg ∅
  · intro f fn hf
    rw [Std.ExtTreeMap.getElem?_empty] at hf
    contradiction
  · exact fun _ h => False.elim (List.not_mem_nil h)
  · intro x hx
    change x ∈ freeVars ex2DownOpt ∪ freeVars ex2DownUnopt at hx
    simp [ex2DownOpt, ex2DownUnopt, newPlace, retagPlace, freeVars, freeVars.binderToCtx,
      Iris.Std.LawfulSet.mem_union, Iris.Std.LawfulSet.mem_diff, arg] at hx ⊢
    grind only

#print axioms sim_opt2_down
#print axioms sim_opt2_down_ctx
#print axioms lateSharedReadMain

end Simuliris.StackedBorrows.Examples.Test
