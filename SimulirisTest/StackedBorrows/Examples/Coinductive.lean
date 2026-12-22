module

public import Simuliris.StackedBorrows.Examples.Coinductive

namespace Simuliris.StackedBorrows.Examples.Test
open BorLang Iris Iris.BI
local stepindex Nat

public theorem loopMain :
    let main := Ident.ofString "main"
    let arg := Ident.ofString "p"
    ProgRef ((∅ : Prog).insert main (arg, loopOpt))
      ((∅ : Prog).insert main (arg, loopUnopt)) := by
  intro main arg
  apply sim_loop_ctx [] main arg ∅
  · intro f fn hf
    rw [Std.ExtTreeMap.getElem?_empty] at hf
    contradiction
  · exact fun _ h => False.elim (List.not_mem_nil h)
  · intro x hx
    change x ∈ freeVars loopOpt ∪ freeVars loopUnopt at hx
    simp [loopOpt, loopUnopt, newPlace, retagPlace, freeVars, freeVars.binderToCtx,
      Iris.Std.LawfulSet.mem_union, Iris.Std.LawfulSet.mem_diff, arg] at hx ⊢
    grind only

#print axioms loop_opt1
#print axioms sim_loop_ctx
#print axioms loopMain

end Simuliris.StackedBorrows.Examples.Test
