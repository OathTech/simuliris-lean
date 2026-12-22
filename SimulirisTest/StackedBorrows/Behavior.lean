module

import Simuliris.StackedBorrows.Behavior

namespace Simuliris.StackedBorrows.Test

example (l l' : Loc) (t t' : Tag) (T T' : Ty) :
    ObsResult (.place l t T) (.place l' t' T') := trivial

example (l l' : Loc) (t t' : Tag) :
    ObsValue [.ptr l t, .int 17] [.ptr l' t', .poison] :=
  .cons trivial (.cons trivial .nil)

example : ¬ ObsScalar .poison (.int 17) := id
example : ¬ ObsScalar (.callId 1) (.callId 2) := by change ¬ (1 : Nat) = 2; decide

example (l : Loc) (t : Tag) (T : Ty) : ¬ ExprWf (.place l t T) := by
  rw [ExprWf, GenExprWf.eq_def]
  exact fun h => h.1

theorem contextAtMain (t s : Expr) (h : CtxRef t s) (x : Ident)
    (hfree : freeVars t ∪ freeVars s ⊆ {x}) :
    ProgRef ((∅ : Prog).insert (Ident.ofString "main") (x, t))
      ((∅ : Prog).insert (Ident.ofString "main") (x, s)) := by
  apply h [] (Ident.ofString "main") x ∅ _ _ hfree
  · intro f fn hf
    rw [Std.ExtTreeMap.getElem?_empty] at hf
    contradiction
  · exact fun _ h => False.elim (List.not_mem_nil h)

#print axioms contextAtMain

end Simuliris.StackedBorrows.Test
