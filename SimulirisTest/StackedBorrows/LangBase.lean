module

import Simuliris.StackedBorrows.LangBase

namespace Simuliris.StackedBorrows.Test

example (l : Loc) (tg : Tag) (t : Ty) :
    toResult (.place l tg t) = some (.place l tg t) ∧ toValue (.place l tg t) = none :=
  ⟨rfl, rfl⟩

example (fn : FName) (l : Loc) (tg : Tag) (t : Ty) :
    toCall (ofCall fn (.place l tg t)) = some (fn, .place l tg t) := rfl

example (fn : FName) (v : Value) :
    toCall (.call (.val [.fnPtr fn, .poison]) (.val v)) = none := rfl

example (xs : List Ident) (a : Expr) (el : List Expr) :
    isClosed xs (.case_ a el) = (isClosed xs a && el.all (isClosed xs)) := by
  rw [isClosed, isClosedList_eq_all]

#print axioms tagCountable
#print axioms permissionCountable
#print axioms isClosedList_eq_all
#print axioms closed_decision
#print axioms isSome_toValue_result
#print axioms list_forall_toValue

end Simuliris.StackedBorrows.Test
