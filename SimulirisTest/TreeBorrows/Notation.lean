module

import Simuliris.TreeBorrows.Notation
meta import Simuliris.TreeBorrows.Notation

namespace Simuliris.TreeBorrows.Test

example (n : Nat) (e : Expr) : tb(&(*{n} ~e)) = .ref (.deref (.copy e) n) := rfl
example (v : Value) : tb(#v) = ofResult tbr(#v) := rfl
example : tb(if: x then &y else *{1} z) = tb(case: x of [*{1} z, &y]) := rfl
example : tb(while: x + y - z ≤ w do x <- y +ₗ z ;; Skip od) =
    .while_ (.binOp .le (.binOp .sub (.binOp .add tb(x) tb(y)) tb(z)) tb(w))
      (.let_ .anon (.write tb(x) (.binOp .offset tb(y) tb(z))) tb(#[☠] ;; #[☠])) := rfl

theorem closesRetag (n : Nat) :
    Closed [] tb(let: x := #[☠] in ~(.retag tb(x) tb(x) .shrRef .tyFrz n .default)) :=
  inferInstance

example : ¬ Closed [] tb(let: x := #[☠] in y) := by
  fail_if_success have : Closed [] tb(let: x := #[☠] in y) := by solve_closed
  fail_if_success decide
  exact fun h => Bool.false_ne_true h.closed

#guard ¬ Closed [] tb(let: x := #[☠] in y)

#print axioms closesRetag

end Simuliris.TreeBorrows.Test
