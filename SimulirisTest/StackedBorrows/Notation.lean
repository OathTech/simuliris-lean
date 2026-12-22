module

import Simuliris.StackedBorrows.Notation
meta import Simuliris.StackedBorrows.Notation

namespace Simuliris.StackedBorrows.Test

example (v : Value) : sb(#v) = ofResult sbr(#v) := rfl
example (v : Value) : (v : Expr) = .val v := rfl
example (v : Value) : (v : Result) = .val v := rfl
example (r : Result) : (r : Expr) = ofResult r := rfl
example (s : Ident) : (s : Expr) = .var s := rfl

example : sb(#[]) = .val [] := rfl
example : sb(#[☠, .int 4]) = .val [.poison, .int 4] := rfl
example (t : Ty) : sbt(Box<~t>) = sbt(*mut ~t) := rfl
example : sbt(&mut &int) = .reference (.refPtr .mutable) (.reference (.refPtr .immutable)
    (.fixedSize 1)) := rfl
example : sbt(*const int) = .reference (.rawPtr .immutable) (.fixedSize 1) := rfl
example (t : Ty) (e : Expr) : sb(&(*{~t} ~e)) = .ref (.deref (.copy e) t) := rfl
example (a b : Expr) : sb(case: ~a of [~a, ~b]) = .case_ a [a, b] := rfl
example : sb(if: x then &y else *{int} z) = sb(case: x of [*{int} z, &y]) := rfl
example (es : List Expr) : sb(case: x of ~es) = .case_ sb(x) es := rfl
-- Macro expansion scopes and escaped-identifier delimiters are Lean syntax.
local macro "sbGeneratedLet" : term => `(sb(let: x := y in x))
example : sbGeneratedLet = sb(let: "x" := "y" in "x") := rfl
example : sb(«x+y») = sb("x+y") := rfl
example : sb(x <- y <- z) = sb((x <- y) <- z) := rfl

example : sb(while: x + y - z ≤ w do x <- y +ₗ z ;; Skip od) =
    .while_ (.binOp .le (.binOp .sub (.binOp .add sb(x) sb(y)) sb(z)) sb(w))
      (.let_ .anon (.write sb(x) (.binOp .offset sb(y) sb(z)))
        (.let_ .anon (.val [.poison]) (.val [.poison]))) := rfl
example : sbr(let: x := y in x ;; z) = sb(let: x := y in x ;; z) := rfl
example : sbr(x ;; y) = sb(x ;; y) := rfl
example : sb(x < y) = .binOp .lt sb(x) sb(y) := rfl
example : sb(x = y) = .binOp .eq sb(x) sb(y) := rfl

theorem closesCase : Closed [] sb(let: x := #[.int 1] in if: x then x else Skip) := inferInstance

theorem closesOuter (x y : Ident) :
    Closed [x] (.let_ (.named y) (.val []) (.var x)) := inferInstance

theorem closesKnown (xs : List Ident) (x : Ident) (h : x ∈ xs) :
    Closed xs (.var x) := by solve_closed

example : ¬ Closed [] sb(let: x := #[☠] in y) := by
  fail_if_success have : Closed [] sb(let: x := #[☠] in y) := by solve_closed
  fail_if_success have : Closed [] sb(let: x := #[☠] in y) := inferInstance
  fail_if_success decide
  exact fun h => Bool.false_ne_true h.closed

#guard ¬ Closed [] sb(let: x := #[☠] in y)

#print axioms closesCase
#print axioms closesOuter
#print axioms closesKnown

end Simuliris.StackedBorrows.Test
