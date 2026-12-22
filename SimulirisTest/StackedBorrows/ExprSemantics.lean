module

import Simuliris.StackedBorrows.ExprSemantics

namespace Simuliris.StackedBorrows.Test

theorem danglingComparison (h : Mem) (l l' : Loc) (a b : Tag)
    (unalloc : h[l]? = none) (hne : l ≠ l') :
    BinOpEval h .eq (.ptr l a) (.ptr l' b) (scOfBool true) ∧
    BinOpEval h .eq (.ptr l a) (.ptr l' b) (scOfBool false) :=
  ⟨.eqTrue _ _ (.locUnallocL _ _ _ _ unalloc), .eqFalse _ _ (.locNeq _ _ _ _ hne)⟩

-- Z_scope applies to the guard, while the field size uses subtraction on naturals.
example (sz i : Nat) : fieldAccess (.fixedSize sz) [i] =
    if (i : Int) ≤ sz then some (i, .fixedSize (sz - i)) else none := by
  rw [fieldAccess]

example (h : Mem) : ¬ ScalarEq h .poison .poison := by intro he; cases he

example (c : Expr) (xs ys : List Expr) (e : Expr) :
    fillCtx [.caseR c xs ys, .fork] e = .fork (.case_ c (xs ++ e :: ys)) := rfl

example (e : Expr) (r : Result) : fill [.callL r, .free] e = .free (.call e (ofResult r)) := rfl

example (P : Prog) (h : Mem) (a b : Expr) :
    PureExprStep P h (.while_ a b) (.case_ a [sb(#[☠]), .let_ .anon b (.while_ a b)]) [] :=
  .while_ a b

-- AllocBS (expr_semantics.v:537) uses a local name for the location in all three indices.
example (h : Mem) (tg : Tag) (t : Ty) :
    let l : Loc := (freshBlock h, 0)
    MemExprStep h (.alloc t) (.alloc l tg t) (initMem l (tsize t) h) (.place l tg t) [] :=
  MemExprStep.alloc tg t

theorem successfulAndFailedCopies (h : Mem) (l : Loc) (tg : Tag) (t : Ty) (v : Value)
    (hr : readMem l (tsize t) h = some v) :
    MemExprStep h (.copy (.place l tg t)) (.copy l tg t v) h (.val v) [] ∧
    MemExprStep h (.copy (.place l tg t)) (.failedCopy l tg t) h
      (.val (List.replicate (tsize t) .poison)) [] :=
  ⟨.copy l tg t v hr, .failedCopy l tg t⟩

example (l : Loc) (h : Mem) (a b : Scalar) (h₁ : h[l]? = some a) (h₂ : h[l +ₗ 1]? = some b) :
    readMem l 2 h = some [a, b] := by
  simp [readMem, readMem.go, h₁, h₂]

#print axioms substL_nil_isSome
#print axioms subst'_result
#print axioms fill_app
#print axioms fillCtx_app
#print axioms exprSplitHead_inj
#print axioms scalarEqDec
#print axioms scalarNeqDec
#print axioms danglingComparison
#print axioms is_fresh_block
#print axioms fresh_block_equiv
#print axioms successfulAndFailedCopies

end Simuliris.StackedBorrows.Test
