module

import Simuliris.TreeBorrows.ExprSemantics

namespace Simuliris.TreeBorrows.Test

theorem danglingComparison (h : Mem) (l l' : Loc) (a b : Tag)
    (unalloc : h[l]? = none) (hne : l ≠ l') :
    BinOpEval h .eq (.ptr l a) (.ptr l' b) (scOfBool true) ∧
    BinOpEval h .eq (.ptr l a) (.ptr l' b) (scOfBool false) :=
  ⟨.eqTrue _ _ (.locUnallocL _ _ _ _ unalloc), .eqFalse _ _ (.locNeq _ _ _ _ hne)⟩

example (h : Mem) : ¬ ScalarEq h .poison .poison := by intro he; cases he

example (c : Expr) (xs ys : List Expr) (e : Expr) :
    fillCtx [.caseR c xs ys, .fork] e = .fork (.case_ c (xs ++ e :: ys)) := rfl

example (e : Expr) (r : Result) : fill [.callL r, .free] e = .free (.call e (ofResult r)) := rfl

example (P : Prog) (h : Mem) (a b : Expr) :
    PureExprStep P h (.while_ a b) (.case_ a [tb(#[☠]), .let_ .anon b (.while_ a b)]) [] :=
  .while_ a b

-- AllocBS (expr_semantics.v:504) uses a local name for the block in all three indices.
example (h : Mem) (tg : Tag) (sz : Nat) :
    let blk := freshBlock h
    MemExprStep h (.alloc sz) (.alloc blk tg (0, sz))
      (initMem (blk, 0) sz h) (.place (blk, 0) tg sz) [] :=
  MemExprStep.alloc tg sz

theorem noZeroFree (h h' : Mem) (l : Loc) (tg : Tag) (ev : Event) (e : Expr) (es : List Expr) :
    ¬ MemExprStep h (.free (.place l tg 0)) ev h' e es := by
  intro hs
  cases l
  cases hs
  contradiction

theorem copyRequiresRead (h h' : Mem) (l : Loc) (tg : Tag) (n : Nat)
    (ev : Event) (e : Expr) (es : List Expr)
    (hs : MemExprStep h (.copy (.place l tg n)) ev h' e es) :
    ∃ v, readMem l n h = some v ∧ e = .val v ∧ ev = .copy l.1 tg (l.2, n) v := by
  cases l
  cases hs
  exact ⟨_, by assumption, rfl, rfl⟩

example (a : Expr) (r : Result) (pk : PointerKind) (im : InteriorMut) (n : Nat) (k : RetagKind) :
    fill [.retagL r pk im n k] a = .retag a (ofResult r) pk im n k := rfl

example (l : Loc) (h : Mem) (a b : Scalar) (h₁ : h[l]? = some a) (h₂ : h[l +ₗ 1]? = some b) :
    readMem l 2 h = some [a, b] := by
  simp [readMem, h₁, h₂]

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
#print axioms is_fresh_block_fst
#print axioms noZeroFree
#print axioms copyRequiresRead

end Simuliris.TreeBorrows.Test
