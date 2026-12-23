/-
Copyright (c) Iris developers and Simuliris developers
Released under the BSD 3-Clause license as described in LICENSE.
Port of simuliris/theories/stacked_borrows/tactics.v at 669e5f6.
-/
module

public import Simuliris.StackedBorrows.Lang
public meta import Simuliris.Iris.LanguageTactics

/- Context search uses the Qq approach from Iris/HeapLang/Tactic.lean at dd3afcc7.
Copyright (c) The Iris-Lean Contributors. Original authors Fernando Leal and Klaus Kraßnitzer.
Released under Apache 2.0 as described in third_party/iris-lean/LICENSE. -/

@[expose] public section

namespace Simuliris.StackedBorrows
open BorLang

section Reshape
open Lean Meta Elab Tactic Qq

private meta def rightToLeft (a b : Q(StackedBorrows.Expr))
    (left : Q(StackedBorrows.Result) → Q(EctxItem)) (right : Q(EctxItem)) :
    MetaM (List (Q(EctxItem) × Q(StackedBorrows.Expr))) := do
  let rest := [(right, b)]
  match b with
  | ~q(.val $v) => return (left q(.val $v), a) :: rest
  | ~q(ofResult $v) => return (left v, a) :: rest
  | ~q(.place $l $tg $t) => return (left q(.place $l $tg $t), a) :: rest
  | _ => return rest

private meta def reshapeItems (e : Q(StackedBorrows.Expr)) :
    MetaM (List (Q(EctxItem) × Q(StackedBorrows.Expr))) := do
  match e with
  | ~q(.call $a $b) =>
    rightToLeft a b (fun r => q(.callL $r)) q(.callR $a)
  | ~q(.endCall $a) => return [(q(.endCall), a)]
  | ~q(.proj $a $b) =>
    rightToLeft a b (fun r => q(.projL $r)) q(.projR $a)
  | ~q(.conc $a $b) =>
    rightToLeft a b (fun r => q(.concL $r)) q(.concR $a)
  | ~q(.binOp $op $a $b) =>
    rightToLeft a b (fun r => q(.binOpL $op $r)) q(.binOpR $op $a)
  | ~q(.deref $a $t) => return [(q(.deref $t), a)]
  | ~q(.ref $a) => return [(q(.ref), a)]
  | ~q(.copy $a) => return [(q(.copy), a)]
  | ~q(.write $a $b) =>
    rightToLeft a b (fun r => q(.writeL $r)) q(.writeR $a)
  | ~q(.free $a) => return [(q(.free), a)]
  | ~q(.retag $a $b $pk $t $k) =>
    rightToLeft a b (fun r => q(.retagL $r $pk $t $k)) q(.retagR $a $pk $t $k)
  | ~q(.let_ $x $a $b) => return [(q(.let_ $x $b), a)]
  | ~q(.case_ $a $el) => return [(q(.case_ $el), a)]
  | _ => return []

/-- Try the given tactic at the whole expression and then at each
permitted hole, restoring the previous state on each failed attempt. -/
@[rocq_alias simuliris.stacked_borrows.tactics.reshape_expr]
meta def reshapeExpr {m : Type → Type} {σ α : Type} [Monad m]
    [MonadBacktrack σ m] [MonadExcept Exception m] [MonadLiftT MetaM m]
    (e : Q(StackedBorrows.Expr)) (tac : Q(List EctxItem) → Q(StackedBorrows.Expr) → m α) :
    m (Option α) :=
  SimTactic.reshape q(StackedBorrows.Expr) q(EctxItem) reshapeItems e tac

scoped elab (priority := high) "reshape_expr " e:term " with " k:ident t:ident " => " tac:tacticSeq : tactic =>
  SimTactic.evalReshape q(StackedBorrows.Expr) q(EctxItem) (reshapeExpr (m := TacticM)) e k t tac

end Reshape

section Inversion

-- Reduce the coercion on constructors only, keeping a symbolic result available for inversion.
theorem ofResult_val (v : Value) : ofResult (.val v) = Expr.val v := rfl

theorem ofResult_place (l : Loc) (tg : Tag) (t : Ty) :
    ofResult (.place l tg t) = Expr.place l tg t := rfl

theorem ofVal_val (v : Value) : ofVal (Λ := borLang) (.val v) = Expr.val v := rfl

theorem ofVal_place (l : Loc) (tg : Tag) (t : Ty) :
    ofVal (Λ := borLang) (.place l tg t) = Expr.place l tg t := rfl

open Lean Meta Elab Tactic Qq

private meta def invertRedex (g : MVarId) (h : LocalDecl) (ty : Lean.Expr) :
    MetaM (Option (List MVarId)) := do
  if let some gs ← SimTactic.invertResult q(borLang) g h ty then return some gs
  match_expr ← whnf ty with
  | BaseStep _ e _ _ _ _ =>
    if e.consumeMData.isFVar then return none
    SimTactic.casesHyp g h.fvarId
  | MemExprStep _ e _ _ _ _ => SimTactic.casesStep ``ofResult g h.fvarId e
  | PureExprStep _ _ e _ _ => SimTactic.casesStep ``ofResult g h.fvarId e
  | BorStep _ _ _ _ _ _ _ _ _ => SimTactic.casesHyp g h.fvarId
  | BinOpEval _ _ _ _ _ => SimTactic.casesHyp g h.fvarId
  | _ => return none

@[rocq_alias simuliris.stacked_borrows.tactics.inv_base_step]
meta def invBaseStep : TacticM Unit :=
  SimTactic.invertSteps invertRedex do
    evalTactic (← `(tactic| (simp_all (config := { failIfUnchanged := false }) only
      [Option.some.injEq, Prod.mk.injEq, Expr.val.injEq, Expr.place.injEq, Result.val.injEq,
        Result.place.injEq, Scalar.int.injEq, Scalar.ptr.injEq, Scalar.callId.injEq,
        List.cons.injEq, Nat.add_right_cancel_iff, reduceCtorEq, true_and, and_true,
        _root_.Std.ExtTreeMap.getElem?_insert_self, _root_.Std.ExtTreeMap.getElem?_erase_self,
        _root_.Std.ExtTreeMap.getElem?_empty, to_of_result, toValue, ofVal_val, ofVal_place,
        ofResult_val, ofResult_place]) <;> subst_vars <;> try rfl))

scoped elab (priority := high) "inv_base_step" : tactic => invBaseStep

end Inversion

/-- The base-step hint database introduces the three witnesses of reducibility
    and chooses a step constructor. -/
scoped macro (priority := high) "solve_base_step" : tactic =>
  `(tactic| focus
    try (apply Exists.intro; apply Exists.intro; apply Exists.intro)
    first
    | apply BaseStep.headPure; constructor
    | apply BaseStep.headImpure; constructor
    all_goals
      first
      | assumption
      | rfl
      | constructor <;> first | assumption | rfl | simp_all
      | simp_all)

end Simuliris.StackedBorrows
