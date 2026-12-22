/-
Copyright (c) Iris developers and Simuliris developers
Released under the BSD 3-Clause license as described in LICENSE.
Port of simuliris/theories/stacked_borrows/tactics.v at 669e5f6.
-/
module

public import Simuliris.StackedBorrows.Lang
public meta import Qq
public meta import Lean.Elab.Tactic

/- Context search uses the Qq approach from Iris/HeapLang/Tactic.lean at dd3afcc7.
Copyright (c) The Iris-Lean Contributors. Original authors Fernando Leal and Klaus Kraßnitzer.
Released under Apache 2.0 as described in third_party/iris-lean/LICENSE. -/

@[expose] public section

namespace Simuliris.StackedBorrows
open BorLang

section Reshape
open Lean Meta Elab Tactic Qq

private meta def rightToLeft (a b : Q(StackedBorrows.Expr))
    (left : Q(StackedBorrows.Result) → Q(EctxItem)) (right : Q(EctxItem))
    (placeTy : Option Q(Ty) := none) :
    MetaM (List (Q(EctxItem) × Q(StackedBorrows.Expr))) := do
  let rest := [(right, b)]
  match b with
  | ~q(.val $v) => return (left q(.val $v), a) :: rest
  | ~q(ofResult $v) => return (left v, a) :: rest
  | ~q(.place $l $tg $t) =>
    -- The Retag pattern in the source uses the same metavariable for both types.
    if let some u := placeTy then
      unless ← isDefEq t u do return rest
    return (left q(.place $l $tg $t), a) :: rest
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
    rightToLeft a b (fun r => q(.retagL $r $pk $t $k)) q(.retagR $a $pk $t $k) (some t)
  | ~q(.let_ $x $a $b) => return [(q(.let_ $x $b), a)]
  | ~q(.case_ $a $el) => return [(q(.case_ $el), a)]
  | _ => return []

/-- Try the given tactic at the whole expression and then at each
permitted hole, restoring the previous state on each failed attempt. -/
@[rocq_alias simuliris.stacked_borrows.tactics.reshape_expr]
meta partial def reshapeExpr {m : Type → Type} {σ α : Type} [Monad m]
    [MonadBacktrack σ m] [MonadExcept Exception m] [MonadLiftT MetaM m]
    (e : Q(StackedBorrows.Expr)) (tac : Q(List EctxItem) → Q(StackedBorrows.Expr) → m α) :
    m (Option α) :=
  go q([]) e
where
  go (K : Q(List EctxItem)) (a : Q(StackedBorrows.Expr)) : m (Option α) := do
    if let some r ← observing? (tac K a) then return some r
    for (ki, b) in ← reshapeItems a do
      if let some r ← go q($ki :: $K) b then return some r
    return none

scoped elab (priority := high) "reshape_expr " e:term " with " k:ident t:ident " => " tac:tacticSeq : tactic =>
  withMainContext do
    let e ← elabTerm e (some q(StackedBorrows.Expr))
    let result ← reshapeExpr (m := TacticM) e fun K a => do
      let g ← getMainGoal
      let (_, g) ← (← g.define k.getId q(List EctxItem) K).intro1P
      let (_, g) ← (← g.define t.getId q(StackedBorrows.Expr) a).intro1P
      replaceMainGoal [g]
      withoutRecover <| evalTactic tac
    unless result.isSome do throwError "reshape_expr: no decomposition succeeded"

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

private meta def invertRedex (g : MVarId) : MetaM (Option (List MVarId)) := g.withContext do
  for h in (← getLCtx) do
    if h.isImplementationDetail then continue
    let ty ← instantiateMVars h.type
    if let some (_, lhs, rhs) := ty.eq? then
      if lhs.isAppOfArity ``Simuliris.toVal 2 && rhs.isAppOfArity ``Option.some 2 then
        if ← isDefEq lhs.getAppArgs[0]! q(borLang) then
          let pr ← mkAppOptM ``Simuliris.of_to_val
            #[some q(borLang), some lhs.appArg!, some rhs.appArg!, some h.toExpr]
          let r ← g.replace h.fvarId pr
          return some [r.mvarId]
      if rhs.isAppOfArity ``Simuliris.ofVal 2 && rhs.appArg!.isFVar then
        if ← isDefEq rhs.getAppArgs[0]! q(borLang) then
          return some ((← g.cases rhs.appArg!.fvarId!).toList.map (·.mvarId))
    let ty ← whnf ty
    if (ty.isAppOfArity ``BaseStep 6 && !ty.getAppArgs[1]!.consumeMData.isFVar) ||
        ty.isAppOfArity ``MemExprStep 6 || ty.isAppOfArity ``PureExprStep 5 ||
        ty.isAppOfArity ``BorStep 9 || ty.isAppOfArity ``BinOpEval 5 then
      -- Inversion in Rocq keeps the equations on a coerced result. Abstract
      -- those indices before dependent elimination so Lean retains them too.
      if ty.isAppOf ``MemExprStep || ty.isAppOf ``PureExprStep then
        let redex := ty.getAppArgs[if ty.isAppOf ``MemExprStep then 1 else 2]!
        let mut args : Array GeneralizeArg := #[]
        for arg in redex.consumeMData.getAppArgs do
          let arg := arg.consumeMData
          if arg.isAppOfArity ``ofResult 1 && !args.any (·.expr == arg) then
            args := args.push {expr := arg, hName? := some (← mkFreshUserName `hresult)}
        unless args.isEmpty do
          let (s, _, g') ← g.generalizeHyp args #[h.fvarId]
          return some ((← g'.cases (s.get h.fvarId).fvarId!).toList.map (·.mvarId))
      return some ((← g.cases h.fvarId).toList.map (·.mvarId))
  return none

@[rocq_alias simuliris.stacked_borrows.tactics.inv_base_step]
meta partial def invBaseStep : TacticM Unit := do
  let rec loop (g : MVarId) : TacticM (List MVarId) := do
    let gs ← run g do
      evalTactic (← `(tactic| (simp_all (config := { failIfUnchanged := false }) only
        [Option.some.injEq, Prod.mk.injEq, Expr.val.injEq, Expr.place.injEq, Result.val.injEq,
          Result.place.injEq, Scalar.int.injEq, Scalar.ptr.injEq, Scalar.callId.injEq,
          List.cons.injEq, Nat.add_right_cancel_iff, reduceCtorEq, true_and, and_true,
          _root_.Std.ExtTreeMap.getElem?_insert_self, _root_.Std.ExtTreeMap.getElem?_erase_self,
          _root_.Std.ExtTreeMap.getElem?_empty, to_of_result, toValue, ofVal_val, ofVal_place,
          ofResult_val, ofResult_place]) <;> subst_vars <;> try rfl))
    let mut out := []
    for g in gs do
      if let some next ← invertRedex g then
        for g' in next do out := out ++ (← loop g')
      else out := out ++ [g]
    return out
  replaceMainGoal (← loop (← getMainGoal))

scoped elab (priority := high) "inv_base_step" : tactic => invBaseStep

end Inversion

/-- The base-step hint database introduces the three witnesses of reducibility
    and chooses a step constructor. -/
scoped macro (priority := high) "solve_base_step" : tactic =>
  `(tactic| (
    try (apply Exists.intro; apply Exists.intro; apply Exists.intro)
    first
    | apply BaseStep.headPure; constructor
    | apply BaseStep.headImpure; constructor
    all_goals
      first
      | assumption
      | rfl
      | constructor <;> first | assumption | rfl | simp_all
      | simp_all))

end Simuliris.StackedBorrows
