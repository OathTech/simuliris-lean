/-
Copyright (c) Iris developers and Simuliris developers
Released under the BSD 3-Clause license as described in LICENSE.
Context search and step inversion for the tactics in simuliris/theories at 669e5f6.

Adapted from Iris/HeapLang/Tactic.lean at dd3afcc7.
Copyright (c) The Iris-Lean Contributors. Original authors Fernando Leal and Klaus Kraßnitzer.
Released under Apache 2.0 as described in third_party/iris-lean/LICENSE.
-/
module

public import Simuliris.Simulation.Language
public meta import Lean.Elab.Tactic
public meta import Qq

@[expose] public meta section

namespace Simuliris.SimTactic
open Lean Meta Elab Tactic Qq

/-- Keep an abstract result intact even behind a transparent definition.
Otherwise use the language's own classifier. Return both the exposed
expression and its result for use in reduction and simulation rules. -/
def classifyResult? (ofResult toResult : Name) (e : Expr) : MetaM (Option (Expr × Expr)) := do
  if let some t ← whnfUntil e ofResult then return some (t, t.appArg!)
  let t ← whnf e
  let_expr Option.some _ v := ← whnf (mkApp (mkConst toResult) t) | return none
  return some (t, v)

/-- A left context requires a result on the right. Backtracking can still
select the original right operand, including its name. -/
def rightToLeft (term result item : Q(Type)) (classify : Expr → MetaM (Option (Expr × Expr)))
    (a b : Q($term)) (left : Q($result) → Q($item)) (right : Q($item)) :
    MetaM (List (Q($item) × Q($term))) := do
  let rest := [(right, b)]
  let some (_, v) ← classify b | return rest
  return (left v, a) :: rest

/-- Try the whole expression first. Each language enumerates its immediate
contexts in evaluation order. A failed callback restores its input state. -/
partial def reshape {m : Type → Type} {σ α : Type} [Monad m]
    [MonadBacktrack σ m] [MonadExcept Exception m] [MonadLiftT MetaM m]
    (term item : Q(Type)) (children : Q($term) → MetaM (List (Q($item) × Q($term))))
    (e : Q($term)) (tac : Q(List $item) → Q($term) → m α) : m (Option α) :=
  go q([]) e
where
  go (K : Q(List $item)) (a : Q($term)) : m (Option α) := do
    if let some r ← observing? (tac K a) then return some r
    for (ki, b) in ← children (← whnf a) do
      if let some r ← go q($ki :: $K) b then return some r
    return none

/-- Expose the selected context and expression as local definitions. -/
def evalReshape (term item : Q(Type))
    (search : Q($term) → (Q(List $item) → Q($term) → TacticM Unit) → TacticM (Option Unit))
    (e : Term) (k t : Lean.Ident) (tac : Syntax) : TacticM Unit := withMainContext do
  let e ← elabTerm e (some term)
  let result ← search e fun K a => do
    let g ← getMainGoal
    let (_, g) ← (← g.define k.getId q(List $item) K).intro1P
    let (_, g) ← (← g.define t.getId term a).intro1P
    replaceMainGoal [g]
    withoutRecover <| evalTactic tac
  unless result.isSome do throwError "reshape_expr: no decomposition succeeded"

/-- Focus on one redex. Its operands may be concrete, or the caller may
know a value through either the language interface or its native classifier. -/
def solveStrictOperands (reduce : TSyntax `tactic) (valueEq : Term) : TacticM Unit := withMainContext do
  let operand ← `(tactic| first
    | rfl
    | assumption
    | exact Option.isSome_of_eq_some (by assumption)
    | exact Option.isSome_iff_ne_none.mpr (by assumption))
  let solve ← `(tactic| (
    $reduce:tactic
    all_goals (try apply And.intro) <;> first
      | $operand:tactic
      | rw [($valueEq)]; $operand:tactic))
  -- Evidence about another expression must never fill a caller's hole.
  let main ← getMainGoal
  let proof ← withNewMCtxDepth do
    let g ← mkFreshExprSyntheticOpaqueMVar (← main.getType)
    let goals ← run g.mvarId! (withoutRecover (evalTactic solve))
    unless goals.isEmpty do throwError "could not establish all strict operands are values"
    instantiateMVars g
  main.assign proof
  replaceMainGoal []

/-- Simplify each branch, then invert the next known redex. An opaque
step or an unrelated hypothesis is left for the client. -/
partial def invertSteps
    (invert : MVarId → LocalDecl → Expr → MetaM (Option (List MVarId)))
    (simplify : TacticM Unit) : TacticM Unit := do
  -- `replace` keeps the old proof when another declaration depends on it.
  -- Do not derive the same result equation again in that branch.
  let rec loop (seen : FVarIdSet) (g : MVarId) : TacticM (List MVarId) := do
    let gs ← run g simplify
    gs.flatMapM fun g => do
      let next ← g.withContext do
        (← getLCtx).findDeclM? fun h => do
          if h.isImplementationDetail || seen.contains h.fvarId then return none
          let some branches ← invert g h (← instantiateMVars h.type) | return none
          return some (h.fvarId, branches)
      match next with
      | none => return [g]
      | some (id, branches) => branches.flatMapM (loop (seen.insert id))
  replaceMainGoal (← loop {} (← getMainGoal))

def casesHyp (g : MVarId) (h : FVarId) : MetaM (Option (List MVarId)) := do
  return some ((← g.cases h).toList.map (·.mvarId))

/-- Rewrite a successful classification, or expose a symbolic result when
it appears on the right of an expression equation. -/
def invertResult (lang : Expr) (g : MVarId) (h : LocalDecl) (ty : Expr) :
    MetaM (Option (List MVarId)) := do
  let some (_, lhs, rhs) := ty.eq? | return none
  match_expr rhs with
  | Option.some _ v =>
    let_expr Simuliris.toVal l e := lhs | return none
    unless ← isDefEq lang l do return none
    let pr ← mkAppOptM ``Simuliris.of_to_val #[some l, some e, some v, some h.toExpr]
    return some [(← g.replace h.fvarId pr).mvarId]
  | Simuliris.ofVal l r =>
    unless r.isFVar && (← isDefEq lang l) do return none
    casesHyp g r.fvarId!
  | _ => return none

/-- Retain equations for result coercions across dependent elimination
of a memory or pure step. -/
def casesStep (ofResult : Name) (g : MVarId) (h : FVarId) (redex : Expr) :
    MetaM (Option (List MVarId)) := do
  let mut args : Array GeneralizeArg := #[]
  for arg in redex.consumeMData.getAppArgs do
    let arg := arg.consumeMData
    if arg.isAppOf ofResult && !args.any (·.expr == arg) then
      args := args.push {expr := arg, hName? := some (← mkFreshUserName `hresult)}
  if args.isEmpty then return ← casesHyp g h
  let (s, _, next) ← g.generalizeHyp args #[h]
  casesHyp next (s.get h).fvarId!

end Simuliris.SimTactic
