/-
Copyright (c) Iris developers and Simuliris developers
Released under the BSD 3-Clause license as described in LICENSE.
-/
module

public import Iris.ProofMode
public meta import Lean.Elab.Tactic

/-! Shared rule application for the two borrow models' `sim_bind_core`. -/

@[expose] public meta section

namespace Simuliris
open Lean Meta Elab Tactic Iris.ProofMode

/-- Match the conclusion with the selected fills, then discharge the two
equations in order. Leave just the continuation in proof mode. -/
def applyBindRule (g : IrisGoal) (rule kt ks target source ht hs : Expr) : TacticM Unit := do
  let m ← getMainGoal
  -- Expose a local term's binders without unfolding the final entailment.
  let (xs, bis, concl) ← forallMetaTelescope (← whnf (← inferType rule))
  let h :: es :: et :: _ := xs.toList.reverse
    | throwError "expected two equations and a continuation for {rule}"
  let app := mkAppN rule xs
  setBindContexts app kt ks
  let goal := mkApp2 g.goal.appFn!.appFn! target source
  unless ← isDefEq concl (IrisGoal.toExpr {g with goal}) <&&> isDefEq concl (← m.getType) do
    throwError "bind rule {rule} does not match {g.goal}"
  for eq in [et, es], proof in [ht, hs] do
    unless ← isDefEq (← inferType eq) (← inferType proof) <&&> isDefEq eq proof do
      throwError "cannot prove bind equation {← inferType eq} for {rule}"
  postprocessAppMVars `sim_bind_base m xs bis
  let some (_, _, Δ, body) := parseEntails? (← instantiateMVars (← inferType h))
    | throwError "expected an entailment for the continuation of {rule}"
  let next ← mkFreshExprSyntheticOpaqueMVar
    (mkApp4 (mkConst ``Entails' [g.u]) g.prop g.bi Δ body.headBeta) (← m.getTag)
  unless ← isDefEq h next do throwError "cannot construct continuation for {rule}"
  let pr ← instantiateMVars app
  unless (← getMVarsNoDelayed pr).all (· == next.mvarId!) do
    throwError "extra premises for bind rule {rule}"
  check pr
  unless ← m.checkedAssign pr do throwError "failed to apply bind rule {rule}"
  replaceMainGoal [next.mvarId!]
where
  /-- Rocq applies the rule to the target context first, then the source
  context. Lean may already have inserted metavariables for these arguments
  when elaborating a partial application. Inspect the whole application so
  that both forms respect their order, independently of binder names. -/
  setBindContexts (app kt ks : Expr) : MetaM Unit := do
    let ty ← inferType kt
    let contexts ← app.getAppArgs.filterM fun x =>
      withoutModifyingState <| withReducible <| do isDefEq (← inferType x) ty
    let s :: t :: _ := contexts.toList.reverse
      | throwError "expected a bind rule taking two evaluation contexts"
    unless ← isDefEq t kt <&&> isDefEq s ks do
      throwError "incompatible evaluation contexts for the bind rule"

/-- Keep the rule's pending instances separate from pattern elaboration
and simplification until the conclusion has determined their parameters. -/
def withBindRule (stx : Syntax) (k : Expr → TacticM Unit) : TacticM Unit :=
  withMainContext <| withoutRecover <| Term.withSynthesize do
    let rule ← elabTermForApply stx
    Term.withSynthesize (k rule)

end Simuliris
