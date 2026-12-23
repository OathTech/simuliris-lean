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

/-- Infer contexts from the selected fills and the two equations. This works
even if a local rule has already specialized one or both contexts. The
continuation must be the only remaining premise. -/
def applyBindRule (g : IrisGoal) (rule target source ht hs : Expr) : TacticM Unit := do
  let m ← getMainGoal
  -- Expose a local term's binders without unfolding the final entailment.
  let (xs, bis, concl) ← forallMetaTelescope (← whnf (← inferType rule))
  let h :: es :: et :: _ := xs.toList.reverse
    | throwError "expected two equations and a continuation for {rule}"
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
  let pr ← instantiateMVars (mkAppN rule xs)
  unless (← getMVarsNoDelayed pr).all (· == next.mvarId!) do
    throwError "extra premises for bind rule {rule}"
  check pr
  unless ← m.checkedAssign pr do throwError "failed to apply bind rule {rule}"
  replaceMainGoal [next.mvarId!]

/-- Keep the rule's pending instances separate from pattern elaboration
and simplification until the conclusion has determined their parameters. -/
def withBindRule (stx : Syntax) (k : Expr → TacticM Unit) : TacticM Unit :=
  withMainContext <| withoutRecover <| Term.withSynthesize do
    let rule ← elabTermForApply stx
    Term.withSynthesize (k rule)

end Simuliris
