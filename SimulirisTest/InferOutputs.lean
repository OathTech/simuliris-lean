module

import Simuliris.Simulation.Lifting
public meta import Lean.Elab.Tactic
public meta import Iris.ProofMode.SynthInstance

namespace Simuliris.Test
open Lean Meta Elab Tactic

/-- Run proof-mode search without revealing the expected outputs. A safety
fact must be independent of any quantified program and state. Compare the
inferred result with the whole expected type only after search finishes. -/
scoped elab "infer_outputs" : tactic => withMainContext do
  let expected ← getMainTarget
  let fact ← mkFreshExprMVar (mkSort .zero)
  let query ← forallTelescope expected fun xs ty => do
    let head := ty.getAppFn
    match_expr ty with
    | SafeImplies lang _ prog term state =>
      mkForallFVars xs (mkApp5 head lang fact prog term state)
    | PureExec lang _ _ term _ =>
      let steps ← mkFreshExprMVar (mkConst ``Nat)
      let result ← mkFreshExprMVar (← inferType term)
      mkForallFVars xs (mkApp5 head lang fact steps term result)
    | _ => throwError "expected SafeImplies or PureExec, got {ty}"
  let (pr, pending) ← Iris.ProofMode.synthInstance query
  unless pending.isEmpty do throwError "unexpected pending goals"
  let inferred ← instantiateMVars (← inferType pr)
  if inferred.hasExprMVar then throwError "incomplete inference {inferred}"
  unless ← isDefEq inferred expected do throwError "wrong inferred result {inferred}"
  closeMainGoal `infer_outputs pr

end Simuliris.Test
