/-
Copyright (c) std++ developers and contributors
Released under the BSD 3-Clause license as described in third_party/stdpp/LICENSE.
Adapted from stdpp/tactics.v:65–78 at 4bfcd9aa.
-/
module

public import Iris.ProofMode.SolveSideCondition
public meta import Qq

@[expose] public section

namespace Simuliris.Stdpp
open Iris.ProofMode

/-- A side condition which must be discharged during instance search. -/
@[ipm_class]
class TCFastDone (P : Prop) : Prop where
  tcFastDone : P

public meta section
open Lean Meta Qq

@[ipm_tactic_instance TCFastDone _]
def solveTCFastDone : SynthTactic := fun e => do
  let_expr TCFastDone P := e | return .continue
  let P : Q(Prop) ← instantiateMVars P
  if P.getAppFn.isMVar then return .continue
  -- A matching hypothesis may prove an order constraint, but must
  -- never choose the order by assigning an input metavariable.
  let some pf ← observing? <| withNewMCtxDepth do
    let g ← mkFreshExprSyntheticOpaqueMVar P
    let gs ← runTacticOn g.mvarId! (← `(tactic| first
      | assumption
      | symm; assumption
      | apply Ne.symm; assumption
      | rfl))
    unless gs.isEmpty do failure
    instantiateMVars g
  | return .continue
  let pf : Q($P) := pf
  return .success q(TCFastDone.mk $pf)

end

end Simuliris.Stdpp
