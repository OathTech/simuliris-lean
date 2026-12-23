/-
Copyright (c) Iris developers and Simuliris developers
Released under the BSD 3-Clause license as described in LICENSE.
Logical-relation tactics for the proof modes in simuliris/theories at 669e5f6.
-/
module

public import Simuliris.Iris.SimProof
public import Simuliris.Simulation.GenLogRel

/-! Closing substitutions for the three language proof modes. -/

@[expose] public meta section

namespace Simuliris.SimTactic
open Lean Meta Elab Tactic Qq Iris Iris.ProofMode

/-- Read the names in reverse order. Reverting successive pairs of related
values puts the last pair on the outside of the resulting proposition. -/
def reverseNames (names : Q(List Simuliris.Ident)) : MetaM (List Expr) := do
  let mut xs := names
  let mut rev := []
  repeat
    let xs' ← whnf xs
    match_expr xs' with
    | List.nil _ => return rev
    | List.cons _ x rest =>
      rev := x :: rev
      xs := rest
    | _ => throwError "could not compute free variables from {names}"

/-- Reveal borrow-language expressions, lists of branches and binders.
Preserve named identifiers for proof-mode matching and leave scalar
arguments and symbolic results alone. -/
def exposeBorrowExpr (exprType : Name) (p : Expr) : MetaM Expr :=
  Meta.transform p (skipConstInApp := true) (pre := fun e => do
    let ty ← whnf (← inferType e)
    let elem ← if ty.isAppOf ``List then whnf ty.appArg! else pure ty
    if ty.isAppOf ``List && elem.isConstOf ``UInt8 then
      if e.isAppOf ``Simuliris.Ident.ofString then return .done e
      if let some v ← unfoldDefinition? e then return .visit v
      return .done e
    unless elem.isConstOf exprType || ty.isConstOf ``Simuliris.Binder do
      return .done e
    let v ← whnf e
    unless ← isConstructorApp v do return .done e
    return .continue (some v))

/-- Unfold a language-specific relation just far enough to reach the
common judgment and prepare the two programs for substitution. -/
def logRelTerms (expose : Expr → MetaM Expr) : TacticM (Expr × Expr) := do
  let g ← current
  let some goal ← whnfUntil g.goal ``genLogRel | throwError "expected a logical relation"
  let_expr genLogRel _ _ _ _ _ _ _ _ t u := goal | throwError "incomplete logical relation"
  let t ← expose t
  let u ← expose u
  let goal := mkApp2 goal.appFn!.appFn! t u
  replaceMainGoal [← (← getMainGoal).change (IrisGoal.toExpr {g with e := _, goal})]
  return (t, u)

/-- Introduce a related pair for each free name. The language supplies a
self-related witness, its proof, and its singleton substitution lemma. -/
def logRelSubstL (xs : List Expr) (cont : TacticM Unit) (witness : Term) (singleton : Name)
    (prove : TacticM Unit) : TacticM Unit := do
  match xs with
  | [] => cont
  | x :: rest => withMainContext do
    let_expr genLogRel _ _ _ _ lang _ vr _ _ _ := (← current).goal
      | throwError "expected a logical relation"
    let Λ ← Term.exprToSyntax lang
    let vr ← Term.exprToSyntax vr
    let name ← Term.exprToSyntax x
    evalTactic (← `(tactic| iapply genLogRel_subst (Λ := $Λ) $vr _ $name _ _ $witness $$ []))
    focus do
      prove
      done
    let vt := mkIdent (← mkFreshUserName `vₜ)
    let vs := mkIdent (← mkFreshUserName `vₛ)
    let h := mkIdent (← mkFreshUserName `H)
    evalTactic (← `(tactic| iintro !> %$vt:ident %$vs:ident #$h:ident))
    evalTactic (← `(tactic| simp only [$(mkIdent singleton):ident]))
    let revertPair := do
      cont
      evalTactic (← `(tactic| irevert %$vt:ident %$vs:ident $h:ident))
    logRelSubstL rest revertPair witness singleton prove

/-- The computed name list is a heuristic. Prove that both programs are
closed before moving from the logical relation to simulation. -/
def closeLogRel (freeVars : Expr) (emptyUnion : Name) (solve : TacticM Unit) :
    TacticM Unit := withMainContext do
  let_expr genLogRel _ _ _ _ lang _ _ _ t u := (← current).goal
    | throwError "expected a logical relation"
  let closed := fun (e : Expr) => do
    let h ← mkFreshExprSyntheticOpaqueMVar (← mkEq (mkApp freeVars e) q((∅ : GSet Simuliris.Ident)))
    let [] ← run h.mvarId! (withoutRecover solve) | throwError "unresolved closure goal for {e}"
    Term.exprToSyntax (← instantiateMVars h)
  let Λ ← Term.exprToSyntax lang
  let ht ← closed t
  let hu ← closed u
  evalTactic (← `(tactic| iapply (genLogRel_closed (Λ := $Λ) _ _ _ _
    ($(mkIdent emptyUnion):ident $ht $hu)).mpr))

end Simuliris.SimTactic
