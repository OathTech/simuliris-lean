/-
Copyright (c) Iris developers and Simuliris developers
Released under the BSD 3-Clause license as described in LICENSE.
Shared tactics for the proof modes in simuliris/theories at 669e5f6.

Environment handling adapts Iris/HeapLang/ProofMode.lean at dd3afcc7.
Copyright (c) The Iris-Lean Contributors. Original authors Fernando Leal and Klaus Kraßnitzer.
Released under Apache 2.0 as described in third_party/iris-lean/LICENSE.
-/
module

public import Simuliris.Simulation.Lifting
public meta import Lean.Elab.Tactic
public meta import Qq

/-! Judgment inspection and checked rule application shared by the three proof modes. -/

@[expose] public meta section

namespace Simuliris.SimTactic
open Lean Meta Elab Tactic Qq Iris Iris.ProofMode

/-- The four heads are intentionally distinguished even though value
simulation is defined in terms of expression simulation. -/
inductive Judgment where
  | simExpr | sim | target | source
  deriving BEq, Inhabited

def judgment? (goal : Expr) : Option Judgment :=
  let goal := goal.consumeMData.headBeta.consumeMData
  if goal.isAppOf ``SimE.simExpr then some .simExpr
  else if goal.isAppOf ``Sim.sim then some .sim
  else if goal.isAppOf ``targetRed then some .target
  else if goal.isAppOf ``sourceRed then some .source
  else none

def current : TacticM IrisGoal := do
  let (m, g) ← startProofMode (← getMainGoal)
  replaceMainGoal [m]
  return { g with goal := (← instantiateMVars g.goal).consumeMData.headBeta.consumeMData }

def expect (kind : Judgment) : TacticM IrisGoal := do
  let g ← current
  unless judgment? g.goal == some kind do
    throwError "unexpected simulation judgment {g.goal}"
  return g

/-- Preserve the named context when moving from a tactic lemma's plain
entailment to an Iris proof-mode goal. -/
def inProofMode (g : IrisGoal) (ty : Expr) (updated : Option (Name × IVarId) := none) : Expr :=
  if let some (_, _, Δ, goal) := parseEntails? ty then
    let env := match updated with
      | none => Δ
      | some (n, id) => mkApp Δ.appFn! (mkNameAnnotation (prop := g.prop) n id Δ.appArg!)
    mkApp4 (mkConst ``Entails' [g.u]) g.prop g.bi env goal.headBeta
  else ty

/-- Find the entry required by a splitting premise. Use the BI predicate
of the lemma itself, including its ghost names, fraction and lock state.
A spatial premise cannot select a persistent hypothesis. -/
def splitEntry (g : IrisGoal) (x : Expr) : MetaM (IrisGoal × Name × IVarId) := do
  let ty ← instantiateMVars (← inferType x)
  let rhs := ty.appArg!
  let R := rhs.appArg!
  let (p, P) := if R.isAppOf ``BI.intuitionisticallyIf then
      (R.appFn!.appArg!, R.appArg!) else (q(false), R)
  let some ((name, ivar), r) ← g.hyps.removeG true fun name id b Q => observing? do
      guard (← isDefEq p b)
      guard (← isDefEq P Q)
      return (name, id)
    | throwError "no matching hypothesis for {P}"
  unless ← isDefEq rhs.appFn!.appArg! r.hyps'.tm do
    throwError "inconsistent remainder when removing {name}"
  unless ← isDefEq ty (← inferType r.pf) do throwError "invalid split for {name}"
  x.mvarId!.assign r.pf
  return ({g with e := r.e', hyps := r.hyps'}, name, ivar)

/-- Apply a tactic lemma to the current judgment. Explicit inputs include
the selected context, lookup certificates and any equalities computed by
the tactic. Only explicit premises can become subgoals. -/
def applyRule (rule : Name) (inputs : List (Name × Expr) := [])
    (entries : List Name := []) (update := false) : TacticM Unit := withMainContext do
  let g ← current
  let m ← getMainGoal
  let f ← mkConstWithFreshMVarLevels rule
  let (xs, bis, concl) ← forallMetaTelescope (← inferType f)
  let mut inputs := (`Δ, g.hyps.tm) :: inputs
  for x in xs do
    let name := (← x.mvarId!.getDecl).userName
    if let some a := inputs.lookup name then
      unless ← isDefEq (← inferType x) (← inferType a) <&&> isDefEq x a do
        throwError "invalid argument {name} to {rule} (expected {← inferType x}, got {← inferType a})"
      inputs := inputs.filter fun p => p.1 != name
  unless inputs.isEmpty do throwError "unknown arguments to {rule}: {inputs.map Prod.fst}"
  unless ← isDefEq concl (← m.getType) do throwError "{rule} does not match {g.goal}"
  let mut rest := g
  let mut updated := none
  for name in entries do
    let some arg ← xs.findM? (fun x => return (← x.mvarId!.getDecl).userName == name)
      | throwError "missing split argument {name}"
    let (rest', n, id) ← splitEntry rest arg
    rest := rest'
    if update then updated := some (n, id)
  let mut next := #[]
  for x in xs, bi in bis do
    if ← x.mvarId!.isAssigned then continue
    let ty ← instantiateMVars (← inferType x)
    if bi.isInstImplicit then
      let inst ← Meta.synthInstance ty
      unless ← isDefEq x inst do throwError "could not instantiate {ty}"
    else if bi.isExplicit then
      let sub ← mkFreshExprSyntheticOpaqueMVar (inProofMode g ty updated) (← m.getTag)
      x.mvarId!.assign sub
      next := next.push sub.mvarId!
    else throwError "cannot infer {(← x.mvarId!.getDecl).userName} when applying {rule}"
  let pr ← instantiateMVars (mkAppN f xs)
  check pr
  unless ← m.checkedAssign pr do throwError "failed to apply {rule} to {g.goal}"
  replaceMainGoal next.toList

def absorbsUpdate (p : Expr) (k : Judgment) : Bool :=
  let p := p.headBeta.consumeMData
  p.isAppOf ``BUpd.bupd || judgment? p == some .sim || judgment? p == some .simExpr ||
    judgment? p == some k

/-- Run a caller's simplification tactic just on the expression. The
resulting equality is an explicit premise of the evaluation rule. -/
def evalExpr (e : Expr) (tac : Syntax) : TacticM (Expr × Expr) := do
  let out ← mkFreshExprMVar (← inferType e)
  let eq ← mkFreshExprSyntheticOpaqueMVar (← mkEq e out)
  let goals ← run eq.mvarId! do
    withoutRecover <| evalTactic tac
    unless (← getUnsolvedGoals).isEmpty do evalTactic (← `(tactic| rfl))
  unless goals.isEmpty do throwError "expression evaluation left unsolved goals for {e}"
  return (← instantiateMVars out, ← instantiateMVars eq)

def onContinuation (tac : TacticM Unit) : TacticM Unit := do
  let goals ← getGoals
  let some cont := goals.getLast? | throwError "missing continuation"
  setGoals [cont]
  tac
  setGoals (goals.dropLast ++ (← getGoals))

/-- The postcondition and the target and source terms of a simulation. -/
def simArgs (g : IrisGoal) : MetaM (Expr × Expr × Expr) := do
  match_expr g.goal with
  | SimE.simExpr _ _ _ _ post _ t s => return (post, t, s)
  | Sim.sim _ _ _ _ post _ t s => return (post, t, s)
  | _ => throwError "expected a simulation, got {g.goal}"

/-- The term and postcondition of either reduction judgment. -/
def redArgs (g : IrisGoal) : MetaM (Expr × Expr) := do
  match_expr g.goal with
  | targetRed _ _ _ _ _ _ e post => return (e, post)
  | sourceRed _ _ _ _ _ _ e _ post => return (e, post)
  | _ => throwError "expected a reduction, got {g.goal}"

def toSim (ofValue ofTarget ofSource : Name) : TacticM Unit := do
  match judgment? (← current).goal with
  | some .simExpr => pure ()
  | some .sim => applyRule ofValue
  | some .target => applyRule ofTarget
  | some .source => applyRule ofSource
  | none => throwError "expected a simulation or a reduction returning to a simulation"

def simExprEval (rule : Name) (tac : Syntax) : TacticM Unit := withMainContext do
  let (_, target, source) ← simArgs (← expect .simExpr)
  let (t, ht) ← evalExpr target tac
  let (s, hs) ← evalExpr source tac
  applyRule rule [(`eₜ', t), (`eₛ', s), (`ht, ht), (`hs, hs)]

def redExprEval (target source : Name) (k : Judgment) (tac : Syntax) : TacticM Unit :=
    withMainContext do
  let (term, _) ← redArgs (← expect k)
  let (e, h) ← evalExpr term tac
  if k == .target then applyRule target [(`eₜ', e), (`ht, h)]
  else applyRule source [(`eₛ', e), (`hs, h)]

def simValueHead (classify : Expr → MetaM (Option (Expr × Expr)))
    (apply : Expr → Expr → Bool → TacticM Unit) : TacticM Unit := withMainContext do
  let (post, target, source) ← simArgs (← expect .sim)
  let some (_, t) ← classify target | throwError "expected a result, got {target}"
  let some (_, u) ← classify source | throwError "expected a result, got {source}"
  apply t u (absorbsUpdate (mkApp2 post t u) .sim)

def redValueHead (k : Judgment) (classify : Expr → MetaM (Option (Expr × Expr))) (base noUpdate : Name) :
    TacticM Unit := withMainContext do
  let (e, post) ← redArgs (← expect k)
  let some (t, _) ← classify e | throwError "expected a result, got {e}"
  let rule := if absorbsUpdate (mkApp post t) k then noUpdate else base
  applyRule rule [(if k == .target then `eₜ else `eₛ, t)]

def simFinish (simplify : TacticM Unit) (ofExpr : Name) : TacticM Unit := do
  match judgment? (← current).goal with
  | some .simExpr =>
    simplify
    let (post, _, _) ← simArgs (← current)
    if post.consumeMData.isAppOf ``liftPost then applyRule ofExpr
  | some .sim => pure ()
  | _ => throwError "expected a simulation"

/-- Apply the safety implication while leaving the fact to the caller.
Its metavariable must be independent of the program and state binders. -/
def applySafety (lang : Q(Language.{0,0,0,0,0})) (toSim : TacticM Unit) : TacticM Unit :=
    withMainContext do
  let g ← current
  let source := judgment? g.goal == some .source
  let e : Q(Language.expr $lang) ← if source then do
      let (e, _) ← redArgs g
      pure e
    else do
      let (_, _, e) ← simArgs g
      pure e
  let φ ← mkFreshExprMVarQ q(Prop)
  let (hs, pending) ← ProofMode.synthInstance
    q(∀ P σ, SafeImplies (Λ := $lang) $φ P $e σ)
  unless pending.isEmpty do throwError "unresolved safety premises for {e}"
  let Λ ← Term.exprToSyntax lang
  let fact ← Term.exprToSyntax (← instantiateMVars φ)
  let proof ← Term.exprToSyntax (← instantiateMVars hs)
  if source then
    evalTactic (← `(tactic| iapply sourceRed_safe_implies (Λ := $Λ) $fact _ _ _ $proof))
  else
    toSim
    evalTactic (← `(tactic| iapply sim_safe_implies (Λ := $Λ) $fact _ _ _ _ $proof))

/-- Follow just the fields of the safety proof. Both cases and substitution
can rename dependent hypotheses, so carry their substitutions to the
remaining fields. Never split an unrelated disjunction in the caller. -/
partial def splitSafety (m : MVarId) (fields : List Expr) : MetaM (List MVarId) :=
    m.withContext do
  let h :: rest := fields | return [m]
  unless h.isFVar do return ← splitSafety m rest
  let ty ← instantiateMVars (← inferType h)
  if ty.isAppOf ``And || ty.isAppOf ``Or || ty.isAppOf ``Exists then
    let branches ← m.cases h.fvarId!
    return (← branches.toList.mapM fun sub =>
      splitSafety sub.mvarId (sub.fields.toList ++ rest.map sub.subst.apply)).flatten
  if ty.isAppOf ``Eq then
    -- An equation between two compound terms stays available to the proof.
    if let some (s, next) ← observing? (substEq m h.fvarId!) then
      return ← splitSafety next (rest.map s.apply)
  splitSafety m rest

def discrSource (lang : Q(Language.{0,0,0,0,0})) (toSim : TacticM Unit) : TacticM Unit := do
  applySafety lang toSim
  let name ← mkFreshUserName `hSafe
  let h := mkIdent name
  evalTactic (← `(tactic| iintro %$h:ident))
  let m ← getMainGoal
  let some decl := (← m.getDecl).lctx.findFromUserName? name
    | throwError "missing source safety fact"
  replaceMainGoal (← splitSafety m [decl.toExpr])

/-- Abstract just the holes introduced by the pattern, as in Lean's
`conv` pattern matcher. A program may contain a caller's unsolved goal. -/
def focusExpr (type : Expr) (stx : Syntax) : TacticM AbstractMVarsResult := withNewMCtxDepth do
  let (pat, _) ← elabTermWithHoles stx (some type) `focus (allowNaturalHoles := true)
  abstractMVars pat

/-- Match the pattern before committing to a decomposition. A failure in
the continuation causes the language's traversal to try the next candidate. -/
def atFocus {α : Type} (reshape : Expr → (Expr → Expr → TacticM α) → TacticM (Option α))
    (e : Expr) (pat : Option AbstractMVarsResult) (cont : Expr → Expr → TacticM α) : TacticM α := do
  let some r ← reshape e fun K t => do
    if let some p := pat then
      withNewMCtxDepth do
        let (_, _, pattern) ← openAbstractMVarsResult p
        guard (← isDefEq pattern t)
    cont K t
  | throwError "no suitable evaluation context in {e}"
  return r

abbrev Focus := Expr → Option AbstractMVarsResult → (Expr → Expr → TacticM Unit) → TacticM Unit

/-- An explicit rule may change the continuation even when the matched
expressions are already at the top of the evaluation contexts. -/
def bindSim (atFocus : Focus) (ft fs : AbstractMVarsResult)
    (bind : Expr → Expr → Expr → Expr → TacticM Unit) (skipEmpty := true) : TacticM Unit := do
  let (_, target, source) ← simArgs (← expect .simExpr)
  atFocus target ft fun Kt t =>
    atFocus source fs fun Ks u => do
      if skipEmpty && Kt.isAppOf ``List.nil && Ks.isAppOf ``List.nil then return
      bind Kt Ks t u

def reachFocus (atFocus : Focus)
    (exprSimp : TacticM (TSyntax `tactic)) (pattern : TacticM AbstractMVarsResult) (discard : Bool) :
    TacticM Unit := withMainContext do
  let m ← getMainGoal
  let_expr SafeReach lang prog term state post := ← instantiateMVars (← m.getType)
    | throwError "expected a SafeReach goal"
  let (rule, goal) ← if discard then do
      let_expr PostInEctx _ goal := post | throwError "expected a PostInEctx postcondition"
      pure (``fill_safe_reach, goal)
    else pure (``safe_reach_bind, post)
  atFocus term (← pattern) fun K e => do
    let pr := mkAppN (← mkConstWithFreshMVarLevels rule) #[lang, prog, e, state, goal, K]
    replaceMainGoal (← m.apply pr)
    unless discard do evalTactic (← exprSimp)

/-- Look for the reduct and any premises by proof-mode instance search.
Loop unrolling uses its explicit rule and bypasses this search. -/
def pureExec (lang : Q(Language.{0,0,0,0,0})) (t : Q(Language.expr $lang)) :
    TacticM (Expr × List MVarId) := do
  let φ ← mkFreshExprMVarQ q(Prop)
  let n ← mkFreshExprMVarQ q(Nat)
  let t' ← mkFreshExprMVarQ q(Language.expr $lang)
  let (hp, goals) ← ProofMode.synthInstance q(PureExec (Λ := $lang) $φ $n $t $t')
  return (hp, goals.toList)

/-- Conditions on a pure step can be conjunctions, or require either
operand of a comparison to be safe. Lean's `trivial` already handles
assumptions, reflexivity, decidable facts and conjunctions. -/
def solvePureSidecond : TacticM Unit := do
  evalTactic (← `(tactic| solve | trivial | left; trivial | right; trivial))

elab &"solve_pure_sidecond" : tactic => solvePureSidecond

/-- Discharge the side condition before committing to an automatic step.
An explicit step can instead leave that obligation with the caller. -/
def applyPure (rule : Name) (context : Name × Expr) (step : Expr × List MVarId)
    (automatic : Bool) (finish : TacticM Unit) : TacticM Unit := do
  let (hp, pending) := step
  let_expr PureExec _ φ _ before after := ← instantiateMVars (← inferType hp)
    | throwError "expected a pure step, got {hp}"
  let cond ← mkFreshExprSyntheticOpaqueMVar φ
  let solved ← observing? do
    let gs ← run cond.mvarId! (withoutRecover solvePureSidecond)
    guard gs.isEmpty
  let extras ← pending.filterM (fun m => return !(← m.isAssigned))
  if automatic then
    guard (solved.isSome && extras.isEmpty)
    -- PureExec permits a reflexive step. Let context search try a
    -- smaller redex instead of repeating the same step indefinitely.
    guard !(← withNewMCtxDepth (isDefEq before after))
  applyRule rule [context, (`hp, hp), (`hφ, cond)]
  finish
  let rest ← getGoals
  setGoals ((if solved.isNone then [cond.mvarId!] else []) ++ rest ++ extras)

def repeatPure (step finish : TacticM Unit) : TacticM Unit := do
  let some _ ← observing? step | return ← finish
  while (← observing? step).isSome do pure ()

/-- A side may be blocked or may already have reached its postcondition.
These are normal stopping points only when we started with a simulation
or reduction. -/
def simPures (pures : Judgment → TacticM Unit) (finish : TacticM Unit) : TacticM Unit := focus do
  let g ← current
  if (judgment? g.goal).isNone then throwError "expected a simulation or reduction, got {g.goal}"
  for action in [pures .target, pures .source, finish] do
    if (← getUnsolvedGoals).isEmpty then return
    discard <| observing? (withoutRecover action)

def finishRed (simplify result simFinish : TacticM Unit) : TacticM Unit := do
  simplify
  if let some _ ← observing? result then
    if let some .simExpr := judgment? (← current).goal then simFinish

end Simuliris.SimTactic
