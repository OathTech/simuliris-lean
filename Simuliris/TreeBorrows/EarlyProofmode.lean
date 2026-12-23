/-
Copyright (c) Iris developers and Simuliris developers
Released under the BSD 3-Clause license as described in LICENSE.
Port of simuliris/theories/tree_borrows/early_proofmode.v at 669e5f6.

Environment handling adapts Iris/HeapLang/ProofMode.lean at dd3afcc7.
Copyright (c) The Iris-Lean Contributors. Original authors Fernando Leal and Klaus Kraßnitzer.
Released under Apache 2.0 as described in third_party/iris-lean/LICENSE.
-/
module

public import Simuliris.Iris.BindRule
public import Simuliris.Simulation.Slsls
public import Simuliris.Simulation.Lifting
public import Simuliris.Simulation.Language
public import Simuliris.TreeBorrows.Tactics
public import Simuliris.TreeBorrows.Notation
public import Simuliris.BaseLogic.GenSimHeap
public import Simuliris.BaseLogic.GenSimProg
public import Simuliris.TreeBorrows.Defs
public import Simuliris.TreeBorrows.LogicalState
public import Simuliris.TreeBorrows.ClassInstances
public meta import Lean.Elab.Tactic

/-! Tree Borrows proof-mode rules and tactics. -/

@[expose] public section

namespace Simuliris.TreeBorrows
open BorLang Iris Iris.BI

section Sim
variable {GF : BundledGFunctors} [SBorGS GF]
local stepindex Nat
local bi (IProp GF)

local notation "tred" => targetRed (Λ := borLang)
local notation "sred" => sourceRed (Λ := borLang)
local notation "simE" => simExpr (Λ := borLang)
local notation "simV" => sim (Λ := borLang)

@[rocq_alias simuliris.tree_borrows.early_proofmode.sim_value_result]
theorem sim_value_result (vₜ vₛ : Value) (Φ : Result → Result → IProp GF) (π : ThreadId) :
    ⊢ Φ (.val vₜ) (.val vₛ) -∗ simV Φ π (.val vₜ) (.val vₛ) := by
  iintro H
  dsimp only [sim, simStutter, simDef]
  iapply simExpr_base (Λ := borLang)
  unfold liftPost
  iexists Result.val vₜ, Result.val vₛ
  iframe H
  isplit <;> exact pure_intro rfl

@[rocq_alias simuliris.tree_borrows.early_proofmode.sim_place_result]
theorem sim_place_result (lₜ : Loc) (tₜ : Tag) (Tₜ : Nat) (lₛ : Loc) (tₛ : Tag) (Tₛ : Nat)
    (Φ : Result → Result → IProp GF) (π : ThreadId) :
    ⊢ Φ (.place lₜ tₜ Tₜ) (.place lₛ tₛ Tₛ) -∗ simV Φ π (.place lₜ tₜ Tₜ) (.place lₛ tₛ Tₛ) := by
  iintro H
  dsimp only [sim, simStutter, simDef]
  iapply simExpr_base (Λ := borLang)
  unfold liftPost
  iexists Result.place lₜ tₜ Tₜ, Result.place lₛ tₛ Tₛ
  iframe H
  isplit <;> exact pure_intro rfl

@[rocq_alias simuliris.tree_borrows.early_proofmode.sim_result]
theorem sim_result (rₜ rₛ : Result) (Φ : Result → Result → IProp GF) (π : ThreadId) :
    ⊢ Φ rₜ rₛ -∗ simV Φ π (ofResult rₜ) (ofResult rₛ) := by
  iintro H
  dsimp only [sim, simStutter, simDef]
  iapply simExpr_base (Λ := borLang)
  ihave Hv := liftPost_val (Λ := borLang) $$ H
  dsimp only [ofVal, BorLang.ofClass]
  iexact Hv

@[rocq_alias simuliris.tree_borrows.early_proofmode.tac_sim_expr_eval]
theorem tac_sim_expr_eval {Δ : IProp GF} {Φ : Expr → Expr → IProp GF}
    {eₜ eₜ' eₛ eₛ' : Expr} {π : ThreadId}
    (ht : let eₜ'' := eₜ'; eₜ = eₜ'') (hs : let eₛ'' := eₛ'; eₛ = eₛ'')
    (h : Δ ⊢ simE Φ π eₜ' eₛ') :
    Δ ⊢ simE Φ π eₜ eₛ := by
  subst eₜ eₛ
  exact h

@[rocq_alias simuliris.tree_borrows.early_proofmode.tac_target_red_expr_eval]
theorem tac_target_red_expr_eval {Δ : IProp GF} {Ψ : Expr → IProp GF} {eₜ eₜ' : Expr}
    (ht : let eₜ'' := eₜ'; eₜ = eₜ'') (h : Δ ⊢ tred eₜ' Ψ) : Δ ⊢ tred eₜ Ψ := by
  subst eₜ
  exact h

@[rocq_alias simuliris.tree_borrows.early_proofmode.tac_source_red_expr_eval]
theorem tac_source_red_expr_eval {Δ : IProp GF} {Ψ : Expr → IProp GF} {eₛ eₛ' : Expr} {π : ThreadId}
    (hs : let eₛ'' := eₛ'; eₛ = eₛ'') (h : Δ ⊢ sred eₛ' π Ψ) : Δ ⊢ sred eₛ π Ψ := by
  subst eₛ
  exact h

@[rocq_alias simuliris.tree_borrows.early_proofmode.tac_target_red_pure]
theorem tac_target_red_pure {Δ : IProp GF} {n : Nat} {eₜ eₜ' : Expr} {Kₜ : Ectx}
    {Ψ : Expr → IProp GF} {φ : Prop} (hp : PureExec (Λ := borLang) φ n eₜ eₜ') (hφ : φ)
    (h : Δ ⊢ tred (fill Kₜ eₜ') Ψ) : Δ ⊢ tred (fill Kₜ eₜ) Ψ :=
  h.trans (targetRed_lift_pure (Λ := borLang) Ψ n _ _ φ (pure_exec_ctx Kₜ φ n _ _ hp) hφ)

@[rocq_alias simuliris.tree_borrows.early_proofmode.tac_source_red_pure]
theorem tac_source_red_pure {Δ : IProp GF} {n : Nat} {eₛ eₛ' : Expr} {Kₛ : Ectx}
    {Ψ : Expr → IProp GF} {π : ThreadId} {φ : Prop} (hp : PureExec (Λ := borLang) φ n eₛ eₛ') (hφ : φ)
    (h : Δ ⊢ sred (fill Kₛ eₛ') π Ψ) : Δ ⊢ sred (fill Kₛ eₛ) π Ψ :=
  h.trans (sourceRed_lift_pure (Λ := borLang) π Ψ n _ _ φ (pure_exec_ctx Kₛ φ n _ _ hp) hφ)

@[rocq_alias simuliris.tree_borrows.early_proofmode.tac_target_red_base]
theorem tac_target_red_base {eₜ : Expr} {Ψ : Expr → IProp GF} {Δ : IProp GF}
    (h : Δ ⊢ |==> Ψ eₜ) : Δ ⊢ tred eₜ Ψ :=
  h.trans (targetRed_base (Λ := borLang) Ψ eₜ)

@[rocq_alias simuliris.tree_borrows.early_proofmode.tac_target_red_base_no_bupd]
theorem tac_target_red_base_no_bupd {eₜ : Expr} {Ψ : Expr → IProp GF} {Δ : IProp GF}
    (h : Δ ⊢ Ψ eₜ) : Δ ⊢ tred eₜ Ψ :=
  h.trans (bupd_intro.trans (targetRed_base (Λ := borLang) Ψ eₜ))

@[rocq_alias simuliris.tree_borrows.early_proofmode.tac_source_red_base]
theorem tac_source_red_base {eₛ : Expr} {Ψ : Expr → IProp GF} {Δ : IProp GF} {π : ThreadId}
    (h : Δ ⊢ |==> Ψ eₛ) : Δ ⊢ sred eₛ π Ψ :=
  h.trans (sourceRed_base (Λ := borLang) Ψ eₛ π)

@[rocq_alias simuliris.tree_borrows.early_proofmode.tac_source_red_base_no_bupd]
theorem tac_source_red_base_no_bupd {eₛ : Expr} {Ψ : Expr → IProp GF} {Δ : IProp GF} {π : ThreadId}
    (h : Δ ⊢ Ψ eₛ) : Δ ⊢ sred eₛ π Ψ :=
  h.trans (bupd_intro.trans (sourceRed_base (Λ := borLang) Ψ eₛ π))

@[rocq_alias simuliris.tree_borrows.early_proofmode.tac_sim_value]
theorem tac_sim_value {vₜ vₛ : Value}
    {Φ : Result → Result → IProp GF} {Δ : IProp GF} {π : ThreadId}
    (h : Δ ⊢ |==> Φ (.val vₜ) (.val vₛ)) :
    Δ ⊢ simV Φ π (.val vₜ) (.val vₛ) :=
  h.trans ((wand_entails (sim_value_result vₜ vₛ (fun v w => iprop(|==> Φ v w)) π)).trans
    (sim_bupd (Λ := borLang) Φ π _ _))

@[rocq_alias simuliris.tree_borrows.early_proofmode.tac_sim_value_no_bupd]
theorem tac_sim_value_no_bupd {vₜ vₛ : Value}
    {Φ : Result → Result → IProp GF} {Δ : IProp GF} {π : ThreadId}
    (h : Δ ⊢ Φ (.val vₜ) (.val vₛ)) :
    Δ ⊢ simV Φ π (.val vₜ) (.val vₛ) :=
  h.trans (wand_entails (sim_value_result vₜ vₛ Φ π))

@[rocq_alias simuliris.tree_borrows.early_proofmode.tac_sim_place]
theorem tac_sim_place {lₜ lₛ : Loc} {tₜ tₛ : Tag} {Tₜ Tₛ : Nat}
    {Φ : Result → Result → IProp GF} {Δ : IProp GF} {π : ThreadId}
    (h : Δ ⊢ |==> Φ (.place lₜ tₜ Tₜ) (.place lₛ tₛ Tₛ)) :
    Δ ⊢ simV Φ π (.place lₜ tₜ Tₜ) (.place lₛ tₛ Tₛ) :=
  h.trans ((wand_entails (sim_place_result lₜ tₜ Tₜ lₛ tₛ Tₛ (fun v w => iprop(|==> Φ v w)) π)).trans
    (sim_bupd (Λ := borLang) Φ π _ _))

@[rocq_alias simuliris.tree_borrows.early_proofmode.tac_sim_place_no_bupd]
theorem tac_sim_place_no_bupd {lₜ lₛ : Loc} {tₜ tₛ : Tag} {Tₜ Tₛ : Nat}
    {Φ : Result → Result → IProp GF} {Δ : IProp GF} {π : ThreadId}
    (h : Δ ⊢ Φ (.place lₜ tₜ Tₜ) (.place lₛ tₛ Tₛ)) :
    Δ ⊢ simV Φ π (.place lₜ tₜ Tₜ) (.place lₛ tₛ Tₛ) :=
  h.trans (wand_entails (sim_place_result lₜ tₜ Tₜ lₛ tₛ Tₛ Φ π))

@[rocq_alias simuliris.tree_borrows.early_proofmode.tac_sim_result]
theorem tac_sim_result {vₜ vₛ : Result}
    {Φ : Result → Result → IProp GF} {Δ : IProp GF} {π : ThreadId}
    (h : Δ ⊢ |==> Φ vₜ vₛ) :
    Δ ⊢ simV Φ π (ofResult vₜ) (ofResult vₛ) :=
  h.trans ((wand_entails (sim_result vₜ vₛ (fun v w => iprop(|==> Φ v w)) π)).trans
    (sim_bupd (Λ := borLang) Φ π _ _))

@[rocq_alias simuliris.tree_borrows.early_proofmode.tac_sim_result_no_bupd]
theorem tac_sim_result_no_bupd {vₜ vₛ : Result}
    {Φ : Result → Result → IProp GF} {Δ : IProp GF} {π : ThreadId}
    (h : Δ ⊢ Φ vₜ vₛ) :
    Δ ⊢ simV Φ π (ofResult vₜ) (ofResult vₛ) :=
  h.trans (wand_entails (sim_result vₜ vₛ Φ π))

@[rocq_alias simuliris.tree_borrows.early_proofmode.tac_sim_bind_val]
theorem tac_sim_bind_val {Kₜ Kₛ : Ectx} {Δ : IProp GF} {Φ : Expr → Expr → IProp GF}
    {eₜ : Expr} {fₜ : Expr → Expr} {eₛ : Expr} {fₛ : Expr → Expr} {π : ThreadId}
    (ht : fₜ = fun t => fill Kₜ t) (hs : fₛ = fun u => fill Kₛ u)
    (h : Δ ⊢ simV (fun t u => simE Φ π (fₜ (ofResult t)) (fₛ (ofResult u))) π eₜ eₛ) :
    Δ ⊢ simE Φ π (fill Kₜ eₜ) (fill Kₛ eₛ) := by
  subst fₜ fₛ
  exact h.trans (sim_bind (Λ := borLang) eₜ eₛ Kₜ Kₛ Φ π)

@[rocq_alias simuliris.tree_borrows.early_proofmode.tac_sim_bind]
theorem tac_sim_bind {Kₜ Kₛ : Ectx} {Δ : IProp GF} {Φ : Expr → Expr → IProp GF}
    {eₜ : Expr} {fₜ : Expr → Expr} {eₛ : Expr} {fₛ : Expr → Expr} {π : ThreadId}
    (ht : fₜ = fun t => fill Kₜ t) (hs : fₛ = fun u => fill Kₛ u)
    (h : Δ ⊢ simE (fun t u => simE Φ π (fₜ t) (fₛ u)) π eₜ eₛ) :
    Δ ⊢ simE Φ π (fill Kₜ eₜ) (fill Kₛ eₛ) := by
  subst fₜ fₛ
  exact h.trans (simExpr_bind (Λ := borLang) Kₜ Kₛ eₜ eₛ Φ π)

@[rocq_alias simuliris.tree_borrows.early_proofmode.tac_target_red_bind]
theorem tac_target_red_bind {Kₜ : Ectx} {eₜ : Expr} {fₜ : Expr → Expr}
    {Ψ : Expr → IProp GF} {Δ : IProp GF} (ht : fₜ = fun t => fill Kₜ t)
    (h : Δ ⊢ tred eₜ (fun t => tred (fₜ t) Ψ)) : Δ ⊢ tred (fill Kₜ eₜ) Ψ := by
  subst fₜ
  exact h.trans (targetRed_bind (Λ := borLang) eₜ Kₜ Ψ)

@[rocq_alias simuliris.tree_borrows.early_proofmode.tac_source_red_bind]
theorem tac_source_red_bind {Kₛ : Ectx} {eₛ : Expr} {fₛ : Expr → Expr}
    {Ψ : Expr → IProp GF} {Δ : IProp GF} {π : ThreadId} (hs : fₛ = fun u => fill Kₛ u)
    (h : Δ ⊢ sred eₛ π (fun u => sred (fₛ u) π Ψ)) : Δ ⊢ sred (fill Kₛ eₛ) π Ψ := by
  subst fₛ
  exact h.trans (sourceRed_bind (Λ := borLang) eₛ Kₛ π Ψ)

@[rocq_alias simuliris.tree_borrows.early_proofmode.tac_to_target]
theorem tac_to_target {Δ : IProp GF} {eₜ eₛ : Expr} {Φ : Expr → Expr → IProp GF} {π : ThreadId}
    (h : Δ ⊢ tred eₜ (fun t => simE Φ π t eₛ)) :
    Δ ⊢ simE Φ π eₜ eₛ :=
  h.trans (targetRed_simExpr (Λ := borLang) eₛ eₜ Φ π)

@[rocq_alias simuliris.tree_borrows.early_proofmode.tac_to_source]
theorem tac_to_source {Δ : IProp GF} {eₜ eₛ : Expr} {Φ : Expr → Expr → IProp GF} {π : ThreadId}
    (h : Δ ⊢ sred eₛ π (fun u => simE Φ π eₜ u)) :
    Δ ⊢ simE Φ π eₜ eₛ :=
  h.trans (sourceRed_simExpr (Λ := borLang) eₛ eₜ Φ π)

@[rocq_alias simuliris.tree_borrows.early_proofmode.tac_target_to_sim]
theorem tac_target_to_sim {Δ : IProp GF} {eₜ eₛ : Expr} {Φ : Expr → Expr → IProp GF} {π : ThreadId}
    (h : Δ ⊢ simE Φ π eₜ eₛ) :
    Δ ⊢ tred eₜ (fun t => simE Φ π t eₛ) :=
  h.trans (bupd_intro.trans (targetRed_base (Λ := borLang)
    (fun t => simE Φ π t eₛ) eₜ))

@[rocq_alias simuliris.tree_borrows.early_proofmode.tac_source_to_sim]
theorem tac_source_to_sim {Δ : IProp GF} {eₜ eₛ : Expr} {Φ : Expr → Expr → IProp GF} {π : ThreadId}
    (h : Δ ⊢ simE Φ π eₜ eₛ) :
    Δ ⊢ sred eₛ π (fun u => simE Φ π eₜ u) :=
  h.trans (bupd_intro.trans (sourceRed_base (Λ := borLang)
    (fun u => simE Φ π eₜ u) eₛ π))

@[rocq_alias simuliris.tree_borrows.early_proofmode.tac_sim_expr_to_sim]
theorem tac_sim_expr_to_sim {Δ : IProp GF} {eₜ eₛ : Expr} {Φ : Result → Result → IProp GF} {π : ThreadId}
    (h : Δ ⊢ simV Φ π eₜ eₛ) : Δ ⊢ simE (liftPost (Λ := borLang) Φ) π eₜ eₛ := h

@[rocq_alias simuliris.tree_borrows.early_proofmode.tac_sim_to_sim_expr]
theorem tac_sim_to_sim_expr {Δ : IProp GF} {eₜ eₛ : Expr} {Φ : Result → Result → IProp GF} {π : ThreadId}
    (h : Δ ⊢ simE (liftPost (Λ := borLang) Φ) π eₜ eₛ) : Δ ⊢ simV Φ π eₜ eₛ := h

end Sim

end Simuliris.TreeBorrows

namespace Simuliris.TreeBorrows.SimProof

-- Keep a variable binder abstract so subst'_substMap can rewrite it.
theorem subst'_named (x : Ident) (e : Expr) : subst' (.named x) e = subst x e := rfl
theorem subst'_anon (e : Expr) : subst' .anon e = id := rfl

meta section
open Lean Meta Elab Tactic Qq Iris Iris.ProofMode

/-- The four heads are intentionally distinguished even though value
simulation is defined in terms of expression simulation. -/
inductive Judgment where
  | simExpr | sim | target | source
  deriving BEq, Inhabited

def judgment? (goal : Lean.Expr) : Option Judgment :=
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
    throwError "unexpected TreeBorrows judgment {g.goal}"
  return g

def inProofMode (g : IrisGoal) (ty : Lean.Expr) : Lean.Expr :=
  if let some (_, _, Δ, goal) := parseEntails? ty then
    mkApp4 (mkConst ``Entails' [g.u]) g.prop g.bi Δ goal.headBeta
  else ty

/-- Match a tactic lemma against the current judgment, keeping the
named hypotheses and exposing only its explicit premises. -/
def applyRule (rule : Name) (inputs : List (Name × Lean.Expr) := []) : TacticM Unit := withMainContext do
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
  let mut next := #[]
  for x in xs, bi in bis do
    if ← x.mvarId!.isAssigned then continue
    let ty ← instantiateMVars (← inferType x)
    if bi.isInstImplicit then
      let inst ← Meta.synthInstance ty
      unless ← isDefEq x inst do throwError "could not instantiate {ty}"
    else if bi.isExplicit then
      let sub ← mkFreshExprSyntheticOpaqueMVar (inProofMode g ty) (← m.getTag)
      x.mvarId!.assign sub
      next := next.push sub.mvarId!
    else throwError "cannot infer {(← x.mvarId!.getDecl).userName} when applying {rule}"
  let pr ← instantiateMVars (mkAppN f xs)
  check pr
  unless ← m.checkedAssign pr do throwError "failed to apply {rule} to {g.goal}"
  replaceMainGoal next.toList

@[rocq_alias simuliris.tree_borrows.early_proofmode.to_sim]
def toSim : TacticM Unit := do
  let g ← current
  match judgment? g.goal with
  | some .simExpr => pure ()
  | some .sim => applyRule ``tac_sim_to_sim_expr
  | some .target => applyRule ``tac_target_to_sim
  | some .source => applyRule ``tac_source_to_sim
  | none => throwError "expected a simulation or a reduction returning to a simulation"

scoped elab (priority := high) &"to_sim" : tactic => toSim

@[rocq_alias simuliris.tree_borrows.early_proofmode.to_target]
def toTarget : TacticM Unit := do
  unless judgment? (← current).goal == some .target do
    toSim
    applyRule ``tac_to_target

scoped elab (priority := high) &"to_target" : tactic => toTarget

@[rocq_alias simuliris.tree_borrows.early_proofmode.to_source]
def toSource : TacticM Unit := do
  unless judgment? (← current).goal == some .source do
    toSim
    applyRule ``tac_to_source

scoped elab (priority := high) &"to_source" : tactic => toSource

def absorbsUpdate (p : Lean.Expr) (k : Judgment) : Bool :=
  let p := p.headBeta.consumeMData
  p.isAppOf ``BUpd.bupd || judgment? p == some .sim || judgment? p == some .simExpr ||
    judgment? p == some k


@[rocq_alias simuliris.tree_borrows.early_proofmode.sim_result_head]
def simResultHead : TacticM Unit := withMainContext do
  let g ← expect .sim
  let args := g.goal.getAppArgs
  let t := args[6]!.consumeMData
  let u := args[7]!.consumeMData
  if t.isAppOf ``ofResult && u.isAppOf ``ofResult then
    let rule := if absorbsUpdate (mkApp2 args[4]! t.appArg! u.appArg!) .sim then
      ``tac_sim_result_no_bupd else ``tac_sim_result
    applyRule rule [(`vₜ, t.appArg!), (`vₛ, u.appArg!)]
  else
    let t ← whnf t
    let u ← whnf u
    if t.isAppOf ``TreeBorrows.Expr.val && u.isAppOf ``TreeBorrows.Expr.val then
      let vt := mkApp (mkConst ``Result.val) t.appArg!
      let vs := mkApp (mkConst ``Result.val) u.appArg!
      let rule := if absorbsUpdate (mkApp2 args[4]! vt vs) .sim then
        ``tac_sim_value_no_bupd else ``tac_sim_value
      applyRule rule [(`vₜ, t.appArg!), (`vₛ, u.appArg!)]
    else if t.isAppOf ``TreeBorrows.Expr.place && u.isAppOf ``TreeBorrows.Expr.place then
      let vt := mkAppN (mkConst ``Result.place) t.getAppArgs
      let vs := mkAppN (mkConst ``Result.place) u.getAppArgs
      applyRule (if absorbsUpdate (mkApp2 args[4]! vt vs) .sim then
        ``tac_sim_place_no_bupd else ``tac_sim_place)
    else throwError "expected two values, places or ofResult expressions"

scoped elab (priority := high) &"sim_result_head" : tactic => simResultHead

/-- Run a caller's simplification tactic just on the expression. The
resulting equality is an explicit premise of the evaluation rule. -/
def evalExpr (e : Lean.Expr) (tac : Syntax) : TacticM (Lean.Expr × Lean.Expr) := do
  let out ← mkFreshExprMVar (← inferType e)
  let eq ← mkFreshExprSyntheticOpaqueMVar (← mkEq e out)
  let goals ← run eq.mvarId! do
    withoutRecover <| evalTactic tac
    unless (← getUnsolvedGoals).isEmpty do evalTactic (← `(tactic| rfl))
  unless goals.isEmpty do throwError "expression evaluation left unsolved goals for {e}"
  return (← instantiateMVars out, ← instantiateMVars eq)

def exprSimp : TacticM (TSyntax `tactic) :=
  `(tactic| simp (config := { failIfUnchanged := false, decide := true }) only
    [TreeBorrows.fill, List.foldl_cons, List.foldl_nil, flip, TreeBorrows.fillItem,
      TreeBorrows.ofResult_val, TreeBorrows.ofResult_place, TreeBorrows.applyFunc,
      subst'_named, subst'_anon, TreeBorrows.subst, TreeBorrows.substList,
      id_eq, ite_true, ite_false, ne_eq, not_true_eq_false, not_false_eq_true,
      Int.reduceAdd, Int.reduceSub,
      Int.reduceMul, Int.reduceNeg, Int.reduceLT, Int.reduceLE, Int.reduceEq, decide_true,
      decide_false, Bool.not_true, Bool.not_false, Bool.and_true, Bool.and_false, Bool.or_true,
      Bool.or_false])

def simExprEval (tac : Syntax) : TacticM Unit := withMainContext do
  let g ← expect .simExpr
  let args := g.goal.getAppArgs
  let (t, ht) ← evalExpr args[6]! tac
  let (u, hs) ← evalExpr args[7]! tac
  applyRule ``tac_sim_expr_eval [(`eₜ', t), (`eₛ', u), (`ht, ht), (`hs, hs)]

scoped elab (priority := high) &"sim_expr_eval" tac:tactic : tactic => simExprEval tac

@[rocq_alias simuliris.tree_borrows.early_proofmode.sim_expr_simpl]
def simExprSimpl : TacticM Unit := do simExprEval (← exprSimp)

scoped elab (priority := high) &"sim_expr_simpl" : tactic => simExprSimpl

@[rocq_alias simuliris.tree_borrows.early_proofmode.sim_finish]
def simFinish : TacticM Unit := do
  match judgment? (← current).goal with
  | some .simExpr =>
    simExprSimpl
    let g ← current
    if g.goal.getAppArgs[4]!.consumeMData.isAppOf ``liftPost then
      applyRule ``tac_sim_expr_to_sim
  | some .sim => pure ()
  | _ => throwError "expected a simulation"

scoped elab (priority := high) &"sim_finish" : tactic => simFinish

def redExprEval (k : Judgment) (tac : Syntax) : TacticM Unit := withMainContext do
  let g ← expect k
  let (e, h) ← evalExpr g.goal.getAppArgs[6]! tac
  if k == .target then
    applyRule ``tac_target_red_expr_eval [(`eₜ', e), (`ht, h)]
  else
    applyRule ``tac_source_red_expr_eval [(`eₛ', e), (`hs, h)]

scoped elab (priority := high) &"target_red_expr_eval" tac:tactic : tactic => redExprEval .target tac


def redResult (e : Lean.Expr) : MetaM Lean.Expr := do
  let e ← whnf e
  unless e.isAppOf ``TreeBorrows.Expr.val || e.isAppOf ``TreeBorrows.Expr.place do
    throwError "expected a value or place, got {e}"
  return e

@[rocq_alias simuliris.tree_borrows.early_proofmode.target_expr_simpl]
def targetExprSimpl : TacticM Unit := do
  redExprEval .target (← exprSimp)

scoped elab (priority := high) &"target_expr_simpl" : tactic => targetExprSimpl

@[rocq_alias simuliris.tree_borrows.early_proofmode.target_result_head]
def targetResultHead : TacticM Unit := withMainContext do
  let g ← expect .target
  let v ← redResult g.goal.getAppArgs[6]!
  applyRule (if absorbsUpdate (mkApp g.goal.appArg! v) .target
    then ``tac_target_red_base_no_bupd else ``tac_target_red_base)

scoped elab (priority := high) &"target_result_head" : tactic => targetResultHead

@[rocq_alias simuliris.tree_borrows.early_proofmode.target_finish]
def targetFinish : TacticM Unit := do
  targetExprSimpl
  if let some _ ← observing? targetResultHead then
    if let some .simExpr := judgment? (← current).goal then simFinish

scoped elab (priority := high) &"target_finish" : tactic => targetFinish

scoped elab (priority := high) &"source_red_expr_eval" tac:tactic : tactic => redExprEval .source tac

@[rocq_alias simuliris.tree_borrows.early_proofmode.source_expr_simpl]
def sourceExprSimpl : TacticM Unit := do
  redExprEval .source (← exprSimp)

scoped elab (priority := high) &"source_expr_simpl" : tactic => sourceExprSimpl

@[rocq_alias simuliris.tree_borrows.early_proofmode.source_result_head]
def sourceResultHead : TacticM Unit := withMainContext do
  let g ← expect .source
  let v ← redResult g.goal.getAppArgs[6]!
  if absorbsUpdate (mkApp g.goal.appArg! v) .source then
    applyRule ``tac_source_red_base_no_bupd
  else
    applyRule ``tac_source_red_base
    evalTactic (← `(tactic| try iintro %_ %_))

scoped elab (priority := high) &"source_result_head" : tactic => sourceResultHead

@[rocq_alias simuliris.tree_borrows.early_proofmode.source_finish]
def sourceFinish : TacticM Unit := do
  sourceExprSimpl
  if let some _ ← observing? sourceResultHead then
    if let some .simExpr := judgment? (← current).goal then simFinish

scoped elab (priority := high) &"source_finish" : tactic => sourceFinish

@[rocq_alias simuliris.tree_borrows.early_proofmode.sim_val]
def simVal : TacticM Unit := do
  simFinish
  simResultHead

scoped elab (priority := high) &"sim_val" : tactic => simVal

@[rocq_alias simuliris.tree_borrows.early_proofmode.solve_pure_sidecond]
def solvePureSidecond : TacticM Unit := do
  let done ← `(tactic| first | assumption | rfl | trivial | decide | constructor <;> first | assumption | rfl | decide)
  evalTactic (← `(tactic| first | $done:tactic | left; $done:tactic | right; $done:tactic))

scoped elab (priority := high) &"solve_pure_sidecond" : tactic => solvePureSidecond

def focusExpr (stx : Syntax) : TacticM Q(TreeBorrows.Expr) := do
  let (pat, _) ← elabTermWithHoles stx (some q(TreeBorrows.Expr)) `focus (allowNaturalHoles := true)
  return ← instantiateMVars pat

def selectSide (k : Judgment) : TacticM Unit :=
  if k == .target then toTarget else toSource

def finishSide (k : Judgment) : TacticM Unit :=
  if k == .target then targetFinish else sourceFinish

def simplifySide (k : Judgment) : TacticM Unit :=
  if k == .target then targetExprSimpl else sourceExprSimpl

/-- Expose the constructors used by PureExec. Only look inside singleton
scalars where the rule matches one. Preserve a symbolic `ofResult r` at a let
and leave the body suspended. -/
def exposeStep (e : Q(TreeBorrows.Expr)) : MetaM Q(TreeBorrows.Expr) := do
  let op ← whnf e
  unless ← isConstructorApp op do return e
  let isLet := op.isAppOf ``TreeBorrows.Expr.let_
  let args ← op.getAppArgs.mapIdxM fun j a => do
    if isLet && j == 2 then return a
    let ty ← whnf (← inferType a)
    if ty.isConstOf ``Simuliris.Binder || ty.isConstOf ``TreeBorrows.BinOp then
      let tag ← whnf a
      return if ← isConstructorApp tag then tag else a
    unless ty.isConstOf ``TreeBorrows.Expr do return a
    let arg ← whnf a
    if arg.isAppOf ``TreeBorrows.Expr.place then return arg
    unless arg.isAppOf ``TreeBorrows.Expr.val do
      if isLet then return (← whnfUntil a ``ofResult).getD a
      return a
    unless op.isAppOf ``TreeBorrows.Expr.binOp || op.isAppOf ``TreeBorrows.Expr.case_ ||
        op.isAppOf ``TreeBorrows.Expr.deref || (op.isAppOf ``TreeBorrows.Expr.proj && j == 1) do
      return arg
    let v ← whnf arg.appArg!
    unless v.isAppOf ``List.cons do return arg
    let tail ← whnf v.appArg!
    unless tail.isAppOf ``List.nil do return arg
    let head ← whnf v.appFn!.appArg!
    return mkApp arg.appFn! (mkApp2 v.appFn!.appFn! head tail)
  return mkAppN op.getAppFn args

/-- A single step can leave a pure side condition. Iterated stepping
only succeeds when this condition was discharged. -/
def pureStep (k : Judgment) (pat : Syntax) (autoStep := false) (unroll := false) :
    TacticM Unit := withMainContext do
  selectSide k
  simplifySide k
  let g ← expect k
  let e : Q(TreeBorrows.Expr) := g.goal.getAppArgs[6]!
  let focus ← focusExpr pat
  let some _ ← reshapeExpr (m := TacticM) e fun K t => do
    guard (← withAssignableSyntheticOpaque (isDefEq focus t))
    let t ← exposeStep t
    let (hp, pending) ← if unroll then do
        let ~q(TreeBorrows.Expr.while_ $c $b) := t | failure
        pure (q(pure_while $c $b), [])
      else do
        let φ ← mkFreshExprMVarQ q(Prop)
        let n ← mkFreshExprMVarQ q(Nat)
        let t' ← mkFreshExprMVarQ q(TreeBorrows.Expr)
        let (hp, goals) ← ProofMode.synthInstance q(PureExec (Λ := borLang) $φ $n $t $t')
        pure (hp, goals.toList)
    let φ := (← instantiateMVars (← inferType hp)).getAppArgs[1]!
    let cond ← mkFreshExprSyntheticOpaqueMVar φ
    let solved ← observing? do
      let gs ← run cond.mvarId! (withAssignableSyntheticOpaque (withoutRecover solvePureSidecond))
      guard gs.isEmpty
    let extras ← pending.filterM (fun m => return !(← m.isAssigned))
    guard (!autoStep || (solved.isSome && extras.isEmpty))
    let kr := if k == .target then `Kₜ else `Kₛ
    let rule := if k == .target then ``tac_target_red_pure else ``tac_source_red_pure
    applyRule rule [(kr, K), (`hp, hp), (`hφ, cond)]
    finishSide k
    let rest ← getGoals
    setGoals ((if solved.isNone then [cond.mvarId!] else []) ++ rest ++ extras)
  | throwError "cannot reduce {focus} in {e}"

scoped elab (priority := high) &"target_pure" pat:term:max : tactic => pureStep .target pat


scoped macro (priority := high) &"target_let" : tactic =>
  `(tactic| target_pure (.let_ (.named _) _ _))

scoped macro (priority := high) &"target_seq" : tactic =>
  `(tactic| target_pure (.let_ .anon _ _))

scoped macro (priority := high) &"target_proj" : tactic =>
  `(tactic| target_pure (.proj _ _))

scoped macro (priority := high) &"target_case" : tactic =>
  `(tactic| target_pure (.case_ _ _))

scoped elab (priority := high) &"target_while" : tactic => do pureStep .target (← `(TreeBorrows.Expr.while_ _ _)) false true

def pures (k : Judgment) : TacticM Unit := do
  let mut progress := false
  repeat
    let pat ← `(_)
    if let some _ ← observing? (pureStep k pat true) then
      progress := true
    else break
  unless progress do finishSide k

@[rocq_alias simuliris.tree_borrows.early_proofmode.target_pures]
def targetPures : TacticM Unit := pures .target

scoped elab (priority := high) &"target_pures" : tactic => targetPures

scoped elab (priority := high) &"source_pure" pat:term:max : tactic => pureStep .source pat


scoped macro (priority := high) &"source_let" : tactic =>
  `(tactic| source_pure (.let_ (.named _) _ _))

scoped macro (priority := high) &"source_seq" : tactic =>
  `(tactic| source_pure (.let_ .anon _ _))

scoped macro (priority := high) &"source_proj" : tactic =>
  `(tactic| source_pure (.proj _ _))

scoped macro (priority := high) &"source_case" : tactic =>
  `(tactic| source_pure (.case_ _ _))

scoped elab (priority := high) &"source_while" : tactic => do pureStep .source (← `(TreeBorrows.Expr.while_ _ _)) false true

@[rocq_alias simuliris.tree_borrows.early_proofmode.source_pures]
def sourcePures : TacticM Unit := pures .source

scoped elab (priority := high) &"source_pures" : tactic => sourcePures

@[rocq_alias simuliris.tree_borrows.early_proofmode.sim_pures_int]
def simPuresInt : TacticM Unit := do
  evalTactic (← `(tactic| ((try target_pures); (try source_pures); try to_sim)))

scoped elab (priority := high) &"sim_pures_int" : tactic => simPuresInt

@[rocq_alias simuliris.tree_borrows.early_proofmode.sim_pures]
def simPures : TacticM Unit := do
  evalTactic (← `(tactic| ((try target_pures); (try source_pures); try (to_sim; sim_finish))))

scoped elab (priority := high) &"sim_pures" : tactic => simPures

/-- Match the pattern before committing to a decomposition. A failure in
the continuation causes reshapeExpr to try the next candidate. -/
def atFocus {α : Type} (e : Q(TreeBorrows.Expr)) (pat : Option Q(TreeBorrows.Expr))
    (cont : Q(TreeBorrows.Ectx) → Q(TreeBorrows.Expr) → TacticM α) : TacticM α := do
  let some r ← reshapeExpr (m := TacticM) e fun K t => do
    if let some p := pat then guard (← withAssignableSyntheticOpaque (isDefEq p t))
    cont K t
  | throwError "no suitable evaluation context in {e}"
  return r

def fillFunction (K : Q(TreeBorrows.Ectx)) : TacticM (Lean.Expr × Lean.Expr) := do
  let (f, h) ← evalExpr q(fun t => TreeBorrows.fill $K t) (← exprSimp)
  return (f, ← mkEqSymm h)

@[rocq_alias simuliris.tree_borrows.early_proofmode.sim_bind_core]
def simBindCore (rule : Lean.Expr) (Kt Ks : Q(TreeBorrows.Ectx)) (t u : Q(TreeBorrows.Expr)) : TacticM Unit := do
  if Kt.isAppOf ``List.nil && Ks.isAppOf ``List.nil then return
  let (_, ht) ← fillFunction Kt
  let (_, hs) ← fillFunction Ks
  applyBindRule (← expect .simExpr) rule
    q(TreeBorrows.fill $Kt $t) q(TreeBorrows.fill $Ks $u) ht hs

def simBindBase (rule : Lean.Expr) (pt ps : Syntax) : TacticM Unit := withMainContext do
  toSim
  let g ← expect .simExpr
  let ft ← focusExpr pt
  let fs ← focusExpr ps
  atFocus g.goal.getAppArgs[6]! ft fun Kt t =>
    atFocus g.goal.getAppArgs[7]! fs fun Ks u => simBindCore rule Kt Ks t u

scoped elab (priority := high) &"sim_bind_base" rule:term:max pt:term:max ps:term:max : tactic =>
  withBindRule rule fun r => simBindBase r pt ps

scoped elab (priority := high) &"sim_bind" pt:term:max ps:term:max : tactic => do
  simBindBase (← mkConstWithFreshMVarLevels ``tac_sim_bind) pt ps

scoped elab (priority := high) &"sim_bind_val" pt:term:max ps:term:max : tactic => do
  simBindBase (← mkConstWithFreshMVarLevels ``tac_sim_bind_val) pt ps

@[rocq_alias simuliris.tree_borrows.early_proofmode.target_bind_core]
def targetBindCore (K : Q(TreeBorrows.Ectx)) (t : Q(TreeBorrows.Expr)) : TacticM Unit := do
  if K.isAppOf ``List.nil then return
  let (f, h) ← fillFunction K
  applyRule ``tac_target_red_bind [(`Kₜ, K), (`eₜ, t), (`fₜ, f), (`ht, h)]

scoped elab (priority := high) &"target_bind" pat:term:max : tactic => withMainContext do
  toTarget
  let g ← expect .target
  atFocus g.goal.getAppArgs[6]! (← focusExpr pat) targetBindCore

@[rocq_alias simuliris.tree_borrows.early_proofmode.source_bind_core]
def sourceBindCore (K : Q(TreeBorrows.Ectx)) (u : Q(TreeBorrows.Expr)) : TacticM Unit := do
  if K.isAppOf ``List.nil then return
  let (f, h) ← fillFunction K
  applyRule ``tac_source_red_bind [(`Kₛ, K), (`eₛ, u), (`fₛ, f), (`hs, h)]

scoped elab (priority := high) &"source_bind" pat:term:max : tactic => withMainContext do
  toSource
  let g ← expect .source
  atFocus g.goal.getAppArgs[6]! (← focusExpr pat) sourceBindCore

def onContinuation (tac : TacticM Unit) : TacticM Unit := do
  let goals ← getGoals
  let some cont := goals.getLast? | throwError "missing continuation"
  setGoals [cont]
  tac
  setGoals (goals.dropLast ++ (← getGoals))

scoped elab (priority := high) &"sim_apply" pt:term:max ps:term:max &"using" lem:pmTerm
    &"as" pats:(colGt ppSpace introPat)* : tactic => focus do
  evalTactic (← `(tactic| sim_bind $pt $ps))
  evalTactic (← `(tactic| iapply $lem:pmTerm))
  onContinuation do
    evalTactic (← `(tactic| iintro $[$pats:introPat]*))
    evalTactic (← `(tactic| try iapply simExpr_base (Λ := borLang)))

scoped elab (priority := high) &"target_apply" pt:term:max &"using" lem:pmTerm
    &"as" pats:(colGt ppSpace introPat)* : tactic => focus do
  evalTactic (← `(tactic| target_bind $pt ))
  evalTactic (← `(tactic| iapply $lem:pmTerm))
  onContinuation do
    evalTactic (← `(tactic| iintro $[$pats:introPat]*))
    targetFinish

scoped elab (priority := high) &"source_apply" pt:term:max &"using" lem:pmTerm
    &"as" pats:(colGt ppSpace introPat)* : tactic => focus do
  evalTactic (← `(tactic| source_bind $pt ))
  evalTactic (← `(tactic| iapply $lem:pmTerm))
  onContinuation do
    evalTactic (← `(tactic| iintro $[$pats:introPat]*))
    sourceFinish

/-- Open propositional cases in the local context, preserving all branches. -/
partial def splitFacts (m : MVarId) : MetaM (List MVarId) := m.withContext do
  for h in (← getLCtx) do
    if h.isImplementationDetail then continue
    let ty ← instantiateMVars h.type
    if ty.isAppOf ``And || ty.isAppOf ``Or || ty.isAppOf ``Exists then
      let mut result := []
      for sub in (← m.cases h.fvarId) do result := result ++ (← splitFacts sub.mvarId)
      return result
  return [m]

@[rocq_alias simuliris.tree_borrows.early_proofmode.discr_source]
def discrSource : TacticM Unit := withMainContext do
  let g ← current
  let source := judgment? g.goal == some .source
  unless source || judgment? g.goal == some .sim || judgment? g.goal == some .simExpr do
    throwError "expected a simulation or source reduction"
  let e : Q(TreeBorrows.Expr) := g.goal.getAppArgs[if source then 6 else 7]!
  -- The fact has to be independent of both binders.
  let φ ← mkFreshExprMVarQ q(Prop)
  let (hs, pending) ← ProofMode.synthInstance
    q(∀ P σ, SafeImplies (Λ := borLang) $φ P $e σ)
  unless pending.isEmpty do throwError "unresolved safety premises for {e}"
  let fact ← Term.exprToSyntax (← instantiateMVars φ)
  let proof ← Term.exprToSyntax (← instantiateMVars hs)
  if source then
    evalTactic (← `(tactic| iapply sourceRed_safe_implies (Λ := borLang) $fact _ _ _ $proof))
  else
    toSim
    evalTactic (← `(tactic| iapply sim_safe_implies (Λ := borLang) $fact _ _ _ _ $proof))
  evalTactic (← `(tactic| iintro %h))
  replaceMainGoal (← splitFacts (← getMainGoal))
  evalTactic (← `(tactic| all_goals subst_vars))

scoped elab (priority := high) &"discr_source" : tactic => focus discrSource

def reachFocus (pat : Syntax) (discard : Bool) : TacticM Unit := withMainContext do
  let m ← getMainGoal
  let ty ← instantiateMVars (← m.getType)
  unless ty.isAppOf ``SafeReach do throwError "expected a SafeReach goal"
  let args := ty.getAppArgs
  let post := args[4]!
  if discard && !post.isAppOf ``PostInEctx then throwError "expected a PostInEctx postcondition"
  let rule := if discard then ``fill_safe_reach else ``safe_reach_bind
  atFocus args[2]! (← focusExpr pat) fun K e => do
    let pr := mkAppN (← mkConstWithFreshMVarLevels rule)
      #[args[0]!, args[1]!, e, args[3]!, if discard then post.getAppArgs[1]! else post, K]
    replaceMainGoal (← m.apply pr)
    unless discard do evalTactic (← exprSimp)

scoped elab (priority := high) &"safe_reach_bind" pat:term:max : tactic => reachFocus pat false
scoped elab (priority := high) &"safe_reach_fill" pat:term:max : tactic => reachFocus pat true

end

theorem empty_union {t u : TreeBorrows.Expr}
    (ht : TreeBorrows.freeVars t = ∅) (hu : TreeBorrows.freeVars u = ∅) :
    borLang.freeVars t ∪ borLang.freeVars u = ∅ := by
  change TreeBorrows.freeVars t ∪ TreeBorrows.freeVars u = ∅
  rw [ht, hu]
  apply Iris.Std.LawfulSet.ext
  intro i
  rw [Iris.Std.LawfulSet.mem_union]
  rw [or_self]

meta section
open Lean Meta Elab Tactic Qq Iris Iris.ProofMode

/-- Substitute in reverse order so the reverted binders appear in ascending
identifier order when the client introduces them. -/
def freeNames (t u : Q(TreeBorrows.Expr)) : MetaM (List Lean.Expr) := do
  let mut xs : Q(List Simuliris.Ident) :=
    q(Std.ExtTreeSet.toList (TreeBorrows.freeVars $t ∪ TreeBorrows.freeVars $u))
  let mut rev := []
  repeat
    let red : Q(List Simuliris.Ident) ← withTransparency .all (whnf xs)
    if red.isAppOf ``List.nil then break
    unless red.isAppOf ``List.cons do
      throwError "could not compute free variables in {t} and {u}"
    rev := red.appFn!.appArg! :: rev
    xs := red.appArg!
  return rev

@[rocq_alias simuliris.tree_borrows.early_proofmode.log_rel_subst_l]
def logRelSubstL (xs : List Lean.Expr) (cont : TacticM Unit) : TacticM Unit := do
  match xs with
  | [] => cont
  | x :: l =>
    withMainContext do
      let g ← current
      let args := g.goal.getAppArgs
      let vr ← Term.exprToSyntax args[args.size - 4]!
      let name ← Term.exprToSyntax x
      evalTactic (← `(tactic| iapply genLogRel_subst (Λ := borLang)
        $vr _ $name _ _ (TreeBorrows.Result.val [.poison]) $$ []))
      focus do
        evalTactic (← `(tactic| (imodintro; dsimp only [rrel]; iapply valueRel_poison)))
        done
      let vt := mkIdent (← mkFreshUserName `vₜ)
      let vs := mkIdent (← mkFreshUserName `vₛ)
      let h := mkIdent (← mkFreshUserName `H)
      evalTactic (← `(tactic| iintro !> %$vt:ident %$vs:ident #$h:ident))
      evalTactic (← `(tactic| simp only [TreeBorrows.substMap_singleton]))
      logRelSubstL l do
        cont
        evalTactic (← `(tactic| irevert %$vt:ident %$vs:ident $h:ident))

@[rocq_alias simuliris.tree_borrows.early_proofmode.log_rel]
def logRel : TacticM Unit := withMainContext do
  let g ← current
  let mut goal := g.goal
  while !goal.isAppOf ``genLogRel do
    let some e ← unfoldDefinition? goal | throwError "expected a logical relation"
    goal := e
  let args := goal.getAppArgs
  -- Expose expression, branch and binder constructors for substitution.
  -- Stop at identifiers (byte lists), symbolic results and scalar arguments.
  let expose (p : Lean.Expr) : MetaM Lean.Expr :=
    Meta.transform p (skipConstInApp := true) (pre := fun e => do
      let ty ← whnf (← inferType e)
      let elem ← if ty.isAppOf ``List then whnf ty.appArg! else pure ty
      if ty.isAppOf ``List && elem.isConstOf ``UInt8 then
        -- Keep the spelling used in rule statements for reducible IPM matching.
        if e.isAppOf ``Simuliris.Ident.ofString then return .done e
        if let some v ← unfoldDefinition? e then return .visit v
        return .done e
      unless elem.isConstOf ``TreeBorrows.Expr || ty.isConstOf ``Simuliris.Binder do
        return .done e
      let v ← whnf e
      unless ← isConstructorApp v do return .done e
      return .continue (some v))
  let t ← expose args[args.size - 2]!
  let u ← expose args[args.size - 1]!
  goal := mkApp2 goal.appFn!.appFn! t u
  replaceMainGoal [← (← getMainGoal).change (IrisGoal.toExpr {g with e := _, goal})]
  logRelSubstL (← freeNames t u) do
    evalTactic (← `(tactic| simp (config := { failIfUnchanged := false, decide := true }) only
      [TreeBorrows.subst, TreeBorrows.substList,
       ite_true, ite_false, ne_eq, not_true_eq_false, not_false_eq_true]))
    withMainContext do
      let g ← current
      let closed := fun (e : Q(TreeBorrows.Expr)) => do
        let h ← mkFreshExprSyntheticOpaqueMVar q(TreeBorrows.freeVars $e = ∅)
        let [] ← run h.mvarId! do
          evalTactic (← `(tactic| (apply Iris.Std.LawfulSet.ext; intro x; simp
            [TreeBorrows.freeVars, TreeBorrows.freeVarsList, TreeBorrows.freeVars_result,
             TreeBorrows.subst_result,
             TreeBorrows.freeVars.binderToCtx, Iris.Std.LawfulSet.mem_union, Iris.Std.LawfulSet.mem_diff,
             Iris.Std.LawfulSet.mem_singleton, Iris.Std.LawfulSet.mem_empty] <;> grind only)))
          | throwError "unresolved closure goal for {e}"
        Term.exprToSyntax (← instantiateMVars h)
      let ht ← closed g.goal.appFn!.appArg!
      let hu ← closed g.goal.appArg!
      evalTactic (← `(tactic| iapply (genLogRel_closed (Λ := borLang) _ _ _ _
        (SimProof.empty_union $ht $hu)).mpr))

scoped elab (priority := high) &"log_rel" : tactic => focus logRel

end
end Simuliris.TreeBorrows.SimProof
