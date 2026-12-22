/-
Copyright (c) Iris developers and Simuliris developers
Released under the BSD 3-Clause license as described in LICENSE.
Port of simuliris/theories/stacked_borrows/behavior.v at 669e5f6.
-/
module

public import Simuliris.Simulation.Behavior
public import Simuliris.StackedBorrows.Defs
public import Simuliris.StackedBorrows.Wf

/-! Observable behavior and contextual refinement. -/

@[expose] public section

namespace Simuliris.StackedBorrows

open BorLang

@[rocq_alias simuliris.stacked_borrows.behavior.init_state]
def InitState (σₜ σₛ : State) : Prop := σₜ = initState ∧ σₛ = initState

@[rocq_alias simuliris.stacked_borrows.behavior.obs_scalar]
def ObsScalar : Scalar → Scalar → Prop
  | .ptr .., .ptr .. => True
  | .int zₜ, .int zₛ => zₜ = zₛ
  | .fnPtr fₜ, .fnPtr fₛ => fₜ = fₛ
  | .callId cₜ, .callId cₛ => cₜ = cₛ
  | _, .poison => True
  | _, _ => False

@[rocq_alias simuliris.stacked_borrows.behavior.obs_value]
def ObsValue (vₜ vₛ : Value) : Prop := List.Forall₂ ObsScalar vₜ vₛ

@[rocq_alias simuliris.stacked_borrows.behavior.obs_result]
def ObsResult (rₜ rₛ : borLang.val) : Prop :=
  match rₜ, rₛ with
  | .place .., .place .. => True
  | .val vₜ, .val vₛ => ObsValue vₜ vₛ
  | _, _ => False

@[rocq_alias simuliris.stacked_borrows.behavior.prog_ref]
def ProgRef := Simuliris.ProgRef (Λ := borLang) InitState (Ident.ofString "main")
  (.val [.poison]) ObsResult

@[rocq_alias simuliris.stacked_borrows.behavior.stackedborrows_wf]
def StackedBorrowsWf : ExprHead → Prop
  | .val v => ValueWf v
  | .place .. => False
  | _ => True

@[rocq_alias simuliris.stacked_borrows.behavior.expr_wf]
abbrev ExprWf := GenExprWf StackedBorrowsWf
@[rocq_alias simuliris.stacked_borrows.behavior.ectx_wf]
abbrev EctxWf := GenEctxWf StackedBorrowsWf
@[rocq_alias simuliris.stacked_borrows.behavior.ctx_wf]
abbrev CtxWf := GenCtxWf StackedBorrowsWf

@[rocq_alias simuliris.stacked_borrows.behavior.ctx_ref]
def CtxRef (eₜ eₛ : Expr) : Prop :=
  ∀ (C : Ctx) (fname x : Ident) (p : Prog),
    GMap.Forall (fun _ fn => ExprWf fn.2 ∧ freeVars fn.2 ⊆ {fn.1}) p →
    CtxWf C →
    freeVars (fillCtx C eₜ) ∪ freeVars (fillCtx C eₛ) ⊆ {x} →
    ProgRef (p.insert fname (x, fillCtx C eₜ)) (p.insert fname (x, fillCtx C eₛ))

end Simuliris.StackedBorrows
