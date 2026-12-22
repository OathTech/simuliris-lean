/-
Copyright (c) Iris developers and Simuliris developers
Released under the BSD 3-Clause license as described in LICENSE.
Port of simuliris/theories/tree_borrows/read_read_reorder/equivalence_def.v at 669e5f6.
-/
module

public import Simuliris.Std.FiniteMap
public import Simuliris.TreeBorrows.Defs
public import Simuliris.TreeBorrows.LangBase
public import Simuliris.TreeBorrows.Lang
public import Simuliris.TreeBorrows.Notation
public import Simuliris.TreeBorrows.BorSemantics
public import Simuliris.TreeBorrows.Tree
public import Simuliris.TreeBorrows.Tactics
public import Simuliris.TreeBorrows.ClassInstances
public import Simuliris.TreeBorrows.ReadReadReorder.LowLevel

/-! Exact-length nonforking executions and eventual equality in the Tree Borrows language. -/

@[expose] public section

namespace Simuliris.TreeBorrows.ReadReadReorder
open BorLang

/-- Exactly `n` primitive steps, computing by reduction for a fixed length. -/
@[rocq_alias simuliris.tree_borrows.read_read_reorder.equivalence_def.nsteps]
def NSteps (P : Prog) (e : Expr) (σ : State) (e'' : Expr) (σ'' : State) : Nat → Prop
  | 0 => e = e'' ∧ σ = σ''
  | n + 1 => ∃ e' σ', PrimStep (Λ := borLang) P e σ e' σ' [] ∧ NSteps P e' σ' e'' σ'' n

@[rocq_alias simuliris.tree_borrows.read_read_reorder.equivalence_def.identical_states_after]
def IdenticalStatesAfter (P : Prog) (e₁ e₂ : Expr) (σ : State) (n : Nat) :=
  ∀ e' σ', NSteps P e₁ σ e' σ' n → NSteps P e₂ σ e' σ' n

/-- This permits getting stuck. Only early termination is excluded. -/
@[rocq_alias simuliris.tree_borrows.read_read_reorder.equivalence_def.no_termination_within]
inductive NoTerminationWithin (P : Prog) : Expr → State → Nat → Prop where
  | noStepsLeft (e σ) : NoTerminationWithin P e σ 0
  | noTerminationNow (e σ n) :
    toResult e = none →
    (∀ e' σ', PrimStep (Λ := borLang) P e σ e' σ' [] → NoTerminationWithin P e' σ' n) →
    NoTerminationWithin P e σ (n + 1)

attribute [rocq_alias simuliris.tree_borrows.read_read_reorder.equivalence_def.no_steps_left] NoTerminationWithin.noStepsLeft
attribute [rocq_alias simuliris.tree_borrows.read_read_reorder.equivalence_def.no_termination_now] NoTerminationWithin.noTerminationNow

@[rocq_alias simuliris.tree_borrows.read_read_reorder.equivalence_def.eventually_equal]
def EventuallyEqual (P : Prog) (e₁ e₂ : Expr) :=
  ∃ n, ∀ σ, StateWf σ →
    NoTerminationWithin P e₁ σ n ∧
    NoTerminationWithin P e₂ σ n ∧
    IdenticalStatesAfter P e₁ e₂ σ n ∧
    IdenticalStatesAfter P e₂ e₁ σ n

end Simuliris.TreeBorrows.ReadReadReorder
