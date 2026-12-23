/-
Copyright (c) Iris developers and Simuliris developers
Released under the BSD 3-Clause license as described in LICENSE.
Context search for the tactics in simuliris/theories at 669e5f6.

Adapted from Iris/HeapLang/Tactic.lean at dd3afcc7.
Copyright (c) The Iris-Lean Contributors. Original authors Fernando Leal and Klaus Kraßnitzer.
Released under Apache 2.0 as described in third_party/iris-lean/LICENSE.
-/
module

public meta import Lean.Elab.Tactic
public meta import Qq

@[expose] public meta section

namespace Simuliris.SimTactic
open Lean Meta Elab Tactic Qq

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
    for (ki, b) in ← children a do
      if let some r ← go q($ki :: $K) b then return some r
    return none

/-- Expose the selected context and expression as local definitions. -/
def evalReshape (term item : Q(Type))
    (search : Q($term) → (Q(List $item) → Q($term) → TacticM Unit) → TacticM (Option Unit))
    (e : Term) (k t : Ident) (tac : Syntax) : TacticM Unit := withMainContext do
  let e ← elabTerm e (some term)
  let result ← search e fun K a => do
    let g ← getMainGoal
    let (_, g) ← (← g.define k.getId q(List $item) K).intro1P
    let (_, g) ← (← g.define t.getId term a).intro1P
    replaceMainGoal [g]
    withoutRecover <| evalTactic tac
  unless result.isSome do throwError "reshape_expr: no decomposition succeeded"

end Simuliris.SimTactic
