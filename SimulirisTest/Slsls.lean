module

import Simuliris.Simulation.Slsls

open Iris Iris.BI Iris.OFE Simuliris
local stepindex Nat

section
variable {PROP : Type _} [BI PROP] [BIUpdate PROP] [BIAffine PROP]
    {Λ : Language} [SimulirisGS PROP Λ]
local bi PROP

-- The local bind predicates reduce under qualified names. Neither instance escapes.
example (Φ : ExprRel PROP Λ) (π eₜ eₛ) :
    Slsls.bindCoindRec Φ π eₜ eₛ =
      iprop(Slsls.bindCoindPred Φ π eₜ eₛ ∨ simExpr Φ π eₜ eₛ) := rfl

example : NonExpansive (Slsls.bindCoindPred (PROP := PROP) (Λ := Λ)) := by
  fail_if_success infer_instance
  exact Slsls.bindCoindPred_ne

example : NonExpansive (Slsls.bindCoindRec (PROP := PROP) (Λ := Λ)) := by
  fail_if_success infer_instance
  exact Slsls.bindCoindRec_ne

-- Only the public equalities expose the three fixpoints.
example (Φ : ExprRel PROP Λ) (π t u) : simExpr Φ π t u = greatestDef Φ π t u := by
  fail_if_success rfl
  rw [simExpr_eq]

example (Ψ : Λ.expr → PROP) (π e) : sourceRed e π Ψ = sourceRedDef Ψ π e := by
  fail_if_success rfl
  rw [sourceRed_eq]

example (Ψ : Λ.expr → PROP) (e) : targetRed e Ψ = targetRedDef Ψ e := by
  fail_if_success rfl
  rw [targetRed_eq]

example : NonExpansive (simExpr (Λ := Λ) (PROP := PROP)) := inferInstance
example : NonExpansive (sim (Λ := Λ) (PROP := PROP)) := inferInstance

-- Congruence for pointwise equal value postconditions and all three indices.
example {Φ Ψ : Λ.val → Λ.val → PROP} (h : ∀ t s, Φ t s = Ψ t s)
    {π π' : ThreadId} (hi : π = π') {t t' s s' : Λ.expr} (ht : t = t') (hs : s = s') :
    sim Φ π t s = sim Ψ π' t' s' := sim_proper h hi ht hs

#print axioms sim_proper

-- Both one-sided reductions feed the same simulation instance and thread.
example (Φ : ExprRel PROP Λ) (π : ThreadId) (t u : Λ.expr) :
    targetRed t (fun t' => sourceRed u π (fun u' => iprop(t' ⪯{π} u' [{ Φ }]))) ⊢
    t ⪯{π} u [{ Φ }] := by
  iintro H
  iapply targetRed_simExpr
  iapply targetRed_wand $$ H
  iintro %_ H
  iapply sourceRed_simExpr $$ H

-- An irreducible non-call can only exploit the base case. In particular
-- all three branches must be accessible inside the same update.
example (Φ : ExprRel PROP Λ) (π : ThreadId) (t u : Λ.expr)
    (hirr : ∀ P σ, ¬ Reducible P t σ) (hnc : ∀ K f v, t ≠ Λ.fill K (ofCall f v)) :
    ⊢ t ⪯{π} u [{ Φ }] -∗ ∀ Pₜ σₜ Pₛ σₛ T K,
      stateInterp Pₜ σₜ Pₛ σₛ T ∗ ⌜T[π]? = some (Λ.fill K u) ∧ PoolSafe Pₛ T σₛ⌝ ==∗
      ∃ u' σₛ', ⌜StepsNoFork Pₛ u σₛ u' σₛ'⌝ ∗
        stateInterp Pₜ σₜ Pₛ σₛ' (T.set π (Λ.fill K u')) ∗ Φ t u' := by
  iintro H %_ %_ %_ %_ %_ %_ Hsi
  ihave H := (simExpr_unfold ..).mp $$ H
  imod H $$ Hsi with ⟨Hb|⟨⟨%hr, _⟩|⟨%f, %K, %v, %_, %_, %_, %he, _⟩⟩⟩
  · imodintro
    iexact Hb
  · exact (hirr _ _ hr).elim
  · exact (hnc K f v he).elim

#print axioms simExprInner_strong_mono
#print axioms leastDef_mono
#print axioms greatestDef_fixpoint
#print axioms simExpr_unfold
#print axioms simExpr_strong_coind
#print axioms leastDef_strong_ind
#print axioms simExpr_bupd_mono
#print axioms simExpr_bind
#print axioms simExpr_decompose
#print axioms simExpr_paco
#print axioms sim_bind
#print axioms sim_call_inline
#print axioms sim_step_source
#print axioms sim_step_target
#print axioms sourceRed_elim
#print axioms sourceRed_simExpr
#print axioms sourceRed_bind
#print axioms sourceRed_stuck
#print axioms targetRed_simExpr
#print axioms targetRed_bind

end
