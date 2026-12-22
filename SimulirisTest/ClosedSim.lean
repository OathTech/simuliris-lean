module

import Simuliris.Simulation.ClosedSim

open Iris Iris.BI Iris.OFE Simuliris
local stepindex Nat

section
variable {PROP : Type _} [BI PROP] [BIUpdate PROP] [BIAffine PROP] [BIPersistentlyForall PROP]
    {Λ : Language} [SimulirisGS PROP Λ]
local bi PROP

-- The local bind predicates reduce under qualified names. Neither instance escapes.
example (Φ : ExprRel PROP Λ) (π eₜ eₛ) :
    ClosedSim.bindCoindRec Φ π eₜ eₛ =
      iprop(ClosedSim.bindCoindPred Φ π eₜ eₛ ∨ csimExpr Φ π eₜ eₛ) := rfl

example : NonExpansive (ClosedSim.bindCoindPred (PROP := PROP) (Λ := Λ)) := by
  fail_if_success infer_instance
  exact ClosedSim.bindCoindPred_ne

example : NonExpansive (ClosedSim.bindCoindRec (PROP := PROP) (Λ := Λ)) := by
  fail_if_success infer_instance
  exact ClosedSim.bindCoindRec_ne

example (Φ : ExprRel PROP Λ) (π t u) : csimExpr Φ π t u = closedGreatestDef Φ π t u := by
  fail_if_success rfl
  rw [csimExpr_eq]

-- Irreducibility alone rules out every alternative to the base case.
example (Φ : ExprRel PROP Λ) (π : ThreadId) (t u : Λ.expr)
    (hirr : ∀ P σ, ¬ Reducible P t σ) :
    ⊢ csimExpr Φ π t u -∗ ∀ Pₜ σₜ Pₛ σₛ T K,
      stateInterp Pₜ σₜ Pₛ σₛ T ∗ ⌜T[π]? = some (Λ.fill K u) ∧ PoolSafe Pₛ T σₛ⌝ ==∗
      ∃ u' σₛ', ⌜StepsNoFork Pₛ u σₛ u' σₛ'⌝ ∗
        stateInterp Pₜ σₜ Pₛ σₛ' (T.set π (Λ.fill K u')) ∗ Φ t u' := by
  iintro H %_ %_ %_ %_ %_ %_ Hsi
  ihave H := (csimExpr_unfold ..).mp $$ H
  imod H $$ Hsi with ⟨Hb|⟨%hr, _⟩⟩
  · imodintro
    iexact Hb
  · exact (hirr _ _ hr).elim

example (f : Ident) (fnₜ fnₛ : Λ.func) (vₜ vₛ : Λ.val) (π : ThreadId) :
    ⊢ □ funcRel fnₜ fnₛ -∗
      progsAre ((∅ : Prog Λ).insert f fnₜ) ((∅ : Prog Λ).insert f fnₛ) -∗
      extRel π vₜ vₛ -∗ csimExpr (liftPost (extRel π)) π (ofCall f vₜ) (ofCall f vₛ) := by
  iintro #Hfn Htables Hval
  iapply open_to_closed_call _ _ _ _ _ _ (by simp) $$ [] Htables Hval
  iapply progRel_refl_insert $$ Hfn
  iintro !> %g %fn %h
  simp at h

#print axioms closedGreatestDef_fixpoint
#print axioms csimExpr_unfold
#print axioms csimExpr_coind
#print axioms closedLeastDef_ind
#print axioms csimExpr_bind
#print axioms csimExpr_paco
#print axioms csim_step_source
#print axioms csim_step_target
#print axioms open_to_closed
#print axioms open_to_closed_call

end
