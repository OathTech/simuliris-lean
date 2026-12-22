module

import Simuliris.Simulation.Lifting
import Simuliris.SimuLang.Lang

open Iris Iris.BI Simuliris Simuliris.SimuLang Simuliris.SimuLang.SimpLang

private def unroll (c b : Expr) : Expr := .ite c (b ;; .while_ c b) (.val (.lit .unit))

-- The test supplies the pure step used by primitive_laws.v:611–622.
private theorem whileStep (c b : Expr) :
    PureExec (Λ := simpLang) True 1 (.while_ c b) (unroll c b) := by
  constructor
  intro _
  apply Relation.Iterate.once
  apply pure_base_step_pure_step
  constructor
  · intro P σ
    exact ⟨_, _, _, BaseStep.while_ c b σ⟩
  · intro P σ e' σ' efs h
    change BaseStep P (.while_ c b) σ e' σ' efs at h
    cases h
    exact ⟨rfl, rfl, rfl⟩

section
variable {PROP : Type _} [BI PROP] [BIUpdate PROP] [BIAffine PROP] [SimulirisGS PROP simpLang]
local bi PROP

-- A client can end the iteration at arbitrary expressions or restart both loops.
example (π : ThreadId) (bₜ bₛ cₜ cₛ : Expr) (inv : PROP) (Ψ : Expr → Expr → PROP) :
    ⊢ inv -∗
      □ (inv -∗ simExpr (Λ := simpLang) (fun t u =>
        iprop(Ψ t u ∨ (⌜t = .while_ cₜ bₜ⌝ ∗ ⌜u = .while_ cₛ bₛ⌝ ∗ inv)))
        π (unroll cₜ bₜ) (unroll cₛ bₛ)) -∗
      simExpr (Λ := simpLang) Ψ π (.while_ cₜ bₜ) (.while_ cₛ bₛ) := by
  iintro Hinit #Hstep
  iapply sim_lift_coind_pure (Λ := simpLang) inv _ _ _ _ Ψ π True True
    (ht := whileStep cₜ bₜ) (hs := whileStep cₛ bₛ) trivial trivial $$ Hstep Hinit

end

#print axioms whileStep
#print axioms pure_step_nsteps_ctx
#print axioms safe_reach_pure
#print axioms sourceRed_lift_pure
#print axioms targetRed_lift_pure
#print axioms sim_lift_prim_step_both
#print axioms sim_lift_base_step_both
#print axioms sim_safe_implies
#print axioms sim_lift_call
#print axioms sim_lift_coind
#print axioms sim_lift_coind_pure
#print axioms sim_lift_base_coind'
