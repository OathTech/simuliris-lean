module

import Simuliris.Simulation.Lifting
import Simuliris.SimuLang.ClassInstances

open Iris Iris.BI Simuliris Simuliris.SimuLang Simuliris.SimuLang.SimpLang

private abbrev unroll (c b : Expr) : Expr := .ite c (b ;; .while_ c b) (.val (.lit .unit))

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
    (ht := pure_while cₜ bₜ) (hs := pure_while cₛ bₛ) trivial trivial $$ Hstep Hinit

end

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
