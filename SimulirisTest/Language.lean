module

import Simuliris.Simulation.Language

open Simuliris Simuliris.GMap Iris

variable {Λ : Language}

-- The source entry point lookup used by simulation/adequacy.v:329.
example (p : Prog Λ) (main : Ident) (u : Λ.val) (σ : Λ.state)
    (h : Safe p (ofCall main u) σ) : ∃ fn, p[main]? = some fn :=
  safe_call_in_prg p Λ.emptyEctx _ σ σ main u h (by rw [fill_empty]; exact .refl _ _)

-- The deterministic clause of pure_step_ctx in simulation/lifting.v:31–34.
example (K : Λ.ectx) (e₁ e₂ : Λ.expr)
    (hr : ∀ p σ, Reducible p e₁ σ)
    (hd : ∀ p σ e' σ' efs, PrimStep p e₁ σ e' σ' efs → σ' = σ ∧ e' = e₂ ∧ efs = [])
    (p : Prog Λ) (σ e' σ' efs) (hs : PrimStep p (Λ.fill K e₁) σ e' σ' efs) :
    σ' = σ ∧ e' = Λ.fill K e₂ ∧ efs = [] := by
  obtain ⟨e'', rfl, hp⟩ := fill_reducible_prim_step p _ _ _ _ K _ (hr p σ) hs
  obtain ⟨rfl, rfl, rfl⟩ := hd p σ e'' σ' efs hp
  exact ⟨rfl, rfl, rfl⟩

-- The selected occurrence changes in place. Forks come after the old suffix.
example (p : Prog Λ) (e e' other child σ σ') (h : PrimStep p e σ e' σ' [child]) :
    PoolStep p [e, e, other] σ 1 [e, e', other, child] σ' :=
  .step 1 [e] e e' [other] [child] σ σ' h rfl

-- A conflicting entry in the outer substitution cannot change the inner one.
example (xs ys : GMap Ident Λ.val) (x : Ident) (v : Λ.val) (h : ys[x]? = some v) :
    (ys ∪ₘ xs)[x]? = some v := by
  rw [lookup_union, h]
  rfl

-- No Nat specialization for the OFEs.
section
variable {SI : Type _} [SIdx SI]
local stepindex SI

example : @exprEquiv SI _ Λ = @exprO SI _ Λ := rfl
example (n : SI) (e e' : Λ.expr) : e ≡{n}≡ e' ↔ e = e' := Iff.rfl
example (n : SI) (i j : ThreadId) : i ≡{n}≡ j ↔ i = j := Iff.rfl
end

#print axioms Stdpp.submseteq_iff_subperm
#print axioms GMap.lookup_union
#print axioms base_redex_unique
#print axioms fill_reducible_prim_step
#print axioms prim_step_call_inv
#print axioms pool_step_iff
#print axioms pool_steps_fill_context
#print axioms pool_safe_sub_pool
#print axioms no_forks_then_prim_step_pool_steps
#print axioms safe_call_in_prg
#print axioms safe_reach_bind
#print axioms pool_safe_safe_reach_stuck
