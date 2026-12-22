module

import Simuliris.Simulation.Behavior

open Simuliris

variable {Λ : Language}

-- The shared initializer shape used in simulang/behavior.v:14–15,52–56.
-- Initial states need not include every state. Observation need only be transitive.
example {G : Type _} (init : G → Λ.state) (wf : G → Prop) (u : Λ.val)
    (obs : Λ.val → Λ.val → Prop) (ht : ∀ x y z, obs x y → obs y z → obs x z) :
    let I := fun t s => ∃ g, wf g ∧ t = init g ∧ s = init g
    let R := ProgRef I (Ident.ofString "main") u obs
    ∀ p₁ p₂ p₃, R p₁ p₂ → R p₂ p₃ → R p₁ p₃ := by
  intro I R
  apply prog_ref_trans I _ _ _ _ ht
  rintro _ _ ⟨_, _, rfl, rfl⟩
  rfl

-- Composition must pass safety back through the intermediate program,
-- and divergence in the opposite direction.
example (I : Λ.state → Λ.state → Prop) (main : Ident) (u : Λ.val) (O : Λ.val → Λ.val → Prop)
    (hi : ∀ t s, I t s → t = s) (ho : ∀ a b c, O a b → O b c → O a c)
    (p₁ p₂ p₃ : Prog Λ) (h₁ : ProgRef I main u O p₁ p₂) (h₂ : ProgRef I main u O p₂ p₃)
    (t s) (h : I t s) (hs : Safe p₃ (ofCall main u) s)
    (hd : FairDiv p₁ [ofCall main u] t) :
    Safe p₁ (ofCall main u) t ∧ FairDiv p₃ [ofCall main u] s := by
  obtain ⟨hdiv, _, hsafe⟩ := prog_ref_trans I main u O hi ho p₁ p₂ p₃ h₁ h₂ t s h hs
  exact ⟨hsafe, hdiv hd⟩

#print axioms has_beh_ub
#print axioms has_beh_div
#print axioms has_beh_ret
#print axioms prog_ref_equiv
#print axioms prog_ref_refl
#print axioms prog_ref_trans
