/-
Copyright (c) Iris developers and Simuliris developers
Released under the BSD 3-Clause license as described in LICENSE.
Port of simuliris/theories/simulation/behavior.v at 669e5f6.
-/
module

public import Simuliris.Simulation.Fairness
public import Simuliris.Simulation.Language

@[expose] public section

namespace Simuliris

variable {Λ : Language} (I : Λ.state → Λ.state → Prop) (main : Ident) (u : Λ.val)
  (O : Λ.val → Λ.val → Prop)

/-- Whole-program refinement from related initial states with a safe source.
A return observes only the head of the pool. Other threads may still be running. -/
@[rocq_alias simuliris.simulation.behavior.prog_ref]
def ProgRef (pₜ pₛ : Prog Λ) : Prop :=
  ∀ σₜ σₛ, I σₜ σₛ → Safe pₛ (ofCall main u) σₛ →
    (FairDiv pₜ [ofCall main u] σₜ → FairDiv pₛ [ofCall main u] σₛ) ∧
    (∀ vₜ Tₜ σₜ' I, PoolSteps pₜ [ofCall main u] σₜ I (ofVal vₜ :: Tₜ) σₜ' →
      ∃ vₛ Tₛ σₛ' J, PoolSteps pₛ [ofCall main u] σₛ J (ofVal vₛ :: Tₛ) σₛ' ∧ O vₜ vₛ) ∧
    Safe pₜ (ofCall main u) σₜ

/-! Contextual refinement depends on language-specific contexts and well-formedness.
The alternative definition here lifts observations to behaviors. -/

@[rocq_alias simuliris.simulation.behavior.beh]
inductive Beh (Λ : Language) where
  | ret (v : Λ.val)
  | diverge
  | undefined

attribute [rocq_alias simuliris.simulation.behavior.BehReturn] Beh.ret
attribute [rocq_alias simuliris.simulation.behavior.BehDiverge] Beh.diverge
attribute [rocq_alias simuliris.simulation.behavior.BehUndefined] Beh.undefined

@[rocq_alias simuliris.simulation.behavior.beh_ref]
inductive BehRef (O : Λ.val → Λ.val → Prop) : Beh Λ → Beh Λ → Prop where
  | val (vₜ vₛ : Λ.val) : O vₜ vₛ → BehRef O (.ret vₜ) (.ret vₛ)
  | div : BehRef O .diverge .diverge
  | undefined (b : Beh Λ) : BehRef O b .undefined

attribute [rocq_alias simuliris.simulation.behavior.ObsBehVal] BehRef.val
attribute [rocq_alias simuliris.simulation.behavior.ObsBehDiv] BehRef.div
attribute [rocq_alias simuliris.simulation.behavior.ObsBehUndefined] BehRef.undefined

@[rocq_alias simuliris.simulation.behavior.has_beh]
inductive HasBeh (p : Prog Λ) : TPool Λ → Λ.state → Beh Λ → Prop where
  | stuck (T σ) : StuckPool p T σ → HasBeh p T σ .undefined
  | div (T σ) : FairDiv p T σ → HasBeh p T σ .diverge
  | ret (v T σ) : HasBeh p (ofVal v :: T) σ (.ret v)
  | step (T σ i T' σ' b) : HasBeh p T' σ' b → PoolStep p T σ i T' σ' → HasBeh p T σ b

attribute [rocq_alias simuliris.simulation.behavior.HasBehStuck] HasBeh.stuck
attribute [rocq_alias simuliris.simulation.behavior.HasBehDiv] HasBeh.div
attribute [rocq_alias simuliris.simulation.behavior.HasBehRet] HasBeh.ret
attribute [rocq_alias simuliris.simulation.behavior.HasBehStep] HasBeh.step

@[rocq_alias simuliris.simulation.behavior.prog_ref_alt]
def ProgRefAlt (pₜ pₛ : Prog Λ) : Prop :=
  ∀ σₜ σₛ bₜ, I σₜ σₛ → HasBeh pₜ [ofCall main u] σₜ bₜ →
    ∃ bₛ, HasBeh pₛ [ofCall main u] σₛ bₛ ∧ BehRef O bₜ bₛ

@[rocq_alias simuliris.simulation.behavior.has_beh_ub]
theorem has_beh_ub (p : Prog Λ) (T σ) : HasBeh p T σ .undefined ↔ PoolReachStuck p T σ := by
  constructor
  · intro h
    generalize hb : Beh.undefined = b at h
    induction h with
    | stuck _ _ hs => exact ⟨_, _, [], .refl _ _, hs⟩
    | div | ret => contradiction
    | step _ _ _ _ _ _ _ hs ih =>
      exact pool_steps_reach_stuck p _ _ _ _ _ ((pool_steps_single p _ _ _ _ _).mp hs) (ih hb)
  · rintro ⟨T', σ', J, hs, hst⟩
    induction hs with
    | refl => exact .stuck _ _ hst
    | step _ _ _ _ _ _ _ _ h _ ih => exact .step _ _ _ _ _ _ (ih hst) h

@[rocq_alias simuliris.simulation.behavior.has_beh_div]
theorem has_beh_div (p : Prog Λ) (T σ) : HasBeh p T σ .diverge ↔ FairDiv p T σ := by
  constructor
  · intro h
    generalize hb : Beh.diverge = b at h
    induction h with
    | stuck | ret => contradiction
    | div _ _ hd => exact hd
    | step _ _ _ _ _ _ _ hs ih => exact fair_div_step p _ _ _ _ _ (ih hb) hs
  · exact .div _ _

@[rocq_alias simuliris.simulation.behavior.has_beh_ret]
theorem has_beh_ret (p : Prog Λ) (T σ v) :
    HasBeh p T σ (.ret v) ↔ ∃ T' σ' I, PoolSteps p T σ I (ofVal v :: T') σ' := by
  constructor
  · intro h
    generalize hb : Beh.ret v = b at h
    induction h with
    | stuck | div => contradiction
    | ret =>
      cases hb
      exact ⟨_, _, [], .refl _ _⟩
    | step _ _ _ _ _ _ _ hs ih =>
      obtain ⟨T'', σ'', J, hsteps⟩ := ih hb
      exact ⟨T'', σ'', _, pool_steps_trans p _ _ _ _ _ _ _ _
        ((pool_steps_single p _ _ _ _ _).mp hs) hsteps⟩
  · rintro ⟨T', σ', J, hs⟩
    generalize ht : ofVal v :: T' = T'' at hs
    induction hs with
    | refl => subst_vars; exact .ret _ _ _
    | step _ _ _ _ _ _ _ _ h _ ih => exact .step _ _ _ _ _ _ (ih ht) h

@[rocq_alias simuliris.simulation.behavior.not_pool_reach_stuck_pool_safe]
theorem not_pool_reach_stuck_pool_safe (p : Prog Λ) (T σ)
    (h : ¬ PoolReachStuck p T σ) : PoolSafe p T σ := by
  intro T' σ' J hs e i hlook
  cases hv : toVal e with
  | some v => exact .inl (by simp [hv])
  | none =>
    right
    rcases Classical.em (Reducible p e σ') with hr | hnr
    · exact hr
    · exact (h ⟨T', σ', J, hs, e, i, hlook, hv, (not_reducible p e σ').mp hnr⟩).elim

@[rocq_alias simuliris.simulation.behavior.prog_ref_to_alt]
theorem prog_ref_to_alt (pₜ pₛ : Prog Λ) (h : ProgRef I main u O pₜ pₛ) :
    ProgRefAlt I main u O pₜ pₛ := by
  intro σₜ σₛ bₜ hi ht
  rcases Classical.em (ReachStuck pₛ (ofCall main u) σₛ) with hub | hno
  · exact ⟨.undefined, (has_beh_ub pₛ _ _).mpr hub, .undefined _⟩
  have hsafe' := not_pool_reach_stuck_pool_safe pₛ _ _ hno
  obtain ⟨hdiv, hret, hsafe⟩ := h σₜ σₛ hi hsafe'
  cases bₜ with
  | ret vₜ =>
    obtain ⟨Tₜ, σₜ', Jₜ, hs⟩ := (has_beh_ret pₜ _ _ vₜ).mp ht
    obtain ⟨vₛ, Tₛ, σₛ', Jₛ, hs', ho⟩ := hret vₜ Tₜ σₜ' Jₜ hs
    exact ⟨.ret vₛ, (has_beh_ret pₛ _ _ vₛ).mpr ⟨Tₛ, σₛ', Jₛ, hs'⟩, .val _ _ ho⟩
  | diverge =>
    exact ⟨.diverge, (has_beh_div pₛ _ _).mpr (hdiv ((has_beh_div pₜ _ _).mp ht)), .div⟩
  | undefined =>
    exact (pool_reach_stuck_not_safe pₜ _ _ ((has_beh_ub pₜ _ _).mp ht) hsafe).elim

@[rocq_alias simuliris.simulation.behavior.prog_ref_from_alt]
theorem prog_ref_from_alt (pₜ pₛ : Prog Λ) (h : ProgRefAlt I main u O pₜ pₛ) :
    ProgRef I main u O pₜ pₛ := by
  intro σₜ σₛ hi hsafe
  have hno : ¬ HasBeh pₛ [ofCall main u] σₛ .undefined := fun hub =>
    pool_reach_stuck_not_safe pₛ _ _ ((has_beh_ub pₛ _ _).mp hub) hsafe
  refine ⟨?_, ?_, ?_⟩
  · intro hdiv
    obtain ⟨bₛ, hb, hr⟩ := h σₜ σₛ .diverge hi ((has_beh_div pₜ _ _).mpr hdiv)
    cases hr with
    | div => exact (has_beh_div pₛ _ _).mp hb
    | undefined => exact (hno hb).elim
  · intro vₜ Tₜ σₜ' Jₜ hs
    obtain ⟨bₛ, hb, hr⟩ := h σₜ σₛ (.ret vₜ) hi
      ((has_beh_ret pₜ _ _ vₜ).mpr ⟨Tₜ, σₜ', Jₜ, hs⟩)
    cases hr with
    | val _ vₛ ho =>
      obtain ⟨Tₛ, σₛ', Jₛ, hs'⟩ := (has_beh_ret pₛ _ _ vₛ).mp hb
      exact ⟨vₛ, Tₛ, σₛ', Jₛ, hs', ho⟩
    | undefined => exact (hno hb).elim
  · rcases Classical.em (Safe pₜ (ofCall main u) σₜ) with ht | hnsafe
    · exact ht
    exfalso
    apply hno
    have hub : HasBeh pₜ [ofCall main u] σₜ .undefined :=
      (has_beh_ub pₜ _ _).mpr (Classical.byContradiction fun hn =>
        hnsafe (not_pool_reach_stuck_pool_safe pₜ _ _ hn))
    obtain ⟨bₛ, hb, hr⟩ := h σₜ σₛ .undefined hi hub
    cases hr
    exact hb

@[rocq_alias simuliris.simulation.behavior.prog_ref_equiv]
theorem prog_ref_equiv (pₜ pₛ : Prog Λ) :
    ProgRef I main u O pₜ pₛ ↔ ProgRefAlt I main u O pₜ pₛ :=
  ⟨prog_ref_to_alt I main u O pₜ pₛ, prog_ref_from_alt I main u O pₜ pₛ⟩

@[rocq_alias simuliris.simulation.behavior.prog_ref_refl]
theorem prog_ref_refl (hi_eq : ∀ σ₁ σ₂, I σ₁ σ₂ → σ₁ = σ₂) (ho_refl : ∀ v, O v v) :
    ∀ p, ProgRef I main u O p p := by
  intro p σₜ σₛ hi hsafe
  obtain rfl := hi_eq σₜ σₛ hi
  exact ⟨id, fun v T σ' J hs => ⟨v, T, σ', J, hs, ho_refl v⟩, hsafe⟩

@[rocq_alias simuliris.simulation.behavior.prog_ref_trans]
theorem prog_ref_trans (hi_eq : ∀ σ₁ σ₂, I σ₁ σ₂ → σ₁ = σ₂)
    (ho_trans : ∀ v₁ v₂ v₃, O v₁ v₂ → O v₂ v₃ → O v₁ v₃) :
    ∀ p₁ p₂ p₃, ProgRef I main u O p₁ p₂ → ProgRef I main u O p₂ p₃ → ProgRef I main u O p₁ p₃ := by
  intro p₁ p₂ p₃ h₁ h₂ σ₁ σ₃ hi hsafe₃
  have he := hi_eq σ₁ σ₃ hi
  subst σ₃
  obtain ⟨hdiv₂₃, hret₂₃, hsafe₂⟩ := h₂ σ₁ σ₁ hi hsafe₃
  obtain ⟨hdiv₁₂, hret₁₂, hsafe₁⟩ := h₁ σ₁ σ₁ hi hsafe₂
  refine ⟨fun hd => hdiv₂₃ (hdiv₁₂ hd), ?_, hsafe₁⟩
  intro v₁ T₁ σ₁' J₁ hs₁
  obtain ⟨v₂, T₂, σ₂', J₂, hs₂, ho₁₂⟩ := hret₁₂ v₁ T₁ σ₁' J₁ hs₁
  obtain ⟨v₃, T₃, σ₃', J₃, hs₃, ho₂₃⟩ := hret₂₃ v₂ T₂ σ₂' J₂ hs₂
  exact ⟨v₃, T₃, σ₃', J₃, hs₃, ho_trans v₁ v₂ v₃ ho₁₂ ho₂₃⟩

end Simuliris
