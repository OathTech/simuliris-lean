/-
Copyright (c) Iris developers and Simuliris developers
Released under the BSD 3-Clause license as described in LICENSE.
Port of simuliris/theories/simulation/lifting.v at 669e5f6.
-/
module

public import Simuliris.Std.Relation
public import Simuliris.Simulation.Language
public import Simuliris.Simulation.Slsls
public import Iris.BI.Lib.Fixpoint
public import Iris.ProofMode

/-! Pure, primitive and base steps, safety, and lifting into local simulations. -/

@[expose] public section

namespace Simuliris
open Iris Iris.BI Iris.OFE Stdpp
local stepindex Nat

section Lang
variable {Λ : Language}

@[rocq_alias simuliris.simulation.lifting.pure_step]
structure PureStep (e₁ e₂ : Λ.expr) : Prop where
  safe (P σ₁) : Reducible P e₁ σ₁
  det (P σ₁ e₂' σ₂ efs) :
    PrimStep P e₁ σ₁ e₂' σ₂ efs → σ₂ = σ₁ ∧ e₂' = e₂ ∧ efs = []

attribute [rocq_alias simuliris.simulation.lifting.Build_pure_step] PureStep.mk
attribute [rocq_alias simuliris.simulation.lifting.pure_step_safe] PureStep.safe
attribute [rocq_alias simuliris.simulation.lifting.pure_step_det] PureStep.det

@[rocq_alias simuliris.simulation.lifting.pure_steps_tp]
abbrev PureStepsTP : List Λ.expr → List Λ.expr → Prop :=
  List.Forall₂ (FromMathlib.Relation.ReflTransGen (PureStep (Λ := Λ)))

@[ipm_class, rocq_alias simuliris.simulation.lifting.PureExec]
class PureExec (φ : semiOutParamIPM .out Prop) (n : semiOutParamIPM .out Nat) (e₁ : Λ.expr)
    (e₂ : semiOutParamIPM .out Λ.expr) : Prop where
  pureExec : φ → Relation.Iterate PureStep n e₁ e₂

attribute [rocq_alias simuliris.simulation.lifting.pure_exec] PureExec.pureExec
export PureExec (pureExec)

scoped instance : CoeFun Λ.ectx (fun _ => Λ.expr → Λ.expr) := ⟨Λ.fill⟩

@[rocq_alias simuliris.simulation.lifting.pure_step_ctx]
theorem pure_step_ctx (K : Λ.ectx) (e₁ e₂ : Λ.expr) (hp : PureStep e₁ e₂) :
    PureStep (K e₁) (K e₂) := by
  obtain ⟨hred, hstep⟩ := hp
  constructor
  · intro P σ
    obtain ⟨e, σ', efs, h⟩ := hred P σ
    exact ⟨K e, σ', efs, fill_prim_step _ _ _ _ _ _ _ h⟩
  · intro P σ₁ e₂' σ₂ efs h
    obtain ⟨e₂'', rfl, h'⟩ := fill_reducible_prim_step _ _ _ _ _ _ _ (hred P σ₁) h
    obtain ⟨rfl, rfl, rfl⟩ := hstep _ _ _ _ _ h'
    exact ⟨rfl, rfl, rfl⟩

@[rocq_alias simuliris.simulation.lifting.pure_step_nsteps_ctx]
theorem pure_step_nsteps_ctx (K : Λ.ectx) (n) (e₁ e₂ : Λ.expr)
    (h : Relation.Iterate PureStep n e₁ e₂) : Relation.Iterate PureStep n (K e₁) (K e₂) :=
  nsteps_congruence PureStep (Λ.fill K) PureStep n e₁ e₂ (pure_step_ctx K) h

@[rocq_alias simuliris.simulation.lifting.rtc_pure_step_ctx]
theorem rtc_pure_step_ctx (K : Λ.ectx) (e₁ e₂ : Λ.expr)
    (h : FromMathlib.Relation.ReflTransGen PureStep e₁ e₂) :
    FromMathlib.Relation.ReflTransGen PureStep (K e₁) (K e₂) :=
  rtc_congruence PureStep (Λ.fill K) PureStep e₁ e₂ (pure_step_ctx K) h

/-- Kept explicit since unrestricted instance search would apply this too broadly. -/
@[rocq_alias simuliris.simulation.lifting.pure_exec_ctx]
theorem pure_exec_ctx (K : Λ.ectx) (φ n) (e₁ e₂ : Λ.expr) (hp : PureExec φ n e₁ e₂) :
    PureExec φ n (K e₁) (K e₂) :=
  ⟨fun hφ => pure_step_nsteps_ctx K n _ _ (hp.pureExec hφ)⟩

@[rocq_alias simuliris.simulation.lifting.pure_base_step]
structure PureBaseStep (e₁ e₂ : Λ.expr) : Prop where
  safe (P σ₁) : BaseReducible P e₁ σ₁
  det (P σ₁ e₂' σ₂ efs) :
    Λ.baseStep P e₁ σ₁ e₂' σ₂ efs → σ₂ = σ₁ ∧ e₂' = e₂ ∧ efs = []

attribute [rocq_alias simuliris.simulation.lifting.Build_pure_base_step] PureBaseStep.mk
attribute [rocq_alias simuliris.simulation.lifting.pure_base_step_safe] PureBaseStep.safe
attribute [rocq_alias simuliris.simulation.lifting.pure_base_step_det] PureBaseStep.det

@[rocq_alias simuliris.simulation.lifting.pure_base_step_pure_step]
theorem pure_base_step_pure_step (e₁ e₂ : Λ.expr) (hp : PureBaseStep e₁ e₂) : PureStep e₁ e₂ := by
  obtain ⟨hs, hd⟩ := hp
  constructor
  · intro P σ
    obtain ⟨e', σ', efs, h⟩ := hs P σ
    exact ⟨e', σ', efs, base_prim_step _ _ _ _ _ _ h⟩
  · intro P σ e' σ' efs h
    exact hd _ _ _ _ _ (base_reducible_prim_step _ _ _ _ _ _ (hs P σ) h)

@[ipm_class, rocq_alias simuliris.simulation.lifting.SafeImplies]
class SafeImplies (φ : semiOutParamIPM .out Prop) (P : Iris.ProofMode.uncheckedInParam (Prog Λ))
    (e : Λ.expr) (σ : Iris.ProofMode.uncheckedInParam Λ.state) : Prop where
  safeImplies : Safe P e σ → φ

attribute [rocq_alias simuliris.simulation.lifting.safe_implies] SafeImplies.safeImplies
export SafeImplies (safeImplies)

/-- Invert the initial step of a safe redex when its strict operands are values. -/
theorem SafeImplies.of_base_step {φ : Prop} {P : Prog Λ} {e : Λ.expr} {σ : Λ.state}
    (hv : toVal e = none) (hsub : SubRedexesAreValues e)
    (step : ∀ e' σ' efs, Λ.baseStep P e σ e' σ' efs → φ) : SafeImplies φ P e σ := by
  constructor
  intro hs
  obtain hval | ⟨e', σ', efs, h⟩ := hs _ _ _ (.refl ..) _ 0 rfl
  · exact (Option.not_isSome_iff_eq_none.mpr hv hval).elim
  exact step e' σ' efs (prim_base_step _ _ _ _ _ _ h hsub)

@[rocq_alias simuliris.simulation.lifting.safe_implies_weaken]
theorem safe_implies_weaken (P : Prog Λ) (e σ) (φ ψ : Prop) (hw : φ → ψ)
    (hi : SafeImplies φ P e σ) : SafeImplies ψ P e σ :=
  ⟨fun hs => hw (hi.safeImplies hs)⟩

@[rocq_alias simuliris.simulation.lifting.safe_prim_step]
theorem safe_prim_step (P : Prog Λ) (e σ) (hsafe : Safe P e σ) (e' σ')
    (hp : PrimStep P e σ e' σ' []) : Safe P e' σ' := by
  refine pool_steps_safe P [e] [0] [e'] σ σ' ?_ hsafe
  exact .step _ [e'] _ _ σ' _ _ _ (.step 0 [] e e' [] [] σ σ' hp rfl) (.refl _ _)

@[rocq_alias simuliris.simulation.lifting.irreducible_reach_stuck]
theorem irreducible_reach_stuck (P : Prog Λ) (e σ) (hv : toVal e = none)
    (hi : Irreducible P e σ) : ReachStuck P e σ :=
  ⟨[e], σ, [], .refl _ _, e, 0, rfl, hv, hi⟩

@[rocq_alias simuliris.simulation.lifting.pool_safe_implies]
theorem pool_safe_implies {P : Prog Λ} {e σ φ} {T : TPool Λ} {π : Nat} {K : Λ.ectx}
    [hi : SafeImplies φ P e σ] (hsafe : PoolSafe P T σ) (ht : T[π]? = some (K e)) : φ :=
  hi.safeImplies (fill_safe _ _ _ _ (pool_safe_threads_safe _ _ _ _ _ hsafe ht))

@[rocq_alias simuliris.simulation.lifting.safe_reach_safe_implies]
theorem safe_reach_safe_implies (e : Λ.expr) (σ Φ) (P : Prog Λ) (φ : Prop)
    [hi : SafeImplies φ P e σ] (h : φ → SafeReach P e σ Φ) : SafeReach P e σ Φ :=
  fun hs => h (hi.safeImplies hs) hs

@[rocq_alias simuliris.simulation.lifting.pool_safe_implies_app]
opaque pool_safe_implies_app (e : Λ.expr) (T : TPool Λ) (π : Nat) (K : Λ.ectx)
    (σ) (P : Prog Λ) (φ : Prop) (Q : Sort _) [hi : SafeImplies φ P e σ]
    (ht : T[π]? = some (K e)) (hsafe : PoolSafe P T σ) (h : φ → Q) : Q :=
  h (pool_safe_implies hsafe ht)

@[rocq_alias simuliris.simulation.lifting.safe_reach_pure]
theorem safe_reach_pure (e e' : Λ.expr) (n σ) (P : Prog Λ) (φ Φ) [hp : PureExec φ n e e']
    (hφ : φ) (hr : SafeReach P e' σ Φ) : SafeReach P e σ Φ := by
  have hs := hp.pureExec hφ
  clear hp
  induction hs using Relation.Iterate.head_induction_on with
  | rfl => exact hr
  | head e₂ hstep _ ih =>
    obtain ⟨hsafe, hdet⟩ := hstep
    obtain ⟨e', σ', efs, hprim⟩ := hsafe P σ
    obtain ⟨rfl, rfl, rfl⟩ := hdet _ _ _ _ _ hprim
    exact safe_reach_step _ _ _ _ _ _ hprim ih

end Lang

section FixSim
variable {PROP : Type _} [BI PROP] [BIUpdate PROP] [BIAffine PROP]
    {Λ : Language} [SimulirisGS PROP Λ]
local bi PROP

omit [BIUpdate PROP] [BIAffine PROP] in
@[rocq_alias simuliris.simulation.lifting.state_interp_pure_step]
theorem stateInterp_pure_step (Pₜ : Prog Λ) (σₜ Pₛ σₛ eₛ) (T : TPool Λ) (eₛ') (Kₛ : Λ.ectx)
    (π : ThreadId) (hp : PureStep eₛ eₛ') (ht : T[π]? = some (Kₛ eₛ)) :
    ⊢ stateInterp (PROP := PROP) Pₜ σₜ Pₛ σₛ T -∗
      stateInterp Pₜ σₜ Pₛ σₛ (T.set π (Kₛ eₛ')) := by
  obtain ⟨hsafe, hdet⟩ := hp
  apply stateInterp_pure_prim_step _ _ _ _ _ _ _ _ ht
  intro σ
  apply fill_prim_step
  obtain ⟨e', σ', efs, hprim⟩ := hsafe Pₛ σ
  obtain ⟨rfl, rfl, rfl⟩ := hdet _ _ _ _ _ hprim
  exact hprim

/-! Pure reduction. -/

@[rocq_alias simuliris.simulation.lifting.source_red_lift_pure]
theorem sourceRed_lift_pure (π : ThreadId) (Ψ : Λ.expr → PROP) (m) (eₛ₁ eₛ₂ : Λ.expr) (φ)
    (hp : PureExec φ m eₛ₁ eₛ₂) (hφ : φ) : sourceRed eₛ₂ π Ψ ⊢ sourceRed eₛ₁ π Ψ := by
  have hs := hp.pureExec hφ
  clear hp
  induction hs using Relation.Iterate.head_induction_on with
  | rfl => exact entails_refl
  | head u hstep _ ih =>
    apply entails_trans ih
    iintro Hs
    iapply sourceRed_step
    iintro %_ %_ %Pₛ %σₛ %_ %_ ⟨Hstate, %h⟩
    imodintro
    iexists u, σₛ
    iframe Hs
    obtain ⟨e', σ', efs, hprim⟩ := hstep.safe Pₛ σₛ
    obtain ⟨rfl, rfl, rfl⟩ := hstep.det _ _ _ _ _ hprim
    isplitr
    · ipureintro
      exact .step _ _ _ _ _ _ hprim (.refl _ _)
    iapply stateInterp_pure_step _ _ _ _ _ _ _ _ _ hstep h.1 $$ Hstate

@[rocq_alias simuliris.simulation.lifting.target_red_lift_pure]
theorem targetRed_lift_pure (Ψ : Λ.expr → PROP) (n) (e₁ e₂ : Λ.expr) (φ)
    (hp : PureExec φ n e₁ e₂) (hφ : φ) : targetRed e₂ Ψ ⊢ targetRed e₁ Ψ := by
  have hs := hp.pureExec hφ
  clear hp
  induction hs using Relation.Iterate.head_induction_on with
  | rfl => exact entails_refl
  | head t hp _ ih =>
    apply entails_trans ih
    iintro Ht
    iapply targetRed_step
    iintro %_ %_ %_ %_ %_ Hstate
    imodintro
    isplitr
    · ipureintro
      exact hp.safe _ _
    iintro %_ %_ %_ %hstep
    imodintro
    obtain ⟨rfl, rfl, rfl⟩ := hp.det _ _ _ _ _ hstep
    iframe
    ipureintro
    rfl

/-! Primitive reduction. -/

@[rocq_alias simuliris.simulation.lifting.sim_lift_prim_step_both]
theorem sim_lift_prim_step_both (π : ThreadId) (eₜ eₛ : Λ.expr) (Φ : ExprRel PROP Λ) :
    ⊢ (∀ Pₜ Pₛ σₜ σₛ T (K : Λ.ectx),
        stateInterp Pₜ σₜ Pₛ σₛ T ∗ ⌜T[π]? = some (K eₛ) ∧ PoolSafe Pₛ T σₛ⌝ ==∗
        ⌜Reducible Pₜ eₜ σₜ⌝ ∗
        ∀ t efsₜ σₜ', ⌜PrimStep Pₜ eₜ σₜ t σₜ' efsₜ⌝ ==∗
        ∃ u efsₛ σₛ', ⌜PrimStep Pₛ eₛ σₛ u σₛ' efsₛ⌝ ∗
          stateInterp Pₜ σₜ' Pₛ σₛ' (T.set π (K u) ++ efsₛ) ∗ t ⪯{π} u [{ Φ }] ∗
          ([∗list] i ↦ x;y ∈ efsₜ;efsₛ,
            x ⪯{T.length + i} y [{ liftPost (extRel (T.length + i)) }])) -∗
      eₜ ⪯{π} eₛ [{ Φ }] := by
  iintro Hsim
  iapply (simExpr_unfold ..).mpr
  iintro %Pₜ %σₜ %Pₛ %σₛ %T %K Hstate
  imod Hsim $$ %Pₜ %Pₛ %σₜ %σₛ %T %K Hstate with ⟨Hred, Hsim⟩
  imodintro
  iright
  ileft
  iframe Hred
  iintro %_ %_ %_ Hstep
  imod Hsim $$ Hstep with ⟨%u, %efsₛ, %σₛ', Hs, Hsi, Hsim, Hefs⟩
  imodintro
  iright
  iexists eₛ, u, σₛ, σₛ', efsₛ
  iframe
  ipureintro
  exact .refl _ _

@[rocq_alias simuliris.simulation.lifting.sim_lift_prim_step_target]
theorem sim_lift_prim_step_target (eₜ eₛ : Λ.expr) (Φ : ExprRel PROP Λ) (π : ThreadId) :
    ⊢ (∀ Pₜ Pₛ σₜ σₛ T (K : Λ.ectx),
        stateInterp Pₜ σₜ Pₛ σₛ T ∗ ⌜T[π]? = some (K eₛ) ∧ PoolSafe Pₛ T σₛ⌝ ==∗
        ⌜Reducible Pₜ eₜ σₜ⌝ ∗
        ∀ t efsₜ σₜ', ⌜PrimStep Pₜ eₜ σₜ t σₜ' efsₜ⌝ ==∗
          ⌜efsₜ = []⌝ ∗ stateInterp Pₜ σₜ' Pₛ σₛ T ∗ t ⪯{π} eₛ [{ Φ }]) -∗
      eₜ ⪯{π} eₛ [{ Φ }] := by
  iintro Ha
  iapply sim_step_target
  iintro %Pₜ %Pₛ %σₜ %σₛ %T %K ⟨Hstate, %h⟩
  imod Ha $$ %Pₜ %Pₛ %σₜ %σₛ %T %K [Hstate] with ⟨Hred, Hev⟩
  · iframe Hstate
    ipureintro
    exact h
  imodintro
  iframe Hred
  iintro %_ %_ %_ Htarget
  imod Hev $$ Htarget with ⟨Hnf, Hsi, Hev⟩
  imodintro
  iexists eₛ, σₛ
  rw [list_insert_id h.1]
  iframe
  ipureintro
  exact .refl _ _

@[rocq_alias simuliris.simulation.lifting.sim_lift_prim_step_source]
theorem sim_lift_prim_step_source (eₜ eₛ : Λ.expr) (Φ : ExprRel PROP Λ) (π : ThreadId) :
    ⊢ (∀ Pₜ Pₛ σₜ σₛ T (K : Λ.ectx),
        stateInterp Pₜ σₜ Pₛ σₛ T ∗ ⌜T[π]? = some (K eₛ) ∧ PoolSafe Pₛ T σₛ⌝ ==∗
        ∃ u σₛ', ⌜PrimStep Pₛ eₛ σₛ u σₛ' []⌝ ∗
          stateInterp Pₜ σₜ Pₛ σₛ' (T.set π (K u)) ∗ eₜ ⪯{π} u [{ Φ }]) -∗
      eₜ ⪯{π} eₛ [{ Φ }] := by
  iintro Hsource
  iapply sim_step_source
  iintro %Pₛ %σₛ %Pₜ %σₜ %T %K Hstate
  imod Hsource $$ %Pₜ %Pₛ %σₜ %σₛ %T %K Hstate with ⟨%u, %σₛ', %hs, Hstate⟩
  imodintro
  iexists u, σₛ'
  iframe
  ipureintro
  exact .step _ _ _ _ _ _ hs (.refl _ _)

/-! Head reduction. -/

@[rocq_alias simuliris.simulation.lifting.sim_lift_base_step_target]
theorem sim_lift_base_step_target (eₜ eₛ : Λ.expr) (Φ : ExprRel PROP Λ) (π : ThreadId) :
    ⊢ (∀ Pₜ Pₛ σₜ σₛ T (K : Λ.ectx),
        stateInterp Pₜ σₜ Pₛ σₛ T ∗ ⌜T[π]? = some (K eₛ) ∧ PoolSafe Pₛ T σₛ⌝ ==∗
        ⌜BaseReducible Pₜ eₜ σₜ⌝ ∗
        ∀ t efsₜ σₜ', ⌜Λ.baseStep Pₜ eₜ σₜ t σₜ' efsₜ⌝ ==∗
          ⌜efsₜ = []⌝ ∗ stateInterp Pₜ σₜ' Pₛ σₛ T ∗ t ⪯{π} eₛ [{ Φ }]) -∗
      eₜ ⪯{π} eₛ [{ Φ }] := by
  iintro Htarget
  iapply sim_lift_prim_step_target
  iintro %_ %_ %_ %_ %_ %_ Hstate
  imod Htarget $$ Hstate with ⟨%hred, Hstep⟩
  imodintro
  isplitr
  · ipureintro
    exact base_prim_reducible _ _ _ hred
  iintro %t %efsₜ %σₜ' %hprim
  iapply Hstep $$ %t %efsₜ %σₜ'
  ipureintro
  exact base_reducible_prim_step _ _ _ _ _ _ hred hprim

@[rocq_alias simuliris.simulation.lifting.sim_lift_base_step_source]
theorem sim_lift_base_step_source (eₜ eₛ : Λ.expr) (Φ : ExprRel PROP Λ) (π : ThreadId) :
    ⊢ (∀ Pₜ Pₛ σₜ σₛ T (K : Λ.ectx),
        stateInterp Pₜ σₜ Pₛ σₛ T ∗ ⌜T[π]? = some (K eₛ) ∧ PoolSafe Pₛ T σₛ⌝ ==∗
        ∃ u σₛ', ⌜Λ.baseStep Pₛ eₛ σₛ u σₛ' []⌝ ∗ |==>
          (stateInterp Pₜ σₜ Pₛ σₛ' (T.set π (K u)) ∗ eₜ ⪯{π} u [{ Φ }])) -∗
      eₜ ⪯{π} eₛ [{ Φ }] := by
  iintro Hsource
  iapply sim_lift_prim_step_source
  iintro %_ %_ %_ %_ %_ %_ Hstate
  imod Hsource $$ Hstate with ⟨%u, %σₛ', %hs, Hstate⟩
  imod Hstate
  imodintro
  iexists u, σₛ'
  iframe
  ipureintro
  exact base_prim_step _ _ _ _ _ _ hs

@[rocq_alias simuliris.simulation.lifting.sim_lift_base_step_both]
theorem sim_lift_base_step_both (eₜ eₛ : Λ.expr) (Φ : ExprRel PROP Λ) (π : ThreadId) :
    ⊢ (∀ Pₜ Pₛ σₜ σₛ T (K : Λ.ectx),
        stateInterp Pₜ σₜ Pₛ σₛ T ∗ ⌜T[π]? = some (K eₛ) ∧ PoolSafe Pₛ T σₛ⌝ ==∗
        ⌜BaseReducible Pₜ eₜ σₜ⌝ ∗
        ∀ t efsₜ σₜ', ⌜Λ.baseStep Pₜ eₜ σₜ t σₜ' efsₜ⌝ ==∗
        ∃ u efsₛ σₛ', ⌜Λ.baseStep Pₛ eₛ σₛ u σₛ' efsₛ⌝ ∗
          stateInterp Pₜ σₜ' Pₛ σₛ' (T.set π (K u) ++ efsₛ) ∗ t ⪯{π} u [{ Φ }] ∗
          ([∗list] i ↦ x;y ∈ efsₜ;efsₛ,
            x ⪯{T.length + i} y [{ liftPost (extRel (T.length + i)) }])) -∗
      eₜ ⪯{π} eₛ [{ Φ }] := by
  iintro Hsim
  iapply sim_lift_prim_step_both
  iintro %_ %_ %_ %_ %_ %_ Hstate
  imod Hsim $$ Hstate with ⟨%hred, Hstep⟩
  imodintro
  isplitr
  · ipureintro
    exact base_prim_reducible _ _ _ hred
  iintro %t %efsₜ %σₜ' %hprim
  imod Hstep $$ %t %efsₜ %σₜ' [] with ⟨%u, %efsₛ, %σₛ', %hs, Hstate, Hsim⟩
  · ipureintro
    exact base_reducible_prim_step _ _ _ _ _ _ hred hprim
  imodintro
  iexists u, efsₛ, σₛ'
  iframe
  ipureintro
  exact base_prim_step _ _ _ _ _ _ hs

/-! Stuckness. -/

@[rocq_alias simuliris.simulation.lifting.source_red_safe_reach]
theorem sourceRed_safe_reach (φ : Prop) (eₛ : Λ.expr) (Ψ : Λ.expr → PROP) (π : ThreadId)
    (hsr : ∀ Pₛ σₛ, SafeReach Pₛ eₛ σₛ fun _ _ => φ) :
    ⊢ (⌜φ⌝ -∗ sourceRed eₛ π Ψ) -∗ sourceRed eₛ π Ψ := by
  iintro Hs
  rw [(sourceRed_unfold eₛ π Ψ).to_eq]
  iintro %_ %_ %Pₛ %σₛ %_ %_ ⟨Hstate, %h⟩
  obtain ⟨_, _, _, hφ⟩ := hsr Pₛ σₛ
    (fill_safe _ _ _ _ (pool_safe_threads_safe _ _ _ _ _ h.2 h.1))
  iapply Hs $$ %hφ
  iframe Hstate
  ipureintro
  exact h

@[rocq_alias simuliris.simulation.lifting.source_red_safe_implies]
theorem sourceRed_safe_implies (φ : Prop) (eₛ : Λ.expr) (Ψ : Λ.expr → PROP) (π : ThreadId)
    (hs : ∀ Pₛ σₛ, SafeImplies φ Pₛ eₛ σₛ) :
    ⊢ (⌜φ⌝ -∗ sourceRed eₛ π Ψ) -∗ sourceRed eₛ π Ψ := by
  iintro Hs
  rw [(sourceRed_unfold eₛ π Ψ).to_eq]
  iintro %_ %_ %Pₛ %σₛ %_ %_ ⟨Hstate, %h⟩
  have hφ := (hs Pₛ σₛ).safeImplies (fill_safe _ _ _ _ (pool_safe_threads_safe _ _ _ _ _ h.2 h.1))
  iapply Hs $$ %hφ
  iframe Hstate
  ipureintro
  exact h

@[rocq_alias simuliris.simulation.lifting.sim_safe_implies]
theorem sim_safe_implies (φ : Prop) (eₛ eₜ : Λ.expr) (Φ : ExprRel PROP Λ) (π : ThreadId)
    (hs : ∀ Pₛ σₛ, SafeImplies φ Pₛ eₛ σₛ) :
    (⌜φ⌝ -∗ eₜ ⪯{π} eₛ [{ Φ }]) ⊢ eₜ ⪯{π} eₛ [{ Φ }] := by
  iintro Hs
  rw [(simExpr_unfold Φ π eₜ eₛ).to_eq]
  iintro %_ %_ %Pₛ %σₛ %_ %_ ⟨Hstate, %h⟩
  have hφ := (hs Pₛ σₛ).safeImplies (fill_safe _ _ _ _ (pool_safe_threads_safe _ _ _ _ _ h.2 h.1))
  iapply Hs $$ %hφ
  iframe Hstate
  ipureintro
  exact h

@[rocq_alias simuliris.simulation.lifting.target_red_lift_base_step]
theorem targetRed_lift_base_step (Ψ : Λ.expr → PROP) (eₜ : Λ.expr) :
    ⊢ (∀ Pₜ σₜ Pₛ σₛ T, stateInterp Pₜ σₜ Pₛ σₛ T ==∗
        ⌜BaseReducible Pₜ eₜ σₜ⌝ ∗ ∀ t efsₜ σₜ', ⌜Λ.baseStep Pₜ eₜ σₜ t σₜ' efsₜ⌝ ==∗
        ⌜efsₜ = []⌝ ∗ stateInterp Pₜ σₜ' Pₛ σₛ T ∗ targetRed t Ψ) -∗
      targetRed eₜ Ψ := by
  iintro Htarget
  iapply targetRed_step
  iintro %_ %_ %_ %_ %_ Hstate
  imod Htarget $$ Hstate with ⟨%hred, Hstep⟩
  imodintro
  isplitr
  · ipureintro
    exact base_prim_reducible _ _ _ hred
  iintro %t %σₜ' %efsₜ %hprim
  iapply Hstep $$ %t %efsₜ %σₜ'
  ipureintro
  exact base_reducible_prim_step _ _ _ _ _ _ hred hprim

@[rocq_alias simuliris.simulation.lifting.source_red_lift_base_step]
theorem sourceRed_lift_base_step (Ψ : Λ.expr → PROP) (eₛ : Λ.expr) (π : ThreadId) :
    ⊢ (∀ Pₜ σₜ Pₛ σₛ T (K : Λ.ectx),
        stateInterp Pₜ σₜ Pₛ σₛ T ∗ ⌜T[π]? = some (Λ.fill K eₛ) ∧ PoolSafe Pₛ T σₛ⌝ ==∗
        ∃ u σₛ', ⌜Λ.baseStep Pₛ eₛ σₛ u σₛ' []⌝ ∗
          |==> (stateInterp Pₜ σₜ Pₛ σₛ' (T.set π (K u)) ∗ sourceRed u π Ψ)) -∗
      sourceRed eₛ π Ψ := by
  iintro Hsource
  iapply sourceRed_step
  iintro %_ %_ %_ %_ %_ %_ Hstate
  imod Hsource $$ Hstate with ⟨%u, %σₛ', %hs, Hstate⟩
  imod Hstate
  imodintro
  iexists u, σₛ'
  iframe
  ipureintro
  exact .step _ _ _ _ _ _ (base_prim_step _ _ _ _ _ _ hs) (.refl _ _)

@[rocq_alias simuliris.simulation.lifting.sim_lift_call]
theorem sim_lift_call (Φ : ExprRel PROP Λ) (fn : Ident) (vₜ vₛ : Λ.val) (π : ThreadId) :
    ⊢ extRel π vₜ vₛ -∗
      (∀ t u, extRel π t u -∗ Φ (ofVal t) (ofVal u)) -∗
      (ofCall fn vₜ) ⪯{π} (ofCall fn vₛ) [{ Φ }] := by
  iintro Hom Hv
  iapply (simExpr_unfold ..).mpr
  iintro %_ %_ %_ %σₛ %_ %_ ⟨Hstate, %h⟩
  imodintro
  iright
  iright
  iexists fn, Λ.emptyEctx, vₜ, Λ.emptyEctx, vₛ, σₛ
  simp only [fill_empty]
  iframe Hom
  isplitr
  · ipureintro
    exact .refl _ _
  rw [list_insert_id h.1]
  iframe Hstate
  iintro %_ %_ Hv'
  iapply simExpr_base
  iapply Hv $$ Hv'

/-! Coinduction. A synchronized step guards each return to the invariant.
The postcondition may also be reached before either side is a value. -/

@[rocq_alias simuliris.simulation.lifting.sim_lift_coind]
theorem sim_lift_coind (inv : ExprRel PROP Λ) (eₜ eₛ : Λ.expr) (Φ : ExprRel PROP Λ) (π : ThreadId) :
    ⊢ (□ ∀ t u Pₜ Pₛ σₜ σₛ T (K : Λ.ectx),
        inv t u -∗ stateInterp Pₜ σₜ Pₛ σₛ T ∗ ⌜T[π]? = some (K u) ∧ PoolSafe Pₛ T σₛ⌝ ==∗
        ⌜Reducible Pₜ t σₜ⌝ ∗
        ∀ t' efsₜ σₜ', ⌜PrimStep Pₜ t σₜ t' σₜ' efsₜ⌝ ==∗
        ∃ u' σₛ', ⌜efsₜ = []⌝ ∗ ⌜PrimStep Pₛ u σₛ u' σₛ' []⌝ ∗
          stateInterp Pₜ σₜ' Pₛ σₛ' (T.set π (K u')) ∗
          t' ⪯{π} u' [{ fun x y => iprop(Φ x y ∨ inv x y) }]) -∗
      inv eₜ eₛ -∗ eₜ ⪯{π} eₛ [{ Φ }] := by
  let F : SimFunc PROP Λ := fun Ψ i t u =>
    iprop((∀ x y, Φ x y -∗ Ψ x y) ∗ ⌜π = i⌝ ∗ inv t u)
  iintro #H Hinv
  have hne : NonExpansive F := by
    constructor
    intro n Ψ Ψ' h i t u
    exact sep_ne.ne (forall_ne fun x => forall_ne fun y => wand_ne.ne .rfl (h x y)) .rfl
  iapply simExpr_paco F _ _ _ _ hne $$ [] [Hinv]
  · iintro !> %Ψ %i %t %u ⟨Himpl, %hi, Hinv⟩
    subst i
    unfold lockStep
    iintro %Pₜ %σₜ %Pₛ %σₛ %T %K Hs
    imod H $$ %t %u %Pₜ %Pₛ %σₜ %σₛ %T %K Hinv Hs with ⟨Hred, Hcont⟩
    imodintro
    iframe Hred
    iintro %t' %σₜ' %efsₜ Hstep
    imod Hcont $$ Hstep with ⟨%u', %σₛ', H₁, H₂, H₃, H₄⟩
    imodintro
    iexists u', σₛ'
    unfold StepNoFork
    iframe H₁ H₂ H₃
    unfold joinExpr F
    iapply simExpr_mono $$ [Himpl] H₄
    iintro %_ %_ ⟨HΦ|Hinv⟩
    · iright
      iapply Himpl $$ HΦ
    · ileft
      iframe
      ipureintro
      rfl
  · unfold F
    iframe Hinv
    isplit
    · iintro %_ %_ HΦ
      iexact HΦ
    · ipureintro
      rfl

@[rocq_alias simuliris.simulation.lifting.sim_lift_base_coind]
theorem sim_lift_base_coind (inv : ExprRel PROP Λ) (eₜ eₛ : Λ.expr) (Φ : ExprRel PROP Λ) (π : ThreadId) :
    ⊢ (□ ∀ t u Pₜ Pₛ σₜ σₛ T (K : Λ.ectx),
        inv t u -∗ stateInterp Pₜ σₜ Pₛ σₛ T ∗ ⌜T[π]? = some (K u) ∧ PoolSafe Pₛ T σₛ⌝ ==∗
        ⌜BaseReducible Pₜ t σₜ⌝ ∗
        ∀ t' efsₜ σₜ', ⌜Λ.baseStep Pₜ t σₜ t' σₜ' efsₜ⌝ ==∗
        ∃ u' σₛ', ⌜efsₜ = []⌝ ∗ ⌜Λ.baseStep Pₛ u σₛ u' σₛ' []⌝ ∗
          stateInterp Pₜ σₜ' Pₛ σₛ' (T.set π (K u')) ∗
          t' ⪯{π} u' [{ fun x y => iprop(Φ x y ∨ inv x y) }]) -∗
      inv eₜ eₛ -∗ eₜ ⪯{π} eₛ [{ Φ }] := by
  iintro #Ha Hinv
  iapply sim_lift_coind $$ [] Hinv
  iintro !> %_ %_ %_ %_ %_ %_ %_ %_ Hinv Hstate
  imod Ha $$ Hinv Hstate with ⟨%hred, Hs⟩
  imodintro
  isplitr
  · ipureintro
    exact base_prim_reducible _ _ _ hred
  iintro %t' %efsₜ %σₜ' %hprim
  imod Hs $$ %t' %efsₜ %σₜ' [] with ⟨%u', %σₛ', Hnf, %hhead, Hstate, Hs⟩
  · ipureintro
    exact base_reducible_prim_step _ _ _ _ _ _ hred hprim
  imodintro
  iexists u', σₛ'
  iframe
  ipureintro
  exact base_prim_step _ _ _ _ _ _ hhead

/-- Guard the invariant with one pure step on both sides. This applies to
loops. A function call generally depends on the program table. -/
@[rocq_alias simuliris.simulation.lifting.sim_lift_coind_pure]
theorem sim_lift_coind_pure (inv : PROP) (eₜ eₜ' eₛ eₛ' : Λ.expr) (Φ : ExprRel PROP Λ)
    (π : ThreadId) (φ ψ : Prop) [ht : PureExec φ 1 eₜ eₜ'] [hs : PureExec ψ 1 eₛ eₛ']
    (hφ : φ) (hψ : ψ) :
    ⊢ □ (inv -∗ eₜ' ⪯{π} eₛ' [{ fun t u =>
      iprop(Φ t u ∨ (⌜t = eₜ⌝ ∗ ⌜u = eₛ⌝ ∗ inv)) }]) -∗
      inv -∗ eₜ ⪯{π} eₛ [{ Φ }] := by
  iintro #Hsim Hinv
  let inv' : ExprRel PROP Λ := fun t u => iprop(⌜t = eₜ⌝ ∗ ⌜u = eₛ⌝ ∗ inv)
  iapply sim_lift_coind inv' $$ [] [Hinv]
  · iintro !> %t %u %Pₜ %Pₛ %σₜ %σₛ %T %K ⟨%het, %heu, Hinv⟩ ⟨Hstate, %h⟩
    subst t u
    have hpt := nsteps_once_inv _ _ _ (ht.pureExec hφ)
    have hps := nsteps_once_inv _ _ _ (hs.pureExec hψ)
    obtain ⟨u, σₛ', efs, hstep⟩ := hps.safe Pₛ σₛ
    obtain ⟨hσ, he, hf⟩ := hps.det _ _ _ _ _ hstep
    subst σₛ' u efs
    obtain ⟨hred, hdet⟩ := hpt
    imodintro
    isplitr
    · ipureintro
      exact hred Pₜ σₜ
    iintro %t %efsₜ %σₜ' %hprim
    obtain ⟨rfl, rfl, rfl⟩ := hdet _ _ _ _ _ hprim
    imodintro
    iexists eₛ', σₛ
    isplitr
    · ipureintro
      rfl
    isplitr
    · ipureintro
      exact hstep
    isplitl [Hstate]
    · iapply stateInterp_pure_step _ _ _ _ _ _ _ _ _ hps h.1 $$ Hstate
    iapply Hsim $$ Hinv
  · unfold inv'
    iframe Hinv
    ipureintro
    exact ⟨rfl, rfl⟩

@[rocq_alias simuliris.simulation.lifting.sim_lift_coind']
theorem sim_lift_coind' (inv : ExprRel PROP Λ) (eₜ eₛ : Λ.expr) (Φ : ExprRel PROP Λ) (π : ThreadId) :
    ⊢ (□ ∀ t u Pₜ Pₛ σₜ σₛ T (K : Λ.ectx),
        inv t u -∗ stateInterp Pₜ σₜ Pₛ σₛ T ∗ ⌜T[π]? = some (K u) ∧ PoolSafe Pₛ T σₛ⌝ ==∗
        ⌜Reducible Pₜ t σₜ⌝ ∗
        ∀ t' efsₜ σₜ', ⌜PrimStep Pₜ t σₜ t' σₜ' efsₜ⌝ ==∗
        ∃ u' σₛ', ⌜efsₜ = []⌝ ∗ ⌜PrimStep Pₛ u σₛ u' σₛ' []⌝ ∗
          stateInterp Pₜ σₜ' Pₛ σₛ' (T.set π (K u')) ∗
          (∀ Ψ : ExprRel PROP Λ,
            □ (∀ x y, inv x y -∗ Ψ x y) -∗
            □ (∀ x y, Φ x y -∗ Ψ x y) -∗ t' ⪯{π} u' [{ Ψ }])) -∗
      inv eₜ eₛ -∗ eₜ ⪯{π} eₛ [{ Φ }] := by
  iintro #H Hinv
  iapply sim_lift_coind $$ [] Hinv
  iintro !> %_ %_ %_ %_ %_ %_ %_ %_ Hinv Hs
  imod H $$ Hinv Hs with ⟨Hred, Hs⟩
  imodintro
  iframe Hred
  iintro %_ %_ %_ Hstep
  imod Hs $$ Hstep with ⟨%u', %σₛ', Hnf, Hstep, Hsi, Hsim⟩
  imodintro
  iexists u', σₛ'
  iframe Hnf Hstep Hsi
  iapply Hsim
  · iintro !> %_ %_ Hi
    iright
    iexact Hi
  · iintro !> %_ %_ HΦ
    ileft
    iexact HΦ

@[rocq_alias simuliris.simulation.lifting.sim_lift_base_coind']
theorem sim_lift_base_coind' (inv : ExprRel PROP Λ) (eₜ eₛ : Λ.expr) (Φ : ExprRel PROP Λ) (π : ThreadId) :
    ⊢ (□ ∀ t u Pₜ Pₛ σₜ σₛ T (K : Λ.ectx),
        inv t u -∗ stateInterp Pₜ σₜ Pₛ σₛ T ∗ ⌜T[π]? = some (K u) ∧ PoolSafe Pₛ T σₛ⌝ ==∗
        ⌜BaseReducible Pₜ t σₜ⌝ ∗
        ∀ t' efsₜ σₜ', ⌜Λ.baseStep Pₜ t σₜ t' σₜ' efsₜ⌝ ==∗
        ∃ u' σₛ', ⌜efsₜ = []⌝ ∗ ⌜Λ.baseStep Pₛ u σₛ u' σₛ' []⌝ ∗
          stateInterp Pₜ σₜ' Pₛ σₛ' (T.set π (K u')) ∗
          (∀ Ψ : ExprRel PROP Λ,
            □ (∀ x y, inv x y -∗ Ψ x y) -∗
            □ (∀ x y, Φ x y -∗ Ψ x y) -∗ t' ⪯{π} u' [{ Ψ }])) -∗
      inv eₜ eₛ -∗ eₜ ⪯{π} eₛ [{ Φ }] := by
  iintro #H Hinv
  iapply sim_lift_base_coind $$ [] Hinv
  iintro !> %_ %_ %_ %_ %_ %_ %_ %_ Hinv Hs
  imod H $$ Hinv Hs with ⟨Hred, Hs⟩
  imodintro
  iframe Hred
  iintro %_ %_ %_ Hstep
  imod Hs $$ Hstep with ⟨%u', %σₛ', Hnf, Hstep, Hsi, Hsim⟩
  imodintro
  iexists u', σₛ'
  iframe Hnf Hstep Hsi
  iapply Hsim
  · iintro !> %_ %_ Hi
    iright
    iexact Hi
  · iintro !> %_ %_ HΦ
    ileft
    iexact HΦ

end FixSim

end Simuliris
