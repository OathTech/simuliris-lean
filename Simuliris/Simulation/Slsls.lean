/-
Copyright (c) Iris developers and Simuliris developers
Released under the BSD 3-Clause license as described in LICENSE.
Port of simuliris/theories/simulation/slsls.v at 669e5f6.
-/
module

public import Iris.Algebra.OFE
public import Iris.Algebra.StepIndexFinite
public import Iris.ProofMode
public import Simuliris.Iris.Fixpoint
public import Simuliris.Std.Curry
public import Simuliris.Std.Seal
public import Simuliris.Std.List
public import Simuliris.Simulation.Language
public import Simuliris.Simulation.Simulation

/-! Separation Logic Stuttering Local Simulation. -/

@[expose] public section

namespace Simuliris
open Iris Iris.BI Iris.OFE BigSepL2 Stdpp
local stepindex Nat

@[rocq_alias simuliris.simulation.slsls.simulirisGS]
class SimulirisGS (PROP : Type _) [BI PROP] (Λ : Language) where
  stateInterp : Prog Λ → Λ.state → Prog Λ → Λ.state → List Λ.expr → PROP
  stateInterp_pure_prim_step (Pₜ σₜ Pₛ σₛ eₛ T π eₛ') :
    T[π]? = some eₛ →
    (∀ σₛ, PrimStep Pₛ eₛ σₛ eₛ' σₛ []) →
    ⊢ stateInterp Pₜ σₜ Pₛ σₛ T -∗ stateInterp Pₜ σₜ Pₛ σₛ (T.set π eₛ')
  extRel : ThreadId → Λ.val → Λ.val → PROP

attribute [rocq_alias simuliris.simulation.slsls.SimulirisGS] SimulirisGS.mk
attribute [rocq_alias simuliris.simulation.slsls.state_interp] SimulirisGS.stateInterp
attribute [rocq_alias simuliris.simulation.slsls.state_interp_pure_prim_step] SimulirisGS.stateInterp_pure_prim_step
attribute [rocq_alias simuliris.simulation.slsls.ext_rel] SimulirisGS.extRel
export SimulirisGS (stateInterp stateInterp_pure_prim_step extRel)

section FixLang
variable {PROP : Type _} [BI PROP] [upd : BIUpdate PROP] [aff : BIAffine PROP]
variable {Λ : Language} [s : SimulirisGS PROP Λ]
local bi PROP

@[rocq_alias simuliris.simulation.slsls.expr_rel]
abbrev ExprRel (PROP : Type _) (Λ : Language) := Λ.expr → Λ.expr → PROP
abbrev SimFunc (PROP : Type _) (Λ : Language) := ExprRel PROP Λ → ThreadId → ExprRel PROP Λ

@[rocq_alias simuliris.simulation.slsls.expr_rel_func_ne]
local instance exprRelFunc_ne {PROP : Type _} [BI PROP] [BIUpdate PROP] [BIAffine PROP]
    {Λ : Language} [SimulirisGS PROP Λ] (F : SimFunc PROP Λ) [h : NonExpansive F] : NonExpansive₄ F where
  ne n Φ Ψ hΦ π π' hπ eₜ eₜ' ht eₛ eₛ' hs := by
    obtain rfl := (Discrete.discrete_iff n).mpr hπ
    obtain rfl := (Discrete.discrete_iff n).mpr ht
    obtain rfl := (Discrete.discrete_iff n).mpr hs
    exact h.ne hΦ π eₜ eₛ

/-- The state interpretation determines both program tables. -/
@[rocq_alias simuliris.simulation.slsls.progs_are]
def progsAre (Pₜ Pₛ : Prog Λ) : PROP :=
  iprop(□ ∀ Pₜ' Pₛ' σₜ σₛ Tₛ,
    stateInterp Pₜ' σₜ Pₛ' σₛ Tₛ → ⌜Pₜ' = Pₜ⌝ ∧ ⌜Pₛ' = Pₛ⌝)

@[rocq_alias simuliris.simulation.slsls.progs_are_persistent]
instance progsAre_persistent {PROP : Type _} [BI PROP] [BIUpdate PROP] [BIAffine PROP]
    {Λ : Language} [SimulirisGS PROP Λ] (Pₛ Pₜ : Prog Λ) :
    Persistent (progsAre (PROP := PROP) Pₛ Pₜ) := by
  unfold progsAre
  infer_instance

@[rocq_alias simuliris.simulation.slsls.lift_post]
def liftPost (Φ : Λ.val → Λ.val → PROP) : ExprRel PROP Λ :=
  fun eₜ eₛ => iprop(∃ vₜ vₛ, ⌜eₜ = ofVal vₜ⌝ ∗ ⌜eₛ = ofVal vₛ⌝ ∗ Φ vₜ vₛ)

section SimDef

/-- The least recursion is only for a target step with no forks that leaves
the source still. Matched steps, spawned threads and calls use the greatest
recursion. Thread identifiers come after postconditions. -/
@[rocq_alias simuliris.simulation.slsls.sim_expr_inner]
def simExprInner (greatestRec leastRec : SimFunc PROP Λ) : SimFunc PROP Λ :=
  fun Φ π eₜ eₛ => iprop(
    ∀ Pₜ σₜ Pₛ σₛ Tₛ Kₛ,
      stateInterp Pₜ σₜ Pₛ σₛ Tₛ ∗
        ⌜Tₛ[π]? = some (Λ.fill Kₛ eₛ) ∧ PoolSafe Pₛ Tₛ σₛ⌝ -∗ |==> (
    -- Base case
    (∃ eₛ' σₛ', ⌜StepsNoFork Pₛ eₛ σₛ eₛ' σₛ'⌝ ∗
      stateInterp Pₜ σₜ Pₛ σₛ' (Tₛ.set π (Λ.fill Kₛ eₛ')) ∗ Φ eₜ eₛ')
    ∨
    -- Step case
    (⌜Reducible Pₜ eₜ σₜ⌝ ∗ ∀ eₜ' efsₜ σₜ', ⌜PrimStep Pₜ eₜ σₜ eₜ' σₜ' efsₜ⌝ -∗ |==> (
      (⌜efsₜ = []⌝ ∗ stateInterp Pₜ σₜ' Pₛ σₛ Tₛ ∗ leastRec Φ π eₜ' eₛ)
      ∨
      (∃ eₛ' eₛ'' σₛ' σₛ'' efsₛ,
        ⌜StepsNoFork Pₛ eₛ σₛ eₛ' σₛ'⌝ ∗
        ⌜PrimStep Pₛ eₛ' σₛ' eₛ'' σₛ'' efsₛ⌝ ∗
        stateInterp Pₜ σₜ' Pₛ σₛ'' (Tₛ.set π (Λ.fill Kₛ eₛ'') ++ efsₛ) ∗
        greatestRec Φ π eₜ' eₛ'' ∗
        [∗list] i ↦ t;s ∈ efsₜ;efsₛ,
          greatestRec (liftPost (extRel (Tₛ.length + i))) (Tₛ.length + i) t s)))
    ∨
    -- Call case
    (∃ f Kₜ vₜ Kₛ' vₛ σₛ',
      ⌜eₜ = Λ.fill Kₜ (ofCall f vₜ)⌝ ∗
      ⌜StepsNoFork Pₛ eₛ σₛ (Λ.fill Kₛ' (ofCall f vₛ)) σₛ'⌝ ∗
      extRel π vₜ vₛ ∗
      stateInterp Pₜ σₜ Pₛ σₛ' (Tₛ.set π (Λ.fill Kₛ (Λ.fill Kₛ' (ofCall f vₛ)))) ∗
      (∀ vₜ vₛ, extRel π vₜ vₛ -∗ greatestRec Φ π (Λ.fill Kₜ (ofVal vₜ)) (Λ.fill Kₛ' (ofVal vₛ))))))

@[rocq_alias simuliris.simulation.slsls.sim_expr_inner_mono]
theorem simExprInner_mono (l₁ l₂ g₁ g₂ : SimFunc PROP Λ) :
    ⊢ □ (∀ Φ π eₜ eₛ, l₁ Φ π eₜ eₛ -∗ l₂ Φ π eₜ eₛ)
      → □ (∀ Φ π eₜ eₛ, g₁ Φ π eₜ eₛ -∗ g₂ Φ π eₜ eₛ)
      → ∀ Φ π eₜ eₛ, simExprInner g₁ l₁ Φ π eₜ eₛ -∗ simExprInner g₂ l₂ Φ π eₜ eₛ := by
  iintro #Hleast #Hgreatest %Φ %π %eₜ %eₛ Hsim
  unfold simExprInner
  iintro %Pₜ %σₜ %Pₛ %σₛ %Tₛ %Kₛ Ha
  imod Hsim $$ Ha with ⟨Hval|⟨Hstep|Hcall⟩⟩
  · imodintro
    ileft
    iexact Hval
  · imodintro
    iright
    ileft
    icases Hstep with ⟨Hred, Hr⟩
    iframe Hred
    iintro %eₜ' %efsₜ %σₜ' Hstep
    imod Hr $$ Hstep with ⟨Hstay|Hstep⟩
    · imodintro
      ileft
      icases Hstay with ⟨$, $, H₁⟩
      iapply Hleast $$ H₁
    · imodintro
      iright
      icases Hstep with ⟨%eₛ', %eₛ'', %σₛ', %σₛ'', %efsₛ, H₁, H₂, H₄, H₅, H₆⟩
      iexists eₛ', eₛ'', σₛ', σₛ'', efsₛ
      iframe H₁ H₂ H₄
      isplitl [H₅]
      · iapply Hgreatest $$ H₅
      iapply bigSepL2_impl $$ H₆ []
      iintro !> %i %t %u %ht %hu
      iapply Hgreatest
  · imodintro
    iright
    iright
    icases Hcall with ⟨%f, %Kₜ, %vₜ, %Kₛ', %vₛ, %σₛ', H₁, H₂, H₃, H₄, H₅⟩
    iexists f, Kₜ, vₜ, Kₛ', vₛ, σₛ'
    iframe H₁ H₂ H₃ H₄
    iintro %vₜ' %vₛ' H₁
    iapply Hgreatest
    iapply H₅ $$ H₁

/-- Change both recursive occurrences and the postcondition. -/
@[rocq_alias simuliris.simulation.slsls.sim_expr_inner_strong_mono]
theorem simExprInner_strong_mono (l₁ l₂ g₁ g₂ : SimFunc PROP Λ) :
    ⊢ □ (∀ Φ π Ψ, (∀ eₜ eₛ, Φ eₜ eₛ -∗ Ψ eₜ eₛ) -∗
        ∀ eₜ eₛ, l₁ Φ π eₜ eₛ -∗ l₂ Ψ π eₜ eₛ)
      → □ (∀ Φ π Ψ, (∀ eₜ eₛ, Φ eₜ eₛ -∗ Ψ eₜ eₛ) -∗
        ∀ eₜ eₛ, g₁ Φ π eₜ eₛ -∗ g₂ Ψ π eₜ eₛ)
      → ∀ Φ π Ψ, (∀ eₜ eₛ, Φ eₜ eₛ -∗ Ψ eₜ eₛ) -∗
        ∀ eₜ eₛ, simExprInner g₁ l₁ Φ π eₜ eₛ -∗ simExprInner g₂ l₂ Ψ π eₜ eₛ := by
  iintro #Hleast #Hgreatest %Φ %π %Ψ HΦΨ %eₜ %eₛ Hsim
  unfold simExprInner
  iintro %Pₜ %σₜ %Pₛ %σₛ %Tₛ %Kₛ Ha
  imod Hsim $$ Ha with ⟨Hval|⟨Hstep|Hcall⟩⟩
  · imodintro
    ileft
    icases Hval with ⟨%eₛ', %σₛ', Hnf, Hsi, HΦ⟩
    iexists eₛ', σₛ'
    iframe Hnf Hsi
    iapply HΦΨ $$ HΦ
  · imodintro
    iright
    ileft
    icases Hstep with ⟨Hred, Hr⟩
    iframe Hred
    iintro %eₜ' %efsₜ %σₜ' Hstep
    imod Hr $$ Hstep with ⟨Hstay|Hstep⟩
    · imodintro
      ileft
      icases Hstay with ⟨$, $, H₁⟩
      iapply Hleast $$ HΦΨ H₁
    · imodintro
      iright
      icases Hstep with ⟨%eₛ', %eₛ'', %σₛ', %σₛ'', %efsₛ, H₁, H₂, H₄, H₅, H₆⟩
      iexists eₛ', eₛ'', σₛ', σₛ'', efsₛ
      iframe H₁ H₂ H₄
      isplitl [H₅ HΦΨ]
      · iapply Hgreatest $$ HΦΨ H₅
      iapply bigSepL2_impl $$ H₆ []
      iintro !> %i %t %u %ht %hu Hg
      iapply Hgreatest $$ [] Hg
      iintro %_ %_ H
      iexact H
  · imodintro
    iright
    iright
    icases Hcall with ⟨%f, %Kₜ, %vₜ, %Kₛ', %vₛ, %σₛ', H₁, H₂, H₃, H₄, H₅⟩
    iexists f, Kₜ, vₜ, Kₛ', vₛ, σₛ'
    iframe H₁ H₂ H₃ H₄
    iintro %vₜ' %vₛ' H₁
    iapply Hgreatest $$ HΦΨ [H₅ H₁]
    iapply H₅ $$ H₁

omit aff in
/-- The congruence steps common to `sim_expr_inner_ne` and the outer
least-fixpoint distance proof. The forked threads have their own posts. -/
private theorem simExprInner_dist {n : Nat} {g₁ g₂ l₁ l₂ : SimFunc PROP Λ}
    {Φ Ψ : ExprRel PROP Λ} {π : ThreadId} {eₜ eₛ : Λ.expr}
    (hg : g₁ Φ π ≡{n}≡ g₂ Ψ π) (hl : l₁ Φ π ≡{n}≡ l₂ Ψ π)
    (hΦ : Φ ≡{n}≡ Ψ)
    (hf : ∀ i, g₁ (liftPost (extRel i)) i ≡{n}≡ g₂ (liftPost (extRel i)) i) :
    simExprInner g₁ l₁ Φ π eₜ eₛ ≡{n}≡ simExprInner g₂ l₂ Ψ π eₜ eₛ := by
  unfold simExprInner
  iterate 6 refine forall_ne fun _ => ?_
  refine wand_ne.ne .rfl (bupd_ne.ne (or_ne.ne ?_ (or_ne.ne ?_ ?_)))
  · iterate 2 refine exists_ne fun _ => ?_
    exact sep_ne.ne .rfl (sep_ne.ne .rfl (hΦ _ _))
  · refine sep_ne.ne .rfl ?_
    iterate 3 refine forall_ne fun _ => ?_
    refine wand_ne.ne .rfl (bupd_ne.ne (or_ne.ne ?_ ?_))
    · exact sep_ne.ne .rfl (sep_ne.ne .rfl (hl _ _))
    · iterate 5 refine exists_ne fun _ => ?_
      iterate 3 refine sep_ne.ne .rfl ?_
      exact sep_ne.ne (hg _ _) (bigSepL2_dist fun _ _ => hf _ _ _)
  · iterate 6 refine exists_ne fun _ => ?_
    iterate 4 refine sep_ne.ne .rfl ?_
    iterate 2 refine forall_ne fun _ => ?_
    exact wand_ne.ne .rfl (hg _ _)

@[rocq_alias simuliris.simulation.slsls.sim_expr_inner_ne]
theorem simExprInner_ne {PROP : Type _} [BI PROP] [BIUpdate PROP] [BIAffine PROP]
    {Λ : Language} [SimulirisGS PROP Λ] (n : Nat) {g₁ g₂ : SimFunc PROP Λ}
    (hg : ∀ ⦃Φ Ψ⦄, Φ ≡{n}≡ Ψ → ∀ ⦃π π'⦄, π ≡{n}≡ π' → g₁ Φ π ≡{n}≡ g₂ Ψ π')
    {l₁ l₂ : SimFunc PROP Λ}
    (hl : ∀ ⦃Φ Ψ⦄, Φ ≡{n}≡ Ψ → ∀ ⦃π π'⦄, π ≡{n}≡ π' → l₁ Φ π ≡{n}≡ l₂ Ψ π')
    {Φ Ψ : ExprRel PROP Λ} (hΦ : Φ ≡{n}≡ Ψ)
    {π π' : ThreadId} (hπ : π ≡{n}≡ π') {eₜ eₜ' : Λ.expr} (ht : eₜ ≡{n}≡ eₜ')
    {eₛ eₛ' : Λ.expr} (hs : eₛ ≡{n}≡ eₛ') :
    simExprInner g₁ l₁ Φ π eₜ eₛ ≡{n}≡ simExprInner g₂ l₂ Ψ π' eₜ' eₛ' := by
  obtain rfl := (Discrete.discrete_iff n).mpr hπ
  obtain rfl := (Discrete.discrete_iff n).mpr ht
  obtain rfl := (Discrete.discrete_iff n).mpr hs
  exact simExprInner_dist (hg hΦ .rfl) (hl hΦ .rfl) hΦ (fun _ => hg .rfl .rfl)

@[rocq_alias simuliris.simulation.slsls.sim_expr_inner_proper]
theorem simExprInner_proper {PROP : Type _} [BI PROP] [BIUpdate PROP] [BIAffine PROP]
    {Λ : Language} [SimulirisGS PROP Λ]
    {g₁ g₂ : SimFunc PROP Λ}
    (hg : ∀ ⦃Φ Ψ⦄, Φ = Ψ → ∀ ⦃π π'⦄, π = π' → g₁ Φ π = g₂ Ψ π')
    {l₁ l₂ : SimFunc PROP Λ}
    (hl : ∀ ⦃Φ Ψ⦄, Φ = Ψ → ∀ ⦃π π'⦄, π = π' → l₁ Φ π = l₂ Ψ π')
    {Φ Ψ : ExprRel PROP Λ} (hΦ : Φ = Ψ) {π π' : ThreadId} (hπ : π = π')
    {eₜ eₜ' : Λ.expr} (ht : eₜ = eₜ') {eₛ eₛ' : Λ.expr} (hs : eₛ = eₛ') :
    simExprInner g₁ l₁ Φ π eₜ eₛ = simExprInner g₂ l₂ Ψ π' eₜ' eₛ' := by
  have : g₁ = g₂ := funext fun _ => funext fun _ => hg rfl rfl
  have : l₁ = l₂ := funext fun _ => funext fun _ => hl rfl rfl
  subst_vars
  rfl

abbrev SimArg (PROP : Type _) (Λ : Language) :=
  ((ExprRel PROP Λ × ThreadId) × Λ.expr) × Λ.expr

@[rocq_alias simuliris.simulation.slsls.least_def_body_mono]
local instance leastDefBody_mono {PROP : Type _} [BI PROP] [BIUpdate PROP] [BIAffine PROP]
    {Λ : Language} [SimulirisGS PROP Λ]
    (greatestRec : SimFunc PROP Λ) [hg : NonExpansive greatestRec] :
    BIMonoPred (fun leastRec : SimArg PROP Λ → PROP =>
      uncurry4 (simExprInner greatestRec (curry4 leastRec))) where
  mono_pred {L₁ L₂} _ _ := by
    iintro #H %x
    obtain ⟨⟨⟨Φ, π⟩, eₜ⟩, eₛ⟩ := x
    simp only [uncurry4]
    iapply simExprInner_mono $$ [] []
    · iintro !> %G %π %eₜ %eₛ
      unfold curry4
      iapply H
    · iintro !> %G %π %eₜ %eₛ H'
      iexact H'
  mono_pred_ne {l} hne := by
    constructor
    rintro n ⟨⟨⟨Φ, π⟩, eₜ⟩, eₛ⟩ ⟨⟨⟨Ψ, π'⟩, eₜ'⟩, eₛ'⟩ ⟨⟨⟨hΦ, hπ⟩, ht⟩, hs⟩
    apply simExprInner_ne n _ _ hΦ hπ ht hs
    · intro Φ Ψ h π π' he
      obtain rfl := discrete he
      exact hg.ne h π
    · intro Φ Ψ h π π' he t u
      exact hne.ne ⟨⟨⟨h, he⟩, .rfl⟩, .rfl⟩

@[rocq_alias simuliris.simulation.slsls.least_def]
def leastDef (greatestRec : SimFunc PROP Λ) : SimFunc PROP Λ :=
  curry4 (bi_least_fixpoint (fun leastRec : SimArg PROP Λ → PROP =>
    uncurry4 (simExprInner greatestRec (curry4 leastRec))))

@[rocq_alias simuliris.simulation.slsls.least_def_ne]
instance leastDef_ne {PROP : Type _} [BI PROP] [BIUpdate PROP] [BIAffine PROP]
    {Λ : Language} [SimulirisGS PROP Λ] :
    NonExpansive₄ (leastDef (PROP := PROP) (Λ := Λ)) where
  ne n R R' hR Φ Ψ hΦ π π' hπ eₜ eₜ' ht := by
    intro eₛ
    unfold leastDef curry4
    refine least_fixpoint_ne_outer ?_ ⟨⟨⟨hΦ, hπ⟩, ht⟩, .rfl⟩
    rintro L ⟨⟨⟨Φ, π⟩, eₜ⟩, eₛ⟩
    exact simExprInner_dist (hR Φ π) .rfl .rfl (fun i => hR _ i)

@[rocq_alias simuliris.simulation.slsls.least_def_mono]
theorem leastDef_mono (R R' : SimFunc PROP Λ) (π Φ eₜ eₛ) (hne : NonExpansive R') :
    ⊢ <pers> (∀ Φ π eₜ eₛ, R Φ π eₜ eₛ -∗ R' Φ π eₜ eₛ) -∗
      leastDef R Φ π eₜ eₛ -∗ leastDef R' Φ π eₜ eₛ := by
  iintro #Hmon
  unfold leastDef
  iintro Hleast
  iapply least_fixpoint_iter $$ [] Hleast
  iintro !> %x
  obtain ⟨⟨⟨Φ, π⟩, eₜ⟩, eₛ⟩ := x
  rw [least_fixpoint_unfold (fun L => uncurry4 (simExprInner R' (curry4 L)))
    (x := (((Φ, π), eₜ), eₛ))]
  simp only [uncurry4]
  iapply simExprInner_mono $$ [] []
  · iintro !> %_ %_ %_ %_ H
    iexact H
  · iintro !> %_ %_ %_ %_
    iapply Hmon

@[rocq_alias simuliris.simulation.slsls.least_def_unfold]
theorem leastDef_unfold (G : SimFunc PROP Λ) (π Φ eₜ eₛ) (hne : NonExpansive G) :
    leastDef G Φ π eₜ eₛ = simExprInner G (leastDef G) Φ π eₜ eₛ := by
  exact least_fixpoint_unfold (fun L => uncurry4 (simExprInner G (curry4 L)))
    (x := (((Φ, π), eₜ), eₛ))

@[rocq_alias simuliris.simulation.slsls.greatest_def_body_mono]
instance greatestDefBody_mono {PROP : Type _} [BI PROP] [BIUpdate PROP] [BIAffine PROP]
    {Λ : Language} [SimulirisGS PROP Λ] :
    BIMonoPred (fun greatestRec : SimArg PROP Λ → PROP =>
      uncurry4 (leastDef (curry4 greatestRec))) where
  mono_pred {G₁ G₂} h₁ h₂ := by
    iintro #H %x
    obtain ⟨⟨⟨Φ, π⟩, eₜ⟩, eₛ⟩ := x
    unfold uncurry4
    have hc : NonExpansive (curry4 G₂) :=
      ⟨fun _ _ _ h π t u => h₂.ne ⟨⟨⟨h, .rfl⟩, .rfl⟩, .rfl⟩⟩
    iapply leastDef_mono _ _ _ _ _ _ hc
    iintro !> %Φ' %π' %t %u HG
    iapply H $$ %(((Φ', π'), t), u) HG
  mono_pred_ne {G} hne := by
    constructor
    intro n x y hxy
    unfold leastDef
    rw [uncurry4_curry4, uncurry4_curry4]
    refine (least_fixpoint_ne_of_ne _ ?_).ne hxy
    intro L hL
    constructor
    rintro m ⟨⟨⟨Φ, π⟩, t⟩, u⟩ ⟨⟨⟨Ψ, π'⟩, t'⟩, u'⟩ ⟨⟨⟨hΦ, hπ⟩, ht⟩, hu⟩
    apply simExprInner_ne m _ _ hΦ hπ ht hu
    · intro _ _ h _ _ hi _ _
      exact hne.ne ⟨⟨⟨h, hi⟩, .rfl⟩, .rfl⟩
    · intro _ _ h _ _ hi _ _
      exact hL.ne ⟨⟨⟨h, hi⟩, .rfl⟩, .rfl⟩

@[rocq_alias simuliris.simulation.slsls.greatest_def]
def greatestDef : SimFunc PROP Λ :=
  curry4 (bi_greatest_fixpoint (fun greatestRec : SimArg PROP Λ → PROP =>
    uncurry4 (leastDef (curry4 greatestRec))))

@[rocq_alias simuliris.simulation.slsls.greatest_def_unfold]
theorem greatestDef_unfold (Φ : ExprRel PROP Λ) (π eₜ eₛ) :
    greatestDef Φ π eₜ eₛ = leastDef greatestDef Φ π eₜ eₛ :=
  greatest_fixpoint_unfold (fun G => uncurry4 (leastDef (curry4 G))) (x := (((Φ, π), eₜ), eₛ))

@[rocq_alias simuliris.simulation.slsls.greatest_def_ne]
instance greatestDef_ne {PROP : Type _} [BI PROP] [BIUpdate PROP] [BIAffine PROP]
    {Λ : Language} [SimulirisGS PROP Λ] :
    NonExpansive (greatestDef (PROP := PROP) (Λ := Λ)) where
  ne _ _ _ h π t u := by
    exact (curry4_ne (f := bi_greatest_fixpoint (fun G : SimArg PROP Λ → PROP =>
      uncurry4 (leastDef (curry4 G)))) inferInstance).ne h .rfl .rfl .rfl

@[rocq_alias simuliris.simulation.slsls.greatest_def_proper]
theorem greatestDef_proper {Φ Ψ : ExprRel PROP Λ} (hΦ : Φ = Ψ) {π π' : ThreadId} (hπ : π = π')
    {eₜ eₜ' : Λ.expr} (ht : eₜ = eₜ') {eₛ eₛ' : Λ.expr} (hs : eₛ = eₛ') :
    greatestDef Φ π eₜ eₛ = greatestDef Ψ π' eₜ' eₛ' := by
  subst π' eₜ' eₛ'
  apply OFE.eq_dist.mpr
  intro n
  exact greatestDef_ne.ne (Dist.of_eq (n := n) hΦ) π eₜ eₛ

@[rocq_alias simuliris.simulation.slsls.greatest_def_fixpoint]
theorem greatestDef_fixpoint (Φ : ExprRel PROP Λ) (π eₜ eₛ) :
    greatestDef Φ π eₜ eₛ = simExprInner greatestDef greatestDef Φ π eₜ eₛ := by
  rw [greatestDef_unfold, leastDef_unfold _ _ _ _ _ greatestDef_ne]
  apply simExprInner_proper _ _ rfl rfl rfl rfl
  · intro Φ Ψ hΦ π π' hπ
    exact funext fun _ => funext fun _ => greatestDef_proper hΦ hπ rfl rfl
  · intro Φ Ψ hΦ π π' hπ
    funext t u
    rw [← greatestDef_unfold]
    exact greatestDef_proper hΦ hπ rfl rfl

end SimDef

/-! The two instances are local until the end of the file. -/

@[rocq_alias simuliris.simulation.slsls.sim_expr_aux]
opaque simExprAux {PROP : Type _} [BI PROP] [BIUpdate PROP] [BIAffine PROP]
    {Λ : Language} [SimulirisGS PROP Λ] :
    Seal (greatestDef (PROP := PROP) (Λ := Λ)) := ⟨_, rfl⟩

@[rocq_alias simuliris.simulation.slsls.sim_expr_stutter, instance_reducible]
def simExprStutter : SimE PROP Λ :=
  ⟨simExprAux.unseal⟩

attribute [local instance] simExprStutter

@[rocq_alias simuliris.simulation.slsls.sim_expr_eq]
theorem simExpr_eq :
    simExpr (PROP := PROP) (Λ := Λ) = fun Φ π eₜ eₛ => greatestDef Φ π eₜ eₛ :=
  simExprAux.seal_eq

@[rocq_alias simuliris.simulation.slsls.lift_post_val]
theorem liftPost_val {PROP : Type _} [BI PROP] [BIUpdate PROP] [BIAffine PROP]
    {Λ : Language} [SimulirisGS PROP Λ]
    (Φ : Λ.val → Λ.val → PROP) (vₜ vₛ) :
    ⊢ Φ vₜ vₛ -∗ liftPost Φ (ofVal vₜ) (ofVal vₛ) := by
  iintro H
  unfold liftPost
  iexists vₜ, vₛ
  iframe H
  isplit <;> ipureintro <;> rfl

@[rocq_alias simuliris.simulation.slsls.sim_def]
def simDef (Φ : Λ.val → Λ.val → PROP) (π : ThreadId) (eₜ eₛ : Λ.expr) :=
  simExpr (liftPost Φ) π eₜ eₛ

@[rocq_alias simuliris.simulation.slsls.sim_stutter, instance_reducible]
def simStutter : Sim PROP Λ := ⟨simDef⟩

attribute [local instance] simStutter

@[rocq_alias simuliris.simulation.slsls.sim_expr_fixpoint]
theorem simExpr_fixpoint (Φ : ExprRel PROP Λ) (π eₜ eₛ) :
    simExpr Φ π eₜ eₛ ⊣⊢ simExprInner simExpr simExpr Φ π eₜ eₛ := by
  rw [simExpr_eq]
  exact (greatestDef_fixpoint Φ π eₜ eₛ).to_bi

@[rocq_alias simuliris.simulation.slsls.sim_expr_unfold]
theorem simExpr_unfold (Φ : ExprRel PROP Λ) (π eₜ eₛ) :
    simExpr Φ π eₜ eₛ ⊣⊢
    ∀ Pₜ σₜ Pₛ σₛ Tₛ Kₛ,
      stateInterp Pₜ σₜ Pₛ σₛ Tₛ ∗
        ⌜Tₛ[π]? = some (Λ.fill Kₛ eₛ) ∧ PoolSafe Pₛ Tₛ σₛ⌝ -∗ |==> (
    -- Base case
    (∃ eₛ' σₛ', ⌜StepsNoFork Pₛ eₛ σₛ eₛ' σₛ'⌝ ∗
      stateInterp Pₜ σₜ Pₛ σₛ' (Tₛ.set π (Λ.fill Kₛ eₛ')) ∗ Φ eₜ eₛ')
    ∨
    -- Step case
    (⌜Reducible Pₜ eₜ σₜ⌝ ∗ ∀ eₜ' efsₜ σₜ', ⌜PrimStep Pₜ eₜ σₜ eₜ' σₜ' efsₜ⌝ -∗ |==> (
      (⌜efsₜ = []⌝ ∗ stateInterp Pₜ σₜ' Pₛ σₛ Tₛ ∗ simExpr Φ π eₜ' eₛ)
      ∨
      (∃ eₛ' eₛ'' σₛ' σₛ'' efsₛ,
        ⌜StepsNoFork Pₛ eₛ σₛ eₛ' σₛ'⌝ ∗
        ⌜PrimStep Pₛ eₛ' σₛ' eₛ'' σₛ'' efsₛ⌝ ∗
        stateInterp Pₜ σₜ' Pₛ σₛ'' (Tₛ.set π (Λ.fill Kₛ eₛ'') ++ efsₛ) ∗
        simExpr Φ π eₜ' eₛ'' ∗
        [∗list] i ↦ t;s ∈ efsₜ;efsₛ,
          simExpr (liftPost (extRel (Tₛ.length + i))) (Tₛ.length + i) t s)))
    ∨
    -- Call case
    (∃ f Kₜ vₜ Kₛ' vₛ σₛ',
      ⌜eₜ = Λ.fill Kₜ (ofCall f vₜ)⌝ ∗
      ⌜StepsNoFork Pₛ eₛ σₛ (Λ.fill Kₛ' (ofCall f vₛ)) σₛ'⌝ ∗
      extRel π vₜ vₛ ∗
      stateInterp Pₜ σₜ Pₛ σₛ' (Tₛ.set π (Λ.fill Kₛ (Λ.fill Kₛ' (ofCall f vₛ)))) ∗
      (∀ vₜ vₛ, extRel π vₜ vₛ -∗ simExpr Φ π (Λ.fill Kₜ (ofVal vₜ)) (Λ.fill Kₛ' (ofVal vₛ))))) := by
  exact simExpr_fixpoint Φ π eₜ eₛ

@[rocq_alias simuliris.simulation.slsls.sim_expr_ne]
theorem simExpr_ne (n : Nat) {Φ Ψ : ExprRel PROP Λ}
    (hΦ : ∀ t u, Φ t u ≡{n}≡ Ψ t u)
    {π π' : ThreadId} (hπ : π = π') {eₜ eₜ' : Λ.expr} (ht : eₜ = eₜ')
    {eₛ eₛ' : Λ.expr} (hs : eₛ = eₛ') :
    simExpr Φ π eₜ eₛ ≡{n}≡ simExpr Ψ π' eₜ' eₛ' := by
  subst π' eₜ' eₛ'
  rw [simExpr_eq]
  exact greatestDef_ne.ne (n := n) (x₁ := Φ) (x₂ := Ψ) hΦ π eₜ eₛ

instance simExprNonExpansive :
    NonExpansive (simExpr (PROP := PROP) (Λ := Λ)) where
  ne n _ _ h _ _ _ := simExpr_ne n h rfl rfl rfl

@[rocq_alias simuliris.simulation.slsls.sim_expr_proper]
theorem simExpr_proper {Φ Ψ : ExprRel PROP Λ}
    (hΦ : ∀ t u, Φ t u = Ψ t u)
    {π π' : ThreadId} (hπ : π = π') {eₜ eₜ' : Λ.expr} (ht : eₜ = eₜ')
    {eₛ eₛ' : Λ.expr} (hs : eₛ = eₛ') :
    simExpr Φ π eₜ eₛ = simExpr Ψ π' eₜ' eₛ' := by
  rw [simExpr_eq]
  exact greatestDef_proper (funext fun t => funext (hΦ t)) hπ ht hs

@[rocq_alias simuliris.simulation.slsls.sim_ne]
theorem sim_ne (n : Nat) {Φ Ψ : Λ.val → Λ.val → PROP}
    (hΦ : ∀ t u, Φ t u ≡{n}≡ Ψ t u)
    {π π' : ThreadId} (hπ : π = π') {eₜ eₜ' : Λ.expr} (ht : eₜ = eₜ')
    {eₛ eₛ' : Λ.expr} (hs : eₛ = eₛ') :
    sim Φ π eₜ eₛ ≡{n}≡ sim Ψ π' eₜ' eₛ' := by
  apply simExpr_ne n (Φ := liftPost Φ) (Ψ := liftPost Ψ) _ hπ ht hs
  intro t u
  refine exists_ne fun v => exists_ne fun w => ?_
  exact sep_ne.ne .rfl (sep_ne.ne .rfl (hΦ v w))

instance simNonExpansive :
    NonExpansive (sim (PROP := PROP) (Λ := Λ)) where
  ne n _ _ h _ _ _ := sim_ne n h rfl rfl rfl

@[rocq_alias simuliris.simulation.slsls.sim_proper]
theorem sim_proper {Φ Ψ : Λ.val → Λ.val → PROP}
    (hΦ : ∀ t u, Φ t u = Ψ t u)
    {π π' : ThreadId} (hπ : π = π') {eₜ eₜ' : Λ.expr} (ht : eₜ = eₜ')
    {eₛ eₛ' : Λ.expr} (hs : eₛ = eₛ') :
    sim Φ π eₜ eₛ = sim Ψ π' eₜ' eₛ' := by
  apply simExpr_proper (Φ := liftPost Φ) (Ψ := liftPost Ψ) _ hπ ht hs
  intro t u
  unfold liftPost
  rw [show Φ = Ψ from funext fun t => funext (hΦ t)]

attribute [local instance] leastDefBody_mono greatestDefBody_mono

/-- Every post-fixed point up to union with the simulation is included in it. -/
@[rocq_alias simuliris.simulation.slsls.sim_expr_strong_coind]
theorem simExpr_strong_coind (F : SimFunc PROP Λ) (hF : NonExpansive F) :
    ⊢ (□ ∀ Φ π eₜ eₛ, F Φ π eₜ eₛ -∗
        leastDef (fun Φ π t u => iprop(F Φ π t u ∨ simExpr Φ π t u)) Φ π eₜ eₛ)
      -∗ ∀ Φ π eₜ eₛ, F Φ π eₜ eₛ -∗ simExpr Φ π eₜ eₛ := by
  iintro #Hpre %Φ %π %eₜ %eₛ HF
  rw [simExpr_eq]
  unfold greatestDef
  letI hne : NonExpansive (uncurry4 F) := uncurry4_ne (exprRelFunc_ne F)
  iapply greatest_fixpoint_coind (fun G : SimArg PROP Λ → PROP => uncurry4 (leastDef (curry4 G)))
    (uncurry4 F) $$ [] %(((Φ, π), eₜ), eₛ) HF
  iintro !> %x
  obtain ⟨⟨⟨Ψ, i⟩, t⟩, u⟩ := x
  ispecialize Hpre $$ %Ψ %i %t %u
  iexact Hpre

@[rocq_alias simuliris.simulation.slsls.sim_expr_coind]
theorem simExpr_coind (F : SimFunc PROP Λ) (hF : NonExpansive F) :
    ⊢ (□ ∀ Φ π eₜ eₛ, F Φ π eₜ eₛ -∗ leastDef F Φ π eₜ eₛ)
      -∗ ∀ Φ π eₜ eₛ, F Φ π eₜ eₛ -∗ simExpr Φ π eₜ eₛ := by
  iintro #Hpre %Φ %π %eₜ %eₛ HF
  iapply simExpr_strong_coind F hF $$ [] HF
  iintro !> %Ψ %i %t %u HF
  ihave Hleast := Hpre $$ HF
  have hne : NonExpansive (fun (Φ : ExprRel PROP Λ) π t u =>
      iprop(F Φ π t u ∨ simExpr Φ π t u)) :=
    ⟨fun n Φ Ψ h i t u => or_ne.ne
      ((exprRelFunc_ne F).ne h (.refl i) (.refl t) (.refl u))
      (simExpr_ne n h rfl rfl rfl)⟩
  iapply leastDef_mono _ _ _ _ _ _ hne $$ [] Hleast
  iintro !> %_ %_ %_ %_ HF
  ileft
  iexact HF

@[rocq_alias simuliris.simulation.slsls.least_def_strong_ind]
theorem leastDef_strong_ind (F R : SimFunc PROP Λ) (hR : NonExpansive R) (hF : NonExpansive F) :
    ⊢ (□ ∀ Φ π eₜ eₛ,
        simExprInner R (fun Ψ i t u => iprop(F Ψ i t u ∧ leastDef R Ψ i t u)) Φ π eₜ eₛ -∗
          F Φ π eₜ eₛ)
      -∗ ∀ Φ π eₜ eₛ, leastDef R Φ π eₜ eₛ -∗ F Φ π eₜ eₛ := by
  iintro #Hpre %Φ %π %eₜ %eₛ HF
  unfold leastDef
  letI hne : NonExpansive (uncurry4 F) := uncurry4_ne (exprRelFunc_ne F)
  iapply least_fixpoint_ind (fun L : SimArg PROP Λ → PROP => uncurry4 (simExprInner R (curry4 L)))
    (uncurry4 F) $$ [] %(((Φ, π), eₜ), eₛ) HF
  iintro !> %x
  obtain ⟨⟨⟨Ψ, i⟩, t⟩, u⟩ := x
  iintro H
  iapply Hpre $$ %Ψ %i %t %u
  iexact H

@[rocq_alias simuliris.simulation.slsls.least_def_ind]
theorem leastDef_ind (F R : SimFunc PROP Λ) (hR : NonExpansive R) (hF : NonExpansive F) :
    ⊢ (□ ∀ Φ π eₜ eₛ, simExprInner R F Φ π eₜ eₛ -∗ F Φ π eₜ eₛ)
      -∗ ∀ Φ π eₜ eₛ, leastDef R Φ π eₜ eₛ -∗ F Φ π eₜ eₛ := by
  iintro #Hpre
  iapply leastDef_strong_ind F R hR hF
  iintro !> %Φ %π %eₜ %eₛ Hsim
  iapply Hpre
  iapply simExprInner_mono $$ [] [] Hsim
  · iintro !> %_ %_ %_ %_ H
    iapply and_elim_l $$ H
  · iintro !> %_ %_ %_ %_ H
    iexact H

/-- The induction predicate returns the monotonicity resource at every
recursive occurrence. -/
@[rocq_alias simuliris.simulation.slsls.least_def_strong_mono]
theorem leastDef_strong_mono (R : SimFunc PROP Λ) (Φ Φ' : ExprRel PROP Λ)
    (π eₜ eₛ) (hne : NonExpansive R) :
    ⊢ (∀ t u, Φ t u ==∗ Φ' t u) -∗
      leastDef R Φ π eₜ eₛ -∗
      leastDef (fun Ψ i t u =>
        iprop(R Φ i t u ∗ (∀ t u, Φ t u ==∗ Ψ t u) ∨ R Ψ i t u)) Φ' π eₜ eₛ := by
  iintro Hmon Hleast
  irevert %Φ' Hmon
  let R' (Φ Ψ : ExprRel PROP Λ) (i : ThreadId) (t u : Λ.expr) :=
    iprop(R Φ i t u ∗ (∀ t u, Φ t u ==∗ Ψ t u) ∨ R Ψ i t u)
  let F : SimFunc PROP Λ := fun Φ i t u =>
    iprop(∀ Φ', (∀ t u, Φ t u ==∗ Φ' t u) -∗ leastDef (R' Φ) Φ' i t u)
  have hr : NonExpansive₂ R' := by
    constructor
    intro n Φ Ψ h Φ' Ψ' h' i t u
    have hr := exprRelFunc_ne R
    refine or_ne.ne (sep_ne.ne (hr.ne h (.refl i) (.refl t) (.refl u)) ?_)
      (hr.ne h' .rfl .rfl .rfl)
    refine forall_ne fun t => forall_ne fun u => ?_
    exact wand_ne.ne (h t u) (bupd_ne.ne (h' t u))
  have hf : NonExpansive F := by
    constructor
    intro n Φ Ψ h i t u
    refine forall_ne fun Φ' => wand_ne.ne ?_ ?_
    · refine forall_ne fun t => forall_ne fun u => ?_
      exact wand_ne.ne (h t u) .rfl
    · exact leastDef_ne.ne (x₁ := R' Φ) (x₂ := R' Ψ) (n := n)
        (fun _ => hr.ne h .rfl) .rfl .rfl .rfl u
  iapply leastDef_ind F R hne hf $$ [] Hleast
  iintro !> %Ψ %i %t %u Hrec
  unfold F
  iintro %Ψ' Hmon
  have hR : NonExpansive (R' Ψ) := ⟨fun _ _ _ h => hr.ne .rfl h⟩
  rw [leastDef_unfold _ i Ψ' t u hR]
  unfold simExprInner
  iintro %Pₜ %σₜ %Pₛ %σₛ %Tₛ %Kₛ Ha
  imod Hrec $$ Ha with ⟨Hval|⟨Hstep|Hcall⟩⟩
  · icases Hval with ⟨%u', %σₛ', Hnf, Hsi, HΦ⟩
    imod Hmon $$ HΦ with HΦ'
    imodintro
    ileft
    iexists u', σₛ'
    iframe
  · imodintro
    iright
    ileft
    icases Hstep with ⟨Hred, Hr⟩
    iframe Hred
    iintro %t' %efsₜ %σₜ' Hstep
    imod Hr $$ Hstep with ⟨Hstay|Hstep⟩
    · imodintro
      ileft
      icases Hstay with ⟨$, $, H₁⟩
      iapply H₁ $$ Hmon
    · imodintro
      iright
      icases Hstep with ⟨%u', %u'', %σₛ', %σₛ'', %efsₛ, H₁, H₂, H₄, H₅, H₆⟩
      iexists u', u'', σₛ', σₛ'', efsₛ
      iframe H₁ H₂ H₄
      isplitl [H₅ Hmon]
      · unfold R'
        ileft
        iframe
      iapply bigSepL2_impl $$ H₆
      iintro !> %_ %_ %_ %_ %_ H
      iright
      iexact H
  · imodintro
    iright
    iright
    icases Hcall with ⟨%f, %Kₜ, %vₜ, %Kₛ', %vₛ, %σₛ', H₁, H₂, H₃, H₄, H₅⟩
    iexists f, Kₜ, vₜ, Kₛ', vₛ, σₛ'
    iframe H₁ H₂ H₃ H₄
    iintro %vₜ' %vₛ' H₁
    ileft
    iframe Hmon
    iapply H₅ $$ H₁

@[rocq_alias simuliris.simulation.slsls.sim_expr_bupd_mono]
theorem simExpr_bupd_mono (Φ Φ' : ExprRel PROP Λ) (π eₜ eₛ) :
    ⊢ (∀ t u, Φ t u ==∗ Φ' t u) -∗ eₜ ⪯{π} eₛ [{ Φ }] -∗ eₜ ⪯{π} eₛ [{ Φ' }] := by
  iintro Ha Hmon
  let F : SimFunc PROP Λ := fun Ψ i t u => iprop(
    t ⪯{i} u [{ Φ }] ∗ (∀ t u, Φ t u ==∗ Ψ t u))
  have hf : NonExpansive F := by
    constructor
    intro n Ψ Ψ' h i t u
    refine sep_ne.ne .rfl (forall_ne fun t => forall_ne fun u => ?_)
    exact wand_ne.ne .rfl (bupd_ne.ne (h t u))
  iapply simExpr_strong_coind F hf $$ [] [Ha Hmon]
  · iintro !> %Ψ %i %t %u
    unfold F
    iintro ⟨Ha, Hmon⟩
    simp only [simExpr_eq, greatestDef_unfold Φ i t u]
    iapply leastDef_strong_mono _ _ _ _ _ _ greatestDef_ne $$ Hmon Ha
  · unfold F
    iframe

@[rocq_alias simuliris.simulation.slsls.sim_expr_mono]
theorem simExpr_mono (Φ Φ' : ExprRel PROP Λ) (π eₜ eₛ) :
    ⊢ (∀ t u, Φ t u -∗ Φ' t u) -∗ eₜ ⪯{π} eₛ [{ Φ }] -∗ eₜ ⪯{π} eₛ [{ Φ' }] := by
  iintro Hmon Ha
  iapply simExpr_bupd_mono $$ [Hmon] Ha
  iintro %t %u H
  imodintro
  iapply Hmon $$ H

@[rocq_alias simuliris.simulation.slsls.sim_expr_inner_base]
theorem simExprInner_base (G L : SimFunc PROP Λ) (Φ π eₜ eₛ) :
    ⊢ Φ eₜ eₛ -∗ simExprInner G L Φ π eₜ eₛ := by
  iintro He
  unfold simExprInner
  iintro %Pₜ %σₜ %Pₛ %σₛ %T %K ⟨Hstate, %h⟩
  imodintro
  ileft
  iexists eₛ, σₛ
  rw [list_insert_id h.1]
  iframe
  ipureintro
  exact .refl _ _

@[rocq_alias simuliris.simulation.slsls.sim_expr_base]
theorem simExpr_base (Φ : ExprRel PROP Λ) (eₜ eₛ π) :
    ⊢ Φ eₜ eₛ -∗ simExpr Φ π eₜ eₛ := by
  iintro He
  iapply (simExpr_fixpoint ..).mpr
  iapply simExprInner_base $$ He

@[rocq_alias simuliris.simulation.slsls.sim_expr_bupd]
theorem simExpr_bupd (Φ : ExprRel PROP Λ) (π eₜ eₛ) :
    eₜ ⪯{π} eₛ [{ fun t u => |==> Φ t u }] ⊢ eₜ ⪯{π} eₛ [{ Φ }] := by
  iintro H
  iapply simExpr_bupd_mono $$ [] H
  iintro %t %u H
  iexact H

/-! Bind. -/

@[rocq_alias simuliris.simulation.slsls.bind_coind_pred]
def Slsls.bindCoindPred : SimFunc PROP Λ :=
  fun Φ π eₜ eₛ => iprop(∃ (t u : Λ.expr) (Kₜ Kₛ : Λ.ectx),
    ⌜eₜ = Λ.fill Kₜ t⌝ ∗ ⌜eₛ = Λ.fill Kₛ u⌝ ∗
      t ⪯{π} u [{ fun t' u' => (Λ.fill Kₜ t') ⪯{π} (Λ.fill Kₛ u') [{ Φ }] }])

@[rocq_alias simuliris.simulation.slsls.bind_coind_rec]
def Slsls.bindCoindRec : SimFunc PROP Λ :=
  fun Φ π eₜ eₛ => iprop((∃ (t u : Λ.expr) (Kₜ Kₛ : Λ.ectx),
    ⌜eₜ = Λ.fill Kₜ t⌝ ∗ ⌜eₛ = Λ.fill Kₛ u⌝ ∗
      t ⪯{π} u [{ fun t' u' => (Λ.fill Kₜ t') ⪯{π} (Λ.fill Kₛ u') [{ Φ }] }]) ∨
    simExpr Φ π eₜ eₛ)

open Slsls

@[rocq_alias simuliris.simulation.slsls.bind_coind_pred_ne]
local instance Slsls.bindCoindPred_ne :
    NonExpansive (bindCoindPred (PROP := PROP) (Λ := Λ)) where
  ne n Φ Ψ h π t u := by
    unfold bindCoindPred
    iterate 4 refine exists_ne fun _ => ?_
    refine sep_ne.ne .rfl (sep_ne.ne .rfl ?_)
    exact simExpr_ne n (fun _ _ => simExpr_ne n h rfl rfl rfl) rfl rfl rfl

@[rocq_alias simuliris.simulation.slsls.bind_coind_rec_ne]
local instance Slsls.bindCoindRec_ne :
    NonExpansive (bindCoindRec (PROP := PROP) (Λ := Λ)) where
  ne n _ _ h π t u := or_ne.ne (bindCoindPred_ne.ne h π t u) (simExpr_ne n h rfl rfl rfl)

@[rocq_alias simuliris.simulation.slsls.sim_expr_bind]
theorem simExpr_bind (Kₜ Kₛ : Λ.ectx) (eₜ eₛ) (Φ : ExprRel PROP Λ) (π : ThreadId) :
    eₜ ⪯{π} eₛ [{ fun t u => (Λ.fill Kₜ t) ⪯{π} (Λ.fill Kₛ u) [{ Φ }] }] ⊢
      (Λ.fill Kₜ eₜ) ⪯{π} (Λ.fill Kₛ eₛ) [{ Φ }] := by
  iintro H
  iapply simExpr_strong_coind bindCoindPred bindCoindPred_ne $$ [] [H]
  rotate_left
  · unfold bindCoindPred
    iexists eₜ, eₛ, Kₜ, Kₛ
    iframe H
    isplit <;> ipureintro <;> rfl
  clear Φ π eₜ eₛ Kₜ Kₛ
  iintro !> %Φ %π %t' %u' IH
  unfold bindCoindPred
  icases IH with ⟨%eₜ, %eₛ, %Kₜ, %Kₛ, %ht, %hu, H⟩
  subst t' u'
  ihave Hleast : leastDef greatestDef
      (fun t u => simExpr Φ π (Λ.fill Kₜ t) (Λ.fill Kₛ u)) π eₜ eₛ $$ [H]
  · rw [← greatestDef_unfold]
    simp only [simExpr_eq]
    iexact H
  let F : SimFunc PROP Λ := fun Ψ i t u => iprop(
    ∀ Φ, (∀ t u, Ψ t u -∗ simExpr Φ i (Λ.fill Kₜ t) (Λ.fill Kₛ u)) -∗
      leastDef bindCoindRec Φ i (Λ.fill Kₜ t) (Λ.fill Kₛ u))
  have hne : NonExpansive F := by
    constructor
    intro n Ψ Ψ' h i t u
    refine forall_ne fun _ => wand_ne.ne ?_ .rfl
    exact forall_ne fun t => forall_ne fun u => wand_ne.ne (h t u) .rfl
  ihave Hgen : ∀ Ψ i t u, leastDef greatestDef Ψ i t u -∗ F Ψ i t u $$ []
  · clear Φ π eₜ eₛ
    iintro %Ψ %i %t %u HL
    iapply leastDef_ind F greatestDef greatestDef_ne hne $$ [] HL
    clear Ψ i t u
    iintro !> %Ψ %i %t %u Hinner
    unfold F
    iintro %Φ Hcont
    rw [leastDef_unfold bindCoindRec i Φ _ _ bindCoindRec_ne]
    unfold simExprInner
    iintro %Pₜ %σₜ %Pₛ %σₛ %T %Kₛ' ⟨Hs, %h⟩
    obtain ⟨hT, hsafe⟩ := h
    imod Hinner $$ %Pₜ %σₜ %Pₛ %σₛ %T %(Λ.compEctx Kₛ' Kₛ) [Hs] with H
    · iframe Hs
      ipureintro
      rw [← fill_comp]
      exact ⟨hT, hsafe⟩
    icases H with ⟨Hval|⟨Hstep|Hcall⟩⟩
    · icases Hval with ⟨%u', %σₛ', %hstutter, Hstate, Hpost⟩
      ispecialize Hcont $$ Hpost
      ihave Hctx := (simExpr_unfold ..).mp $$ Hcont
      imod Hctx $$ %Pₜ %σₜ %Pₛ %σₛ' %(T.set i (Λ.fill (Λ.compEctx Kₛ' Kₛ) u')) %Kₛ'
        [Hstate] with H
      · iframe Hstate
        ipureintro
        rw [← fill_comp]
        refine ⟨List.getElem?_set_self (List.getElem?_eq_some_iff.mp hT).choose, ?_⟩
        apply pool_safe_no_forks _ _ _ _ _ _ _ hsafe hT
        exact fill_no_forks _ _ _ _ _ _ (fill_no_forks _ _ _ _ _ _ hstutter)
      icases H with ⟨Hv|⟨Hstep|Hcall⟩⟩
      · imodintro
        ileft
        icases Hv with ⟨%u'', %σₛ'', %hnf, Hsi, HΦ⟩
        iexists u'', σₛ''
        rw [List.set_set]
        iframe
        ipureintro
        exact no_forks_trans _ _ _ _ _ _ _ (fill_no_forks _ _ _ _ _ _ hstutter) hnf
      · imodintro
        iright
        ileft
        icases Hstep with ⟨$, Hstep⟩
        iintro %t' %efsₜ %σₜ' Hprim
        imod Hstep $$ Hprim with ⟨⟨%hefs, Hsi, Hsim⟩|Hstep⟩
        · subst efsₜ
          rcases no_forks_inv_r _ _ _ _ _ hstutter with ⟨rfl, rfl⟩ | ⟨u'', σₛ'', hsteps, hstep⟩
          · imodintro
            ileft
            rw [← fill_comp, list_insert_id hT]
            iframe Hsi
            isplitr
            · ipureintro
              rfl
            simp only [simExpr_eq, greatestDef_unfold Φ i t' (Λ.fill Kₛ u')]
            iapply leastDef_mono _ _ _ _ _ _ bindCoindRec_ne $$ [] Hsim
            iintro !> %_ %_ %_ %_ Hrec
            unfold bindCoindRec
            iright
            rw [simExpr_eq]
            iexact Hrec
          · imodintro
            iright
            rw [← fill_comp]
            iexists (Λ.fill Kₛ u''), (Λ.fill Kₛ u'), σₛ'', σₛ', ([] : List Λ.expr)
            rw [List.append_nil]
            isplitr
            · ipureintro
              exact fill_no_forks _ _ _ _ _ _ hsteps
            isplitr
            · ipureintro
              exact fill_prim_step _ _ _ _ _ _ _ hstep
            iframe Hsi
            isplitl [Hsim]
            · unfold bindCoindRec
              iright
              iexact Hsim
            · iapply bigSepL2_nil.mpr
              itrivial
        · icases Hstep with ⟨%u'', %u''', %σₛ'', %σₛ''', %efsₛ, %hnf, Hp, Hsi, Hsim, Hforks⟩
          imodintro
          iright
          iexists u'', u''', σₛ'', σₛ''', efsₛ
          rw [List.set_set]
          iframe Hp Hsi
          isplitr
          · ipureintro
            exact no_forks_trans _ _ _ _ _ _ _ (fill_no_forks _ _ _ _ _ _ hstutter) hnf
          isplitl [Hsim]
          · unfold bindCoindRec
            iright
            iexact Hsim
          iapply bigSepL2_impl $$ Hforks
          iintro !> %_ %_ %_ %_ %_ H
          rw [List.length_set]
          unfold bindCoindRec
          iright
          iexact H
      · imodintro
        iright
        iright
        icases Hcall with ⟨%f, %Kₜ', %vₜ, %Kₛ'', %vₛ, %σₛ'', %hfill, %hnf, HΩ, Hsi, Hsim⟩
        iexists f, Kₜ', vₜ, Kₛ'', vₛ, σₛ''
        rw [List.set_set]
        iframe HΩ Hsi
        isplitr
        · ipureintro
          exact hfill
        isplitr
        · ipureintro
          exact no_forks_trans _ _ _ _ _ _ _ (fill_no_forks _ _ _ _ _ _ hstutter) hnf
        iintro %_ %_ HΩ
        unfold bindCoindRec
        iright
        iapply Hsim $$ HΩ
    · imodintro
      iright
      ileft
      icases Hstep with ⟨%hred, Hstep⟩
      isplitr
      · ipureintro
        exact fill_reducible Pₜ Kₜ _ _ hred
      iintro %t' %efs %σₜ' %hstep
      obtain ⟨t'', rfl, hprim⟩ := fill_reducible_prim_step _ _ _ _ _ _ _ hred hstep
      imod Hstep $$ %t'' %efs %σₜ' [] with Hstep
      · ipureintro
        exact hprim
      imodintro
      icases Hstep with ⟨⟨Hnf, Hstate, Hstutter⟩|Hstep⟩
      · ileft
        iframe Hnf Hstate
        iapply Hstutter $$ Hcont
      · iright
        icases Hstep with ⟨%u', %u'', %σₛ', %σₛ'', %efs', %hnf, %hp, Hstate, Hrec, Hfrk⟩
        iexists (Λ.fill Kₛ u'), (Λ.fill Kₛ u''), σₛ', σₛ'', efs'
        rw [← fill_comp]
        iframe Hstate
        isplitr
        · ipureintro
          exact fill_no_forks _ _ _ _ _ _ hnf
        isplitr
        · ipureintro
          exact fill_prim_step _ _ _ _ _ _ _ hp
        isplitl [Hcont Hrec]
        · unfold bindCoindRec
          ileft
          iexists t'', u'', Kₜ, Kₛ
          isplitr
          · ipureintro
            rfl
          isplitr
          · ipureintro
            rfl
          iapply simExpr_mono $$ Hcont
          rw [simExpr_eq]
          iexact Hrec
        · iapply bigSepL2_impl $$ Hfrk
          iintro !> %_ %_ %_ %_ %_ H
          unfold bindCoindRec
          iright
          rw [simExpr_eq]
          iexact H
    · imodintro
      iright
      iright
      icases Hcall with ⟨%f, %Kₜ', %vₜ, %Kₛ'', %vₛ, %σₛ', %ht, %hnf, Hval, Hstate, Hrec⟩
      subst t
      iexists f, (Λ.compEctx Kₜ Kₜ'), vₜ, (Λ.compEctx Kₛ Kₛ''), vₛ, σₛ'
      simp only [← fill_comp]
      iframe Hval Hstate
      isplitr
      · ipureintro
        exact fill_no_forks _ _ _ _ _ _ hnf
      iintro %vₜ' %vₛ' Hv
      ispecialize Hrec $$ Hv
      unfold bindCoindRec
      ileft
      iexists (Λ.fill Kₜ' (ofVal vₜ')), (Λ.fill Kₛ'' (ofVal vₛ')), Kₜ, Kₛ
      isplitr
      · ipureintro
        rfl
      isplitr
      · ipureintro
        rfl
      iapply simExpr_mono $$ Hcont
      rw [simExpr_eq]
      iexact Hrec
  ispecialize Hgen $$ Hleast
  unfold F bindCoindRec
  iapply Hgen $$ %Φ
  iintro %_ %_ H
  iexact H

@[rocq_alias simuliris.simulation.slsls.sim_expr_decompose]
theorem simExpr_decompose (eₜ eₛ : Λ.expr) (Φ Ψ : ExprRel PROP Λ) (π : ThreadId) :
    ⊢ eₜ ⪯{π} eₛ [{ Ψ }] -∗
      (∀ t u, Ψ t u -∗ t ⪯{π} u [{ Φ }]) -∗ eₜ ⪯{π} eₛ [{ Φ }] := by
  iintro H₁ H₂
  ihave H : simExpr Φ π (Λ.fill Λ.emptyEctx eₜ) (Λ.fill Λ.emptyEctx eₛ) $$ [H₁ H₂]
  · iapply simExpr_bind
    iapply simExpr_mono $$ [H₂] H₁
    iintro %t %u
    rw [fill_empty, fill_empty]
    iapply H₂
  rw [← simExpr_proper (Φ := Φ) (Ψ := Φ) (fun _ _ => rfl) (rfl : π = π)
    (fill_empty eₜ) (fill_empty eₛ)]
  iexact H

@[rocq_alias simuliris.simulation.slsls.join_expr]
def joinExpr (F : SimFunc PROP Λ) : SimFunc PROP Λ :=
  fun Φ π => simExpr (fun t u => iprop(F Φ π t u ∨ Φ t u)) π

@[rocq_alias simuliris.simulation.slsls.join_expr_ne]
instance joinExpr_ne (F : SimFunc PROP Λ) [hne : NonExpansive F] : NonExpansive (joinExpr F) where
  ne n _ _ h π _ _ :=
    simExpr_ne n (fun t u =>
      or_ne.ne ((exprRelFunc_ne F).ne h (.refl π) .rfl .rfl) (h t u)) rfl rfl rfl

@[rocq_alias simuliris.simulation.slsls.lock_step]
def lockStep (Φ : ExprRel PROP Λ) (π : ThreadId) (eₜ eₛ : Λ.expr) : PROP :=
  iprop(∀ Pₜ σₜ Pₛ σₛ Tₛ Kₛ,
    stateInterp Pₜ σₜ Pₛ σₛ Tₛ ∗ ⌜Tₛ[π]? = some (Λ.fill Kₛ eₛ) ∧ PoolSafe Pₛ Tₛ σₛ⌝ ==∗
    ⌜Reducible Pₜ eₜ σₜ⌝ ∗
    ∀ eₜ' σₜ' efsₜ, ⌜PrimStep Pₜ eₜ σₜ eₜ' σₜ' efsₜ⌝ ==∗
    ∃ eₛ' σₛ', ⌜efsₜ = []⌝ ∗ ⌜StepNoFork Pₛ eₛ σₛ eₛ' σₛ'⌝ ∗
      stateInterp Pₜ σₜ' Pₛ σₛ' (Tₛ.set π (Λ.fill Kₛ eₛ')) ∗ Φ eₜ' eₛ')

@[rocq_alias simuliris.simulation.slsls.sim_expr_paco]
theorem simExpr_paco (F : SimFunc PROP Λ) (Φ π eₜ eₛ) (hne : NonExpansive F) :
    ⊢ □ (∀ Φ π t u, F Φ π t u -∗ lockStep (joinExpr F Φ π) π t u) -∗
      F Φ π eₜ eₛ -∗ eₜ ⪯{π} eₛ [{ Φ }] := by
  iintro #Hlock HF
  iapply simExpr_strong_coind (joinExpr F) (joinExpr_ne F) $$ [] [HF]
  rotate_left
  · unfold joinExpr
    iapply simExpr_base
    ileft
    iexact HF
  clear Φ π eₜ eₛ
  iintro !> %Φ %π %eₜ %eₛ Hs
  ihave Hleast : leastDef greatestDef (fun t u => iprop(F Φ π t u ∨ Φ t u)) π eₜ eₛ $$ [Hs]
  · rw [← greatestDef_unfold]
    unfold joinExpr
    rw [simExpr_eq]
    iexact Hs
  let R : SimFunc PROP Λ := fun Φ i t u => iprop(joinExpr F Φ i t u ∨ greatestDef Φ i t u)
  have hr : NonExpansive R :=
    ⟨fun n _ _ h i t u =>
      or_ne.ne ((exprRelFunc_ne (joinExpr F)).ne h (.refl i) (.refl t) (.refl u))
        (greatestDef_ne.ne (n := n) h i t u)⟩
  let Rec : SimFunc PROP Λ := fun Ψ i t u => iprop(
    ∀ Φ, (∀ t u, Ψ t u -∗ F Φ i t u ∨ Φ t u) -∗ leastDef R Φ i t u)
  have hc : NonExpansive Rec := by
    constructor
    intro n Ψ Ψ' h i t u
    refine forall_ne fun _ => wand_ne.ne ?_ .rfl
    exact forall_ne fun t => forall_ne fun u => wand_ne.ne (h t u) .rfl
  rw [simExpr_eq]
  iapply leastDef_ind Rec greatestDef greatestDef_ne hc $$ [] Hleast %Φ []
  rotate_left
  · iintro %_ %_ H
    iexact H
  clear Φ π eₜ eₛ
  iintro !> %Ψ %π %eₜ %eₛ Hinner
  unfold Rec
  iintro %Φ Hmon
  rw [leastDef_unfold _ π Φ eₜ eₛ hr]
  unfold simExprInner
  iintro %Pₜ %σₜ %Pₛ %σₛ %T %K ⟨Hs, %h⟩
  obtain ⟨hT, hsafe⟩ := h
  imod Hinner $$ %Pₜ %σₜ %Pₛ %σₛ %T %K [Hs] with H
  · iframe Hs
    ipureintro
    exact ⟨hT, hsafe⟩
  icases H with ⟨Hval|⟨Hstep|Hcall⟩⟩
  · icases Hval with ⟨%u', %σₛ', %hstutter, Hstate, Hpost⟩
    icases Hmon $$ Hpost with ⟨HF|Hpost⟩
    · unfold lockStep
      imod Hlock $$ HF %Pₜ %σₜ %Pₛ %σₛ' %(T.set π (Λ.fill K u')) %K [Hstate]
        with ⟨Hred, Hstep⟩
      · iframe Hstate
        ipureintro
        refine ⟨List.getElem?_set_self (List.getElem?_eq_some_iff.mp hT).choose, ?_⟩
        exact pool_safe_no_forks _ _ _ _ _ _ _ hsafe hT (fill_no_forks _ _ _ _ _ _ hstutter)
      imodintro
      iright
      ileft
      iframe Hred
      iintro %t' %efsₜ %σₜ' Hprim
      imod Hstep $$ Hprim with ⟨%u'', %σₛ'', %hefs, %hnf, Hsi, Hjoin⟩
      subst efsₜ
      imodintro
      iright
      rw [List.set_set]
      iexists u', u'', σₛ', σₛ'', ([] : List Λ.expr)
      rw [List.append_nil]
      iframe Hsi
      isplitr
      · ipureintro
        exact hstutter
      isplitr
      · ipureintro
        exact hnf
      isplitl [Hjoin]
      · unfold R
        ileft
        iexact Hjoin
      · iapply bigSepL2_nil.mpr
        itrivial
    · imodintro
      ileft
      iexists u', σₛ'
      iframe
      ipureintro
      exact hstutter
  · imodintro
    iright
    ileft
    icases Hstep with ⟨$, Hstep⟩
    iintro %t' %efs %σₜ' Hprim
    imod Hstep $$ Hprim with ⟨⟨Hnf, Hstate, Hstutter⟩|Hstep⟩
    · imodintro
      ileft
      iframe Hnf Hstate
      iapply Hstutter $$ Hmon
    · imodintro
      iright
      icases Hstep with ⟨%u', %u'', %σₛ', %σₛ'', %efs', Hnf, Hp, Hstate, Hrec, Hfrk⟩
      iexists u', u'', σₛ', σₛ'', efs'
      iframe Hnf Hp Hstate
      isplitl [Hmon Hrec]
      · unfold R
        ileft
        unfold joinExpr
        iapply simExpr_mono $$ Hmon
        rw [simExpr_eq]
        iexact Hrec
      · iapply bigSepL2_impl $$ Hfrk
        iintro !> %_ %_ %_ %_ %_ H
        unfold R
        iright
        iexact H
  · imodintro
    iright
    iright
    icases Hcall with ⟨%f, %Kₜ', %vₜ, %Kₛ', %vₛ, %σₛ', He, Hnf, Hval, Hstate, Hrec⟩
    iexists f, Kₜ', vₜ, Kₛ', vₛ, σₛ'
    iframe He Hnf Hval Hstate
    iintro %vₜ' %vₛ' Hv
    ispecialize Hrec $$ Hv
    unfold R
    ileft
    unfold joinExpr
    iapply simExpr_mono $$ Hmon
    rw [simExpr_eq]
    iexact Hrec

/-! Derived value and expression rules. -/

@[rocq_alias simuliris.simulation.slsls.sim_value]
theorem sim_value (Φ : Λ.val → Λ.val → PROP) (π vₜ vₛ) :
    ⊢ Φ vₜ vₛ -∗ (ofVal vₜ) ⪯{π} (ofVal vₛ) {{ Φ }} := by
  change ⊢ Φ vₜ vₛ -∗ simExpr (liftPost Φ) π (ofVal vₜ) (ofVal vₛ)
  iintro Hv
  iapply simExpr_base
  unfold liftPost
  iexists vₜ, vₛ
  iframe Hv
  isplit <;> ipureintro <;> rfl

@[rocq_alias simuliris.simulation.slsls.bupd_sim]
theorem bupd_sim (Φ : ExprRel PROP Λ) (π eₜ eₛ) :
    ⊢ (|==> eₜ ⪯{π} eₛ [{ Φ }]) -∗ eₜ ⪯{π} eₛ [{ Φ }] := by
  iintro Hv
  rw [(simExpr_unfold Φ π eₜ eₛ).to_eq]
  iintro %_ %_ %_ %_ %_ %_ H
  imod Hv with Hv
  iapply Hv $$ H

@[rocq_alias simuliris.simulation.slsls.lift_post_mon]
theorem liftPost_mon {PROP : Type _} [BI PROP] [BIUpdate PROP] [BIAffine PROP]
    {Λ : Language} [SimulirisGS PROP Λ] (Φ Φ' : Λ.val → Λ.val → PROP) :
    (∀ t u, Φ t u -∗ Φ' t u) ⊢ ∀ t u, liftPost Φ t u -∗ liftPost Φ' t u := by
  iintro Hmon %t %u
  unfold liftPost
  iintro ⟨%vₜ, %vₛ, %ht, %hu, Hp⟩
  subst t u
  iexists vₜ, vₛ
  isplitr
  · ipureintro
    rfl
  isplitr
  · ipureintro
    rfl
  iapply Hmon $$ Hp

@[rocq_alias simuliris.simulation.slsls.sim_mono]
theorem sim_mono (Φ Φ' : Λ.val → Λ.val → PROP) (π : ThreadId) :
    (∀ t u, Φ t u -∗ Φ' t u) ⊢
      ∀ eₛ eₜ, eₜ ⪯{π} eₛ {{ Φ }} -∗ eₜ ⪯{π} eₛ {{ Φ' }} := by
  iintro Hmon %eₛ %eₜ Ha
  unfold sim simStutter simDef
  iapply simExpr_mono $$ [Hmon] Ha
  iapply liftPost_mon $$ Hmon

@[rocq_alias simuliris.simulation.slsls.sim_bupd]
theorem sim_bupd (Φ : Λ.val → Λ.val → PROP) (π eₜ eₛ) :
    eₜ ⪯{π} eₛ {{ fun t u => |==> Φ t u }} ⊢ eₜ ⪯{π} eₛ {{ Φ }} := by
  iintro Hv
  unfold sim simStutter simDef
  iapply simExpr_bupd
  iapply simExpr_mono $$ [] Hv
  iintro %t %u
  unfold liftPost
  iintro ⟨%vₜ, %vₛ, %ht, %hu, Ha⟩
  subst t u
  imod Ha with Ha
  imodintro
  iexists vₜ, vₛ
  iframe Ha
  isplit <;> ipureintro <;> rfl

@[rocq_alias simuliris.simulation.slsls.sim_bind]
theorem sim_bind (eₜ eₛ : Λ.expr) (Kₜ Kₛ : Λ.ectx) (Φ : ExprRel PROP Λ) (π : ThreadId) :
    eₜ ⪯{π} eₛ {{ fun vₜ vₛ => (Λ.fill Kₜ (ofVal vₜ)) ⪯{π} (Λ.fill Kₛ (ofVal vₛ)) [{ Φ }] }} ⊢
      (Λ.fill Kₜ eₜ) ⪯{π} (Λ.fill Kₛ eₛ) [{ Φ }] := by
  iintro Ha
  iapply simExpr_bind
  unfold sim simStutter simDef
  iapply simExpr_mono $$ [] Ha
  unfold liftPost
  iintro %t %u ⟨%vₜ, %vₛ, %ht, %hu, Hsim⟩
  subst t u
  iexact Hsim

@[rocq_alias simuliris.simulation.slsls.sim_call_inline]
theorem sim_call_inline (Pₜ Pₛ : Prog Λ) (vₜ vₛ fnₜ fnₛ f) (Φ : ExprRel PROP Λ) (π : ThreadId)
    (htgt : Pₜ[f]? = some fnₜ) (hsrc : Pₛ[f]? = some fnₛ) :
    ⊢ progsAre Pₜ Pₛ -∗ extRel π vₜ vₛ -∗
      (∀ t u, extRel π t u -∗ (Λ.applyFunc fnₜ t) ⪯{π} (Λ.applyFunc fnₛ u) [{ Φ }]) -∗
      (ofCall f vₜ) ⪯{π} (ofCall f vₛ) [{ Φ }] := by
  iintro #Hprog Hval Hsim
  iapply (simExpr_unfold ..).mpr
  iintro %Pₜ' %σₜ %Pₛ' %σₛ %T %K ⟨Hsi, %h⟩
  imodintro
  iright
  ileft
  unfold progsAre
  icases Hprog $$ Hsi with ⟨%hpt, %hps⟩
  subst Pₜ' Pₛ'
  iclear Hprog
  isplitr
  · ipureintro
    exact base_prim_reducible Pₜ _ _ ⟨_, _, _, call_base_step_intro _ _ _ _ _ htgt⟩
  iintro %t %efs %σₜ' %hp
  imodintro
  obtain ⟨fnₜ', heq, rfl, rfl, rfl⟩ :=
    prim_step_call_inv Pₜ Λ.emptyEctx f vₜ t σₜ σₜ' efs (by rw [fill_empty]; exact hp)
  iright
  iexists (ofCall f vₛ), (Λ.applyFunc fnₛ vₛ), σₛ, σₛ, ([] : List Λ.expr)
  isplitr
  · ipureintro
    exact .refl _ _
  isplitr
  · ipureintro
    exact base_prim_step _ _ _ _ _ _ (call_base_step_intro _ _ _ _ _ hsrc)
  isplitl [Hsi]
  · rw [List.append_nil]
    iapply stateInterp_pure_prim_step _ _ _ _ _ _ _ _ h.1 (fun σ =>
      fill_prim_step _ _ _ _ _ _ _ (base_prim_step _ _ _ _ _ _
        (call_base_step_intro _ _ _ _ σ hsrc))) $$ Hsi
  · rw [fill_empty]
    obtain rfl := Option.some.inj (heq.symm.trans htgt)
    ispecialize Hsim $$ Hval
    iframe Hsim
    iapply bigSepL2_nil.mpr
    itrivial

@[rocq_alias simuliris.simulation.slsls.sim_frame_r]
theorem sim_frame_r (eₜ eₛ : Λ.expr) (R : PROP) (Φ : Λ.val → Λ.val → PROP) (π) :
    eₜ ⪯{π} eₛ {{ Φ }} ∗ R ⊢ eₜ ⪯{π} eₛ {{ fun t u => Φ t u ∗ R }} := by
  iintro ⟨Hsim, HR⟩
  iapply sim_mono $$ [HR] Hsim
  iintro %t %u H
  iframe

@[rocq_alias simuliris.simulation.slsls.sim_frame_l]
theorem sim_frame_l (eₜ eₛ : Λ.expr) (R : PROP) (Φ : Λ.val → Λ.val → PROP) (π) :
    R ∗ eₜ ⪯{π} eₛ {{ Φ }} ⊢ eₜ ⪯{π} eₛ {{ fun t u => R ∗ Φ t u }} := by
  iintro ⟨HR, Hsim⟩
  iapply sim_mono $$ [HR] Hsim
  iintro %t %u H
  iframe

@[rocq_alias simuliris.simulation.slsls.sim_wand]
theorem sim_wand (eₜ eₛ : Λ.expr) (Φ Ψ : Λ.val → Λ.val → PROP) (π) :
    ⊢ eₜ ⪯{π} eₛ {{ Φ }} -∗ (∀ t u, Φ t u -∗ Ψ t u) -∗ eₜ ⪯{π} eₛ {{ Ψ }} := by
  iintro H Hv
  iapply sim_mono $$ Hv H

@[rocq_alias simuliris.simulation.slsls.sim_wand_l]
theorem sim_wand_l (eₜ eₛ : Λ.expr) (Φ Ψ : Λ.val → Λ.val → PROP) (π) :
    (∀ t u, Φ t u -∗ Ψ t u) ∗ eₜ ⪯{π} eₛ {{ Φ }} ⊢ eₜ ⪯{π} eₛ {{ Ψ }} := by
  iintro ⟨Hv, H⟩
  iapply sim_wand $$ H Hv

@[rocq_alias simuliris.simulation.slsls.sim_wand_r]
theorem sim_wand_r (eₜ eₛ : Λ.expr) (Φ Ψ : Λ.val → Λ.val → PROP) (π) :
    eₜ ⪯{π} eₛ {{ Φ }} ∗ (∀ t u, Φ t u -∗ Ψ t u) ⊢ eₜ ⪯{π} eₛ {{ Ψ }} := by
  iintro ⟨H, Hv⟩
  iapply sim_wand $$ H Hv

@[rocq_alias simuliris.simulation.slsls.sim_expr_wand]
theorem simExpr_wand (eₜ eₛ : Λ.expr) (Φ Ψ : ExprRel PROP Λ) (π) :
    ⊢ eₜ ⪯{π} eₛ [{ Φ }] -∗ (∀ t u, Φ t u -∗ Ψ t u) -∗ eₜ ⪯{π} eₛ [{ Ψ }] := by
  iintro H Hv
  iapply simExpr_mono $$ Hv H

/-! Updating the state interpretation. -/

@[rocq_alias simuliris.simulation.slsls.update_si_strong]
def updateSIStrong (eₛ : Λ.expr) (π : ThreadId) (P : PROP) : PROP :=
  iprop(∀ Pₜ σₜ Pₛ σₛ Tₛ Kₛ,
    stateInterp Pₜ σₜ Pₛ σₛ Tₛ -∗
    ⌜Tₛ[π]? = some (Λ.fill Kₛ eₛ) ∧ PoolSafe Pₛ Tₛ σₛ⌝ ==∗
    stateInterp Pₜ σₜ Pₛ σₛ Tₛ ∗ P)

@[rocq_alias simuliris.simulation.slsls.update_si_strong_proper]
theorem updateSIStrong_proper {PROP : Type _} [BI PROP] [BIUpdate PROP] [BIAffine PROP]
    {Λ : Language} [SimulirisGS PROP Λ]
    (e : Λ.expr) (π) {P Q : PROP} (h : P = Q) :
    updateSIStrong e π P = updateSIStrong e π Q := congrArg _ h

@[rocq_alias simuliris.simulation.slsls.sim_update_si_strong]
theorem sim_updateSI_strong (eₜ eₛ : Λ.expr) (Φ : ExprRel PROP Λ) (π) :
    ⊢ updateSIStrong eₛ π (eₜ ⪯{π} eₛ [{ Φ }]) -∗ eₜ ⪯{π} eₛ [{ Φ }] := by
  iintro Hupd
  iapply (simExpr_unfold ..).mpr
  iintro %_ %_ %_ %_ %_ %K ⟨Hstate, %hsafe⟩
  unfold updateSIStrong
  imod Hupd $$ Hstate %hsafe with ⟨Hstate, Hsim⟩
  ihave H := (simExpr_unfold ..).mp $$ Hsim
  iapply H
  iframe Hstate
  ipureintro
  exact hsafe

@[rocq_alias simuliris.simulation.slsls.update_si]
def updateSI (P : PROP) : PROP :=
  iprop(∀ (Pₜ : Prog Λ) σₜ Pₛ σₛ Tₛ,
    stateInterp Pₜ σₜ Pₛ σₛ Tₛ ==∗ stateInterp Pₜ σₜ Pₛ σₛ Tₛ ∗ P)

@[rocq_alias simuliris.simulation.slsls.update_si_proper]
theorem updateSI_proper {PROP : Type _} [BI PROP] [BIUpdate PROP] [BIAffine PROP]
    {Λ : Language} [SimulirisGS PROP Λ]
    {P Q : PROP} (h : P = Q) : updateSI (Λ := Λ) P = updateSI (Λ := Λ) Q := congrArg _ h

@[rocq_alias simuliris.simulation.slsls.sim_update_si]
theorem sim_updateSI (eₜ eₛ : Λ.expr) (Φ : ExprRel PROP Λ) (π) :
    ⊢ updateSI (Λ := Λ) (eₜ ⪯{π} eₛ [{ Φ }]) -∗ eₜ ⪯{π} eₛ [{ Φ }] := by
  iintro Hupd
  iapply sim_updateSI_strong
  unfold updateSIStrong updateSI
  iintro %_ %_ %_ %_ %_ %_ Hstate %_
  iapply Hupd $$ Hstate

@[rocq_alias simuliris.simulation.slsls.sim_step_source]
theorem sim_step_source (eₜ eₛ : Λ.expr) (Φ : ExprRel PROP Λ) (π : ThreadId) :
    ⊢ (∀ Pₛ σₛ Pₜ σₜ T K,
        stateInterp Pₜ σₜ Pₛ σₛ T ∗ ⌜T[π]? = some (Λ.fill K eₛ) ∧ PoolSafe Pₛ T σₛ⌝ ==∗
        ∃ u σₛ', ⌜StepsNoFork Pₛ eₛ σₛ u σₛ'⌝ ∗
          stateInterp Pₜ σₜ Pₛ σₛ' (T.set π (Λ.fill K u)) ∗ eₜ ⪯{π} u [{ Φ }]) -∗
      eₜ ⪯{π} eₛ [{ Φ }] := by
  iintro Hsource
  iapply (simExpr_unfold ..).mpr
  iintro %Pₜ %σₜ %Pₛ %σₛ %T %K ⟨Hstate, %h⟩
  obtain ⟨hT, hsafe⟩ := h
  imod Hsource $$ %Pₛ %σₛ %Pₜ %σₜ %T %K [Hstate] with ⟨%u, %σₛ', %he, Hstate, Hsim⟩
  · iframe Hstate
    ipureintro
    exact ⟨hT, hsafe⟩
  ihave H := (simExpr_unfold ..).mp $$ Hsim
  imod H $$ %Pₜ %σₜ %Pₛ %σₛ' %(T.set π (Λ.fill K u)) %K [Hstate] with Hsim
  · iframe Hstate
    ipureintro
    exact ⟨List.getElem?_set_self (List.getElem?_eq_some_iff.mp hT).choose,
      pool_safe_no_forks _ _ _ _ _ _ _ hsafe hT (fill_no_forks _ _ _ _ _ _ he)⟩
  imodintro
  icases Hsim with ⟨Hval|⟨Hstep|Hcall⟩⟩
  · ileft
    icases Hval with ⟨%u', %σₛ'', %hnf, Hstate, HΦ⟩
    rw [List.set_set]
    iexists u', σₛ''
    iframe
    ipureintro
    exact no_forks_trans _ _ _ _ _ _ _ he hnf
  · iright
    ileft
    icases Hstep with ⟨$, Hstep⟩
    iintro %t %efsₜ %σₜ' Hprim
    imod Hstep $$ Hprim with ⟨Hstutter|Hred⟩
    · imodintro
      rcases no_forks_inv_r _ _ _ _ _ he with ⟨rfl, rfl⟩ | ⟨u', σₛ'', hnfs, hnf⟩
      · ileft
        rw [list_insert_id hT]
        iexact Hstutter
      · iright
        iexists u', u, σₛ'', σₛ', ([] : List Λ.expr)
        rw [List.append_nil]
        icases Hstutter with ⟨%hefs, Hsi, Hsim⟩
        subst efsₜ
        iframe Hsi Hsim
        isplitr
        · ipureintro
          exact hnfs
        isplitr
        · ipureintro
          exact hnf
        iapply bigSepL2_nil.mpr
        itrivial
    · imodintro
      iright
      icases Hred with ⟨%u', %u'', %σₛ'', %σₛ''', %efsₛ, %hnf, Hstep, Hstate, Hsim, Hfrks⟩
      rw [List.set_set, List.length_set]
      iexists u', u'', σₛ'', σₛ''', efsₛ
      iframe
      ipureintro
      exact no_forks_trans _ _ _ _ _ _ _ he hnf
  · icases Hcall with ⟨%f, %Kₜ, %vₜ, %Kₛ', %vₛ, %σₛ'', He, %hnf, Hv, Hstate, Hsim⟩
    iright
    iright
    iexists f, Kₜ, vₜ, Kₛ', vₛ, σₛ''
    rw [List.set_set]
    iframe
    ipureintro
    exact no_forks_trans _ _ _ _ _ _ _ he hnf

/-- Combine the two step alternatives into a reflexive, transitive source prefix. -/
@[rocq_alias simuliris.simulation.slsls.sim_step_target]
theorem sim_step_target (eₜ eₛ : Λ.expr) (Φ : ExprRel PROP Λ) (π : ThreadId) :
    ⊢ (∀ Pₜ Pₛ σₜ σₛ T K,
        stateInterp Pₜ σₜ Pₛ σₛ T ∗ ⌜T[π]? = some (Λ.fill K eₛ) ∧ PoolSafe Pₛ T σₛ⌝ ==∗
        ⌜Reducible Pₜ eₜ σₜ⌝ ∗
        ∀ t efsₜ σₜ', ⌜PrimStep Pₜ eₜ σₜ t σₜ' efsₜ⌝ ==∗
        ∃ u σₛ', ⌜efsₜ = []⌝ ∗ ⌜StepsNoFork Pₛ eₛ σₛ u σₛ'⌝ ∗
          stateInterp Pₜ σₜ' Pₛ σₛ' (T.set π (Λ.fill K u)) ∗ t ⪯{π} u [{ Φ }]) -∗
      eₜ ⪯{π} eₛ [{ Φ }] := by
  iintro Hsim
  iapply (simExpr_unfold ..).mpr
  iintro %Pₜ %σₜ %Pₛ %σₛ %T %K ⟨Hstate, %h⟩
  imod Hsim $$ %Pₜ %Pₛ %σₜ %σₛ %T %K [Hstate] with ⟨Hred, Hsim⟩
  · iframe Hstate
    ipureintro
    exact h
  imodintro
  iright
  ileft
  iframe Hred
  iintro %t %efsₜ %σₜ' Hstep
  imod Hsim $$ Hstep with ⟨%u, %σₛ', %hefs, %hs, Hsi, Hsim⟩
  subst efsₜ
  rcases no_forks_inv_r _ _ _ _ _ hs with ⟨rfl, rfl⟩ | ⟨u', σₛ'', hnfs, hnf⟩
  · imodintro
    ileft
    rw [list_insert_id h.1]
    iframe
    ipureintro
    rfl
  · imodintro
    iright
    iexists u', u, σₛ'', σₛ', ([] : List Λ.expr)
    rw [List.append_nil]
    iframe Hsi Hsim
    isplitr
    · ipureintro
      exact hnfs
    isplitr
    · ipureintro
      exact hnf
    iapply bigSepL2_nil.mpr
    itrivial

/-! Source reduction. Focus on the source until returning to the simulation. -/

@[rocq_alias simuliris.simulation.slsls.source_red_rec]
def sourceRedRec (Ψ : Λ.expr → PROP) (π : ThreadId) (R : Λ.expr → PROP) (eₛ : Λ.expr) :=
  iprop(∀ Pₜ σₜ Pₛ σₛ T K,
    stateInterp Pₜ σₜ Pₛ σₛ T ∗ ⌜T[π]? = some (Λ.fill K eₛ) ∧ PoolSafe Pₛ T σₛ⌝ ==∗
    (∃ u σₛ', ⌜StepsNoFork Pₛ eₛ σₛ u σₛ'⌝ ∗
      stateInterp Pₜ σₜ Pₛ σₛ' (T.set π (Λ.fill K u)) ∗ R u) ∨
    (stateInterp Pₜ σₜ Pₛ σₛ T ∗ Ψ eₛ))

@[rocq_alias simuliris.simulation.slsls.source_red_rec_mono]
theorem sourceRedRec_mono (Ψ : Λ.expr → PROP) (π : ThreadId) (l₁ l₂ : Λ.expr → PROP) :
    ⊢ □ (∀ e, l₁ e -∗ l₂ e) -∗ ∀ e, sourceRedRec Ψ π l₁ e -∗ sourceRedRec Ψ π l₂ e := by
  iintro #Hmon %e Hl
  unfold sourceRedRec
  iintro %_ %_ %_ %_ %_ %_ Hstate
  imod Hl $$ Hstate with ⟨Hstep|Hstuck⟩
  · icases Hstep with ⟨%u, %σₛ', Hnf, Hsi, H⟩
    imodintro
    ileft
    iexists u, σₛ'
    iframe Hnf Hsi
    iapply Hmon $$ H
  · imodintro
    iright
    iexact Hstuck

@[rocq_alias simuliris.simulation.slsls.source_red_mon]
instance sourceRed_mon {PROP : Type _} [BI PROP] [BIUpdate PROP] [BIAffine PROP]
    {Λ : Language} [SimulirisGS PROP Λ]
    (π : ThreadId) (Ψ : Λ.expr → PROP) : BIMonoPred (sourceRedRec Ψ π) where
  mono_pred {l₁ l₂} _ _ := sourceRedRec_mono Ψ π l₁ l₂
  mono_pred_ne {l} _ := by
    constructor
    intro n e₁ e₂ h
    obtain rfl := discrete h
    exact .rfl

@[rocq_alias simuliris.simulation.slsls.source_red_def]
def sourceRedDef (Ψ : Λ.expr → PROP) (π : ThreadId) := bi_least_fixpoint (sourceRedRec Ψ π)

@[rocq_alias simuliris.simulation.slsls.source_red_def_unfold]
theorem sourceRedDef_unfold (Ψ : Λ.expr → PROP) (π eₛ) :
    sourceRedDef Ψ π eₛ ⊣⊢ sourceRedRec Ψ π (sourceRedDef Ψ π) eₛ :=
  (least_fixpoint_unfold (sourceRedRec Ψ π) (x := eₛ)).to_bi

@[rocq_alias simuliris.simulation.slsls.source_red_aux]
opaque sourceRedAux {PROP : Type _} [BI PROP] [BIUpdate PROP] [BIAffine PROP]
    {Λ : Language} [SimulirisGS PROP Λ] :
    Seal (fun (e : Λ.expr) π (Ψ : Λ.expr → PROP) => sourceRedDef Ψ π e) := ⟨_, rfl⟩

@[rocq_alias simuliris.simulation.slsls.source_red]
def sourceRed : Λ.expr → ThreadId → (Λ.expr → PROP) → PROP := sourceRedAux.unseal

@[rocq_alias simuliris.simulation.slsls.source_red_eq]
theorem sourceRed_eq :
    sourceRed (PROP := PROP) (Λ := Λ) = fun e π Ψ => sourceRedDef Ψ π e :=
  sourceRedAux.seal_eq

@[rocq_alias simuliris.simulation.slsls.source_red_strong_ind]
theorem sourceRed_strong_ind (Ψ Ψi : Λ.expr → PROP) (π : ThreadId)
    (hp : ∀ ⦃x y⦄, x = y → Ψi x = Ψi y) :
    ⊢ □ (∀ e, sourceRedRec Ψ π (fun e' => iprop(Ψi e' ∧ sourceRedDef Ψ π e')) e -∗ Ψi e)
      -∗ ∀ e, sourceRedDef Ψ π e -∗ Ψi e := by
  letI : NonExpansive Ψi := ⟨fun _ _ _ h => .of_eq (hp (discrete h))⟩
  exact least_fixpoint_ind (sourceRedRec Ψ π) Ψi

@[rocq_alias simuliris.simulation.slsls.source_red_ind]
theorem sourceRed_ind {PROP : Type _} [BI PROP] [BIUpdate PROP] [BIAffine PROP]
    {Λ : Language} [SimulirisGS PROP Λ]
    (Ψ Ψi : Λ.expr → PROP) (π : ThreadId)
    (hp : ∀ ⦃x y⦄, x = y → Ψi x = Ψi y) :
    ⊢ □ (∀ e, sourceRedRec Ψ π Ψi e -∗ Ψi e) -∗ ∀ e, sourceRedDef Ψ π e -∗ Ψi e := by
  letI : NonExpansive Ψi := ⟨fun _ _ _ h => .of_eq (hp (discrete h))⟩
  exact least_fixpoint_iter (sourceRedRec Ψ π) (Φ := Ψi)

@[rocq_alias simuliris.simulation.slsls.source_red_unfold]
theorem sourceRed_unfold (eₛ : Λ.expr) (π : ThreadId) (Ψ : Λ.expr → PROP) :
    sourceRed eₛ π Ψ ⊣⊢
      ∀ Pₜ σₜ Pₛ σₛ T K, stateInterp Pₜ σₜ Pₛ σₛ T ∗
        ⌜T[π]? = some (Λ.fill K eₛ) ∧ PoolSafe Pₛ T σₛ⌝ ==∗
        (∃ u σₛ', ⌜StepsNoFork Pₛ eₛ σₛ u σₛ'⌝ ∗
          stateInterp Pₜ σₜ Pₛ σₛ' (T.set π (Λ.fill K u)) ∗ sourceRed u π Ψ) ∨
        (stateInterp Pₜ σₜ Pₛ σₛ T ∗ Ψ eₛ) := by
  rw [sourceRed_eq]
  exact sourceRedDef_unfold Ψ π eₛ

@[rocq_alias simuliris.simulation.slsls.source_red_elim]
theorem sourceRed_elim (Ψ : Λ.expr → PROP) (π : ThreadId) (eₛ : Λ.expr) :
    ⊢ sourceRed eₛ π Ψ -∗ ∀ Pₜ σₜ Pₛ σₛ T K,
      stateInterp Pₜ σₜ Pₛ σₛ T ∗ ⌜T[π]? = some (Λ.fill K eₛ) ∧ PoolSafe Pₛ T σₛ⌝ ==∗
      ∃ u σₛ', ⌜StepsNoFork Pₛ eₛ σₛ u σₛ'⌝ ∗ Ψ u ∗
        stateInterp Pₜ σₜ Pₛ σₛ' (T.set π (Λ.fill K u)) := by
  iintro H
  rw [sourceRed_eq]
  let F := fun e : Λ.expr => iprop(∀ Pₜ σₜ Pₛ σₛ T K,
    stateInterp Pₜ σₜ Pₛ σₛ T ∗ ⌜T[π]? = some (Λ.fill K e) ∧ PoolSafe Pₛ T σₛ⌝ ==∗
    ∃ u σₛ', ⌜StepsNoFork Pₛ e σₛ u σₛ'⌝ ∗ Ψ u ∗
      stateInterp Pₜ σₜ Pₛ σₛ' (T.set π (Λ.fill K u)))
  iapply sourceRed_ind Ψ F π (fun _ _ he => congrArg F he) $$ [] H
  clear eₛ
  iintro !> %e HI
  unfold sourceRedRec F
  iintro %Pₜ %σₜ %Pₛ %σₛ %T %K ⟨Hsi, %h⟩
  obtain ⟨hT, hsafe⟩ := h
  imod HI $$ %Pₜ %σₜ %Pₛ %σₛ %T %K [Hsi] with ⟨Hstep|⟨Hstate, Hp⟩⟩
  · iframe Hsi
    ipureintro
    exact ⟨hT, hsafe⟩
  · icases Hstep with ⟨%u, %σₛ', %he, Hstate, HI⟩
    imod HI $$ %Pₜ %σₜ %Pₛ %σₛ' %(T.set π (Λ.fill K u)) %K [Hstate] with
      ⟨%u', %σₛ'', %he', Hp, Hstate⟩
    · iframe Hstate
      ipureintro
      exact ⟨List.getElem?_set_self (List.getElem?_eq_some_iff.mp hT).choose,
        pool_safe_no_forks _ _ _ _ _ _ _ hsafe hT (fill_no_forks _ _ _ _ _ _ he)⟩
    imodintro
    rw [List.set_set]
    iexists u', σₛ''
    iframe
    ipureintro
    exact no_forks_trans _ _ _ _ _ _ _ he he'
  · imodintro
    iexists e, σₛ
    rw [list_insert_id hT]
    iframe
    ipureintro
    exact .refl _ _

@[rocq_alias simuliris.simulation.slsls.source_red_base]
theorem sourceRed_base (Ψ : Λ.expr → PROP) (eₛ : Λ.expr) (π : ThreadId) :
    (|==> Ψ eₛ) ⊢ sourceRed eₛ π Ψ := by
  iintro H
  iapply (sourceRed_unfold ..).mpr
  iintro %_ %_ %_ %_ %_ %_ ⟨Hs, %_⟩
  imod H
  imodintro
  iright
  iframe

@[rocq_alias simuliris.simulation.slsls.source_red_step]
theorem sourceRed_step (Ψ : Λ.expr → PROP) (eₛ : Λ.expr) (π : ThreadId) :
    ⊢ (∀ Pₜ σₜ Pₛ σₛ T K,
        stateInterp Pₜ σₜ Pₛ σₛ T ∗ ⌜T[π]? = some (Λ.fill K eₛ) ∧ PoolSafe Pₛ T σₛ⌝ ==∗
        ∃ u σₛ', ⌜StepsNoFork Pₛ eₛ σₛ u σₛ'⌝ ∗
          stateInterp Pₜ σₜ Pₛ σₛ' (T.set π (Λ.fill K u)) ∗ sourceRed u π Ψ) -∗
      sourceRed eₛ π Ψ := by
  iintro H
  iapply (sourceRed_unfold ..).mpr
  iintro %_ %_ %_ %_ %_ %_ Hstate
  imod H $$ Hstate with H
  imodintro
  ileft
  iexact H

@[rocq_alias simuliris.simulation.slsls.source_red_sim_expr]
theorem sourceRed_simExpr (eₛ eₜ : Λ.expr) (Φ : ExprRel PROP Λ) (π) :
    sourceRed eₛ π (fun u => iprop(eₜ ⪯{π} u [{ Φ }])) ⊢ eₜ ⪯{π} eₛ [{ Φ }] := by
  iintro H
  ihave Hsource := sourceRed_elim $$ H
  iapply sim_step_source
  iintro %_ %_ %_ %_ %_ %_ Hstate
  imod Hsource $$ Hstate with ⟨%u, %σₛ', Hnf, Hsim, Hsi⟩
  imodintro
  iexists u, σₛ'
  iframe

@[rocq_alias simuliris.simulation.slsls.source_red_update_si]
theorem sourceRed_updateSI (eₛ : Λ.expr) (Φ : Λ.expr → PROP) (π) :
    updateSI (Λ := Λ) (sourceRed eₛ π Φ) ⊢ sourceRed eₛ π Φ := by
  iintro Hupd
  iapply sourceRed_step
  iintro %_ %_ %_ %σₛ %_ %_ ⟨Hs, %h⟩
  unfold updateSI
  imod Hupd $$ Hs with ⟨Hs, H⟩
  imodintro
  iexists eₛ, σₛ
  rw [list_insert_id h.1]
  iframe
  ipureintro
  exact .refl _ _

@[rocq_alias simuliris.simulation.slsls.source_red_pool_reach_stuck]
theorem sourceRed_pool_reach_stuck (eₛ : Λ.expr) (π : ThreadId) (Ψ : Λ.expr → PROP) :
    ⊢ (∀ (Pₜ : Prog Λ) σₜ Pₛ σₛ T K, stateInterp Pₜ σₜ Pₛ σₛ T -∗
      ⌜T[π]? = some (Λ.fill K eₛ)⌝ ==∗ ⌜PoolReachStuck Pₛ T σₛ⌝) -∗ sourceRed eₛ π Ψ := by
  iintro Hstuck
  iapply (sourceRed_unfold ..).mpr
  iintro %_ %_ %_ %_ %_ %_ ⟨Hstate, %h⟩
  imod Hstuck $$ Hstate %h.1 with %hstuck
  exact (pool_reach_stuck_not_safe _ _ _ hstuck h.2).elim

@[rocq_alias simuliris.simulation.slsls.source_red_reach_stuck]
theorem sourceRed_reach_stuck (eₛ : Λ.expr) (π : ThreadId) (Ψ : Λ.expr → PROP) :
    ⊢ (∀ Pₜ σₜ Pₛ σₛ T, stateInterp Pₜ σₜ Pₛ σₛ T ==∗ ⌜ReachStuck Pₛ eₛ σₛ⌝) -∗
      sourceRed eₛ π Ψ := by
  iintro Hstuck
  iapply sourceRed_pool_reach_stuck
  iintro %_ %_ %_ %_ %_ %K Hstate %hT
  imod Hstuck $$ Hstate with %hstuck
  imodintro
  ipureintro
  exact pool_reach_stuck_reach_stuck _ _ _ _ _ (fill_reach_stuck _ _ _ K hstuck) hT

@[rocq_alias simuliris.simulation.slsls.source_red_stuck]
theorem sourceRed_stuck (eₛ : Λ.expr) (π : ThreadId) (Ψ : Λ.expr → PROP) :
    (∀ Pₜ σₜ Pₛ σₛ T, stateInterp Pₜ σₜ Pₛ σₛ T ==∗ ⌜Stuck Pₛ eₛ σₛ⌝) ⊢ sourceRed eₛ π Ψ := by
  iintro Hstuck
  iapply sourceRed_reach_stuck
  iintro %_ %_ %_ %σₛ %_ Hstate
  imod Hstuck $$ Hstate with %hstuck
  imodintro
  ipureintro
  exact ⟨[eₛ], σₛ, [], .refl _ _, eₛ, 0, rfl, hstuck⟩

@[rocq_alias simuliris.simulation.slsls.source_red_bind]
theorem sourceRed_bind (eₛ : Λ.expr) (Kₛ : Λ.ectx) (π : ThreadId) (Ψ : Λ.expr → PROP) :
    sourceRed eₛ π (fun u => sourceRed (Λ.fill Kₛ u) π Ψ) ⊢ sourceRed (Λ.fill Kₛ eₛ) π Ψ := by
  iintro He
  let F := fun e : Λ.expr => sourceRed (Λ.fill Kₛ e) π Ψ
  iapply sourceRed_ind F F π (fun _ _ he => congrArg F he) $$ [] [He]
  · clear eₛ
    iintro !> %e HI
    unfold F
    rw [sourceRed_eq]
    iapply (sourceRedDef_unfold ..).mpr
    unfold sourceRedRec
    iintro %Pₜ %σₜ %Pₛ %σₛ %T %K ⟨Hs, %h⟩
    imod HI $$ %Pₜ %σₜ %Pₛ %σₛ %T %(Λ.compEctx K Kₛ) [Hs] with ⟨Hstep|⟨Hs, Hr⟩⟩
    · iframe Hs
      ipureintro
      rw [← fill_comp]
      exact h
    · imodintro
      icases Hstep with ⟨%u, %σₛ', %hnf, Hs, Hr⟩
      ileft
      iexists Λ.fill Kₛ u, σₛ'
      rw [fill_comp]
      iframe
      ipureintro
      exact fill_no_forks _ _ _ _ _ _ hnf
    · ihave H := (sourceRedDef_unfold ..).mp $$ Hr
      unfold sourceRedRec
      iapply H
      iframe Hs
      ipureintro
      exact h
  · unfold F
    rw [sourceRed_eq]
    iexact He

@[rocq_alias simuliris.simulation.slsls.source_red_mono]
theorem sourceRed_mono (Φ Ψ : Λ.expr → PROP) :
    (∀ u, Φ u -∗ Ψ u) ⊢ ∀ u π, sourceRed u π Φ -∗ sourceRed u π Ψ := by
  iintro Hw %u %π Ht
  let F := fun e : Λ.expr => iprop((∀ u', Φ u' -∗ Ψ u') -∗ sourceRed e π Ψ)
  iapply sourceRed_ind Φ F π (fun _ _ he => congrArg F he) $$ [] [Ht] Hw
  · clear u
    iintro !> %e HI
    unfold sourceRedRec F
    iintro Hw
    iapply (sourceRed_unfold ..).mpr
    iintro %_ %_ %_ %_ %_ %_ Hstate
    imod HI $$ Hstate with ⟨Hs|⟨Hsi, Hphi⟩⟩
    · imodintro
      icases Hs with ⟨%u', %σₛ', Hnf, Hsi, HI⟩
      ileft
      iexists u', σₛ'
      iframe Hnf Hsi
      iapply HI $$ Hw
    · imodintro
      iright
      iframe Hsi
      iapply Hw $$ Hphi
  · rw [sourceRed_eq]
    iexact Ht

@[rocq_alias simuliris.simulation.slsls.source_red_wand]
theorem sourceRed_wand (Φ Ψ : Λ.expr → PROP) (π : ThreadId) (eₛ : Λ.expr) :
    ⊢ sourceRed eₛ π Φ -∗ (∀ u, Φ u -∗ Ψ u) -∗ sourceRed eₛ π Ψ := by
  iintro Ht Hw
  iapply sourceRed_mono $$ Hw Ht

/-! Target reduction. Each step is universally quantified and cannot fork. -/

@[rocq_alias simuliris.simulation.slsls.target_red_rec]
def targetRedRec (Ψ R : Λ.expr → PROP) (eₜ : Λ.expr) :=
  iprop(∀ Pₜ σₜ Pₛ σₛ T, stateInterp Pₜ σₜ Pₛ σₛ T ==∗
    (⌜Reducible Pₜ eₜ σₜ⌝ ∗ ∀ t σₜ' efsₜ, ⌜PrimStep Pₜ eₜ σₜ t σₜ' efsₜ⌝ ==∗
      ⌜efsₜ = []⌝ ∗ stateInterp Pₜ σₜ' Pₛ σₛ T ∗ R t) ∨
    (stateInterp Pₜ σₜ Pₛ σₛ T ∗ Ψ eₜ))

@[rocq_alias simuliris.simulation.slsls.target_red_mon]
theorem targetRed_mon (Ψ l₁ l₂ : Λ.expr → PROP) :
    ⊢ □ (∀ e, l₁ e -∗ l₂ e) -∗ ∀ e, targetRedRec Ψ l₁ e -∗ targetRedRec Ψ l₂ e := by
  iintro #Hmon %e Hl
  unfold targetRedRec
  iintro %_ %_ %_ %_ %_ Hstate
  imod Hl $$ Hstate with ⟨⟨Hred, Hstep⟩|Hstuck⟩
  · imodintro
    ileft
    iframe Hred
    iintro %_ %_ %_ Hprim
    imod Hstep $$ Hprim with ⟨Hnf, Hsi, H⟩
    imodintro
    iframe Hnf Hsi
    iapply Hmon $$ H
  · imodintro
    iright
    iexact Hstuck

@[rocq_alias simuliris.simulation.slsls.target_red_rec_mono]
instance targetRedRec_mono {PROP : Type _} [BI PROP] [BIUpdate PROP] [BIAffine PROP]
    {Λ : Language} [SimulirisGS PROP Λ]
    (Ψ : Λ.expr → PROP) : BIMonoPred (targetRedRec Ψ) where
  mono_pred {l₁ l₂} _ _ := targetRed_mon Ψ l₁ l₂
  mono_pred_ne {l} _ := by
    constructor
    intro n e₁ e₂ h
    obtain rfl := discrete h
    exact .rfl

@[rocq_alias simuliris.simulation.slsls.target_red_def]
def targetRedDef (Ψ : Λ.expr → PROP) := bi_least_fixpoint (targetRedRec Ψ)

@[rocq_alias simuliris.simulation.slsls.target_red_def_unfold]
theorem targetRedDef_unfold (Ψ : Λ.expr → PROP) (eₜ) :
    targetRedDef Ψ eₜ ⊣⊢ targetRedRec Ψ (targetRedDef Ψ) eₜ :=
  (least_fixpoint_unfold (targetRedRec Ψ) (x := eₜ)).to_bi

@[rocq_alias simuliris.simulation.slsls.target_red_aux]
opaque targetRedAux {PROP : Type _} [BI PROP] [BIUpdate PROP] [BIAffine PROP]
    {Λ : Language} [SimulirisGS PROP Λ] :
    Seal (fun (e : Λ.expr) (Ψ : Λ.expr → PROP) => targetRedDef Ψ e) := ⟨_, rfl⟩

@[rocq_alias simuliris.simulation.slsls.target_red]
def targetRed : Λ.expr → (Λ.expr → PROP) → PROP := targetRedAux.unseal

@[rocq_alias simuliris.simulation.slsls.target_red_eq]
theorem targetRed_eq :
    targetRed (PROP := PROP) (Λ := Λ) = fun e Ψ => targetRedDef Ψ e :=
  targetRedAux.seal_eq

@[rocq_alias simuliris.simulation.slsls.target_red_strong_ind]
theorem targetRed_strong_ind (Ψ Ψi : Λ.expr → PROP)
    (hp : ∀ ⦃x y⦄, x = y → Ψi x = Ψi y) :
    ⊢ □ (∀ e, targetRedRec Ψ (fun e' => iprop(Ψi e' ∧ targetRedDef Ψ e')) e -∗ Ψi e)
      -∗ ∀ e, targetRedDef Ψ e -∗ Ψi e := by
  letI : NonExpansive Ψi := ⟨fun _ _ _ h => .of_eq (hp (discrete h))⟩
  exact least_fixpoint_ind (targetRedRec Ψ) Ψi

@[rocq_alias simuliris.simulation.slsls.target_red_unfold]
theorem targetRed_unfold (eₜ : Λ.expr) (Ψ : Λ.expr → PROP) :
    targetRed eₜ Ψ ⊣⊢
      ∀ Pₜ σₜ Pₛ σₛ T, stateInterp Pₜ σₜ Pₛ σₛ T ==∗
        (⌜Reducible Pₜ eₜ σₜ⌝ ∗ ∀ t σₜ' efsₜ, ⌜PrimStep Pₜ eₜ σₜ t σₜ' efsₜ⌝ ==∗
          ⌜efsₜ = []⌝ ∗ stateInterp Pₜ σₜ' Pₛ σₛ T ∗ targetRed t Ψ) ∨
        (stateInterp Pₜ σₜ Pₛ σₛ T ∗ Ψ eₜ) := by
  rw [targetRed_eq]
  exact targetRedDef_unfold Ψ eₜ

@[rocq_alias simuliris.simulation.slsls.target_red_ind]
theorem targetRed_ind {PROP : Type _} [BI PROP] [BIUpdate PROP] [BIAffine PROP]
    {Λ : Language} [SimulirisGS PROP Λ]
    (Ψ Ψi : Λ.expr → PROP) (hp : ∀ ⦃x y⦄, x = y → Ψi x = Ψi y) :
    ⊢ □ (∀ e, targetRedRec Ψ Ψi e -∗ Ψi e) -∗ ∀ e, targetRedDef Ψ e -∗ Ψi e := by
  letI : NonExpansive Ψi := ⟨fun _ _ _ h => .of_eq (hp (discrete h))⟩
  exact least_fixpoint_iter (targetRedRec Ψ) (Φ := Ψi)

@[rocq_alias simuliris.simulation.slsls.target_red_base]
theorem targetRed_base (Ψ : Λ.expr → PROP) (eₜ : Λ.expr) :
    (|==> Ψ eₜ) ⊢ targetRed eₜ Ψ := by
  iintro H
  iapply (targetRed_unfold ..).mpr
  iintro %_ %_ %_ %_ %_ Hs
  imod H
  imodintro
  iright
  iframe

@[rocq_alias simuliris.simulation.slsls.target_red_step]
theorem targetRed_step (Ψ : Λ.expr → PROP) (eₜ : Λ.expr) :
    ⊢ (∀ Pₜ σₜ Pₛ σₛ T, stateInterp Pₜ σₜ Pₛ σₛ T ==∗
        ⌜Reducible Pₜ eₜ σₜ⌝ ∗ ∀ t σₜ' efsₜ, ⌜PrimStep Pₜ eₜ σₜ t σₜ' efsₜ⌝ ==∗
        ⌜efsₜ = []⌝ ∗ stateInterp Pₜ σₜ' Pₛ σₛ T ∗ targetRed t Ψ) -∗
      targetRed eₜ Ψ := by
  iintro H
  iapply (targetRed_unfold ..).mpr
  iintro %_ %_ %_ %_ %_ Hstate
  imod H $$ Hstate with H
  imodintro
  ileft
  iexact H

@[rocq_alias simuliris.simulation.slsls.target_red_sim_expr]
theorem targetRed_simExpr (eₛ eₜ : Λ.expr) (Φ : ExprRel PROP Λ) (π) :
    targetRed eₜ (fun t => iprop(t ⪯{π} eₛ [{ Φ }])) ⊢ eₜ ⪯{π} eₛ [{ Φ }] := by
  iintro H
  rw [targetRed_eq]
  let F := fun t : Λ.expr => iprop(t ⪯{π} eₛ [{ Φ }])
  iapply targetRed_ind F F (fun _ _ he => congrArg F he) $$ [] H
  clear eₜ
  iintro !> %e HI
  unfold targetRedRec F
  iapply (simExpr_unfold ..).mpr
  iintro %_ %_ %_ %_ %_ %_ ⟨Hstate, Hsafe⟩
  imod HI $$ Hstate with ⟨⟨Hred, Hstep⟩|⟨Hstate, Hsim⟩⟩
  · imodintro
    iright
    ileft
    iframe Hred
    iintro %_ %_ %_ Hprim
    imod Hstep $$ Hprim with Hstep
    imodintro
    ileft
    iexact Hstep
  · ihave H := (simExpr_unfold ..).mp $$ Hsim
    iapply H
    iframe

@[rocq_alias simuliris.simulation.slsls.target_red_bind]
theorem targetRed_bind (eₜ : Λ.expr) (Kₜ : Λ.ectx) (Ψ : Λ.expr → PROP) :
    targetRed eₜ (fun t => targetRed (Λ.fill Kₜ t) Ψ) ⊢ targetRed (Λ.fill Kₜ eₜ) Ψ := by
  iintro He
  let F := fun t : Λ.expr => targetRed (Λ.fill Kₜ t) Ψ
  iapply targetRed_ind F F (fun _ _ he => congrArg F he) $$ [] [He]
  · clear eₜ
    iintro !> %e HI
    unfold F
    rw [targetRed_eq]
    iapply (targetRedDef_unfold ..).mpr
    unfold targetRedRec
    iintro %_ %_ %_ %_ %_ Hstate
    imod HI $$ Hstate with ⟨⟨%hred, Hstep⟩|⟨Hstate, Hr⟩⟩
    · imodintro
      ileft
      isplitr
      · ipureintro
        exact fill_reducible _ _ _ _ hred
      iintro %t %σₜ' %efsₜ %hprim
      obtain ⟨t', rfl, hstep⟩ := fill_reducible_prim_step _ _ _ _ _ _ _ hred hprim
      iapply Hstep $$ %t' %σₜ' %efsₜ %hstep
    · ihave H := (targetRedDef_unfold ..).mp $$ Hr
      unfold targetRedRec
      iapply H $$ Hstate
  · unfold F
    rw [targetRed_eq]
    iexact He

@[rocq_alias simuliris.simulation.slsls.target_red_mono]
theorem targetRed_mono (Φ Ψ : Λ.expr → PROP) :
    (∀ t, Φ t -∗ Ψ t) ⊢ ∀ t, targetRed t Φ -∗ targetRed t Ψ := by
  iintro Hw %t Ht
  let F := fun e : Λ.expr => iprop((∀ t', Φ t' -∗ Ψ t') -∗ targetRed e Ψ)
  iapply targetRed_ind Φ F (fun _ _ he => congrArg F he) $$ [] [Ht] Hw
  · clear t
    iintro !> %e HI
    unfold targetRedRec F
    iintro Hw
    iapply (targetRed_unfold ..).mpr
    iintro %_ %_ %_ %_ %_ Hstate
    imod HI $$ Hstate with ⟨⟨Hred, HI⟩|⟨Hsi, Hphi⟩⟩
    · imodintro
      ileft
      iframe Hred
      iintro %_ %_ %_ Hprim
      imod HI $$ Hprim with ⟨Hnf, Hsi, HI⟩
      imodintro
      iframe Hnf Hsi
      iapply HI $$ Hw
    · imodintro
      iright
      iframe Hsi
      iapply Hw $$ Hphi
  · rw [targetRed_eq]
    iexact Ht

@[rocq_alias simuliris.simulation.slsls.target_red_wand]
theorem targetRed_wand (Φ Ψ : Λ.expr → PROP) (eₜ : Λ.expr) :
    ⊢ targetRed eₜ Φ -∗ (∀ t, Φ t -∗ Ψ t) -∗ targetRed eₜ Ψ := by
  iintro Ht Hw
  iapply targetRed_mono $$ Hw Ht

end FixLang

attribute [instance] simStutter simExprStutter

end Simuliris
