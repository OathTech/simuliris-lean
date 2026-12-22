/-
Copyright (c) Iris developers and Simuliris developers
Released under the BSD 3-Clause license as described in LICENSE.
Port of simuliris/theories/simulation/closed_sim.v at 669e5f6.
-/
module

public import Iris.BI.Lib.Fixpoint
public import Iris.ProofMode
public import Simuliris.Simulation.Language
public import Simuliris.Simulation.Simulation
public import Simuliris.Simulation.Slsls
public import Simuliris.Simulation.GenLogRel

/-! Closed simulation. Calls must now be justified by actual program steps. -/

@[expose] public section

namespace Simuliris
open Iris Iris.BI Iris.OFE BigSepL2 Stdpp
local stepindex Nat

section FixLang
variable {PROP : Type _} [BI PROP] [upd : BIUpdate PROP] [aff : BIAffine PROP]
variable [pf : BIPersistentlyForall PROP] {Λ : Language} [s : SimulirisGS PROP Λ]
local bi PROP

@[rocq_alias simuliris.simulation.closed_sim.expr_rel_func_ne]
local instance closedExprRelFunc_ne {PROP : Type _} [BI PROP] [BIUpdate PROP] [BIAffine PROP] [BIPersistentlyForall PROP]
    {Λ : Language} [SimulirisGS PROP Λ] (F : SimFunc PROP Λ) [h : NonExpansive F] : NonExpansive₄ F where
  ne n Φ Ψ hΦ π π' hπ eₜ eₜ' ht eₛ eₛ' hs := by
    obtain rfl := (Discrete.discrete_iff n).mpr hπ
    obtain rfl := (Discrete.discrete_iff n).mpr ht
    obtain rfl := (Discrete.discrete_iff n).mpr hs
    exact h.ne hΦ π eₜ eₛ

section SimDef

/-- The closed relation has only base and step cases. Target steps with a stationary
source use the least fixpoint, and matched steps use the greatest. -/
@[rocq_alias simuliris.simulation.closed_sim.csim_expr_inner]
def csimExprInner (greatestRec leastRec : SimFunc PROP Λ) : SimFunc PROP Λ :=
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
          greatestRec (liftPost (extRel (Tₛ.length + i))) (Tₛ.length + i) t s)))))

@[rocq_alias simuliris.simulation.closed_sim.csim_expr_inner_mono]
theorem csimExprInner_mono {PROP : Type _} [BI PROP] [BIUpdate PROP] [BIAffine PROP] [BIPersistentlyForall PROP]
    {Λ : Language} [SimulirisGS PROP Λ]
    (l₁ l₂ g₁ g₂ : SimFunc PROP Λ) :
    ⊢ □ (∀ Φ π eₜ eₛ, l₁ Φ π eₜ eₛ -∗ l₂ Φ π eₜ eₛ)
      → □ (∀ Φ π eₜ eₛ, g₁ Φ π eₜ eₛ -∗ g₂ Φ π eₜ eₛ)
      → ∀ Φ π eₜ eₛ, csimExprInner g₁ l₁ Φ π eₜ eₛ -∗ csimExprInner g₂ l₂ Φ π eₜ eₛ := by
  iintro #Hleast #Hgreatest %Φ %π %eₜ %eₛ Hsim
  unfold csimExprInner
  iintro %Pₜ %σₜ %Pₛ %σₛ %Tₛ %Kₛ Ha
  imod Hsim $$ Ha with ⟨Hval|Hstep⟩
  · imodintro
    ileft
    iexact Hval
  · imodintro
    iright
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

/-- Change both recursive occurrences and the postcondition. -/
@[rocq_alias simuliris.simulation.closed_sim.csim_expr_inner_strong_mono]
theorem csimExprInner_strong_mono {PROP : Type _} [BI PROP] [BIUpdate PROP] [BIAffine PROP] [BIPersistentlyForall PROP]
    {Λ : Language} [SimulirisGS PROP Λ]
    (l₁ l₂ g₁ g₂ : SimFunc PROP Λ) :
    ⊢ □ (∀ Φ π Ψ, (∀ eₜ eₛ, Φ eₜ eₛ -∗ Ψ eₜ eₛ) -∗
        ∀ eₜ eₛ, l₁ Φ π eₜ eₛ -∗ l₂ Ψ π eₜ eₛ)
      → □ (∀ Φ π Ψ, (∀ eₜ eₛ, Φ eₜ eₛ -∗ Ψ eₜ eₛ) -∗
        ∀ eₜ eₛ, g₁ Φ π eₜ eₛ -∗ g₂ Ψ π eₜ eₛ)
      → ∀ Φ π Ψ, (∀ eₜ eₛ, Φ eₜ eₛ -∗ Ψ eₜ eₛ) -∗
        ∀ eₜ eₛ, csimExprInner g₁ l₁ Φ π eₜ eₛ -∗ csimExprInner g₂ l₂ Ψ π eₜ eₛ := by
  iintro #Hleast #Hgreatest %Φ %π %Ψ HΦΨ %eₜ %eₛ Hsim
  unfold csimExprInner
  iintro %Pₜ %σₜ %Pₛ %σₛ %Tₛ %Kₛ Ha
  imod Hsim $$ Ha with ⟨Hval|Hstep⟩
  · imodintro
    ileft
    icases Hval with ⟨%eₛ', %σₛ', Hnf, Hsi, HΦ⟩
    iexists eₛ', σₛ'
    iframe Hnf Hsi
    iapply HΦΨ $$ HΦ
  · imodintro
    iright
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

omit aff pf in
/-- The congruence steps common to `csim_expr_inner_ne` and the outer
least-fixpoint distance proof. The forked threads have their own posts. -/
private theorem csimExprInner_dist {n : Nat} {g₁ g₂ l₁ l₂ : SimFunc PROP Λ}
    {Φ Ψ : ExprRel PROP Λ} {π : ThreadId} {eₜ eₛ : Λ.expr}
    (hg : g₁ Φ π ≡{n}≡ g₂ Ψ π) (hl : l₁ Φ π ≡{n}≡ l₂ Ψ π)
    (hΦ : Φ ≡{n}≡ Ψ)
    (hf : ∀ i, g₁ (liftPost (extRel i)) i ≡{n}≡ g₂ (liftPost (extRel i)) i) :
    csimExprInner g₁ l₁ Φ π eₜ eₛ ≡{n}≡ csimExprInner g₂ l₂ Ψ π eₜ eₛ := by
  unfold csimExprInner
  iterate 6 refine forall_ne fun _ => ?_
  refine wand_ne.ne .rfl (bupd_ne.ne (or_ne.ne ?_ ?_))
  · iterate 2 refine exists_ne fun _ => ?_
    exact sep_ne.ne .rfl (sep_ne.ne .rfl (hΦ _ _))
  · refine sep_ne.ne .rfl ?_
    iterate 3 refine forall_ne fun _ => ?_
    refine wand_ne.ne .rfl (bupd_ne.ne (or_ne.ne ?_ ?_))
    · exact sep_ne.ne .rfl (sep_ne.ne .rfl (hl _ _))
    · iterate 5 refine exists_ne fun _ => ?_
      iterate 3 refine sep_ne.ne .rfl ?_
      exact sep_ne.ne (hg _ _) (bigSepL2_dist fun _ _ => hf _ _ _)

@[rocq_alias simuliris.simulation.closed_sim.csim_expr_inner_ne]
theorem csimExprInner_ne {PROP : Type _} [BI PROP] [BIUpdate PROP] [BIAffine PROP] [BIPersistentlyForall PROP]
    {Λ : Language} [SimulirisGS PROP Λ] (n : Nat) {g₁ g₂ : SimFunc PROP Λ}
    (hg : ∀ ⦃Φ Ψ⦄, Φ ≡{n}≡ Ψ → ∀ ⦃π π'⦄, π ≡{n}≡ π' → g₁ Φ π ≡{n}≡ g₂ Ψ π')
    {l₁ l₂ : SimFunc PROP Λ}
    (hl : ∀ ⦃Φ Ψ⦄, Φ ≡{n}≡ Ψ → ∀ ⦃π π'⦄, π ≡{n}≡ π' → l₁ Φ π ≡{n}≡ l₂ Ψ π')
    {Φ Ψ : ExprRel PROP Λ} (hΦ : Φ ≡{n}≡ Ψ)
    {π π' : ThreadId} (hπ : π ≡{n}≡ π') {eₜ eₜ' : Λ.expr} (ht : eₜ ≡{n}≡ eₜ')
    {eₛ eₛ' : Λ.expr} (hs : eₛ ≡{n}≡ eₛ') :
    csimExprInner g₁ l₁ Φ π eₜ eₛ ≡{n}≡ csimExprInner g₂ l₂ Ψ π' eₜ' eₛ' := by
  obtain rfl := (Discrete.discrete_iff n).mpr hπ
  obtain rfl := (Discrete.discrete_iff n).mpr ht
  obtain rfl := (Discrete.discrete_iff n).mpr hs
  exact csimExprInner_dist (hg hΦ .rfl) (hl hΦ .rfl) hΦ (fun _ => hg .rfl .rfl)

@[rocq_alias simuliris.simulation.closed_sim.csim_expr_inner_proper]
theorem csimExprInner_proper {PROP : Type _} [BI PROP] [BIUpdate PROP] [BIAffine PROP] [BIPersistentlyForall PROP]
    {Λ : Language} [SimulirisGS PROP Λ]
    {g₁ g₂ : SimFunc PROP Λ}
    (hg : ∀ ⦃Φ Ψ⦄, Φ = Ψ → ∀ ⦃π π'⦄, π = π' → g₁ Φ π = g₂ Ψ π')
    {l₁ l₂ : SimFunc PROP Λ}
    (hl : ∀ ⦃Φ Ψ⦄, Φ = Ψ → ∀ ⦃π π'⦄, π = π' → l₁ Φ π = l₂ Ψ π')
    {Φ Ψ : ExprRel PROP Λ} (hΦ : Φ = Ψ) {π π' : ThreadId} (hπ : π = π')
    {eₜ eₜ' : Λ.expr} (ht : eₜ = eₜ') {eₛ eₛ' : Λ.expr} (hs : eₛ = eₛ') :
    csimExprInner g₁ l₁ Φ π eₜ eₛ = csimExprInner g₂ l₂ Ψ π' eₜ' eₛ' := by
  have : g₁ = g₂ := funext fun _ => funext fun _ => hg rfl rfl
  have : l₁ = l₂ := funext fun _ => funext fun _ => hl rfl rfl
  subst_vars
  rfl

@[rocq_alias simuliris.simulation.closed_sim.closed_least_def_body_mono]
local instance closedLeastDefBody_mono {PROP : Type _} [BI PROP] [BIUpdate PROP] [BIAffine PROP] [BIPersistentlyForall PROP]
    {Λ : Language} [SimulirisGS PROP Λ]
    (greatestRec : SimFunc PROP Λ) [hg : NonExpansive greatestRec] :
    BIMonoPred (fun leastRec : SimArg PROP Λ → PROP =>
      uncurry4 (csimExprInner greatestRec (curry4 leastRec))) where
  mono_pred {L₁ L₂} _ _ := by
    iintro #H %x
    obtain ⟨⟨⟨Φ, π⟩, eₜ⟩, eₛ⟩ := x
    simp only [uncurry4]
    iapply csimExprInner_mono $$ [] []
    · iintro !> %G %π %eₜ %eₛ
      unfold curry4
      iapply H
    · iintro !> %G %π %eₜ %eₛ H'
      iexact H'
  mono_pred_ne {l} hne := by
    constructor
    rintro n ⟨⟨⟨Φ, π⟩, eₜ⟩, eₛ⟩ ⟨⟨⟨Ψ, π'⟩, eₜ'⟩, eₛ'⟩ ⟨⟨⟨hΦ, hπ⟩, ht⟩, hs⟩
    apply csimExprInner_ne n _ _ hΦ hπ ht hs
    · intro Φ Ψ h π π' he
      obtain rfl := discrete he
      exact hg.ne h π
    · intro Φ Ψ h π π' he t u
      exact hne.ne ⟨⟨⟨h, he⟩, .rfl⟩, .rfl⟩

@[rocq_alias simuliris.simulation.closed_sim.closed_least_def]
def closedLeastDef (greatestRec : SimFunc PROP Λ) : SimFunc PROP Λ :=
  curry4 (bi_least_fixpoint (fun leastRec : SimArg PROP Λ → PROP =>
    uncurry4 (csimExprInner greatestRec (curry4 leastRec))))

@[rocq_alias simuliris.simulation.closed_sim.closed_least_def_ne]
instance closedLeastDef_ne {PROP : Type _} [BI PROP] [BIUpdate PROP] [BIAffine PROP] [BIPersistentlyForall PROP]
    {Λ : Language} [SimulirisGS PROP Λ] :
    NonExpansive₂ (closedLeastDef (PROP := PROP) (Λ := Λ)) where
  ne n R R' hR Φ Ψ hΦ π eₜ eₛ := by
    unfold closedLeastDef curry4
    refine least_fixpoint_ne_outer ?_ ⟨⟨⟨hΦ, .rfl⟩, .rfl⟩, .rfl⟩
    rintro L ⟨⟨⟨Φ, π⟩, eₜ⟩, eₛ⟩
    exact csimExprInner_dist (hR Φ π) .rfl .rfl (fun i => hR _ i)

@[rocq_alias simuliris.simulation.closed_sim.closed_least_def_mono]
theorem closedLeastDef_mono {PROP : Type _} [BI PROP] [BIUpdate PROP] [BIAffine PROP] [BIPersistentlyForall PROP]
    {Λ : Language} [SimulirisGS PROP Λ]
    (R R' : SimFunc PROP Λ) (π Φ eₜ eₛ) (hne : NonExpansive R') :
    ⊢ <pers> (∀ Φ π eₜ eₛ, R Φ π eₜ eₛ -∗ R' Φ π eₜ eₛ) -∗
      closedLeastDef R Φ π eₜ eₛ -∗ closedLeastDef R' Φ π eₜ eₛ := by
  iintro #Hmon
  unfold closedLeastDef
  iintro Hleast
  iapply least_fixpoint_iter $$ [] Hleast
  iintro !> %x
  obtain ⟨⟨⟨Φ, π⟩, eₜ⟩, eₛ⟩ := x
  rw [least_fixpoint_unfold (fun L => uncurry4 (csimExprInner R' (curry4 L)))
    (x := (((Φ, π), eₜ), eₛ))]
  simp only [uncurry4]
  iapply csimExprInner_mono $$ [] []
  · iintro !> %_ %_ %_ %_ H
    iexact H
  · iintro !> %_ %_ %_ %_
    iapply Hmon

@[rocq_alias simuliris.simulation.closed_sim.closed_least_def_unfold]
theorem closedLeastDef_unfold {PROP : Type _} [BI PROP] [BIUpdate PROP] [BIAffine PROP] [BIPersistentlyForall PROP]
    {Λ : Language} [SimulirisGS PROP Λ]
    (G : SimFunc PROP Λ) (Φ π eₜ eₛ) (hne : NonExpansive G) :
    closedLeastDef G Φ π eₜ eₛ = csimExprInner G (closedLeastDef G) Φ π eₜ eₛ := by
  exact least_fixpoint_unfold (fun L => uncurry4 (csimExprInner G (curry4 L)))
    (x := (((Φ, π), eₜ), eₛ))

@[rocq_alias simuliris.simulation.closed_sim.closed_greatest_def_body_mono]
instance closedGreatestDefBody_mono {PROP : Type _} [BI PROP] [BIUpdate PROP] [BIAffine PROP] [BIPersistentlyForall PROP]
    {Λ : Language} [SimulirisGS PROP Λ] :
    BIMonoPred (fun greatestRec : SimArg PROP Λ → PROP =>
      uncurry4 (closedLeastDef (curry4 greatestRec))) where
  mono_pred {G₁ G₂} h₁ h₂ := by
    iintro #H %x
    obtain ⟨⟨⟨Φ, π⟩, eₜ⟩, eₛ⟩ := x
    unfold uncurry4
    have hc : NonExpansive (curry4 G₂) :=
      ⟨fun _ _ _ h π t u => h₂.ne ⟨⟨⟨h, .rfl⟩, .rfl⟩, .rfl⟩⟩
    iapply closedLeastDef_mono _ _ _ _ _ _ hc
    iintro !> %Φ' %π' %t %u HG
    iapply H $$ %(((Φ', π'), t), u) HG
  mono_pred_ne {G} hne := by
    constructor
    intro n x y hxy
    unfold closedLeastDef
    rw [uncurry4_curry4, uncurry4_curry4]
    refine (least_fixpoint_ne_of_ne _ ?_).ne hxy
    intro L hL
    constructor
    rintro m ⟨⟨⟨Φ, π⟩, t⟩, u⟩ ⟨⟨⟨Ψ, π'⟩, t'⟩, u'⟩ ⟨⟨⟨hΦ, hπ⟩, ht⟩, hu⟩
    apply csimExprInner_ne m _ _ hΦ hπ ht hu
    · intro _ _ h _ _ hi _ _
      exact hne.ne ⟨⟨⟨h, hi⟩, .rfl⟩, .rfl⟩
    · intro _ _ h _ _ hi _ _
      exact hL.ne ⟨⟨⟨h, hi⟩, .rfl⟩, .rfl⟩

@[rocq_alias simuliris.simulation.closed_sim.closed_greatest_def]
def closedGreatestDef : SimFunc PROP Λ :=
  curry4 (bi_greatest_fixpoint (fun greatestRec : SimArg PROP Λ → PROP =>
    uncurry4 (closedLeastDef (curry4 greatestRec))))

@[rocq_alias simuliris.simulation.closed_sim.closed_greatest_def_unfold]
theorem closedGreatestDef_unfold {PROP : Type _} [BI PROP] [BIUpdate PROP] [BIAffine PROP] [BIPersistentlyForall PROP]
    {Λ : Language} [SimulirisGS PROP Λ]
    (Φ : ExprRel PROP Λ) (π eₜ eₛ) :
    closedGreatestDef Φ π eₜ eₛ = closedLeastDef closedGreatestDef Φ π eₜ eₛ :=
  greatest_fixpoint_unfold (fun G => uncurry4 (closedLeastDef (curry4 G))) (x := (((Φ, π), eₜ), eₛ))

@[rocq_alias simuliris.simulation.closed_sim.closed_greatest_def_ne]
instance closedGreatestDef_ne {PROP : Type _} [BI PROP] [BIUpdate PROP] [BIAffine PROP] [BIPersistentlyForall PROP]
    {Λ : Language} [SimulirisGS PROP Λ] :
    NonExpansive (closedGreatestDef (PROP := PROP) (Λ := Λ)) where
  ne _ _ _ h π t u := by
    exact (curry4_ne (f := bi_greatest_fixpoint (fun G : SimArg PROP Λ → PROP =>
      uncurry4 (closedLeastDef (curry4 G)))) inferInstance).ne h .rfl .rfl .rfl

@[rocq_alias simuliris.simulation.closed_sim.closed_greatest_def_proper]
theorem closedGreatestDef_proper {PROP : Type _} [BI PROP] [BIUpdate PROP] [BIAffine PROP] [BIPersistentlyForall PROP]
    {Λ : Language} [SimulirisGS PROP Λ]
    {Φ Ψ : ExprRel PROP Λ} (hΦ : Φ = Ψ) {π π' : ThreadId} (hπ : π = π')
    {eₜ eₜ' : Λ.expr} (ht : eₜ = eₜ') {eₛ eₛ' : Λ.expr} (hs : eₛ = eₛ') :
    closedGreatestDef Φ π eₜ eₛ = closedGreatestDef Ψ π' eₜ' eₛ' := by
  subst π' eₜ' eₛ'
  apply OFE.eq_dist.mpr
  intro n
  exact closedGreatestDef_ne.ne (Dist.of_eq (n := n) hΦ) π eₜ eₛ

@[rocq_alias simuliris.simulation.closed_sim.closed_greatest_def_fixpoint]
theorem closedGreatestDef_fixpoint {PROP : Type _} [BI PROP] [BIUpdate PROP] [BIAffine PROP] [BIPersistentlyForall PROP]
    {Λ : Language} [SimulirisGS PROP Λ]
    (Φ : ExprRel PROP Λ) (π eₜ eₛ) :
    closedGreatestDef Φ π eₜ eₛ = csimExprInner closedGreatestDef closedGreatestDef Φ π eₜ eₛ := by
  rw [closedGreatestDef_unfold, closedLeastDef_unfold _ _ _ _ _ closedGreatestDef_ne]
  apply csimExprInner_proper _ _ rfl rfl rfl rfl
  · intro Φ Ψ hΦ π π' hπ
    exact funext fun _ => funext fun _ => closedGreatestDef_proper hΦ hπ rfl rfl
  · intro Φ Ψ hΦ π π' hπ
    funext t u
    rw [← closedGreatestDef_unfold]
    exact closedGreatestDef_proper hΦ hπ rfl rfl

end SimDef

@[rocq_alias simuliris.simulation.closed_sim.csim_expr_aux]
opaque csimExprAux {PROP : Type _} [BI PROP] [BIUpdate PROP] [BIAffine PROP] [BIPersistentlyForall PROP]
    {Λ : Language} [SimulirisGS PROP Λ] :
    Seal (closedGreatestDef (PROP := PROP) (Λ := Λ)) := ⟨_, rfl⟩

@[rocq_alias simuliris.simulation.closed_sim.csim_expr]
def csimExpr : SimFunc PROP Λ := csimExprAux.unseal

@[rocq_alias simuliris.simulation.closed_sim.csim_expr_eq]
theorem csimExpr_eq :
    csimExpr (PROP := PROP) (Λ := Λ) = fun Φ π eₜ eₛ => closedGreatestDef Φ π eₜ eₛ :=
  csimExprAux.seal_eq

@[rocq_alias simuliris.simulation.closed_sim.csim_expr_fixpoint]
theorem csimExpr_fixpoint (Φ : ExprRel PROP Λ) (π eₜ eₛ) :
    csimExpr Φ π eₜ eₛ ⊣⊢ csimExprInner csimExpr csimExpr Φ π eₜ eₛ := by
  rw [csimExpr_eq]
  exact (closedGreatestDef_fixpoint Φ π eₜ eₛ).to_bi

@[rocq_alias simuliris.simulation.closed_sim.csim_expr_unfold]
theorem csimExpr_unfold (Φ : ExprRel PROP Λ) (π eₜ eₛ) :
    csimExpr Φ π eₜ eₛ ⊣⊢
    ∀ Pₜ σₜ Pₛ σₛ Tₛ Kₛ,
      stateInterp Pₜ σₜ Pₛ σₛ Tₛ ∗
        ⌜Tₛ[π]? = some (Λ.fill Kₛ eₛ) ∧ PoolSafe Pₛ Tₛ σₛ⌝ -∗ |==> (
    -- Base case
    (∃ eₛ' σₛ', ⌜StepsNoFork Pₛ eₛ σₛ eₛ' σₛ'⌝ ∗
      stateInterp Pₜ σₜ Pₛ σₛ' (Tₛ.set π (Λ.fill Kₛ eₛ')) ∗ Φ eₜ eₛ')
    ∨
    -- Step case
    (⌜Reducible Pₜ eₜ σₜ⌝ ∗ ∀ eₜ' efsₜ σₜ', ⌜PrimStep Pₜ eₜ σₜ eₜ' σₜ' efsₜ⌝ -∗ |==> (
      (⌜efsₜ = []⌝ ∗ stateInterp Pₜ σₜ' Pₛ σₛ Tₛ ∗ csimExpr Φ π eₜ' eₛ)
      ∨
      (∃ eₛ' eₛ'' σₛ' σₛ'' efsₛ,
        ⌜StepsNoFork Pₛ eₛ σₛ eₛ' σₛ'⌝ ∗
        ⌜PrimStep Pₛ eₛ' σₛ' eₛ'' σₛ'' efsₛ⌝ ∗
        stateInterp Pₜ σₜ' Pₛ σₛ'' (Tₛ.set π (Λ.fill Kₛ eₛ'') ++ efsₛ) ∗
        csimExpr Φ π eₜ' eₛ'' ∗
        [∗list] i ↦ t;s ∈ efsₜ;efsₛ,
          csimExpr (liftPost (extRel (Tₛ.length + i))) (Tₛ.length + i) t s)))) := by
  exact csimExpr_fixpoint Φ π eₜ eₛ

@[rocq_alias simuliris.simulation.closed_sim.csim_expr_ne]
instance csimExpr_ne : NonExpansive₄ (csimExpr (PROP := PROP) (Λ := Λ)) := by
  rw [csimExpr_eq]
  exact closedExprRelFunc_ne closedGreatestDef

instance csimExprNonExpansive :
    NonExpansive (csimExpr (PROP := PROP) (Λ := Λ)) where
  ne _ _ _ h _ _ _ := csimExpr_ne.ne h .rfl .rfl .rfl

@[rocq_alias simuliris.simulation.closed_sim.csim_expr_proper]
theorem csimExpr_proper {Φ Ψ : ExprRel PROP Λ}
    (hΦ : ∀ t u, Φ t u = Ψ t u)
    {π π' : ThreadId} (hπ : π = π') {eₜ eₜ' : Λ.expr} (ht : eₜ = eₜ')
    {eₛ eₛ' : Λ.expr} (hs : eₛ = eₛ') :
    csimExpr Φ π eₜ eₛ = csimExpr Ψ π' eₜ' eₛ' := by
  rw [csimExpr_eq]
  exact closedGreatestDef_proper (funext fun t => funext (hΦ t)) hπ ht hs

attribute [local instance] closedLeastDefBody_mono closedGreatestDefBody_mono

/-- Every post-fixed point up to union with the simulation is included in it. -/
@[rocq_alias simuliris.simulation.closed_sim.csim_expr_strong_coind]
theorem csimExpr_strong_coind (F : SimFunc PROP Λ) (hF : NonExpansive F) :
    ⊢ (□ ∀ Φ π eₜ eₛ, F Φ π eₜ eₛ -∗
        closedLeastDef (fun Φ π t u => iprop(F Φ π t u ∨ csimExpr Φ π t u)) Φ π eₜ eₛ)
      -∗ ∀ Φ π eₜ eₛ, F Φ π eₜ eₛ -∗ csimExpr Φ π eₜ eₛ := by
  iintro #Hpre %Φ %π %eₜ %eₛ HF
  rw [csimExpr_eq]
  unfold closedGreatestDef
  letI hne : NonExpansive (uncurry4 F) := uncurry4_ne (closedExprRelFunc_ne F)
  iapply greatest_fixpoint_coind (fun G : SimArg PROP Λ → PROP => uncurry4 (closedLeastDef (curry4 G)))
    (uncurry4 F) $$ [] %(((Φ, π), eₜ), eₛ) HF
  iintro !> %x
  obtain ⟨⟨⟨Ψ, i⟩, t⟩, u⟩ := x
  ispecialize Hpre $$ %Ψ %i %t %u
  iexact Hpre

@[rocq_alias simuliris.simulation.closed_sim.csim_expr_coind]
theorem csimExpr_coind (F : SimFunc PROP Λ) (hF : NonExpansive F) :
    ⊢ (□ ∀ Φ π eₜ eₛ, F Φ π eₜ eₛ -∗ closedLeastDef F Φ π eₜ eₛ)
      -∗ ∀ Φ π eₜ eₛ, F Φ π eₜ eₛ -∗ csimExpr Φ π eₜ eₛ := by
  iintro #Hpre %Φ %π %eₜ %eₛ HF
  iapply csimExpr_strong_coind F hF $$ [] HF
  iintro !> %Ψ %i %t %u HF
  ihave Hleast := Hpre $$ HF
  have hne : NonExpansive (fun (Φ : ExprRel PROP Λ) π t u =>
      iprop(F Φ π t u ∨ csimExpr Φ π t u)) :=
    ⟨fun n Φ Ψ h i t u => or_ne.ne
      ((closedExprRelFunc_ne F).ne h (.refl i) (.refl t) (.refl u))
      (csimExpr_ne.ne (n := n) h .rfl .rfl .rfl)⟩
  iapply closedLeastDef_mono _ _ _ _ _ _ hne $$ [] Hleast
  iintro !> %_ %_ %_ %_ HF
  ileft
  iexact HF

@[rocq_alias simuliris.simulation.closed_sim.closed_least_def_strong_ind]
theorem closedLeastDef_strong_ind (F R : SimFunc PROP Λ) (hR : NonExpansive R) (hF : NonExpansive F) :
    ⊢ (□ ∀ Φ π eₜ eₛ,
        csimExprInner R (fun Ψ i t u => iprop(F Ψ i t u ∧ closedLeastDef R Ψ i t u)) Φ π eₜ eₛ -∗
          F Φ π eₜ eₛ)
      -∗ ∀ Φ π eₜ eₛ, closedLeastDef R Φ π eₜ eₛ -∗ F Φ π eₜ eₛ := by
  iintro #Hpre %Φ %π %eₜ %eₛ HF
  unfold closedLeastDef
  letI hne : NonExpansive (uncurry4 F) := uncurry4_ne (closedExprRelFunc_ne F)
  iapply least_fixpoint_ind (fun L : SimArg PROP Λ → PROP => uncurry4 (csimExprInner R (curry4 L)))
    (uncurry4 F) $$ [] %(((Φ, π), eₜ), eₛ) HF
  iintro !> %x
  obtain ⟨⟨⟨Ψ, i⟩, t⟩, u⟩ := x
  iintro H
  iapply Hpre $$ %Ψ %i %t %u
  iexact H

@[rocq_alias simuliris.simulation.closed_sim.closed_least_def_ind]
theorem closedLeastDef_ind (F R : SimFunc PROP Λ) (hR : NonExpansive R) (hF : NonExpansive F) :
    ⊢ (□ ∀ Φ π eₜ eₛ, csimExprInner R F Φ π eₜ eₛ -∗ F Φ π eₜ eₛ)
      -∗ ∀ Φ π eₜ eₛ, closedLeastDef R Φ π eₜ eₛ -∗ F Φ π eₜ eₛ := by
  iintro #Hpre
  iapply closedLeastDef_strong_ind F R hR hF
  iintro !> %Φ %π %eₜ %eₛ Hsim
  iapply Hpre
  iapply csimExprInner_mono $$ [] [] Hsim
  · iintro !> %_ %_ %_ %_ H
    iapply and_elim_l $$ H
  · iintro !> %_ %_ %_ %_ H
    iexact H

/-- The induction predicate returns the monotonicity resource at every
recursive occurrence. -/
@[rocq_alias simuliris.simulation.closed_sim.closed_least_def_strong_mono]
theorem closedLeastDef_strong_mono (R : SimFunc PROP Λ) (Φ Φ' : ExprRel PROP Λ)
    (π eₜ eₛ) (hne : NonExpansive R) :
    ⊢ (∀ t u, Φ t u ==∗ Φ' t u) -∗
      closedLeastDef R Φ π eₜ eₛ -∗
      closedLeastDef (fun Ψ i t u =>
        iprop(R Φ i t u ∗ (∀ t u, Φ t u ==∗ Ψ t u) ∨ R Ψ i t u)) Φ' π eₜ eₛ := by
  iintro Hmon Hleast
  irevert %Φ' Hmon
  let R' (Φ Ψ : ExprRel PROP Λ) (i : ThreadId) (t u : Λ.expr) :=
    iprop(R Φ i t u ∗ (∀ t u, Φ t u ==∗ Ψ t u) ∨ R Ψ i t u)
  let F : SimFunc PROP Λ := fun Φ i t u =>
    iprop(∀ Φ', (∀ t u, Φ t u ==∗ Φ' t u) -∗ closedLeastDef (R' Φ) Φ' i t u)
  have hr : NonExpansive₂ R' := by
    constructor
    intro n Φ Ψ h Φ' Ψ' h' i t u
    have hr := closedExprRelFunc_ne R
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
    · exact closedLeastDef_ne.ne (x₁ := R' Φ) (x₂ := R' Ψ) (n := n)
        (fun _ => hr.ne h .rfl) .rfl i t u
  iapply closedLeastDef_ind F R hne hf $$ [] Hleast
  iintro !> %Ψ %i %t %u Hrec
  unfold F
  iintro %Ψ' Hmon
  have hR : NonExpansive (R' Ψ) := ⟨fun _ _ _ h => hr.ne .rfl h⟩
  rw [closedLeastDef_unfold _ Ψ' i t u hR]
  unfold csimExprInner
  iintro %Pₜ %σₜ %Pₛ %σₛ %Tₛ %Kₛ Ha
  imod Hrec $$ Ha with ⟨Hval|Hstep⟩
  · icases Hval with ⟨%u', %σₛ', Hnf, Hsi, HΦ⟩
    imod Hmon $$ HΦ with HΦ'
    imodintro
    ileft
    iexists u', σₛ'
    iframe
  · imodintro
    iright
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

@[rocq_alias simuliris.simulation.closed_sim.csim_expr_bupd_mono]
theorem csimExpr_bupd_mono (Φ Φ' : ExprRel PROP Λ) (π eₜ eₛ) :
    ⊢ (∀ t u, Φ t u ==∗ Φ' t u) -∗ csimExpr Φ π eₜ eₛ -∗ csimExpr Φ' π eₜ eₛ := by
  iintro Ha Hmon
  let F : SimFunc PROP Λ := fun Ψ i t u => iprop(
    csimExpr Φ i t u ∗ (∀ t u, Φ t u ==∗ Ψ t u))
  have hf : NonExpansive F := by
    constructor
    intro n Ψ Ψ' h i t u
    refine sep_ne.ne .rfl (forall_ne fun t => forall_ne fun u => ?_)
    exact wand_ne.ne .rfl (bupd_ne.ne (h t u))
  iapply csimExpr_strong_coind F hf $$ [] [Ha Hmon]
  · iintro !> %Ψ %i %t %u
    unfold F
    iintro ⟨Ha, Hmon⟩
    simp only [csimExpr_eq, closedGreatestDef_unfold Φ i t u]
    iapply closedLeastDef_strong_mono _ _ _ _ _ _ closedGreatestDef_ne $$ Hmon Ha
  · unfold F
    iframe

@[rocq_alias simuliris.simulation.closed_sim.csim_expr_mono]
theorem csimExpr_mono (Φ Φ' : ExprRel PROP Λ) (π eₜ eₛ) :
    ⊢ (∀ t u, Φ t u -∗ Φ' t u) -∗ csimExpr Φ π eₜ eₛ -∗ csimExpr Φ' π eₜ eₛ := by
  iintro Hmon Ha
  iapply csimExpr_bupd_mono $$ [Hmon] Ha
  iintro %t %u H
  imodintro
  iapply Hmon $$ H

@[rocq_alias simuliris.simulation.closed_sim.csim_expr_inner_base]
theorem csimExprInner_base {PROP : Type _} [BI PROP] [BIUpdate PROP] [BIAffine PROP] [BIPersistentlyForall PROP]
    {Λ : Language} [SimulirisGS PROP Λ]
    (G L : SimFunc PROP Λ) (Φ π eₜ eₛ) :
    ⊢ Φ eₜ eₛ -∗ csimExprInner G L Φ π eₜ eₛ := by
  iintro He
  unfold csimExprInner
  iintro %Pₜ %σₜ %Pₛ %σₛ %T %K ⟨Hstate, %h⟩
  imodintro
  ileft
  iexists eₛ, σₛ
  rw [list_insert_id h.1]
  iframe
  ipureintro
  exact .refl _ _

@[rocq_alias simuliris.simulation.closed_sim.csim_expr_base]
theorem csimExpr_base (Φ : ExprRel PROP Λ) (π eₜ eₛ) :
    ⊢ Φ eₜ eₛ -∗ csimExpr Φ π eₜ eₛ := by
  iintro He
  iapply (csimExpr_fixpoint ..).mpr
  iapply csimExprInner_base $$ He

@[rocq_alias simuliris.simulation.closed_sim.csim_expr_bupd]
theorem csimExpr_bupd (Φ : ExprRel PROP Λ) (π eₜ eₛ) :
    ⊢ csimExpr (fun t u => iprop(|==> Φ t u)) π eₜ eₛ -∗ csimExpr Φ π eₜ eₛ := by
  iintro H
  iapply csimExpr_bupd_mono $$ [] H
  iintro %t %u H
  iexact H

/-! Bind. -/

@[rocq_alias simuliris.simulation.closed_sim.bind_coind_pred]
def ClosedSim.bindCoindPred : SimFunc PROP Λ :=
  fun Φ π eₜ eₛ => iprop(∃ (t u : Λ.expr) (Kₜ Kₛ : Λ.ectx),
    ⌜eₜ = Λ.fill Kₜ t⌝ ∗ ⌜eₛ = Λ.fill Kₛ u⌝ ∗
      csimExpr (fun t' u' => csimExpr Φ π (Λ.fill Kₜ t') (Λ.fill Kₛ u')) π t u)

@[rocq_alias simuliris.simulation.closed_sim.bind_coind_rec]
def ClosedSim.bindCoindRec : SimFunc PROP Λ :=
  fun Φ π eₜ eₛ => iprop((∃ (t u : Λ.expr) (Kₜ Kₛ : Λ.ectx),
    ⌜eₜ = Λ.fill Kₜ t⌝ ∗ ⌜eₛ = Λ.fill Kₛ u⌝ ∗
      csimExpr (fun t' u' => csimExpr Φ π (Λ.fill Kₜ t') (Λ.fill Kₛ u')) π t u) ∨
    csimExpr Φ π eₜ eₛ)

open ClosedSim

@[rocq_alias simuliris.simulation.closed_sim.bind_coind_pred_ne]
local instance ClosedSim.bindCoindPred_ne :
    NonExpansive (bindCoindPred (PROP := PROP) (Λ := Λ)) where
  ne n Φ Ψ h π t u := by
    unfold bindCoindPred
    iterate 4 refine exists_ne fun _ => ?_
    refine sep_ne.ne .rfl (sep_ne.ne .rfl ?_)
    exact csimExpr_ne.ne (n := n)
      (fun _ _ => csimExpr_ne.ne (n := n) h .rfl .rfl .rfl) .rfl .rfl .rfl

@[rocq_alias simuliris.simulation.closed_sim.bind_coind_rec_ne]
local instance ClosedSim.bindCoindRec_ne :
    NonExpansive (bindCoindRec (PROP := PROP) (Λ := Λ)) where
  ne n _ _ h π t u := or_ne.ne (bindCoindPred_ne.ne h π t u) (csimExpr_ne.ne (n := n) h .rfl .rfl .rfl)

@[rocq_alias simuliris.simulation.closed_sim.csim_expr_bind]
theorem csimExpr_bind (Kₜ Kₛ : Λ.ectx) (eₜ eₛ) (Φ : ExprRel PROP Λ) (π : ThreadId) :
    ⊢ csimExpr (fun t u => csimExpr Φ π (Λ.fill Kₜ t) (Λ.fill Kₛ u)) π eₜ eₛ -∗
      csimExpr Φ π (Λ.fill Kₜ eₜ) (Λ.fill Kₛ eₛ) := by
  iintro H
  iapply csimExpr_strong_coind bindCoindPred bindCoindPred_ne $$ [] [H]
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
  ihave Hleast : closedLeastDef closedGreatestDef
      (fun t u => csimExpr Φ π (Λ.fill Kₜ t) (Λ.fill Kₛ u)) π eₜ eₛ $$ [H]
  · rw [← closedGreatestDef_unfold]
    simp only [csimExpr_eq]
    iexact H
  let F : SimFunc PROP Λ := fun Ψ i t u => iprop(
    ∀ Φ, (∀ t u, Ψ t u -∗ csimExpr Φ i (Λ.fill Kₜ t) (Λ.fill Kₛ u)) -∗
      closedLeastDef bindCoindRec Φ i (Λ.fill Kₜ t) (Λ.fill Kₛ u))
  have hne : NonExpansive F := by
    constructor
    intro n Ψ Ψ' h i t u
    refine forall_ne fun _ => wand_ne.ne ?_ .rfl
    exact forall_ne fun t => forall_ne fun u => wand_ne.ne (h t u) .rfl
  ihave Hgen : ∀ Ψ i t u, closedLeastDef closedGreatestDef Ψ i t u -∗ F Ψ i t u $$ []
  · clear Φ π eₜ eₛ
    iintro %Ψ %i %t %u HL
    iapply closedLeastDef_ind F closedGreatestDef closedGreatestDef_ne hne $$ [] HL
    clear Ψ i t u
    iintro !> %Ψ %i %t %u Hinner
    unfold F
    iintro %Φ Hcont
    rw [closedLeastDef_unfold bindCoindRec Φ i _ _ bindCoindRec_ne]
    unfold csimExprInner
    iintro %Pₜ %σₜ %Pₛ %σₛ %T %Kₛ' ⟨Hs, %h⟩
    obtain ⟨hT, hsafe⟩ := h
    imod Hinner $$ %Pₜ %σₜ %Pₛ %σₛ %T %(Λ.compEctx Kₛ' Kₛ) [Hs] with H
    · iframe Hs
      ipureintro
      rw [← fill_comp]
      exact ⟨hT, hsafe⟩
    icases H with ⟨Hval|Hstep⟩
    · icases Hval with ⟨%u', %σₛ', %hstutter, Hstate, Hpost⟩
      ispecialize Hcont $$ Hpost
      ihave Hctx := (csimExpr_unfold ..).mp $$ Hcont
      imod Hctx $$ %Pₜ %σₜ %Pₛ %σₛ' %(T.set i (Λ.fill (Λ.compEctx Kₛ' Kₛ) u')) %Kₛ'
        [Hstate] with H
      · iframe Hstate
        ipureintro
        rw [← fill_comp]
        refine ⟨List.getElem?_set_self (List.getElem?_eq_some_iff.mp hT).choose, ?_⟩
        apply pool_safe_no_forks _ _ _ _ _ _ _ hsafe hT
        exact fill_no_forks _ _ _ _ _ _ (fill_no_forks _ _ _ _ _ _ hstutter)
      icases H with ⟨Hv|Hstep⟩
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
            simp only [csimExpr_eq, closedGreatestDef_unfold Φ i t' (Λ.fill Kₛ u')]
            iapply closedLeastDef_mono _ _ _ _ _ _ bindCoindRec_ne $$ [] Hsim
            iintro !> %_ %_ %_ %_ Hrec
            unfold bindCoindRec
            iright
            rw [csimExpr_eq]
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
          iapply csimExpr_mono $$ Hcont
          rw [csimExpr_eq]
          iexact Hrec
        · iapply bigSepL2_impl $$ Hfrk
          iintro !> %_ %_ %_ %_ %_ H
          unfold bindCoindRec
          iright
          rw [csimExpr_eq]
          iexact H
  ispecialize Hgen $$ Hleast
  unfold F bindCoindRec
  iapply Hgen $$ %Φ
  iintro %_ %_ H
  iexact H

@[rocq_alias simuliris.simulation.closed_sim.csim_expr_decompose]
theorem csimExpr_decompose (eₜ eₛ : Λ.expr) (π : ThreadId) (Φ Ψ : ExprRel PROP Λ) :
    ⊢ csimExpr Ψ π eₜ eₛ -∗
      (∀ t u, Ψ t u -∗ csimExpr Φ π t u) -∗ csimExpr Φ π eₜ eₛ := by
  iintro H₁ H₂
  ihave H : csimExpr Φ π (Λ.fill Λ.emptyEctx eₜ) (Λ.fill Λ.emptyEctx eₛ) $$ [H₁ H₂]
  · iapply csimExpr_bind
    iapply csimExpr_mono $$ [H₂] H₁
    iintro %t %u
    rw [fill_empty, fill_empty]
    iapply H₂
  rw [fill_empty, fill_empty]
  iexact H

@[rocq_alias simuliris.simulation.closed_sim.cjoin_expr]
def cjoinExpr (F : SimFunc PROP Λ) : SimFunc PROP Λ :=
  fun Φ π => csimExpr (fun t u => iprop(F Φ π t u ∨ Φ t u)) π

@[rocq_alias simuliris.simulation.closed_sim.cjoin_expr_ne]
instance cjoinExpr_ne (F : SimFunc PROP Λ) [hne : NonExpansive F] : NonExpansive (cjoinExpr F) where
  ne n _ _ h π _ _ :=
    csimExpr_ne.ne (n := n) (fun t u =>
      or_ne.ne ((closedExprRelFunc_ne F).ne h (.refl π) .rfl .rfl) (h t u)) .rfl .rfl .rfl

@[rocq_alias simuliris.simulation.closed_sim.csim_expr_paco]
theorem csimExpr_paco (F : SimFunc PROP Λ) (Φ π eₜ eₛ) (hne : NonExpansive F) :
    ⊢ □ (∀ Φ π t u, F Φ π t u -∗ lockStep (cjoinExpr F Φ π) π t u) -∗
      F Φ π eₜ eₛ -∗ csimExpr Φ π eₜ eₛ := by
  iintro #Hlock HF
  iapply csimExpr_strong_coind (cjoinExpr F) (cjoinExpr_ne F) $$ [] [HF]
  rotate_left
  · unfold cjoinExpr
    iapply csimExpr_base
    ileft
    iexact HF
  clear Φ π eₜ eₛ
  iintro !> %Φ %π %eₜ %eₛ Hs
  ihave Hleast : closedLeastDef closedGreatestDef (fun t u => iprop(F Φ π t u ∨ Φ t u)) π eₜ eₛ $$ [Hs]
  · rw [← closedGreatestDef_unfold]
    unfold cjoinExpr
    rw [csimExpr_eq]
    iexact Hs
  let R : SimFunc PROP Λ := fun Φ i t u => iprop(cjoinExpr F Φ i t u ∨ closedGreatestDef Φ i t u)
  have hr : NonExpansive R :=
    ⟨fun n _ _ h i t u =>
      or_ne.ne ((closedExprRelFunc_ne (cjoinExpr F)).ne h (.refl i) (.refl t) (.refl u))
        (closedGreatestDef_ne.ne (n := n) h i t u)⟩
  let Rec : SimFunc PROP Λ := fun Ψ i t u => iprop(
    ∀ Φ, (∀ t u, Ψ t u -∗ F Φ i t u ∨ Φ t u) -∗ closedLeastDef R Φ i t u)
  have hc : NonExpansive Rec := by
    constructor
    intro n Ψ Ψ' h i t u
    refine forall_ne fun _ => wand_ne.ne ?_ .rfl
    exact forall_ne fun t => forall_ne fun u => wand_ne.ne (h t u) .rfl
  rw [csimExpr_eq]
  iapply closedLeastDef_ind Rec closedGreatestDef closedGreatestDef_ne hc $$ [] Hleast %Φ []
  rotate_left
  · iintro %_ %_ H
    iexact H
  clear Φ π eₜ eₛ
  iintro !> %Ψ %π %eₜ %eₛ Hinner
  unfold Rec
  iintro %Φ Hmon
  rw [closedLeastDef_unfold _ Φ π eₜ eₛ hr]
  unfold csimExprInner
  iintro %Pₜ %σₜ %Pₛ %σₛ %T %K ⟨Hs, %h⟩
  obtain ⟨hT, hsafe⟩ := h
  imod Hinner $$ %Pₜ %σₜ %Pₛ %σₛ %T %K [Hs] with H
  · iframe Hs
    ipureintro
    exact ⟨hT, hsafe⟩
  icases H with ⟨Hval|Hstep⟩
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
        unfold cjoinExpr
        iapply csimExpr_mono $$ Hmon
        rw [csimExpr_eq]
        iexact Hrec
      · iapply bigSepL2_impl $$ Hfrk
        iintro !> %_ %_ %_ %_ %_ H
        unfold R
        iright
        iexact H

@[rocq_alias simuliris.simulation.closed_sim.bupd_csim_expr]
theorem bupd_csim_expr (Φ : ExprRel PROP Λ) (π eₜ eₛ) :
    ⊢ (|==> csimExpr Φ π eₜ eₛ) -∗ csimExpr Φ π eₜ eₛ := by
  iintro Hv
  rw [(csimExpr_unfold Φ π eₜ eₛ).to_eq]
  iintro %_ %_ %_ %_ %_ %_ H
  imod Hv with Hv
  iapply Hv $$ H

@[rocq_alias simuliris.simulation.closed_sim.csim_step_source]
theorem csim_step_source (eₜ eₛ : Λ.expr) (Φ : ExprRel PROP Λ) (π : ThreadId) :
    ⊢ (∀ Pₛ σₛ Pₜ σₜ T K,
        stateInterp Pₜ σₜ Pₛ σₛ T ∗ ⌜T[π]? = some (Λ.fill K eₛ) ∧ PoolSafe Pₛ T σₛ⌝ ==∗
        ∃ u σₛ', ⌜StepsNoFork Pₛ eₛ σₛ u σₛ'⌝ ∗
          stateInterp Pₜ σₜ Pₛ σₛ' (T.set π (Λ.fill K u)) ∗ csimExpr Φ π eₜ u) -∗
      csimExpr Φ π eₜ eₛ := by
  iintro Hsource
  iapply (csimExpr_unfold ..).mpr
  iintro %Pₜ %σₜ %Pₛ %σₛ %T %K ⟨Hstate, %h⟩
  obtain ⟨hT, hsafe⟩ := h
  imod Hsource $$ %Pₛ %σₛ %Pₜ %σₜ %T %K [Hstate] with ⟨%u, %σₛ', %he, Hstate, Hsim⟩
  · iframe Hstate
    ipureintro
    exact ⟨hT, hsafe⟩
  ihave H := (csimExpr_unfold ..).mp $$ Hsim
  imod H $$ %Pₜ %σₜ %Pₛ %σₛ' %(T.set π (Λ.fill K u)) %K [Hstate] with Hsim
  · iframe Hstate
    ipureintro
    exact ⟨List.getElem?_set_self (List.getElem?_eq_some_iff.mp hT).choose,
      pool_safe_no_forks _ _ _ _ _ _ _ hsafe hT (fill_no_forks _ _ _ _ _ _ he)⟩
  imodintro
  icases Hsim with ⟨Hval|Hstep⟩
  · ileft
    icases Hval with ⟨%u', %σₛ'', %hnf, Hstate, HΦ⟩
    rw [List.set_set]
    iexists u', σₛ''
    iframe
    ipureintro
    exact no_forks_trans _ _ _ _ _ _ _ he hnf
  · iright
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

/-- Combine the two step alternatives into a reflexive, transitive source prefix. -/
@[rocq_alias simuliris.simulation.closed_sim.csim_step_target]
theorem csim_step_target (eₜ eₛ : Λ.expr) (Φ : ExprRel PROP Λ) (π : ThreadId) :
    ⊢ (∀ Pₜ Pₛ σₜ σₛ T K,
        stateInterp Pₜ σₜ Pₛ σₛ T ∗ ⌜T[π]? = some (Λ.fill K eₛ) ∧ PoolSafe Pₛ T σₛ⌝ ==∗
        ⌜Reducible Pₜ eₜ σₜ⌝ ∗
        ∀ t efsₜ σₜ', ⌜PrimStep Pₜ eₜ σₜ t σₜ' efsₜ⌝ ==∗
        ∃ u σₛ', ⌜efsₜ = []⌝ ∗ ⌜StepsNoFork Pₛ eₛ σₛ u σₛ'⌝ ∗
          stateInterp Pₜ σₜ' Pₛ σₛ' (T.set π (Λ.fill K u)) ∗ csimExpr Φ π t u) -∗
      csimExpr Φ π eₜ eₛ := by
  iintro Hsim
  iapply (csimExpr_unfold ..).mpr
  iintro %Pₜ %σₜ %Pₛ %σₛ %T %K ⟨Hstate, %h⟩
  imod Hsim $$ %Pₜ %Pₛ %σₜ %σₛ %T %K [Hstate] with ⟨Hred, Hsim⟩
  · iframe Hstate
    ipureintro
    exact h
  imodintro
  iright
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

/-- Close an open simulation using the interpretation of each function in the source table. -/
@[rocq_alias simuliris.simulation.closed_sim.open_to_closed]
theorem open_to_closed (Pₜ Pₛ : Prog Λ) (Φ : ExprRel PROP Λ) (eₜ eₛ π) :
    ⊢ progRel Pₜ Pₛ -∗ progsAre Pₜ Pₛ -∗ simExpr Φ π eₜ eₛ -∗ csimExpr Φ π eₜ eₛ := by
  unfold progRel
  iintro #Hloc #Hprog Hsim
  iapply csimExpr_coind simExpr simExprNonExpansive $$ [] Hsim
  clear Φ π eₜ eₛ
  iintro !> %Φ %π %eₜ %eₛ H
  ihave Hleast : leastDef greatestDef Φ π eₜ eₛ $$ [H]
  · rw [← greatestDef_unfold, simExpr_eq]
    iexact H
  have hn : NonExpansive (closedLeastDef (simExpr (PROP := PROP) (Λ := Λ))) :=
    ⟨fun _ _ _ h => closedLeastDef_ne.ne .rfl h⟩
  iapply leastDef_ind (closedLeastDef simExpr) greatestDef greatestDef_ne hn $$ [] Hleast
  clear Φ π eₜ eₛ
  iintro !> %Φ %π %eₜ %eₛ Hsim
  rw [closedLeastDef_unfold _ Φ π eₜ eₛ simExprNonExpansive]
  unfold csimExprInner simExprInner
  iintro %Pₜ' %σₜ %Pₛ' %σₛ %T %K ⟨Hstate, %h⟩
  unfold progsAre
  icases Hprog $$ Hstate with ⟨%hpt, %hps⟩
  subst Pₜ' Pₛ'
  imod Hsim $$ %Pₜ %σₜ %Pₛ %σₛ %T %K [Hstate] with ⟨Hbase|⟨Hstep|Hcall⟩⟩
  · iframe Hstate
    ipureintro
    exact h
  · imodintro
    ileft
    iexact Hbase
  · imodintro
    iright
    rw [simExpr_eq]
    iexact Hstep
  imodintro
  icases Hcall with ⟨%f, %Kₜ, %vₜ, %Kₛ, %vₛ, %σₛ', %he, %hnfs, Hval, Hstate, Hcont⟩
  subst eₜ
  iright
  obtain ⟨fnₛ, hdefₛ⟩ := safe_call_in_prg Pₛ Kₛ eₛ σₛ σₛ' f vₛ
    (fill_safe _ _ _ _ (pool_safe_threads_safe _ _ _ _ _ h.2 h.1)) hnfs
  isplitr
  · ihave Hfn : ∃ fnₜ, ⌜Pₜ[f]? = some fnₜ⌝ $$ []
    · icases Hloc $$ %f %fnₛ %hdefₛ with ⟨%fnₜ, Hdef, _⟩
      iexists fnₜ
      iexact Hdef
    icases Hfn with ⟨%fnₜ, %hdefₜ⟩
    ipureintro
    exact ⟨_, _, _, fill_prim_step _ _ _ _ _ _ _
      (base_prim_step _ _ _ _ _ _ (call_base_step_intro _ _ _ _ _ hdefₜ))⟩
  iintro %t %efs %σₜ' %hp
  obtain ⟨fnₜ, hdefₜ, rfl, rfl, rfl⟩ := prim_step_call_inv Pₜ Kₜ f vₜ t σₜ σₜ' efs hp
  imodintro
  iright
  iexists (Λ.fill Kₛ (ofCall f vₛ)), (Λ.fill Kₛ (Λ.applyFunc fnₛ vₛ)), σₛ', σₛ', ([] : List Λ.expr)
  isplitr
  · ipureintro
    exact hnfs
  isplitr
  · ipureintro
    exact fill_prim_step _ _ _ _ _ _ _ (base_prim_step _ _ _ _ _ _
      (call_base_step_intro _ _ _ _ _ hdefₛ))
  isplitl [Hstate]
  · rw [List.append_nil]
    ihave Hsi := stateInterp_pure_prim_step Pₜ σₜ' Pₛ σₛ' _
      (T.set π (Λ.fill K (Λ.fill Kₛ (ofCall f vₛ)))) π _
      (List.getElem?_set_self (List.getElem?_eq_some_iff.mp h.1).choose)
      (fun σ => fill_prim_step _ _ _ _ _ _ _ (fill_prim_step _ _ _ _ _ _ _
        (base_prim_step _ _ _ _ _ _ (call_base_step_intro _ _ _ _ σ hdefₛ)))) $$ Hstate
    rw [List.set_set]
    iexact Hsi
  isplitl [Hcont Hval]
  · iapply simExpr_bind
    icases Hloc $$ %f %fnₛ %hdefₛ with ⟨%fnₜ', %ht, Hectx⟩
    obtain rfl := Option.some.inj (ht.symm.trans hdefₜ)
    unfold funcRel sim simStutter simDef
    ihave Hbody := Hectx $$ %vₜ %vₛ %π Hval
    iapply simExpr_mono $$ [Hcont] Hbody
    unfold liftPost
    iintro %t %u ⟨%wₜ, %wₛ, %ht, %hu, Hv⟩
    subst t u
    rw [simExpr_eq]
    iapply Hcont $$ Hv
  · iapply bigSepL2_nil.mpr
    itrivial

@[rocq_alias simuliris.simulation.closed_sim.open_to_closed_call]
theorem open_to_closed_call (Pₜ Pₛ : Prog Λ) (f : Ident) (vₜ vₛ : Λ.val) (π : ThreadId)
    (hf : (Pₛ[f]?).isSome) :
    ⊢ progRel Pₜ Pₛ -∗ progsAre Pₜ Pₛ -∗ extRel π vₜ vₛ -∗
      csimExpr (liftPost (extRel π)) π (ofCall f vₜ) (ofCall f vₛ) := by
  obtain ⟨fnₛ, hlook⟩ := Option.isSome_iff_exists.mp hf
  iintro #Hloc #Hprogs Hval
  iapply open_to_closed $$ Hloc Hprogs
  unfold progRel
  icases Hloc with #Hlookup
  icases Hlookup $$ %f %fnₛ %hlook with ⟨%fnₜ, %hdef, Hsim⟩
  iapply sim_call_inline Pₜ Pₛ vₜ vₛ fnₜ fnₛ f _ π hdef hlook $$ Hprogs Hval
  iintro %t %u Hrel
  unfold funcRel sim simStutter simDef
  iapply Hsim $$ Hrel

end FixLang
end Simuliris
