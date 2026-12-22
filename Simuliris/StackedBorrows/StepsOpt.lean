/-
Copyright (c) Iris developers and Simuliris developers
Released under the BSD 3-Clause license as described in LICENSE.
Port of simuliris/theories/stacked_borrows/steps_opt.v at 669e5f6.
-/
module

public import Simuliris.BaseLogic.GenSimProg
public import Simuliris.Simulation.Slsls
public import Simuliris.StackedBorrows.Defs
public import Simuliris.StackedBorrows.ClassInstances
public import Simuliris.StackedBorrows.LogicalState

import Simuliris.Simulation.Lifting
import Simuliris.StackedBorrows.TkmapView
import Simuliris.StackedBorrows.StepsProgress
import Simuliris.StackedBorrows.StepsRetag
import Simuliris.StackedBorrows.StepsInv
import Simuliris.StackedBorrows.InvAccessors

/-! Simulation rules using ownership and protection. -/

@[expose] public section

namespace Simuliris.StackedBorrows

open BorLang GMap Stdpp Iris Iris.BI Iris.Std BigSepM BigSepL BigSepL2

local stepindex Nat
local bi (IProp GF)

variable {GF : BundledGFunctors} [SBorGS GF]

local notation "simE" => simExpr (Λ := borLang)

section Lifting

@[rocq_alias simuliris.stacked_borrows.steps_opt.bor_interp_retag_default]
theorem borInterp_retag_default (σₜ σₛ : State) (c : CallId) (l : Loc) (ot : Tag) (T : Ty)
    (α' : Stacks) (mutab : Mutability) :
    let pk := PointerKind.refPtr mutab
    let _pm := match mutab with | .mutable => Permission.unique | .immutable => .sharedReadOnly
    let tk := match mutab with | .mutable => TagKind.unq | .immutable => .pub
    retag σₛ.sst σₛ.snp σₛ.scs c l ot .default pk T =
      some ((.tagged σₛ.snp, α'), σₛ.snp.succ) →
    c ∈ σₛ.scs → (match mutab with | .immutable => isFreeze T = true | .mutable => True) →
    StateWf ⟨σₜ.shp, α', σₜ.scs, σₜ.snp.succ, σₜ.snc⟩ →
    StateWf ⟨σₛ.shp, α', σₛ.scs, σₛ.snp.succ, σₛ.snc⟩ →
    ⊢ scRel (.ptr l ot) (.ptr l ot) -∗ borInterp scRel σₜ σₛ ==∗ ∃ vₜ vₛ,
      ⌜vₜ.length = tsize T⌝ ∗ ⌜vₛ.length = tsize T⌝ ∗ valueRel vₜ vₛ ∗
      σₜ.snp $$ᵏ tk ∗ l ↦t∗[tk]{σₜ.snp} vₜ ∗ l ↦s∗[tk]{σₜ.snp} vₛ ∗
      (match mutab with
       | .mutable => iprop(True)
       | .immutable => scRel (.ptr l (.tagged σₜ.snp)) (.ptr l (.tagged σₜ.snp))) ∗
      borInterp scRel ⟨σₜ.shp, α', σₜ.scs, σₜ.snp.succ, σₜ.snc⟩ ⟨σₛ.shp, α', σₛ.scs, σₛ.snp.succ, σₛ.snc⟩ := by
  intro pk pm tk hr _hin hf hwt' hws'
  iintro Hsc Hbor
  unfold borInterp borAuth
  icases Hbor with ⟨%Mc, %Mt, %Mₜ, %Mₛ, ⟨Hc, Hta, Ht, Hs⟩, Htaint, Hpub, #Hrel, %hc, %htag, %hws, %hwt⟩
  rw [scRel]
  icases Hsc with ⟨-, Hptr⟩
  ihave %hpublic : ⌜UntaggedOrPublic Mt ot⌝ $$ [Hta Hptr]
  · icases Hptr with ⟨⟨%he, -⟩|⟨%t₁, %t₂, %he, -, -, Htoken⟩⟩
    · subst ot
      exact pure_intro trivial
    · subst ot
      dsimp only [tagToken]
      ihave %h := tkmap_lookup $$ Hta Htoken
      exact pure_intro h
  let nt := σₜ.snp
  have hin := retag_Some_dom _ _ _ _ _ _ _ pk _ _ _ _ trivial hr
  ihave %hd := stateRel_dom_eq $$ Hrel
  obtain ⟨vₛ, hrs⟩ := Option.isSome_iff_exists.mp (readMem_is_Some l (tsize T) σₛ.shp (by
    rw [hws.dom]
    exact hin))
  obtain ⟨vₜ, hrt⟩ := Option.isSome_iff_exists.mp (readMem_is_Some l (tsize T) σₜ.shp (by
    rw [hd, hws.dom]
    exact hin))
  obtain ⟨hls, hss⟩ := readMem_values _ _ _ _ hrs
  obtain ⟨hlt, hst⟩ := readMem_values _ _ _ _ hrt
  have hnone : Mt[nt]? = none := by
    cases he : Mt[nt]? with
    | none => rfl
    | some p =>
      obtain ⟨tk', _⟩ := p
      exact False.elim (Nat.lt_irrefl _ (htag.1 _ _ he).1)
  obtain ⟨htag', htd, hsd⟩ := htag
  imod tkmap_insert tk nt () hnone $$ Hta with ⟨Hta, Hnt⟩
  imod ghostMap_arrayTag_insert _ _ vₜ nt l $$ Ht with ⟨Htm, Ht⟩
  · intro i _
    cases h : Mₜ[(nt, l +ₗ i)]? with
    | none => rfl
    | some _ =>
      have hm := htd nt _ (by rw [h]; rfl)
      rw [hnone] at hm
      contradiction
  imod ghostMap_arrayTag_insert _ _ vₛ nt l $$ Hs with ⟨Hsm, Hs⟩
  · intro i _
    cases h : Mₛ[(nt, l +ₗ i)]? with
    | none => rfl
    | some _ =>
      have hm := hsd nt _ (by rw [h]; rfl)
      rw [hnone] at hm
      contradiction
  imod ghostMap_arrayTag_tk _ _ _ _ tk $$ Htm with Htm
  imod ghostMap_arrayTag_tk _ _ _ _ tk $$ Hsm with Hsm
  imodintro
  ihave Hv : nt $$ᵏ tk ∗ (match (generalizing := false) tk with
    | .pub => iprop(nt $$ᵏ .pub)
    | _ => iprop(True)) $$ [Hnt]
  · dsimp only [tagToken]
    generalize tk = k
    cases k with
    | pub =>
      ihave #Hp := Hnt
      isplit <;> iexact Hp
    | unq | local_ =>
      isplitl [Hnt]
      · iexact Hnt
      · itrivial
  icases Hv with ⟨Hnt, Hpubt⟩
  iexists vₜ, vₛ
  dsimp only [arrayTagSource, arrayTagTarget, arrayTag]
  iframe %hlt %hls Hnt Htm Hsm
  ihave %hret : ⌜retag σₜ.sst σₜ.snp σₜ.scs c l ot .default pk T =
      some ((.tagged nt, α'), σₜ.snp.succ)⌝ $$ []
  · ihave %hcs := stateRel_calls_eq $$ Hrel
    ihave %hsst := stateRel_stacks_eq $$ Hrel
    ihave %hsnp := stateRel_snp_eq $$ Hrel
    ipureintro
    dsimp only [nt]
    rw [← hcs, ← hsst, ← hsnp]
    exact hr
  ihave #Hvrel : valueRel vₜ vₛ $$ []
  · unfold valueRel
    iapply (bigSepL2_forall (Φ := fun _ x y => scRel (GF := GF) x y)
      (fun _ _ _ => inferInstance)).mpr
    isplit
    · exact pure_intro (hlt.trans hls.symm)
    iintro %i %scₜ %scₛ %hit %his
    have hi : i < tsize T := by
      rw [← hlt]
      exact (List.getElem?_eq_some_iff.mp hit).choose
    have hsome : σₜ.shp[l +ₗ i]?.isSome := by rw [hst _ hi, hit]; rfl
    ihave Hpl := stateRel_pub_if_not_priv scRel Mt Mₜ Mc σₜ σₛ (l +ₗ i) $$ %hsome Hrel []
    · ihave %hcall := stateRel_calls_eq $$ Hrel
      ihave %hstack := stateRel_stacks_eq $$ Hrel
      ipureintro
      intro t hp
      exact privLoc_UB_retag_access_eq σₛ σₜ _ _ _ _ mutab T .default _ _ _ _ _ _ hf
        (by decide) hret i t hi hp ⟨htag', htd, hsd⟩ hc hwt hpublic
    icases pubLoc_lookup $$ %hsome Hpl with ⟨%scₜ', %scₛ', %hboth, Hsc'⟩
    have het := Option.some.inj (hit.symm.trans ((hst i hi).symm.trans hboth.1))
    have hes := Option.some.inj (his.symm.trans ((hss i hi).symm.trans hboth.2))
    subst scₜ' scₛ'
    iexact Hsc'
  iframe Hvrel
  isplitl [Hpubt]
  · cases mutab with
    | mutable => itrivial
    | immutable =>
      dsimp only [tk]
      rw [scRel]
      isplit
      · exact pure_intro rfl
      iright
      iexists σₜ.snp, σₜ.snp
      isplit
      · exact pure_intro rfl
      isplit
      · exact pure_intro rfl
      isplit
      · exact pure_intro rfl
      · iexact Hpubt
  iexists Mc, Mt.insert nt (tk, ()), (arrayTagMap l nt vₜ ∪ₘ Mₜ), (arrayTagMap l nt vₛ ∪ₘ Mₛ)
  iframe Hc Hta Ht Hs
  isplitl [Htaint]
  · iapply tagTaintedInterp_retag _ _ _ _ _ _ _ _ _ _ hr $$ Htaint
  isplitl [Hpub]
  · dsimp only [pubCidInterp, callIdIsPublic]
    iexact Hpub
  isplit
  · unfold stateRel
    icases Hrel with ⟨%hd', %hsst, %hsnp, %hsnc, %hscs, Hstate⟩
    dsimp only
    isplit
    · exact pure_intro hd'
    isplit
    · exact pure_intro rfl
    isplit
    · exact pure_intro (congrArg Nat.succ hsnp)
    iframe %hsnc %hscs
    iintro %l' %hl
    icases Hstate $$ %l' %hl with ⟨Hpl|%hpriv⟩
    · ileft
      dsimp only [pubLoc]
      iexact Hpl
    iright
    ipureintro
    obtain ⟨t', tk', he, hm, htk⟩ := hpriv
    have hne := Nat.ne_of_lt (htag' _ _ he).1
    refine ⟨t', tk', ?_, ?_, htk⟩
    · rw [lookup_insert_ne hne]
      exact he
    · rw [lookup_union]
      cases ha : (arrayTagMap l nt vₜ)[(t', l')]? with
      | none => exact hm
      | some sc =>
        have ht := arrayTagMap_lookup1 l nt vₜ t' l' (Option.isSome_iff_exists.mpr ⟨sc, ha⟩)
        exact (hne ht.1).elim
  isplit
  · ipureintro
    intro c' M' hc'
    obtain ⟨hin', hm⟩ := hc c' M' hc'
    refine ⟨hin', ?_⟩
    intro t' S hS
    obtain ⟨ht', hprot⟩ := hm t' S hS
    refine ⟨Nat.lt_succ_of_lt ht', ?_⟩
    intro l' hl'
    obtain ⟨s, pm', hs, hit, hpm⟩ := hprot l' hl'
    obtain ⟨s', hs', hi'⟩ :=
      retag_item_active_preserving _ _ _ _ _ _ _ _ _ _ _ _ hret l' s (.tagged t') c' pm' hs hin' hit
    exact ⟨s', pm', hs', hi', hpm⟩
  isplit
  · ihave %hp := stateRel_get_pure $$ Hrel
    obtain ⟨hsst, hsnp, hsnc, hscs⟩ := hp
    have htn : ∀ l' : Loc, Mₜ[(nt, l')]? = none := by
      intro l'
      cases h : Mₜ[(nt, l')]? with
      | none => rfl
      | some _ =>
        have hm := htd nt l' (by rw [h]; rfl)
        rw [hnone] at hm
        contradiction
    have hsn : ∀ l' : Loc, Mₛ[(nt, l')]? = none := by
      intro l'
      cases h : Mₛ[(nt, l')]? with
      | none => rfl
      | some _ =>
        have hm := hsd nt l' (by rw [h]; rfl)
        rw [hnone] at hm
        contradiction
    ipureintro
    refine ⟨?_, ?_, ?_⟩
    · intro t tk' ht
      dsimp only
      by_cases hne : t = nt
      · subst t
        rw [Std.ExtTreeMap.getElem?_insert_self] at ht
        cases ht
        refine ⟨Nat.lt_succ_self _, by rw [hsnp]; exact Nat.lt_succ_self _, ?_, ?_, ?_⟩
        · intro l' sc hm
          rcases lookup_union_some_raw.mp hm with ha | ⟨_, ha⟩
          · obtain ⟨_, i, hi, rfl⟩ :=
              arrayTagMap_lookup2 _ _ _ _ _ (Option.isSome_iff_exists.mpr ⟨_, ha⟩)
            rw [arrayTagMap_lookup_Some _ _ _ _ hi] at ha
            have hi' := (show i < tsize T from hlt ▸ hi)
            exact locControlled_retag_ref σₜ c l ot T mutab α' .default i sc hf hret rfl hi' ((hst i hi').trans ha)
          · rw [htn] at ha
            contradiction
        · intro l' sc hm
          rcases lookup_union_some_raw.mp hm with ha | ⟨_, ha⟩
          · obtain ⟨_, i, hi, rfl⟩ :=
              arrayTagMap_lookup2 _ _ _ _ _ (Option.isSome_iff_exists.mpr ⟨_, ha⟩)
            rw [arrayTagMap_lookup_Some _ _ _ _ hi] at ha
            dsimp only [nt]
            rw [← hsnp]
            have hi' := (show i < tsize T from hls ▸ hi)
            exact locControlled_retag_ref σₛ c l ot T mutab α' .default i sc hf hr rfl hi' ((hss i hi').trans ha)
          · rw [hsn] at ha
            contradiction
        · refine domAgreeOnTag_union _ _ _ _ nt ?_ (domAgreeOnTag_not_elem _ _ _ htn hsn)
          exact domAgreeOnTag_arrayTagMap _ _ _ _ (hlt.trans hls.symm)
      · rw [lookup_insert_ne hne] at ht
        obtain ⟨hlt', hls', hct, hcs, hag⟩ := htag' _ _ ht
        refine ⟨Nat.lt_succ_of_lt hlt', Nat.lt_succ_of_lt hls', ?_, ?_, ?_⟩
        · intro l' sc hm
          rw [lookup_union, arrayTagMap_lookup_None _ _ _ _ (Ne.symm hne)] at hm
          refine locControlled_retag_update _ _ _ _ _ _ _ _ _ _ _ _ _ _ hwt hret ?_ hlt' (hct _ _ hm)
          intro he
          subst ot
          exact (Prod.mk.inj (Option.some.inj (ht.symm.trans hpublic))).1
        · intro l' sc hm
          rw [lookup_union, arrayTagMap_lookup_None _ _ _ _ (Ne.symm hne)] at hm
          refine locControlled_retag_update _ _ _ _ _ _ _ _ _ _ _ _ _ _ hws hr ?_ hls' (hcs _ _ hm)
          intro he
          subst ot
          exact (Prod.mk.inj (Option.some.inj (ht.symm.trans hpublic))).1
        · refine domAgreeOnTag_union _ _ _ _ _ ?_ hag
          exact domAgreeOnTag_not_elem _ _ _
            (arrayTagMap_lookup_None _ _ _ _ (Ne.symm hne)) (arrayTagMap_lookup_None _ _ _ _ (Ne.symm hne))
    · intro t l'
      rw [lookup_insert_isSome', lookup_union_isSome]
      exact Or.imp (fun h => (arrayTagMap_lookup2 _ _ _ _ _ h).1) (htd t l')
    · intro t l'
      rw [lookup_insert_isSome', lookup_union_isSome]
      exact Or.imp (fun h => (arrayTagMap_lookup2 _ _ _ _ _ h).1) (hsd t l')
  iframe %hws' %hwt'

@[rocq_alias simuliris.stacked_borrows.steps_opt.sim_retag_default]
theorem sim_retag_default (mutab : Mutability) (T : Ty) (lₜ lₛ : Loc) (c : CallId) (ot : Tag)
    (π : ThreadId) (Φ : Expr → Expr → IProp GF) :
    0 < tsize T →
    let pk := PointerKind.refPtr mutab
    let _pm := match mutab with | .mutable => Permission.unique | .immutable => .sharedReadOnly
    let tk := match mutab with | .mutable => TagKind.unq | .immutable => .pub
    (match mutab with | .immutable => isFreeze T = true | .mutable => True) →
    ⊢ scRel (.ptr lₜ ot) (.ptr lₛ ot) -∗
      (∀ nt (vₜ vₛ : Value), ⌜vₜ.length = tsize T⌝ -∗ ⌜vₛ.length = tsize T⌝ -∗
        valueRel vₜ vₛ -∗ nt $$ᵏ tk -∗ lₜ ↦t∗[tk]{nt} vₜ -∗ lₛ ↦s∗[tk]{nt} vₛ -∗
        (match mutab with
         | .mutable => iprop(True)
         | .immutable => scRel (.ptr lₜ (.tagged nt)) (.ptr lₛ (.tagged nt))) -∗
        simE Φ π (.val [.ptr lₜ (.tagged nt)]) (.val [.ptr lₛ (.tagged nt)])) -∗
      simE Φ π (.retag (.val [.ptr lₜ ot]) (.val [.callId c]) pk T .default)
        (.retag (.val [.ptr lₛ ot]) (.val [.callId c]) pk T .default) := by
  intro hsize pk pm tk hf
  iintro #Hsc Hsim
  iapply sim_lift_base_step_both (Λ := borLang)
  dsimp only [stateInterp, sborGS_simulirisGS]
  iintro %Pₜ %Pₛ %σₜ %σₛ %pool %K ⟨⟨HPt, HPs, Hbor⟩, %hsafe⟩
  obtain ⟨hpool, hsafe⟩ := hsafe
  obtain ⟨c', ot', l', he₁, he₂, hc, hr⟩ :=
    pool_safe_implies (hi := safe_implies_retag Pₛ σₛ _ _ pk T .default) hsafe hpool
  simp only [List.cons.injEq, Scalar.ptr.injEq, Scalar.callId.injEq, _root_.and_true] at he₁ he₂
  obtain ⟨rfl, rfl⟩ := he₁
  subst c'
  ihave %hl : ⌜lₜ = lₛ⌝ $$ []
  · rw [scRel]
    icases Hsc with ⟨$, -⟩
  subst lₜ
  ihave %hp := borInterp_get_pure $$ Hbor
  have hrt : (retag σₜ.sst σₜ.snp σₜ.scs c lₛ ot .default pk T).isSome := by
    rw [← hp.1, ← hp.2.1, ← hp.2.2.2.1]
    exact hr
  imodintro
  isplitr
  · ipureintro
    obtain ⟨⟨⟨nt, α⟩, n⟩, he'⟩ := Option.isSome_iff_exists.mp hrt
    exact ⟨_, _, _, retag_base_step' Pₜ _ _ _ _ _ _ _ _ _ _ (hp.2.2.2.1 ▸ hc) he'⟩
  iintro %eₜ' %efsₜ %σₜ' %ht
  obtain ⟨nt, α', nxtp', hret, rfl, rfl, rfl, hc'⟩ := head_retag_inv _ _ _ _ _ _ _ _ _ _ _ ht
  have hrs : retag σₛ.sst σₛ.snp σₛ.scs c lₛ ot .default pk T = some ((nt, α'), nxtp') := by
    rw [hp.1, hp.2.1, hp.2.2.2.1]
    exact hret
  have hs := retag_base_step' Pₛ _ _ _ _ _ _ _ _ _ _ hc hrs
  obtain ⟨rfl, rfl⟩ := retag_change_ref_NZST _ _ _ _ _ _ _ _ _ _ _ _ hsize hrs
  ihave %hw := borInterp_get_stateWf $$ Hbor
  have hwt' : StateWf ⟨σₜ.shp, α', σₜ.scs, σₜ.snp.succ, σₜ.snc⟩ := by
    rw [← hp.2.1]
    exact base_step_wf _ _ _ _ _ _ ht hw.1
  imod borInterp_retag_default _ _ _ _ _ _ _ _ hrs hc hf hwt'
    (base_step_wf _ _ _ _ _ _ hs hw.2) $$ Hsc Hbor with
      ⟨%vₜ, %vₛ, %hlt, %hls, Hv, Htag, Ht, Hs, Hpub, Hbor⟩
  imodintro
  iexists Expr.val [.ptr lₛ (.tagged σₛ.snp)], ([] : List Expr), (⟨σₛ.shp, α', σₛ.scs, σₛ.snp.succ, σₛ.snc⟩ : State)
  isplitr
  · exact pure_intro hs
  rw [hp.2.1]
  iframe Hbor HPt HPs
  isplitl [Hsim Hv Htag Ht Hs Hpub]
  · iapply Hsim $$ %σₜ.snp %vₜ %vₛ %hlt %hls Hv Htag Ht Hs Hpub
  iapply bigSepL2_nil.mpr
  itrivial

@[rocq_alias simuliris.stacked_borrows.steps_opt.seq_loc_set]
def seqLocSet (l : Loc) : Nat → GSet Loc
  | 0 => ∅
  | n+1 => {l +ₗ n} ∪ seqLocSet l n

@[rocq_alias simuliris.stacked_borrows.steps_opt.seq_loc_set_elem]
theorem seqLocSet_elem (l : Loc) (n : Nat) (l' : Loc) :
    l' ∈ seqLocSet l n ↔ ∃ i : Nat, i < n ∧ l' = l +ₗ i := by
  induction n with
  | zero => simp [seqLocSet]
  | succ n ih =>
    rw [seqLocSet, mem_union, mem_singleton, ih]
    constructor
    · rintro (he | ⟨i, hi, he⟩)
      · exact ⟨n, Nat.lt_succ_self _, he⟩
      · exact ⟨i, Nat.lt_succ_of_lt hi, he⟩
    · rintro ⟨i, hi, rfl⟩
      by_cases h : i = n
      · exact .inl (by rw [h])
      · exact .inr ⟨i, by omega, rfl⟩

@[rocq_alias simuliris.stacked_borrows.steps_opt.bor_interp_retag_fnentry]
theorem borInterp_retag_fnentry (σₜ σₛ : State) (l : Loc) (ot : Tag) (c : CallId) (T : Ty)
    (α' : Stacks) (M : CallSet) (mutab : Mutability) :
    let pk := PointerKind.refPtr mutab
    let _pm := match mutab with | .mutable => Permission.unique | .immutable => .sharedReadOnly
    let tk := match mutab with | .mutable => TagKind.unq | .immutable => .pub
    let L := seqLocSet l (tsize T)
    retag σₛ.sst σₛ.snp σₛ.scs c l ot .fnEntry pk T =
      some ((.tagged σₛ.snp, α'), σₛ.snp.succ) →
    (match mutab with | .immutable => isFreeze T = true | .mutable => True) →
    StateWf ⟨σₜ.shp, α', σₜ.scs, σₜ.snp.succ, σₜ.snc⟩ →
    StateWf ⟨σₛ.shp, α', σₛ.scs, σₛ.snp.succ, σₛ.snc⟩ →
    ⊢ scRel (.ptr l ot) (.ptr l ot) -∗ c @@ M -∗ borInterp scRel σₜ σₛ ==∗ ∃ vₜ vₛ,
      ⌜vₜ.length = tsize T⌝ ∗ ⌜vₛ.length = tsize T⌝ ∗ valueRel vₜ vₛ ∗
      c @@ (M.insert σₜ.snp L) ∗ σₜ.snp $$ᵏ tk ∗ l ↦t∗[tk]{σₜ.snp} vₜ ∗ l ↦s∗[tk]{σₜ.snp} vₛ ∗
      (match mutab with
       | .mutable => iprop(True)
       | .immutable => scRel (.ptr l (.tagged σₜ.snp)) (.ptr l (.tagged σₜ.snp))) ∗
      borInterp scRel ⟨σₜ.shp, α', σₜ.scs, σₜ.snp.succ, σₜ.snc⟩ ⟨σₛ.shp, α', σₛ.scs, σₛ.snp.succ, σₛ.snc⟩ := by
  intro pk pm tk L hr hf hwt' hws'
  iintro Hsc Hcid Hbor
  unfold borInterp borAuth
  icases Hbor with ⟨%Mc, %Mt, %Mₜ, %Mₛ, ⟨Hc, Hta, Ht, Hs⟩, Htaint, Hpub, #Hrel, %hc, %htag, %hws, %hwt⟩
  rw [scRel]
  icases Hsc with ⟨-, Hptr⟩
  ihave %hpublic : ⌜UntaggedOrPublic Mt ot⌝ $$ [Hta Hptr]
  · icases Hptr with ⟨⟨%he, -⟩|⟨%t₁, %t₂, %he, -, -, Htoken⟩⟩
    · subst ot
      exact pure_intro trivial
    · subst ot
      dsimp only [tagToken]
      ihave %h := tkmap_lookup $$ Hta Htoken
      exact pure_intro h
  let nt := σₜ.snp
  have hin := retag_Some_dom _ _ _ _ _ _ _ pk _ _ _ _ trivial hr
  ihave %hd := stateRel_dom_eq $$ Hrel
  obtain ⟨vₛ, hrs⟩ := Option.isSome_iff_exists.mp (readMem_is_Some l (tsize T) σₛ.shp (by
    rw [hws.dom]
    exact hin))
  obtain ⟨vₜ, hrt⟩ := Option.isSome_iff_exists.mp (readMem_is_Some l (tsize T) σₜ.shp (by
    rw [hd, hws.dom]
    exact hin))
  obtain ⟨hls, hss⟩ := readMem_values _ _ _ _ hrs
  obtain ⟨hlt, hst⟩ := readMem_values _ _ _ _ hrt
  have hnone : Mt[nt]? = none := by
    cases he : Mt[nt]? with
    | none => rfl
    | some p =>
      obtain ⟨tk', _⟩ := p
      exact False.elim (Nat.lt_irrefl _ (htag.1 _ _ he).1)
  obtain ⟨htag', htd, hsd⟩ := htag
  imod tkmap_insert tk nt () hnone $$ Hta with ⟨Hta, Hnt⟩
  imod ghostMap_arrayTag_insert _ _ vₜ nt l $$ Ht with ⟨Htm, Ht⟩
  · intro i _
    cases h : Mₜ[(nt, l +ₗ i)]? with
    | none => rfl
    | some _ =>
      have hm := htd nt _ (by rw [h]; rfl)
      rw [hnone] at hm
      contradiction
  imod ghostMap_arrayTag_insert _ _ vₛ nt l $$ Hs with ⟨Hsm, Hs⟩
  · intro i _
    cases h : Mₛ[(nt, l +ₗ i)]? with
    | none => rfl
    | some _ =>
      have hm := hsd nt _ (by rw [h]; rfl)
      rw [hnone] at hm
      contradiction
  imod ghostMap_arrayTag_tk _ _ _ _ tk $$ Htm with Htm
  imod ghostMap_arrayTag_tk _ _ _ _ tk $$ Hsm with Hsm
  let M' := M.insert σₜ.snp L
  dsimp only [callSetToken, callSetIs]
  ihave %hmc := ghost_map_lookup $$ Hc Hcid
  imod ghost_map_update M' $$ Hc Hcid with ⟨Hc, Hcid⟩
  rw [partialMap_insert]
  imodintro
  ihave Hv : nt $$ᵏ tk ∗ (match (generalizing := false) tk with
    | .pub => iprop(nt $$ᵏ .pub)
    | _ => iprop(True)) $$ [Hnt]
  · dsimp only [tagToken]
    generalize tk = k
    cases k with
    | pub =>
      ihave #Hp := Hnt
      isplit <;> iexact Hp
    | unq | local_ =>
      isplitl [Hnt]
      · iexact Hnt
      · itrivial
  icases Hv with ⟨Hnt, Hpubt⟩
  iexists vₜ, vₛ
  dsimp only [arrayTagSource, arrayTagTarget, arrayTag]
  iframe %hlt %hls Hnt Htm Hsm
  ihave %hret : ⌜retag σₜ.sst σₜ.snp σₜ.scs c l ot .fnEntry pk T =
      some ((.tagged nt, α'), σₜ.snp.succ)⌝ $$ []
  · ihave %hcs := stateRel_calls_eq $$ Hrel
    ihave %hsst := stateRel_stacks_eq $$ Hrel
    ihave %hsnp := stateRel_snp_eq $$ Hrel
    ipureintro
    dsimp only [nt]
    rw [← hcs, ← hsst, ← hsnp]
    exact hr
  ihave #Hvrel : valueRel vₜ vₛ $$ []
  · unfold valueRel
    iapply (bigSepL2_forall (Φ := fun _ x y => scRel (GF := GF) x y)
      (fun _ _ _ => inferInstance)).mpr
    isplit
    · exact pure_intro (hlt.trans hls.symm)
    iintro %i %scₜ %scₛ %hit %his
    have hi : i < tsize T := by
      rw [← hlt]
      exact (List.getElem?_eq_some_iff.mp hit).choose
    have hsome : σₜ.shp[l +ₗ i]?.isSome := by rw [hst _ hi, hit]; rfl
    ihave Hpl := stateRel_pub_if_not_priv scRel Mt Mₜ Mc σₜ σₛ (l +ₗ i) $$ %hsome Hrel []
    · ihave %hcall := stateRel_calls_eq $$ Hrel
      ihave %hstack := stateRel_stacks_eq $$ Hrel
      ipureintro
      intro t hp
      exact privLoc_UB_retag_access_eq σₛ σₜ _ _ _ _ mutab T .fnEntry _ _ _ _ _ _ hf
        (by decide) hret i t hi hp ⟨htag', htd, hsd⟩ hc hwt hpublic
    icases pubLoc_lookup $$ %hsome Hpl with ⟨%scₜ', %scₛ', %hboth, Hsc'⟩
    have het := Option.some.inj (hit.symm.trans ((hst i hi).symm.trans hboth.1))
    have hes := Option.some.inj (his.symm.trans ((hss i hi).symm.trans hboth.2))
    subst scₜ' scₛ'
    iexact Hsc'
  iframe Hvrel Hcid
  isplitl [Hpubt]
  · cases mutab with
    | mutable => itrivial
    | immutable =>
      dsimp only [tk]
      rw [scRel]
      isplit
      · exact pure_intro rfl
      iright
      iexists σₜ.snp, σₜ.snp
      isplit
      · exact pure_intro rfl
      isplit
      · exact pure_intro rfl
      isplit
      · exact pure_intro rfl
      · iexact Hpubt
  iexists Mc.insert c M', Mt.insert nt (tk, ()), (arrayTagMap l nt vₜ ∪ₘ Mₜ), (arrayTagMap l nt vₛ ∪ₘ Mₛ)
  iframe Hc Hta Ht Hs
  isplitl [Htaint]
  · iapply tagTaintedInterp_retag _ _ _ _ _ _ _ _ _ _ hr $$ Htaint
  isplitl [Hpub]
  · dsimp only [pubCidInterp, callIdIsPublic]
    iexact Hpub
  isplit
  · unfold stateRel
    icases Hrel with ⟨%hd', %hsst, %hsnp, %hsnc, %hscs, Hstate⟩
    dsimp only
    isplit
    · exact pure_intro hd'
    isplit
    · exact pure_intro rfl
    isplit
    · exact pure_intro (congrArg Nat.succ hsnp)
    iframe %hsnc %hscs
    iintro %l' %hl
    icases Hstate $$ %l' %hl with ⟨Hpl|%hpriv⟩
    · ileft
      dsimp only [pubLoc]
      iexact Hpl
    iright
    ipureintro
    obtain ⟨t', tk', he, hm, htk⟩ := hpriv
    have hne := Nat.ne_of_lt (htag' _ _ he).1
    refine ⟨t', tk', ?_, ?_, ?_⟩
    · rw [lookup_insert_ne hne]
      exact he
    · rw [lookup_union]
      cases ha : (arrayTagMap l nt vₜ)[(t', l')]? with
      | none => exact hm
      | some sc =>
        have ht := arrayTagMap_lookup1 l nt vₜ t' l' (Option.isSome_iff_exists.mpr ⟨sc, ha⟩)
        exact (hne ht.1).elim
    · rcases htk with heq | ⟨heq, c', M'', hmc', hin'⟩
      · exact .inl heq
      refine .inr ⟨heq, c', ?_⟩
      by_cases hec : c' = c
      · subst c'
        cases Option.some.inj (hmc'.symm.trans hmc)
        obtain ⟨L', hL', hin'⟩ := hin'
        refine ⟨M', Std.ExtTreeMap.getElem?_insert_self, L', ?_, hin'⟩
        dsimp only [M']
        rw [lookup_insert_ne hne]
        exact hL'
      · exact ⟨M'', (lookup_insert_ne hec).trans hmc', hin'⟩
  isplit
  · ipureintro
    intro c' M'' hc'
    by_cases hec : c' = c
    · subst c'
      rw [Std.ExtTreeMap.getElem?_insert_self] at hc'
      cases hc'
      obtain ⟨hin', hm⟩ := hc c M hmc
      refine ⟨hin', ?_⟩
      intro t' S hS
      dsimp only [M'] at hS
      by_cases he : t' = σₜ.snp
      · subst t'
        rw [Std.ExtTreeMap.getElem?_insert_self] at hS
        cases hS
        refine ⟨Nat.lt_succ_self _, ?_⟩
        intro l' hl'
        obtain ⟨i, hi, rfl⟩ := (seqLocSet_elem _ _ _).mp hl'
        exact retag_fnEntry_item_active _ _ _ _ _ _ _ _ _ _ _ hret i hi
      rw [lookup_insert_ne he] at hS
      obtain ⟨ht', hprot⟩ := hm t' S hS
      refine ⟨Nat.lt_succ_of_lt ht', ?_⟩
      intro l' hl'
      obtain ⟨s, pm', hs, hit, hpm⟩ := hprot l' hl'
      obtain ⟨s', hs', hi'⟩ :=
        retag_item_active_preserving _ _ _ _ _ _ _ _ _ _ _ _ hret l' s (.tagged t') c pm' hs hin' hit
      exact ⟨s', pm', hs', hi', hpm⟩
    · rw [lookup_insert_ne hec] at hc'
      obtain ⟨hin', hm⟩ := hc c' M'' hc'
      refine ⟨hin', ?_⟩
      intro t' S hS
      obtain ⟨ht', hprot⟩ := hm t' S hS
      refine ⟨Nat.lt_succ_of_lt ht', ?_⟩
      intro l' hl'
      obtain ⟨s, pm', hs, hit, hpm⟩ := hprot l' hl'
      obtain ⟨s', hs', hi'⟩ :=
        retag_item_active_preserving _ _ _ _ _ _ _ _ _ _ _ _ hret l' s (.tagged t') c' pm' hs hin' hit
      exact ⟨s', pm', hs', hi', hpm⟩
  isplit
  · ihave %hp := stateRel_get_pure $$ Hrel
    obtain ⟨hsst, hsnp, hsnc, hscs⟩ := hp
    have htn : ∀ l' : Loc, Mₜ[(nt, l')]? = none := by
      intro l'
      cases h : Mₜ[(nt, l')]? with
      | none => rfl
      | some _ =>
        have hm := htd nt l' (by rw [h]; rfl)
        rw [hnone] at hm
        contradiction
    have hsn : ∀ l' : Loc, Mₛ[(nt, l')]? = none := by
      intro l'
      cases h : Mₛ[(nt, l')]? with
      | none => rfl
      | some _ =>
        have hm := hsd nt l' (by rw [h]; rfl)
        rw [hnone] at hm
        contradiction
    ipureintro
    refine ⟨?_, ?_, ?_⟩
    · intro t tk' ht
      dsimp only
      by_cases hne : t = nt
      · subst t
        rw [Std.ExtTreeMap.getElem?_insert_self] at ht
        cases ht
        refine ⟨Nat.lt_succ_self _, by rw [hsnp]; exact Nat.lt_succ_self _, ?_, ?_, ?_⟩
        · intro l' sc hm
          rcases lookup_union_some_raw.mp hm with ha | ⟨_, ha⟩
          · obtain ⟨_, i, hi, rfl⟩ :=
              arrayTagMap_lookup2 _ _ _ _ _ (Option.isSome_iff_exists.mpr ⟨_, ha⟩)
            rw [arrayTagMap_lookup_Some _ _ _ _ hi] at ha
            have hi' := (show i < tsize T from hlt ▸ hi)
            exact locControlled_retag_ref σₜ c l ot T mutab α' .fnEntry i sc hf hret rfl hi' ((hst i hi').trans ha)
          · rw [htn] at ha
            contradiction
        · intro l' sc hm
          rcases lookup_union_some_raw.mp hm with ha | ⟨_, ha⟩
          · obtain ⟨_, i, hi, rfl⟩ :=
              arrayTagMap_lookup2 _ _ _ _ _ (Option.isSome_iff_exists.mpr ⟨_, ha⟩)
            rw [arrayTagMap_lookup_Some _ _ _ _ hi] at ha
            dsimp only [nt]
            rw [← hsnp]
            have hi' := (show i < tsize T from hls ▸ hi)
            exact locControlled_retag_ref σₛ c l ot T mutab α' .fnEntry i sc hf hr rfl hi' ((hss i hi').trans ha)
          · rw [hsn] at ha
            contradiction
        · refine domAgreeOnTag_union _ _ _ _ nt ?_ (domAgreeOnTag_not_elem _ _ _ htn hsn)
          exact domAgreeOnTag_arrayTagMap _ _ _ _ (hlt.trans hls.symm)
      · rw [lookup_insert_ne hne] at ht
        obtain ⟨hlt', hls', hct, hcs, hag⟩ := htag' _ _ ht
        refine ⟨Nat.lt_succ_of_lt hlt', Nat.lt_succ_of_lt hls', ?_, ?_, ?_⟩
        · intro l' sc hm
          rw [lookup_union, arrayTagMap_lookup_None _ _ _ _ (Ne.symm hne)] at hm
          refine locControlled_retag_update _ _ _ _ _ _ _ _ _ _ _ _ _ _ hwt hret ?_ hlt' (hct _ _ hm)
          intro he
          subst ot
          exact (Prod.mk.inj (Option.some.inj (ht.symm.trans hpublic))).1
        · intro l' sc hm
          rw [lookup_union, arrayTagMap_lookup_None _ _ _ _ (Ne.symm hne)] at hm
          refine locControlled_retag_update _ _ _ _ _ _ _ _ _ _ _ _ _ _ hws hr ?_ hls' (hcs _ _ hm)
          intro he
          subst ot
          exact (Prod.mk.inj (Option.some.inj (ht.symm.trans hpublic))).1
        · refine domAgreeOnTag_union _ _ _ _ _ ?_ hag
          exact domAgreeOnTag_not_elem _ _ _
            (arrayTagMap_lookup_None _ _ _ _ (Ne.symm hne)) (arrayTagMap_lookup_None _ _ _ _ (Ne.symm hne))
    · intro t l'
      rw [lookup_insert_isSome', lookup_union_isSome]
      exact Or.imp (fun h => (arrayTagMap_lookup2 _ _ _ _ _ h).1) (htd t l')
    · intro t l'
      rw [lookup_insert_isSome', lookup_union_isSome]
      exact Or.imp (fun h => (arrayTagMap_lookup2 _ _ _ _ _ h).1) (hsd t l')
  iframe %hws' %hwt'

@[rocq_alias simuliris.stacked_borrows.steps_opt.sim_retag_fnentry]
theorem sim_retag_fnentry (mutab : Mutability) (T : Ty) (lₜ lₛ : Loc) (c : CallId) (M : CallSet) (ot : Tag)
    (π : ThreadId) (Φ : Expr → Expr → IProp GF) :
    0 < tsize T →
    let pk := PointerKind.refPtr mutab
    let _pm := match mutab with | .mutable => Permission.unique | .immutable => .sharedReadOnly
    let tk := match mutab with | .mutable => TagKind.unq | .immutable => .pub
    (match mutab with | .immutable => isFreeze T = true | .mutable => True) →
    ⊢ scRel (.ptr lₜ ot) (.ptr lₛ ot) -∗ c @@ M -∗
      (∀ nt (vₜ vₛ : Value), let L := seqLocSet lₜ (tsize T)
        iprop(⌜vₜ.length = tsize T⌝ -∗ ⌜vₛ.length = tsize T⌝ -∗
        valueRel vₜ vₛ -∗ c @@ (M.insert nt L) -∗ nt $$ᵏ tk -∗ lₜ ↦t∗[tk]{nt} vₜ -∗ lₛ ↦s∗[tk]{nt} vₛ -∗
        (match mutab with
         | .mutable => iprop(True)
         | .immutable => scRel (.ptr lₜ (.tagged nt)) (.ptr lₛ (.tagged nt))) -∗
        simE Φ π (.val [.ptr lₜ (.tagged nt)]) (.val [.ptr lₛ (.tagged nt)]))) -∗
      simE Φ π (.retag (.val [.ptr lₜ ot]) (.val [.callId c]) pk T .fnEntry)
        (.retag (.val [.ptr lₛ ot]) (.val [.callId c]) pk T .fnEntry) := by
  intro hsize pk pm tk hf
  iintro #Hsc Hcid Hsim
  iapply sim_lift_base_step_both (Λ := borLang)
  dsimp only [stateInterp, sborGS_simulirisGS]
  iintro %Pₜ %Pₛ %σₜ %σₛ %pool %K ⟨⟨HPt, HPs, Hbor⟩, %hsafe⟩
  obtain ⟨hpool, hsafe⟩ := hsafe
  obtain ⟨c', ot', l', he₁, he₂, hc, hr⟩ :=
    pool_safe_implies (hi := safe_implies_retag Pₛ σₛ _ _ pk T .fnEntry) hsafe hpool
  simp only [List.cons.injEq, Scalar.ptr.injEq, Scalar.callId.injEq, _root_.and_true] at he₁ he₂
  obtain ⟨rfl, rfl⟩ := he₁
  subst c'
  ihave %hl : ⌜lₜ = lₛ⌝ $$ []
  · rw [scRel]
    icases Hsc with ⟨$, -⟩
  subst lₜ
  ihave %hp := borInterp_get_pure $$ Hbor
  have hrt : (retag σₜ.sst σₜ.snp σₜ.scs c lₛ ot .fnEntry pk T).isSome := by
    rw [← hp.1, ← hp.2.1, ← hp.2.2.2.1]
    exact hr
  imodintro
  isplitr
  · ipureintro
    obtain ⟨⟨⟨nt, α⟩, n⟩, he'⟩ := Option.isSome_iff_exists.mp hrt
    exact ⟨_, _, _, retag_base_step' Pₜ _ _ _ _ _ _ _ _ _ _ (hp.2.2.2.1 ▸ hc) he'⟩
  iintro %eₜ' %efsₜ %σₜ' %ht
  obtain ⟨nt, α', nxtp', hret, rfl, rfl, rfl, hc'⟩ := head_retag_inv _ _ _ _ _ _ _ _ _ _ _ ht
  have hrs : retag σₛ.sst σₛ.snp σₛ.scs c lₛ ot .fnEntry pk T = some ((nt, α'), nxtp') := by
    rw [hp.1, hp.2.1, hp.2.2.2.1]
    exact hret
  have hs := retag_base_step' Pₛ _ _ _ _ _ _ _ _ _ _ hc hrs
  obtain ⟨rfl, rfl⟩ := retag_change_ref_NZST _ _ _ _ _ _ _ _ _ _ _ _ hsize hrs
  ihave %hw := borInterp_get_stateWf $$ Hbor
  have hwt' : StateWf ⟨σₜ.shp, α', σₜ.scs, σₜ.snp.succ, σₜ.snc⟩ := by
    rw [← hp.2.1]
    exact base_step_wf _ _ _ _ _ _ ht hw.1
  imod borInterp_retag_fnentry _ _ _ _ _ _ _ _ _ hrs hf hwt'
    (base_step_wf _ _ _ _ _ _ hs hw.2) $$ Hsc Hcid Hbor with
      ⟨%vₜ, %vₛ, %hlt, %hls, Hv, Hcid, Htag, Ht, Hs, Hpub, Hbor⟩
  imodintro
  iexists Expr.val [.ptr lₛ (.tagged σₛ.snp)], ([] : List Expr), (⟨σₛ.shp, α', σₛ.scs, σₛ.snp.succ, σₛ.snc⟩ : State)
  isplitr
  · exact pure_intro hs
  rw [hp.2.1]
  iframe Hbor HPt HPs
  isplitl [Hsim Hv Hcid Htag Ht Hs Hpub]
  · iapply Hsim $$ %σₜ.snp %vₜ %vₛ %hlt %hls Hv Hcid Htag Ht Hs Hpub
  iapply bigSepL2_nil.mpr
  itrivial

@[rocq_alias simuliris.stacked_borrows.steps_opt.sim_protected_unprotectN]
theorem sim_protected_unprotectN (M : CallSet) (L : GSet Loc) (l : Loc) (c : CallId) (t : PtrId)
    (tk : TagKind) (vₜ vₛ : Value) (π : ThreadId) (Φ : Expr → Expr → IProp GF) (eₜ eₛ : Expr)
    (hl : ∀ i : Nat, i < vₜ.length → l +ₗ i ∈ L) (hL : M[t]? = some L) :
    ⊢ c @@ M -∗ t $$ᵏ tk -∗ l ↦t∗[tk]{t} vₜ -∗ l ↦s∗[tk]{t} vₛ -∗ valueRel vₜ vₛ -∗
      (c @@ (M.insert t (L \ seqLocSet l vₜ.length)) -∗ t $$ᵏ tk -∗
        l ↦t∗[tk]{t} vₜ -∗ l ↦s∗[tk]{t} vₛ -∗ simE Φ π eₜ eₛ) -∗ simE Φ π eₜ eₛ := by
  iintro Hc Htag Ht Hs #Hvrel Hsim
  iapply sim_updateSI (Λ := borLang)
  dsimp only [updateSI, stateInterp, sborGS_simulirisGS]
  iintro %Pₜ %σₜ %Pₛ %σₛ %pool ⟨HPt, HPs, Hbor⟩
  let L' := L \ seqLocSet l vₜ.length
  let M' := M.insert t L'
  ihave %hlen := valueRel_length $$ Hvrel
  ihave %hvs : ⌜∀ i : Nat, i < vₛ.length → σₛ.shp[l +ₗ i]? = vₛ[i]?⌝ $$ [Hbor Hs Htag Hc]
  · icases borInterp_readN_source_protected _ _ _ _ _ _ _ _
      (fun i hi => ⟨L, hL, hl i (hlen.symm ▸ hi)⟩) $$ Hbor Hs Htag Hc with ⟨%hv, -⟩
    exact pure_intro hv
  ihave %hvt : ⌜∀ i : Nat, i < vₜ.length → σₜ.shp[l +ₗ i]? = vₜ[i]?⌝ $$ [Hbor Ht Htag Hc]
  · icases borInterp_readN_target_protected _ _ _ _ _ _ _ _
      (fun i hi => ⟨L, hL, hl i hi⟩) $$ Hbor Ht Htag Hc with ⟨%hv, -⟩
    exact pure_intro hv
  unfold borInterp borAuth
  icases Hbor with ⟨%Mc, %Mt, %Mₜ, %Mₛ, ⟨Hca, Hta, Hta', Hsa'⟩, Htaint, Hpub, #Hrel, %hc, %htag, %hws, %hwt⟩
  dsimp only [callSetToken, callSetIs]
  ihave %hmc := ghost_map_lookup $$ Hca Hc
  imod ghost_map_update M' $$ Hca Hc with ⟨Hca, Hc⟩
  rw [partialMap_insert]
  imodintro
  iframe HPt HPs
  isplitr [Hsim Hc Ht Htag Hs]
  · iexists Mc.insert c M', Mt, Mₜ, Mₛ
    iframe Hca Hta Hta' Hsa' Htaint Hpub %htag %hws %hwt
    isplit
    · unfold stateRel
      icases Hrel with ⟨%hd, %hsst, %hsnp, %hsnc, %hscs, Hloc⟩
      iframe %hd %hsst %hsnp %hsnc %hscs
      iintro %l' %hl'
      icases Hloc $$ %l' %hl' with ⟨Hpl|%hp⟩
      · ileft
        iexact Hpl
      by_cases hm : l' ∈ seqLocSet l vₜ.length
      · obtain ⟨i, hi, rfl⟩ := (seqLocSet_elem _ _ _).mp hm
        ileft
        unfold pubLoc
        iintro %sc' %hsc'
        rw [hvt i hi] at hsc'
        iexists (vₛ !!! i)
        isplit
        · ipureintro
          have hi' : i < vₛ.length := hlen ▸ hi
          rw [hvs i hi']
          exact list_lookup_lookup_total vₛ i (by rw [List.getElem?_eq_getElem hi']; rfl)
        ihave Hsc := valueRel_lookup_total _ _ i (Int.ofNat_lt.mpr hi) $$ Hvrel
        rw [← list_lookup_total_correct _ _ _ hsc']
        iexact Hsc
      iright
      ipureintro
      obtain ⟨t', tk', htk', hsome, hpriv⟩ := hp
      refine ⟨t', tk', htk', hsome, ?_⟩
      rcases hpriv with h | ⟨h, c', M'', hmc', L'', hL'', hin⟩
      · exact .inl h
      refine .inr ⟨h, c', ?_⟩
      by_cases hec : c' = c
      · subst c'
        have hme := Option.some.inj (hmc'.symm.trans hmc)
        subst M''
        refine ⟨M', Std.ExtTreeMap.getElem?_insert_self, ?_⟩
        dsimp only [M']
        by_cases het : t' = t
        · subst t'
          have hle := Option.some.inj (hL''.symm.trans hL)
          subst L''
          exact ⟨L', Std.ExtTreeMap.getElem?_insert_self, LawfulSet.mem_diff.mpr ⟨hin, hm⟩⟩
        exact ⟨L'', (lookup_insert_ne het).trans hL'', hin⟩
      · exact ⟨M'', (lookup_insert_ne hec).trans hmc', L'', hL'', hin⟩
    ipureintro
    intro c' M'' hc'
    by_cases hec : c' = c
    · subst c'
      rw [Std.ExtTreeMap.getElem?_insert_self] at hc'
      cases hc'
      obtain ⟨hin', hm⟩ := hc c M hmc
      refine ⟨hin', ?_⟩
      intro t' L'' hS
      dsimp only [M'] at hS
      by_cases he : t' = t
      · subst t'
        rw [Std.ExtTreeMap.getElem?_insert_self] at hS
        cases hS
        obtain ⟨ht, hs⟩ := hm t L hL
        exact ⟨ht, fun l' hx => hs l' (LawfulSet.mem_diff.mp hx).1⟩
      exact hm _ _ ((lookup_insert_ne he).symm.trans hS)
    exact hc _ _ ((lookup_insert_ne hec).symm.trans hc')
  iapply Hsim $$ Hc Htag Ht Hs

@[rocq_alias simuliris.stacked_borrows.steps_opt.sim_protected_unprotect]
theorem sim_protected_unprotect (M : CallSet) (L : GSet Loc) (l : Loc) (c : CallId) (t : PtrId)
    (tk : TagKind) (scₜ scₛ : Scalar) (π : ThreadId) (Φ : Expr → Expr → IProp GF) (eₜ eₛ : Expr)
    (hin : l ∈ L) (hL : M[t]? = some L) :
    ⊢ c @@ M -∗ t $$ᵏ tk -∗ l ↦t[tk]{t} scₜ -∗ l ↦s[tk]{t} scₛ -∗ scRel scₜ scₛ -∗
      (c @@ (M.insert t (L \ {l})) -∗ t $$ᵏ tk -∗
        l ↦t[tk]{t} scₜ -∗ l ↦s[tk]{t} scₛ -∗ simE Φ π eₜ eₛ) -∗ simE Φ π eₜ eₛ := by
  iintro Hc Htag Ht Hs Hrel Hsim
  iapply sim_protected_unprotectN M L l c t tk [scₜ] [scₛ] π Φ eₜ eₛ _ hL $$
    Hc Htag [Ht] [Hs] [Hrel] [Hsim]
  · intro i hi
    have he : i = 0 := by simpa using hi
    rw [he, shiftLoc_zero_nat]
    exact hin
  · dsimp only [arrayTagTarget, arrayTag, heapViewTarget]
    iapply bigSepL_singleton.mpr
    rw [shiftLoc_zero_nat]
    iexact Ht
  · dsimp only [arrayTagSource, arrayTag, heapViewSource]
    iapply bigSepL_singleton.mpr
    rw [shiftLoc_zero_nat]
    iexact Hs
  · unfold valueRel
    iapply bigSepL2_singleton.mpr
    iexact Hrel
  · simp only [List.length_cons, List.length_nil, seqLocSet, shiftLoc_zero_nat, LawfulSet.union_empty_right,
      arrayTagTarget, arrayTagSource, arrayTag, bigSepL_singleton.to_eq, heapViewTarget, heapViewSource]
    iexact Hsim

@[rocq_alias simuliris.stacked_borrows.steps_opt.sim_remove_empty_calls]
theorem sim_remove_empty_calls (t : PtrId) (L : GSet Loc) (M : CallSet) (c : CallId) (eₜ eₛ : Expr)
    (π : ThreadId) (Φ : Expr → Expr → IProp GF) (hL : M[t]? = some L) (he : L = ∅) :
    ⊢ c @@ M -∗ (c @@ (M.erase t) -∗ simE Φ π eₜ eₛ) -∗ simE Φ π eₜ eₛ := by
  subst L
  iintro Hc Hsim
  iapply sim_updateSI (Λ := borLang)
  dsimp only [updateSI, stateInterp, sborGS_simulirisGS]
  iintro %Pₜ %σₜ %Pₛ %σₛ %pool ⟨HPt, HPs, Hbor⟩
  let M' := M.erase t
  unfold borInterp borAuth
  icases Hbor with ⟨%Mc, %Mt, %Mₜ, %Mₛ, ⟨Hca, Hta, Hta', Hsa'⟩, Htaint, Hpub, #Hrel, %hc, %htag, %hws, %hwt⟩
  dsimp only [callSetToken, callSetIs]
  ihave %hmc := ghost_map_lookup $$ Hca Hc
  imod ghost_map_update M' $$ Hca Hc with ⟨Hca, Hc⟩
  rw [partialMap_insert]
  imodintro
  iframe HPt HPs
  isplitr [Hsim Hc]
  · iexists Mc.insert c M', Mt, Mₜ, Mₛ
    iframe Hca Hta Hta' Hsa' Htaint Hpub %htag %hws %hwt
    isplit
    · unfold stateRel
      icases Hrel with ⟨%hd, %hsst, %hsnp, %hsnc, %hscs, Hloc⟩
      iframe %hd %hsst %hsnp %hsnc %hscs
      iintro %l' %hl'
      icases Hloc $$ %l' %hl' with ⟨Hpl|%hp⟩
      · ileft
        iexact Hpl
      iright
      ipureintro
      obtain ⟨t', tk', htk', hsome, hpriv⟩ := hp
      refine ⟨t', tk', htk', hsome, ?_⟩
      rcases hpriv with h | ⟨h, c', M'', hmc', L'', hL'', hin⟩
      · exact .inl h
      refine .inr ⟨h, c', ?_⟩
      by_cases hec : c' = c
      · subst c'
        have hme := Option.some.inj (hmc'.symm.trans hmc)
        subst M''
        refine ⟨M', Std.ExtTreeMap.getElem?_insert_self, ?_⟩
        dsimp only [M']
        by_cases het : t' = t
        · subst t'
          have hle := Option.some.inj (hL''.symm.trans hL)
          subst L''
          exact False.elim (LawfulSet.mem_empty hin)
        exact ⟨L'', (lookup_erase_ne het).trans hL'', hin⟩
      · exact ⟨M'', (lookup_insert_ne hec).trans hmc', L'', hL'', hin⟩
    ipureintro
    intro c' M'' hc'
    by_cases hec : c' = c
    · subst c'
      rw [Std.ExtTreeMap.getElem?_insert_self] at hc'
      cases hc'
      obtain ⟨hin', hm⟩ := hc c M hmc
      refine ⟨hin', ?_⟩
      intro t' L'' hS
      dsimp only [M'] at hS
      by_cases he : t' = t
      · subst t'
        rw [Std.ExtTreeMap.getElem?_erase_self] at hS
        contradiction
      exact hm _ _ ((lookup_erase_ne he).symm.trans hS)
    exact hc _ _ ((lookup_insert_ne hec).symm.trans hc')
  iapply Hsim $$ Hc

omit [SBorGS GF] in
@[rocq_alias simuliris.stacked_borrows.steps_opt.loc_controlled_write_unprotected]
theorem locControlled_write_unprotected (t t' : PtrId) (tk : TagKind) (n : Nat) (l l' : Loc)
    (σ : State) (v : Value) (M : TaggedHeap) (sc : Scalar) (hu : t = t' → tk = .unq)
    (hw : StateWf σ) (hlen : v.length = n)
    (hs : memoryWritten σ.sst σ.scs l (.tagged t) n = some σ.sst)
    (ho : ∀ i : Nat, i < n → BorStateOwn (l +ₗ i) t .unq σ)
    (hc : ∀ p x, M[(t', p)]? = some x → LocControlled p t' tk x σ)
    (hm : (arrayTagMap l t v ∪ₘ M)[(t', l')]? = some sc) :
    LocControlled l' t' tk sc ⟨writeMem l v σ.shp, σ.sst, σ.scs, σ.snp, σ.snc⟩ := by
  by_cases he : t = t'
  case neg =>
    rw [lookup_union, arrayTagMap_lookup_None _ _ _ _ he] at hm
    refine locControlled_write_update _ _ _ _ _ _ _ _ _ _ hw ?_ hs hlen (hc _ _ hm)
    exact fun h => False.elim (he (Tag.tagged.inj h.1))
  subst t'
  by_cases hin : l' ∈ seqLocSet l n
  · obtain ⟨i, hi, rfl⟩ := (seqLocSet_elem _ _ _).mp hin
    have hi' : i < v.length := hlen.symm ▸ hi
    have hget := list_lookup_lookup_total v i (by rw [List.getElem?_eq_getElem hi']; rfl)
    rw [lookup_union, arrayTagMap_lookup_Some _ _ _ _ hi', hget] at hm
    cases hm
    intro _
    refine ⟨?_, ((writeMem_lookup _ _ _).1 i hi').trans hget⟩
    rw [hu rfl]
    exact ho _ hi
  · have hn : (arrayTagMap l t v)[(t, l')]? = none := by
      apply arrayTagMap_lookup_None'
      exact fun i hi he => hin ((seqLocSet_elem _ _ _).mpr ⟨i, hlen ▸ hi, he.symm⟩)
    rw [lookup_union, hn] at hm
    refine locControlled_write_update _ _ _ _ _ _ _ _ _ _ hw ?_ hs hlen (hc _ _ hm)
    rintro ⟨_, i, he, hi⟩
    exact False.elim (hin ((seqLocSet_elem _ _ _).mpr ⟨i, hi, he⟩))

@[rocq_alias simuliris.stacked_borrows.steps_opt.sim_write_unique_unprotected]
theorem sim_write_unique_unprotected (π : ThreadId) (l : Loc) (t : PtrId) (T : Ty)
    (vₜ vₛ vₜ' vₛ' : Value) (Φ : Expr → Expr → IProp GF)
    (hlt₀ : vₜ.length = tsize T) (hls₀ : vₛ.length = tsize T) :
    ⊢ t $$ᵏ .unq -∗ l ↦t∗[.unq]{t} vₜ -∗ l ↦s∗[.unq]{t} vₛ -∗ valueRel vₜ' vₛ' -∗
      (t $$ᵏ .unq -∗ l ↦t∗[.unq]{t} vₜ' -∗ l ↦s∗[.unq]{t} vₛ' -∗
        simE Φ π (.val [.poison]) (.val [.poison])) -∗
      simE Φ π (.write (.place l (.tagged t) T) (.val vₜ')) (.write (.place l (.tagged t) T) (.val vₛ')) := by
  iintro Htag Ht Hs #Hv Hsim
  iapply sim_lift_base_step_both (Λ := borLang)
  dsimp only [stateInterp, sborGS_simulirisGS]
  iintro %Pₜ %Pₛ %σₜ %σₛ %pool %K ⟨⟨HPt, HPs, Hbor⟩, %hsafe⟩
  ihave %hct := borInterp_readN_target $$ Hbor Ht Htag
  ihave %hcs := borInterp_readN_source $$ Hbor Hs Htag
  imodintro
  obtain ⟨hpool, hsafe⟩ := hsafe
  obtain ⟨hrs, hstack, hls⟩ := pool_safe_implies
    (hi := safe_implies_write Pₛ σₛ l (.tagged t) T vₛ') hsafe hpool
  obtain ⟨α', hss⟩ := Option.isSome_iff_exists.mp hstack
  ihave %hlt := valueRel_length $$ Hv
  ihave %hp := borInterp_get_pure $$ Hbor
  obtain ⟨hsst, hsnp, hsnc, hscs, hws, hwt, hd⟩ := hp
  have hown : ∀ i : Nat, i < vₛ.length →
      BorStateOwn (l +ₗ i) t .unq σₛ ∧ BorStateOwn (l +ₗ i) t .unq σₜ := by
    intro i hi
    have hp : BorStatePre (l +ₗ i) t .unq σₛ := by
      obtain ⟨stk, stk', hs, _, ha⟩ := (forEach_lookup_case_2 _ _ _ _ _ hss).1 i (by omega)
      obtain ⟨⟨_, _⟩, hac, _⟩ := Option.bind_eq_some_iff.mp ha
      obtain ⟨⟨pm, tg, pro⟩, hit, he, hpm⟩ := access1_in_stack _ _ _ _ _ _ hac
      dsimp only at he
      subst tg
      exact ⟨stk, pm, pro, hs, hit, hpm⟩
    have ho := (hcs i hi hp).1
    refine ⟨ho, ?_⟩
    obtain ⟨stk, hstk, h⟩ := ho
    exact ⟨stk, by rw [← hsst]; exact hstk, h⟩
  have he : α' = σₛ.sst := by
    refine Option.some.inj (hss.symm.trans (memoryWritten_access1 _ _ _ _ _ ?_))
    intro i hi
    have ho := (hown i (by omega)).1
    have ⟨stk, hstk, _⟩ := ho
    exact ⟨stk, hstk, borStateOwn_access1_write _ _ _ _ _ (.inr rfl) ho hstk⟩
  subst α'
  isplitr
  · ipureintro
    refine ⟨_, _, _, write_base_step' Pₜ σₜ _ _ _ vₜ' σₛ.sst (hlt.trans hls) ?_ ?_⟩
    · rw [← hd]
      intro n hn
      exact hrs _ (by omega)
    · rw [← hsst, ← hscs]
      exact hss
  iintro %eₜ' %efsₜ %σₜ' %ht
  obtain ⟨α₀, rfl, rfl, rfl, _, hin, hst⟩ := head_write_inv _ _ _ _ _ _ _ _ _ ht
  have he : α₀ = σₛ.sst := by
    rw [← hsst, ← hscs] at hst
    exact Option.some.inj (hst.symm.trans hss)
  subst α₀
  unfold borInterp borAuth
  icases Hbor with ⟨%Mc, %Mt, %Mₜ, %Mₛ, ⟨Hc, Hta, Hta', Hsa'⟩, Htaint, Hpub, #Hrel, %hc, %htag, -, -⟩
  dsimp only [arrayTagTarget, arrayTagSource, arrayTag, tagToken, tkToFrac]
  imod ghostMap_arrayTag_update _ _ _ vₜ' t l (by omega) $$ Hta' Ht with ⟨Ht, Hta'⟩
  imod ghostMap_arrayTag_update _ _ _ vₛ' t l (by omega) $$ Hsa' Hs with ⟨Hs, Hsa'⟩
  ihave %hlook := tkmap_lookup $$ Hta Htag
  imodintro
  let σₛ' : State := ⟨writeMem l vₛ' σₛ.shp, σₛ.sst, σₛ.scs, σₛ.snp, σₛ.snc⟩
  have hs : BaseStep Pₛ (.write (.place l (.tagged t) T) (.val vₛ')) σₛ (.val [.poison]) σₛ' [] := by
    refine write_base_step' _ _ _ _ _ _ _ hls ?_ hss
    intro i hi
    rw [hd]
    exact hin i (by omega)
  iexists Expr.val [.poison], ([] : List Expr), σₛ'
  isplitr
  · exact pure_intro hs
  iframe HPt HPs
  isplitr [Hsim Hs Ht Htag]
  rotate_left
  · isplitl [Hsim Hs Ht Htag]
    · iapply Hsim $$ Htag Ht Hs
    iapply bigSepL2_nil.mpr
    itrivial
  iexists Mc, Mt, (arrayTagMap l t vₜ' ∪ₘ Mₜ), (arrayTagMap l t vₛ' ∪ₘ Mₛ)
  iframe Hc Hta Hta' Hsa'
  isplitl [Htaint]
  · iapply tagTaintedInterp_taggedSublist σₛ σₛ' (Nat.le_refl _) $$ Htaint
    intro l stk' he
    obtain ⟨stk, hs', hsub, _⟩ := forEach_access1 _ _ _ _ _ _ _ hss _ _ he
    exact ⟨stk, hs', hsub⟩
  isplitl [Hpub]
  · iapply pubCidInterp_preserve_sub $$ Hpub
    · exact fun _ h => h
    · exact fun _ h => h
    · rfl
    · rfl
  isplit
  · unfold stateRel
    dsimp only [σₛ']
    isplit
    · ipureintro
      rw [writeMem_dom _ _ _ hrs, writeMem_dom _ _ _ hin, hd]
    isplit
    · exact pure_intro rfl
    iframe %hsnp %hsnc %hscs
    icases Hrel with ⟨-, -, -, -, -, Hstate⟩
    iintro %l' %hl
    obtain ⟨heq, heq'⟩ := writeMem_lookup l vₛ' σₛ.shp
    rcases writeMem_lookup_case l vₜ' σₜ.shp l' with ⟨i, hi, rfl, hwrite⟩ | ⟨hi, hwrite⟩
    · ileft
      unfold pubLoc
      iintro %scₜ %hsc
      dsimp only at hsc
      rw [hwrite] at hsc
      have hi' : i < vₛ'.length := hlt ▸ hi
      iexists (vₛ' !!! i)
      rw [← list_lookup_total_correct _ _ _ hsc]
      isplit
      · ipureintro
        exact (heq _ hi').trans (list_lookup_lookup_total _ _ (by rw [List.getElem?_eq_getElem hi']; rfl))
      · iapply valueRel_lookup_total vₜ' vₛ' i (Int.ofNat_lt.mpr hi) $$ Hv
    · rw [hwrite] at hl
      icases Hstate $$ %l' %hl with ⟨Hpl|Hpr⟩
      · ileft
        have hs' := heq' l' (fun i h => hi i (by omega))
        simp only [pubLoc, hwrite, hs']
        iexact Hpl
      · iright
        icases Hpr with ⟨%t', %hp⟩
        ipureintro
        obtain ⟨tk, he, hm, ht'⟩ := hp
        exact ⟨t', tk, he, lookup_union_isSome.mpr (.inr hm), ht'⟩
  isplit
  · ipureintro
    intro c M hm
    obtain ⟨hin, hprot⟩ := hc c M hm
    refine ⟨hin, ?_⟩
    intro t L hl
    obtain ⟨hlt, hL⟩ := hprot t L hl
    refine ⟨hlt, ?_⟩
    intro l hi
    obtain ⟨stk, pm, he, hit, hpm⟩ := hL l hi
    obtain ⟨stk', he', ha⟩ := forEach_access1_activePreserving _ _ _ _ _ _ _ hst l stk he
    exact ⟨stk', pm, he', ha _ _ _ hin hit, hpm⟩
  isplit
  · ipureintro
    obtain ⟨htag, htd, hsd⟩ := htag
    refine ⟨?_, ?_, ?_⟩
    · intro t' tk he
      obtain ⟨hlt', hls', hct', hcs', hag⟩ := htag _ _ he
      refine ⟨hlt', hls', ?_, ?_, ?_⟩
      · intro l' sc hl
        rw [hsst]
        refine locControlled_write_unprotected _ _ _ (tsize T) _ _ σₜ _ _ _ ?_ hwt
          (hlt.trans hls) ?_ (fun i hi => (hown i (by omega)).2) hct' hl
        · intro heq
          subst t'
          exact (Prod.mk.inj (Option.some.inj (he.symm.trans hlook))).1
        · rw [← hsst, ← hscs]
          exact hss
      · intro l' sc hl
        refine locControlled_write_unprotected _ _ _ (tsize T) _ _ σₛ _ _ _ ?_ hws
          hls hss (fun i hi => (hown i (by omega)).1) hcs' hl
        intro heq
        subst t'
        exact (Prod.mk.inj (Option.some.inj (he.symm.trans hlook))).1
      · refine domAgreeOnTag_union _ _ _ _ _ ?_ hag
        by_cases heq : t' = t
        · subst t'
          exact domAgreeOnTag_arrayTagMap _ _ _ _ hlt
        · exact domAgreeOnTag_not_elem _ _ _
            (arrayTagMap_lookup_None _ _ _ _ (Ne.symm heq)) (arrayTagMap_lookup_None _ _ _ _ (Ne.symm heq))
    · intro t' l' hm
      rcases lookup_union_isSome.mp hm with ha | ha
      · obtain ⟨rfl, _⟩ := arrayTagMap_lookup1 _ _ _ _ _ ha
        rw [hlook]; rfl
      · exact htd _ _ ha
    · intro t' l' hm
      rcases lookup_union_isSome.mp hm with ha | ha
      · obtain ⟨rfl, _⟩ := arrayTagMap_lookup1 _ _ _ _ _ ha
        rw [hlook]; rfl
      · exact hsd _ _ ha
  isplit
  · exact pure_intro (base_step_wf _ _ _ _ _ _ hs hws)
  · exact pure_intro (base_step_wf _ _ _ _ _ _ ht hwt)

@[rocq_alias simuliris.stacked_borrows.steps_opt.target_write_local]
theorem target_write_local (vₜ vₜ' : Value) (T : Ty) (l : Loc) (t : PtrId)
    (Ψ : Expr → IProp GF) (hlen : vₜ.length = tsize T) (hlen' : vₜ'.length = tsize T) :
    ⊢ t $$ᵏ .local_ -∗ l ↦t∗[.local_]{t} vₜ -∗
      (l ↦t∗[.local_]{t} vₜ' -∗ t $$ᵏ .local_ -∗ targetRed (Λ := borLang) (.val [.poison]) Ψ) -∗
      targetRed (Λ := borLang) (.write (.place l (.tagged t) T) (.val vₜ')) Ψ := by
  iintro Htag Ht Hsim
  iapply targetRed_lift_base_step (Λ := borLang)
  dsimp only [stateInterp, sborGS_simulirisGS]
  iintro %Pₜ %σₜ %Pₛ %σₛ %pool ⟨HPt, HPs, Hbor⟩
  ihave %hp : ⌜(∀ i : Nat, i < vₜ.length → σₜ.shp[l +ₗ i]? = vₜ[i]?) ∧
      ∀ i : Nat, i < vₜ.length → BorStateOwn (l +ₗ i) t .local_ σₜ⌝ $$ [Hbor Ht Htag]
  · icases borInterp_readN_target_local $$
      Hbor Ht Htag with ⟨%hd, %ho⟩
    exact pure_intro ⟨hd, ho⟩
  obtain ⟨hd, ho⟩ := hp
  imod borInterp_writeN_target_local _ _ _ _ _ vₜ' $$
    Hbor Ht Htag %(hlen'.trans hlen.symm) with ⟨Hbor, Ht, Htag⟩
  imodintro
  rw [hlen] at hd ho
  ihave %hw := borInterp_get_stateWf $$ Hbor
  have heq : memoryWritten σₜ.sst σₜ.scs l (.tagged t) (tsize T) = some σₜ.sst := by
    apply memoryWritten_access1
    intro i hi
    have h := ho i hi
    exact ⟨_, h, borStateOwn_access1_write _ _ _ _ _ (.inl rfl) h h⟩
  isplitr
  · ipureintro
    refine ⟨_, _, _, write_base_step' Pₜ σₜ l _ T vₜ' _ hlen' ?_ heq⟩
    intro i hi
    rw [mem_dom, hd i hi, List.getElem?_eq_getElem (show i < vₜ.length by omega)]
    rfl
  iintro %e' %efs %σ' %ht
  obtain ⟨α', rfl, rfl, rfl, _, _, hwrit⟩ := head_write_inv _ _ _ _ _ _ _ _ _ ht
  have he := Option.some.inj (hwrit.symm.trans heq)
  subst α'
  imodintro
  isplitr
  · exact pure_intro rfl
  iframe HPt HPs
  isplitl [Hbor]
  · dsimp only [stateUpdMem]
    iexact Hbor
  iapply Hsim $$ Ht Htag

@[rocq_alias simuliris.stacked_borrows.steps_opt.source_write_local]
theorem source_write_local (vₛ vₛ' : Value) (T : Ty) (l : Loc) (t : PtrId)
    (Ψ : Expr → IProp GF) (π : ThreadId) (hlen : vₛ.length = tsize T) (hlen' : vₛ'.length = tsize T) :
    ⊢ t $$ᵏ .local_ -∗ l ↦s∗[.local_]{t} vₛ -∗
      (l ↦s∗[.local_]{t} vₛ' -∗ t $$ᵏ .local_ -∗ sourceRed (Λ := borLang) (.val [.poison]) π Ψ) -∗
      sourceRed (Λ := borLang) (.write (.place l (.tagged t) T) (.val vₛ')) π Ψ := by
  iintro Htag Hs Hsim
  iapply sourceRed_lift_base_step (Λ := borLang)
  dsimp only [stateInterp, sborGS_simulirisGS]
  iintro %Pₜ %σₜ %Pₛ %σₛ %pool %K ⟨⟨HPt, HPs, Hbor⟩, -⟩
  ihave %hp : ⌜(∀ i : Nat, i < vₛ.length → σₛ.shp[l +ₗ i]? = vₛ[i]?) ∧
      ∀ i : Nat, i < vₛ.length → BorStateOwn (l +ₗ i) t .local_ σₛ⌝ $$ [Hbor Hs Htag]
  · icases borInterp_readN_source_local $$
      Hbor Hs Htag with ⟨%hd, %ho⟩
    exact pure_intro ⟨hd, ho⟩
  obtain ⟨hd, ho⟩ := hp
  imod borInterp_writeN_source_local _ _ _ _ _ vₛ' $$
    Hbor Hs Htag %(hlen'.trans hlen.symm) with ⟨Hbor, Hs, Htag⟩
  imodintro
  rw [hlen] at hd ho
  ihave %hw := borInterp_get_stateWf $$ Hbor
  have heq : memoryWritten σₛ.sst σₛ.scs l (.tagged t) (tsize T) = some σₛ.sst := by
    apply memoryWritten_access1
    intro i hi
    have h := ho i hi
    exact ⟨_, h, borStateOwn_access1_write _ _ _ _ _ (.inl rfl) h h⟩
  iexists Expr.val [.poison], stateUpdMem (writeMem l vₛ') σₛ
  isplitr
  · ipureintro
    refine write_base_step' Pₛ σₛ l _ T vₛ' _ hlen' ?_ heq
    intro i hi
    rw [mem_dom, hd i hi, List.getElem?_eq_getElem (show i < vₛ.length by omega)]
    rfl
  imodintro
  iframe HPt HPs
  isplitl [Hbor]
  · iexact Hbor
  iapply Hsim $$ Hs Htag

@[rocq_alias simuliris.stacked_borrows.steps_opt.target_write_protected]
theorem target_write_protected (vₜ vₜ' : Value) (T : Ty) (l : Loc) (t : PtrId) (c : CallId) (M : CallSet)
    (Ψ : Expr → IProp GF) (hlen : vₜ.length = tsize T) (hlen' : vₜ'.length = tsize T)
    (hin : ∀ i : Nat, i < tsize T → CallSetIn M t (l +ₗ i)) :
    ⊢ c @@ M -∗ t $$ᵏ .unq -∗ l ↦t∗[.unq]{t} vₜ -∗
      (l ↦t∗[.unq]{t} vₜ' -∗ c @@ M -∗ t $$ᵏ .unq -∗ targetRed (Λ := borLang) (.val [.poison]) Ψ) -∗
      targetRed (Λ := borLang) (.write (.place l (.tagged t) T) (.val vₜ')) Ψ := by
  iintro Hc Htag Ht Hsim
  iapply targetRed_lift_base_step (Λ := borLang)
  dsimp only [stateInterp, sborGS_simulirisGS]
  iintro %Pₜ %σₜ %Pₛ %σₛ %pool ⟨HPt, HPs, Hbor⟩
  ihave %hp : ⌜(∀ i : Nat, i < vₜ.length → σₜ.shp[l +ₗ i]? = vₜ[i]?) ∧
      ∀ i : Nat, i < vₜ.length → BorStateOwn (l +ₗ i) t .unq σₜ⌝ $$ [Hbor Ht Htag Hc]
  · icases borInterp_readN_target_protected _ _ _ _ _ _ _ _ (by rw [hlen]; exact hin) $$
      Hbor Ht Htag Hc with ⟨%hd, %ho⟩
    exact pure_intro ⟨hd, ho⟩
  obtain ⟨hd, ho⟩ := hp
  imod borInterp_writeN_target_protected _ _ _ _ _ vₜ' _ _ (by rw [hlen]; exact hin) $$
    Hbor Ht Htag Hc %(hlen'.trans hlen.symm) with ⟨Hbor, Ht, Hc, Htag⟩
  imodintro
  rw [hlen] at hd ho
  ihave %hw := borInterp_get_stateWf $$ Hbor
  have heq : memoryWritten σₜ.sst σₜ.scs l (.tagged t) (tsize T) = some σₜ.sst := by
    apply memoryWritten_access1
    intro i hi
    have h := ho i hi
    obtain ⟨stk, hs⟩ := borStateOwn_some_stack _ _ _ _ h
    exact ⟨stk, hs, borStateOwn_access1_write _ _ _ _ _ (.inr rfl) h hs⟩
  isplitr
  · ipureintro
    refine ⟨_, _, _, write_base_step' Pₜ σₜ l _ T vₜ' _ hlen' ?_ heq⟩
    intro i hi
    rw [mem_dom, hd i hi, List.getElem?_eq_getElem (show i < vₜ.length by omega)]
    rfl
  iintro %e' %efs %σ' %ht
  obtain ⟨α', rfl, rfl, rfl, _, _, hwrit⟩ := head_write_inv _ _ _ _ _ _ _ _ _ ht
  have he := Option.some.inj (hwrit.symm.trans heq)
  subst α'
  imodintro
  isplitr
  · exact pure_intro rfl
  iframe HPt HPs
  isplitl [Hbor]
  · dsimp only [stateUpdMem]
    iexact Hbor
  iapply Hsim $$ Ht Hc Htag

@[rocq_alias simuliris.stacked_borrows.steps_opt.source_write_protected]
theorem source_write_protected (vₛ vₛ' : Value) (T : Ty) (l : Loc) (t : PtrId)
    (Ψ : Expr → IProp GF) (c : CallId) (M : CallSet) (π : ThreadId) (hlen : vₛ.length = tsize T) (hlen' : vₛ'.length = tsize T)
    (hin : ∀ i : Nat, i < tsize T → CallSetIn M t (l +ₗ i)) :
    ⊢ c @@ M -∗ t $$ᵏ .unq -∗ l ↦s∗[.unq]{t} vₛ -∗
      (l ↦s∗[.unq]{t} vₛ' -∗ c @@ M -∗ t $$ᵏ .unq -∗ sourceRed (Λ := borLang) (.val [.poison]) π Ψ) -∗
      sourceRed (Λ := borLang) (.write (.place l (.tagged t) T) (.val vₛ')) π Ψ := by
  iintro Hc Htag Hs Hsim
  iapply sourceRed_lift_base_step (Λ := borLang)
  dsimp only [stateInterp, sborGS_simulirisGS]
  iintro %Pₜ %σₜ %Pₛ %σₛ %pool %K ⟨⟨HPt, HPs, Hbor⟩, -⟩
  ihave %hp : ⌜(∀ i : Nat, i < vₛ.length → σₛ.shp[l +ₗ i]? = vₛ[i]?) ∧
      ∀ i : Nat, i < vₛ.length → BorStateOwn (l +ₗ i) t .unq σₛ⌝ $$ [Hbor Hs Htag Hc]
  · icases borInterp_readN_source_protected _ _ _ _ _ _ _ _ (by rw [hlen]; exact hin) $$
      Hbor Hs Htag Hc with ⟨%hd, %ho⟩
    exact pure_intro ⟨hd, ho⟩
  obtain ⟨hd, ho⟩ := hp
  imod borInterp_writeN_source_protected _ _ _ _ _ vₛ' _ _ (by rw [hlen]; exact hin) $$
    Hbor Hs Htag Hc %(hlen'.trans hlen.symm) with ⟨Hbor, Hs, Hc, Htag⟩
  imodintro
  rw [hlen] at hd ho
  ihave %hw := borInterp_get_stateWf $$ Hbor
  have heq : memoryWritten σₛ.sst σₛ.scs l (.tagged t) (tsize T) = some σₛ.sst := by
    apply memoryWritten_access1
    intro i hi
    have h := ho i hi
    obtain ⟨stk, hs⟩ := borStateOwn_some_stack _ _ _ _ h
    exact ⟨stk, hs, borStateOwn_access1_write _ _ _ _ _ (.inr rfl) h hs⟩
  iexists Expr.val [.poison], stateUpdMem (writeMem l vₛ') σₛ
  isplitr
  · ipureintro
    refine write_base_step' Pₛ σₛ l _ T vₛ' _ hlen' ?_ heq
    intro i hi
    rw [mem_dom, hd i hi, List.getElem?_eq_getElem (show i < vₛ.length by omega)]
    rfl
  imodintro
  iframe HPt HPs
  isplitl [Hbor]
  · iexact Hbor
  iapply Hsim $$ Hs Hc Htag

@[rocq_alias simuliris.stacked_borrows.steps_opt.target_copy_local]
theorem target_copy_local (vₜ : Value) (T : Ty) (l : Loc) (t : PtrId)
    (Ψ : Expr → IProp GF) (hlen : vₜ.length = tsize T) :
    ⊢ t $$ᵏ .local_ -∗ l ↦t∗[.local_]{t} vₜ -∗
      (l ↦t∗[.local_]{t} vₜ -∗ t $$ᵏ .local_ -∗ targetRed (Λ := borLang) (.val vₜ) Ψ) -∗
      targetRed (Λ := borLang) (.copy (.place l (.tagged t) T)) Ψ := by
  iintro Htag Ht Hsim
  iapply targetRed_lift_base_step (Λ := borLang)
  dsimp only [stateInterp, sborGS_simulirisGS]
  iintro %Pₜ %σₜ %Pₛ %σₛ %pool ⟨HPt, HPs, Hbor⟩
  imodintro
  ihave %hp : ⌜(∀ i : Nat, i < vₜ.length → σₜ.shp[l +ₗ i]? = vₜ[i]?) ∧
      ∀ i : Nat, i < vₜ.length → BorStateOwn (l +ₗ i) t .local_ σₜ⌝ $$ [Hbor Ht Htag]
  · icases borInterp_readN_target_local $$
      Hbor Ht Htag with ⟨%hd, %ho⟩
    exact pure_intro ⟨hd, ho⟩
  obtain ⟨hd, ho⟩ := hp
  rw [hlen] at hd ho
  have hread := readMem_values' _ _ _ _ hlen hd
  ihave %hw := borInterp_get_stateWf $$ Hbor
  have heq : memoryRead σₜ.sst σₜ.scs l (.tagged t) (tsize T) = some σₜ.sst := by
    apply memoryRead_access1
    intro i hi
    have h := ho i hi
    exact ⟨_, h, borStateOwn_access1_read _ _ _ _ _ h h⟩
  isplitr
  · exact pure_intro ⟨_, _, _, copy_base_step' Pₜ σₜ l _ T _ _ hw.1 hread heq⟩
  iintro %e' %efs %σ' %hh
  obtain ⟨rfl, hcases⟩ := head_copy_inv _ _ _ _ _ _ _ _ hh
  dsimp only [ofResult_val] at hcases
  rcases hcases with ⟨v', α', hr, ha, rfl, rfl⟩ | ⟨_, hf, _⟩
  case inr => rw [heq] at hf; contradiction
  have hv := Option.some.inj (hr.symm.trans hread)
  have he := Option.some.inj (ha.symm.trans heq)
  subst v' α'
  imodintro
  isplitr
  · exact pure_intro rfl
  iframe HPt HPs
  isplitl [Hbor]
  · iexact Hbor
  iapply Hsim $$ Ht Htag

@[rocq_alias simuliris.stacked_borrows.steps_opt.source_copy_local]
theorem source_copy_local (vₛ : Value) (T : Ty) (l : Loc) (t : PtrId)
    (Ψ : Expr → IProp GF) (π : ThreadId) (hlen : vₛ.length = tsize T) :
    ⊢ t $$ᵏ .local_ -∗ l ↦s∗[.local_]{t} vₛ -∗
      (l ↦s∗[.local_]{t} vₛ -∗ t $$ᵏ .local_ -∗ sourceRed (Λ := borLang) (.val vₛ) π Ψ) -∗
      sourceRed (Λ := borLang) (.copy (.place l (.tagged t) T)) π Ψ := by
  iintro Htag Hs Hsim
  iapply sourceRed_lift_base_step (Λ := borLang)
  dsimp only [stateInterp, sborGS_simulirisGS]
  iintro %Pₜ %σₜ %Pₛ %σₛ %pool %K ⟨⟨HPt, HPs, Hbor⟩, -⟩
  imodintro
  ihave %hw := borInterp_get_stateWf $$ Hbor
  ihave %hp : ⌜(∀ i : Nat, i < vₛ.length → σₛ.shp[l +ₗ i]? = vₛ[i]?) ∧
      ∀ i : Nat, i < vₛ.length → BorStateOwn (l +ₗ i) t .local_ σₛ⌝ $$ [Hbor Hs Htag]
  · icases borInterp_readN_source_local $$
      Hbor Hs Htag with ⟨%hd, %ho⟩
    exact pure_intro ⟨hd, ho⟩
  obtain ⟨hd, ho⟩ := hp
  rw [hlen] at hd ho
  have hread := readMem_values' _ _ _ _ hlen hd
  have heq : memoryRead σₛ.sst σₛ.scs l (.tagged t) (tsize T) = some σₛ.sst := by
    apply memoryRead_access1
    intro i hi
    have h := ho i hi
    exact ⟨_, h, borStateOwn_access1_read _ _ _ _ _ h h⟩
  have hred : BaseReducible (Λ := borLang) Pₛ (.copy (.place l (.tagged t) T)) σₛ :=
    ⟨_, _, _, copy_base_step' Pₛ σₛ l _ T _ _ hw.2 hread heq⟩
  obtain ⟨e', σ', efs, hh⟩ := hred
  iexists e', σ'
  obtain ⟨rfl, hcases⟩ := head_copy_inv _ _ _ _ _ _ _ _ hh
  dsimp only [ofResult_val] at hcases
  rcases hcases with ⟨v', α', hr, ha, rfl, rfl⟩ | ⟨_, hf, _⟩
  case inr => rw [heq] at hf; contradiction
  have hv := Option.some.inj (hr.symm.trans hread)
  have he := Option.some.inj (ha.symm.trans heq)
  subst v' α'
  isplitr
  · exact pure_intro hh
  imodintro
  iframe HPt HPs
  isplitl [Hbor]
  · iexact Hbor
  iapply Hsim $$ Hs Htag

@[rocq_alias simuliris.stacked_borrows.steps_opt.target_copy_protected]
theorem target_copy_protected (vₜ : Value) (T : Ty) (l : Loc) (t : PtrId) (tk : TagKind)
    (Ψ : Expr → IProp GF) (c : CallId) (M : CallSet) (hlen : vₜ.length = tsize T)
    (hin : ∀ i : Nat, i < tsize T → CallSetIn M t (l +ₗ i)) :
    ⊢ c @@ M -∗ t $$ᵏ tk -∗ l ↦t∗[tk]{t} vₜ -∗
      (l ↦t∗[tk]{t} vₜ -∗ c @@ M -∗ t $$ᵏ tk -∗ targetRed (Λ := borLang) (.val vₜ) Ψ) -∗
      targetRed (Λ := borLang) (.copy (.place l (.tagged t) T)) Ψ := by
  iintro Hc Htag Ht Hsim
  iapply targetRed_lift_base_step (Λ := borLang)
  dsimp only [stateInterp, sborGS_simulirisGS]
  iintro %Pₜ %σₜ %Pₛ %σₛ %pool ⟨HPt, HPs, Hbor⟩
  imodintro
  ihave %hp : ⌜(∀ i : Nat, i < vₜ.length → σₜ.shp[l +ₗ i]? = vₜ[i]?) ∧
      ∀ i : Nat, i < vₜ.length → BorStateOwn (l +ₗ i) t tk σₜ⌝ $$ [Hbor Ht Htag Hc]
  · icases borInterp_readN_target_protected _ _ _ _ _ _ _ _ (by rw [hlen]; exact hin) $$
      Hbor Ht Htag Hc with ⟨%hd, %ho⟩
    exact pure_intro ⟨hd, ho⟩
  obtain ⟨hd, ho⟩ := hp
  rw [hlen] at hd ho
  have hread := readMem_values' _ _ _ _ hlen hd
  ihave %hw := borInterp_get_stateWf $$ Hbor
  have heq : memoryRead σₜ.sst σₜ.scs l (.tagged t) (tsize T) = some σₜ.sst := by
    apply memoryRead_access1
    intro i hi
    have h := ho i hi
    obtain ⟨stk, hs⟩ := borStateOwn_some_stack _ _ _ _ h
    exact ⟨stk, hs, borStateOwn_access1_read _ _ _ _ _ h hs⟩
  isplitr
  · exact pure_intro ⟨_, _, _, copy_base_step' Pₜ σₜ l _ T _ _ hw.1 (readMem_values' _ _ _ _ hlen hd) heq⟩
  iintro %e' %efs %σ' %hh
  obtain ⟨rfl, hcases⟩ := head_copy_inv _ _ _ _ _ _ _ _ hh
  dsimp only [ofResult_val] at hcases
  rcases hcases with ⟨v', α', hr, ha, rfl, rfl⟩ | ⟨_, hf, _⟩
  case inr => rw [heq] at hf; contradiction
  have hv := Option.some.inj (hr.symm.trans hread)
  have he := Option.some.inj (ha.symm.trans heq)
  subst v' α'
  imodintro
  isplitr
  · exact pure_intro rfl
  iframe HPt HPs
  isplitl [Hbor]
  · iexact Hbor
  iapply Hsim $$ Ht Hc Htag

@[rocq_alias simuliris.stacked_borrows.steps_opt.source_copy_protected]
theorem source_copy_protected (vₛ : Value) (T : Ty) (l : Loc) (t : PtrId) (tk : TagKind)
    (Ψ : Expr → IProp GF) (c : CallId) (M : CallSet) (π : ThreadId) (hlen : vₛ.length = tsize T)
    (hin : ∀ i : Nat, i < tsize T → CallSetIn M t (l +ₗ i)) :
    ⊢ c @@ M -∗ t $$ᵏ tk -∗ l ↦s∗[tk]{t} vₛ -∗
      (l ↦s∗[tk]{t} vₛ -∗ c @@ M -∗ t $$ᵏ tk -∗ sourceRed (Λ := borLang) (.val vₛ) π Ψ) -∗
      sourceRed (Λ := borLang) (.copy (.place l (.tagged t) T)) π Ψ := by
  iintro Hc Htag Hs Hsim
  iapply sourceRed_lift_base_step (Λ := borLang)
  dsimp only [stateInterp, sborGS_simulirisGS]
  iintro %Pₜ %σₜ %Pₛ %σₛ %pool %K ⟨⟨HPt, HPs, Hbor⟩, %hsafe⟩
  imodintro
  ihave %hp : ⌜(∀ i : Nat, i < vₛ.length → σₛ.shp[l +ₗ i]? = vₛ[i]?) ∧
      ∀ i : Nat, i < vₛ.length → BorStateOwn (l +ₗ i) t tk σₛ⌝ $$ [Hbor Hs Htag Hc]
  · icases borInterp_readN_source_protected _ _ _ _ _ _ _ _ (by rw [hlen]; exact hin) $$
      Hbor Hs Htag Hc with ⟨%hd, %ho⟩
    exact pure_intro ⟨hd, ho⟩
  obtain ⟨hd, ho⟩ := hp
  rw [hlen] at hd ho
  have hread := readMem_values' _ _ _ _ hlen hd
  ihave %hw := borInterp_get_stateWf $$ Hbor
  have heq : memoryRead σₛ.sst σₛ.scs l (.tagged t) (tsize T) = some σₛ.sst := by
    apply memoryRead_access1
    intro i hi
    have h := ho i hi
    obtain ⟨stk, hs⟩ := borStateOwn_some_stack _ _ _ _ h
    exact ⟨stk, hs, borStateOwn_access1_read _ _ _ _ _ h hs⟩
  iexists Expr.val vₛ, σₛ
  isplitr
  · exact pure_intro (copy_base_step' Pₛ σₛ l _ T _ _ hw.2 (readMem_values' _ _ _ _ hlen hd) heq)
  imodintro
  iframe HPt HPs
  isplitl [Hbor]
  · iexact Hbor
  iapply Hsim $$ Hs Hc Htag

@[rocq_alias simuliris.stacked_borrows.steps_opt.source_copy_any]
theorem source_copy_any (vₛ : Value) (T : Ty) (l : Loc) (t : PtrId) (tk : TagKind)
    (Ψ : Expr → IProp GF) (π : ThreadId) (hlen : vₛ.length = tsize T) :
    ⊢ t $$ᵏ tk -∗ l ↦s∗[tk]{t} vₛ -∗
      (∀ vₛ', ⌜vₛ' = vₛ ∨ vₛ' = List.replicate vₛ.length .poison⌝ -∗ l ↦s∗[tk]{t} vₛ -∗
        t $$ᵏ tk -∗ sourceRed (Λ := borLang) (.val vₛ') π Ψ) -∗
      sourceRed (Λ := borLang) (.copy (.place l (.tagged t) T)) π Ψ := by
  iintro Htag Hs Hsim
  iapply sourceRed_lift_base_step (Λ := borLang)
  dsimp only [stateInterp, sborGS_simulirisGS]
  iintro %Pₜ %σₜ %Pₛ %σₛ %pool %K ⟨⟨HPt, HPs, Hbor⟩, %hsafe⟩
  imodintro
  ihave %hw := borInterp_get_stateWf $$ Hbor
  obtain ⟨hpool, hsafe⟩ := hsafe
  rcases pool_safe_implies (hi := safe_implies_copy_place Pₛ σₛ l (.tagged t) T) hsafe hpool with
    ⟨vₛ', hrs, hss⟩ | hf
  case inr =>
    iexists Expr.val (List.replicate (tsize T) .poison), σₛ
    isplitr
    · exact pure_intro (failedCopy_base_step' _ _ _ _ _ hw.2 hf)
    imodintro
    iframe HPt HPs Hbor
    iapply Hsim $$ %(List.replicate (tsize T) Scalar.poison) [] Hs Htag
    exact pure_intro (.inr (by rw [hlen]))
  obtain ⟨α', hstack⟩ := Option.isSome_iff_exists.mp hss
  ihave %hctrl := borInterp_readN_source $$ Hbor Hs Htag
  have hsuccess : ∀ i : Nat, i < vₛ.length →
      σₛ.shp[l +ₗ i]? = vₛ[i]? ∧ BorStateOwn (l +ₗ i) t tk σₛ := by
    intro i hi
    have hp : BorStatePre (l +ₗ i) t tk σₛ := by
      obtain ⟨stk, stk', hs, _, ha⟩ := (forEach_lookup_case_2 _ _ _ _ _ hstack).1 i (by omega)
      obtain ⟨⟨_, _⟩, hac, _⟩ := Option.bind_eq_some_iff.mp ha
      obtain ⟨⟨pm, tg, pro⟩, hit, he, hpm⟩ := access1_in_stack _ _ _ _ _ _ hac
      dsimp only at he
      subst tg
      cases tk with
      | pub | unq => exact ⟨stk, pm, pro, hs, hit, hpm⟩
      | local_ => trivial
    obtain ⟨ho, hshp⟩ := hctrl i hi hp
    refine ⟨?_, ho⟩
    rw [hshp, list_lookup_lookup_total vₛ i (by rw [List.getElem?_eq_getElem hi]; rfl)]
  have hread := readMem_values' _ _ _ _ hlen (fun i hi => (hsuccess i (by omega)).1)
  have heq : memoryRead σₛ.sst σₛ.scs l (.tagged t) (tsize T) = some σₛ.sst := by
    apply memoryRead_access1
    intro i hi
    have ho := (hsuccess i (by omega)).2
    obtain ⟨stk, hs⟩ := borStateOwn_some_stack _ _ _ _ ho
    exact ⟨stk, hs, borStateOwn_access1_read _ _ _ _ _ ho hs⟩
  iexists Expr.val vₛ, σₛ
  isplitr
  · exact pure_intro (copy_base_step' _ _ _ _ _ _ _ hw.2 hread heq)
  imodintro
  iframe HPt HPs
  isplitl [Hbor]
  · iexact Hbor
  iapply Hsim $$ %vₛ %(.inl rfl) Hs Htag

@[rocq_alias simuliris.stacked_borrows.steps_opt.target_copy_deferred]
theorem target_copy_deferred (vₜ : Value) (T : Ty) (l : Loc) (t : PtrId) (tk : TagKind)
    (Ψ : Expr → IProp GF) (hlen : vₜ.length = tsize T) :
    ⊢ t $$ᵏ tk -∗ l ↦t∗[tk]{t} vₜ -∗
      (∀ vₜ', deferredRead vₜ vₜ' l t -∗ l ↦t∗[tk]{t} vₜ -∗ t $$ᵏ tk -∗
        targetRed (Λ := borLang) (.val vₜ') Ψ) -∗
      targetRed (Λ := borLang) (.copy (.place l (.tagged t) T)) Ψ := by
  iintro Htag Ht Hsim
  iapply targetRed_lift_base_step (Λ := borLang)
  dsimp only [stateInterp, sborGS_simulirisGS]
  iintro %Pₜ %σₜ %Pₛ %σₛ %pool ⟨HPt, HPs, Hbor⟩
  imodintro
  ihave %hctrl := borInterp_readN_target $$ Hbor Ht Htag
  ihave %hw := borInterp_get_stateWf $$ Hbor
  have hcases : ∀ (n : Nat) (v : Value) (p : Loc), n = v.length →
      (∀ i : Nat, i < n → LocControlled (p +ₗ i) t tk (v !!! i) σₜ) →
      (∀ i : Nat, i < n → σₜ.shp[p +ₗ i]? = v[i]? ∧ BorStateOwn (p +ₗ i) t tk σₜ) ∨
      (∃ i : Nat, i < n ∧ ∀ st pm pro, σₜ.sst[p +ₗ i]? = some st →
        Item.mk pm (.tagged t) pro ∉ st ∨ pm = .disabled) := by
    intro n
    induction n with
    | zero => exact fun _ _ _ _ => .inl fun i hi => False.elim (Nat.not_lt_zero i hi)
    | succ n ih =>
      intro v p hn hc
      cases v with
      | nil => contradiction
      | cons x xs =>
        have hshift (i : Nat) : p +ₗ 1 +ₗ i = p +ₗ (i.succ : Int) := by
          rw [shiftLoc_assoc, show (1 : Int) + i = (i.succ : Int) by omega]
        have hrec := ih xs (p +ₗ 1) (Nat.succ.inj hn) (by
          intro i hi
          rw [hshift]
          exact hc i.succ (Nat.succ_lt_succ hi))
        rcases hrec with hrec | ⟨i, hi, hm⟩
        case inr =>
          rw [hshift] at hm
          exact .inr ⟨i.succ, Nat.succ_lt_succ hi, hm⟩
        cases hstk : σₜ.sst[p +ₗ (0 : Nat)]? with
        | none =>
          refine .inr ⟨0, Nat.zero_lt_succ n, ?_⟩
          intro st pm pro hs
          rw [hstk] at hs
          contradiction
        | some stk =>
          have hdec : (∃ pm pro, Item.mk pm (.tagged t) pro ∈ stk) ∨
              ¬∃ pm pro, Item.mk pm (.tagged t) pro ∈ stk := by
            by_cases hex : ∃ it ∈ stk, it.tg = .tagged t
            · obtain ⟨⟨pm, tg, pro⟩, hit, he⟩ := hex
              dsimp only at he
              subst tg
              exact .inl ⟨pm, pro, hit⟩
            · exact .inr fun ⟨pm, pro, hit⟩ => hex ⟨_, hit, rfl⟩
          rcases hdec with ⟨pm, pro, hit⟩ | hn
          case inr =>
            refine .inr ⟨0, Nat.zero_lt_succ _, ?_⟩
            intro st pm pro hs
            cases Option.some.inj (hstk.symm.trans hs)
            exact .inl fun hit => hn ⟨pm, pro, hit⟩
          by_cases hd : pm = .disabled
          · subst pm
            refine .inr ⟨0, Nat.zero_lt_succ _, ?_⟩
            intro st pm' pro' hs
            cases Option.some.inj (hstk.symm.trans hs)
            by_cases he : pm' = .disabled
            · exact .inr he
            refine .inl fun hit' => he ?_
            have nd := (hw.1.stackItem _ _ hstk).2
            exact congrArg Item.perm (stackItemTaggedNoDup_eq _ _ _ t nd hit hit' rfl rfl).symm
          have hp : BorStatePre (p +ₗ (0 : Nat)) t tk σₜ := by
            cases tk with
            | pub | unq => exact ⟨stk, pm, pro, hstk, hit, hd⟩
            | local_ => trivial
          obtain ⟨ho, hshp⟩ := hc 0 (Nat.zero_lt_succ _) hp
          refine .inl ?_
          intro i hi
          cases i with
          | zero => exact ⟨hshp, ho⟩
          | succ i =>
            have hs := hrec i (Nat.lt_of_succ_lt_succ hi)
            rw [hshift] at hs
            exact hs
  rcases hcases _ vₜ l rfl hctrl with hsuccess | ⟨i, hi, hst⟩
  · rw [hlen] at hsuccess
    have hread := readMem_values' _ _ _ _ hlen (fun i hi => (hsuccess i hi).1)
    have heq : memoryRead σₜ.sst σₜ.scs l (.tagged t) (tsize T) = some σₜ.sst := by
      apply memoryRead_access1
      intro i hi
      have ho := (hsuccess i hi).2
      obtain ⟨stk, hs⟩ := borStateOwn_some_stack _ _ _ _ ho
      exact ⟨stk, hs, borStateOwn_access1_read _ _ _ _ _ ho hs⟩
    isplitr
    · exact pure_intro ⟨_, _, _, copy_base_step' Pₜ σₜ l _ T _ _ hw.1
        (readMem_values' _ _ _ _ hlen (fun i hi => (hsuccess i hi).1)) heq⟩
    iintro %e' %efs %σ' %hh
    obtain ⟨rfl, hcases⟩ := head_copy_inv _ _ _ _ _ _ _ _ hh
    dsimp only [ofResult_val] at hcases
    rcases hcases with ⟨v', α', hr, ha, rfl, rfl⟩ | ⟨_, hf, _⟩
    case inr => rw [heq] at hf; contradiction
    have hv := Option.some.inj (hr.symm.trans hread)
    have he := Option.some.inj (ha.symm.trans heq)
    subst v' α'
    imodintro
    isplitr
    · exact pure_intro rfl
    iframe HPt HPs
    isplitl [Hbor]
    · iexact Hbor
    iapply Hsim $$ %vₜ [] Ht Htag
    unfold deferredRead
    iright
    exact pure_intro rfl
  · have hn : memoryRead σₜ.sst σₜ.scs l (.tagged t) (tsize T) = none := by
      cases hr : memoryRead σₜ.sst σₜ.scs l (.tagged t) (tsize T) with
      | none => rfl
      | some α' =>
        obtain ⟨stk, stk', hs, _, ha⟩ := (forEach_lookup_case_2 _ _ _ _ _ hr).1 i (by omega)
        obtain ⟨⟨_, _⟩, hac, _⟩ := Option.bind_eq_some_iff.mp ha
        obtain ⟨⟨pm, tg, pro⟩, hit, he, hpm⟩ := access1_in_stack _ _ _ _ _ _ hac
        dsimp only at he
        subst tg
        rcases hst _ pm pro hs with hn | hd
        · exact False.elim (hn hit)
        · exact False.elim (hpm hd)
    unfold borInterp borAuth
    icases Hbor with ⟨%Mc, %Mt, %Mₜ, %Mₛ, ⟨Hc, Hta, Hta', Hsa'⟩, Htaint, Hpub, #Hrel, %hc, %htag, %hws, -⟩
    isplitr
    · exact pure_intro ⟨_, _, _, failedCopy_base_step' Pₜ σₜ l _ T hw.1 hn⟩
    iintro %e' %efs %σ' %hh
    obtain ⟨rfl, hcases⟩ := head_copy_inv _ _ _ _ _ _ _ _ hh
    dsimp only [ofResult_val] at hcases
    rcases hcases with ⟨_, _, _, ha, _⟩ | ⟨rfl, _, rfl⟩
    case inl => rw [hn] at ha; contradiction
    dsimp only [tagToken]
    ihave %hl := tkmap_lookup $$ Hta Htag
    have hlt := (htag.1 _ _ hl).2.1
    ihave %hsst := stateRel_stacks_eq $$ Hrel
    imod tagTaintedInterp_insert σₛ t (l +ₗ i) hlt $$ Htaint with ⟨Htaint, Hfor⟩
    · rw [hsst]
      rintro stk ⟨pm, tg, pro⟩ hs hit
      rcases hst stk pm pro hs with hm | hd
      · refine .inl ?_
        intro he
        dsimp only at he
        subst tg
        exact hm hit
      · exact .inr hd
    imodintro
    isplitr
    · exact pure_intro rfl
    isplitr [Hsim Hfor Htag Ht]
    · iframe HPt HPs
      iexists Mc, Mt, Mₜ, Mₛ
      iframe Hc Hta Hta' Hsa' Htaint Hpub Hrel %hc %htag %hws
      exact pure_intro hw.1
    iapply Hsim $$ %(List.replicate (tsize T) Scalar.poison) [Hfor] Ht Htag
    unfold deferredRead
    ileft
    iexists i
    iframe Hfor
    exact pure_intro ⟨hi, by rw [List.length_replicate, hlen]⟩

@[rocq_alias simuliris.stacked_borrows.steps_opt.source_copy_resolve_deferred]
theorem source_copy_resolve_deferred (vₛ vₜ vₜ' : Value) (T : Ty) (l : Loc) (t : PtrId)
    (Ψ : Expr → IProp GF) (tk : TagKind) (π : ThreadId) (hlen : vₛ.length = tsize T) :
    ⊢ t $$ᵏ tk -∗ l ↦s∗[tk]{t} vₛ -∗ deferredRead vₜ vₜ' l t -∗ valueRel vₜ vₛ -∗
      (∀ vₛ', valueRel vₜ' vₛ' -∗ l ↦s∗[tk]{t} vₛ -∗
        t $$ᵏ tk -∗ sourceRed (Λ := borLang) (.val vₛ') π Ψ) -∗
      sourceRed (Λ := borLang) (.copy (.place l (.tagged t) T)) π Ψ := by
  iintro Htag Hs Hdef #Hv Hsim
  iapply sourceRed_lift_base_step (Λ := borLang)
  dsimp only [stateInterp, sborGS_simulirisGS]
  iintro %Pₜ %σₜ %Pₛ %σₛ %pool %K ⟨⟨HPt, HPs, Hbor⟩, %hsafe⟩
  imodintro
  ihave %hw := borInterp_get_stateWf $$ Hbor
  obtain ⟨hpool, hsafe⟩ := hsafe
  rcases pool_safe_implies (hi := safe_implies_copy_place Pₛ σₛ l (.tagged t) T) hsafe hpool with
    ⟨vₛ', hrs, hss⟩ | hf
  case inr =>
    iexists Expr.val (List.replicate (tsize T) .poison), σₛ
    isplitr
    · exact pure_intro (failedCopy_base_step' _ _ _ _ _ hw.2 hf)
    imodintro
    iframe HPt HPs Hbor
    iapply Hsim $$ %(List.replicate (tsize T) Scalar.poison) [Hdef] Hs Htag
    unfold valueRel
    iapply (bigSepL2_forall (Φ := fun _ x y => scRel (GF := GF) x y)
      (fun _ _ _ => inferInstance)).mpr
    isplit
    · ihave %he := bigSepL2_length $$ Hv
      unfold deferredRead
      icases Hdef with ⟨⟨%i, %hi, -⟩|%h⟩
      · ipureintro
        rw [List.length_replicate]
        omega
      · ipureintro
        rw [List.length_replicate, h, he, hlen]
    iintro %i %scₜ %scₛ %_ %hsc
    have hmem := List.mem_of_getElem? hsc
    have hs := (List.mem_replicate.mp hmem).2
    subst scₛ
    cases scₜ <;> exact pure_intro trivial
  obtain ⟨α', hstack⟩ := Option.isSome_iff_exists.mp hss
  ihave %hctrl := borInterp_readN_source $$ Hbor Hs Htag
  have hsuccess : ∀ i : Nat, i < vₛ.length →
      σₛ.shp[l +ₗ i]? = vₛ[i]? ∧ BorStateOwn (l +ₗ i) t tk σₛ := by
    intro i hi
    have hp : BorStatePre (l +ₗ i) t tk σₛ := by
      obtain ⟨stk, stk', hs, _, ha⟩ := (forEach_lookup_case_2 _ _ _ _ _ hstack).1 i (by omega)
      obtain ⟨⟨_, _⟩, hac, _⟩ := Option.bind_eq_some_iff.mp ha
      obtain ⟨⟨pm, tg, pro⟩, hit, he, hpm⟩ := access1_in_stack _ _ _ _ _ _ hac
      dsimp only at he
      subst tg
      cases tk with
      | pub | unq => exact ⟨stk, pm, pro, hs, hit, hpm⟩
      | local_ => trivial
    obtain ⟨ho, hshp⟩ := hctrl i hi hp
    refine ⟨?_, ho⟩
    rw [hshp, list_lookup_lookup_total vₛ i (by rw [List.getElem?_eq_getElem hi]; rfl)]
  have hread := readMem_values' _ _ _ _ hlen (fun i hi => (hsuccess i (by omega)).1)
  have heq : memoryRead σₛ.sst σₛ.scs l (.tagged t) (tsize T) = some σₛ.sst := by
    apply memoryRead_access1
    intro i hi
    have ho := (hsuccess i (by omega)).2
    obtain ⟨stk, hs⟩ := borStateOwn_some_stack _ _ _ _ ho
    exact ⟨stk, hs, borStateOwn_access1_read _ _ _ _ _ ho hs⟩
  iexists Expr.val vₛ, σₛ
  isplitr
  · exact pure_intro (copy_base_step' _ _ _ _ _ _ _ hw.2 hread heq)
  imodintro
  iframe HPt HPs
  unfold deferredRead
  icases Hdef with ⟨⟨%i, %hi, Htainted⟩|%he⟩
  rotate_left
  · subst vₜ'
    isplitl [Hbor]
    · iexact Hbor
    iapply Hsim $$ %vₛ Hv Hs Htag
  unfold borInterp borAuth
  icases Hbor with ⟨%Mc, %Mt, %Mₜ, %Mₛ, ⟨Hc, Hta, Ht, Hs⟩, Htaint, Hpub, #Hrel, %hc, %htag, %hws, %hwt⟩
  icases tagTaintedInterp_lookup $$ Htainted Htaint with ⟨%ht, %hstk⟩
  ihave %he := valueRel_length $$ Hv
  exfalso
  obtain ⟨stk, stk', hs, _, ha⟩ := (forEach_lookup_case_2 _ _ _ _ _ hstack).1 i (by omega)
  obtain ⟨⟨_, _⟩, hac, _⟩ := Option.bind_eq_some_iff.mp ha
  obtain ⟨⟨pm, tg, pro⟩, hit, heq, hpm⟩ := access1_in_stack _ _ _ _ _ _ hac
  rcases hstk stk _ hs hit with hn | hd
  · exact hn heq
  · exact hpm hd

@[rocq_alias simuliris.stacked_borrows.steps_opt.sim_alloc_local]
theorem sim_alloc_local (T : Ty) (Φ : Expr → Expr → IProp GF) (π : ThreadId) :
    ⊢ (∀ t l, t $$ᵏ .local_ -∗
      l ↦t∗[.local_]{t} (List.replicate (tsize T) .poison) -∗
      l ↦s∗[.local_]{t} (List.replicate (tsize T) .poison) -∗
      simE Φ π (.place l (.tagged t) T) (.place l (.tagged t) T)) -∗
      simE Φ π (.alloc T) (.alloc T) := by
  iintro Hsim
  iapply sim_lift_base_step_both (Λ := borLang)
  dsimp only [stateInterp, sborGS_simulirisGS]
  iintro %Pₜ %Pₛ %σₜ %σₛ %pool %K ⟨⟨HPt, HPs, Hbor⟩, %hsafe⟩
  ihave %hp := borInterp_get_pure $$ Hbor
  ihave %hw := borInterp_get_stateWf $$ Hbor
  imodintro
  isplitr
  · exact pure_intro ⟨_, _, _, BaseStep.headImpure σₜ _ _ _ _ _ _ _ _ _ (.alloc _ _) (.alloc _ _)⟩
  iintro %eₜ' %efsₜ %σₜ' %ht
  obtain ⟨rfl, rfl, rfl⟩ := head_alloc_inv _ _ _ _ _ _ ht
  let lₛ : Loc := (freshBlock σₛ.shp, 0)
  let σₛ' : State := ⟨initMem lₛ (tsize T) σₛ.shp, initStacks σₛ.sst lₛ (tsize T) (.tagged σₜ.snp),
    σₛ.scs, σₛ.snp.succ, σₛ.snc⟩
  have hs : BaseStep Pₛ (.alloc T) σₛ (.place lₛ (.tagged σₜ.snp) T) σₛ' [] := by
    dsimp only [σₛ']
    rw [← hp.2.1]
    exact .headImpure σₛ _ _ _ _ _ _ _ _ _ (.alloc _ _) (.alloc _ _)
  imod borInterp_alloc_local _ _ T (base_step_wf _ _ _ _ _ _ ht hw.1)
    (base_step_wf _ _ _ _ _ _ hs hw.2) $$ Hbor with ⟨Hbor, Htag, Ht, Hs⟩
  imodintro
  iexists Expr.place lₛ (.tagged σₜ.snp) T, ([] : List Expr), σₛ'
  isplitr
  · exact pure_intro hs
  dsimp only [σₛ', lₛ]
  iframe HPt HPs Hbor
  isplitl [Hsim Htag Ht Hs]
  · rw [freshBlock_det _ _ hp.2.2.2.2.2.2]
    iapply Hsim $$ %σₜ.snp %((freshBlock σₜ.shp, 0) : Loc) Htag Ht Hs
  iapply bigSepL2_nil.mpr
  itrivial

@[rocq_alias simuliris.stacked_borrows.steps_opt.bor_interp_free_local]
theorem borInterp_free_local (t : PtrId) (vₜ vₛ : Value) (l : Loc) (σₜ σₛ : State) (α' : Stacks) (n : Nat)
    (hst : memoryDeallocated σₜ.sst σₜ.scs l (.tagged t) n = some α')
    (hss : memoryDeallocated σₛ.sst σₛ.scs l (.tagged t) n = some α')
    (hlt : vₜ.length = n) (hls : vₛ.length = n) :
    let σₜ' := State.mk (freeMem l n σₜ.shp) α' σₜ.scs σₜ.snp σₜ.snc
    let σₛ' := State.mk (freeMem l n σₛ.shp) α' σₛ.scs σₛ.snp σₛ.snc
    StateWf σₜ' → StateWf σₛ' →
    ⊢ t $$ᵏ .local_ -∗ l ↦t∗[.local_]{t} vₜ -∗ l ↦s∗[.local_]{t} vₛ -∗
      borInterp scRel σₜ σₛ ==∗ t $$ᵏ .local_ ∗ borInterp scRel σₜ' σₛ' := by
  intro σₜ' σₛ' hwt' hws'
  iintro Htag Ht Hs Hbor
  unfold borInterp borAuth
  icases Hbor with ⟨%Mc, %Mt, %Mₜ, %Mₛ, ⟨Hc, Hta, Hta', Hsa'⟩, Htaint, Hpub, #Hrel, %hc, %htag, %hws, %hwt⟩
  dsimp only [arrayTagTarget, arrayTagSource, arrayTag, tkToFrac]
  imod ghostMap_arrayTag_delete $$ Hta' Ht with Hta'
  imod ghostMap_arrayTag_delete $$ Hsa' Hs with Hsa'
  imodintro
  iframe Htag
  iexists Mc, Mt, (Mₜ ∖ₘ arrayTagMap l t vₜ), (Mₛ ∖ₘ arrayTagMap l t vₛ)
  iframe Hc Hta Hta' Hsa'
  isplitl [Htaint]
  · iapply tagTaintedInterp_preserve σₛ σₛ' (Nat.le_refl _) $$ Htaint
    intro l' stk' he it hi
    have hs' := (forEach_dealloc_lookup_Some _ _ _ _ _ hss _ _ he).2
    exact .inr (.inr ⟨stk', hs', hi⟩)
  isplitl [Hpub]
  · unfold pubCidInterp callIdIsPublic
    iexact Hpub
  isplit
  · unfold stateRel
    icases Hrel with ⟨%hd, %hsst, %hsnp, %hsnc, %hscs, Hstate⟩
    dsimp only [σₜ', σₛ']
    isplit
    · exact pure_intro (InvAccessors.freeMem_dom σₛ σₜ l n hd)
    isplit
    · exact pure_intro rfl
    iframe %hsnp %hsnc %hscs
    iintro %l' %hl
    obtain ⟨sc, he⟩ := Option.isSome_iff_exists.mp hl
    rcases freeMem_lookup_case l' l n σₜ.shp with ⟨hi, heq⟩ | ⟨i, _, rfl, h⟩
    case inr => rw [h] at he; contradiction
    rw [heq] at he
    icases Hstate $$ %l' %(Option.isSome_iff_exists.mpr ⟨_, he⟩) with ⟨Hpl|Hpr⟩
    · ileft
      unfold pubLoc
      iintro %scₜ %ht'
      dsimp only at ht'
      rw [heq, he] at ht'
      cases ht'
      icases Hpl $$ %sc %he with ⟨%scₛ, %hs', Hsc'⟩
      iexists scₛ
      iframe Hsc'
      ipureintro
      rcases freeMem_lookup_case l' l n σₛ.shp with ⟨_, he'⟩ | ⟨i, hi', he', _⟩
      · exact he'.trans hs'
      · exact False.elim (hi i hi' he')
    · iright
      icases Hpr with ⟨%t', %hp⟩
      ipureintro
      obtain ⟨tk, htk, hm, hpr⟩ := hp
      refine ⟨t', tk, htk, lookup_difference_isSome.mpr ⟨hm, ?_⟩, hpr⟩
      by_cases het : t = t'
      · subst t'
        rw [arrayTagMap_lookup_None' _ _ _ _ (fun i hi' => Ne.symm (hi i (hlt ▸ hi')))]
        simp
      · rw [arrayTagMap_lookup_None _ _ _ _ het]
        simp
  isplit
  · ipureintro
    intro c M hm
    obtain ⟨hin, hc'⟩ := hc c M hm
    refine ⟨hin, ?_⟩
    intro t' L hl
    obtain ⟨hlt', hL⟩ := hc' t' L hl
    refine ⟨hlt', ?_⟩
    intro l' hi
    obtain ⟨stk, pm, hstk, hit, hpm⟩ := hL l' hi
    obtain ⟨h₁, h₂⟩ := forEach_true_lookup_case_2 _ _ _ _ _ hst
    rcases block_case l l' n with ho | ⟨i, hi', rfl⟩
    · exact ⟨stk, pm, (h₂ _ ho).trans hstk, hit, hpm⟩
    obtain ⟨stk₁, _, h₁, _, hde⟩ := h₁ _ hi'
    cases Option.some.inj (hstk.symm.trans h₁)
    obtain ⟨_, hde', _⟩ := Option.bind_eq_some_iff.mp hde
    obtain ⟨_, _, _, hfa, _⟩ := dealloc1_Some _ _ _ (Option.isSome_iff_exists.mpr ⟨_, hde'⟩)
    exact False.elim (hfa _ hit ⟨decide_eq_true hin, hpm⟩)
  isplit
  · ipureintro
    obtain ⟨htag, htd, hsd⟩ := htag
    refine ⟨?_, ?_, ?_⟩
    · intro t' tk he
      obtain ⟨hlt', hls', hct, hcs, hag⟩ := htag _ _ he
      refine ⟨hlt', hls', ?_, ?_, ?_⟩
      · intro l' sc hl
        rw [lookup_difference] at hl
        split at hl
        · contradiction
        rename_i hn
        have ha : (arrayTagMap l t vₜ)[(t', l')]? = none := by
          exact Option.not_isSome_iff_eq_none.mp hn
        have ho := arrayTagMap_lookup_None2 _ _ _ _ _ ha
        refine locControlled_dealloc_update _ _ _ _ _ _ _ _ _ hst hwt ?_ (hct _ _ hl)
        rintro ⟨heq, i, rfl, hi⟩
        have het := Tag.tagged.inj heq
        rcases ho with h | h
        · exact False.elim (h het)
        · exact False.elim (h i (hlt.symm ▸ hi) rfl)
      · intro l' sc hl
        rw [lookup_difference] at hl
        split at hl
        · contradiction
        rename_i hn
        have ha : (arrayTagMap l t vₛ)[(t', l')]? = none := by
          exact Option.not_isSome_iff_eq_none.mp hn
        have ho := arrayTagMap_lookup_None2 _ _ _ _ _ ha
        refine locControlled_dealloc_update _ _ _ _ _ _ _ _ _ hss hws ?_ (hcs _ _ hl)
        rintro ⟨heq, i, rfl, hi⟩
        have het := Tag.tagged.inj heq
        rcases ho with h | h
        · exact False.elim (h het)
        · exact False.elim (h i (hls.symm ▸ hi) rfl)
      · refine domAgreeOnTag_difference _ _ _ _ _ hag ?_
        by_cases heq : t = t'
        · subst t'
          exact domAgreeOnTag_arrayTagMap _ _ _ _ (hlt.trans hls.symm)
        · exact domAgreeOnTag_not_elem _ _ _
            (arrayTagMap_lookup_None _ _ _ _ heq) (arrayTagMap_lookup_None _ _ _ _ heq)
    · exact fun t' l' h => htd t' l' (lookup_difference_isSome.mp h).1
    · exact fun t' l' h => hsd t' l' (lookup_difference_isSome.mp h).1
  iframe %hws' %hwt'

@[rocq_alias simuliris.stacked_borrows.steps_opt.sim_free_local]
theorem sim_free_local (l : Loc) (t : PtrId) (T : Ty) (vₜ vₛ : Value)
    (Φ : Expr → Expr → IProp GF) (π : ThreadId) (hlt : vₜ.length = tsize T) (hls : vₛ.length = tsize T) :
    ⊢ t $$ᵏ .local_ -∗ l ↦t∗[.local_]{t} vₜ -∗ l ↦s∗[.local_]{t} vₛ -∗
      (t $$ᵏ .local_ -∗ simE Φ π (.val [.poison]) (.val [.poison])) -∗
      simE Φ π (.free (.place l (.tagged t) T)) (.free (.place l (.tagged t) T)) := by
  iintro Htag Ht Hs Hsim
  iapply sim_lift_base_step_both (Λ := borLang)
  dsimp only [stateInterp, sborGS_simulirisGS]
  iintro %Pₜ %Pₛ %σₜ %σₛ %pool %K ⟨⟨HPt, HPs, Hbor⟩, %hsafe⟩
  obtain ⟨hpool, hsafe⟩ := hsafe
  obtain ⟨hds, hstk⟩ := pool_safe_implies (hi := safe_implies_free Pₛ σₛ l (.tagged t) T) hsafe hpool
  obtain ⟨α', hss⟩ := Option.isSome_iff_exists.mp hstk
  ihave %hp := borInterp_get_pure $$ Hbor
  obtain ⟨hsst, hsnp, hsnc, hscs, hws, hwt, hd⟩ := hp
  imodintro
  isplitr
  · ipureintro
    refine ⟨_, _, _, dealloc_base_step' Pₜ σₜ l (.tagged t) T α' hwt ?_ ?_⟩
    · intro m
      rw [← hds, ← mem_dom, ← mem_dom, hd]
    · rw [← hsst, ← hscs]
      exact hss
  iintro %eₜ' %efsₜ %σₜ' %ht
  obtain ⟨α₀, hst, hdt, rfl, rfl, rfl⟩ := head_free_inv _ _ _ _ _ _ _ _ ht
  have he : α₀ = α' := by
    rw [← hsst, ← hscs] at hst
    exact Option.some.inj (hst.symm.trans hss)
  subst α₀
  let σₛ' : State := ⟨freeMem l (tsize T) σₛ.shp, α', σₛ.scs, σₛ.snp, σₛ.snc⟩
  have hs : BaseStep Pₛ (.free (.place l (.tagged t) T)) σₛ (.val [.poison]) σₛ' [] :=
    dealloc_base_step' Pₛ σₛ l (.tagged t) T α' hws hds hss
  imod borInterp_free_local _ _ _ _ _ _ _ _ hst hss hlt hls
    (base_step_wf _ _ _ _ _ _ ht hwt) (base_step_wf _ _ _ _ _ _ hs hws) $$
    Htag Ht Hs Hbor with ⟨Htag, Hbor⟩
  imodintro
  iexists Expr.val [.poison], ([] : List Expr), σₛ'
  isplitr
  · exact pure_intro hs
  dsimp only [σₛ']
  iframe HPt HPs Hbor
  isplitl [Hsim Htag]
  · iapply Hsim $$ Htag
  iapply bigSepL2_nil.mpr
  itrivial

@[rocq_alias simuliris.stacked_borrows.steps_opt.target_red_call]
theorem targetRed_call (f : FName) (arg : Ident) (body : Expr) (v : Value) (Ψ : Expr → IProp GF) :
    ⊢ f @ₜ (arg, body) -∗ targetRed (Λ := borLang) (subst arg (.val v) body) Ψ -∗
      targetRed (Λ := borLang) (.call (.val [.fnPtr f]) (.val v)) Ψ := by
  iintro Hf Hred
  iapply targetRed_lift_base_step (Λ := borLang)
  dsimp only [stateInterp, sborGS_simulirisGS]
  iintro %Pₜ %σₜ %Pₛ %σₛ %pool ⟨HPt, HPs, Hbor⟩
  imodintro
  ihave %hf := hasProg_hasFun_agree (hG := sborG_genProgG.genProgInGTarget) Pₜ f (arg, body) $$ HPt Hf
  isplitr
  · exact pure_intro ⟨_, _, _, BaseStep.headPure σₜ _ _ _ (.call _ _ _ (.val v) hf rfl)⟩
  iintro %e' %efs %σ' %hh
  inv_base_step
  imodintro
  iframe HPt HPs Hbor
  rename_i r _ he
  cases Option.some.inj (show some (Result.val v) = some r from he)
  dsimp only [applyFunc, ofResult]
  iexact Hred

@[rocq_alias simuliris.stacked_borrows.steps_opt.source_red_call]
theorem sourceRed_call (π : ThreadId) (f : FName) (arg : Ident) (body : Expr) (v : Value)
    (Ψ : Expr → IProp GF) :
    ⊢ f @ₛ (arg, body) -∗ sourceRed (Λ := borLang) (subst arg (.val v) body) π Ψ -∗
      sourceRed (Λ := borLang) (.call (.val [.fnPtr f]) (.val v)) π Ψ := by
  iintro Hf Hred
  iapply sourceRed_lift_base_step (Λ := borLang)
  dsimp only [stateInterp, sborGS_simulirisGS]
  iintro %Pₜ %σₜ %Pₛ %σₛ %pool %K ⟨⟨HPt, HPs, Hbor⟩, %hsafe⟩
  imodintro
  ihave %hf := hasProg_hasFun_agree (hG := sborG_genProgG.genProgInGSource) Pₛ f (arg, body) $$ HPs Hf
  iexists subst arg (.val v) body, σₛ
  isplitr
  · exact pure_intro (BaseStep.headPure σₛ _ _ _ (.call _ _ _ (.val v) hf rfl))
  imodintro
  iframe HPt HPs Hbor Hred

end Lifting

end Simuliris.StackedBorrows
