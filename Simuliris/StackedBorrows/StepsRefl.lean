/-
Copyright (c) Iris developers and Simuliris developers
Released under the BSD 3-Clause license as described in LICENSE.
Port of simuliris/theories/stacked_borrows/steps_refl.v at 669e5f6.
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

/-! Simulation rules for public operations. -/

@[expose] public section

namespace Simuliris.StackedBorrows

open BorLang GMap Stdpp Iris Iris.BI Iris.Std BigSepM BigSepL BigSepL2

local stepindex Nat
local bi (IProp GF)

variable {GF : BundledGFunctors} [SBorGS GF]

local notation "simE" => simExpr (Λ := borLang)
local notation "simV" => sim (Λ := borLang)

section Lifting

@[rocq_alias simuliris.stacked_borrows.steps_refl.sim_value_result]
theorem sim_value_result (vₜ vₛ : Value) (Φ : Result → Result → IProp GF) (π : ThreadId) :
    ⊢ Φ (.val vₜ) (.val vₛ) -∗ simV Φ π (.val vₜ) (.val vₛ) := by
  iintro H
  dsimp only [sim, simStutter, simDef]
  iapply simExpr_base (Λ := borLang)
  unfold liftPost
  iexists Result.val vₜ, Result.val vₛ
  iframe H
  isplit <;> exact pure_intro rfl

@[rocq_alias simuliris.stacked_borrows.steps_refl.sim_place_result]
theorem sim_place_result (lₜ : Loc) (tₜ : Tag) (Tₜ : Ty) (lₛ : Loc) (tₛ : Tag) (Tₛ : Ty)
    (Φ : Result → Result → IProp GF) (π : ThreadId) :
    ⊢ Φ (.place lₜ tₜ Tₜ) (.place lₛ tₛ Tₛ) -∗ simV Φ π (.place lₜ tₜ Tₜ) (.place lₛ tₛ Tₛ) := by
  iintro H
  dsimp only [sim, simStutter, simDef]
  iapply simExpr_base (Λ := borLang)
  unfold liftPost
  iexists Result.place lₜ tₜ Tₜ, Result.place lₛ tₛ Tₛ
  iframe H
  isplit <;> exact pure_intro rfl

@[rocq_alias simuliris.stacked_borrows.steps_refl.sim_result]
theorem sim_result (rₜ rₛ : Result) (Φ : Result → Result → IProp GF) (π : ThreadId) :
    ⊢ Φ rₜ rₛ -∗ simV Φ π (ofResult rₜ) (ofResult rₛ) := by
  iintro H
  dsimp only [sim, simStutter, simDef]
  iapply simExpr_base (Λ := borLang)
  ihave Hv := liftPost_val (Λ := borLang) $$ H
  dsimp only [ofVal, BorLang.ofClass]
  iexact Hv

@[rocq_alias simuliris.stacked_borrows.steps_refl.sim_alloc_public]
theorem sim_alloc_public (T : Ty) (Φ : Expr → Expr → IProp GF) (π : ThreadId) :
    ⊢ (∀ t l, t $$ᵏ .pub -∗
      rrel (.place l (.tagged t) T) (.place l (.tagged t) T) -∗
      simE Φ π (.place l (.tagged t) T) (.place l (.tagged t) T)) -∗
      simE Φ π (.alloc T) (.alloc T) := by
  iintro Hsim
  iapply sim_lift_base_step_both (Λ := borLang)
  dsimp only [stateInterp, sborGS_simulirisGS]
  iintro %Pₜ %Pₛ %σₜ %σₛ %pool %K ⟨⟨HPt, HPs, Hbor⟩, %hsafe⟩
  imodintro
  obtain ⟨hpool, hsafe⟩ := hsafe
  ihave %hp := borInterp_get_pure $$ Hbor
  obtain ⟨hsst, hsnp, hsnc, hscs, hws, hwt, hd⟩ := hp
  isplitr
  · exact pure_intro ⟨_, _, _, alloc_base_step Pₜ σₜ T⟩
  iintro %eₜ' %efsₜ %σₜ' %ht
  obtain ⟨rfl, rfl, rfl⟩ := head_alloc_inv _ _ _ _ _ _ ht
  unfold borInterp borAuth
  icases Hbor with ⟨%Mc, %Mt, %Mₜ, %Mₛ, ⟨Hc, Hta, Ht, Hs⟩, Htaint, Hpub, #Hrel, %hc, %htag, -, -⟩
  have hnone : Mt[σₜ.snp]? = none := by
    cases he : Mt[σₜ.snp]? with
    | none => rfl
    | some p =>
      obtain ⟨tk, _⟩ := p
      exact False.elim (Nat.lt_irrefl _ (htag.1 _ _ he).1)
  imod tkmap_insert .pub σₜ.snp () hnone $$ Hta with ⟨Hta, #Htag⟩
  imodintro
  let l : Loc := (freshBlock σₜ.shp, 0)
  let nt := σₜ.snp
  let α' := initStacks σₜ.sst l (tsize T) (.tagged nt)
  let σₛ' : State := ⟨initMem l (tsize T) σₛ.shp, α', σₛ.scs, σₛ.snp.succ, σₛ.snc⟩
  have hs : BaseStep Pₛ (.alloc T) σₛ (.place l (.tagged nt) T) σₛ' [] := by
    dsimp only [σₛ', α', l, nt]
    rw [← hsst, ← hsnp, ← freshBlock_det _ _ hd]
    exact alloc_base_step Pₛ σₛ T
  iexists Expr.place l (.tagged nt) T, ([] : List Expr), σₛ'
  isplitr
  · exact pure_intro hs
  iframe HPt HPs
  isplitr [Hsim]
  rotate_left
  · isplitl [Hsim]
    · iapply Hsim $$ %nt %l Htag
      dsimp only [rrel, scRel]
      isplit
      · isplit
        · exact pure_intro rfl
        iright
        iexists nt, nt
        dsimp only [tagToken]
        iframe Htag
        isplit
        · exact pure_intro rfl
        isplit <;> exact pure_intro rfl
      · exact pure_intro rfl
    · iapply bigSepL2_nil.mpr
      itrivial
  iexists Mc, Mt.insert nt (.pub, ()), Mₜ, Mₛ
  iframe Hc Hta Ht Hs
  isplitl [Htaint]
  · dsimp only [σₛ', α', nt]
    rw [← hsst, ← hsnp]
    iapply tagTaintedInterp_alloc σₛ l (tsize T) $$ Htaint
  isplitl [Hpub]
  · iapply pubCidInterp_preserve_sub $$ Hpub
    · exact fun _ h => h
    · exact fun _ h => h
    · rfl
    · rfl
  isplit
  · have hn : ∀ t : PtrId, Mt[t]?.isSome → t ≠ nt := by
      intro t h he
      subst t
      rw [hnone] at h
      contradiction
    ihave H := stateRel_alloc_update σₜ σₛ Mt Mₜ ∅ Mc l (tsize T) .pub hn $$ Hrel
    rw [GMap.union_empty_left, hsst]
    iexact H
  isplit
  · exact pure_intro (callSetInterp_alloc_update σₜ (tsize T) Mc hwt hc)
  isplit
  · ipureintro
    obtain ⟨htag, htd, hsd⟩ := htag
    refine ⟨?_, ?_, ?_⟩
    · intro t tk he
      dsimp only [σₛ']
      by_cases hne : t = nt
      · subst t
        rw [Std.ExtTreeMap.getElem?_insert_self] at he
        cases he
        refine ⟨Nat.lt_succ_self _, by rw [hsnp]; exact Nat.lt_succ_self _, ?_, ?_, ?_⟩
        · intro l' sc hl
          have h := htd nt l' (by rw [hl]; rfl)
          rw [hnone] at h
          contradiction
        · intro l' sc hl
          have h := hsd nt l' (by rw [hl]; rfl)
          rw [hnone] at h
          contradiction
        · apply domAgreeOnTag_not_elem
          · intro l'
            cases hh : Mₜ[(nt, l')]? with
            | none => rfl
            | some _ =>
              have h := htd nt l' (by rw [hh]; rfl)
              rw [hnone] at h
              contradiction
          · intro l'
            cases hh : Mₛ[(nt, l')]? with
            | none => rfl
            | some _ =>
              have h := hsd nt l' (by rw [hh]; rfl)
              rw [hnone] at h
              contradiction
      · rw [lookup_insert_ne hne] at he
        obtain ⟨hlt, hls, hct, hcs, hag⟩ := htag _ _ he
        refine ⟨Nat.lt_succ_of_lt hlt, Nat.lt_succ_of_lt hls, ?_, ?_, hag⟩
        · intro l' sc hl
          exact locControlled_alloc_update σₜ _ _ _ _ _ hwt (Ne.symm hne) (hct _ _ hl)
        · intro l' sc hl
          dsimp only [α', nt, l]
          rw [← hsnp, ← hsst, ← freshBlock_det _ _ hd]
          exact locControlled_alloc_update σₛ _ _ _ _ _ hws (Nat.ne_of_gt hls) (hcs _ _ hl)
    · intro t l' h
      exact lookup_insert_isSome'.mpr (.inr (htd t l' h))
    · intro t l' h
      exact lookup_insert_isSome'.mpr (.inr (hsd t l' h))
  isplit
  · exact pure_intro (base_step_wf _ _ _ _ _ _ hs hws)
  · exact pure_intro (base_step_wf _ _ _ _ _ _ ht hwt)

@[rocq_alias simuliris.stacked_borrows.steps_refl.sim_free_public]
theorem sim_free_public (Tₜ Tₛ : Ty) (lₜ lₛ : Loc) (borₜ borₛ : Tag)
    (Φ : Expr → Expr → IProp GF) (π : ThreadId) :
    ⊢ rrel (.place lₜ borₜ Tₜ) (.place lₛ borₛ Tₛ) -∗
      simE Φ π (.val [.poison]) (.val [.poison]) -∗
      simE Φ π (.free (.place lₜ borₜ Tₜ)) (.free (.place lₛ borₛ Tₛ)) := by
  dsimp only [rrel]
  iintro #Hr Hsim
  ihave Hsc := and_elim_l $$ Hr
  ihave %he := and_elim_r $$ Hr
  subst Tₜ
  icases scRel_ptr_source $$ Hsc with ⟨%heq, Htoken⟩
  obtain ⟨hl, hb⟩ := Scalar.ptr.inj heq
  subst lₜ borₜ
  iapply sim_lift_base_step_both (Λ := borLang)
  dsimp only [stateInterp, sborGS_simulirisGS]
  iintro %Pₜ %Pₛ %σₜ %σₛ %pool %K ⟨⟨HPt, HPs, Hbor⟩, %hsafe⟩
  imodintro
  obtain ⟨hpool, hsafe⟩ := hsafe
  obtain ⟨hds, hstk⟩ := pool_safe_implies (hi := safe_implies_free Pₛ σₛ lₛ borₛ Tₛ) hsafe hpool
  obtain ⟨α', hss⟩ := Option.isSome_iff_exists.mp hstk
  ihave %hp := borInterp_get_pure $$ Hbor
  obtain ⟨hsst, hsnp, hsnc, hscs, hws, hwt, hd⟩ := hp
  isplitr
  · ipureintro
    refine ⟨_, _, _, dealloc_base_step' Pₜ σₜ lₛ borₛ Tₛ α' hwt ?_ ?_⟩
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
  imodintro
  let σₛ' : State := ⟨freeMem lₛ (tsize Tₛ) σₛ.shp, α', σₛ.scs, σₛ.snp, σₛ.snc⟩
  have hs : BaseStep Pₛ (.free (.place lₛ borₛ Tₛ)) σₛ (.val [.poison]) σₛ' [] :=
    dealloc_base_step' Pₛ σₛ lₛ borₛ Tₛ α' hws hds hss
  iexists Expr.val [.poison], ([] : List Expr), σₛ'
  isplitr
  · exact pure_intro hs
  iframe HPt HPs
  isplitr [Hsim]
  rotate_left
  · iframe Hsim
    iapply bigSepL2_nil.mpr
    itrivial
  unfold borInterp borAuth
  icases Hbor with ⟨%Mc, %Mt, %Mₜ, %Mₛ, ⟨Hc, Hta, Ht, Hs⟩, Htaint, Hpub, #Hrel, %hc, %htag, -, -⟩
  ihave %hpublic : ⌜UntaggedOrPublic Mt borₛ⌝ $$ [Htoken Hta]
  · rw [scRel]
    icases Hsc with ⟨-, ⟨⟨%he, -⟩|⟨%t₁, %t₂, %he, -, -, -⟩⟩⟩
    · subst borₛ
      exact pure_intro trivial
    · subst borₛ
      dsimp only [tagToken]
      ihave %h := tkmap_lookup $$ Hta Htoken
      exact pure_intro h
  iexists Mc, Mt, Mₜ, Mₛ
  iframe Hc Hta Ht Hs
  isplitl [Htaint]
  · iapply tagTaintedInterp_preserve σₛ σₛ' (Nat.le_refl _) $$ Htaint
    intro l stk' he it hi
    have hs' := (forEach_dealloc_lookup_Some _ _ _ _ _ hss _ _ he).2
    exact .inr (.inr ⟨stk', hs', hi⟩)
  isplitl [Hpub]
  · iapply pubCidInterp_preserve_sub $$ Hpub
    · exact fun _ h => h
    · exact fun _ h => h
    · rfl
    · rfl
  isplit
  · unfold stateRel
    icases Hrel with ⟨-, -, -, -, -, Hstate⟩
    dsimp only [σₛ']
    isplit
    · exact pure_intro (InvAccessors.freeMem_dom σₛ σₜ lₛ (tsize Tₛ) hd)
    isplit
    · exact pure_intro rfl
    iframe %hsnp %hsnc %hscs
    iintro %l %hl
    obtain ⟨sc, he⟩ := Option.isSome_iff_exists.mp hl
    rcases freeMem_lookup_case l lₛ (tsize Tₛ) σₜ.shp with ⟨hi, heq⟩ | ⟨i, _, rfl, h⟩
    case inr => rw [h] at he; contradiction
    rw [heq] at he
    icases Hstate $$ %l %(Option.isSome_iff_exists.mpr ⟨_, he⟩) with ⟨Hpl|Hpr⟩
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
      rcases freeMem_lookup_case l lₛ (tsize Tₛ) σₛ.shp with ⟨_, he'⟩ | ⟨i, hi', he', _⟩
      · exact he'.trans hs'
      · exact False.elim (hi i hi' he')
    · iright
      iexact Hpr
  isplit
  · ipureintro
    intro c M hm
    obtain ⟨hin, hc'⟩ := hc c M hm
    refine ⟨hin, ?_⟩
    intro t L hl
    obtain ⟨hlt, hL⟩ := hc' t L hl
    refine ⟨hlt, ?_⟩
    intro l hi
    obtain ⟨stk, pm, hstk, hit, hpm⟩ := hL l hi
    obtain ⟨h₁, h₂⟩ := forEach_true_lookup_case_2 _ _ _ _ _ hst
    rcases block_case lₛ l (tsize Tₛ) with ho | ⟨i, hi', rfl⟩
    · exact ⟨stk, pm, (h₂ _ ho).trans hstk, hit, hpm⟩
    obtain ⟨stk₁, _, h₁, _, hde⟩ := h₁ _ hi'
    cases Option.some.inj (hstk.symm.trans h₁)
    obtain ⟨_, hde', _⟩ := Option.bind_eq_some_iff.mp hde
    obtain ⟨_, _, _, hfa, _⟩ := dealloc1_Some _ _ _ (Option.isSome_iff_exists.mpr ⟨_, hde'⟩)
    exact False.elim (hfa _ hit ⟨decide_eq_true hin, hpm⟩)
  isplit
  · ipureintro
    obtain ⟨htag, htd, hsd⟩ := htag
    refine ⟨?_, htd, hsd⟩
    intro t tk he
    obtain ⟨hlt, hls, hct, hcs, hag⟩ := htag t tk he
    refine ⟨hlt, hls, ?_, ?_, hag⟩
    · intro l sc hl
      refine locControlled_dealloc_update _ _ _ _ _ _ _ _ _ hst hwt ?_ (hct _ _ hl)
      rintro ⟨rfl, _⟩
      exact (Prod.mk.inj (Option.some.inj (he.symm.trans hpublic))).1
    · intro l sc hl
      refine locControlled_dealloc_update _ _ _ _ _ _ _ _ _ hss hws ?_ (hcs _ _ hl)
      rintro ⟨rfl, _⟩
      exact (Prod.mk.inj (Option.some.inj (he.symm.trans hpublic))).1
  isplit
  · exact pure_intro (base_step_wf _ _ _ _ _ _ hs hws)
  · exact pure_intro (base_step_wf _ _ _ _ _ _ ht hwt)

omit [SBorGS GF] in
@[rocq_alias simuliris.stacked_borrows.steps_refl.sim_copy_public_controlled_update]
theorem sim_copy_public_controlled_update (σ : State) (l l' : Loc) (bor : Tag) (T : Ty)
    (α' : Stacks) (t : PtrId) (tk : TagKind) (sc : Scalar)
    (hr : memoryRead σ.sst σ.scs l bor (tsize T) = some α') (hw : StateWf σ)
    (hb : bor = .tagged t → tk = .pub) (hc : LocControlled l' t tk sc σ) :
    LocControlled l' t tk sc ⟨σ.shp, α', σ.scs, σ.snp, σ.snc⟩ := by
  intro hp
  unfold memoryRead at hr
  have hsub := forEach_access1 _ _ _ _ _ _ _ hr
  have h : BorStatePre l' t tk σ := by
    cases tk with
    | local_ => trivial
    | pub | unq =>
      obtain ⟨st', pm, pro, he', hit, hpm⟩ := hp
      obtain ⟨st, he, hsub', _⟩ := hsub _ _ he'
      refine ⟨st, pm, pro, he, ?_, hpm⟩
      obtain ⟨⟨pm', tg', pro'⟩, hi, ht, hpr, hperm⟩ := hsub' _ hit
      dsimp only at ht hpr hperm
      rw [ht, hpr, ← hperm hpm]
      exact hi
  obtain ⟨ho, hm⟩ := hc h
  refine ⟨?_, hm⟩
  cases tk with
  | pub =>
    obtain ⟨st, pm, pro, he, hit, hpm⟩ := hp
    refine ⟨st, he, ?_⟩
    obtain ⟨st'', he'', ha⟩ := ho
    rcases forEach_lookup_case _ _ _ _ _ hr _ _ _ he'' he with rfl | ⟨hacc, _⟩
    · exact ha
    obtain ⟨⟨n, st'⟩, hacc', hst⟩ := Option.bind_eq_some_iff.mp hacc
    cases hst
    exact access1_activeSRO_preserving _ _ _ _ _ _ _ _ _ (hw.stackItem _ _ he'').2 hit hacc' ha
  | unq =>
    obtain ⟨st, pm, pro, he, hit, hpm⟩ := hp
    obtain ⟨st', he', pro', rest, hh⟩ := ho
    rcases forEach_lookup_case _ _ _ _ _ hr _ _ _ he' he with rfl | ⟨hacc, _⟩
    · exact ⟨_, he, pro', rest, hh⟩
    obtain ⟨⟨n, st''⟩, hacc', hst⟩ := Option.bind_eq_some_iff.mp hacc
    cases hst
    refine ⟨_, he, pro', ?_⟩
    have nd := (hw.stackItem _ _ he').2
    refine access1_head_preserving _ _ _ _ _ _ pm _ _ _ nd hpm ?_ hacc' ⟨rest, hh⟩
    have hi : Item.mk .unique (.tagged t) pro' ∈ st' := by rw [hh]; exact List.mem_cons_self
    have eq := access1_read_eq _ _ _ _ t _ _ _ nd hacc' hi hit hpm rfl rfl
    cases eq
    exact hit
  | local_ =>
    obtain ⟨st', he, ⟨n', hacc⟩ | heq⟩ := forEach_access1_lookup_inv _ _ _ _ _ _ _ hr _ _ ho
    · obtain ⟨it, hi, ht, _⟩ := access1_in_stack _ _ _ _ _ _ hacc
      rw [List.mem_singleton] at hi
      subst it
      cases hb ht.symm
    · exact heq.trans ho

@[rocq_alias simuliris.stacked_borrows.steps_refl.sim_copy_public]
theorem sim_copy_public (Φ : Expr → Expr → IProp GF) (π : ThreadId)
    (lₜ : Loc) (borₜ : Tag) (Tₜ : Ty) (lₛ : Loc) (borₛ : Tag) (Tₛ : Ty) :
    ⊢ rrel (.place lₜ borₜ Tₜ) (.place lₛ borₛ Tₛ) -∗
      (∀ vₜ vₛ, valueRel vₜ vₛ -∗ simE Φ π (.val vₜ) (ofResult (.val vₛ))) -∗
      simE Φ π (.copy (ofResult (.place lₜ borₜ Tₜ))) (.copy (ofResult (.place lₛ borₛ Tₛ))) := by
  dsimp only [ofResult_val, ofResult_place]
  iintro #Hplace Hsim
  iapply sim_lift_base_step_both (Λ := borLang)
  dsimp only [stateInterp, sborGS_simulirisGS]
  iintro %Pₜ %Pₛ %σₜ %σₛ %pool %K ⟨⟨HPt, HPs, Hbor⟩, %hsafe⟩
  imodintro
  dsimp only [rrel, scRel]
  ihave %he := and_elim_r $$ Hplace
  subst Tₛ
  icases and_elim_l $$ Hplace with ⟨%hl, Hptr⟩
  subst lₛ
  unfold borInterp borAuth
  icases Hbor with ⟨%Mc, %Mt, %Mₜ, %Mₛ, ⟨Hc, Hta, Ht, Hs⟩, Htaint, Hpub, #Hrel, %hc, %htag, %hws, %hwt⟩
  ihave %hsst := stateRel_stacks_eq $$ Hrel
  ihave %hscs := stateRel_calls_eq $$ Hrel
  ihave %hpub : ⌜UntaggedOrPublic Mt borₜ ∧ borₜ = borₛ⌝ $$ [Hptr Hta]
  · icases Hptr with ⟨⟨%ht, %hs⟩|⟨%t₁, %t₂, %ht, %hs, %he, Htoken⟩⟩
    · subst borₜ borₛ
      exact pure_intro ⟨trivial, rfl⟩
    · subst borₜ borₛ t₂
      dsimp only [tagToken]
      ihave %h := tkmap_lookup $$ Hta Htoken
      exact pure_intro ⟨h, rfl⟩
  obtain ⟨hpublic, hb⟩ := hpub
  subst borₜ
  obtain ⟨hpool, hsafe⟩ := hsafe
  rcases pool_safe_implies (hi := safe_implies_copy_place Pₛ σₛ lₜ borₛ Tₜ) hsafe hpool with
    ⟨vₛ, hrs, hss⟩ | hf
  case inr =>
    isplitr
    · ipureintro
      refine ⟨_, _, _, failedCopy_base_step' Pₜ σₜ lₜ borₛ Tₜ hwt ?_⟩
      rw [← hsst, ← hscs]
      exact hf
    iintro %eₜ' %efsₜ %σₜ' %ht
    have hcopy := head_copy_inv _ _ _ _ _ _ _ _ ht
    dsimp only [ofResult_val] at hcopy
    rcases hcopy with ⟨rfl, ⟨_, _, _, h, _⟩ | ⟨rfl, _, rfl⟩⟩
    · rw [← hsst, ← hscs, hf] at h
      contradiction
    imodintro
    have hs := failedCopy_base_step' Pₛ σₛ lₜ borₛ Tₜ hws hf
    iexists Expr.val (List.replicate (tsize Tₜ) .poison), ([] : List Expr), σₛ
    isplitr
    · exact pure_intro hs
    iframe HPt HPs
    isplitr [Hsim]
    rotate_left
    · isplitl [Hsim]
      · iapply Hsim
        generalize tsize Tₜ = n
        unfold valueRel
        iinduction n with
        | zero =>
          rw [List.replicate_zero]
          iapply bigSepL2_nil.mpr
          itrivial
        | succ n IH =>
          rw [List.replicate_succ, bigSepL2_cons.to_eq]
          iframe IH
          exact true_intro
      · iapply bigSepL2_nil.mpr
        itrivial
    iexists Mc, Mt, Mₜ, Mₛ
    iframe Hc Hta Ht Hs Htaint Hpub Hrel %hc %htag %hws %hwt
  obtain ⟨α', hss⟩ := Option.isSome_iff_exists.mp hss
  ihave %hdom : ⌜∀ i : Nat, i < tsize Tₜ → σₜ.shp[lₜ +ₗ i]?.isSome⌝ $$ []
  · ihave Hl := stateRel_heap_lookup_Some $$ Hrel
    have hm := (readMem_is_Some' ..).mpr (Option.isSome_iff_exists.mpr ⟨vₛ, hrs⟩)
    iapply pure_forall.mpr
    iintro %i
    iapply pure_imp.mpr
    iintro %hi
    ispecialize Hl $$ %(lₜ +ₗ i)
    ihave Hback := and_elim_r $$ Hl
    iapply Hback $$ %(mem_dom.mp (hm i hi))
  isplitr
  · ihave %hd := stateRel_dom_eq $$ Hrel
    ipureintro
    obtain ⟨vₜ, he⟩ := Option.isSome_iff_exists.mp (readMem_is_Some lₜ (tsize Tₜ) σₜ.shp (by
      intro m
      rw [hd]
      exact (readMem_is_Some' ..).mpr (Option.isSome_iff_exists.mpr ⟨_, hrs⟩) _))
    have ha : memoryRead σₜ.sst σₜ.scs lₜ borₛ (tsize Tₜ) = some α' := by
      rw [← hsst, ← hscs]
      exact hss
    exact ⟨_, _, _, copy_base_step' Pₜ σₜ lₜ borₛ Tₜ vₜ α' hwt he ha⟩
  iintro %eₜ' %efsₜ %σₜ' %ht
  have hcopy := head_copy_inv _ _ _ _ _ _ _ _ ht
  dsimp only [ofResult_val] at hcopy
  rcases hcopy with ⟨rfl, ⟨vₜ, α₀, hrt, hst, rfl, rfl⟩ | ⟨_, hf, _⟩⟩
  case inr =>
    rw [← hsst, ← hscs, hss] at hf
    contradiction
  have he : α₀ = α' := by
    rw [← hsst, ← hscs] at hst
    exact Option.some.inj (hst.symm.trans hss)
  subst α₀
  imodintro
  let σₛ' : State := ⟨σₛ.shp, α', σₛ.scs, σₛ.snp, σₛ.snc⟩
  have hs : BaseStep Pₛ (.copy (.place lₜ borₛ Tₜ)) σₛ (.val vₛ) σₛ' [] :=
    copy_base_step' _ _ _ _ _ _ _ hws hrs hss
  iexists Expr.val vₛ, ([] : List Expr), σₛ'
  isplitr
  · exact pure_intro hs
  iframe HPt HPs
  isplitr [Hsim]
  · iexists Mc, Mt, Mₜ, Mₛ
    iframe Hc Hta Ht Hs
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
    · ihave %hd := stateRel_dom_eq $$ Hrel
      ihave %hsnp := stateRel_snp_eq $$ Hrel
      ihave %hsnc := stateRel_snc_eq $$ Hrel
      rw [stateRel.eq_def scRel Mt Mₜ Mc _ σₛ']
      dsimp only [σₛ']
      isplit
      · exact pure_intro hd.symm
      isplit
      · exact pure_intro rfl
      iframe %hsnp %hsnc %hscs
      iintro %l Hl
      ihave H := stateRel_pub_or_priv $$ Hl Hrel
      dsimp only [pubLoc]
      iexact H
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
      refine ⟨?_, htd, hsd⟩
      intro t tk he
      obtain ⟨hlt, hls, hct, hcs, hag⟩ := htag t tk he
      refine ⟨hlt, hls, ?_, ?_, hag⟩
      · intro l sc hl
        refine sim_copy_public_controlled_update _ _ _ _ _ _ _ _ _ hst hwt ?_ (hct _ _ hl)
        intro h
        subst borₛ
        exact (Prod.mk.inj (Option.some.inj (he.symm.trans hpublic))).1
      · intro l sc hl
        refine sim_copy_public_controlled_update _ _ _ _ _ _ _ _ _ hss hws ?_ (hcs _ _ hl)
        intro h
        subst borₛ
        exact (Prod.mk.inj (Option.some.inj (he.symm.trans hpublic))).1
    isplit
    · exact pure_intro (base_step_wf _ _ _ _ _ _ hs hws)
    · exact pure_intro (base_step_wf _ _ _ _ _ _ ht hwt)
  isplitl [Hsim]
  rotate_left
  · iapply bigSepL2_nil.mpr
    itrivial
  iapply Hsim
  obtain ⟨hlt, hvt⟩ := readMem_values _ _ _ _ hrt
  obtain ⟨hls, hvs⟩ := readMem_values _ _ _ _ hrs
  unfold valueRel
  iapply (bigSepL2_forall (Φ := fun _ x y => scRel (GF := GF) x y)
    (fun _ _ _ => inferInstance)).mpr
  isplit
  · exact pure_intro (hlt.trans hls.symm)
  iintro %i %scₜ %scₛ %hit %his
  have hi : i < tsize Tₜ := by
    rw [← hlt]
    exact (List.getElem?_eq_some_iff.mp hit).choose
  ihave Hpl := stateRel_pub_if_not_priv scRel Mt Mₜ Mc σₜ σₛ (lₜ +ₗ i)
    $$ %(hdom i hi) Hrel []
  · ihave %hcall := stateRel_calls_eq $$ Hrel
    ihave %hstack := stateRel_stacks_eq $$ Hrel
    ipureintro
    intro t hp
    obtain ⟨stk, stk', he, _, ha⟩ := (forEach_lookup_case_2 _ _ _ _ _ hss).1 i hi
    refine priv_pub_access_UB _ .read _ _ _ _ stk _ _ _ _ ?_ ?_ hp htag hc hwt hpublic
    · rw [← hstack]
      exact he
    · obtain ⟨x, hx, _⟩ := Option.bind_eq_some_iff.mp ha
      rw [← hcall]
      exact Option.isSome_iff_exists.mpr ⟨x, hx⟩
  icases pubLoc_lookup $$ %(hdom i hi) Hpl with ⟨%scₜ', %scₛ', %hboth, Hsc⟩
  have het := Option.some.inj (hit.symm.trans ((hvt i hi).symm.trans hboth.1))
  have hes := Option.some.inj (his.symm.trans ((hvs i hi).symm.trans hboth.2))
  subst scₜ' scₛ'
  iexact Hsc

@[rocq_alias simuliris.stacked_borrows.steps_refl.sim_write_public]
theorem sim_write_public (Φ : Expr → Expr → IProp GF) (π : ThreadId)
    (lₜ : Loc) (borₜ : Tag) (Tₜ : Ty) (lₛ : Loc) (borₛ : Tag) (Tₛ : Ty) (vₜ' vₛ' : Value) :
    ⊢ rrel (.place lₜ borₜ Tₜ) (.place lₛ borₛ Tₛ) -∗ valueRel vₜ' vₛ' -∗
      simE Φ π (.val [.poison]) (.val [.poison]) -∗
      simE Φ π (.write (.place lₜ borₜ Tₜ) (.val vₜ')) (.write (.place lₛ borₛ Tₛ) (.val vₛ')) := by
  dsimp only [rrel]
  iintro #Hr #Hv Hsim
  ihave Hsc := and_elim_l $$ Hr
  ihave %he := and_elim_r $$ Hr
  subst Tₜ
  icases scRel_ptr_source $$ Hsc with ⟨%heq, Htoken⟩
  obtain ⟨hl, hb⟩ := Scalar.ptr.inj heq
  subst lₜ borₜ
  iapply sim_lift_base_step_both (Λ := borLang)
  dsimp only [stateInterp, sborGS_simulirisGS]
  iintro %Pₜ %Pₛ %σₜ %σₛ %pool %K ⟨⟨HPt, HPs, Hbor⟩, %hsafe⟩
  imodintro
  obtain ⟨hpool, hsafe⟩ := hsafe
  obtain ⟨hrs, hstack, hls⟩ := pool_safe_implies (hi := safe_implies_write Pₛ σₛ lₛ borₛ Tₛ vₛ') hsafe hpool
  obtain ⟨α', hss⟩ := Option.isSome_iff_exists.mp hstack
  ihave %hlt := valueRel_length $$ Hv
  ihave %hp := borInterp_get_pure $$ Hbor
  obtain ⟨hsst, hsnp, hsnc, hscs, hws, hwt, hd⟩ := hp
  isplitr
  · ipureintro
    refine ⟨_, _, _, write_base_step' Pₜ σₜ _ _ _ vₜ' α' (hlt.trans hls) ?_ ?_⟩
    · rw [← hd]
      intro n hn
      exact hrs _ (by omega)
    · rw [← hsst, ← hscs]
      exact hss
  iintro %eₜ' %efsₜ %σₜ' %ht
  obtain ⟨α₀, rfl, rfl, rfl, _, hin, hst⟩ := head_write_inv _ _ _ _ _ _ _ _ _ ht
  have he : α₀ = α' := by
    rw [← hsst, ← hscs] at hst
    exact Option.some.inj (hst.symm.trans hss)
  subst α₀
  imodintro
  let σₛ' : State := ⟨writeMem lₛ vₛ' σₛ.shp, α', σₛ.scs, σₛ.snp, σₛ.snc⟩
  have hs : BaseStep Pₛ (.write (.place lₛ borₛ Tₛ) (.val vₛ')) σₛ (.val [.poison]) σₛ' [] := by
    refine write_base_step' _ _ _ _ _ _ _ hls ?_ hss
    intro i hi
    rw [hd]
    exact hin i (by omega)
  iexists Expr.val [.poison], ([] : List Expr), σₛ'
  isplitr
  · exact pure_intro hs
  iframe HPt HPs
  isplitr [Hsim]
  rotate_left
  · iframe Hsim
    iapply bigSepL2_nil.mpr
    itrivial
  unfold borInterp borAuth
  icases Hbor with ⟨%Mc, %Mt, %Mₜ, %Mₛ, ⟨Hc, Hta, Ht, Hs⟩, Htaint, Hpub, #Hrel, %hc, %htag, -, -⟩
  ihave %hpublic : ⌜UntaggedOrPublic Mt borₛ⌝ $$ [Htoken Hta]
  · rw [scRel]
    icases Hsc with ⟨-, ⟨⟨%he, -⟩|⟨%t₁, %t₂, %he, -, -, -⟩⟩⟩
    · subst borₛ
      exact pure_intro trivial
    · subst borₛ
      dsimp only [tagToken]
      ihave %h := tkmap_lookup $$ Hta Htoken
      exact pure_intro h
  iexists Mc, Mt, Mₜ, Mₛ
  iframe Hc Hta Ht Hs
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
    iintro %l %hl
    obtain ⟨heq, heq'⟩ := writeMem_lookup lₛ vₛ' σₛ.shp
    rcases writeMem_lookup_case lₛ vₜ' σₜ.shp l with ⟨i, hi, rfl, hwrite⟩ | ⟨hi, hwrite⟩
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
      icases Hstate $$ %l %hl with ⟨Hpl|Hpr⟩
      · ileft
        have hs' := heq' l (fun i h => hi i (by omega))
        simp only [pubLoc, hwrite, hs']
        iexact Hpl
      · iright
        iexact Hpr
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
    refine ⟨?_, htd, hsd⟩
    intro t tk he
    obtain ⟨hlt', hls', hct, hcs, hag⟩ := htag _ _ he
    refine ⟨hlt', hls', ?_, ?_, hag⟩
    · intro l sc hl
      refine locControlled_write_update _ _ _ _ _ _ _ _ _ _ hwt ?_ hst (hlt.trans hls) (hct _ _ hl)
      rintro ⟨rfl, _⟩
      exact (Prod.mk.inj (Option.some.inj (he.symm.trans hpublic))).1
    · intro l sc hl
      refine locControlled_write_update _ _ _ _ _ _ _ _ _ _ hws ?_ hss hls (hcs _ _ hl)
      rintro ⟨rfl, _⟩
      exact (Prod.mk.inj (Option.some.inj (he.symm.trans hpublic))).1
  isplit
  · exact pure_intro (base_step_wf _ _ _ _ _ _ hs hws)
  · exact pure_intro (base_step_wf _ _ _ _ _ _ ht hwt)

@[rocq_alias simuliris.stacked_borrows.steps_refl.bor_interp_retag_public]
theorem borInterp_retag_public (σₛ σₜ : State) (c : CallId) (l : Loc) (ot : Tag)
    (rk : RetagKind) (kind : PointerKind) (T : Ty) (nt : Tag) (α' : Stacks) (nxtp' : PtrId)
    (hr : retag σₛ.sst σₛ.snp σₛ.scs c l ot rk kind T = some ((nt, α'), nxtp'))
    (hwt' : StateWf ⟨σₜ.shp, α', σₜ.scs, nxtp', σₜ.snc⟩)
    (hws' : StateWf ⟨σₛ.shp, α', σₛ.scs, nxtp', σₛ.snc⟩) :
    ⊢ scRel (.ptr l ot) (.ptr l ot) -∗ borInterp scRel σₜ σₛ ==∗
      scRel (.ptr l nt) (.ptr l nt) ∗
      borInterp scRel ⟨σₜ.shp, α', σₜ.scs, nxtp', σₜ.snc⟩ ⟨σₛ.shp, α', σₛ.scs, nxtp', σₛ.snc⟩ := by
  iintro Hsc Hbor
  unfold borInterp borAuth
  icases Hbor with ⟨%Mc, %Mt, %Mₜ, %Mₛ, ⟨Hc, Hta, Ht, Hs⟩, Htaint, Hpub, #Hrel, %hc, %htag, %hws, %hwt⟩
  rw [scRel]
  icases Hsc with ⟨-, #Hptr⟩
  ihave %hpublic : ⌜UntaggedOrPublic Mt ot⌝ $$ [Hta]
  · icases Hptr with ⟨⟨%he, -⟩|⟨%t₁, %t₂, %he, -, -, Htoken⟩⟩
    · subst ot
      exact pure_intro trivial
    · subst ot
      dsimp only [tagToken]
      ihave %h := tkmap_lookup $$ Hta Htoken
      exact pure_intro h
  let Mt' := if ot = nt then Mt else match (generalizing := false) nt with
    | .tagged t => Mt.insert t (.pub, ())
    | .untagged => Mt
  have hle := retag_change_nxtp _ _ _ _ _ _ _ _ _ _ _ _ hr
  have hnt := retag_change_tag _ _ _ _ _ _ _ _ _ _ _ _ hr
  ihave Hnt : |==> ((if ot = nt then iprop(True) else
      (match (generalizing := false) nt with | .tagged t => iprop(t $$ᵏ .pub) | .untagged => iprop(True))) ∗
      tkmapAuth (tagName GF) 1 Mt') $$ [Hta]
  · by_cases he : ot = nt
    · dsimp only [Mt']
      rw [ite_eq_left he, ite_eq_left he]
      imodintro
      iframe Hta
    · dsimp only [Mt']
      rw [ite_eq_right he, ite_eq_right he]
      rcases hnt with h | h
      · exact False.elim (he h.symm)
      cases nt with
      | untagged =>
        imodintro
        iframe Hta
      | tagged t =>
        obtain ⟨rfl, rfl⟩ := h
        imod tkmap_insert .pub σₛ.snp () $$ Hta with ⟨Hta, Ht'⟩
        · cases hh : Mt[σₛ.snp]? with
          | none => rfl
          | some x =>
            obtain ⟨tk, _⟩ := x
            exact False.elim (Nat.lt_irrefl _ (htag.1 _ _ hh).2.1)
        imodintro
        dsimp only [tagToken]
        iframe Hta Ht'
  imod Hnt with ⟨Hnt, Hta⟩
  imodintro
  isplitl [Hnt]
  · by_cases he : ot = nt
    · subst nt
      rw [scRel]
      iframe Hptr
      exact pure_intro rfl
    · rw [ite_eq_right he, scRel]
      isplit
      · exact pure_intro rfl
      cases nt with
      | tagged t =>
        iright
        iexists t, t
        dsimp only
        iframe Hnt
        isplit
        · exact pure_intro rfl
        isplit <;> exact pure_intro rfl
      | untagged =>
        ileft
        isplit <;> exact pure_intro rfl
  ihave %hrt : ⌜retag σₜ.sst σₜ.snp σₜ.scs c l ot rk kind T = some ((nt, α'), nxtp')⌝ $$ []
  · ihave %hscs := stateRel_calls_eq $$ Hrel
    ihave %hsst := stateRel_stacks_eq $$ Hrel
    ihave %hsnp := stateRel_snp_eq $$ Hrel
    ipureintro
    rw [← hscs, ← hsst, ← hsnp]
    exact hr
  ihave %hp := stateRel_get_pure $$ Hrel
  iexists Mc, Mt', Mₜ, Mₛ
  iframe Ht Hc Hta Hs
  isplitl [Htaint]
  · iapply tagTaintedInterp_retag _ _ _ _ _ _ _ _ _ _ hr $$ Htaint
  isplitl [Hpub]
  · dsimp only [pubCidInterp, callIdIsPublic]
    iexact Hpub
  isplit
  · unfold stateRel
    icases Hrel with ⟨%hd, %hsst, %hsnp, %hsnc, %hscs, Hstate⟩
    dsimp only
    isplit
    · exact pure_intro hd
    isplit
    · exact pure_intro rfl
    isplit
    · exact pure_intro rfl
    iframe %hsnc %hscs
    iintro %l' %hl
    icases Hstate $$ %l' %hl with ⟨Hpl|%hpriv⟩
    · ileft
      dsimp only [pubLoc]
      iexact Hpl
    iright
    ipureintro
    obtain ⟨t', tk', he, hm, htk⟩ := hpriv
    refine ⟨t', tk', ?_, hm, htk⟩
    dsimp only [Mt']
    split
    · exact he
    rename_i hne
    cases nt with
    | untagged => exact he
    | tagged t =>
      by_cases ht : t' = t
      · subst t'
        rcases hnt with hh | ⟨hh, _⟩
        · exact False.elim (hne hh.symm)
        · have hlt := (htag.1 _ _ he).2.1
          exact False.elim (Nat.ne_of_lt hlt hh)
      · rw [lookup_insert_ne ht]
        exact he
  isplit
  · ipureintro
    intro c' M' hc'
    obtain ⟨hin, hm⟩ := hc c' M' hc'
    refine ⟨hin, ?_⟩
    have hnp := retag_change_nxtp _ _ _ _ _ _ _ _ _ _ _ _ hr
    intro t' S hS
    obtain ⟨ht', hprot⟩ := hm t' S hS
    refine ⟨Nat.lt_of_lt_of_le ht' (hp.2.1 ▸ hnp), ?_⟩
    intro l' hl'
    obtain ⟨s, pm, hs, hit, hpm⟩ := hprot l' hl'
    obtain ⟨s', hs', hi'⟩ :=
      retag_item_active_preserving _ _ _ _ _ _ _ _ _ _ _ _ hrt l' s (.tagged t') c' pm hs hin hit
    exact ⟨s', pm, hs', hi', hpm⟩
  isplit
  · obtain ⟨htag, htd, hsd⟩ := htag
    obtain ⟨hsst, hsnp, hsnc, hscs⟩ := hp
    ipureintro
    refine ⟨?_, ?_, ?_⟩
    · intro t tk' hh
      have hcases : (nt = .tagged σₜ.snp ∧ t = σₜ.snp ∧ tk' = .pub ∧ nxtp' = σₜ.snp.succ) ∨
          Mt[t]? = some (tk', ()) := by
        dsimp only [Mt'] at hh
        split at hh
        · exact .inr hh
        rename_i hne
        cases nt with
        | untagged => exact .inr hh
        | tagged tn =>
          rcases hnt with he | ⟨he, hp'⟩
          · exact False.elim (hne he.symm)
          subst tn
          by_cases ht : t = σₛ.snp
          · subst t
            rw [Std.ExtTreeMap.getElem?_insert_self] at hh
            cases hh
            exact .inl ⟨congrArg Tag.tagged hsnp, hsnp, rfl, hp'.trans (congrArg Nat.succ hsnp)⟩
          · rw [lookup_insert_ne ht] at hh
            exact .inr hh
      rcases hcases with ⟨rfl, rfl, rfl, rfl⟩ | hh'
      · have htn : ∀ l' : Loc, Mₜ[(σₜ.snp, l')]? = none := by
          intro l'
          cases he : Mₜ[(σₜ.snp, l')]? with
          | none => rfl
          | some _ =>
            obtain ⟨⟨tk, _⟩, hh⟩ :=
              Option.isSome_iff_exists.mp (htd σₜ.snp l' (by rw [he]; rfl))
            exact False.elim (Nat.lt_irrefl _ (htag _ _ hh).1)
        have hsn : ∀ l' : Loc, Mₛ[(σₜ.snp, l')]? = none := by
          intro l'
          cases he : Mₛ[(σₜ.snp, l')]? with
          | none => rfl
          | some _ =>
            obtain ⟨⟨tk, _⟩, hh⟩ :=
              Option.isSome_iff_exists.mp (hsd σₜ.snp l' (by rw [he]; rfl))
            exact False.elim (Nat.lt_irrefl _ (htag _ _ hh).1)
        refine ⟨Nat.lt_succ_self _, Nat.lt_succ_self _, ?_, ?_,
          domAgreeOnTag_not_elem _ _ _ htn hsn⟩
        · intro l' sc he
          rw [htn] at he
          contradiction
        · intro l' sc he
          rw [hsn] at he
          contradiction
      · obtain ⟨hlt, hls, hct, hcs, hag⟩ := htag _ _ hh'
        refine ⟨Nat.lt_of_lt_of_le hls hle, Nat.lt_of_lt_of_le hls hle, ?_, ?_, hag⟩
        · intro l' sc hl
          refine locControlled_retag_update _ _ _ _ _ _ _ _ _ _ _ _ _ _ hwt hrt ?_ hlt (hct _ _ hl)
          intro he
          subst ot
          exact (Prod.mk.inj (Option.some.inj (hh'.symm.trans hpublic))).1
        · intro l' sc hl
          refine locControlled_retag_update _ _ _ _ _ _ _ _ _ _ _ _ _ _ hws hr ?_ hls (hcs _ _ hl)
          intro he
          subst ot
          exact (Prod.mk.inj (Option.some.inj (hh'.symm.trans hpublic))).1
    · dsimp only [Mt']
      split
      · exact htd
      cases nt with
      | untagged => exact htd
      | tagged _ => exact fun t l' h => lookup_insert_isSome'.mpr (.inr (htd t l' h))
    · dsimp only [Mt']
      split
      · exact hsd
      cases nt with
      | untagged => exact hsd
      | tagged _ => exact fun t l' h => lookup_insert_isSome'.mpr (.inr (hsd t l' h))
  iframe %hws' %hwt'

@[rocq_alias simuliris.stacked_borrows.steps_refl.sim_retag_public]
theorem sim_retag_public (lₜ lₛ : Loc) (ot os : Tag) (c : CallId) (kind : PointerKind)
    (T : Ty) (rk : RetagKind) (π : ThreadId) (Φ : Expr → Expr → IProp GF) :
    ⊢ valueRel [.ptr lₜ ot] [.ptr lₛ os] -∗
      (∀ nt, valueRel [.ptr lₜ nt] [.ptr lₛ nt] -∗
        simE Φ π (.val [.ptr lₜ nt]) (.val [.ptr lₛ nt])) -∗
      simE Φ π (.retag (.val [.ptr lₜ ot]) (.val [.callId c]) kind T rk)
        (.retag (.val [.ptr lₛ os]) (.val [.callId c]) kind T rk) := by
  rw [valueRel, bigSepL2_singleton.to_eq]
  iintro #Hsc Hsim
  icases scRel_ptr_source $$ Hsc with ⟨%he, Htoken⟩
  obtain ⟨hl, hb⟩ := Scalar.ptr.inj he
  subst lₜ os
  iapply sim_lift_base_step_both (Λ := borLang)
  dsimp only [stateInterp, sborGS_simulirisGS]
  iintro %Pₜ %Pₛ %σₜ %σₛ %pool %K ⟨⟨HPt, HPs, Hbor⟩, %hsafe⟩
  obtain ⟨hpool, hsafe⟩ := hsafe
  obtain ⟨c', ot', l', he₁, he₂, hc, hr⟩ :=
    pool_safe_implies (hi := safe_implies_retag Pₛ σₛ _ _ kind T rk) hsafe hpool
  simp only [List.cons.injEq, Scalar.ptr.injEq, Scalar.callId.injEq, and_true] at he₁ he₂
  obtain ⟨rfl, rfl⟩ := he₁
  subst c'
  ihave %hp := borInterp_get_pure $$ Hbor
  have hrt : (retag σₜ.sst σₜ.snp σₜ.scs c lₛ ot rk kind T).isSome := by
    rw [← hp.1, ← hp.2.1, ← hp.2.2.2.1]
    exact hr
  imodintro
  isplitr
  · ipureintro
    obtain ⟨⟨⟨nt, α⟩, n⟩, he'⟩ := Option.isSome_iff_exists.mp hrt
    exact ⟨_, _, _, retag_base_step' Pₜ _ _ _ _ _ _ _ _ _ _ (hp.2.2.2.1 ▸ hc) he'⟩
  iintro %eₜ' %efsₜ %σₜ' %ht
  obtain ⟨nt, α', nxtp', hret, rfl, rfl, rfl, hc'⟩ := head_retag_inv _ _ _ _ _ _ _ _ _ _ _ ht
  have hrs : retag σₛ.sst σₛ.snp σₛ.scs c lₛ ot rk kind T = some ((nt, α'), nxtp') := by
    rw [hp.1, hp.2.1, hp.2.2.2.1]
    exact hret
  have hs := retag_base_step' Pₛ _ _ _ _ _ _ _ _ _ _ hc hrs
  ihave %hw := borInterp_get_stateWf $$ Hbor
  imod borInterp_retag_public _ _ _ _ _ _ _ _ _ _ _ hrs
    (base_step_wf _ _ _ _ _ _ ht hw.1) (base_step_wf _ _ _ _ _ _ hs hw.2)
    $$ Hsc Hbor with ⟨Hsc', Hbor⟩
  imodintro
  iexists Expr.val [.ptr lₛ nt], ([] : List Expr), (⟨σₛ.shp, α', σₛ.scs, nxtp', σₛ.snc⟩ : State)
  isplitr
  · exact pure_intro hs
  iframe Hbor HPt HPs
  isplitl [Hsim Hsc']
  · iapply Hsim $$ %nt
    unfold valueRel
    iapply bigSepL2_singleton.mpr
    iexact Hsc'
  iapply bigSepL2_nil.mpr
  itrivial

@[rocq_alias simuliris.stacked_borrows.steps_refl.bor_interp_init_call]
theorem borInterp_init_call (σₜ σₛ : State) :
    ⊢ borInterp scRel σₜ σₛ ==∗ σₜ.snc @@ ∅ ∗
      borInterp scRel ⟨σₜ.shp, σₜ.sst, {σₜ.snc} ∪ σₜ.scs, σₜ.snp, σₜ.snc.succ⟩
        ⟨σₛ.shp, σₛ.sst, {σₛ.snc} ∪ σₛ.scs, σₛ.snp, σₛ.snc.succ⟩ := by
  unfold borInterp borAuth
  iintro ⟨%Mc, %Mt, %Mₜ, %Mₛ, ⟨Hc, Hta, Ht, Hs⟩, Htaint, Hpub, #Hrel, %hc, %htag, %hws, %hwt⟩
  ihave %hsnc := stateRel_snc_eq $$ Hrel
  have hf : Mc[σₜ.snc]? = none := by
    cases he : Mc[σₜ.snc]? with
    | none => rfl
    | some M' =>
      have hin := (hc _ _ he).1
      exact False.elim (Nat.lt_irrefl _ (hwt.cidAgree _ hin))
  imod ghost_map_insert σₜ.snc (∅ : CallSet) hf $$ Hc with ⟨Hc, Hcall⟩
  imodintro
  dsimp only [callSetToken, callSetIs]
  iframe Hcall
  iexists Mc.insert σₜ.snc ∅, Mt, Mₜ, Mₛ
  rw [partialMap_insert]
  iframe Hc Hta Ht Hs
  isplitl [Htaint]
  · dsimp only [tagTaintedInterp]
    iexact Htaint
  isplitl [Hpub]
  · iapply pubCidInterp_preserve_initCall $$ Hpub
    · exact fun _ h => h
    · exact fun _ h => h
    · rfl
    · rfl
  isplit
  · unfold stateRel
    icases Hrel with ⟨H₁, H₂, H₃, -, %hcs, H₆⟩
    dsimp only
    iframe H₁ H₂ H₃
    isplit
    · exact pure_intro (congrArg Nat.succ hsnc)
    isplit
    · ipureintro
      rw [hcs, hsnc]
    iintro %l %hl
    icases H₆ $$ %l %hl with ⟨Hpl|%hpriv⟩
    · ileft
      dsimp only [pubLoc]
      iexact Hpl
    iright
    ipureintro
    rcases hpriv with ⟨t, tk, htk, hm, rfl | ⟨rfl, c', M', he, hin⟩⟩
    · exact ⟨t, .local_, htk, hm, .inl rfl⟩
    refine ⟨t, .unq, htk, hm, .inr ⟨rfl, c', M', ?_, hin⟩⟩
    have hlt := hwt.cidAgree c' (hc _ _ he).1
    rw [lookup_insert_ne (Nat.ne_of_lt hlt), he]
  isplit
  · ipureintro
    intro c M' he
    by_cases hne : c = σₜ.snc
    · subst c
      rw [Std.ExtTreeMap.getElem?_insert_self] at he
      cases he
      refine ⟨mem_union.mpr (.inl (mem_singleton.mpr rfl)), ?_⟩
      intro t L hL
      simp at hL
    · rw [lookup_insert_ne hne] at he
      obtain ⟨hin, ha⟩ := hc c M' he
      exact ⟨mem_union.mpr (.inr hin), ha⟩
  isplit
  · exact pure_intro htag
  isplit
  · ipureintro
    obtain ⟨hd, hi, hn, ha⟩ := hws
    refine ⟨hd, ?_, hn, ?_⟩
    · intro l stk he
      obtain ⟨hstk, hnd⟩ := hi l stk he
      refine ⟨?_, hnd⟩
      intro it hit
      obtain ⟨ht, hp⟩ := hstk it hit
      refine ⟨ht, ?_⟩
      cases he : it.protector with
      | none => trivial
      | some c =>
        rw [he] at hp
        exact Nat.lt_succ_of_lt hp
    · intro c hh
      rcases mem_union.mp hh with h | h
      · rw [mem_singleton.mp h]
        exact Nat.lt_succ_self _
      · exact Nat.lt_succ_of_lt (ha c h)
  · ipureintro
    obtain ⟨hd, hi, hn, ha⟩ := hwt
    refine ⟨hd, ?_, hn, ?_⟩
    · intro l stk he
      obtain ⟨hstk, hnd⟩ := hi l stk he
      refine ⟨?_, hnd⟩
      intro it hit
      obtain ⟨ht, hp⟩ := hstk it hit
      refine ⟨ht, ?_⟩
      cases he : it.protector with
      | none => trivial
      | some c =>
        rw [he] at hp
        exact Nat.lt_succ_of_lt hp
    · intro c hh
      rcases mem_union.mp hh with h | h
      · rw [mem_singleton.mp h]
        exact Nat.lt_succ_self _
      · exact Nat.lt_succ_of_lt (ha c h)

@[rocq_alias simuliris.stacked_borrows.steps_refl.sim_init_call]
theorem sim_init_call (π : ThreadId) (Φ : Expr → Expr → IProp GF) :
    ⊢ (∀ c, c @@ ∅ -∗ simE Φ π (.val [.callId c]) (.val [.callId c])) -∗
      simE Φ π .initCall .initCall := by
  iintro Hsim
  iapply sim_lift_base_step_both (Λ := borLang)
  dsimp only [stateInterp, sborGS_simulirisGS]
  iintro %Pₜ %Pₛ %σₜ %σₛ %pool %K ⟨⟨HPt, HPs, Hbor⟩, -⟩
  ihave %hp := borInterp_get_pure $$ Hbor
  imod borInterp_init_call $$ Hbor with ⟨Hc, Hbor⟩
  imodintro
  isplitr
  · exact pure_intro ⟨_, _, _, initCall_base_step Pₜ σₜ⟩
  iintro %eₜ' %efsₜ %σₜ' %ht
  obtain ⟨c, he, rfl, rfl, rfl⟩ := head_initCall_inv _ _ _ _ _ ht
  imodintro
  iexists Expr.val [.callId σₛ.snc], ([] : List Expr), (⟨σₛ.shp, σₛ.sst, {σₛ.snc} ∪ σₛ.scs, σₛ.snp, σₛ.snc.succ⟩ : State)
  isplitr
  · exact pure_intro (initCall_base_step Pₛ σₛ)
  isplitr [Hsim Hc]
  rotate_left
  · isplitl [Hsim Hc]
    · rw [he, hp.2.2.1]
      iapply Hsim $$ %σₜ.snc Hc
    · iapply bigSepL2_nil.mpr
      itrivial
  iframe HPt HPs Hbor

@[rocq_alias simuliris.stacked_borrows.steps_refl.sim_cid_make_public]
theorem sim_cid_make_public (c : CallId) (eₜ eₛ : Expr) (π : ThreadId) (Φ : Expr → Expr → IProp GF) :
    ⊢ c @@ ∅ -∗ (scRel (.callId c) (.callId c) -∗ simE Φ π eₜ eₛ) -∗ simE Φ π eₜ eₛ := by
  iintro Hown Hsim
  iapply sim_updateSI (Λ := borLang)
  dsimp only [updateSI, stateInterp, sborGS_simulirisGS]
  iintro %Pₜ %σₜ %Pₛ %σₛ %pool ⟨HPt, HPs, Hbor⟩
  unfold borInterp borAuth
  icases Hbor with ⟨%Mc, %Mt, %Mₜ, %Mₛ, ⟨Hc, Hta, Ht, Hs⟩, Htaint, Hpub, #Hrel, %hc, %htag, %hws, %hwt⟩
  imod callId_make_public $$ Hpub Hown with ⟨#Hpublic, Hpub⟩
  imodintro
  isplitr [Hsim]
  · iframe HPt HPs
    iexists Mc, Mt, Mₜ, Mₛ
    iframe Hc Hta Ht Hs Htaint Hpub Hrel %hc %htag %hws %hwt
  iapply Hsim
  rw [scRel]
  iframe Hpublic
  exact pure_intro rfl

@[rocq_alias simuliris.stacked_borrows.steps_refl.bor_interp_end_call_own]
theorem borInterp_end_call_own (c : CallId) (σₜ σₛ : State) :
    ⊢ borInterp scRel σₜ σₛ -∗ c @@ ∅ ==∗
      ⌜c ∈ σₜ.scs ∧ c ∈ σₛ.scs⌝ ∗ borInterp scRel (stateUpdCalls (fun cs => cs \ {c}) σₜ)
        (stateUpdCalls (fun cs => cs \ {c}) σₛ) := by
  unfold borInterp borAuth
  iintro ⟨%Mc, %Mt, %Mₜ, %Mₛ, ⟨Hc, Hta, Ht, Hs⟩, Htaint, Hpub, #Hrel, %hc, %htag, %hws, %hwt⟩ Hcall
  dsimp only [callSetToken, callSetIs]
  ihave %hlook := ghost_map_lookup $$ Hc Hcall
  imod ghost_map_delete $$ Hc Hcall with Hc
  imodintro
  ihave %hcs := stateRel_calls_eq $$ Hrel
  isplitr
  · have ht := (hc _ _ hlook).1
    exact pure_intro ⟨ht, hcs.symm ▸ ht⟩
  iexists Mc.erase c, Mt, Mₜ, Mₛ
  rw [partialMap_delete]
  iframe Hc Hta Ht Hs
  isplitl [Htaint]
  · dsimp only [tagTaintedInterp, stateUpdCalls]
    iexact Htaint
  isplitl [Hpub]
  · iapply pubCidInterp_preserve_sub $$ Hpub
    · exact fun _ h => (mem_diff.mp h).1
    · exact fun _ h => (mem_diff.mp h).1
    · rfl
    · rfl
  isplit
  · unfold stateRel
    icases Hrel with ⟨H₁, H₂, H₃, H₄, %he, H₆⟩
    dsimp only [stateUpdCalls]
    iframe H₁ H₂ H₃ H₄
    isplit
    · ipureintro
      rw [he]
    iintro %l %hl
    icases H₆ $$ %l %hl with ⟨Hpl|%hpriv⟩
    · ileft
      dsimp only [pubLoc]
      iexact Hpl
    iright
    ipureintro
    rcases hpriv with ⟨t, tk, htk, hm, rfl | ⟨rfl, c', M', he', hin'⟩⟩
    · exact ⟨t, .local_, htk, hm, .inl rfl⟩
    refine ⟨t, .unq, htk, hm, .inr ⟨rfl, c', M', ?_, hin'⟩⟩
    have hne : c ≠ c' := by
      intro heq
      subst c'
      cases Option.some.inj (he'.symm.trans hlook)
      obtain ⟨L, hL, _⟩ := hin'
      simp at hL
    rw [lookup_erase_ne hne.symm, he']
  isplit
  · exact pure_intro (callSetInterp_remove c Mc σₜ hc)
  isplit
  · exact pure_intro htag
  isplit
  · ipureintro
    obtain ⟨hd, hi, hn, ha⟩ := hws
    exact ⟨hd, hi, hn, fun c' h => ha c' (mem_diff.mp h).1⟩
  · ipureintro
    obtain ⟨hd, hi, hn, ha⟩ := hwt
    exact ⟨hd, hi, hn, fun c' h => ha c' (mem_diff.mp h).1⟩

@[rocq_alias simuliris.stacked_borrows.steps_refl.sim_endcall_own]
theorem sim_endcall_own (c : CallId) (π : ThreadId) (Φ : Expr → Expr → IProp GF) :
    ⊢ c @@ ∅ -∗ simE Φ π (.val [.poison]) (.val [.poison]) -∗
      simE Φ π (.endCall (.val [.callId c])) (.endCall (.val [.callId c])) := by
  iintro Hcall Hsim
  iapply sim_lift_base_step_both (Λ := borLang)
  dsimp only [stateInterp, sborGS_simulirisGS]
  iintro %Pₜ %Pₛ %σₜ %σₛ %pool %K ⟨⟨HPt, HPs, Hbor⟩, -⟩
  imod borInterp_end_call_own $$ Hbor Hcall with ⟨%hc, Hbor⟩
  imodintro
  isplitr
  · exact pure_intro ⟨_, _, _, endCall_base_step Pₜ σₜ c hc.1⟩
  iintro %eₜ' %efsₜ %σₜ' %ht
  obtain ⟨_, rfl, rfl, rfl⟩ := head_endCall_inv _ _ _ _ _ _ ht
  imodintro
  iexists Expr.val [.poison], ([] : List Expr), stateUpdCalls (fun cs => cs \ {c}) σₛ
  isplitr
  · exact pure_intro (endCall_base_step Pₛ σₛ c hc.2)
  isplitr [Hsim]
  rotate_left
  · iframe Hsim
    iapply bigSepL2_nil.mpr
    itrivial
  iframe HPt HPs Hbor

@[rocq_alias simuliris.stacked_borrows.steps_refl.bor_interp_end_call]
theorem borInterp_end_call (c : CallId) (σₜ σₛ : State) (hin : c ∈ σₛ.scs) :
    ⊢ borInterp scRel σₜ σₛ -∗ pubCid c ==∗
      ⌜c ∈ σₜ.scs⌝ ∗ borInterp scRel (stateUpdCalls (fun cs => cs \ {c}) σₜ)
        (stateUpdCalls (fun cs => cs \ {c}) σₛ) := by
  unfold borInterp borAuth
  iintro ⟨%Mc, %Mt, %Mₜ, %Mₛ, ⟨Hc, Hta, Ht, Hs⟩, Htaint, Hpub, #Hrel, %hc, %htag, %hws, %hwt⟩ Hcall
  have hlt := hws.cidAgree c hin
  ihave %hscs := stateRel_calls_eq $$ Hrel
  ihave %hsnc := stateRel_snc_eq $$ Hrel
  icases pubCid_endCall σₛ σₜ c hin hlt (hsnc ▸ hlt) $$ Hcall Hpub with ⟨Hcall, Hpub⟩
  dsimp only [callSetToken, callSetIs]
  ihave %hlook := ghost_map_lookup $$ Hc Hcall
  imod ghost_map_delete $$ Hc Hcall with Hc
  imodintro
  ihave %hcs := stateRel_calls_eq $$ Hrel
  isplitr
  · have ht := (hc _ _ hlook).1
    exact pure_intro ht
  iexists Mc.erase c, Mt, Mₜ, Mₛ
  rw [partialMap_delete]
  iframe Hc Hta Ht Hs
  isplitl [Htaint]
  · dsimp only [tagTaintedInterp, stateUpdCalls]
    iexact Htaint
  isplitl [Hpub]
  · iapply pubCidInterp_preserve_sub $$ Hpub
    · exact fun _ h => h
    · exact fun _ h => h
    · rfl
    · rfl
  isplit
  · unfold stateRel
    icases Hrel with ⟨H₁, H₂, H₃, H₄, %he, H₆⟩
    dsimp only [stateUpdCalls]
    iframe H₁ H₂ H₃ H₄
    isplit
    · ipureintro
      rw [he]
    iintro %l %hl
    icases H₆ $$ %l %hl with ⟨Hpl|%hpriv⟩
    · ileft
      dsimp only [pubLoc]
      iexact Hpl
    iright
    ipureintro
    rcases hpriv with ⟨t, tk, htk, hm, rfl | ⟨rfl, c', M', he', hin'⟩⟩
    · exact ⟨t, .local_, htk, hm, .inl rfl⟩
    refine ⟨t, .unq, htk, hm, .inr ⟨rfl, c', M', ?_, hin'⟩⟩
    have hne : c ≠ c' := by
      intro heq
      subst c'
      cases Option.some.inj (he'.symm.trans hlook)
      obtain ⟨L, hL, _⟩ := hin'
      simp at hL
    rw [lookup_erase_ne hne.symm, he']
  isplit
  · exact pure_intro (callSetInterp_remove c Mc σₜ hc)
  isplit
  · exact pure_intro htag
  isplit
  · ipureintro
    obtain ⟨hd, hi, hn, ha⟩ := hws
    exact ⟨hd, hi, hn, fun c' h => ha c' (mem_diff.mp h).1⟩
  · ipureintro
    obtain ⟨hd, hi, hn, ha⟩ := hwt
    exact ⟨hd, hi, hn, fun c' h => ha c' (mem_diff.mp h).1⟩

@[rocq_alias simuliris.stacked_borrows.steps_refl.sim_endcall]
theorem sim_endcall (π : ThreadId) (Φ : Expr → Expr → IProp GF) (c c' : CallId) :
    ⊢ scRel (.callId c') (.callId c) -∗ simE Φ π (.val [.poison]) (.val [.poison]) -∗
      simE Φ π (.endCall (.val [.callId c'])) (.endCall (.val [.callId c])) := by
  iintro #Hsc Hsim
  iapply sim_lift_base_step_both (Λ := borLang)
  dsimp only [stateInterp, sborGS_simulirisGS]
  iintro %Pₜ %Pₛ %σₜ %σₛ %pool %K ⟨⟨HPt, HPs, Hbor⟩, %hsafe⟩
  obtain ⟨hpool, hsafe⟩ := hsafe
  obtain ⟨c₀, he, hin⟩ := pool_safe_implies (hi := safe_implies_endcall Pₛ σₛ [.callId c]) hsafe hpool
  cases he
  icases scRel_cid_source $$ Hsc with ⟨%he, Hpub⟩
  obtain h := Scalar.callId.inj he
  subst c'
  imod borInterp_end_call c σₜ σₛ hin $$ Hbor Hpub with ⟨%hc, Hbor⟩
  imodintro
  isplitr
  · exact pure_intro ⟨_, _, _, endCall_base_step Pₜ σₜ c hc⟩
  iintro %eₜ' %efsₜ %σₜ' %ht
  obtain ⟨_, rfl, rfl, rfl⟩ := head_endCall_inv _ _ _ _ _ _ ht
  imodintro
  iexists Expr.val [.poison], ([] : List Expr), stateUpdCalls (fun cs => cs \ {c}) σₛ
  isplitr
  · exact pure_intro (endCall_base_step Pₛ σₛ c hin)
  isplitr [Hsim]
  rotate_left
  · iframe Hsim
    iapply bigSepL2_nil.mpr
    itrivial
  iframe HPt HPs Hbor

@[rocq_alias simuliris.stacked_borrows.steps_refl.sim_call]
theorem sim_call (fn : FName) (rₜ rₛ : Result) (π : ThreadId) (Φ : Expr → Expr → IProp GF) :
    ⊢ rrel rₜ rₛ -∗ (∀ rₜ rₛ, rrel rₜ rₛ -∗ Φ (ofResult rₜ) (ofResult rₛ)) -∗
      simE Φ π (.call (.val [.fnPtr fn]) (ofResult rₜ)) (.call (.val [.fnPtr fn]) (ofResult rₛ)) :=
  sim_lift_call (Λ := borLang) Φ fn rₜ rₛ π

@[rocq_alias simuliris.stacked_borrows.steps_refl.sim_while_while]
theorem sim_while_while (inv : IProp GF) (cₜ cₛ bₜ bₛ : Expr) (π : ThreadId)
    (Ψ : Expr → Expr → IProp GF) :
    ⊢ inv -∗
      □ (inv -∗ simE (fun t s => iprop(Ψ t s ∨ (⌜t = .while_ cₜ bₜ⌝ ∗ ⌜s = .while_ cₛ bₛ⌝ ∗ inv))) π
        sb(if: ~cₜ then (~bₜ ;; while: ~cₜ do ~bₜ od) else #[☠])
        sb(if: ~cₛ then (~bₛ ;; while: ~cₛ do ~bₛ od) else #[☠])) -∗
      simE Ψ π (.while_ cₜ bₜ) (.while_ cₛ bₛ) := by
  iintro Hinit #Hstep
  iapply sim_lift_coind_pure (Λ := borLang) inv _ _ _ _ Ψ π True True
    (ht := pure_while cₜ bₜ) (hs := pure_while cₛ bₛ) trivial trivial $$ Hstep Hinit

@[rocq_alias simuliris.stacked_borrows.steps_refl.sim_fork]
theorem sim_fork (π : ThreadId) (eₜ eₛ : Expr) (Ψ : Expr → Expr → IProp GF) :
    ⊢ simE Ψ π (.val [.poison]) (.val [.poison]) -∗ (∀ π', simV rrel π' eₜ eₛ) -∗
      simE Ψ π (.fork eₜ) (.fork eₛ) := by
  iintro Hval Hsim
  iapply sim_lift_base_step_both (Λ := borLang)
  iintro %Pₜ %Pₛ %σₜ %σₛ %pool %K ⟨Hstate, %hsafe⟩
  imodintro
  isplitr
  · exact pure_intro ⟨_, _, _, BaseStep.headPure (P := Pₜ) σₜ _ _ _ (.fork eₜ)⟩
  iintro %eₜ' %efsₜ %σₜ' %ht
  inv_base_step
  imodintro
  iexists Expr.val [.poison], [eₛ], σₛ
  isplitr
  · exact pure_intro (BaseStep.headPure (P := Pₛ) σₛ _ _ _ (.fork eₛ))
  dsimp only [stateInterp, extRel, sborGS_simulirisGS, sim, simStutter, simDef]
  iframe Hstate Hval
  iapply bigSepL2_singleton.mpr
  iapply Hsim

end Lifting
end Simuliris.StackedBorrows
