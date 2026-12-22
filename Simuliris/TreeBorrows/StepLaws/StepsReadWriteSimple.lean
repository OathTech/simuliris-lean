/-
Copyright (c) Iris developers and Simuliris developers
Released under the BSD 3-Clause license as described in LICENSE.
Port of simuliris/theories/tree_borrows/step_laws/steps_read_write_simple.v at 669e5f6.
-/
module

public import Iris.ProofMode
public import Simuliris.BaseLogic.GenSimProg
public import Simuliris.Simulation.Slsls
public import Simuliris.TreeBorrows.Defs
public import Simuliris.TreeBorrows.ClassInstances
public import Simuliris.TreeBorrows.LogicalState

import Iris.Instances.Lib.GhostMap
import Simuliris.Simulation.Lifting
import Simuliris.TreeBorrows.TkmapView
import Simuliris.TreeBorrows.Wishlist
import Simuliris.TreeBorrows.StepsProgress
import Simuliris.TreeBorrows.StepsInv
import Simuliris.TreeBorrows.InvAccessors
import Simuliris.TreeBorrows.TreesEqual.TreesEqualBase
import Simuliris.TreeBorrows.TreesEqual.RandomLemmas
import Simuliris.TreeBorrows.TreesEqual.TreesEqualMoreAccess
import Simuliris.TreeBorrows.TreesEqual.TreesEqualPreservedByAccess
import Simuliris.TreeBorrows.EarlyProofmode

/-! Zero-sized steps and lockstep public copies and writes. -/

@[expose] public section

namespace Simuliris.TreeBorrows

open BorLang GMap Stdpp Iris Iris.BI Iris.Std BigSepM BigSepL BigSepL2

local stepindex Nat
local bi (IProp GF)

variable {GF : BundledGFunctors} [SBorGS GF]

local notation "simE" => simExpr (Λ := borLang)
local notation "simV" => sim (Λ := borLang)

section Lifting

open scoped SimProof

@[rocq_alias simuliris.tree_borrows.step_laws.steps_read_write_simple.target_copy_zero]
theorem target_copy_zero (l : Loc) (t : Tag) (Ψ : Expr → IProp GF) :
    ⊢ targetRed (Λ := borLang) (.val []) Ψ -∗
      targetRed (Λ := borLang) (.copy (.place l t 0)) Ψ := by
  iintro Hsim
  iapply targetRed_lift_base_step (Λ := borLang)
  dsimp only [stateInterp, sborGS_simulirisGS]
  iintro %Pₜ %σₜ %Pₛ %σₛ %pool ⟨HPt, HPs, Hbor⟩
  ihave %hw := borInterp_get_stateWf $$ Hbor
  imodintro
  obtain ⟨b, z⟩ := l
  isplitr
  · ipureintro
    exact ⟨Expr.val [], σₜ, [], BaseStep.headImpure σₜ _ _ _ _ _ _ _ _ _ (.copy _ _ _ _ [] rfl) (.zeroCopy _ _ _ _ rfl)⟩
  iintro %e' %efs %σ' %ht
  obtain ⟨rfl, ts, v, rfl, rfl, _, h⟩ := head_copy_inv _ _ _ _ _ _ _ _ ht
  rcases h with ⟨_, _, hne⟩|⟨_, rfl, rfl⟩
  · contradiction
  imodintro
  isplitr
  · exact pure_intro rfl
  iframe HPt HPs Hsim
  iexact Hbor

@[rocq_alias simuliris.tree_borrows.step_laws.steps_read_write_simple.source_copy_zero]
theorem source_copy_zero (l : Loc) (t : Tag) (π : ThreadId) (Ψ : Expr → IProp GF) :
    ⊢ sourceRed (Λ := borLang) (.val []) π Ψ -∗
      sourceRed (Λ := borLang) (.copy (.place l t 0)) π Ψ := by
  iintro Hsim
  iapply sourceRed_lift_base_step (Λ := borLang)
  dsimp only [stateInterp, sborGS_simulirisGS]
  iintro %Pₜ %σₜ %Pₛ %σₛ %pool %K ⟨⟨HPt, HPs, Hbor⟩, -⟩
  imodintro
  obtain ⟨b, z⟩ := l
  iexists Expr.val [], σₛ
  isplitr
  · ipureintro
    exact BaseStep.headImpure σₛ _ _ _ _ _ _ _ _ _ (.copy _ _ _ _ [] rfl) (.zeroCopy _ _ _ _ rfl)
  imodintro
  iframe HPt HPs Hbor
  iexact Hsim

@[rocq_alias simuliris.tree_borrows.step_laws.steps_read_write_simple.target_write_zero]
theorem target_write_zero (l : Loc) (t : Tag) (Ψ : Expr → IProp GF) :
    ⊢ targetRed (Λ := borLang) (.val [.poison]) Ψ -∗
      targetRed (Λ := borLang) (.write (.place l t 0) (.val [])) Ψ := by
  iintro Hsim
  iapply targetRed_lift_base_step (Λ := borLang)
  dsimp only [stateInterp, sborGS_simulirisGS]
  iintro %Pₜ %σₜ %Pₛ %σₛ %pool ⟨HPt, HPs, Hbor⟩
  ihave %hw := borInterp_get_stateWf $$ Hbor
  imodintro
  obtain ⟨b, z⟩ := l
  isplitr
  · ipureintro
    exact ⟨Expr.val [.poison], σₜ, [], BaseStep.headImpure σₜ _ _ _ _ _ _ _ _ _ (.write _ _ _ _ _ rfl (by simp))
      (.zeroWrite _ _ _ _ rfl)⟩
  iintro %e' %efs %σ' %ht
  obtain ⟨ts, rfl, rfl, rfl, _, _, h⟩ := head_write_inv _ _ _ _ _ _ _ _ _ ht
  rcases h with ⟨_, _, hne⟩|⟨_, rfl⟩
  · contradiction
  imodintro
  isplitr
  · exact pure_intro rfl
  iframe HPt HPs Hsim
  dsimp only [writeMem]
  iexact Hbor

@[rocq_alias simuliris.tree_borrows.step_laws.steps_read_write_simple.source_write_zero]
theorem source_write_zero (l : Loc) (t : Tag) (v : Value) (π : ThreadId) (Ψ : Expr → IProp GF) :
    ⊢ (⌜v = []⌝ -∗ sourceRed (Λ := borLang) (.val [.poison]) π Ψ) -∗
      sourceRed (Λ := borLang) (.write (.place l t 0) (.val v)) π Ψ := by
  iintro Hsim
  iapply sourceRed_safe_implies (Λ := borLang) (v.length = 0) _ _ _
    (fun P σ => safe_implies_write_weak P σ l t 0 v)
  iintro %hv
  have he := List.length_eq_zero_iff.mp hv
  subst v
  iapply sourceRed_lift_base_step (Λ := borLang)
  dsimp only [stateInterp, sborGS_simulirisGS]
  iintro %Pₜ %σₜ %Pₛ %σₛ %pool %K ⟨⟨HPt, HPs, Hbor⟩, -⟩
  imodintro
  obtain ⟨b, z⟩ := l
  iexists Expr.val [.poison], σₛ
  isplitr
  · ipureintro
    exact BaseStep.headImpure σₛ _ _ _ _ _ _ _ _ _ (.write _ _ _ _ _ rfl (by simp))
      (.zeroWrite _ _ _ _ rfl)
  imodintro
  iframe HPt HPs Hbor
  iapply Hsim
  exact pure_intro rfl

private theorem access_call_interp (σ : State) (ts : Trees) (h : Mem) (k : AccessKind)
    (l : Loc) (t : Tag) (sz : Nat) (P : Tag → Loc → Prop) (Mc : CallMap)
    (hw : StateWf σ)
    (ha : applyWithinTrees (memoryAccess k σ.scs t (l.2, sz)) l.1 σ.strs = some ts)
    (hc : CallSetInterp P Mc σ) : CallSetInterp P Mc ⟨h, ts, σ.scs, σ.snp, σ.snc⟩ := by
  refine ⟨?_, hc.2⟩
  intro c M hm
  obtain ⟨hin, hp⟩ := hc.1 _ _ hm
  refine ⟨hin, ?_⟩
  intro tg L hl
  obtain ⟨hv, hp'⟩ := hp _ _ hl
  refine ⟨hv, ?_⟩
  intro x ps hx
  exact tag_protected_preserved_by_access t tg x σ.scs c _ _ k _ _ _ false ps P
    hw.treeUnq ha hin (hp' x ps hx)

@[rocq_alias simuliris.tree_borrows.step_laws.steps_read_write_simple.sim_copy_public]
theorem sim_copy_public (Φ : Expr → Expr → IProp GF) (π : ThreadId)
    (lₜ : Loc) (tₜ : Tag) (sz : Nat) (lₛ : Loc) (tₛ : Tag) (szₜ : Nat) :
    ⊢ rrel (.place lₜ tₜ szₜ) (.place lₛ tₛ sz) -∗
      (∀ vₜ vₛ, valueRel vₜ vₛ -∗ simE Φ π (.val vₜ) (ofResult (.val vₛ))) -∗
      simE Φ π (.copy (ofResult (.place lₜ tₜ szₜ))) (.copy (ofResult (.place lₛ tₛ sz))) := by
  dsimp only [ofResult_val, ofResult_place, rrel]
  iintro #Hr Hsim
  ihave Hsc := and_elim_l $$ Hr
  ihave %he := and_elim_r $$ Hr
  subst szₜ
  by_cases hne : sz = 0
  · subst sz
    target_apply (.copy _) using target_copy_zero as
    source_apply (.copy _) using source_copy_zero as
    iapply Hsim
    unfold valueRel
    iapply bigSepL2_nil.mpr
    itrivial
  icases scRel_ptr_source $$ Hsc with ⟨%heq, Htoken⟩
  obtain ⟨hl, hb⟩ := Scalar.ptr.inj heq
  subst lₜ tₜ
  iapply sim_lift_base_step_both (Λ := borLang)
  dsimp only [stateInterp, sborGS_simulirisGS]
  iintro %Pₜ %Pₛ %σₜ %σₛ %pool %K ⟨⟨HPt, HPs, Hbor⟩, %hsafe⟩
  imodintro
  obtain ⟨hpool, hsafe⟩ := hsafe
  ihave %hp := borInterp_get_pure $$ Hbor
  obtain ⟨htrees, hsnp, hsnc, hscs, hws, hwt, hd⟩ := hp
  rcases pool_safe_implies (hi := safe_implies_copy_place Pₛ σₛ lₛ tₛ sz) hsafe hpool with
    ⟨vₛ, hrs, hcs, haa, _⟩ | ⟨_, _, hf⟩
  case inr => contradiction
  obtain ⟨tsₛ, has⟩ := Option.isSome_iff_exists.mp haa
  have hct := (trees_equal_same_tags _ _ _ _ _ _ htrees).mp hcs
  obtain ⟨tsₜ, hat⟩ := Option.isSome_iff_exists.mp
    (trees_equal_allows_more_access _ _ _ _ _ _ _ _ htrees hws.treeUnq hwt.treeUnq
      (by rw [hscs]; exact hwt.treeNotDisabled) hwt.treeMoreInit hcs (fun _ => rfl) haa)
  have htrees' := trees_equal_preserved_by_access _ hws.treeUnq hwt.treeUnq
    hws.treeMoreActive hwt.treeMoreActive hws.treeNoActiveCousins
    (by rw [hscs]; exact hwt.treeNoActiveCousins) htrees hcs has hat
  rw [hscs] at hat
  have hr : (readMem lₛ sz σₜ.shp).isSome := by
    rw [← readMem_is_Some', ← hd, readMem_is_Some']
    exact Option.isSome_iff_exists.mpr ⟨_, hrs⟩
  obtain ⟨vₜ, hrt⟩ := Option.isSome_iff_exists.mp hr
  isplitr
  · exact pure_intro ⟨_, _, _, copy_base_step' Pₜ σₜ lₛ tₛ sz vₜ tsₜ hwt hct hrt hat⟩
  iintro %eₜ' %efsₜ %σₜ' %ht
  obtain ⟨rfl, ts₀, v₀, rfl, rfl, hr₀, hpos⟩ := head_copy_inv _ _ _ _ _ _ _ _ ht
  obtain ⟨_, hat₀, _⟩ := hpos.resolve_right (fun h => hne h.1)
  have hv := Option.some.inj (hr₀.symm.trans hrt)
  have he := Option.some.inj (hat₀.symm.trans hat)
  subst ts₀ v₀
  imodintro
  let σₛ' : State := ⟨σₛ.shp, tsₛ, σₛ.scs, σₛ.snp, σₛ.snc⟩
  have hs : BaseStep Pₛ (.copy (.place lₛ tₛ sz)) σₛ (.val vₛ) σₛ' [] :=
    copy_base_step' Pₛ σₛ lₛ tₛ sz vₛ tsₛ hws hcs hrs has
  iexists Expr.val vₛ, ([] : List Expr), σₛ'
  isplitr
  · exact pure_intro hs
  iframe HPt HPs
  unfold borInterp borInterpInner borAuth
  icases Hbor with ⟨%Mc, %Mt, %Mₜ, %Mₛ, ⟨Hc, Hta, Ht, Hs⟩, Htaint, Hpub, #Hrel, %hc, %htag, -, -⟩
  dsimp only [tagToken]
  ihave %hpub := tkmap_lookup $$ Hta Htoken
  isplitr [Hsim]
  · iexists Mc, Mt, Mₜ, Mₛ
    iframe Hc Hta Ht Hs
    isplitl [Htaint]
    · unfold tagTaintedInterp
      icases Htaint with ⟨%M, Hm, Hdis⟩
      iexists M
      iframe Hm
      iintro %t' %l' %hl'
      icases Hdis $$ %t' %l' %hl' with ⟨Htaint, %hd'⟩
      iframe Htaint
      ipureintro
      exact disabled_tag_tree_apply_access_irreversible _ (b := false) (k := .read)
        (r := (lₛ.2, sz)) hd' hcs hws.treeUnq has
    isplitl [Hpub]
    · iapply pubCidInterp_preserve_sub $$ Hpub
      · exact fun _ h => h
      · exact fun _ h => h
      · rfl
      · rfl
    isplit
    · rw [stateRel.eq_def (GF := GF) scRel Mt Mₜ Mc _ σₛ']
      dsimp only [σₛ']
      isplit
      · exact pure_intro hd
      isplit
      · exact pure_intro htrees'
      isplit
      · exact pure_intro hsnp
      isplit
      · exact pure_intro hsnc
      isplit
      · exact pure_intro hscs
      iintro %l %hh
      ihave Hpl := stateRel_pub_or_priv scRel Mt Mₜ Mc σₜ σₛ l $$ %hh Hrel
      dsimp only [pubLoc]
      iexact Hpl
    isplit
    · exact pure_intro (access_call_interp σₜ tsₜ _ .read lₛ tₛ sz _ _ hwt hat hc)
    isplit
    · ipureintro
      refine ⟨?_, htag.2⟩
      intro t tk htk
      obtain ⟨hvt, hvs, hloc, hctrlₜ, hctrlₛ, hag⟩ := htag.1 t tk htk
      refine ⟨hvt, hvs, hloc, ?_, ?_, hag⟩
      · intro l sc hl
        exact loc_controlled_read_preserved_everywhere l sc σₜ _ _ _ _ tₛ t tk false
          hat rfl rfl hwt hct (hctrlₜ l sc hl)
      · intro l sc hl
        exact loc_controlled_read_preserved_everywhere l sc σₛ _ _ _ _ tₛ t tk false
          has rfl rfl hws hcs (hctrlₛ l sc hl)
    isplit
    · exact pure_intro (base_step_wf hs hws)
    · exact pure_intro (base_step_wf ht hwt)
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
  have hi : i < sz := by
    rw [← hlt]
    exact (List.getElem?_eq_some_iff.mp hit).choose
  have hdom : σₜ.shp[lₛ +ₗ i]?.isSome :=
    Option.isSome_iff_exists.mpr ⟨_, (hvt i hi).trans hit⟩
  ihave Hpl := stateRel_pub_if_not_priv scRel Mt Mₜ Mc σₜ σₛ (lₛ +ₗ i)
    $$ %hdom Hrel []
  · ipureintro
    intro t hp
    refine protected_priv_loc_does_not_survive_access σₜ
      ⟨σₜ.shp, tsₜ, σₜ.scs, σₜ.snp, σₜ.snc⟩ Mt Mₜ Mc _ _ _ tₛ t (lₛ +ₗ i) .read _
      hat rfl rfl hwt rfl ?_ hct hc hpub hp ?_
    · dsimp [shiftLoc, Loc']
      omega
    · intro tg tk sc htg hh
      exact (htag.1 _ _ htg).2.2.2.1 _ _ hh
  icases pubLoc_lookup $$ %hdom Hpl with ⟨%scₜ', %scₛ', %hboth, Hsc⟩
  have het := Option.some.inj (hit.symm.trans ((hvt i hi).symm.trans hboth.1))
  have hes := Option.some.inj (his.symm.trans ((hvs i hi).symm.trans hboth.2))
  subst scₜ' scₛ'
  iexact Hsc

private theorem public_write_controlled (σ : State) (ts : Trees) (l : Loc) (t : Tag) (sz : Nat)
    (v : Value) (Mt : TagMap) (x : Loc) (tg : Tag) (tk : TagKind) (sc : Scalar)
    (hw : StateWf σ) (he : TreesContain t σ.strs l.1)
    (ha : applyWithinTrees (memoryAccess .write σ.scs t (l.2, sz)) l.1 σ.strs = some ts)
    (hlen : v.length = sz) (hpub : Mt[t]? = some (.pub, ())) (ht : Mt[tg]? = some (tk, ()))
    (hc : LocControlled x tg tk sc σ) :
    LocControlled x tg tk sc ⟨writeMem l v σ.shp, ts, σ.scs, σ.snp, σ.snc⟩ := by
  let σ' : State := ⟨writeMem l v σ.shp, ts, σ.scs, σ.snp, σ.snc⟩
  by_cases hin : x.1 = l.1 ∧ l.2 ≤ x.2 ∧ x.2 < l.2 + sz
  · by_cases htg : tg = t
    · subst tg
      have hk := (Prod.mk.inj (Option.some.inj (ht.symm.trans hpub))).1
      subst tk
      exact loc_controlled_write_invalidates_pub' x _ σ σ' _ _ _ t sc ha hw hin.1 he hin.2 hc
    · intro hp
      exact loc_controlled_write_invalidates_others x sc σ σ' _ _ _ t tg tk _
        ha rfl hw hin.1 hin.2 (Ne.symm htg) he hc hp
  · exact loc_controlled_access_outside x tk sc σ.scs σ σ' .write _ _ _ t tg false ha
      (writeMem_lookup_outside l v σ.shp x (by rwa [hlen])).symm rfl hw hin hc

@[rocq_alias simuliris.tree_borrows.step_laws.steps_read_write_simple.sim_write_public]
theorem sim_write_public (Φ : Expr → Expr → IProp GF) (π : ThreadId)
    (lₜ : Loc) (tₜ : Tag) (szₜ : Nat) (lₛ : Loc) (tₛ : Tag) (sz : Nat) (vₜ vₛ : Value) :
    ⊢ rrel (.place lₜ tₜ szₜ) (.place lₛ tₛ sz) -∗ valueRel vₜ vₛ -∗
      simE Φ π (.val [.poison]) (.val [.poison]) -∗
      simE Φ π (.write (.place lₜ tₜ szₜ) (.val vₜ)) (.write (.place lₛ tₛ sz) (.val vₛ)) := by
  dsimp only [rrel]
  iintro #Hr #Hv Hsim
  ihave Hsc := and_elim_l $$ Hr
  ihave %he := and_elim_r $$ Hr
  subst szₜ
  by_cases hne : sz = 0
  · subst sz
    source_apply (.write _ _) using source_write_zero as %hvs
    subst vₛ
    unfold valueRel
    ihave %hlen := bigSepL2_length $$ Hv
    have hh := List.length_eq_zero_iff.mp hlen
    subst vₜ
    target_apply (.write _ _) using target_write_zero as
    iexact Hsim
  icases scRel_ptr_source $$ Hsc with ⟨%heq, Htoken⟩
  obtain ⟨hl, hb⟩ := Scalar.ptr.inj heq
  subst lₜ tₜ
  iapply sim_lift_base_step_both (Λ := borLang)
  dsimp only [stateInterp, sborGS_simulirisGS]
  iintro %Pₜ %Pₛ %σₜ %σₛ %pool %K ⟨⟨HPt, HPs, Hbor⟩, %hsafe⟩
  imodintro
  obtain ⟨hpool, hsafe⟩ := hsafe
  ihave %hp := borInterp_get_pure $$ Hbor
  obtain ⟨htrees, hsnp, hsnc, hscs, hws, hwt, hd⟩ := hp
  obtain ⟨hds, hpos, hlen⟩ :=
    pool_safe_implies (hi := safe_implies_write Pₛ σₛ lₛ tₛ sz vₛ) hsafe hpool
  obtain ⟨hcs, haa⟩ := hpos.resolve_right hne
  rw [hlen] at haa
  ihave %hlen' := valueRel_length $$ Hv
  obtain ⟨tsₛ, has⟩ := Option.isSome_iff_exists.mp haa
  have hct := (trees_equal_same_tags _ _ _ _ _ _ htrees).mp hcs
  obtain ⟨tsₜ, hat⟩ := Option.isSome_iff_exists.mp
    (trees_equal_allows_more_access _ _ _ _ _ _ _ _ htrees hws.treeUnq hwt.treeUnq
      (by rw [hscs]; exact hwt.treeNotDisabled) hwt.treeMoreInit hcs (fun _ => rfl) haa)
  have htrees' := trees_equal_preserved_by_access _ hws.treeUnq hwt.treeUnq
    hws.treeMoreActive hwt.treeMoreActive hws.treeNoActiveCousins
    (by rw [hscs]; exact hwt.treeNoActiveCousins) htrees hcs has hat
  rw [hscs] at hat
  isplitr
  · ipureintro
    refine ⟨_, _, _, write_base_step' Pₜ σₜ lₛ tₛ sz vₜ tsₜ (hlen'.trans hlen) ?_ hct hat⟩
    rw [← hd, ← hlen]
    exact hds
  iintro %eₜ' %efsₜ %σₜ' %ht
  obtain ⟨ts₀, rfl, rfl, rfl, _, hdt, hpos⟩ := head_write_inv _ _ _ _ _ _ _ _ _ ht
  obtain ⟨_, hat₀, _⟩ := hpos.resolve_right (fun h => hne h.1)
  have he := Option.some.inj (hat₀.symm.trans hat)
  subst ts₀
  imodintro
  let σₛ' : State := ⟨writeMem lₛ vₛ σₛ.shp, tsₛ, σₛ.scs, σₛ.snp, σₛ.snc⟩
  have hs : BaseStep Pₛ (.write (.place lₛ tₛ sz) (.val vₛ)) σₛ (.val [.poison]) σₛ' [] := by
    refine write_base_step' Pₛ σₛ lₛ tₛ sz vₛ tsₛ hlen ?_ hcs has
    rw [hd, ← hlen, ← hlen']
    exact hdt
  iexists Expr.val [.poison], ([] : List Expr), σₛ'
  isplitr
  · exact pure_intro hs
  iframe HPt HPs
  isplitr [Hsim]
  rotate_left
  · iframe Hsim
    iapply bigSepL2_nil.mpr
    itrivial
  unfold borInterp borInterpInner borAuth
  icases Hbor with ⟨%Mc, %Mt, %Mₜ, %Mₛ, ⟨Hc, Hta, Ht, Hs⟩, Htaint, Hpub, #Hrel, %hc, %htag, -, -⟩
  dsimp only [tagToken]
  ihave %hpub := tkmap_lookup $$ Hta Htoken
  iexists Mc, Mt, Mₜ, Mₛ
  iframe Hc Hta Ht Hs
  isplitl [Htaint]
  · unfold tagTaintedInterp
    icases Htaint with ⟨%M, Hm, Hdis⟩
    iexists M
    iframe Hm
    iintro %t' %l' %hl'
    icases Hdis $$ %t' %l' %hl' with ⟨Htaint, %hd'⟩
    iframe Htaint
    ipureintro
    exact disabled_tag_tree_apply_access_irreversible _ (b := false) (k := .write)
      (r := (lₛ.2, sz)) hd' hcs hws.treeUnq has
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
      rw [writeMem_dom_sane _ _ _ hds, writeMem_dom_sane _ _ _ hdt, hd]
    isplit
    · exact pure_intro htrees'
    iframe %hsnp %hsnc %hscs
    icases Hrel with ⟨-, -, -, -, -, Hstate⟩
    iintro %l %hl
    obtain ⟨heq, heq'⟩ := writeMem_lookup lₛ vₛ σₛ.shp
    rcases writeMem_lookup_case lₛ vₜ σₜ.shp l with ⟨i, hi, rfl, hwrite⟩ | ⟨hi, hwrite⟩
    · ileft
      unfold pubLoc
      iintro %scₜ %hsc
      dsimp only at hsc
      rw [hwrite] at hsc
      have hi' : i < vₛ.length := hlen' ▸ hi
      iexists (vₛ !!! i)
      rw [← list_lookup_total_correct _ _ _ hsc]
      isplit
      · ipureintro
        exact (heq _ hi').trans (list_lookup_lookup_total _ _ (by rw [List.getElem?_eq_getElem hi']; rfl))
      · iapply valueRel_lookup_total vₜ vₛ i (Int.ofNat_lt.mpr hi) $$ Hv
    · rw [hwrite] at hl
      icases Hstate $$ %l %hl with ⟨Hpl|Hpr⟩
      · ileft
        have hs' := heq' l (fun i h => hi i (by omega))
        simp only [pubLoc, hwrite, hs']
        iexact Hpl
      · iright
        iexact Hpr
  isplit
  · exact pure_intro (access_call_interp σₜ tsₜ _ .write lₛ tₛ sz _ _ hwt hat hc)
  isplit
  · ipureintro
    refine ⟨?_, htag.2⟩
    intro t tk htk
    obtain ⟨hvt, hvs, hloc, hctrlₜ, hctrlₛ, hag⟩ := htag.1 t tk htk
    refine ⟨hvt, hvs, hloc, ?_, ?_, hag⟩
    · intro l sc hl
      exact public_write_controlled σₜ tsₜ lₛ tₛ sz vₜ Mt l t tk sc hwt hct hat
        (hlen'.trans hlen) hpub htk (hctrlₜ _ _ hl)
    · intro l sc hl
      exact public_write_controlled σₛ tsₛ lₛ tₛ sz vₛ Mt l t tk sc hws hcs has
        hlen hpub htk (hctrlₛ _ _ hl)
  isplit
  · exact pure_intro (base_step_wf hs hws)
  · exact pure_intro (base_step_wf ht hwt)

end Lifting
end Simuliris.TreeBorrows
