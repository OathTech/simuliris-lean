/-
Copyright (c) Iris developers and Simuliris developers
Released under the BSD 3-Clause license as described in LICENSE.
Port of simuliris/theories/tree_borrows/step_laws/steps_refl.v at 669e5f6.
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
import Simuliris.TreeBorrows.TreesEqual.TreesEqualInitcall

/-! Public allocation, call creation, calls, loops and forks. -/

@[expose] public section

namespace Simuliris.TreeBorrows

open BorLang GMap Stdpp Iris Iris.BI Iris.Std BigSepM BigSepL BigSepL2

local stepindex Nat
local bi (IProp GF)

variable {GF : BundledGFunctors} [SBorGS GF]

local notation "simE" => simExpr (Λ := borLang)
local notation "simV" => sim (Λ := borLang)

section Lifting

-- sim_alloc_public, the call interpretation after extension.
private theorem alloc_call_interp {σ : State} {Mc : CallMap} {Mt : TagMap} {Mₜ : TaggedHeap}
    (n : Nat) (hw : StateWf σ) (hnone : Mt[σ.snp]? = none)
    (hc : CallSetInterp (TagIsUnq Mt Mₜ) Mc σ) :
    let blk := freshBlock σ.shp
    CallSetInterp (TagIsUnq (Mt.insert σ.snp (.pub, ())) Mₜ) Mc
      ⟨initMem (blk, 0) n σ.shp, extendTrees σ.snp blk 0 n σ.strs, σ.scs, σ.snp.succ, σ.snc⟩ := by
  intro blk
  refine ⟨?_, hc.2⟩
  intro c M hM
  obtain ⟨ha, hm⟩ := hc.1 _ _ hM
  refine ⟨ha, ?_⟩
  intro t L hL
  obtain ⟨hv, hp⟩ := hm t L hL
  refine ⟨tag_valid_mono _ _ _ _ hv (Nat.le_succ _) (Nat.le_refl _), ?_⟩
  intro l ps hl
  specialize hp l ps hl
  cases ps with
  | deallocable =>
    rintro it ⟨tr, htr, hit⟩
    have hlu : TreesLookup σ.strs l.1 t it := by
      refine ⟨tr, ?_, hit⟩
      rcases lookup_insert_some.mp htr with ⟨_, rfl⟩|⟨_, he⟩
      · exact False.elim (Nat.ne_of_lt hv (init_tree_contains_only hit.1))
      · exact he
    obtain ⟨hp, hs, _, hi, hd, hc⟩ := hp it hlu
    exact ⟨hp, hs, (fun h => by cases h), hi, hd, hc⟩
  | ensuringAccess ae =>
    have hm' : TagProtectedFor (TagIsUnq (Mt.insert σ.snp (.pub, ())) Mₜ)
        c σ.strs l t (.ensuringAccess ae) := by
      refine tag_protected_for_mono _ _ _ _ _ _ _ ?_ hp
      rintro l' it _ _ _ ⟨tk, htk, hh⟩
      refine ⟨tk, ?_, hh⟩
      rw [lookup_insert_ne, htk]
      intro he
      rw [he, hnone] at htk
      contradiction
    obtain ⟨it, ⟨tr, ht, hit⟩, hprot⟩ := hm'
    refine ⟨it, ⟨tr, ?_, hit⟩, hprot⟩
    dsimp only [extendTrees]
    rw [lookup_insert_ne, ht]
    intro he
    have hdom : l.1 ∈ dom σ.strs := mem_dom.mpr (by rw [ht]; rfl)
    rw [hw.dom, he] at hdom
    exact is_fresh_block_fst _ hdom

-- sim_alloc_public, the tag interpretation after extension.
private theorem alloc_tag_interp {σₜ σₛ : State} {Mt : TagMap} {Mₜ Mₛ : TaggedHeap}
    (n : Nat) (hwt : StateWf σₜ) (hws : StateWf σₛ) (hd : dom σₛ.shp = dom σₜ.shp)
    (hsnp : σₛ.snp = σₜ.snp) (hnone : Mt[σₜ.snp]? = none)
    (htag : TagInterp Mt Mₜ Mₛ σₜ σₛ) :
    let blk := freshBlock σₜ.shp
    TagInterp (Mt.insert σₜ.snp (.pub, ())) Mₜ Mₛ
      ⟨initMem (blk, 0) n σₜ.shp, extendTrees σₜ.snp blk 0 n σₜ.strs, σₜ.scs, σₜ.snp.succ, σₜ.snc⟩
      ⟨initMem (blk, 0) n σₛ.shp, extendTrees σₛ.snp blk 0 n σₛ.strs, σₛ.scs, σₛ.snp.succ, σₛ.snc⟩ := by
  intro blk
  obtain ⟨htag, htd, hsd, hut, hus⟩ := htag
  refine ⟨?_, ?_, ?_, hut, hus⟩
  · intro t tk he
    rcases lookup_insert_some.mp he with ⟨rfl, heq⟩|⟨hne, hold⟩
    · cases heq
      have hnil : ∀ (M : TaggedHeap), (∀ (t : Tag) (b : Block), M[(t, b)]?.isSome → Mt[t]?.isSome) →
          ∀ l, heapletLookup M (σₜ.snp, l) = none := by
        intro M hsub l
        unfold heapletLookup
        dsimp only
        cases he : M[(σₜ.snp, l.1)]? with
        | none => rfl
        | some m =>
          have h := hsub σₜ.snp l.1 (by rw [he]; rfl)
          rw [hnone] at h
          contradiction
      refine ⟨Nat.lt_succ_self _, ?_, (fun h => by cases h), ?_, ?_,
        dom_agree_on_tag_not_elem _ _ _ (hnil _ htd) (hnil _ hsd)⟩
      · dsimp only
        rw [hsnp]
        exact Nat.lt_succ_self _
      · intro l sc hl
        rw [hnil _ htd l] at hl
        contradiction
      · intro l sc hl
        rw [hnil _ hsd l] at hl
        contradiction
    · obtain ⟨ht, hs, hlocal, hct, hcs, hag⟩ := htag _ _ hold
      refine ⟨Nat.lt_succ_of_lt ht, Nat.lt_succ_of_lt hs, hlocal, ?_, ?_, hag⟩
      · intro l sc hl
        exact loc_controlled_alloc_update σₜ l 0 n n t tk sc hne hwt (hct l sc hl)
      · intro l sc hl
        dsimp only [blk]
        rw [← freshBlock_det _ _ hd]
        exact loc_controlled_alloc_update σₛ l 0 n n t tk sc (Nat.ne_of_lt hs) hws (hcs l sc hl)
  · exact fun t b h => lookup_insert_isSome'.mpr (.inr (htd t b h))
  · exact fun t b h => lookup_insert_isSome'.mpr (.inr (hsd t b h))

@[rocq_alias simuliris.tree_borrows.step_laws.steps_refl.sim_alloc_public]
theorem sim_alloc_public (T : Nat) (Φ : Expr → Expr → IProp GF) (π : ThreadId) :
    ⊢ (∀ t l, t $$ᵏ .pub -∗
      rrel (.place l t T) (.place l t T) -∗
      simE Φ π (.place l t T) (.place l t T)) -∗
      simE Φ π (.alloc T) (.alloc T) := by
  iintro Hsim
  iapply sim_lift_base_step_both (Λ := borLang)
  dsimp only [stateInterp, sborGS_simulirisGS]
  iintro %Pₜ %Pₛ %σₜ %σₛ %pool %K ⟨⟨HPt, HPs, Hbor⟩, %hsafe⟩
  imodintro
  obtain ⟨hpool, hsafe⟩ := hsafe
  have hpos := pool_safe_implies (hi := safe_implies_alloc Pₛ σₛ T) hsafe hpool
  ihave %hp := borInterp_get_pure $$ Hbor
  obtain ⟨htrees, hsnp, hsnc, hscs, hws, hwt, hd⟩ := hp
  isplitr
  · exact pure_intro ⟨_, _, _, alloc_base_step Pₜ σₜ T hwt hpos⟩
  iintro %eₜ' %efsₜ %σₜ' %ht
  obtain ⟨_, rfl, rfl, rfl⟩ := head_alloc_inv _ _ _ _ _ _ ht
  unfold borInterp borInterpInner borAuth
  icases Hbor with ⟨%Mc, %Mt, %Mₜ, %Mₛ, ⟨Hc, Hta, Ht, Hs⟩, Htaint, Hpub, #Hrel, %hc, %htag, -, -⟩
  have hnone : Mt[σₜ.snp]? = none := by
    cases he : Mt[σₜ.snp]? with
    | none => rfl
    | some p =>
      obtain ⟨tk, _⟩ := p
      have hv := (htag.1 _ _ he).2.1
      rw [hsnp] at hv
      exact False.elim (Nat.lt_irrefl _ hv)
  imod tkmap_insert .pub σₜ.snp () hnone $$ Hta with ⟨Hta, #Htag⟩
  imodintro
  let blk := freshBlock σₜ.shp
  let l : Loc := (blk, 0)
  let nt := σₜ.snp
  let αₛ' := extendTrees σₛ.snp blk 0 T σₛ.strs
  let σₛ' : State := ⟨initMem l T σₛ.shp, αₛ', σₛ.scs, σₛ.snp.succ, σₛ.snc⟩
  have hs : BaseStep Pₛ (.alloc T) σₛ (.place l nt T) σₛ' [] := by
    dsimp only [σₛ', αₛ', l, nt, blk]
    rw [← hsnp, ← freshBlock_det _ _ hd]
    exact alloc_base_step Pₛ σₛ T hws hpos
  iexists Expr.place l nt T, ([] : List Expr), σₛ'
  isplitr
  · exact pure_intro hs
  iframe HPt HPs
  isplitr [Hsim]
  rotate_left
  · isplitl [Hsim]
    · iapply Hsim $$ %nt %l Htag
      rw [(rrel_scRel ..).to_eq, scRel]
      isplit
      · dsimp only [tagToken]
        iframe Htag
        isplit <;> exact pure_intro rfl
      · exact pure_intro rfl
    · iapply bigSepL2_nil.mpr
      itrivial
  iexists Mc, Mt.insert nt (.pub, ()), Mₜ, Mₛ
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
    obtain ⟨hlt, hdis⟩ := hd'
    have hlt := Int.ofNat_lt.mp hlt
    refine ⟨Int.ofNat_lt.mpr (Nat.lt_succ_of_lt hlt), ?_⟩
    dsimp only [σₛ', αₛ', extendTrees]
    by_cases he : l'.1 = blk
    · rw [he, Std.ExtTreeMap.getElem?_insert_self]
      exact Or.inr fun h => Nat.ne_of_lt hlt (init_tree_contains_only h)
    · rw [lookup_insert_ne he]
      exact hdis
  isplitl [Hpub]
  · iapply pubCidInterp_preserve_sub $$ Hpub
    · exact fun _ h => h
    · exact fun _ h => h
    · rfl
    · rfl
  isplit
  · unfold stateRel pubLoc
    dsimp only [σₛ', αₛ', l, blk]
    isplit
    · ipureintro
      rw [initMem_dom, initMem_dom _ _ σₜ.shp, hd]
    isplit
    · ipureintro
      rw [hsnp]
      exact trees_equal_init_trees _ _ _ _ _ _ _ _ htrees
    isplit
    · exact pure_intro (congrArg Nat.succ hsnp)
    isplit
    · exact pure_intro hsnc
    isplit
    · exact pure_intro hscs
    iintro %l' %hl
    obtain ⟨blk', off'⟩ := l'
    obtain ⟨sc, hsc⟩ := Option.isSome_iff_exists.mp hl
    rcases initMem_lookup_fresh_inv _ _ _ _ _ _ (is_fresh_block _) hsc with
      ⟨he, hb, hlo, hhi⟩|⟨he, _⟩|⟨hthru, hne⟩
    · cases he
      subst blk'
      ileft
      iintro %scₜ %hlu
      rw [hsc] at hlu
      cases hlu
      iexists Scalar.poison
      isplit
      · exact pure_intro (initMem_lookup_fresh_poison _ _ _ _ ⟨hlo, hhi⟩)
      · iapply scRel_source_poison
    · contradiction
    · icases Hrel with ⟨-, -, -, -, -, Hloc⟩
      have hold : σₜ.shp[(blk', off')]?.isSome := by rw [← hthru]; rfl
      icases Hloc $$ %(blk', off') %hold with ⟨Hpl|%hpriv⟩
      · ileft
        iintro %scₜ %hlu
        rw [hsc, hthru] at hlu
        icases Hpl $$ %scₜ %hlu with ⟨%scₛ, %hlu', Hsc⟩
        iexists scₛ
        iframe Hsc
        ipureintro
        rw [initMem_lookup_fresh_old _ _ _ _ _ hne, hlu']
      · iright
        ipureintro
        obtain ⟨tg, tk, htk, hsome, hcases⟩ := hpriv
        refine ⟨tg, tk, ?_, hsome, hcases⟩
        rw [lookup_insert_ne, htk]
        intro he
        rw [he, hnone] at htk
        contradiction
  isplit
  · exact pure_intro (alloc_call_interp T hwt hnone hc)
  isplit
  · exact pure_intro (alloc_tag_interp T hwt hws hd hsnp hnone htag)
  isplit
  · exact pure_intro (base_step_wf hs hws)
  · exact pure_intro (base_step_wf ht hwt)

-- The two location-control arguments use the same bound on old protectors.
private theorem init_call_control {l t tk sc σ} (hw : StateWf σ) (h : LocControlled l t tk sc σ) :
    LocControlled l t tk sc ⟨σ.shp, σ.strs, {σ.snc} ∪ σ.scs, σ.snp, σ.snc.succ⟩ := by
  refine loc_controlled_add_protected _ _ _ _ σ _ rfl rfl hw ?_ h
  rintro blk tg it c ⟨tr, htr, hl⟩ hp
  refine ⟨fun ha => mem_union.mpr (.inr ha), fun ha => ?_⟩
  rcases mem_union.mp ha with he|ha
  · have hi := (every_node_iff_every_lookup
      (wf_tree_tree_item_determined (hw.treeUnq.1 _ _ htr))).mp (hw.treeCompat _ _ htr) _ _ hl
    exact (Nat.ne_of_lt (hi.cidValid _ hp) (mem_singleton.mp he)).elim
  · exact ha

@[rocq_alias simuliris.tree_borrows.step_laws.steps_refl.bor_interp_init_call]
theorem borInterp_init_call (σₜ σₛ : State) :
    ⊢ borInterp scRel σₜ σₛ ==∗ σₜ.snc @@ ∅ ∗
      borInterp scRel ⟨σₜ.shp, σₜ.strs, {σₜ.snc} ∪ σₜ.scs, σₜ.snp, σₜ.snc.succ⟩
        ⟨σₛ.shp, σₛ.strs, {σₛ.snc} ∪ σₛ.scs, σₛ.snp, σₛ.snc.succ⟩ := by
  unfold borInterp borInterpInner borAuth
  iintro ⟨%Mc, %Mt, %Mₜ, %Mₛ, ⟨Hc, Hta, Ht, Hs⟩, Htaint, Hpub, #Hrel, %hc, %htag, %hws, %hwt⟩
  ihave %hsnc := stateRel_snc_eq $$ Hrel
  have hf : Mc[σₜ.snc]? = none := by
    cases he : Mc[σₜ.snc]? with
    | none => rfl
    | some M' =>
      have hin := (hc.1 _ _ he).1
      exact False.elim (Nat.lt_irrefl _ (hwt.cidAgree _ hin))
  imod ghost_map_insert σₜ.snc (∅ : CallSet) hf $$ Hc with ⟨Hc, Hcall⟩
  imodintro
  dsimp only [callSetToken, callSetIs]
  iframe Hcall
  iexists Mc.insert σₜ.snc ∅, Mt, Mₜ, Mₛ
  rw [partialMap_insert]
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
    dsimp only
    rw [LawfulSet.union_comm]
    exact disabled_tag_mono _ _ _ _ _ _ hd'
  isplitl [Hpub]
  · iapply pubCidInterp_preserve_initCall $$ Hpub
    · exact fun _ h => h
    · exact fun _ h => h
    · rfl
    · rfl
  isplit
  · unfold stateRel
    icases Hrel with ⟨H₁, %he, %hp, %hn, %hcs, H₆⟩
    dsimp only
    iframe H₁
    isplit
    · ipureintro
      rw [LawfulSet.union_comm]
      exact trees_equal_mono _ _ _ _ _ _ hws.treeCompat (by rw [hp, hn]; exact hwt.treeCompat)
        hws.treeUnq hwt.treeUnq he
    isplit
    · exact pure_intro hp
    isplit
    · exact pure_intro (congrArg Nat.succ hsnc)
    isplit
    · ipureintro
      rw [hn, hcs]
    iintro %l %hl
    icases H₆ $$ %l %hl with ⟨Hpl|%hpriv⟩
    · ileft
      dsimp only [pubLoc]
      iexact Hpl
    iright
    ipureintro
    rcases hpriv with ⟨t, tk, htk, hm, rfl | ⟨c', ae, rfl, M', he, hin⟩⟩
    · exact ⟨t, .local_, htk, hm, .inl rfl⟩
    refine ⟨t, .unq .act, htk, hm, .inr ⟨c', ae, rfl, M', ?_, hin⟩⟩
    have hlt := hwt.cidAgree c' (hc.1 _ _ he).1
    rw [lookup_insert_ne (Nat.ne_of_lt hlt), he]
  isplit
  · ipureintro
    refine ⟨?_, ?_⟩
    rotate_left
    · intro c₁ M₁ c₂ M₂ t h₁ h₂ ht₁ ht₂
      rcases lookup_insert_some.mp h₁ with ⟨rfl, rfl⟩|⟨_, ho₁⟩
      · simp at ht₁
      rcases lookup_insert_some.mp h₂ with ⟨rfl, rfl⟩|⟨_, ho₂⟩
      · simp at ht₂
      exact hc.2 _ _ _ _ _ ho₁ ho₂ ht₁ ht₂
    intro c M' he
    rcases lookup_insert_some.mp he with ⟨rfl, rfl⟩|⟨_, ho⟩
    · refine ⟨mem_union.mpr (.inl (mem_singleton.mpr rfl)), ?_⟩
      intro t L hL
      simp at hL
    · obtain ⟨hin, ha⟩ := hc.1 c M' ho
      exact ⟨mem_union.mpr (.inr hin), ha⟩
  isplit
  · ipureintro
    refine ⟨?_, htag.2⟩
    intro t tk he
    obtain ⟨ht, hs, hlocal, hct, hcs, hag⟩ := htag.1 _ _ he
    exact ⟨ht, hs, hlocal, fun l sc hl => init_call_control hwt (hct l sc hl),
      fun l sc hl => init_call_control hws (hcs l sc hl), hag⟩
  isplit
  · exact pure_intro (initcall_step_wf_inner hws)
  · exact pure_intro (initcall_step_wf_inner hwt)

@[rocq_alias simuliris.tree_borrows.step_laws.steps_refl.sim_init_call]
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
  iexists Expr.val [.callId σₛ.snc], ([] : List Expr), (⟨σₛ.shp, σₛ.strs, {σₛ.snc} ∪ σₛ.scs, σₛ.snp, σₛ.snc.succ⟩ : State)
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

@[rocq_alias simuliris.tree_borrows.step_laws.steps_refl.sim_cid_make_public]
theorem sim_cid_make_public (c : CallId) (eₜ eₛ : Expr) (π : ThreadId) (Φ : Expr → Expr → IProp GF) :
    ⊢ c @@ ∅ -∗ (scRel (.callId c) (.callId c) -∗ simE Φ π eₜ eₛ) -∗ simE Φ π eₜ eₛ := by
  iintro Hown Hsim
  iapply sim_updateSI (Λ := borLang)
  dsimp only [updateSI, stateInterp, sborGS_simulirisGS]
  iintro %Pₜ %σₜ %Pₛ %σₛ %pool ⟨HPt, HPs, Hbor⟩
  unfold borInterp borInterpInner borAuth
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

@[rocq_alias simuliris.tree_borrows.step_laws.steps_refl.sim_call]
theorem sim_call (fn : FName) (rₜ rₛ : Result) (π : ThreadId) (Φ : Expr → Expr → IProp GF) :
    ⊢ rrel rₜ rₛ -∗ (∀ rₜ rₛ, rrel rₜ rₛ -∗ Φ (ofResult rₜ) (ofResult rₛ)) -∗
      simE Φ π (.call (.val [.fnPtr fn]) (ofResult rₜ)) (.call (.val [.fnPtr fn]) (ofResult rₛ)) :=
  sim_lift_call (Λ := borLang) Φ fn rₜ rₛ π

@[rocq_alias simuliris.tree_borrows.step_laws.steps_refl.sim_while_while]
theorem sim_while_while (inv : IProp GF) (cₜ cₛ bₜ bₛ : Expr) (π : ThreadId)
    (Ψ : Expr → Expr → IProp GF) :
    ⊢ inv -∗
      □ (inv -∗ simE (fun t s => iprop(Ψ t s ∨ (⌜t = .while_ cₜ bₜ⌝ ∗ ⌜s = .while_ cₛ bₛ⌝ ∗ inv))) π
        tb(if: ~cₜ then (~bₜ ;; while: ~cₜ do ~bₜ od) else #[☠])
        tb(if: ~cₛ then (~bₛ ;; while: ~cₛ do ~bₛ od) else #[☠])) -∗
      simE Ψ π (.while_ cₜ bₜ) (.while_ cₛ bₛ) := by
  iintro Hinit #Hstep
  iapply sim_lift_coind_pure (Λ := borLang) inv _ _ _ _ Ψ π True True
    (ht := pure_while cₜ bₜ) (hs := pure_while cₛ bₛ) trivial trivial $$ Hstep Hinit

@[rocq_alias simuliris.tree_borrows.step_laws.steps_refl.sim_fork]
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
end Simuliris.TreeBorrows
