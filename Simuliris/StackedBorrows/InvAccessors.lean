/-
Copyright (c) Iris developers and Simuliris developers
Released under the BSD 3-Clause license as described in LICENSE.
Port of simuliris/theories/stacked_borrows/inv_accessors.v at 669e5f6.
-/
module

public import Simuliris.BaseLogic.GenSimProg
public import Simuliris.Simulation.Slsls
public import Simuliris.StackedBorrows.Defs
public import Simuliris.StackedBorrows.LogicalState

import Simuliris.Simulation.Lifting
import Simuliris.StackedBorrows.TkmapView
import Simuliris.StackedBorrows.StepsProgress
import Simuliris.StackedBorrows.StepsRetag
import Simuliris.StackedBorrows.StepsInv

/-! Invariant accessors and access facts. -/

@[expose] public section

namespace Simuliris.StackedBorrows

open BorLang GMap Stdpp Iris Iris.BI Iris.Std BigSepM BigSepL BigSepL2

local stepindex Nat
local bi (IProp GF)

variable {GF : BundledGFunctors}

section Lemmas

@[rocq_alias simuliris.stacked_borrows.inv_accessors.init_mem_dom_L]
theorem initMem_dom_L (l : Loc) (n : Nat) (h : Mem) :
    dom (initMem l n h) = dom h ∪ dom (initMem l n ∅) := by
  apply LawfulSet.ext
  intro l'
  rw [initMem_dom]

@[rocq_alias simuliris.stacked_borrows.inv_accessors.fresh_block_det]
theorem freshBlock_det (σₛ σₜ : State) (hd : dom σₛ.shp = dom σₜ.shp) :
    freshBlock σₛ.shp = freshBlock σₜ.shp := by
  unfold freshBlock
  rw [hd]

@[rocq_alias simuliris.stacked_borrows.inv_accessors.free_mem_dom]
theorem InvAccessors.freeMem_dom (σₜ σₛ : State) (l : Loc) (n : Nat) (hd : dom σₜ.shp = dom σₛ.shp) :
    dom (freeMem l n σₜ.shp) = dom (freeMem l n σₛ.shp) := by
  induction n generalizing l with
  | zero => exact hd
  | succ n ih => rw [freeMem, freeMem, dom_erase, dom_erase, ih]

@[rocq_alias simuliris.stacked_borrows.inv_accessors.init_stack_preserve]
theorem initStack_preserve (σ : State) (n : Nat) :
    let l : Loc := (freshBlock σ.shp, 0)
    let nt := σ.snp
    let α' := initStacks σ.sst l n (.tagged nt)
    StateWf σ → ∀ (l' : Loc) stk, σ.sst[l']? = some stk → α'[l']? = some stk := by
  intro l nt α' hw l' stk hl
  dsimp only [α']
  rw [(initStacks_lookup ..).2 l' ?_, hl]
  intro i _ he
  have hmem : l' ∈ dom σ.sst := mem_dom.mpr (by rw [hl]; rfl)
  rw [← hw.dom, he] at hmem
  exact is_fresh_block σ.shp _ hmem

@[rocq_alias simuliris.stacked_borrows.inv_accessors.init_mem_preserve]
theorem initMem_preserve (σ : State) (n : Nat) :
    let l : Loc := (freshBlock σ.shp, 0)
    let _nt := σ.snp
    let h' := initMem l n σ.shp
    ∀ (l' : Loc) sc, σ.shp[l']? = some sc → h'[l']? = some sc := by
  intro l nt h' l' sc hl
  dsimp only [h']
  rw [(initMem_lookup ..).2 l' ?_, hl]
  intro i _ he
  have hmem : l' ∈ dom σ.shp := mem_dom.mpr (by rw [hl]; rfl)
  rw [he] at hmem
  exact is_fresh_block σ.shp _ hmem

@[rocq_alias simuliris.stacked_borrows.inv_accessors.loc_controlled_alloc_update]
theorem locControlled_alloc_update (σ : State) (l' : Loc) (n : Nat) (t : PtrId)
    (tk : TagKind) (sc : Scalar) :
    let l : Loc := (freshBlock σ.shp, 0)
    let nt := σ.snp
    let α' := initStacks σ.sst l n (.tagged nt)
    StateWf σ → nt ≠ t → LocControlled l' t tk sc σ →
    LocControlled l' t tk sc ⟨initMem l n σ.shp, α', σ.scs, σ.snp.succ, σ.snc⟩ := by
  intro l nt α' hw hn hc hp
  have ha : ∀ (l' : Loc) stk, α'[l']? = some stk →
      stk = initStack (.tagged nt) ∨ σ.sst[l']? = some stk := by
    intro l'' stk hl
    rcases initStacks_lookup_case _ _ _ _ _ _ hl with ⟨h, _⟩ | ⟨i, hi, rfl⟩
    · exact .inr h
    left
    exact Option.some.inj (hl.symm.trans ((initStacks_lookup ..).1 i hi))
  have hpre : BorStatePre l' t tk σ := by
    cases tk with
    | local_ => trivial
    | pub | unq =>
      obtain ⟨stk, pm, pro, hs, hit, hpm⟩ := hp
      rcases ha _ _ hs with rfl | hs'
      · simp [initStack] at hit
        exact False.elim (hn hit.2.1.symm)
      · exact ⟨stk, pm, pro, hs', hit, hpm⟩
  obtain ⟨ho, hm⟩ := hc hpre
  refine ⟨?_, initMem_preserve σ n _ _ hm⟩
  cases tk with
  | pub | unq =>
    obtain ⟨stk, hs, ho⟩ := ho
    exact ⟨stk, initStack_preserve σ n hw _ _ hs, ho⟩
  | local_ => exact initStack_preserve σ n hw _ _ ho

@[rocq_alias simuliris.stacked_borrows.inv_accessors.state_rel_alloc_update]
theorem stateRel_alloc_update [BorStateGS GF] (σₜ σₛ : State) (Mtag : TagMap)
    (Mₜ Mₜ' : TaggedHeap) (Mcall : CallMap) (l : Loc) (n : Nat) (tk : TagKind) :
    let nt := σₜ.snp
    (∀ t : PtrId, Mtag[t]?.isSome → t ≠ nt) →
    ⊢ stateRel scRel Mtag Mₜ Mcall σₜ σₛ -∗
      stateRel scRel (Mtag.insert nt (tk, ())) (Mₜ' ∪ₘ Mₜ) Mcall
        ⟨initMem l n σₜ.shp, initStacks σₜ.sst l n (.tagged nt), σₜ.scs, σₜ.snp.succ, σₜ.snc⟩
        ⟨initMem l n σₛ.shp, initStacks σₛ.sst l n (.tagged nt), σₛ.scs, σₛ.snp.succ, σₛ.snc⟩ := by
  intro nt hne
  unfold stateRel
  iintro ⟨%hd, %hs, %hp, %hn, %hc, Hstate⟩
  dsimp only
  isplitr
  · ipureintro
    rw [initMem_dom_L, initMem_dom_L l n σₜ.shp, hd]
  isplitr
  · exact pure_intro (congrArg (fun α => initStacks α l n (.tagged nt)) hs)
  isplitr
  · exact pure_intro (congrArg Nat.succ hp)
  iframe %hn %hc
  iintro %l' %hl
  obtain ⟨s, he⟩ := Option.isSome_iff_exists.mp hl
  rcases initMem_lookup_case _ _ _ _ _ he with ⟨ht, hi⟩ | ⟨i, hi, rfl⟩
  · icases Hstate $$ %l' %(Option.isSome_iff_exists.mpr ⟨s, ht⟩) with ⟨Hpub|%hpv⟩
    · ileft
      unfold pubLoc
      iintro %scₜ %hsc
      dsimp only at hsc
      rw [(initMem_lookup ..).2 l' hi, ht] at hsc
      cases hsc
      icases Hpub $$ %s %ht with ⟨%scₛ, %hs', Hr⟩
      iexists scₛ
      iframe Hr
      exact pure_intro (((initMem_lookup ..).2 l' hi).trans hs')
    · iright
      ipureintro
      obtain ⟨t, tk', ht', hm, hpv⟩ := hpv
      refine ⟨t, tk', ?_, lookup_union_isSome.mpr (.inr hm), hpv⟩
      rw [lookup_insert_ne (hne t (by rw [ht']; rfl)), ht']
  · ileft
    unfold pubLoc
    iintro %s' %hs'
    dsimp only at hs'
    rw [(initMem_lookup ..).1 i hi] at hs'
    cases hs'
    iexists Scalar.poison
    isplit
    · exact pure_intro ((initMem_lookup ..).1 i hi)
    · exact true_intro

@[rocq_alias simuliris.stacked_borrows.inv_accessors.call_set_interp_alloc_update]
theorem callSetInterp_alloc_update (σ : State) (n : Nat) (Mcall : CallMap) (hw : StateWf σ) :
    let nt := σ.snp
    let l : Loc := (freshBlock σ.shp, 0)
    CallSetInterp Mcall σ → CallSetInterp Mcall
      ⟨initMem l n σ.shp, initStacks σ.sst l n (.tagged nt), σ.scs, σ.snp.succ, σ.snc⟩ := by
  intro nt l hc c M' hm
  obtain ⟨hin, hM⟩ := hc c M' hm
  refine ⟨hin, ?_⟩
  intro t L hl
  obtain ⟨ht, hL⟩ := hM t L hl
  refine ⟨Nat.lt_succ_of_lt ht, ?_⟩
  intro l' hl'
  obtain ⟨stk, pm, hs, hit, hpm⟩ := hL l' hl'
  exact ⟨stk, pm, initStack_preserve σ n hw _ _ hs, hit, hpm⟩

@[rocq_alias simuliris.stacked_borrows.inv_accessors.loc_controlled_alloc_local]
theorem locControlled_alloc_local (σ : State) (l : Loc) (nt : PtrId) (n : Nat) (l' : Loc)
    (sc : Scalar) (hsc : (arrayTagMap l nt (List.replicate n .poison))[(nt, l')]? = some sc) :
    LocControlled l' nt .local_ sc
      ⟨initMem l n σ.shp, initStacks σ.sst l n (.tagged nt), σ.scs, σ.snp.succ, σ.snc⟩ := by
  obtain ⟨_, i, hi, rfl⟩ := arrayTagMap_lookup2 _ _ _ _ _ (Option.isSome_iff_exists.mpr ⟨sc, hsc⟩)
  intro _
  rw [arrayTagMap_lookup_Some _ _ _ i hi, List.getElem?_eq_getElem hi,
    List.getElem_replicate] at hsc
  cases hsc
  rw [List.length_replicate] at hi
  exact ⟨(initStacks_lookup ..).1 i hi, (initMem_lookup ..).1 i hi⟩

@[rocq_alias simuliris.stacked_borrows.inv_accessors.bor_interp_alloc_local]
theorem borInterp_alloc_local [BorStateGS GF] (σₜ σₛ : State) (T : Ty) :
    let lₜ : Loc := (freshBlock σₜ.shp, 0)
    let lₛ : Loc := (freshBlock σₛ.shp, 0)
    let nt := σₜ.snp
    StateWf ⟨initMem lₜ (tsize T) σₜ.shp, initStacks σₜ.sst lₜ (tsize T) (.tagged nt), σₜ.scs, σₜ.snp.succ, σₜ.snc⟩ →
    StateWf ⟨initMem lₛ (tsize T) σₛ.shp, initStacks σₛ.sst lₛ (tsize T) (.tagged nt), σₛ.scs, σₛ.snp.succ, σₛ.snc⟩ →
    ⊢ borInterp scRel σₜ σₛ ==∗
      borInterp scRel
        ⟨initMem lₜ (tsize T) σₜ.shp, initStacks σₜ.sst lₜ (tsize T) (.tagged nt), σₜ.scs, σₜ.snp.succ, σₜ.snc⟩
        ⟨initMem lₛ (tsize T) σₛ.shp, initStacks σₛ.sst lₛ (tsize T) (.tagged nt), σₛ.scs, σₛ.snp.succ, σₛ.snc⟩ ∗
      nt $$ᵏ .local_ ∗ lₜ ↦t∗[.local_]{nt} (List.replicate (tsize T) .poison) ∗
      lₛ ↦s∗[.local_]{nt} (List.replicate (tsize T) .poison) := by
  intro lₜ lₛ nt hwt' hws'
  unfold borInterp borAuth
  iintro ⟨%Mc, %Mtag, %Mₜ, %Mₛ, ⟨Hca, Hta, Ht, Hs⟩, Htainted, Hpub, #Hstate, %hc, %htag, %hws, %hwt⟩
  obtain ⟨htag, htd, hsd⟩ := htag
  have hnone : Mtag[nt]? = none := by
    cases h : Mtag[nt]? with
    | none => rfl
    | some p =>
      obtain ⟨tk, _⟩ := p
      exact False.elim (Nat.lt_irrefl _ (htag _ _ h).1)
  have htn : ∀ l : Loc, Mₜ[(nt, l)]? = none := by
    intro l
    cases h : Mₜ[(nt, l)]? with
    | none => rfl
    | some sc =>
      have hm := htd nt l (by rw [h]; rfl)
      rw [hnone] at hm
      contradiction
  have hsn : ∀ l : Loc, Mₛ[(nt, l)]? = none := by
    intro l
    cases h : Mₛ[(nt, l)]? with
    | none => rfl
    | some sc =>
      have hm := hsd nt l (by rw [h]; rfl)
      rw [hnone] at hm
      contradiction
  let v : Value := List.replicate (tsize T) .poison
  imod ghostMap_arrayTag_insert _ _ v nt lₜ (fun _ _ => htn _) $$ Ht with ⟨Htm, Ht⟩
  imod ghostMap_arrayTag_insert _ _ v nt lₛ (fun _ _ => hsn _) $$ Hs with ⟨Hsm, Hs⟩
  imod tkmap_insert .local_ nt () hnone $$ Hta with ⟨Hta, Hnt⟩
  imodintro
  dsimp only [tagToken, arrayTagSource, arrayTagTarget, arrayTag, tkToFrac]
  iframe Hnt Hsm Htm
  iexists Mc, Mtag.insert nt (.local_, ()), (arrayTagMap lₜ nt v ∪ₘ Mₜ), (arrayTagMap lₛ nt v ∪ₘ Mₛ)
  iframe Hta Ht Hs Hca
  ihave %hp := stateRel_get_pure $$ Hstate
  ihave %hd := stateRel_dom_eq $$ Hstate
  obtain ⟨he, hsnp, hsnc, hscs⟩ := hp
  have hl : lₛ = lₜ := by
    dsimp only [lₛ, lₜ]
    rw [freshBlock_det _ _ hd]
  isplitl [Htainted]
  · dsimp only [nt]
    rw [← hsnp]
    iapply tagTaintedInterp_alloc σₛ lₛ (tsize T) $$ Htainted
  isplitl [Hpub]
  · iapply pubCidInterp_preserve_sub $$ Hpub
    · exact fun _ h => h
    · exact fun _ h => h
    · rfl
    · rfl
  isplit
  · rw [hl]
    iapply stateRel_alloc_update $$ Hstate
    intro t ht
    obtain ⟨⟨tk, _⟩, hh⟩ := Option.isSome_iff_exists.mp ht
    exact Nat.ne_of_lt (htag _ _ hh).1
  isplit
  · exact pure_intro (callSetInterp_alloc_update σₜ (tsize T) Mc hwt hc)
  isplit
  · ipureintro
    refine ⟨?_, ?_, ?_⟩
    · intro t tk ht
      dsimp only
      by_cases hne : t = nt
      · subst t
        rw [Std.ExtTreeMap.getElem?_insert_self] at ht
        cases ht
        refine ⟨Nat.lt_succ_self _, by rw [hsnp]; exact Nat.lt_succ_self _, ?_, ?_, ?_⟩
        · intro l' scₜ hm
          apply locControlled_alloc_local
          rcases lookup_union_some_raw.mp hm with hm | ⟨_, hm⟩
          · exact hm
          · rw [htn] at hm
            contradiction
        · intro l' scₛ hm
          apply locControlled_alloc_local
          rcases lookup_union_some_raw.mp hm with hm | ⟨_, hm⟩
          · exact hm
          · rw [hsn] at hm
            contradiction
        · refine domAgreeOnTag_union _ _ _ _ nt ?_ (domAgreeOnTag_not_elem _ _ _ htn hsn)
          rw [hl]
          exact domAgreeOnTag_arrayTagMap _ _ _ _ rfl
      · rw [lookup_insert_ne hne] at ht
        obtain ⟨hlt, hls, hct, hcs, hag⟩ := htag _ _ ht
        refine ⟨Nat.lt_succ_of_lt hlt, Nat.lt_succ_of_lt hls, ?_, ?_, ?_⟩
        · intro l' scₜ hm
          apply locControlled_alloc_update σₜ _ _ _ _ _ hwt (Ne.symm hne)
          rw [lookup_union, arrayTagMap_lookup_None _ _ _ _ (Ne.symm hne)] at hm
          exact hct _ _ hm
        · intro l' scₛ hm
          dsimp only [nt]
          rw [← hsnp]
          apply locControlled_alloc_update σₛ _ _ _ _ _ hws (Nat.ne_of_gt hls)
          rw [lookup_union, arrayTagMap_lookup_None _ _ _ _ (Ne.symm hne)] at hm
          exact hcs _ _ hm
        · refine domAgreeOnTag_union _ _ _ _ _ ?_ hag
          rw [hl]
          exact domAgreeOnTag_not_elem _ _ _
            (arrayTagMap_lookup_None _ _ _ _ (Ne.symm hne)) (arrayTagMap_lookup_None _ _ _ _ (Ne.symm hne))
    · intro t l'
      rw [lookup_insert_isSome', lookup_union_isSome]
      exact Or.imp (fun h => (arrayTagMap_lookup2 _ _ _ _ _ h).1) (htd t l')
    · intro t l'
      rw [lookup_insert_isSome', lookup_union_isSome]
      exact Or.imp (fun h => (arrayTagMap_lookup2 _ _ _ _ _ h).1) (hsd t l')
  iframe %hws' %hwt'

@[rocq_alias simuliris.stacked_borrows.inv_accessors.bor_interp_readN_target_local]
theorem borInterp_readN_target_local [BorStateGS GF] (σₜ σₛ : State) (t : PtrId) (l : Loc) (v : Value) :
    ⊢ borInterp scRel σₜ σₛ -∗ l ↦t∗[.local_]{t} v -∗ t $$ᵏ .local_ -∗
      ⌜∀ i : Nat, i < v.length → σₜ.shp[l +ₗ i]? = v[i]?⌝ ∗
      ⌜∀ i : Nat, i < v.length → BorStateOwn (l +ₗ i) t .local_ σₜ⌝ := by
  unfold borInterp borAuth
  dsimp only [tagToken, arrayTagTarget, arrayTag]
  iintro ⟨%Mc, %Mtag, %Mₜ, %Mₛ, ⟨Hc, Hta, Ht, Hs⟩, -, -, Hrel, %hc, %htag, -, -⟩ Hp Htag
  ihave %hlook := tkmap_lookup $$ Hta Htag
  obtain ⟨_, _, hct, hcs, _⟩ := htag.1 _ _ hlook
  ihave %hlookup := ghostMap_arrayTag_lookup $$ Ht Hp
  iapply pure_sep.mpr
  ipureintro
  suffices h : ∀ i : Nat, i < v.length → σₜ.shp[l +ₗ i]? = v[i]? ∧
      σₜ.sst[l +ₗ i]? = some [⟨.unique, .tagged t, none⟩] from
    ⟨fun i hi => (h i hi).1, fun i hi => (h i hi).2⟩
  intro i hi
  have hl := hlookup i hi
  have hv := list_lookup_lookup_total v i (by rw [List.getElem?_eq_getElem hi]; rfl)
  rw [hv] at hl
  have hctrl := hct _ _ hl
  obtain ⟨hstack, hmem⟩ := locControlled_local _ _ _ _ hctrl
  exact ⟨hmem.trans hv.symm, hstack⟩

@[rocq_alias simuliris.stacked_borrows.inv_accessors.bor_interp_readN_target_protected]
theorem borInterp_readN_target_protected [BorStateGS GF] (σₜ σₛ : State) (t : PtrId) (tk : TagKind) (l : Loc) (v : Value)
    (c : CallId) (M : CallSet) (hprot : ∀ i : Nat, i < v.length → CallSetIn M t (l +ₗ i)) :
    ⊢ borInterp scRel σₜ σₛ -∗ l ↦t∗[tk]{t} v -∗ t $$ᵏ tk -∗ c @@ M -∗
      ⌜∀ i : Nat, i < v.length → σₜ.shp[l +ₗ i]? = v[i]?⌝ ∗
      ⌜∀ i : Nat, i < v.length → BorStateOwn (l +ₗ i) t tk σₜ⌝ := by
  unfold borInterp borAuth
  dsimp only [tagToken, arrayTagTarget, arrayTag, callSetToken, callSetIs]
  iintro ⟨%Mc, %Mtag, %Mₜ, %Mₛ, ⟨Hc, Hta, Ht, Hs⟩, -, -, Hrel, %hc, %htag, -, -⟩ Hp Htag Hcall
  ihave %hlook := tkmap_lookup $$ Hta Htag
  obtain ⟨_, _, hct, hcs, _⟩ := htag.1 _ _ hlook
  ihave %hlookup := ghostMap_arrayTag_lookup $$ Ht Hp
  ihave %hcl := ghost_map_lookup $$ Hc Hcall
  iapply pure_sep.mpr
  ipureintro
  suffices h : ∀ i : Nat, i < v.length → σₜ.shp[l +ₗ i]? = v[i]? ∧
      BorStateOwn (l +ₗ i) t tk σₜ from
    ⟨fun i hi => (h i hi).1, fun i hi => (h i hi).2⟩
  intro i hi
  have hl := hlookup i hi
  have hv := list_lookup_lookup_total v i (by rw [List.getElem?_eq_getElem hi]; rfl)
  rw [hv] at hl
  have hctrl := hct _ _ hl
  have hpre : BorStatePre (l +ₗ i) t tk σₜ := by
    have hp := callSetInterp_access Mc σₜ c t (l +ₗ i) hc ⟨M, hcl, hprot i hi⟩
    exact locProtected_borStatePre _ _ _ _ _ hp
  obtain ⟨ho, hmem⟩ := hctrl hpre
  exact ⟨hmem.trans hv.symm, ho⟩

@[rocq_alias simuliris.stacked_borrows.inv_accessors.bor_interp_readN_target]
theorem borInterp_readN_target [BorStateGS GF] (σₜ σₛ : State) (t : PtrId) (tk : TagKind) (l : Loc) (v : Value) :
    ⊢ borInterp scRel σₜ σₛ -∗ l ↦t∗[tk]{t} v -∗ t $$ᵏ tk -∗
      ⌜∀ i : Nat, i < v.length → LocControlled (l +ₗ i) t tk (v !!! i) σₜ⌝ := by
  unfold borInterp borAuth
  dsimp only [tagToken, arrayTagTarget, arrayTag]
  iintro ⟨%Mc, %Mtag, %Mₜ, %Mₛ, ⟨Hc, Hta, Ht, Hs⟩, -, -, Hrel, %hc, %htag, -, -⟩ Hp Htag
  ihave %hlook := tkmap_lookup $$ Hta Htag
  obtain ⟨_, _, hct, hcs, _⟩ := htag.1 _ _ hlook
  ihave %hlookup := ghostMap_arrayTag_lookup $$ Ht Hp
  ipureintro
  intro i hi
  have hl := hlookup i hi
  have hv := list_lookup_lookup_total v i (by rw [List.getElem?_eq_getElem hi]; rfl)
  rw [hv] at hl
  exact hct _ _ hl

@[rocq_alias simuliris.stacked_borrows.inv_accessors.bor_interp_readN_source]
theorem borInterp_readN_source [BorStateGS GF] (σₜ σₛ : State) (t : PtrId) (tk : TagKind) (l : Loc) (v : Value) :
    ⊢ borInterp scRel σₜ σₛ -∗ l ↦s∗[tk]{t} v -∗ t $$ᵏ tk -∗
      ⌜∀ i : Nat, i < v.length → LocControlled (l +ₗ i) t tk (v !!! i) σₛ⌝ := by
  unfold borInterp borAuth
  dsimp only [tagToken, arrayTagSource, arrayTag]
  iintro ⟨%Mc, %Mtag, %Mₜ, %Mₛ, ⟨Hc, Hta, Ht, Hs⟩, -, -, Hrel, %hc, %htag, -, -⟩ Hp Htag
  ihave %hlook := tkmap_lookup $$ Hta Htag
  obtain ⟨_, _, hct, hcs, _⟩ := htag.1 _ _ hlook
  ihave %hlookup := ghostMap_arrayTag_lookup $$ Hs Hp
  ipureintro
  intro i hi
  have hl := hlookup i hi
  have hv := list_lookup_lookup_total v i (by rw [List.getElem?_eq_getElem hi]; rfl)
  rw [hv] at hl
  exact hcs _ _ hl

@[rocq_alias simuliris.stacked_borrows.inv_accessors.bor_interp_readN_source_protected]
theorem borInterp_readN_source_protected [BorStateGS GF] (σₜ σₛ : State) (t : PtrId) (tk : TagKind) (l : Loc) (v : Value)
    (c : CallId) (M : CallSet) (hprot : ∀ i : Nat, i < v.length → CallSetIn M t (l +ₗ i)) :
    ⊢ borInterp scRel σₜ σₛ -∗ l ↦s∗[tk]{t} v -∗ t $$ᵏ tk -∗ c @@ M -∗
      ⌜∀ i : Nat, i < v.length → σₛ.shp[l +ₗ i]? = v[i]?⌝ ∗
      ⌜∀ i : Nat, i < v.length → BorStateOwn (l +ₗ i) t tk σₛ⌝ := by
  unfold borInterp borAuth
  dsimp only [tagToken, arrayTagSource, arrayTag, callSetToken, callSetIs]
  iintro ⟨%Mc, %Mtag, %Mₜ, %Mₛ, ⟨Hc, Hta, Ht, Hs⟩, -, -, Hrel, %hc, %htag, -, -⟩ Hp Htag Hcall
  ihave %hlook := tkmap_lookup $$ Hta Htag
  obtain ⟨_, _, hct, hcs, _⟩ := htag.1 _ _ hlook
  ihave %hlookup := ghostMap_arrayTag_lookup $$ Hs Hp
  ihave %hcl := ghost_map_lookup $$ Hc Hcall
  ihave %hprots := locProtectedBy_source $$ Hrel
  iapply pure_sep.mpr
  ipureintro
  suffices h : ∀ i : Nat, i < v.length → σₛ.shp[l +ₗ i]? = v[i]? ∧
      BorStateOwn (l +ₗ i) t tk σₛ from
    ⟨fun i hi => (h i hi).1, fun i hi => (h i hi).2⟩
  intro i hi
  have hl := hlookup i hi
  have hv := list_lookup_lookup_total v i (by rw [List.getElem?_eq_getElem hi]; rfl)
  rw [hv] at hl
  have hctrl := hcs _ _ hl
  have hpre : BorStatePre (l +ₗ i) t tk σₛ := by
    have hp := callSetInterp_access Mc σₜ c t (l +ₗ i) hc ⟨M, hcl, hprot i hi⟩
    exact locProtected_borStatePre _ _ _ _ _ (hprots _ _ _ hp)
  obtain ⟨ho, hmem⟩ := hctrl hpre
  exact ⟨hmem.trans hv.symm, ho⟩

@[rocq_alias simuliris.stacked_borrows.inv_accessors.bor_interp_readN_source_local]
theorem borInterp_readN_source_local [BorStateGS GF] (σₜ σₛ : State) (t : PtrId) (l : Loc) (v : Value) :
    ⊢ borInterp scRel σₜ σₛ -∗ l ↦s∗[.local_]{t} v -∗ t $$ᵏ .local_ -∗
      ⌜∀ i : Nat, i < v.length → σₛ.shp[l +ₗ i]? = v[i]?⌝ ∗
      ⌜∀ i : Nat, i < v.length → BorStateOwn (l +ₗ i) t .local_ σₛ⌝ := by
  unfold borInterp borAuth
  dsimp only [tagToken, arrayTagSource, arrayTag]
  iintro ⟨%Mc, %Mtag, %Mₜ, %Mₛ, ⟨Hc, Hta, Ht, Hs⟩, -, -, Hrel, %hc, %htag, -, -⟩ Hp Htag
  ihave %hlook := tkmap_lookup $$ Hta Htag
  obtain ⟨_, _, hct, hcs, _⟩ := htag.1 _ _ hlook
  ihave %hlookup := ghostMap_arrayTag_lookup $$ Hs Hp
  iapply pure_sep.mpr
  ipureintro
  suffices h : ∀ i : Nat, i < v.length → σₛ.shp[l +ₗ i]? = v[i]? ∧
      σₛ.sst[l +ₗ i]? = some [⟨.unique, .tagged t, none⟩] from
    ⟨fun i hi => (h i hi).1, fun i hi => (h i hi).2⟩
  intro i hi
  have hl := hlookup i hi
  have hv := list_lookup_lookup_total v i (by rw [List.getElem?_eq_getElem hi]; rfl)
  rw [hv] at hl
  have hctrl := hcs _ _ hl
  obtain ⟨hstack, hmem⟩ := locControlled_local _ _ _ _ hctrl
  exact ⟨hmem.trans hv.symm, hstack⟩

@[rocq_alias simuliris.stacked_borrows.inv_accessors.loc_controlled_write_update]
theorem locControlled_write_update (σ : State) (bor : Tag) (tk : TagKind) (l l' : Loc)
    (n : Nat) (α' : Stacks) (sc : Scalar) (v : Value) (t : PtrId)
    (hw : StateWf σ)
    (hpub : bor = .tagged t ∧ (∃ i : Nat, l = l' +ₗ i ∧ i < n) → tk = .pub)
    (hstack : memoryWritten σ.sst σ.scs l' bor n = some α') (hlen : v.length = n)
    (hc : LocControlled l t tk sc σ) :
    LocControlled l t tk sc ⟨writeMem l' v σ.shp, α', σ.scs, σ.snp, σ.snc⟩ := by
  subst n
  unfold memoryWritten at hstack
  rcases writeMem_lookup_case l' v σ.shp l with ⟨i, hi, rfl, _⟩ | ⟨hi, he⟩
  case inr =>
    have hs := (forEach_lookup _ _ _ _ _ hstack).2.2 l hi
    unfold LocControlled at hc ⊢
    cases tk <;> simpa only [BorStatePre, BorStateOwn, hs, he] using hc
  intro hp
  have hsub := forEach_access1 _ _ _ _ _ _ _ hstack
  obtain ⟨ho, hm⟩ := hc (by
    cases tk with
    | local_ => trivial
    | pub | unq =>
      obtain ⟨stk, pm, pro, hstk, hit, hpm⟩ := hp
      obtain ⟨stk', hs, hsub', _⟩ := hsub _ _ hstk
      obtain ⟨⟨pm', tg', pro'⟩, hit', htg, _, hperm⟩ := hsub' _ hit
      dsimp only at htg hperm
      exact ⟨stk', pm', pro', hs, htg.symm ▸ hit', (hperm hpm).symm ▸ hpm⟩)
  have ha := (forEach_lookup _ _ _ _ _ hstack).1
  exfalso
  cases tk with
  | pub =>
    obtain ⟨stk', pm, pro, hs', hit, _⟩ := hp
    obtain ⟨stk, hs, hactive⟩ := ho
    obtain ⟨stk'', hs'', hdo⟩ := ha i _ hi hs
    obtain ⟨⟨j, s⟩, hacc, he⟩ := Option.bind_eq_some_iff.mp hdo
    cases he
    cases Option.some.inj (hs'.symm.trans hs'')
    exact access1_write_remove_incompatible_activeSRO _ _ _ _ _ _ (hw.stackItem _ _ hs).2
      hactive hacc pm pro hit
  | unq =>
    obtain ⟨stk', pm, pro, hs', hit, _⟩ := hp
    obtain ⟨stk, hs, pro', rest, hhead⟩ := ho
    obtain ⟨stk'', hs'', hdo⟩ := ha i _ hi hs
    obtain ⟨⟨j, s⟩, hacc, he⟩ := Option.bind_eq_some_iff.mp hdo
    cases he
    cases Option.some.inj (hs'.symm.trans hs'')
    refine access1_write_remove_incompatible_head _ _ _ _ _ _ (hw.stackItem _ _ hs).2
      ⟨pro', rest, hhead⟩ hacc ?_ pm pro hit
    intro hb
    cases hpub ⟨hb.symm, i, rfl, hi⟩
  | local_ =>
    obtain ⟨stk'', _, hacc⟩ := ha i _ hi ho
    obtain ⟨⟨j, s⟩, hacc, _⟩ := Option.bind_eq_some_iff.mp hacc
    obtain ⟨it, hit, ht, _⟩ := access1_in_stack _ _ _ _ _ _ hacc
    rw [List.mem_singleton] at hit
    subst it
    cases hpub ⟨ht.symm, i, rfl, hi⟩

@[rocq_alias simuliris.stacked_borrows.inv_accessors.state_upd_mem_compose]
theorem stateUpdMem_compose (f g : Mem → Mem) (σ : State) :
    stateUpdMem f (stateUpdMem g σ) = stateUpdMem (f ∘ g) σ := by
  cases σ
  rfl

@[rocq_alias simuliris.stacked_borrows.inv_accessors.write_mem_insert_commute_1]
theorem writeMem_insert_commute_1 (l l' : Loc) (v : Value) (sc : Scalar) (M : Mem)
    (hl : l.2 < l'.2) : (writeMem l' v M).insert l sc = writeMem l' v (M.insert l sc) := by
  induction v generalizing l l' sc M with
  | nil => rfl
  | cons x v ih =>
    rw [writeMem, writeMem, ih l (l' +ₗ 1) _ _ (by simp only [shiftLoc]; omega)]
    rw [insert_insert_ne _ _ _ (show l' ≠ l from fun h => by subst l'; omega)]

@[rocq_alias simuliris.stacked_borrows.inv_accessors.write_mem_head]
theorem writeMem_head (l : Loc) (sc : Scalar) (v : Value) (M : Mem) :
    (writeMem (l +ₗ 1) v M).insert l sc = writeMem l (sc :: v) M := by
  rw [writeMem_insert_commute_1 _ _ _ _ _ (by simp only [shiftLoc]; omega)]
  rfl

@[rocq_alias simuliris.stacked_borrows.inv_accessors.state_upd_mem_proper]
theorem stateUpdMem_proper (f g : Mem → Mem) (he : ∀ m m', m = m' → f m = g m')
    (σ σ' : State) (hs : σ = σ') : stateUpdMem f σ = stateUpdMem g σ' := by
  subst σ'
  cases σ
  unfold stateUpdMem
  rw [he _ _ rfl]

@[rocq_alias simuliris.stacked_borrows.inv_accessors.state_upd_write_mem_head]
theorem stateUpd_writeMem_head (sc : Scalar) (v : Value) (l : Loc) (σ : State) :
    stateUpdMem ((fun h : Mem => h.insert l sc) ∘ writeMem (l +ₗ 1) v) σ =
      stateUpdMem (writeMem l (sc :: v)) σ := by
  cases σ
  simp only [stateUpdMem, Function.comp_apply, writeMem_head]

@[rocq_alias simuliris.stacked_borrows.inv_accessors.state_wf_upd_mem]
theorem stateWf_upd_mem (σ : State) (l : Loc) (sc : Scalar) (hs : σ.shp[l]?.isSome)
    (hw : StateWf σ) : StateWf (stateUpdMem (fun h => h.insert l sc) σ) := by
  obtain ⟨hd, hi, hn, hc⟩ := hw
  refine ⟨?_, hi, hn, hc⟩
  dsimp only [stateUpdMem]
  rw [dom_insert, ← hd]
  apply LawfulSet.ext
  intro l'
  rw [LawfulSet.mem_union, LawfulSet.mem_singleton]
  exact ⟨fun h => h.elim (fun e => e.symm ▸ mem_dom.mpr hs) id, Or.inr⟩

@[rocq_alias simuliris.stacked_borrows.inv_accessors.bor_interp_write_target_local]
theorem borInterp_write_target_local [BorStateGS GF] (σₜ σₛ : State) (t : PtrId) (l : Loc)
    (sc sc' : Scalar) :
    ⊢ borInterp scRel σₜ σₛ -∗ l ↦t[.local_]{t} sc -∗ t $$ᵏ .local_ ==∗
      borInterp scRel (stateUpdMem (fun h => h.insert l sc') σₜ) σₛ ∗
      l ↦t[.local_]{t} sc' ∗ t $$ᵏ .local_ := by
  unfold borInterp borAuth
  dsimp only [heapViewTarget, tkToFrac, tagToken]
  iintro ⟨%Mc, %Mt, %Mₜ, %Mₛ, ⟨Hc, Hta, Ht, Hs⟩, Htaint, Hpub, Hrel, %hc, %htag, %hws, %hwt⟩
  iintro Hp Htag
  ihave %hlook := tkmap_lookup $$ Hta Htag
  obtain ⟨htag, htd, hsd⟩ := htag
  obtain ⟨_, _, hct, hcs, ha⟩ := htag _ _ hlook
  ihave %hlk := ghost_map_lookup $$ Ht Hp
  have hctrl := hct _ _ hlk
  obtain ⟨hs, hm⟩ := locControlled_local _ _ _ _ hctrl
  imod ghost_map_update sc' $$ Ht Hp with ⟨Ht, $⟩
  imodintro
  iframe Htag
  iexists Mc, Mt, Mₜ.insert (t, l) sc', Mₛ
  rw [partialMap_insert]
  iframe Hc Hta Ht Hs
  isplitl [Htaint]
  · iexact Htaint
  isplitl [Hpub]
  · unfold pubCidInterp callIdIsPublic
    dsimp only [stateUpdMem]
    iexact Hpub
  isplitl [Hrel]
  · iapply stateRel_upd_priv_target scRel Mt Mₜ Mc σₜ σₛ l t sc' $$ Hrel
    · exact Option.isSome_iff_exists.mpr ⟨sc, hm⟩
    · exact ⟨.local_, hlook, Option.isSome_iff_exists.mpr ⟨sc, hlk⟩,
        .inl rfl⟩
  isplit
  · exact pure_intro hc
  isplit
  rotate_left
  · isplit
    · exact pure_intro hws
    · exact pure_intro (stateWf_upd_mem _ _ _ (Option.isSome_iff_exists.mpr ⟨sc, hm⟩) hwt)
  ipureintro
  refine ⟨?_, ?_, hsd⟩
  · intro t' tk' htk'
    obtain ⟨hlt, hls, hat, has', hag⟩ := htag _ _ htk'
    refine ⟨hlt, hls, ?_, has', ?_⟩
    · intro l' sc₀ hsc
      by_cases ht : t = t'
      case neg =>
        rw [lookup_insert_ne (show (t', l') ≠ (t, l) from fun he => ht (congrArg Prod.fst he.symm))] at hsc
        by_cases he : l' = l
        · subst l'
          exact locControlled_local_authoritative _ _ _ _ _ _ _ _
            (locControlled_mem_insert _ _ _ _ _ _ hctrl) (hat _ _ hsc) ht
        · exact locControlled_mem_insert_ne _ _ _ _ _ _ _ he (hat _ _ hsc)
      subst t'
      by_cases he : l' = l
      · subst l'
        rw [Std.ExtTreeMap.getElem?_insert_self] at hsc
        cases hsc
        exact locControlled_mem_insert _ _ _ _ _ _ (hat _ _ hlk)
      · rw [lookup_insert_ne (show (t, l') ≠ (t, l) from fun h => he (congrArg Prod.snd h))] at hsc
        exact locControlled_mem_insert_ne _ _ _ _ _ _ _ he (hat _ _ hsc)
    · by_cases ht : t = t'
      · subst t'
        exact domAgreeOnTag_upd_target _ _ _ _ _ (Option.isSome_iff_exists.mpr ⟨sc, hlk⟩) hag
      · exact domAgreeOnTag_upd_ne_target _ _ _ _ _ _ ht hag
  · intro t' l' h
    rcases lookup_insert_isSome.mp h with he | ⟨_, h⟩
    · cases he
      exact Option.isSome_iff_exists.mpr ⟨_, hlook⟩
    · exact htd t' l' h

@[rocq_alias simuliris.stacked_borrows.inv_accessors.bor_interp_writeN_target_local]
theorem borInterp_writeN_target_local [BorStateGS GF] (σₜ σₛ : State) (t : PtrId)
    (l : Loc) (v v' : Value) :
    ⊢ borInterp scRel σₜ σₛ -∗ l ↦t∗[.local_]{t} v -∗ t $$ᵏ .local_ -∗ ⌜v'.length = v.length⌝ ==∗
      borInterp scRel (stateUpdMem (writeMem l v') σₜ) σₛ ∗
      l ↦t∗[.local_]{t} v' ∗ t $$ᵏ .local_ := by
  dsimp only [arrayTagTarget, arrayTag]
  irevert %l %v
  iinduction v' with
  | nil =>
    iintro %l %v Hbor Hp Htag %hlen
    cases v with
    | cons => simp at hlen
    | nil =>
      imodintro
      iframe Htag Hp
      dsimp only [stateUpdMem, writeMem]
      iexact Hbor
  | cons sc' v' IH =>
    iintro %l %v Hbor Hp Htag %hlen
    cases v with
    | nil => simp at hlen
    | cons sc v =>
      icases bigSepL_cons.mp $$ Hp with ⟨Hh, Hp⟩
      have hshift (i : Nat) : l +ₗ (i.succ : Int) = l +ₗ 1 +ₗ i := by
        rw [shiftLoc_assoc, show (i.succ : Int) = 1 + i by omega]
      imod IH $$ %(l +ₗ 1) %v Hbor [Hp] Htag %(Nat.succ.inj hlen) with ⟨Hbor, Hp, Htag⟩
      · iapply bigSepL_mono $$ Hp
        intro i _ _
        rw [hshift]
      imod borInterp_write_target_local _ _ t (l +ₗ (0 : Nat)) sc sc' $$ Hbor Hh Htag
        with ⟨Hbor, Hh, Htag⟩
      imodintro
      iframe Htag
      isplitl [Hbor]
      · rw [stateUpdMem_compose, shiftLoc_zero_nat, stateUpd_writeMem_head]
        iexact Hbor
      rw [bigSepL_cons.to_eq]
      iframe Hh
      iapply bigSepL_mono $$ Hp
      intro i _ _
      rw [hshift]

@[rocq_alias simuliris.stacked_borrows.inv_accessors.bor_interp_write_source_local]
theorem borInterp_write_source_local [BorStateGS GF] (σₜ σₛ : State) (t : PtrId) (l : Loc)
    (sc sc' : Scalar) :
    ⊢ borInterp scRel σₜ σₛ -∗ l ↦s[.local_]{t} sc -∗ t $$ᵏ .local_ ==∗
      borInterp scRel σₜ (stateUpdMem (fun h => h.insert l sc') σₛ) ∗
      l ↦s[.local_]{t} sc' ∗ t $$ᵏ .local_ := by
  unfold borInterp borAuth
  dsimp only [heapViewSource, tkToFrac, tagToken]
  iintro ⟨%Mc, %Mt, %Mₜ, %Mₛ, ⟨Hc, Hta, Ht, Hs⟩, Htaint, Hpub, Hrel, %hc, %htag, %hws, %hwt⟩
  iintro Hp Htag
  ihave %hlook := tkmap_lookup $$ Hta Htag
  obtain ⟨htag, htd, hsd⟩ := htag
  obtain ⟨_, _, hct, hcs, ha⟩ := htag _ _ hlook
  ihave %hlk := ghost_map_lookup $$ Hs Hp
  have hctrl := hcs _ _ hlk
  obtain ⟨hs, hm⟩ := locControlled_local _ _ _ _ hctrl
  ihave %hd := stateRel_dom_eq $$ Hrel
  imod ghost_map_update sc' $$ Hs Hp with ⟨Hs, $⟩
  imodintro
  iframe Htag
  iexists Mc, Mt, Mₜ, Mₛ.insert (t, l) sc'
  rw [partialMap_insert]
  iframe Hc Hta Ht Hs
  isplitl [Htaint]
  · unfold tagTaintedInterp
    dsimp only [stateUpdMem]
    iexact Htaint
  isplitl [Hpub]
  · unfold pubCidInterp callIdIsPublic
    dsimp only [stateUpdMem]
    iexact Hpub
  isplitl [Hrel]
  · iapply stateRel_upd_priv_source scRel Mt Mₜ Mc σₜ σₛ l t sc' $$ Hrel
    · apply mem_dom.mp
      rw [hd]
      exact mem_dom.mpr (Option.isSome_iff_exists.mpr ⟨sc, hm⟩)
    · exact ⟨.local_, hlook, ha.2 l (Option.isSome_iff_exists.mpr ⟨sc, hlk⟩),
        .inl rfl⟩
  isplit
  · exact pure_intro hc
  isplit
  rotate_left
  · isplit
    · exact pure_intro (stateWf_upd_mem _ _ _ (Option.isSome_iff_exists.mpr ⟨sc, hm⟩) hws)
    · exact pure_intro hwt
  ipureintro
  refine ⟨?_, htd, ?_⟩
  · intro t' tk' htk'
    obtain ⟨hlt, hls, hat, has', hag⟩ := htag _ _ htk'
    refine ⟨hlt, hls, hat, ?_, ?_⟩
    · intro l' sc₀ hsc
      by_cases ht : t = t'
      case neg =>
        rw [lookup_insert_ne (show (t', l') ≠ (t, l) from fun he => ht (congrArg Prod.fst he.symm))] at hsc
        by_cases he : l' = l
        · subst l'
          exact locControlled_local_authoritative _ _ _ _ _ _ _ _
            (locControlled_mem_insert _ _ _ _ _ _ hctrl) (has' _ _ hsc) ht
        · exact locControlled_mem_insert_ne _ _ _ _ _ _ _ he (has' _ _ hsc)
      subst t'
      by_cases he : l' = l
      · subst l'
        rw [Std.ExtTreeMap.getElem?_insert_self] at hsc
        cases hsc
        exact locControlled_mem_insert _ _ _ _ _ _ (has' _ _ hlk)
      · rw [lookup_insert_ne (show (t, l') ≠ (t, l) from fun h => he (congrArg Prod.snd h))] at hsc
        exact locControlled_mem_insert_ne _ _ _ _ _ _ _ he (has' _ _ hsc)
    · by_cases ht : t = t'
      · subst t'
        exact domAgreeOnTag_upd_source _ _ _ _ _ (Option.isSome_iff_exists.mpr ⟨sc, hlk⟩) hag
      · exact domAgreeOnTag_upd_ne_source _ _ _ _ _ _ ht hag
  · intro t' l' h
    rcases lookup_insert_isSome.mp h with he | ⟨_, h⟩
    · cases he
      exact Option.isSome_iff_exists.mpr ⟨_, hlook⟩
    · exact hsd t' l' h

@[rocq_alias simuliris.stacked_borrows.inv_accessors.bor_interp_writeN_source_local]
theorem borInterp_writeN_source_local [BorStateGS GF] (σₜ σₛ : State) (t : PtrId)
    (l : Loc) (v v' : Value) :
    ⊢ borInterp scRel σₜ σₛ -∗ l ↦s∗[.local_]{t} v -∗ t $$ᵏ .local_ -∗ ⌜v'.length = v.length⌝ ==∗
      borInterp scRel σₜ (stateUpdMem (writeMem l v') σₛ) ∗
      l ↦s∗[.local_]{t} v' ∗ t $$ᵏ .local_ := by
  dsimp only [arrayTagSource, arrayTag]
  irevert %l %v
  iinduction v' with
  | nil =>
    iintro %l %v Hbor Hp Htag %hlen
    cases v with
    | cons => simp at hlen
    | nil =>
      imodintro
      iframe Htag Hp
      dsimp only [stateUpdMem, writeMem]
      iexact Hbor
  | cons sc' v' IH =>
    iintro %l %v Hbor Hp Htag %hlen
    cases v with
    | nil => simp at hlen
    | cons sc v =>
      icases bigSepL_cons.mp $$ Hp with ⟨Hh, Hp⟩
      have hshift (i : Nat) : l +ₗ (i.succ : Int) = l +ₗ 1 +ₗ i := by
        rw [shiftLoc_assoc, show (i.succ : Int) = 1 + i by omega]
      imod IH $$ %(l +ₗ 1) %v Hbor [Hp] Htag %(Nat.succ.inj hlen) with ⟨Hbor, Hp, Htag⟩
      · iapply bigSepL_mono $$ Hp
        intro i _ _
        rw [hshift]
      imod borInterp_write_source_local _ _ t (l +ₗ (0 : Nat)) sc sc' $$ Hbor Hh Htag
        with ⟨Hbor, Hh, Htag⟩
      imodintro
      iframe Htag
      isplitl [Hbor]
      · rw [stateUpdMem_compose, shiftLoc_zero_nat, stateUpd_writeMem_head]
        iexact Hbor
      rw [bigSepL_cons.to_eq]
      iframe Hh
      iapply bigSepL_mono $$ Hp
      intro i _ _
      rw [hshift]

@[rocq_alias simuliris.stacked_borrows.inv_accessors.loc_protected_by_mem_insert]
theorem locProtectedBy_mem_insert (σ : State) (t : PtrId) (l : Loc) (c : CallId) (sc' : Scalar) :
    LocProtectedBy σ t l c → LocProtectedBy (stateUpdMem (fun h => h.insert l sc') σ) t l c :=
  id

@[rocq_alias simuliris.stacked_borrows.inv_accessors.bor_interp_write_target_protected]
theorem borInterp_write_target_protected [BorStateGS GF] (σₜ σₛ : State) (t : PtrId) (l : Loc)
    (sc sc' : Scalar) (c : CallId) (M : CallSet) (hl : CallSetIn M t l) :
    ⊢ borInterp scRel σₜ σₛ -∗ l ↦t[.unq]{t} sc -∗ c @@ M -∗ t $$ᵏ .unq ==∗
      borInterp scRel (stateUpdMem (fun h => h.insert l sc') σₜ) σₛ ∗
      l ↦t[.unq]{t} sc' ∗ c @@ M ∗ t $$ᵏ .unq := by
  unfold borInterp borAuth
  dsimp only [heapViewTarget, tkToFrac, tagToken, callSetToken, callSetIs]
  iintro ⟨%Mc, %Mt, %Mₜ, %Mₛ, ⟨Hc, Hta, Ht, Hs⟩, Htaint, Hpub, Hrel, %hc, %htag, %hws, %hwt⟩
  iintro Hp Hcall Htag
  ihave %hlook := tkmap_lookup $$ Hta Htag
  ihave %hcall := ghost_map_lookup $$ Hc Hcall
  obtain ⟨htag, htd, hsd⟩ := htag
  obtain ⟨_, _, hct, hcs, ha⟩ := htag _ _ hlook
  ihave %hlk := ghost_map_lookup $$ Ht Hp
  have hctrl := hct _ _ hlk
  have hin : CallSetIn' Mc c t l := ⟨M, hcall, hl⟩
  have hp := callSetInterp_access Mc σₜ c t l hc hin
  obtain ⟨ho, hm⟩ := hctrl (locProtected_borStatePre _ _ _ _ .unq hp)
  imod ghost_map_update sc' $$ Ht Hp with ⟨Ht, $⟩
  imodintro
  iframe Htag Hcall
  iexists Mc, Mt, Mₜ.insert (t, l) sc', Mₛ
  rw [partialMap_insert]
  iframe Hc Hta Ht Hs
  isplitl [Htaint]
  · iexact Htaint
  isplitl [Hpub]
  · unfold pubCidInterp callIdIsPublic
    dsimp only [stateUpdMem]
    iexact Hpub
  isplitl [Hrel]
  · iapply stateRel_upd_priv_target scRel Mt Mₜ Mc σₜ σₛ l t sc' $$ Hrel
    · exact Option.isSome_iff_exists.mpr ⟨sc, hm⟩
    · exact ⟨.unq, hlook, Option.isSome_iff_exists.mpr ⟨sc, hlk⟩,
        .inr ⟨rfl, c, hin⟩⟩
  isplit
  · exact pure_intro hc
  isplit
  rotate_left
  · isplit
    · exact pure_intro hws
    · exact pure_intro (stateWf_upd_mem _ _ _ (Option.isSome_iff_exists.mpr ⟨sc, hm⟩) hwt)
  ipureintro
  refine ⟨?_, ?_, hsd⟩
  · intro t' tk' htk'
    obtain ⟨hlt, hls, hat, has', hag⟩ := htag _ _ htk'
    refine ⟨hlt, hls, ?_, has', ?_⟩
    · intro l' sc₀ hsc
      by_cases ht : t = t'
      case neg =>
        rw [lookup_insert_ne (show (t', l') ≠ (t, l) from fun he => ht (congrArg Prod.fst he.symm))] at hsc
        by_cases he : l' = l
        · subst l'
          exact locControlled_protected_authoritative _ _ _ _ _ _ _ _ _
            (locProtectedBy_mem_insert _ _ _ _ _ hp)
            (locControlled_mem_insert _ _ _ _ _ _ hctrl) (hat _ _ hsc) ht
        · exact locControlled_mem_insert_ne _ _ _ _ _ _ _ he (hat _ _ hsc)
      subst t'
      by_cases he : l' = l
      · subst l'
        rw [Std.ExtTreeMap.getElem?_insert_self] at hsc
        cases hsc
        exact locControlled_mem_insert _ _ _ _ _ _ (hat _ _ hlk)
      · rw [lookup_insert_ne (show (t, l') ≠ (t, l) from fun h => he (congrArg Prod.snd h))] at hsc
        exact locControlled_mem_insert_ne _ _ _ _ _ _ _ he (hat _ _ hsc)
    · by_cases ht : t = t'
      · subst t'
        exact domAgreeOnTag_upd_target _ _ _ _ _ (Option.isSome_iff_exists.mpr ⟨sc, hlk⟩) hag
      · exact domAgreeOnTag_upd_ne_target _ _ _ _ _ _ ht hag
  · intro t' l' h
    rcases lookup_insert_isSome.mp h with he | ⟨_, h⟩
    · cases he
      exact Option.isSome_iff_exists.mpr ⟨_, hlook⟩
    · exact htd t' l' h

@[rocq_alias simuliris.stacked_borrows.inv_accessors.bor_interp_writeN_target_protected]
theorem borInterp_writeN_target_protected [BorStateGS GF] (σₜ σₛ : State) (t : PtrId)
    (l : Loc) (v v' : Value) (c : CallId) (M : CallSet)
    (hin : ∀ i : Nat, i < v.length → CallSetIn M t (l +ₗ i)) :
    ⊢ borInterp scRel σₜ σₛ -∗ l ↦t∗[.unq]{t} v -∗ t $$ᵏ .unq -∗ c @@ M -∗ ⌜v'.length = v.length⌝ ==∗
      borInterp scRel (stateUpdMem (writeMem l v') σₜ) σₛ ∗
      l ↦t∗[.unq]{t} v' ∗ c @@ M ∗ t $$ᵏ .unq := by
  dsimp only [arrayTagTarget, arrayTag]
  irevert %l %v %hin
  iinduction v' with
  | nil =>
    iintro %l %v %hin Hbor Hp Htag Hc %hlen
    cases v with
    | cons => simp at hlen
    | nil =>
      imodintro
      iframe Htag Hp Hc
      dsimp only [stateUpdMem, writeMem]
      iexact Hbor
  | cons sc' v' IH =>
    iintro %l %v %hin Hbor Hp Htag Hc %hlen
    cases v with
    | nil => simp at hlen
    | cons sc v =>
      icases bigSepL_cons.mp $$ Hp with ⟨Hh, Hp⟩
      have hshift (i : Nat) : l +ₗ (i.succ : Int) = l +ₗ 1 +ₗ i := by
        rw [shiftLoc_assoc, show (i.succ : Int) = 1 + i by omega]
      have hin' : ∀ i : Nat, i < v.length → CallSetIn M t (l +ₗ 1 +ₗ i) := by
        intro i hi
        rw [← hshift]
        exact hin i.succ (Nat.succ_lt_succ hi)
      imod IH $$ %(l +ₗ 1) %v %hin' Hbor [Hp] Htag Hc %(Nat.succ.inj hlen) with ⟨Hbor, Hp, Hc, Htag⟩
      · iapply bigSepL_mono $$ Hp
        intro i _ _
        rw [hshift]
      imod borInterp_write_target_protected _ _ t (l +ₗ (0 : Nat)) sc sc' c M (hin 0 (by simp)) $$ Hbor Hh Hc Htag
        with ⟨Hbor, Hh, Hc, Htag⟩
      imodintro
      iframe Htag Hc
      isplitl [Hbor]
      · rw [stateUpdMem_compose, shiftLoc_zero_nat, stateUpd_writeMem_head]
        iexact Hbor
      rw [bigSepL_cons.to_eq]
      iframe Hh
      iapply bigSepL_mono $$ Hp
      intro i _ _
      rw [hshift]

@[rocq_alias simuliris.stacked_borrows.inv_accessors.bor_interp_write_source_protected]
theorem borInterp_write_source_protected [BorStateGS GF] (σₜ σₛ : State) (t : PtrId) (l : Loc)
    (sc sc' : Scalar) (c : CallId) (M : CallSet) (hl : CallSetIn M t l) :
    ⊢ borInterp scRel σₜ σₛ -∗ l ↦s[.unq]{t} sc -∗ c @@ M -∗ t $$ᵏ .unq ==∗
      borInterp scRel σₜ (stateUpdMem (fun h => h.insert l sc') σₛ) ∗
      l ↦s[.unq]{t} sc' ∗ c @@ M ∗ t $$ᵏ .unq := by
  unfold borInterp borAuth
  dsimp only [heapViewSource, tkToFrac, tagToken, callSetToken, callSetIs]
  iintro ⟨%Mc, %Mt, %Mₜ, %Mₛ, ⟨Hc, Hta, Ht, Hs⟩, Htaint, Hpub, Hrel, %hc, %htag, %hws, %hwt⟩
  iintro Hp Hcall Htag
  ihave %hlook := tkmap_lookup $$ Hta Htag
  ihave %hcall := ghost_map_lookup $$ Hc Hcall
  obtain ⟨htag, htd, hsd⟩ := htag
  obtain ⟨_, _, hct, hcs, ha⟩ := htag _ _ hlook
  ihave %hlk := ghost_map_lookup $$ Hs Hp
  have hctrl := hcs _ _ hlk
  have hin : CallSetIn' Mc c t l := ⟨M, hcall, hl⟩
  have hpt := callSetInterp_access Mc σₜ c t l hc hin
  ihave %hp := locProtectedBy_source $$ Hrel %t %l %c %hpt
  obtain ⟨ho, hm⟩ := hctrl (locProtected_borStatePre _ _ _ _ .unq hp)
  ihave %hd := stateRel_dom_eq $$ Hrel
  imod ghost_map_update sc' $$ Hs Hp with ⟨Hs, $⟩
  imodintro
  iframe Htag Hcall
  iexists Mc, Mt, Mₜ, Mₛ.insert (t, l) sc'
  rw [partialMap_insert]
  iframe Hc Hta Ht Hs
  isplitl [Htaint]
  · unfold tagTaintedInterp
    dsimp only [stateUpdMem]
    iexact Htaint
  isplitl [Hpub]
  · unfold pubCidInterp callIdIsPublic
    dsimp only [stateUpdMem]
    iexact Hpub
  isplitl [Hrel]
  · iapply stateRel_upd_priv_source scRel Mt Mₜ Mc σₜ σₛ l t sc' $$ Hrel
    · apply mem_dom.mp
      rw [hd]
      exact mem_dom.mpr (Option.isSome_iff_exists.mpr ⟨sc, hm⟩)
    · exact ⟨.unq, hlook, ha.2 l (Option.isSome_iff_exists.mpr ⟨sc, hlk⟩),
        .inr ⟨rfl, c, hin⟩⟩
  isplit
  · exact pure_intro hc
  isplit
  rotate_left
  · isplit
    · exact pure_intro (stateWf_upd_mem _ _ _ (Option.isSome_iff_exists.mpr ⟨sc, hm⟩) hws)
    · exact pure_intro hwt
  ipureintro
  refine ⟨?_, htd, ?_⟩
  · intro t' tk' htk'
    obtain ⟨hlt, hls, hat, has', hag⟩ := htag _ _ htk'
    refine ⟨hlt, hls, hat, ?_, ?_⟩
    · intro l' sc₀ hsc
      by_cases ht : t = t'
      case neg =>
        rw [lookup_insert_ne (show (t', l') ≠ (t, l) from fun he => ht (congrArg Prod.fst he.symm))] at hsc
        by_cases he : l' = l
        · subst l'
          exact locControlled_protected_authoritative _ _ _ _ _ _ _ _ _
            (locProtectedBy_mem_insert _ _ _ _ _ hp)
            (locControlled_mem_insert _ _ _ _ _ _ hctrl) (has' _ _ hsc) ht
        · exact locControlled_mem_insert_ne _ _ _ _ _ _ _ he (has' _ _ hsc)
      subst t'
      by_cases he : l' = l
      · subst l'
        rw [Std.ExtTreeMap.getElem?_insert_self] at hsc
        cases hsc
        exact locControlled_mem_insert _ _ _ _ _ _ (has' _ _ hlk)
      · rw [lookup_insert_ne (show (t, l') ≠ (t, l) from fun h => he (congrArg Prod.snd h))] at hsc
        exact locControlled_mem_insert_ne _ _ _ _ _ _ _ he (has' _ _ hsc)
    · by_cases ht : t = t'
      · subst t'
        exact domAgreeOnTag_upd_source _ _ _ _ _ (Option.isSome_iff_exists.mpr ⟨sc, hlk⟩) hag
      · exact domAgreeOnTag_upd_ne_source _ _ _ _ _ _ ht hag
  · intro t' l' h
    rcases lookup_insert_isSome.mp h with he | ⟨_, h⟩
    · cases he
      exact Option.isSome_iff_exists.mpr ⟨_, hlook⟩
    · exact hsd t' l' h

@[rocq_alias simuliris.stacked_borrows.inv_accessors.bor_interp_writeN_source_protected]
theorem borInterp_writeN_source_protected [BorStateGS GF] (σₜ σₛ : State) (t : PtrId)
    (l : Loc) (v v' : Value) (c : CallId) (M : CallSet)
    (hin : ∀ i : Nat, i < v.length → CallSetIn M t (l +ₗ i)) :
    ⊢ borInterp scRel σₜ σₛ -∗ l ↦s∗[.unq]{t} v -∗ t $$ᵏ .unq -∗ c @@ M -∗ ⌜v'.length = v.length⌝ ==∗
      borInterp scRel σₜ (stateUpdMem (writeMem l v') σₛ) ∗
      l ↦s∗[.unq]{t} v' ∗ c @@ M ∗ t $$ᵏ .unq := by
  dsimp only [arrayTagSource, arrayTag]
  irevert %l %v %hin
  iinduction v' with
  | nil =>
    iintro %l %v %hin Hbor Hp Htag Hc %hlen
    cases v with
    | cons => simp at hlen
    | nil =>
      imodintro
      iframe Htag Hp Hc
      dsimp only [stateUpdMem, writeMem]
      iexact Hbor
  | cons sc' v' IH =>
    iintro %l %v %hin Hbor Hp Htag Hc %hlen
    cases v with
    | nil => simp at hlen
    | cons sc v =>
      icases bigSepL_cons.mp $$ Hp with ⟨Hh, Hp⟩
      have hshift (i : Nat) : l +ₗ (i.succ : Int) = l +ₗ 1 +ₗ i := by
        rw [shiftLoc_assoc, show (i.succ : Int) = 1 + i by omega]
      have hin' : ∀ i : Nat, i < v.length → CallSetIn M t (l +ₗ 1 +ₗ i) := by
        intro i hi
        rw [← hshift]
        exact hin i.succ (Nat.succ_lt_succ hi)
      imod IH $$ %(l +ₗ 1) %v %hin' Hbor [Hp] Htag Hc %(Nat.succ.inj hlen) with ⟨Hbor, Hp, Hc, Htag⟩
      · iapply bigSepL_mono $$ Hp
        intro i _ _
        rw [hshift]
      imod borInterp_write_source_protected _ _ t (l +ₗ (0 : Nat)) sc sc' c M (hin 0 (by simp)) $$ Hbor Hh Hc Htag
        with ⟨Hbor, Hh, Hc, Htag⟩
      imodintro
      iframe Htag Hc
      isplitl [Hbor]
      · rw [stateUpdMem_compose, shiftLoc_zero_nat, stateUpd_writeMem_head]
        iexact Hbor
      rw [bigSepL_cons.to_eq]
      iframe Hh
      iapply bigSepL_mono $$ Hp
      intro i _ _
      rw [hshift]

@[rocq_alias simuliris.stacked_borrows.inv_accessors.loc_controlled_dealloc_update]
theorem locControlled_dealloc_update (σ : State) (l l' : Loc) (bor : Tag) (n : Nat)
    (α' : Stacks) (t : PtrId) (tk : TagKind) (sc : Scalar)
    (hd : memoryDeallocated σ.sst σ.scs l bor n = some α') (_hw : StateWf σ)
    (hpub : bor = .tagged t ∧ (∃ i : Nat, l' = l +ₗ i ∧ i < n) → tk = .pub)
    (hc : LocControlled l' t tk sc σ) :
    LocControlled l' t tk sc ⟨freeMem l n σ.shp, α', σ.scs, σ.snp, σ.snc⟩ := by
  intro hp
  unfold memoryDeallocated at hd
  cases tk with
  | pub | unq =>
    obtain ⟨stk, pm, pro, hs, hit, hpm⟩ := hp
    obtain ⟨hne, hs'⟩ := forEach_dealloc_lookup_Some _ _ _ _ _ hd _ _ hs
    obtain ⟨⟨stk', hs'', ho⟩, hm⟩ := hc ⟨stk, pm, pro, hs', hit, hpm⟩
    cases Option.some.inj (hs'.symm.trans hs'')
    refine ⟨⟨stk, hs, ho⟩, ?_⟩
    rcases freeMem_lookup_case l' l n σ.shp with ⟨_, he⟩ | ⟨i, hi, he, _⟩
    · exact he.trans hm
    · exact False.elim (hne i hi he)
  | local_ =>
    obtain ⟨ho, hm⟩ := hc trivial
    rcases freeMem_lookup_case l' l n σ.shp with ⟨hi, he⟩ | ⟨i, hi, rfl, _⟩
    · exact ⟨((forEach_dealloc_lookup _ _ _ _ _ hd).2 l' hi).trans ho, he.trans hm⟩
    obtain ⟨stk, _, hs, _, hd₁⟩ := (forEach_true_lookup_case_2 _ _ _ _ _ hd).1 i hi
    cases Option.some.inj (hs.symm.trans ho)
    obtain ⟨_, h, _⟩ := Option.bind_eq_some_iff.mp hd₁
    have ht := (dealloc1_singleton_Some _ _ _ (Option.isSome_iff_exists.mpr ⟨_, h⟩)).1
    cases hpub ⟨ht.symm, i, rfl, hi⟩

@[rocq_alias simuliris.stacked_borrows.inv_accessors.loc_controlled_retag_ref]
theorem locControlled_retag_ref (σ : State) (c : CallId) (l : Loc) (ot : Tag) (T : Ty)
    (mutab : Mutability) (α' : Stacks) (rk : RetagKind) (i : Nat) (sc : Scalar) :
    let nt := σ.snp
    let pk := PointerKind.refPtr mutab
    let tk := match mutab with | .mutable => TagKind.unq | .immutable => TagKind.pub
    (match mutab with | .immutable => isFreeze T = true | .mutable => True) →
    retag σ.sst σ.snp σ.scs c l ot rk pk T = some ((.tagged nt, α'), σ.snp.succ) →
    isTwoPhase rk = false → i < tsize T → σ.shp[l +ₗ i]? = some sc →
    LocControlled (l +ₗ i) nt tk sc ⟨σ.shp, α', σ.scs, σ.snp.succ, σ.snc⟩ := by
  intro nt pk tk hf hr hk hi hsc hp
  refine ⟨?_, hsc⟩
  cases mutab with
  | mutable =>
    obtain ⟨st, _, _, hst, _, _⟩ := hp
    refine ⟨st, hst, ?_⟩
    have hr' : retagRef σ.sst σ.scs σ.snp l ot T (.uniqueRef false) (addingProtector rk c) =
        some ((.tagged nt, α'), nt.succ) := by
      simpa only [retag, pk, hk] using hr
    obtain ⟨pro, ht⟩ := tagOnTop_retagRef_uniq _ _ _ _ _ _ _ _ _ _ hr' i hi
    change α'[l +ₗ i]? = some st at hst
    rw [hst, Option.bind_some] at ht
    exact ⟨pro, List.head?_eq_some_iff.mp ht⟩
  | immutable =>
    obtain ⟨stk, _, _, hs, _, _⟩ := hp
    refine ⟨stk, hs, ?_⟩
    have hr' : retagRef σ.sst σ.scs σ.snp l ot T .sharedRef (addingProtector rk c) =
        some ((.tagged nt, α'), nt.succ) := hr
    have ht := tagOnTop_retagRef_shr _ _ _ _ _ _ _ _ _ _ hf hr' i hi
    obtain ⟨stk', hs', ha⟩ := tagOnTop_shr_activeSRO _ _ _ ht
    cases Option.some.inj (hs.symm.trans hs')
    exact ha

@[rocq_alias simuliris.stacked_borrows.inv_accessors.loc_controlled_retag_update]
theorem locControlled_retag_update (σ : State) (c : CallId) (l l' : Loc) (t : PtrId)
    (tk' : TagKind) (ot : Tag) (T : Ty) (pk : PointerKind) (rk : RetagKind) (α' : Stacks)
    (nt : Tag) (nxtp' : PtrId) (sc : Scalar) (hw : StateWf σ)
    (hr : retag σ.sst σ.snp σ.scs c l ot rk pk T = some ((nt, α'), nxtp'))
    (hne : Tag.tagged t = ot → tk' = .pub) (hlt : t < σ.snp)
    (hc : LocControlled l' t tk' sc σ) :
    LocControlled l' t tk' sc ⟨σ.shp, α', σ.scs, nxtp', σ.snc⟩ := by
  intro hp
  cases tk' with
  | pub =>
    obtain ⟨stk', pm, pro, hs', hi', nd⟩ := hp
    obtain ⟨stk, hs, hi⟩ := retag_item_in _ _ _ _ _ _ _ _ _ _ _ _ hr _ _ t _ hs' hi' rfl nd hlt
    obtain ⟨⟨stk₁, hs₁, ht⟩, hl⟩ := hc ⟨stk, pm, pro, hs, hi, nd⟩
    refine ⟨⟨stk', hs', ?_⟩, hl⟩
    cases Option.some.inj (hs.symm.trans hs₁)
    have nd₂ := (hw.stackItem _ _ hs).2
    exact retag_item_activeSRO_preserving _ _ _ _ _ _ _ _ _ _ _ _ hr
      _ _ _ _ _ nd₂ hs hs' hi hi' rfl nd hlt ht
  | unq =>
    obtain ⟨stk', pm, pro, hs', hi', nd⟩ := hp
    obtain ⟨stk, hs, hi⟩ := retag_item_in _ _ _ _ _ _ _ _ _ _ _ _ hr _ _ t _ hs' hi' rfl nd hlt
    obtain ⟨⟨stk₁, hs₁, pro₁, ht⟩, hl⟩ := hc ⟨stk, pm, pro, hs, hi, nd⟩
    refine ⟨⟨stk', hs', ?_⟩, hl⟩
    cases Option.some.inj (hs.symm.trans hs₁)
    have nd₂ := (hw.stackItem _ _ hs).2
    have hi₁ : Item.mk .unique (.tagged t) pro₁ ∈ stk := by
      obtain ⟨rest, he⟩ := ht
      rw [he]
      exact List.mem_cons_self
    cases stackItemTaggedNoDup_eq _ _ _ t nd₂ hi₁ hi rfl rfl
    have ne : Tag.tagged t ≠ ot := by intro h; cases hne h
    exact ⟨pro, retag_item_head_preserving _ _ _ _ _ _ _ _ _ _ _ _ hr
      _ _ _ _ _ nd₂ hs hs' ne hi' hlt ht⟩
  | local_ =>
    obtain ⟨ho, hl⟩ := hc trivial
    have ne : ot ≠ .tagged t := by intro h; cases hne h.symm
    exact ⟨retag_Some_local _ _ _ _ _ _ _ _ _ _ _ _ hr _ _ ne ho, hl⟩

end Lemmas

@[rocq_alias simuliris.stacked_borrows.inv_accessors.local_access_eq]
theorem local_access_eq (l : Loc) (t : PtrId) (t' : Tag) (stk : Stack) (n : Nat) (stk' : Stack)
    (kind : AccessKind) (σₛ σₜ : State) (Mtag : TagMap) (Mₜ Mₛ : TaggedHeap)
    (hs : σₜ.sst[l]? = some stk) (hacc : access1 stk kind t' σₜ.scs = some (n, stk'))
    (htag : Mtag[t]? = some (.local_, ())) (ht : Mₜ[(t, l)]?.isSome)
    (hi : TagInterp Mtag Mₜ Mₛ σₜ σₛ) : t' = .tagged t ∧ stk' = stk := by
  obtain ⟨it, hin, rfl, _⟩ := access1_in_stack _ _ _ _ _ _ hacc
  obtain ⟨_, _, htl, _, _⟩ := hi.1 _ _ htag
  obtain ⟨sc, hsc⟩ := Option.isSome_iff_exists.mp ht
  obtain ⟨hc, _⟩ := locControlled_local _ _ _ _ (htl l sc hsc)
  obtain ⟨n', hn⟩ := tag_unique_head_access σₜ.scs _ (.tagged t) none kind ⟨[], rfl⟩
  cases Option.some.inj (hs.symm.trans hc)
  rw [List.mem_singleton] at hin
  subst it
  cases hacc.symm.trans hn
  exact ⟨rfl, rfl⟩

@[rocq_alias simuliris.stacked_borrows.inv_accessors.protector_access_eq]
theorem protector_access_eq (l : Loc) (t : PtrId) (t' : Tag) (stk : Stack) (n : Nat) (stk' : Stack)
    (kind : AccessKind) (σₛ σₜ : State) (Mtag : TagMap) (Mcall : CallMap) (Mₜ Mₛ : TaggedHeap)
    (hs : σₜ.sst[l]? = some stk) (hacc : access1 stk kind t' σₜ.scs = some (n, stk'))
    (htag : Mtag[t]? = some (.unq, ())) (ht : Mₜ[(t, l)]?.isSome)
    (hc : ∃ c, CallSetIn' Mcall c t l) (hi : TagInterp Mtag Mₜ Mₛ σₜ σₛ)
    (hci : CallSetInterp Mcall σₜ) (hw : StateWf σₜ) : t' = .tagged t := by
  obtain ⟨c, hc⟩ := hc
  obtain ⟨hin, _, stk'', pm, hs'', hit, hpm⟩ := callSetInterp_access _ _ _ _ _ hci hc
  obtain ⟨_, _, htl, _, _⟩ := hi.1 _ _ htag
  obtain ⟨sc, hsc⟩ := Option.isSome_iff_exists.mp ht
  obtain ⟨⟨rest, pro, he⟩, _⟩ :=
    locControlled_unq _ _ _ _ _ (htl l sc hsc) hs'' ⟨pm, some c, hit, hpm⟩
  cases Option.some.inj (hs.symm.trans hs'')
  subst stk
  have nd := (hw.stackItem _ _ hs).2
  have heq := stackItemTaggedNoDup_eq _ _ _ t nd hit List.mem_cons_self rfl rfl
  cases heq
  exact access1_incompatible_head_protector _ _ _ _ _ _ _ _ ⟨_, rfl⟩ hin hacc

@[rocq_alias simuliris.stacked_borrows.inv_accessors.priv_loc_UB_access_eq]
theorem privLoc_UB_access_eq (l : Loc) (kind : AccessKind) (σₛ σₜ : State) (t : PtrId) (t' : Tag)
    (stk : Stack) (Mtag : TagMap) (Mₜ Mₛ : TaggedHeap) (Mcall : CallMap)
    (hs : σₜ.sst[l]? = some stk) (hacc : (access1 stk kind t' σₜ.scs).isSome)
    (hp : PrivLoc Mtag Mₜ Mcall t l) (hi : TagInterp Mtag Mₜ Mₛ σₜ σₛ)
    (hci : CallSetInterp Mcall σₜ) (hw : StateWf σₜ) : t' = .tagged t := by
  obtain ⟨⟨n, stk'⟩, ha⟩ := Option.isSome_iff_exists.mp hacc
  rcases hp with ⟨tk, htag, ht, rfl | ⟨rfl, hc⟩⟩
  · exact (local_access_eq _ _ _ _ _ _ _ _ _ _ _ _ hs ha htag ht hi).1
  · exact protector_access_eq _ _ _ _ _ _ _ _ _ _ _ _ _ hs ha htag ht hc hi hci hw

@[rocq_alias simuliris.stacked_borrows.inv_accessors.untagged_or_public]
def UntaggedOrPublic (Mtag : TagMap) (t : Tag) : Prop :=
  match t with
  | .tagged t₂ => Mtag[t₂]? = some (.pub, ())
  | .untagged => True

@[rocq_alias simuliris.stacked_borrows.inv_accessors.priv_pub_access_UB]
theorem priv_pub_access_UB (l : Loc) (kind : AccessKind) (σₛ σₜ : State) (t : PtrId) (t' : Tag)
    (stk : Stack) (Mtag : TagMap) (Mcall : CallMap) (Mₜ Mₛ : TaggedHeap)
    (hs : σₜ.sst[l]? = some stk) (hacc : (access1 stk kind t' σₜ.scs).isSome)
    (hp : PrivLoc Mtag Mₜ Mcall t l) (hi : TagInterp Mtag Mₜ Mₛ σₜ σₛ)
    (hci : CallSetInterp Mcall σₜ) (hw : StateWf σₜ) (hpub : UntaggedOrPublic Mtag t') : False := by
  rw [privLoc_UB_access_eq _ _ _ _ _ _ _ _ _ _ _ hs hacc hp hi hci hw] at hpub
  rcases hp with ⟨tk, hl, _, rfl | ⟨rfl, _⟩⟩ <;> simp [UntaggedOrPublic, hl] at hpub

@[rocq_alias simuliris.stacked_borrows.inv_accessors.priv_loc_UB_retag_access_eq]
theorem privLoc_UB_retag_access_eq (σₛ σₜ : State) (c : CallId) (l : Loc) (old new : Tag)
    (mutab : Mutability) (T : Ty) (kind : RetagKind) (α' : Stacks) (nxtp' : PtrId)
    (Mtag : TagMap) (Mₜ Mₛ : TaggedHeap) (Mcall : CallMap)
    (fr : match mutab with | .immutable => isFreeze T = true | .mutable => True)
    (n2p : kind ≠ .twoPhase)
    (hr : retag σₜ.sst σₜ.snp σₜ.scs c l old kind (.refPtr mutab) T = some ((new, α'), nxtp')) :
    ∀ (i : Nat) t, i < tsize T → PrivLoc Mtag Mₜ Mcall t (l +ₗ i) →
      TagInterp Mtag Mₜ Mₛ σₜ σₛ → CallSetInterp Mcall σₜ →
      StateWf σₜ → UntaggedOrPublic Mtag old → False := by
  intro i t hi
  have nz : 0 < tsize T := Nat.zero_lt_of_lt hi
  obtain ⟨rfl, rfl⟩ := retag_change_ref_NZST _ _ _ _ _ _ _ _ _ _ _ _ nz hr
  obtain ⟨stk, stk', hs, _, hg⟩ := retag_Some_Ref _ _ _ _ _ _ _ _ _ _ _ _ nz fr n2p hr i hi
  have ha := grant_access1 _ _ _ _ _ (by cases mutab <;> simp) hg
  exact priv_pub_access_UB _ _ _ _ _ _ _ _ _ _ _ hs ha

section Lemmas

@[rocq_alias simuliris.stacked_borrows.inv_accessors.memory_read_access1]
theorem memoryRead_access1 (stks : Stacks) (l : Loc) (n : Nat) (t : PtrId) (calls : CallIdSet)
    (h : ∀ i : Nat, i < n → ∃ stk, stks[l +ₗ i]? = some stk ∧
      ∃ m, access1 stk .read (.tagged t) calls = some (m, stk)) :
    memoryRead stks calls l (.tagged t) n = some stks := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨stk, hl, m, ha⟩ := h n (Nat.lt_succ_self n)
    rw [memoryRead, forEach, hl]
    simp only [Option.bind_eq_bind, Option.bind_some, ha, Option.pure_def, Bool.false_eq_true, ↓reduceIte,
      GMap.insert_id hl]
    exact ih (fun i hi => h i (Nat.lt_succ_of_lt hi))

@[rocq_alias simuliris.stacked_borrows.inv_accessors.bor_state_own_access1_read]
theorem borStateOwn_access1_read (l : Loc) (t : PtrId) (tk : TagKind) (stk : Stack) (σ : State)
    (ho : BorStateOwn l t tk σ) (hs : σ.sst[l]? = some stk) :
    ∃ n, access1 stk .read (.tagged t) σ.scs = some (n, stk) := by
  cases tk with
  | pub =>
    obtain ⟨st, he, ha⟩ := ho
    cases Option.some.inj (hs.symm.trans he)
    exact tag_SRO_top_access _ _ _ ha
  | unq =>
    obtain ⟨st, he, pro, rest, hh⟩ := ho
    cases Option.some.inj (hs.symm.trans he)
    exact tag_unique_head_access _ _ _ _ _ ⟨rest, hh⟩
  | local_ =>
    cases Option.some.inj (hs.symm.trans ho)
    exact tag_unique_head_access _ _ _ none _ ⟨[], rfl⟩

@[rocq_alias simuliris.stacked_borrows.inv_accessors.memory_written_access1]
theorem memoryWritten_access1 (stks : Stacks) (l : Loc) (n : Nat) (t : PtrId) (calls : CallIdSet)
    (h : ∀ i : Nat, i < n → ∃ stk, stks[l +ₗ i]? = some stk ∧
      ∃ m, access1 stk .write (.tagged t) calls = some (m, stk)) :
    memoryWritten stks calls l (.tagged t) n = some stks := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨stk, hl, m, ha⟩ := h n (Nat.lt_succ_self n)
    rw [memoryWritten, forEach, hl]
    simp only [Option.bind_eq_bind, Option.bind_some, ha, Option.pure_def, Bool.false_eq_true, ↓reduceIte,
      GMap.insert_id hl]
    exact ih (fun i hi => h i (Nat.lt_succ_of_lt hi))

@[rocq_alias simuliris.stacked_borrows.inv_accessors.bor_state_own_access1_write]
theorem borStateOwn_access1_write (l : Loc) (t : PtrId) (tk : TagKind) (stk : Stack) (σ : State)
    (htk : tk = .local_ ∨ tk = .unq) (ho : BorStateOwn l t tk σ) (hs : σ.sst[l]? = some stk) :
    ∃ n, access1 stk .write (.tagged t) σ.scs = some (n, stk) := by
  cases tk with
  | pub => simp at htk
  | unq =>
    obtain ⟨st, he, pro, rest, hh⟩ := ho
    cases Option.some.inj (hs.symm.trans he)
    exact tag_unique_head_access _ _ _ _ _ ⟨rest, hh⟩
  | local_ =>
    cases Option.some.inj (hs.symm.trans ho)
    exact tag_unique_head_access _ _ _ none _ ⟨[], rfl⟩

end Lemmas
end Simuliris.StackedBorrows
