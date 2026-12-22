/-
Copyright (c) Iris developers and Simuliris developers
Released under the BSD 3-Clause license as described in LICENSE.
Port of simuliris/theories/tree_borrows/step_laws/steps_unique.v at 669e5f6.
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
import Simuliris.TreeBorrows.TreesEqual.DisabledTagRejectsReadPrecisely

/-! Paired copies and activation by protected or unprotected writes. -/

@[expose] public section

namespace Simuliris.TreeBorrows

open BorLang GMap Stdpp Iris Iris.BI Iris.Std BigSepM BigSepL BigSepL2

local stepindex Nat
local bi (IProp GF)

variable {GF : BundledGFunctors} [SBorGS GF]

local notation "simE" => simExpr (Λ := borLang)
local notation "simV" => sim (Λ := borLang)

section Lifting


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


@[rocq_alias simuliris.tree_borrows.step_laws.steps_unique.sim_copy]
theorem sim_copy (vₜ vₛ vrdₜ vrdₛ : Value) (sz : Nat) (lhl lrd : Loc) (t : Tag)
    (π : ThreadId) (tk : TagKind) (Φ : Expr → Expr → IProp GF) (hne : sz ≠ 0)
    (hreadt : readRange lrd.2 sz (listToHeaplet vₜ lhl.2) = some vrdₜ)
    (hreads : readRange lrd.2 sz (listToHeaplet vₛ lhl.2) = some vrdₛ) (hb : lhl.1 = lrd.1) :
    ⊢ t $$ᵏ tk -∗ lhl ↦s∗[tk]{t} vₛ -∗ lhl ↦t∗[tk]{t} vₜ -∗
      (∀ vrₛ vrₜ, lhl ↦s∗[tk]{t} vₛ -∗ lhl ↦t∗[tk]{t} vₜ -∗ t $$ᵏ tk -∗
        ⌜vrₛ = vrdₛ ∧ vrₜ = vrdₜ⌝ -∗ simE Φ π (.val vrₜ) (.val vrₛ)) -∗
      simE Φ π (.copy (.place lrd t sz)) (.copy (.place lrd t sz)) := by
  iintro Htk Hps Hpt Hsim
  iapply sim_lift_base_step_both (Λ := borLang)
  dsimp only [stateInterp, sborGS_simulirisGS]
  iintro %Pₜ %Pₛ %σₜ %σₛ %pool %K ⟨⟨HPt, HPs, Hbor⟩, %hsafe⟩
  imodintro
  obtain ⟨hpool, hsafe⟩ := hsafe
  ihave %hp := borInterp_get_pure $$ Hbor
  obtain ⟨htrees, hsnp, hsnc, hscs, hws, hwt, hd⟩ := hp
  rcases pool_safe_implies (hi := safe_implies_copy_place Pₛ σₛ lrd t sz) hsafe hpool with
    ⟨vrₛ, hrs, hcs, haa, _⟩ | ⟨_, _, hf⟩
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
  have hr : (readMem lrd sz σₜ.shp).isSome := by
    rw [← readMem_is_Some', ← hd, readMem_is_Some']
    exact Option.isSome_iff_exists.mpr ⟨_, hrs⟩
  obtain ⟨vrₜ, hrt⟩ := Option.isSome_iff_exists.mp hr
  isplitr
  · exact pure_intro ⟨_, _, _, copy_base_step' Pₜ σₜ lrd t sz vrₜ tsₜ hwt hct hrt hat⟩
  iintro %eₜ' %efsₜ %σₜ' %ht
  obtain ⟨rfl, ts₀, v₀, rfl, rfl, hr₀, hpos⟩ := head_copy_inv _ _ _ _ _ _ _ _ ht
  obtain ⟨_, hat₀, _⟩ := hpos.resolve_right (fun h => hne h.1)
  have hv := Option.some.inj (hr₀.symm.trans hrt)
  have he := Option.some.inj (hat₀.symm.trans hat)
  subst ts₀ v₀
  imodintro
  let σₛ' : State := ⟨σₛ.shp, tsₛ, σₛ.scs, σₛ.snp, σₛ.snc⟩
  have hs : BaseStep Pₛ (.copy (.place lrd t sz)) σₛ (.val vrₛ) σₛ' [] :=
    copy_base_step' Pₛ σₛ lrd t sz vrₛ tsₛ hws hcs hrs has
  iexists Expr.val vrₛ, ([] : List Expr), σₛ'
  isplitr
  · exact pure_intro hs
  iframe HPt HPs
  unfold borInterp
  icases Hbor with ⟨%Mc, %Mt, %Mₜ, %Mₛ, Hbor⟩
  have hlens := read_range_length _ _ _ _ _ hreads
  ihave %howns : ⌜∀ i : Nat, i < vrdₛ.length → σₛ.shp[lrd +ₗ i]? = vrdₛ[i]?⌝ $$ [Hbor Hps Htk]
  · icases bor_interp_readN_source_after_accesss false σₜ σₛ Mc Mt Mₜ Mₛ t lrd lhl tk sz vₛ vrdₛ
      hreads hb (by omega) hcs (by rw [hlens]; exact Option.isSome_iff_exists.mpr ⟨_, has⟩)
      $$ Hbor Hps Htk with ⟨%it, %tr, %ho⟩
    exact pure_intro (fun i hi => (ho.2.2 i hi).2)
  have hlent := read_range_length _ _ _ _ _ hreadt
  ihave %hownt : ⌜∀ i : Nat, i < vrdₜ.length → σₜ.shp[lrd +ₗ i]? = vrdₜ[i]?⌝ $$ [Hbor Hpt Htk]
  · icases bor_interp_readN_target_after_accesss false σₜ σₛ Mc Mt Mₜ Mₛ t lrd lhl tk sz vₜ vrdₜ
      hreadt hb (by omega) hct (by rw [hlent]; exact Option.isSome_iff_exists.mpr ⟨_, hat⟩)
      $$ Hbor Hpt Htk with ⟨%it, %tr, %ho⟩
    exact pure_intro (fun i hi => (ho.2.2 i hi).2)
  unfold borInterpInner borAuth
  icases Hbor with ⟨⟨Hc, Hta, Ht, Hs⟩, Htaint, Hpub, #Hrel, %hc, %htag, -, -⟩
  dsimp only [tagToken, arrayTagTarget, arrayTagSource, arrayTag]
  ihave %hkind := tkmap_lookup $$ Hta Htk
  ihave %hht := ghost_map_lookup $$ Ht Hpt
  ihave %hhs := ghost_map_lookup $$ Hs Hps
  isplitr [Hsim Hpt Hps Htk]
  · iexists Mc, Mt, Mₜ, Mₛ
    iframe Hc Hta Ht Hs
    isplitl [Htaint]
    · unfold tagTaintedInterp
      icases Htaint with ⟨%M, Hm, Hdis⟩
      iexists M
      iframe Hm
      iintro %tg' %l' %hl'
      icases Hdis $$ %tg' %l' %hl' with ⟨Htaint, %hd'⟩
      iframe Htaint
      ipureintro
      exact disabled_tag_tree_apply_access_irreversible _ (b := false) (k := .read)
        (r := (lrd.2, sz)) hd' hcs hws.treeUnq has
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
    · exact pure_intro (access_call_interp σₜ tsₜ _ .read lrd t sz _ _ hwt hat hc)
    isplit
    · ipureintro
      refine ⟨?_, htag.2⟩
      intro tg tk' htk
      obtain ⟨hvt, hvs, hloc, hctrlₜ, hctrlₛ, hag⟩ := htag.1 tg tk' htk
      refine ⟨hvt, hvs, hloc, ?_, ?_, hag⟩
      · intro l sc hl
        exact loc_controlled_read_preserved_everywhere l sc σₜ _ _ _ _ t tg tk' false
          hat rfl rfl hwt hct (hctrlₜ l sc hl)
      · intro l sc hl
        exact loc_controlled_read_preserved_everywhere l sc σₛ _ _ _ _ t tg tk' false
          has rfl rfl hws hcs (hctrlₛ l sc hl)
    isplit
    · exact pure_intro (base_step_wf hs hws)
    · exact pure_intro (base_step_wf ht hwt)
  isplitl [Hsim Hpt Hps Htk]
  rotate_left
  · iapply bigSepL2_nil.mpr
    itrivial
  iapply Hsim $$ %vrₛ %vrₜ Hps Hpt Htk
  ipureintro
  have hvₛ := read_range_list_to_heaplet_read_memory_strict lhl lrd sz _ _ σₛ.shp hreads hb howns
  have hvₜ := read_range_list_to_heaplet_read_memory_strict lhl lrd sz _ _ σₜ.shp hreadt hb hownt
  exact ⟨Option.some.inj (hrs.symm.trans hvₛ), Option.some.inj (hrt.symm.trans hvₜ)⟩

@[rocq_alias simuliris.tree_borrows.step_laws.steps_unique.sim_into_read_for_simulation]
theorem sim_into_read_for_simulation (vrₜ vrₛ vrdₜ vrdₛ : Value) (lrd : Loc) (t : Tag) :
    let _sz := vrdₜ.length;
    ⊢ valueRel vrdₜ vrdₛ -∗ ⌜vrₛ = vrdₛ ∧ vrₜ = vrdₜ⌝ -∗ willReadInSimulation vrdₛ vrₜ lrd t := by
  intro sz
  iintro Hv %he
  ihave %hlen := valueRel_length $$ Hv
  obtain ⟨rfl, rfl⟩ := he
  unfold willReadInSimulation
  iexact Hv

@[rocq_alias simuliris.tree_borrows.step_laws.steps_unique.sim_read_result_value_rel]
theorem sim_read_result_value_rel (vrₜ vrₛ vrdₜ vrdₛ : Value) :
    let _sz := vrdₜ.length;
    ⊢ valueRel vrdₜ vrdₛ -∗ ⌜vrₛ = vrdₛ ∧ vrₜ = vrdₜ⌝ -∗ valueRel vrₜ vrₛ := by
  intro sz
  iintro Hv %he
  ihave %hlen := valueRel_length $$ Hv
  obtain ⟨rfl, rfl⟩ := he
  iexact Hv

section Activate

variable {l : Loc} {t : Tag} {tkk : TkActivationKind}
  {σ σₜ σₛ : State} {ts tsₜ tsₛ : Trees} {Mt : TagMap} {Mₜ Mₛ H : TaggedHeap}
  {Mc : CallMap} {vₜ vₛ vₜ' vₛ' v v' : Value} {sz : Nat}

private theorem empty_heap_absent {b : Block} (hu : DomUniquePerTag H) (hh : H[(t, b)]? = some ∅)
    (x : Loc) : heapletLookup H (t, x) = none := by
  dsimp only [heapletLookup]
  cases he : H[(t, x.1)]? with
  | none => rfl
  | some m =>
    have hb := hu t x.1 b (mem_dom.mpr (Option.isSome_iff_exists.mpr ⟨_, he⟩))
      (mem_dom.mpr (Option.isSome_iff_exists.mpr ⟨_, hh⟩))
    rw [hb, hh] at he
    cases he
    simp

private theorem activate_empty_calls (t : Tag) (hc : CallSetInterp (TagIsUnq Mt Mₜ) Mc σₜ) :
    CallSetInterp (TagIsUnq (Mt.insert t (.unq .act, ())) Mₜ) Mc σₜ := by
  refine callSetInterp_mono _ _ _ _ ?_ hc
  rintro _ _ _ it _ _ _ _ ⟨k, hk, hh⟩
  by_cases he : it.itag = t
  · exact ⟨.act, lookup_insert_some.mpr (.inl ⟨he, rfl⟩), hh⟩
  · exact ⟨k, lookup_insert_some.mpr (.inr ⟨he, hk⟩), hh⟩

private theorem activate_empty_tags {b : Block} (ht : Mt[t]? = some (.unq tkk, ()))
    (hₜ : Mₜ[(t, b)]? = some ∅) (hₛ : Mₛ[(t, b)]? = some ∅)
    (htag : TagInterp Mt Mₜ Mₛ σₜ σₛ) :
    TagInterp (Mt.insert t (.unq .act, ())) Mₜ Mₛ σₜ σₛ := by
  obtain ⟨htag, htd, hsd, hut, hus⟩ := htag
  refine ⟨?_, fun tg b h => lookup_insert_isSome'.mpr (.inr (htd tg b h)),
    fun tg b h => lookup_insert_isSome'.mpr (.inr (hsd tg b h)), hut, hus⟩
  intro tg tk h
  rcases lookup_insert_some.mp h with ⟨rfl, he⟩ | ⟨_, hold⟩
  · cases he
    obtain ⟨hvt, hvs, _, _, _, hag⟩ := htag _ _ ht
    refine ⟨hvt, hvs, (fun h => by cases h), ?_, ?_, hag⟩
    · intro x sc hh
      rw [empty_heap_absent hut hₜ] at hh
      contradiction
    · intro x sc hh
      rw [empty_heap_absent hus hₛ] at hh
      contradiction
  · exact htag _ _ hold

private theorem activate_pre (l : Loc) (tkk : TkActivationKind)
    (hw : StateWf σ) (hc : TreesContain t σ.strs l.1)
    (ha : applyWithinTrees (memoryAccess .write σ.scs t (l.2, sz)) l.1 σ.strs = some ts)
    (i : Nat) (hi : i < sz) : BorStatePre (l +ₗ i) t (.unq tkk) σ := by
  rw [bor_state_pre_unq_or _ _ _ _ (by cases tkk <;> simp)]
  obtain ⟨it, hl⟩ := trees_contain_trees_lookup_1 _ _ _ hw.treeUnq hc
  refine ⟨it, hl, ?_⟩
  obtain ⟨it', _, _, _, he⟩ := apply_trees_access_lookup_general false (l.2 + i) _ _ .write
    _ _ _ _ _ _ _ ha hw.treeUnq (by dsimp [Loc']; omega) hl
  rw [trees_rel_dec_refl] at he
  dsimp only [maybeNonChildrenOnly, Bool.false_eq_true, ↓reduceIte, applyAccessPerm] at he
  obtain ⟨p, hp, _⟩ := option_bind_inv _ _ _ he
  intro _ hd
  change (itemLookup it (l.2 + i)).perm = .disabled at hd
  rw [hd] at hp
  contradiction

private abbrev activatedState (σ : State) (ts : Trees) (l : Loc) (v : Value) : State :=
  ⟨writeMem l v σ.shp, ts, σ.scs, σ.snp, σ.snc⟩

private theorem activate_outside_private {x : Loc} (htag : TagInterp Mt Mₜ Mₛ σₜ σₛ)
    (ht : Mₜ[(t, l.1)]? = some (listToHeaplet v l.2)) (hlen : v.length = v'.length)
    (hout : ∀ i : Nat, i < v'.length → x ≠ l +ₗ i) {tg : Tag} (hp : PrivLoc Mt Mₜ Mc tg x) :
    PrivLoc (Mt.insert t (.unq .act, ())) (Mₜ.insert (t, l.1) (listToHeaplet v' l.2)) Mc tg x := by
  obtain ⟨tk, hk, hh, hcase⟩ := hp
  have hne : tg ≠ t := by
    rintro rfl
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp hh
    dsimp only [heapletLookup] at ha
    obtain ⟨m, hm, ha⟩ := Option.bind_eq_some_iff.mp ha
    have hb := htag.2.2.2.1 _ _ _ (mem_dom.mpr (Option.isSome_iff_exists.mpr ⟨_, ht⟩))
      (mem_dom.mpr (Option.isSome_iff_exists.mpr ⟨_, hm⟩))
    rw [← hb, ht] at hm
    cases hm
    have hbound := list_to_heaplet_lookup_Some _ _ _ _ ha
    rw [hlen] at hbound
    refine hout (x.2 - l.2).toNat (by dsimp [Loc'] at *; omega) ?_
    refine Prod.ext ?_ ?_
    · exact hb.symm
    · dsimp [shiftLoc, Loc'] at *; omega
  refine ⟨tk, lookup_insert_some.mpr (.inr ⟨hne, hk⟩), ?_, hcase⟩
  dsimp only [heapletLookup]
  rw [lookup_insert_ne (fun he => hne (Prod.mk.inj he).1)]
  exact hh

private theorem activate_rel (b : Bool) (c : CallId) (M : CallSet)
    (he : TreesEqual σₛ.scs .forwards tsₛ tsₜ) (htag : TagInterp Mt Mₜ Mₛ σₜ σₛ)
    (ht : Mₜ[(t, l.1)]? = some (listToHeaplet vₜ l.2))
    (hlen : vₜ.length = sz) (hlt : vₜ'.length = vₛ'.length) (hls : vₛ'.length = sz)
    (hdt : ∀ i : Nat, i < vₜ'.length → l +ₗ i ∈ dom σₜ.shp)
    (hds : ∀ i : Nat, i < vₛ'.length → l +ₗ i ∈ dom σₛ.shp) :
    ⊢ stateRel (GF := GF) scRel Mt Mₜ Mc σₜ σₛ -∗
      (if b then valueRel vₜ' vₛ' else iprop(⌜Mc[c]? = some M ∧
        ∀ i : Nat, i < sz → ∃ ae, CallSetIn M t (l +ₗ i) (.ensuringAccess ae)⌝)) -∗
      stateRel scRel (Mt.insert t (.unq .act, ())) (Mₜ.insert (t, l.1) (listToHeaplet vₜ' l.2)) Mc
        (activatedState σₜ tsₜ l vₜ') (activatedState σₛ tsₛ l vₛ') := by
  unfold stateRel
  iintro ⟨%hd, -, %hp, %hn, %hcs, Hloc⟩ Hval
  isplit
  · ipureintro
    dsimp only [activatedState]
    rw [writeMem_dom_sane _ _ _ hds, writeMem_dom_sane _ _ _ hdt, hd]
  isplit
  · exact pure_intro he
  isplit
  · exact pure_intro hp
  isplit
  · exact pure_intro hn
  isplit
  · exact pure_intro hcs
  iintro %x %hx
  obtain ⟨hwrite, hout⟩ := writeMem_lookup l vₛ' σₛ.shp
  rcases writeMem_lookup_case l vₜ' σₜ.shp x with ⟨i, hi, rfl, hwi⟩ | ⟨hne, hwi⟩
  · cases b with
    | true =>
      ileft
      unfold pubLoc
      rw [ite_eq_left (rfl : true = true)]
      dsimp only [activatedState]
      iintro %sc %hsc
      rw [hwi] at hsc
      iexists vₛ' !!! i
      isplit
      · ipureintro
        have hi' := hlt ▸ hi
        rw [hwrite i hi']
        exact list_lookup_lookup_total _ _ (by rw [List.getElem?_eq_getElem hi']; rfl)
      · rw [← list_lookup_total_correct _ _ _ hsc]
        iapply valueRel_lookup_total _ _ i (Int.ofNat_lt.mpr hi) $$ Hval
    | false =>
      iright
      rw [ite_eq_right Bool.false_ne_true]
      icases Hval with %hv
      ipureintro
      obtain ⟨hm, hcall⟩ := hv
      obtain ⟨ae, ha⟩ := hcall i (by omega)
      refine ⟨t, .unq .act, Std.ExtTreeMap.getElem?_insert_self .., ?_,
        .inr ⟨c, ae, rfl, M, hm, ha⟩⟩
      dsimp only [heapletLookup, shiftLoc]
      rw [Std.ExtTreeMap.getElem?_insert_self, Option.bind_some, list_to_heaplet_nth,
        List.getElem?_eq_getElem hi]
      rfl
  · dsimp only [activatedState] at hx
    rw [hwi] at hx
    icases Hloc $$ %x %hx with ⟨Hpl|%hp⟩
    · ileft
      dsimp only [pubLoc, activatedState]
      rw [hwi, hout x (fun i hi => hne i (by omega))]
      iexact Hpl
    iright
    ipureintro
    obtain ⟨tg, hp⟩ := hp
    exact ⟨tg, activate_outside_private (l := l) htag ht (by omega) hne hp⟩

private theorem activate_calls (hw : StateWf σ) (hc : CallSetInterp (TagIsUnq Mt H) Mc σ)
    (hh : H[(t, l.1)]? = some (listToHeaplet v l.2)) (hlen : v.length = v'.length)
    (ha : applyWithinTrees (memoryAccess .write σ.scs t (l.2, v'.length)) l.1 σ.strs = some ts) :
    CallSetInterp (TagIsUnq (Mt.insert t (.unq .act, ())) (H.insert (t, l.1) (listToHeaplet v' l.2)))
      Mc (activatedState σ ts l v') := by
  refine ⟨?_, hc.2⟩
  intro c M hm
  obtain ⟨hin, hp⟩ := hc.1 _ _ hm
  refine ⟨hin, ?_⟩
  intro tg L hl
  obtain ⟨hv, hp⟩ := hp _ _ hl
  refine ⟨hv, ?_⟩
  intro x ps hx
  refine tag_protected_preserved_by_access _ _ _ _ _ _ _ .write _ _ _ false _ _
    hw.treeUnq ha hin (tag_protected_for_mono _ _ _ _ _ _ _ ?_ (hp x ps hx))
  rintro y it _ _ _ ⟨k, hk, hh'⟩
  by_cases he : it.itag = t
  · refine ⟨.act, lookup_insert_some.mpr (.inl ⟨he, rfl⟩), ?_⟩
    dsimp only [heapletLookup] at hh' ⊢
    rw [he] at hh' ⊢
    by_cases hb : y.1 = l.1
    · rw [hb, Std.ExtTreeMap.getElem?_insert_self, Option.bind_some, ← mem_dom,
        list_to_heaplet_dom_1 _ _ _ hlen.symm, mem_dom]
      rw [hb, hh] at hh'
      exact hh'
    · rw [lookup_insert_ne (fun h => hb (Prod.mk.inj h).2)]
      exact hh'
  · refine ⟨k, lookup_insert_some.mpr (.inr ⟨he, hk⟩), ?_⟩
    dsimp only [heapletLookup]
    rw [lookup_insert_ne (fun h => he (Prod.mk.inj h).1)]
    exact hh'

private theorem activate_dom (hsub : ∀ (tg : Tag) (b : Block), H[(tg, b)]?.isSome → Mt[tg]?.isSome)
    (hu : DomUniquePerTag H) {b : Block} {m : Heaplet} (hh : H[(t, b)]? = some m) (m' : Heaplet) :
    (∀ (tg : Tag) (blk : Block), (H.insert (t, b) m')[(tg, blk)]?.isSome →
      (Mt.insert t (.unq .act, ()))[tg]?.isSome) ∧ DomUniquePerTag (H.insert (t, b) m') := by
  constructor
  · intro tg blk h
    rcases lookup_insert_isSome.mp h with he | ⟨hne, hold⟩
    · exact lookup_insert_isSome'.mpr (.inl (Prod.mk.inj he).1)
    rw [lookup_insert_ne]
    · exact hsub tg blk hold
    rintro rfl
    exact hne (Prod.ext rfl (hu _ _ _ (mem_dom.mpr hold)
      (mem_dom.mpr (Option.isSome_iff_exists.mpr ⟨_, hh⟩))))
  · have he : dom (H.insert (t, b) m') = dom H := by
      apply Std.ExtTreeSet.ext_mem
      intro k
      rw [mem_dom, lookup_insert_isSome', mem_dom]
      exact ⟨fun h => h.elim (fun he => he.symm ▸ Option.isSome_iff_exists.mpr ⟨_, hh⟩) id, Or.inr⟩
    unfold DomUniquePerTag
    rw [he]
    exact hu

private theorem activate_same (hw : StateWf σ) (hc : TreesContain t σ.strs l.1)
    (ha : applyWithinTrees (memoryAccess .write σ.scs t (l.2, v'.length)) l.1 σ.strs = some ts)
    (hu : DomUniquePerTag H) (hh : H[(t, l.1)]? = some (listToHeaplet v l.2))
    (hlen : v.length = v'.length)
    (hctrl : ∀ x sc, heapletLookup H (t, x) = some sc → LocControlled x t (.unq tkk) sc σ)
    (x : Loc) (sc : Scalar)
    (hx : heapletLookup (H.insert (t, l.1) (listToHeaplet v' l.2)) (t, x) = some sc) :
    LocControlled x t (.unq .act) sc (activatedState σ ts l v') := by
  dsimp only [heapletLookup] at hx
  obtain ⟨m, hm, hx⟩ := Option.bind_eq_some_iff.mp hx
  rcases lookup_insert_some.mp hm with ⟨he, rfl⟩ | ⟨hne, hold⟩
  · have hb := (Prod.mk.inj he).2
    have ho : ∃ old, heapletLookup H (t, x) = some old := by
      dsimp only [heapletLookup]
      rw [hb, hh, Option.bind_some]
      cases he : (listToHeaplet v l.2)[x.2]? with
      | some z => exact ⟨z, rfl⟩
      | none =>
        have hbound := list_to_heaplet_lookup_Some _ _ _ _ hx
        rw [← hlen] at hbound
        exact (list_to_heaplet_lookup_None _ _ _ he hbound).elim
    obtain ⟨old, ho⟩ := ho
    exact loc_controlled_write_becomes_active x sc σ _ _ _ _ _ v' old tkk
      ha rfl rfl hw hb rfl hc hx (hctrl _ _ ho)
  · have hb := hu _ _ _ (mem_dom.mpr (Option.isSome_iff_exists.mpr ⟨_, hold⟩))
      (mem_dom.mpr (Option.isSome_iff_exists.mpr ⟨_, hh⟩))
    exact False.elim (hne (Prod.ext rfl hb))

private theorem activate_other {tg : Tag} {tk : TagKind} (hw : StateWf σ)
    (hc : TreesContain t σ.strs l.1)
    (ha : applyWithinTrees (memoryAccess .write σ.scs t (l.2, v'.length)) l.1 σ.strs = some ts)
    (hne : tg ≠ t)
    (hctrl : ∀ x sc, heapletLookup H (tg, x) = some sc → LocControlled x tg tk sc σ)
    (x : Loc) (sc : Scalar)
    (hx : heapletLookup (H.insert (t, l.1) (listToHeaplet v' l.2)) (tg, x) = some sc) :
    LocControlled x tg tk sc (activatedState σ ts l v') := by
  rw [heaplet_lookup_raw_insert_ne (t, l) (tg, x) _ _ _ (fun h => hne (Prod.mk.inj h).1.symm) rfl] at hx
  have h := hctrl _ _ hx
  by_cases hin : x.1 = l.1 ∧ l.2 ≤ x.2 ∧ x.2 < l.2 + v'.length
  · obtain ⟨a, hsc⟩ : ∃ a, (listToHeaplet v' l.2)[x.2]? = some a := by
      cases he : (listToHeaplet v' l.2)[x.2]? with
      | some a => exact ⟨a, rfl⟩
      | none => exact (list_to_heaplet_lookup_None _ _ _ he hin.2).elim
    intro hp
    exact loc_controlled_write_invalidates_others x sc σ (activatedState σ ts l v') _ _ _ t tg tk _
      ha rfl hw hin.1 hin.2 hne.symm hc h hp
  · exact loc_controlled_access_outside x tk sc σ.scs σ _ .write _ _ _ t tg false ha
      (writeMem_lookup_outside _ _ _ _ hin).symm rfl hw hin h

private theorem activate_tags (hwt : StateWf σₜ) (hws : StateWf σₛ)
    (hct : TreesContain t σₜ.strs l.1) (hcs : TreesContain t σₛ.strs l.1)
    (hat : applyWithinTrees (memoryAccess .write σₜ.scs t (l.2, vₜ'.length)) l.1 σₜ.strs = some tsₜ)
    (has : applyWithinTrees (memoryAccess .write σₛ.scs t (l.2, vₛ'.length)) l.1 σₛ.strs = some tsₛ)
    (htag : TagInterp Mt Mₜ Mₛ σₜ σₛ) (htk : Mt[t]? = some (.unq tkk, ()))
    (ht : Mₜ[(t, l.1)]? = some (listToHeaplet vₜ l.2))
    (hs : Mₛ[(t, l.1)]? = some (listToHeaplet vₛ l.2))
    (hlt : vₜ.length = vₜ'.length) (hls : vₛ.length = vₛ'.length) (hlen : vₜ'.length = vₛ'.length)
    (hne₀ : vₛ'.length ≠ 0) :
    TagInterp (Mt.insert t (.unq .act, ())) (Mₜ.insert (t, l.1) (listToHeaplet vₜ' l.2))
      (Mₛ.insert (t, l.1) (listToHeaplet vₛ' l.2)) (activatedState σₜ tsₜ l vₜ') (activatedState σₛ tsₛ l vₛ') := by
  obtain ⟨htag, htd, hsd, hut, hus⟩ := htag
  obtain ⟨htd', hut'⟩ := activate_dom htd hut ht (listToHeaplet vₜ' l.2)
  obtain ⟨hsd', hus'⟩ := activate_dom hsd hus hs (listToHeaplet vₛ' l.2)
  refine ⟨?_, htd', hsd', hut', hus'⟩
  intro tg tk hk
  rcases lookup_insert_some.mp hk with ⟨rfl, he⟩ | ⟨hne, hold⟩
  · cases he
    obtain ⟨hvt, hvs, _, ht', hs', hag⟩ := htag _ _ htk
    refine ⟨hvt, hvs, (fun h => by cases h), ?_, ?_,
      dom_agree_on_tag_update_same _ _ _ _ _ _ hag (list_to_heaplet_dom_1 _ _ _ hlen)⟩
    · exact activate_same hwt hct hat hut ht hlt ht'
    · exact activate_same hws hcs has hus hs hls hs'
  obtain ⟨hvt, hvs, hloc, ht', hs', hag⟩ := htag _ _ hold
  refine ⟨hvt, hvs, ?_, activate_other hwt hct hat hne ht', activate_other hws hcs has hne hs',
    dom_agree_on_tag_upd_ne _ _ _ _ _ _ _ hne.symm hag⟩
  intro hlocal
  obtain ⟨hl₁, hl₂⟩ := hloc hlocal
  constructor <;> intro b m hm <;> rcases lookup_insert_some.mp hm with ⟨_, rfl⟩ | ⟨_, h⟩
  · rw [Ne, list_to_heaplet_empty_length, hlen]
    exact hne₀
  · exact hl₁ _ _ h
  · rw [Ne, list_to_heaplet_empty_length]
    exact hne₀
  · exact hl₂ _ _ h

end Activate

@[rocq_alias simuliris.tree_borrows.step_laws.steps_unique.sim_write_activate_general]
theorem sim_write_activate_general (b : Bool) (c : CallId) (M : CallSet)
    (π : ThreadId) (l : Loc) (t : Tag) (sz : Nat) (tkk : TkActivationKind)
    (vₜ vₛ vₜ' vₛ' : Value) (Φ : Expr → Expr → IProp GF)
    (hlₜ : vₜ.length = sz) (hlₛ : vₛ.length = sz) :
    ⊢ t $$ᵏ (.unq tkk) -∗ l ↦t∗[.unq tkk]{t} vₜ -∗ l ↦s∗[.unq tkk]{t} vₛ -∗
      (if b then valueRel vₜ' vₛ' else iprop(⌜vₜ'.length = vₛ'.length⌝ ∗ c @@ M ∗
        ⌜∀ i : Nat, i < sz → ∃ ae, CallSetIn M t (l +ₗ i) (.ensuringAccess ae)⌝)) -∗
      (t $$ᵏ (.unq .act) -∗ l ↦t∗[.unq .act]{t} vₜ' -∗ l ↦s∗[.unq .act]{t} vₛ' -∗
        (if b then iprop(True) else c @@ M) -∗ simE Φ π (.val [.poison]) (.val [.poison])) -∗
      simE Φ π (.write (.place l t sz) (.val vₜ')) (.write (.place l t sz) (.val vₛ')) := by
  iintro Htk Hpt Hps Hval Hsim
  iapply sim_lift_base_step_both (Λ := borLang)
  dsimp only [stateInterp, sborGS_simulirisGS]
  iintro %Pₜ %Pₛ %σₜ %σₛ %pool %K ⟨⟨HPt, HPs, Hbor⟩, %hsafe⟩
  unfold borInterp
  icases Hbor with ⟨%Mc, %Mt, %Mₜ, %Mₛ, Hbor⟩
  ihave %hct₀ := bor_interp_readN_target $$ Hbor Hpt Htk
  ihave %hcs₀ := bor_interp_readN_source $$ Hbor Hps Htk
  imodintro
  obtain ⟨hpool, hsafe⟩ := hsafe
  obtain ⟨hds, hcase, hls⟩ :=
    pool_safe_implies (hi := safe_implies_write Pₛ σₛ l t sz vₛ') hsafe hpool
  ihave %hlen : ⌜vₜ'.length = vₛ'.length⌝ $$ [Hval]
  · cases b
    · rw [ite_eq_right Bool.false_ne_true]
      icases Hval with ⟨%h, -, -⟩
      exact pure_intro h
    · rw [ite_eq_left (rfl : true = true)]
      iapply valueRel_length $$ Hval
  ihave %hp := borInterp_get_pure scRel σₜ σₛ $$ [Hbor]
  · unfold borInterp
    iexists Mc, Mt, Mₜ, Mₛ
    iexact Hbor
  obtain ⟨he, hsnp, hsnc, hscs, hws, hwt, hd⟩ := hp
  by_cases hz : sz = 0
  · cases hz
    have hz₁ := List.length_eq_zero_iff.mp hlₜ
    have hz₂ := List.length_eq_zero_iff.mp hlₛ
    have hz₃ := List.length_eq_zero_iff.mp hls
    have hz₄ := List.length_eq_zero_iff.mp (hlen.trans hls)
    subst vₜ vₛ vₛ' vₜ'
    obtain ⟨blk, off⟩ := l
    isplitr
    · ipureintro
      exact ⟨Expr.val [.poison], σₜ, [], BaseStep.headImpure σₜ _ _ _ _ _ _ _ _ _ (.write _ _ _ _ _ rfl (by simp))
        (.zeroWrite _ _ _ _ rfl)⟩
    iintro %e' %efs %σ' %ht
    obtain ⟨ts, rfl, rfl, rfl, _, _, h⟩ := head_write_inv _ _ _ _ _ _ _ _ _ ht
    rcases h with ⟨_, _, hne⟩ | ⟨_, rfl⟩
    · contradiction
    unfold borInterpInner borAuth
    icases Hbor with ⟨⟨Hc, Hta, Ht, Hs⟩, Htaint, Hpub, #Hrel, %hc, %htag, -, -⟩
    dsimp only [tagToken, arrayTagTarget, arrayTagSource, arrayTag, tkToFrac]
    ihave %hht := ghost_map_lookup $$ Ht Hpt
    ihave %hhs := ghost_map_lookup $$ Hs Hps
    ihave %htk := tkmap_lookup $$ Hta Htk
    change Mₜ[(t, blk)]? = some ∅ at hht
    change Mₛ[(t, blk)]? = some ∅ at hhs
    imod tkmap_update_strong (.unq .act) () (by intro h; cases h) $$ Hta Htk with ⟨Hta, Htk⟩
    imodintro
    iexists Expr.val [.poison], ([] : List Expr), σₛ
    isplitr
    · exact pure_intro (BaseStep.headImpure σₛ _ _ _ _ _ _ _ _ _ (.write _ _ _ _ _ rfl (by simp))
        (.zeroWrite _ _ _ _ rfl))
    iframe HPt HPs
    isplitr [Hsim Hps Hpt Htk Hval]
    rotate_left
    · isplitl [Hsim Hps Hpt Htk Hval]
      · iapply Hsim $$ Htk Hpt Hps
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte]
          icases Hval with ⟨-, Hcall, -⟩
          iexact Hcall
        · simp only [↓reduceIte]
          itrivial
      · iapply bigSepL2_nil.mpr
        itrivial
    iexists Mc, Mt.insert t (.unq .act, ()), Mₜ, Mₛ
    iframe Hc Hta Ht Hs Htaint
    isplitl [Hpub]
    · iapply pubCidInterp_preserve_sub $$ Hpub
      · exact fun _ h => h
      · exact fun _ h => h
      · rfl
      · rfl
    isplit
    · unfold stateRel
      icases Hrel with ⟨-, -, -, -, -, Hloc⟩
      isplit
      · exact pure_intro hd
      isplit
      · exact pure_intro he
      isplit
      · exact pure_intro hsnp
      isplit
      · exact pure_intro hsnc
      isplit
      · exact pure_intro hscs
      iintro %x %hx
      icases Hloc $$ %x %hx with ⟨Hpl|%hp⟩
      · ileft
        dsimp only [pubLoc, writeMem]
        iexact Hpl
      iright
      ipureintro
      obtain ⟨tg, tk, hk, hh, hcase⟩ := hp
      refine ⟨tg, tk, ?_, hh, hcase⟩
      rw [lookup_insert_ne]
      · exact hk
      rintro rfl
      rw [empty_heap_absent htag.2.2.2.1 hht] at hh
      contradiction
    isplit
    · exact pure_intro (activate_empty_calls t hc)
    isplit
    · exact pure_intro (activate_empty_tags htk hht hhs htag)
    isplit
    · exact pure_intro hws
    · exact pure_intro hwt
  obtain ⟨hcs, has₀⟩ := hcase.resolve_right hz
  obtain ⟨tsₛ, has⟩ := Option.isSome_iff_exists.mp has₀
  obtain ⟨tsₜ, hat⟩ := Option.isSome_iff_exists.mp
    (trees_equal_allows_more_access _ _ _ _ _ _ _ _ he hws.treeUnq hwt.treeUnq
      (by rw [hscs]; exact hwt.treeNotDisabled) hwt.treeMoreInit hcs (fun _ => rfl) has₀)
  have hct := (trees_equal_same_tags _ _ _ _ _ _ he).mp hcs
  have he' := trees_equal_preserved_by_access _ hws.treeUnq hwt.treeUnq
    hws.treeMoreActive hwt.treeMoreActive hws.treeNoActiveCousins
    (by rw [hscs]; exact hwt.treeNoActiveCousins) he hcs has hat
  rw [hscs] at hat
  have hown : ∀ i : Nat, i < vₛ.length →
      BorStateOwn (l +ₗ i) t (.unq tkk) σₛ ∧ BorStateOwn (l +ₗ i) t (.unq tkk) σₜ := by
    intro i hi
    exact ⟨(hcs₀ i hi (activate_pre l tkk hws hcs has i (by omega))).1,
      (hct₀ i (by omega) (activate_pre l tkk hwt hct hat i (by omega))).1⟩
  isplitr
  · ipureintro
    refine ⟨_, _, _, write_base_step' Pₜ σₜ l t sz vₜ' tsₜ (by omega) ?_ hct ?_⟩
    · intro i hi
      rw [← hd]
      exact hds _ (by omega)
    · rw [← hls]
      exact hat
  iintro %e' %efs %σ' %ht
  obtain ⟨ts, rfl, rfl, rfl, _, hdt, hcase'⟩ := head_write_inv _ _ _ _ _ _ _ _ _ ht
  obtain ⟨_, hat', _⟩ := hcase'.resolve_right (fun h => hz h.1)
  rw [← hls] at hat'
  have heq := Option.some.inj (hat'.symm.trans hat)
  subst ts
  unfold borInterpInner borAuth
  icases Hbor with ⟨⟨Hc, Hta, Ht, Hs⟩, Htaint, Hpub, #Hrel, %hc, %htag, -, -⟩
  dsimp only [tagToken, arrayTagTarget, arrayTagSource, tkToFrac]
  ihave %hht : ⌜Mₜ[(t, l.1)]? = some (listToHeaplet vₜ l.2)⌝ $$ [Ht Hpt]
  · unfold arrayTag
    ihave %h := ghost_map_lookup $$ Ht Hpt
    exact pure_intro h
  ihave %hhs : ⌜Mₛ[(t, l.1)]? = some (listToHeaplet vₛ l.2)⌝ $$ [Hs Hps]
  · unfold arrayTag
    ihave %h := ghost_map_lookup $$ Hs Hps
    exact pure_intro h
  have hlt : vₜ.length = vₜ'.length := by omega
  have hls' : vₛ.length = vₛ'.length := by omega
  imod ghost_map_array_tag_update _ _ _ vₜ' t l hlt $$ Ht Hpt with ⟨Hpt, Ht⟩
  imod ghost_map_array_tag_update _ _ _ vₛ' t l hls' $$ Hs Hps with ⟨Hps, Hs⟩
  ihave %htk := tkmap_lookup $$ Hta Htk
  imod tkmap_update_strong (.unq .act) () (by intro h; cases h) $$ Hta Htk with ⟨Hta, Htk⟩
  ihave #Hv : □ (if b then valueRel vₜ' vₛ' else iprop(⌜Mc[c]? = some M ∧
      ∀ i : Nat, i < sz → ∃ ae, CallSetIn M t (l +ₗ i) (.ensuringAccess ae)⌝)) $$ [Hval Hc]
  · cases b
    · simp only [Bool.false_eq_true, ↓reduceIte]
      icases Hval with ⟨-, Hcall, %hcall⟩
      dsimp only [callSetToken, callSetIs]
      ihave %hm := ghost_map_lookup $$ Hc Hcall
      imodintro
      exact pure_intro ⟨hm, hcall⟩
    · simp only [↓reduceIte]
      icases Hval with #Hv
      imodintro
      iexact Hv
  ihave Hcs : (if b then iprop(True) else c @@ M) $$ [Hval]
  · cases b
    · simp only [Bool.false_eq_true, ↓reduceIte]
      icases Hval with ⟨-, Hcall, -⟩
      iexact Hcall
    · simp only [↓reduceIte]
      itrivial
  imodintro
  let σₛ' := activatedState σₛ tsₛ l vₛ'
  have hs : BaseStep Pₛ (.write (.place l t sz) (.val vₛ')) σₛ (.val [.poison]) σₛ' [] := by
    refine write_base_step' _ _ _ _ _ _ _ hls ?_ hcs ?_
    · intro i hi
      rw [hd]
      exact hdt _ (by omega)
    · rw [← hls]
      exact has
  iexists Expr.val [.poison], ([] : List Expr), σₛ'
  isplitr
  · exact pure_intro hs
  iframe HPt HPs
  isplitr [Hsim Hpt Hps Htk Hcs]
  rotate_left
  · isplitl [Hsim Hpt Hps Htk Hcs]
    · iapply Hsim $$ Htk Hpt Hps Hcs
    · iapply bigSepL2_nil.mpr
      itrivial
  rw [arrayTagMap, arrayTagMap, singleton_union, singleton_union]
  iexists Mc, Mt.insert t (.unq .act, ()),
    Mₜ.insert (t, l.1) (listToHeaplet vₜ' l.2), Mₛ.insert (t, l.1) (listToHeaplet vₛ' l.2)
  iframe Hc Hta Ht Hs
  isplitl [Htaint]
  · unfold tagTaintedInterp
    icases Htaint with ⟨%M', Hm, Hdis⟩
    iexists M'
    iframe Hm
    iintro %tg %x %hx
    icases Hdis $$ %tg %x %hx with ⟨Htaint, %hdis⟩
    iframe Htaint
    ipureintro
    exact disabled_tag_tree_apply_access_irreversible _ (b := false) (k := .write)
      (r := (l.2, vₛ'.length)) hdis hcs hws.treeUnq has
  isplitl [Hpub]
  · iapply pubCidInterp_preserve_sub $$ Hpub
    · exact fun _ h => h
    · exact fun _ h => h
    · rfl
    · rfl
  isplit
  · iapply activate_rel (l := l) b c M he' htag hht hlₜ hlen hls hdt hds $$ Hrel Hv
  rw [← hlen] at hat
  isplit
  · exact pure_intro (activate_calls (l := l) hwt hc hht hlt hat)
  isplit
  · exact pure_intro (activate_tags (l := l) hwt hws hct hcs hat has htag htk hht hhs hlt hls'
      hlen (hls ▸ hz))
  isplit
  · exact pure_intro (base_step_wf hs hws)
  · exact pure_intro (base_step_wf ht hwt)

@[rocq_alias simuliris.tree_borrows.step_laws.steps_unique.sim_write_activate_unprotected]
theorem sim_write_activate_unprotected (π : ThreadId) (l : Loc) (t : Tag) (sz : Nat)
    (tkk : TkActivationKind) (vₜ vₛ vₜ' vₛ' : Value) (Φ : Expr → Expr → IProp GF)
    (hlₜ : vₜ.length = sz) (hlₛ : vₛ.length = sz) :
    ⊢ t $$ᵏ (.unq tkk) -∗ l ↦t∗[.unq tkk]{t} vₜ -∗ l ↦s∗[.unq tkk]{t} vₛ -∗
      valueRel vₜ' vₛ' -∗
      (t $$ᵏ (.unq .act) -∗ l ↦t∗[.unq .act]{t} vₜ' -∗ l ↦s∗[.unq .act]{t} vₛ' -∗
        simE Φ π (.val [.poison]) (.val [.poison])) -∗
      simE Φ π (.write (.place l t sz) (.val vₜ')) (.write (.place l t sz) (.val vₛ')) := by
  iintro Htk Hpt Hps Hv Hsim
  iapply sim_write_activate_general true 0 ∅ π l t sz tkk vₜ vₛ vₜ' vₛ' Φ hlₜ hlₛ $$ Htk Hpt Hps [Hv]
  · simp only [↓reduceIte]
    iexact Hv
  simp only [↓reduceIte]
  iintro Htk Hpt Hps -
  iapply Hsim $$ Htk Hpt Hps

@[rocq_alias simuliris.tree_borrows.step_laws.steps_unique.sim_write_activate_protected]
theorem sim_write_activate_protected (π : ThreadId) (l : Loc) (t : Tag) (sz : Nat)
    (tkk : TkActivationKind) (vₜ vₛ vₜ' vₛ' : Value) (Φ : Expr → Expr → IProp GF)
    (c : CallId) (M : CallSet) (hlₜ : vₜ.length = sz) (hlₛ : vₛ.length = sz)
    (hlen : vₜ'.length = vₛ'.length)
    (hcall : ∀ i : Nat, i < sz → ∃ ae, CallSetIn M t (l +ₗ i) (.ensuringAccess ae)) :
    ⊢ t $$ᵏ (.unq tkk) -∗ l ↦t∗[.unq tkk]{t} vₜ -∗ l ↦s∗[.unq tkk]{t} vₛ -∗ c @@ M -∗
      (t $$ᵏ (.unq .act) -∗ l ↦t∗[.unq .act]{t} vₜ' -∗ l ↦s∗[.unq .act]{t} vₛ' -∗
        c @@ M -∗ simE Φ π (.val [.poison]) (.val [.poison])) -∗
      simE Φ π (.write (.place l t sz) (.val vₜ')) (.write (.place l t sz) (.val vₛ')) := by
  iintro Htk Hpt Hps Hc Hsim
  iapply sim_write_activate_general false c M π l t sz tkk vₜ vₛ vₜ' vₛ' Φ hlₜ hlₛ $$ Htk Hpt Hps [Hc]
  · simp only [Bool.false_eq_true, ↓reduceIte]
    iframe Hc
    isplit
    · exact pure_intro hlen
    · exact pure_intro hcall
  simp only [Bool.false_eq_true, ↓reduceIte]
  iexact Hsim

end Lifting

end Simuliris.TreeBorrows
