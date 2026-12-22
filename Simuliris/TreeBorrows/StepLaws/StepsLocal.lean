/-
Copyright (c) Iris developers and Simuliris developers
Released under the BSD 3-Clause license as described in LICENSE.
Port of simuliris/theories/tree_borrows/step_laws/steps_local.v at 669e5f6.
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
import Simuliris.TreeBorrows.TreesEqual.TreesEqualDealloc
import Simuliris.TreeBorrows.TreesEqual.TreesEqualPreservedByAccess

/-! Local reads, writes, allocation and deallocation. -/

@[expose] public section

namespace Simuliris.TreeBorrows

open BorLang GMap Stdpp Iris Iris.BI Iris.Std BigSepM BigSepL BigSepL2

local stepindex Nat
local bi (IProp GF)

variable {GF : BundledGFunctors} [SBorGS GF]

local notation "simE" => simExpr (Λ := borLang)
local notation "simV" => sim (Λ := borLang)

section Lifting

private theorem local_contains {σ : State} {l : Loc} {t : Tag}
    (h : ∃ it, σ.strs[l.1]? = some (.branch it .empty .empty) ∧
      RootInvariant l.1 it σ.shp ∧ t = it.itag) : TreesContain t σ.strs l.1 := by
  obtain ⟨it, hl, _, rfl⟩ := h
  unfold TreesContain TreesAtBlock
  rw [hl]
  exact Or.inl rfl

private theorem local_read_access (σ : State) (t : Tag) (lhl lrd : Loc) (v vrd : Value)
    (hw : StateWf σ) (hr : readRange lrd.2 vrd.length (listToHeaplet v lhl.2) = some vrd)
    (hb : lhl.1 = lrd.1) (hd : ∀ i : Nat, i < v.length → σ.shp[lhl +ₗ i]? = v[i]?)
    (hi : ∃ it, σ.strs[lhl.1]? = some (.branch it .empty .empty) ∧
      RootInvariant lhl.1 it σ.shp ∧ t = it.itag) :
    applyWithinTrees (memoryAccess .read σ.scs t (lrd.2, vrd.length)) lrd.1 σ.strs = some σ.strs := by
  obtain ⟨b, off⟩ := lhl
  obtain ⟨b', z⟩ := lrd
  change b = b' at hb
  subst b'
  have hbound := (read_range_valid_iff _ _ _ _).mpr (Option.isSome_iff_exists.mpr ⟨_, hr⟩)
  simp only [← list_to_heaplet_dom] at hbound
  refine local_access_preserves_unchanged .read σ t b off z v vrd.length hw ?_ hd hi
  cases vrd with
  | nil => exact .inl rfl
  | cons a xs =>
    dsimp [Loc'] at hbound ⊢
    exact .inr ⟨(hbound z (by omega)).1, by
      have := (hbound (z + xs.length) (by omega)).2
      omega⟩

@[rocq_alias simuliris.tree_borrows.step_laws.steps_local.target_copy_local]
theorem target_copy_local (vₜ vrd : Value) (sz : Nat) (lhl lrd : Loc) (t : Tag)
    (Ψ : Expr → IProp GF)
    (hr : readRange lrd.2 sz (listToHeaplet vₜ lhl.2) = some vrd)
    (hb : lhl.1 = lrd.1) :
    ⊢ t $$ᵏ .local_ -∗ lhl ↦t∗[.local_]{t} vₜ -∗
      (lhl ↦t∗[.local_]{t} vₜ -∗ t $$ᵏ .local_ -∗ targetRed (Λ := borLang) (.val vrd) Ψ) -∗
      targetRed (Λ := borLang) (.copy (.place lrd t sz)) Ψ := by
  iintro Htag Ht Hsim
  have hlen := read_range_length _ _ _ _ _ hr
  subst sz
  iapply targetRed_lift_base_step (Λ := borLang)
  dsimp only [stateInterp, sborGS_simulirisGS]
  iintro %Pₜ %σₜ %Pₛ %σₛ %pool ⟨HPt, HPs, Hbor⟩
  icases borInterp_get_stateWf $$ Hbor with ⟨%hwt, %hws⟩
  imodintro
  unfold borInterp
  icases Hbor with ⟨%Mc, %Mt, %Mₜ, %Mₛ, Hbor⟩
  icases bor_interp_readN_target_local $$ Hbor Ht Htag with ⟨%hd, %hi⟩
  have hread := read_range_list_to_heaplet_read_memory lhl lrd _ _ _ _ hr hb hd
  have ha := local_read_access σₜ t lhl lrd vₜ vrd hwt hr hb hd hi
  have hc : TreesContain t σₜ.strs lrd.1 := hb ▸ local_contains (σ := σₜ) (l := lhl) hi
  isplitr
  · exact pure_intro ⟨_, _, _, copy_base_step' Pₜ σₜ lrd t _ _ _ hwt hc hread ha⟩
  iintro %e' %efs %σ' %ht
  obtain ⟨rfl, ts, v, rfl, rfl, hr', h⟩ := head_copy_inv _ _ _ _ _ _ _ _ ht
  have hv := Option.some.inj (hr'.symm.trans hread)
  subst v
  have hts : ts = σₜ.strs := by
    rcases h with ⟨_, ha', _⟩ | ⟨_, _, hts⟩
    · exact Option.some.inj (ha'.symm.trans ha)
    · exact hts
  subst ts
  imodintro
  isplitr
  · exact pure_intro rfl
  iframe HPt HPs
  isplitr [Htag Ht Hsim]
  · iexists Mc, Mt, Mₜ, Mₛ
    iexact Hbor
  iapply Hsim $$ Ht Htag

@[rocq_alias simuliris.tree_borrows.step_laws.steps_local.source_copy_local]
theorem source_copy_local (vₛ vrd : Value) (sz : Nat) (lhl lrd : Loc) (t : Tag)
    (π : ThreadId) (Ψ : Expr → IProp GF)
    (hr : readRange lrd.2 sz (listToHeaplet vₛ lhl.2) = some vrd)
    (hb : lhl.1 = lrd.1) :
    ⊢ t $$ᵏ .local_ -∗ lhl ↦s∗[.local_]{t} vₛ -∗
      (lhl ↦s∗[.local_]{t} vₛ -∗ t $$ᵏ .local_ -∗ sourceRed (Λ := borLang) (.val vrd) π Ψ) -∗
      sourceRed (Λ := borLang) (.copy (.place lrd t sz)) π Ψ := by
  iintro Htag Ht Hsim
  have hlen := read_range_length _ _ _ _ _ hr
  subst sz
  iapply sourceRed_lift_base_step (Λ := borLang)
  dsimp only [stateInterp, sborGS_simulirisGS]
  iintro %Pₜ %σₜ %Pₛ %σₛ %pool %K ⟨⟨HPt, HPs, Hbor⟩, -⟩
  icases borInterp_get_stateWf $$ Hbor with ⟨%hwt, %hws⟩
  imodintro
  unfold borInterp
  icases Hbor with ⟨%Mc, %Mt, %Mₜ, %Mₛ, Hbor⟩
  icases bor_interp_readN_source_local $$ Hbor Ht Htag with ⟨%hd, %hi⟩
  have hread := read_range_list_to_heaplet_read_memory lhl lrd _ _ _ _ hr hb hd
  have ha := local_read_access σₛ t lhl lrd vₛ vrd hws hr hb hd hi
  have hc : TreesContain t σₛ.strs lrd.1 := hb ▸ local_contains (σ := σₛ) (l := lhl) hi
  iexists Expr.val vrd, σₛ
  isplitr
  · exact pure_intro (copy_base_step' Pₛ σₛ lrd t _ _ _ hws hc hread ha)
  imodintro
  iframe HPt HPs
  isplitr [Htag Ht Hsim]
  · iexists Mc, Mt, Mₜ, Mₛ
    iexact Hbor
  iapply Hsim $$ Ht Htag

section LocalWrite

private abbrev writtenState (σ : State) (l : Loc) (v : Value) : State :=
  { σ with shp := writeMem l v σ.shp }

private structure LocalWrite (σ : State) (lhl lrd : Loc) (v vwr v' : Value) (t : Tag) : Prop where
  wf : StateWf σ
  block : lhl.1 = lrd.1
  len : v.length = v'.length
  bounds : lhl.2 ≤ lrd.2 ∧ lrd.2 + vwr.length ≤ lhl.2 + v.length
  values : ∀ i : Nat, i < v.length → (writeMem lrd vwr σ.shp)[lhl +ₗ i]? = v'[i]?
  access : applyWithinTrees (memoryAccess .write σ.scs t (lrd.2, vwr.length)) lrd.1 σ.strs =
    some σ.strs
  valid : ∀ i : Nat, i < vwr.length → lrd +ₗ i ∈ dom σ.shp
  contains : TreesContain t σ.strs lrd.1

variable {σ σₜ σₛ : State} {lhl lrd : Loc} {v vwr v' : Value} {t : Tag}
  {Mc : CallMap} {Mt : TagMap} {H Mₜ Mₛ : TaggedHeap}

private theorem local_write_facts (σ : State) (lhl lrd : Loc) (t : Tag) (hw : StateWf σ)
    (h : writeRange lhl.2 lrd.2 vwr v = some v') (hb : lhl.1 = lrd.1) (hlen : v.length = v'.length)
    (hd : ∀ i : Nat, i < v.length → σ.shp[lhl +ₗ i]? = v[i]?)
    (hi : ∃ it, σ.strs[lhl.1]? = some (.branch it .empty .empty) ∧
      RootInvariant lhl.1 it σ.shp ∧ t = it.itag) :
    LocalWrite σ lhl lrd v vwr v' t := by
  obtain ⟨hp, rfl, hd'⟩ := write_range_write_memory lhl lrd _ _ _ _ h hb hd
  have hbound := (write_range_valid_iff _ _ _ _).mpr (Option.isSome_iff_exists.mpr ⟨_, h⟩)
  refine ⟨hw, hb, hlen, hbound, hd', ?_, ?_, hb ▸ local_contains (σ := σ) (l := lhl) hi⟩
  · rw [← hb]
    exact local_access_preserves_unchanged .write σ t lhl.1 lhl.2 lrd.2 v vwr.length hw
      (.inr hbound) hd hi
  · intro n hn
    let k := (lrd.2 - lhl.2).toNat
    have hk : lrd +ₗ n = lhl +ₗ (k + n : Nat) := by
      refine Prod.ext ?_ ?_
      · exact hb.symm
      dsimp [shiftLoc, k, Loc'] at *
      omega
    have hlt : k + n < v.length := by dsimp [k, Loc'] at *; omega
    rw [hk, mem_dom, hd _ hlt, List.getElem?_eq_getElem hlt]
    rfl

private theorem LocalWrite.base (h : LocalWrite σ lhl lrd v vwr v' t) (P : Prog) :
    BaseStep P (.write (.place lrd t vwr.length) (.val vwr)) σ (.val [.poison])
      (writtenState σ lrd vwr) [] :=
  write_base_step' P σ lrd t _ _ _ rfl h.valid h.contains h.access

private theorem LocalWrite.outside (h : LocalWrite σ lhl lrd v vwr v' t)
    (x : Loc) (hout : ¬(x.1 = lhl.1 ∧ lhl.2 ≤ x.2 ∧ x.2 < lhl.2 + v'.length)) :
    (writeMem lrd vwr σ.shp)[x]? = σ.shp[x]? := by
  apply writeMem_lookup_outside
  rintro ⟨he, hr⟩
  apply hout
  refine ⟨he.trans h.block.symm, ?_⟩
  have hb := h.bounds
  rw [h.len] at hb
  dsimp [Loc'] at *
  omega

private theorem LocalWrite.control (h : LocalWrite σ lhl lrd v vwr v' t)
    {tg : Tag} {tk : TagKind} (ht : Mt[t]? = some (.local_, ()))
    (hk : Mt[tg]? = some (tk, ())) (hh : H[(t, lhl.1)]? = some (listToHeaplet v lhl.2))
    (hctl : ∀ x sc, heapletLookup H (tg, x) = some sc → LocControlled x tg tk sc σ)
    (x : Loc) (sc : Scalar)
    (hbind : heapletLookup (H.insert (t, lhl.1) (listToHeaplet v' lhl.2)) (tg, x) = some sc) :
    LocControlled x tg tk sc (writtenState σ lrd vwr) := by
  dsimp only [heapletLookup] at hbind
  obtain ⟨m, hm, hx⟩ := Option.bind_eq_some_iff.mp hbind
  rcases lookup_insert_some.mp hm with ⟨he, rfl⟩ | ⟨hne, hm'⟩
  · obtain ⟨rfl, hb⟩ := Prod.mk.inj he
    rw [ht] at hk
    cases hk
    have hx' : x.2 ∈ dom (listToHeaplet v lhl.2) := by
      rw [list_to_heaplet_dom_1 _ _ _ h.len, mem_dom]
      exact Option.isSome_iff_exists.mpr ⟨_, hx⟩
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp (mem_dom.mp hx')
    have ho := (hctl x a (by dsimp only [heapletLookup]; rw [hb, hh]; exact ha) trivial).1
    intro _
    refine ⟨ho, ?_⟩
    have hbnd := list_to_heaplet_lookup_Some _ _ _ _ hx
    let i := (x.2 - lhl.2).toNat
    have hi : x.2 = lhl.2 + i := by dsimp [i, Loc'] at *; omega
    have hlt : i < v.length := by rw [h.len]; dsimp [i, Loc'] at *; omega
    have hv := h.values i hlt
    rw [show lhl +ₗ i = x from Prod.ext hb.symm hi.symm] at hv
    rw [hi, list_to_heaplet_nth] at hx
    exact hv.trans hx
  · have hc := hctl x sc (by dsimp only [heapletLookup]; rw [hm']; exact hx)
    intro hp
    obtain ⟨ho, hv⟩ := hc hp
    refine ⟨ho, ?_⟩
    rw [← hv]
    apply writeMem_lookup_outside
    rintro ⟨he, hr⟩
    exact loc_controlled_write_invalidates_others x sc σ (writtenState σ lrd vwr) _ _ _ _ _ _ _
      h.access rfl h.wf he hr (fun htg => hne (Prod.ext htg.symm (he.trans h.block.symm)))
      h.contains hc hp

private theorem local_write_nonempty {tg : Tag}
    (hlen : v.length = v'.length) (hh : H[(t, lhl.1)]? = some (listToHeaplet v lhl.2))
    (hloc : ∀ (b : Block) (m : Heaplet), H[(tg, b)]? = some m → m ≠ ∅)
    (b : Block) (m : Heaplet) (hm : (H.insert (t, lhl.1) (listToHeaplet v' lhl.2))[(tg, b)]? = some m) :
    m ≠ ∅ := by
  rcases lookup_insert_some.mp hm with ⟨he, rfl⟩ | ⟨_, h⟩
  · obtain ⟨rfl, _⟩ := Prod.mk.inj he
    intro he
    exact hloc _ _ hh ((list_to_heaplet_empty_length ..).mpr
      (hlen.trans ((list_to_heaplet_empty_length ..).mp he)))
  · exact hloc b m h

private theorem local_write_dom {b : Block} {m m' : Heaplet}
    (hh : H[(t, b)]? = some m) :
    dom (H.insert (t, b) m') = dom H := by
  apply Std.ExtTreeSet.ext_mem
  intro k
  rw [mem_dom, lookup_insert_isSome', mem_dom]
  exact ⟨fun h => h.elim (fun he => he.symm ▸ Option.isSome_iff_exists.mpr ⟨_, hh⟩) id, Or.inr⟩

private theorem LocalWrite.target_calls (h : LocalWrite σₜ lhl lrd v vwr v' t)
    (hh : Mₜ[(t, lhl.1)]? = some (listToHeaplet v lhl.2))
    (hc : CallSetInterp (TagIsUnq Mt Mₜ) Mc σₜ) :
    CallSetInterp (TagIsUnq Mt (Mₜ.insert (t, lhl.1) (listToHeaplet v' lhl.2))) Mc
      (writtenState σₜ lrd vwr) := by
  refine callSetInterp_mono Mc σₜ _ _ ?_ hc
  rintro tg c x it _ _ _ _ ⟨a, hk, hv⟩
  refine ⟨a, hk, ?_⟩
  dsimp only [heapletLookup] at hv ⊢
  by_cases he : (it.itag, x.1) = (t, lhl.1)
  · rw [he, Std.ExtTreeMap.getElem?_insert_self, Option.bind_some, ← mem_dom,
      ← list_to_heaplet_dom, ← h.len, list_to_heaplet_dom, mem_dom]
    rw [he, hh] at hv
    exact hv
  · rw [lookup_insert_ne he]
    exact hv

private theorem LocalWrite.target_tags (h : LocalWrite σₜ lhl lrd v vwr v' t)
    (ht : Mt[t]? = some (.local_, ())) (hh : Mₜ[(t, lhl.1)]? = some (listToHeaplet v lhl.2))
    (htag : TagInterp Mt Mₜ Mₛ σₜ σₛ) :
    TagInterp Mt (Mₜ.insert (t, lhl.1) (listToHeaplet v' lhl.2)) Mₛ (writtenState σₜ lrd vwr) σₛ := by
  obtain ⟨htag, htd, hsd, hut, hus⟩ := htag
  refine ⟨?_, ?_, hsd, ?_, hus⟩
  · intro tg tk hk
    obtain ⟨hvt, hvs, hloc, hct, hcs, hag⟩ := htag _ _ hk
    refine ⟨hvt, hvs, ?_, h.control ht hk hh hct, hcs,
      dom_agree_on_tag_target_insert_same_dom _ _ _ _ _ _ _ hh (list_to_heaplet_dom_1 _ _ _ h.len) hag⟩
    intro he
    obtain ⟨hl₁, hl₂⟩ := hloc he
    exact ⟨local_write_nonempty (lhl := lhl) h.len hh hl₁, hl₂⟩
  · intro tg b hd
    rw [← mem_dom, local_write_dom hh, mem_dom] at hd
    exact htd _ _ hd
  · unfold DomUniquePerTag
    rw [local_write_dom hh]
    exact hut

private theorem LocalWrite.source_tags (h : LocalWrite σₛ lhl lrd v vwr v' t)
    (ht : Mt[t]? = some (.local_, ())) (hh : Mₛ[(t, lhl.1)]? = some (listToHeaplet v lhl.2))
    (htag : TagInterp Mt Mₜ Mₛ σₜ σₛ) :
    TagInterp Mt Mₜ (Mₛ.insert (t, lhl.1) (listToHeaplet v' lhl.2)) σₜ (writtenState σₛ lrd vwr) := by
  obtain ⟨htag, htd, hsd, hut, hus⟩ := htag
  refine ⟨?_, htd, ?_, hut, ?_⟩
  · intro tg tk hk
    obtain ⟨hvt, hvs, hloc, hct, hcs, hag⟩ := htag _ _ hk
    refine ⟨hvt, hvs, ?_, hct, h.control ht hk hh hcs,
      dom_agree_on_tag_source_insert_same_dom _ _ _ _ _ _ _ hh (list_to_heaplet_dom_1 _ _ _ h.len) hag⟩
    intro he
    obtain ⟨hl₁, hl₂⟩ := hloc he
    exact ⟨hl₁, local_write_nonempty (lhl := lhl) h.len hh hl₂⟩
  · intro tg b hd
    rw [← mem_dom, local_write_dom hh, mem_dom] at hd
    exact hsd _ _ hd
  · unfold DomUniquePerTag
    rw [local_write_dom hh]
    exact hus

end LocalWrite

@[rocq_alias simuliris.tree_borrows.step_laws.steps_local.target_write_local]
theorem target_write_local (vₜ vwr : Value) (sz : Nat) (lhl lrd : Loc) (vₜ' : Value) (t : Tag)
    (Ψ : Expr → IProp GF)
    (hw : writeRange lhl.2 lrd.2 vwr vₜ = some vₜ')
    (hb : lhl.1 = lrd.1) (hlen : sz = vwr.length) :
    ⊢ t $$ᵏ .local_ -∗ lhl ↦t∗[.local_]{t} vₜ -∗
      (lhl ↦t∗[.local_]{t} vₜ' -∗ t $$ᵏ .local_ -∗ targetRed (Λ := borLang) (.val [.poison]) Ψ) -∗
      targetRed (Λ := borLang) (.write (.place lrd t sz) (.val vwr)) Ψ := by
  iintro Htag Ht Hsim
  have hlength := write_range_same_length _ _ _ _ _ hw
  subst sz
  iapply targetRed_lift_base_step (Λ := borLang)
  dsimp only [stateInterp, sborGS_simulirisGS]
  iintro %Pₜ %σₜ %Pₛ %σₛ %pool ⟨HPt, HPs, Hbor⟩
  ihave %hp := borInterp_get_pure $$ Hbor
  obtain ⟨he, hsp, hsn, hcs, hws, hwt, hdom⟩ := hp
  imodintro
  unfold borInterp
  icases Hbor with ⟨%Mc, %Mt, %Mₜ, %Mₛ, Hbor⟩
  icases bor_interp_readN_target_local $$ Hbor Ht Htag with ⟨%hd, %hi⟩
  have h := local_write_facts σₜ lhl lrd t hwt hw hb hlength hd hi
  isplitr
  · exact pure_intro ⟨_, _, _, h.base Pₜ⟩
  iintro %e' %efs %σ' %hstep
  obtain ⟨ts, rfl, rfl, rfl, _, _, hcase⟩ := head_write_inv _ _ _ _ _ _ _ _ _ hstep
  rcases hcase with ⟨_, ha, _⟩ | ⟨hz, rfl⟩
  case inr =>
    imodintro
    isplitr
    · exact pure_intro rfl
    have hv := List.length_eq_zero_iff.mp hz
    subst vwr
    obtain ⟨k, hk, _⟩ := write_range_to_list_is_Some _ _ _ _ _ hw
    rw [writeRangeToList] at hk
    subst vₜ'
    rw [show writeMem lrd [] σₜ.shp = σₜ.shp by cases lrd; rfl]
    iframe HPt HPs
    isplitr [Htag Ht Hsim]
    · iexists Mc, Mt, Mₜ, Mₛ
      iexact Hbor
    iapply Hsim $$ Ht Htag
  have heq := Option.some.inj (ha.symm.trans h.access)
  subst ts
  unfold borInterpInner borAuth
  icases Hbor with ⟨⟨Hc, HtagAuth, HtAuth, HsAuth⟩, Htaint, Hpub, #Hrel, %hc, %htag, -, -⟩
  dsimp only [tagToken, arrayTagTarget, arrayTag, tkToFrac]
  ihave %ht := tkmap_lookup $$ HtagAuth Htag
  ihave %hh := ghost_map_lookup $$ HtAuth Ht
  change Mₜ[(t, lhl.1)]? = some (listToHeaplet vₜ lhl.2) at hh
  imod ghost_map_update (listToHeaplet vₜ' lhl.2) $$ HtAuth Ht with ⟨HtAuth, Ht⟩
  rw [partialMap_insert]
  imodintro
  isplitr
  · exact pure_intro rfl
  iframe HPt HPs
  isplitr [Hsim Htag Ht]
  rotate_left
  · iapply Hsim $$ Ht Htag
  iexists Mc, Mt, Mₜ.insert (t, lhl.1) (listToHeaplet vₜ' lhl.2), Mₛ
  iframe Hc HtagAuth HtAuth HsAuth
  isplitl [Htaint]
  · iexact Htaint
  isplitl [Hpub]
  · iapply pubCidInterp_preserve_sub $$ Hpub
    · exact fun _ h => h
    · exact fun _ h => h
    · rfl
    · rfl
  isplit
  rotate_left
  · isplit
    · exact pure_intro (h.target_calls hh hc)
    isplit
    · exact pure_intro (h.target_tags ht hh htag)
    isplit
    · exact pure_intro hws
    · exact pure_intro (base_step_wf hstep hwt)
  unfold stateRel
  icases Hrel with ⟨-, -, -, -, -, Hloc⟩
  isplit
  · ipureintro
    dsimp only [writtenState]
    rw [writeMem_dom_sane _ _ _ h.valid]
    exact hdom
  isplit
  · exact pure_intro he
  isplit
  · exact pure_intro hsp
  isplit
  · exact pure_intro hsn
  isplit
  · exact pure_intro hcs
  iintro %x %hx
  by_cases hin : x.1 = lhl.1 ∧ lhl.2 ≤ x.2 ∧ x.2 < lhl.2 + vₜ'.length
  · iright
    ipureintro
    refine ⟨t, .local_, ht, ?_, .inl rfl⟩
    dsimp only [heapletLookup]
    rw [hin.1, Std.ExtTreeMap.getElem?_insert_self, Option.bind_some]
    cases he : (listToHeaplet vₜ' lhl.2)[x.2]? with
    | some => rfl
    | none => exact (list_to_heaplet_lookup_None _ _ _ he hin.2).elim
  have hx' : σₜ.shp[x]?.isSome := by
    rw [← mem_dom, ← writeMem_dom_sane _ _ _ h.valid, mem_dom]
    exact hx
  icases Hloc $$ %x %hx' with ⟨Hpl|%hp⟩
  · ileft
    unfold pubLoc
    iintro %sc %hsc
    iapply Hpl $$ %sc
    ipureintro
    exact (h.outside x hin).symm.trans hsc
  iright
  ipureintro
  obtain ⟨tg, tk, hk, hhl, hp⟩ := hp
  refine ⟨tg, tk, hk, ?_, hp⟩
  dsimp only [heapletLookup] at hhl ⊢
  rw [lookup_insert_ne]
  · exact hhl
  intro heq
  obtain ⟨rfl, hex⟩ := Prod.mk.inj heq
  rw [hex, hh, Option.bind_some] at hhl
  obtain ⟨sc, hsc⟩ := Option.isSome_iff_exists.mp hhl
  have hbound := list_to_heaplet_lookup_Some _ _ _ _ hsc
  rw [hlength] at hbound
  exact hin ⟨hex, hbound⟩

@[rocq_alias simuliris.tree_borrows.step_laws.steps_local.source_write_local]
theorem source_write_local (vₛ vwr : Value) (sz : Nat) (lhl lrd : Loc) (vₛ' : Value) (t : Tag)
    (π : ThreadId) (Ψ : Expr → IProp GF)
    (hw : writeRange lhl.2 lrd.2 vwr vₛ = some vₛ')
    (hb : lhl.1 = lrd.1) :
    ⊢ t $$ᵏ .local_ -∗ lhl ↦s∗[.local_]{t} vₛ -∗
      (lhl ↦s∗[.local_]{t} vₛ' -∗ t $$ᵏ .local_ -∗ sourceRed (Λ := borLang) (.val [.poison]) π Ψ) -∗
      sourceRed (Λ := borLang) (.write (.place lrd t sz) (.val vwr)) π Ψ := by
  iintro Htag Ht Hsim
  have hlength := write_range_same_length _ _ _ _ _ hw
  iapply sourceRed_lift_base_step (Λ := borLang)
  dsimp only [stateInterp, sborGS_simulirisGS]
  iintro %Pₜ %σₜ %Pₛ %σₛ %pool %K ⟨⟨HPt, HPs, Hbor⟩, %hsafe⟩
  obtain ⟨hpool, hsafe⟩ := hsafe
  have hlen := pool_safe_implies (hi := safe_implies_write_weak Pₛ σₛ lrd t sz vwr) hsafe hpool
  subst sz
  ihave %hp := borInterp_get_pure $$ Hbor
  obtain ⟨he, hsp, hsn, hcs, hws, hwt, hdom⟩ := hp
  imodintro
  unfold borInterp
  icases Hbor with ⟨%Mc, %Mt, %Mₜ, %Mₛ, Hbor⟩
  icases bor_interp_readN_source_local $$ Hbor Ht Htag with ⟨%hd, %hi⟩
  have h := local_write_facts σₛ lhl lrd t hws hw hb hlength hd hi
  iexists Expr.val [.poison], writtenState σₛ lrd vwr
  isplitr
  · exact pure_intro (h.base Pₛ)
  unfold borInterpInner borAuth
  icases Hbor with ⟨⟨Hc, HtagAuth, HtAuth, HsAuth⟩, Htaint, Hpub, #Hrel, %hc, %htag, -, -⟩
  dsimp only [tagToken, arrayTagSource, arrayTag, tkToFrac]
  ihave %ht := tkmap_lookup $$ HtagAuth Htag
  ihave %hh := ghost_map_lookup $$ HsAuth Ht
  change Mₛ[(t, lhl.1)]? = some (listToHeaplet vₛ lhl.2) at hh
  imod ghost_map_update (listToHeaplet vₛ' lhl.2) $$ HsAuth Ht with ⟨HsAuth, Ht⟩
  rw [partialMap_insert]
  imodintro
  iframe HPt HPs
  isplitr [Hsim Htag Ht]
  rotate_left
  · iapply Hsim $$ Ht Htag
  iexists Mc, Mt, Mₜ, Mₛ.insert (t, lhl.1) (listToHeaplet vₛ' lhl.2)
  iframe Hc HtagAuth HtAuth HsAuth
  isplitl [Htaint]
  · dsimp only [tagTaintedInterp, writtenState]
    iexact Htaint
  isplitl [Hpub]
  · iapply pubCidInterp_preserve_sub $$ Hpub
    · exact fun _ h => h
    · exact fun _ h => h
    · rfl
    · rfl
  isplit
  rotate_left
  · isplit
    · exact pure_intro hc
    isplit
    · exact pure_intro (h.source_tags ht hh htag)
    isplit
    · exact pure_intro (base_step_wf (h.base Pₛ) hws)
    · exact pure_intro hwt
  unfold stateRel
  icases Hrel with ⟨-, -, -, -, -, Hloc⟩
  isplit
  · ipureintro
    dsimp only [writtenState]
    rw [writeMem_dom_sane _ _ _ h.valid]
    exact hdom
  isplit
  · exact pure_intro he
  isplit
  · exact pure_intro hsp
  isplit
  · exact pure_intro hsn
  isplit
  · exact pure_intro hcs
  iintro %x %hx
  by_cases hin : x.1 = lhl.1 ∧ lhl.2 ≤ x.2 ∧ x.2 < lhl.2 + vₛ'.length
  · iright
    ipureintro
    refine ⟨t, .local_, ht, (htag.1 _ _ ht).2.2.2.2.2.2 x ?_, .inl rfl⟩
    dsimp only [heapletLookup]
    rw [hin.1, hh, Option.bind_some]
    cases he : (listToHeaplet vₛ lhl.2)[x.2]? with
    | some => rfl
    | none =>
      exfalso
      apply list_to_heaplet_lookup_None _ _ _ he
      rw [hlength]
      exact hin.2
  icases Hloc $$ %x %hx with ⟨Hpl|%hp⟩
  · ileft
    unfold pubLoc
    iintro %sc %hsc
    icases Hpl $$ %sc %hsc with ⟨%sc', %hsc', Hsc⟩
    iexists sc'
    iframe Hsc
    exact pure_intro ((h.outside x hin).trans hsc')
  iright
  exact pure_intro hp

section LocalAlloc

-- sim_alloc_local, the call interpretation after extension.
private theorem local_alloc_calls {σ : State} {Mc : CallMap} {Mt : TagMap} {Mₜ : TaggedHeap}
    (n : Nat) (hw : StateWf σ) (hnone : Mt[σ.snp]? = none)
    (hc : CallSetInterp (TagIsUnq Mt Mₜ) Mc σ) :
    let blk := freshBlock σ.shp
    CallSetInterp (TagIsUnq (Mt.insert σ.snp (.local_, ()))
      (Mₜ.insert (σ.snp, blk) (listToHeaplet (List.replicate n .poison) 0))) Mc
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
    have hm' : TagProtectedFor (TagIsUnq (Mt.insert σ.snp (.local_, ()))
      (Mₜ.insert (σ.snp, blk) (listToHeaplet (List.replicate n .poison) 0)))
        c σ.strs l t (.ensuringAccess ae) := by
      refine tag_protected_for_mono _ _ _ _ _ _ _ ?_ hp
      rintro l' it _ _ _ ⟨tk, htk, hh⟩
      have hne : it.itag ≠ σ.snp := by intro he; rw [he, hnone] at htk; contradiction
      refine ⟨tk, lookup_insert_some.mpr (.inr ⟨hne, htk⟩), ?_⟩
      dsimp only [heapletLookup]
      rw [lookup_insert_ne (fun he => hne (Prod.mk.inj he).1)]
      exact hh
    obtain ⟨it, ⟨tr, ht, hit⟩, hprot⟩ := hm'
    refine ⟨it, ⟨tr, ?_, hit⟩, hprot⟩
    dsimp only [extendTrees]
    rw [lookup_insert_ne, ht]
    intro he
    have hdom : l.1 ∈ dom σ.strs := mem_dom.mpr (by rw [ht]; rfl)
    rw [hw.dom, he] at hdom
    exact is_fresh_block_fst _ hdom

variable {Mt : TagMap} {nt : Tag} {blk : Block} {n : Nat} {H : TaggedHeap}

private theorem local_alloc_fresh (hf : Mt[nt]? = none)
    (hd : ∀ (t : Tag) (b : Block), H[(t, b)]?.isSome → Mt[t]?.isSome)
    (b : Block) : H[(nt, b)]? = none := by
  cases he : H[(nt, b)]? with
  | none => rfl
  | some m =>
    have h := hd nt b (Option.isSome_iff_exists.mpr ⟨_, he⟩)
    rw [hf] at h
    contradiction

private theorem local_alloc_dom {M : TaggedHeap}
    (hsub : ∀ (t : Tag) (b : Block), M[(t, b)]?.isSome → Mt[t]?.isSome)
    (hu : DomUniquePerTag M) (hnone : ∀ b : Block, M[(nt, b)]? = none) (blk : Block) (m : Heaplet) :
    (∀ (t : Tag) (b : Block), (M.insert (nt, blk) m)[(t, b)]?.isSome →
      (Mt.insert nt (.local_, ()))[t]?.isSome) ∧ DomUniquePerTag (M.insert (nt, blk) m) := by
  constructor
  · intro t b h
    apply lookup_insert_isSome'.mpr
    rcases lookup_insert_isSome'.mp h with h | h
    · exact .inl (Prod.mk.inj h).1
    · exact .inr (hsub t b h)
  intro t b₁ b₂ h₁ h₂
  rw [mem_dom, lookup_insert_isSome', Prod.mk.injEq] at h₁ h₂
  rcases h₁ with ⟨rfl, rfl⟩ | h₁ <;> rcases h₂ with ⟨he, rfl⟩ | h₂
  · rfl
  · rw [hnone] at h₂
    contradiction
  · subst t
    rw [hnone] at h₁
    contradiction
  · exact hu _ _ _ (mem_dom.mpr h₁) (mem_dom.mpr h₂)

private abbrev poisonHeaplet (n : Nat) : Heaplet :=
  listToHeaplet (List.replicate n Scalar.poison) 0

private theorem local_alloc_nonempty (hpos : n > 0) (hnone : ∀ b : Block, H[(nt, b)]? = none)
    (b : Block) (m : Heaplet) (hh : (H.insert (nt, blk) (poisonHeaplet n))[(nt, b)]? = some m) :
    m ≠ ∅ := by
  rcases lookup_insert_some.mp hh with ⟨_, rfl⟩ | ⟨_, h⟩
  · intro he
    have hz := (list_to_heaplet_empty_length ..).mp he
    rw [List.length_replicate] at hz
    omega
  · rw [hnone] at h
    contradiction

private theorem local_alloc_control (σ : State) (hw : StateWf σ)
    (hblk : blk = freshBlock σ.shp) (ht : nt = σ.snp)
    (hnone : ∀ b : Block, H[(nt, b)]? = none) (x : Loc) (sc : Scalar)
    (hh : heapletLookup (H.insert (nt, blk) (poisonHeaplet n)) (nt, x) = some sc) :
    LocControlled x nt .local_ sc
      ⟨initMem (blk, 0) n σ.shp, extendTrees σ.snp blk 0 n σ.strs, σ.scs, σ.snp.succ, σ.snc⟩ := by
  dsimp only [heapletLookup] at hh
  obtain ⟨m, hm, hh⟩ := Option.bind_eq_some_iff.mp hh
  rcases lookup_insert_some.mp hm with ⟨he, rfl⟩ | ⟨_, h⟩
  · have hb := (Prod.mk.inj he).2
    have hbound := list_to_heaplet_lookup_Some _ _ _ _ hh
    rw [List.length_replicate, Int.zero_add] at hbound
    have hi : x.2 = 0 + (x.2.toNat : Int) := by dsimp [Loc'] at *; omega
    unfold poisonHeaplet at hh
    rw [hi, list_to_heaplet_nth, List.getElem?_replicate, ite_eq_left (by dsimp [Loc'] at *; omega)] at hh
    cases hh
    exact loc_controlled_alloc_creates_local x σ _ blk nt n (by rw [hblk])
      (by rw [ht]) rfl hw hblk hb hbound
  · rw [hnone] at h
    contradiction

private theorem local_alloc_tags {σₜ σₛ : State} {Mₜ Mₛ : TaggedHeap}
    (n : Nat) (hpos : n > 0) (hwt : StateWf σₜ) (hws : StateWf σₛ)
    (hd : dom σₛ.shp = dom σₜ.shp) (hsnp : σₛ.snp = σₜ.snp)
    (hnt : ∀ b : Block, Mₜ[(σₜ.snp, b)]? = none) (hns : ∀ b : Block, Mₛ[(σₜ.snp, b)]? = none)
    (htag : TagInterp Mt Mₜ Mₛ σₜ σₛ) :
    let blk := freshBlock σₜ.shp
    TagInterp (Mt.insert σₜ.snp (.local_, ()))
      (Mₜ.insert (σₜ.snp, blk) (poisonHeaplet n)) (Mₛ.insert (σₜ.snp, blk) (poisonHeaplet n))
      ⟨initMem (blk, 0) n σₜ.shp, extendTrees σₜ.snp blk 0 n σₜ.strs, σₜ.scs, σₜ.snp.succ, σₜ.snc⟩
      ⟨initMem (blk, 0) n σₛ.shp, extendTrees σₛ.snp blk 0 n σₛ.strs, σₛ.scs, σₛ.snp.succ, σₛ.snc⟩ := by
  intro blk
  obtain ⟨htag, htd, hsd, hut, hus⟩ := htag
  obtain ⟨htd', hut'⟩ := local_alloc_dom htd hut hnt blk (poisonHeaplet n)
  obtain ⟨hsd', hus'⟩ := local_alloc_dom hsd hus hns blk (poisonHeaplet n)
  refine ⟨?_, htd', hsd', hut', hus'⟩
  intro t tk h
  rcases lookup_insert_some.mp h with ⟨rfl, heq⟩ | ⟨hne, hold⟩
  · cases heq
    refine ⟨Nat.lt_succ_self _, ?_, fun _ => ⟨local_alloc_nonempty hpos hnt, local_alloc_nonempty hpos hns⟩,
      local_alloc_control σₜ hwt rfl rfl hnt,
      local_alloc_control σₛ hws (fresh_block_equiv σₜ.shp σₛ.shp (fun _ => by rw [hd]))
        hsnp.symm hns, ?_⟩
    · dsimp only
      rw [hsnp]
      exact Nat.lt_succ_self _
    · refine dom_agree_on_tag_update_same _ _ _ _ _ _ ?_ (list_to_heaplet_dom_1 _ _ _ rfl)
      constructor <;> intro x hx <;> dsimp only [heapletLookup] at hx
      · rw [hnt] at hx
        contradiction
      · rw [hns] at hx
        contradiction
  obtain ⟨ht, hs, hlocal, hct, hcs, hag⟩ := htag _ _ hold
  refine ⟨Nat.lt_succ_of_lt ht, Nat.lt_succ_of_lt hs, ?_, ?_, ?_,
    dom_agree_on_tag_upd_ne _ _ _ _ _ _ _ hne.symm hag⟩
  · intro hl
    obtain ⟨hl₁, hl₂⟩ := hlocal hl
    constructor <;> intro b m hm <;> rw [lookup_insert_ne (fun he => hne (Prod.mk.inj he).1)] at hm
    · exact hl₁ _ _ hm
    · exact hl₂ _ _ hm
  · intro x sc hx
    dsimp only [heapletLookup] at hx
    rw [lookup_insert_ne (fun he => hne (Prod.mk.inj he).1)] at hx
    exact loc_controlled_alloc_update σₜ x 0 n n t tk sc hne hwt (hct x sc hx)
  · intro x sc hx
    dsimp only [heapletLookup] at hx
    rw [lookup_insert_ne (fun he => hne (Prod.mk.inj he).1)] at hx
    dsimp only [blk]
    rw [← freshBlock_det _ _ hd]
    exact loc_controlled_alloc_update σₛ x 0 n n t tk sc (Nat.ne_of_lt hs) hws (hcs x sc hx)

end LocalAlloc

@[rocq_alias simuliris.tree_borrows.step_laws.steps_local.sim_alloc_local]
theorem sim_alloc_local (sz : Nat) (Φ : Expr → Expr → IProp GF) (π : ThreadId) :
    ⊢ (∀ t l, t $$ᵏ .local_ -∗
      l ↦t∗[.local_]{t} (List.replicate sz .poison) -∗
      l ↦s∗[.local_]{t} (List.replicate sz .poison) -∗
      simE Φ π (.place l t sz) (.place l t sz)) -∗
      simE Φ π (.alloc sz) (.alloc sz) := by
  iintro Hsim
  iapply sim_lift_base_step_both (Λ := borLang)
  dsimp only [stateInterp, sborGS_simulirisGS]
  iintro %Pₜ %Pₛ %σₜ %σₛ %pool %K ⟨⟨HPt, HPs, Hbor⟩, %hsafe⟩
  imodintro
  obtain ⟨hpool, hsafe⟩ := hsafe
  have hpos := pool_safe_implies (hi := safe_implies_alloc Pₛ σₛ sz) hsafe hpool
  ihave %hp := borInterp_get_pure $$ Hbor
  obtain ⟨htrees, hsnp, hsnc, hscs, hws, hwt, hd⟩ := hp
  isplitr
  · exact pure_intro ⟨_, _, _, alloc_base_step Pₜ σₜ sz hwt hpos⟩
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
  let nt := σₜ.snp
  let vs := List.replicate sz Scalar.poison
  imod tkmap_insert .local_ nt () hnone $$ Hta with ⟨Hta, Htag⟩
  have hnt := local_alloc_fresh hnone htag.2.1
  have hns := local_alloc_fresh hnone htag.2.2.1
  let blk := freshBlock σₜ.shp
  let l : Loc := (blk, 0)
  imod ghost_map_array_tag_insert _ _ vs nt l .local_ (hnt blk) $$ Ht with ⟨Hpt, Ht⟩
  imod ghost_map_array_tag_insert _ _ vs nt l .local_ (hns blk) $$ Hs with ⟨Hps, Hs⟩
  rw [arrayTagMap, singleton_union, singleton_union]
  imodintro
  let αₛ' := extendTrees σₛ.snp blk 0 sz σₛ.strs
  let σₛ' : State := ⟨initMem l sz σₛ.shp, αₛ', σₛ.scs, σₛ.snp.succ, σₛ.snc⟩
  have hs : BaseStep Pₛ (.alloc sz) σₛ (.place l nt sz) σₛ' [] := by
    dsimp only [σₛ', αₛ', l, nt, blk]
    rw [← hsnp, ← freshBlock_det _ _ hd]
    exact alloc_base_step Pₛ σₛ sz hws hpos
  iexists Expr.place l nt sz, ([] : List Expr), σₛ'
  isplitr
  · exact pure_intro hs
  iframe HPt HPs
  isplitr [Hsim Htag Hpt Hps]
  rotate_left
  · isplitl [Hsim Htag Hpt Hps]
    · iapply Hsim $$ %nt %l Htag Hpt Hps
    · iapply bigSepL2_nil.mpr
      itrivial
  iexists Mc, Mt.insert nt (.local_, ()), Mₜ.insert (nt, blk) (listToHeaplet vs 0),
    Mₛ.insert (nt, blk) (listToHeaplet vs 0)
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
      iright
      ipureintro
      refine ⟨nt, .local_, Std.ExtTreeMap.getElem?_insert_self .., ?_, .inl rfl⟩
      dsimp only [heapletLookup]
      rw [Std.ExtTreeMap.getElem?_insert_self, Option.bind_some, ← mem_dom, ← list_to_heaplet_dom,
        List.length_replicate]
      exact ⟨hlo, by rw [Int.zero_add]; exact hhi⟩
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
        have hne' : tg ≠ nt := by intro he; rw [he, hnone] at htk; contradiction
        refine ⟨tg, tk, lookup_insert_some.mpr (.inr ⟨hne', htk⟩), ?_, hcases⟩
        dsimp only [heapletLookup]
        rw [lookup_insert_ne (fun he => hne' (Prod.mk.inj he).1)]
        exact hsome
  isplit
  · exact pure_intro (local_alloc_calls sz hwt hnone hc)
  isplit
  · exact pure_intro (local_alloc_tags sz hpos hwt hws hd hsnp hnt hns htag)
  isplit
  · exact pure_intro (base_step_wf hs hws)
  · exact pure_intro (base_step_wf ht hwt)

section LocalFree

variable {σ σₜ σₛ : State} {ts tsₜ tsₛ : Trees} {Mt : TagMap} {Mₜ Mₛ : TaggedHeap}
  {Mc : CallMap} {l : Loc} {t : Tag} {n : Nat}

private theorem local_free_calls (hw : StateWf σ) (hc : CallSetInterp (TagIsUnq Mt Mₜ) Mc σ)
    (ht : Mt[t]? = some (.local_, ()))
    (hi : ∃ it, σ.strs[l.1]? = some (.branch it .empty .empty) ∧
      RootInvariant l.1 it σ.shp ∧ t = it.itag)
    (ha : applyWithinTrees (memoryDeallocate σ.scs t (l.2, n)) l.1 σ.strs = some ts) :
    CallSetInterp (TagIsUnq Mt (Mₜ.erase (t, l.1))) Mc
      ⟨freeMem l n σ.shp, ts.erase l.1, σ.scs, σ.snp, σ.snc⟩ := by
  refine ⟨?_, hc.2⟩
  intro c M hM
  obtain ⟨hin, hp⟩ := hc.1 _ _ hM
  refine ⟨hin, ?_⟩
  intro tg L hL
  obtain ⟨hv, hp⟩ := hp _ _ hL
  refine ⟨hv, ?_⟩
  intro x ps hx
  refine tag_protected_preserved_by_delete _ _ _ _ _ _ _ _ _ _ _ _ hw.treeUnq ha hin ?_
    (tag_protected_for_mono _ _ _ _ _ _ _ ?_ (hp x ps hx))
  · rintro it _ _ ⟨tr, htr, hl⟩ ⟨a, hk, _⟩ _ _
    obtain ⟨it', hit, _, he⟩ := hi
    rw [hit] at htr
    cases htr
    have heq := tree_lookup_correct_tag hl
    subst tg
    have he' : it'.itag = it.itag := by
      rcases hl.1 with h | h | h
      · exact h
      · exact False.elim h
      · exact False.elim h
    rw [← he', ← he, ht] at hk
    cases hk
  · rintro y it _ _ _ ⟨a, hk, hh⟩
    refine ⟨a, hk, ?_⟩
    dsimp only [heapletLookup]
    rw [lookup_erase_ne]
    · exact hh
    intro he
    rw [(Prod.mk.inj he).1, ht] at hk
    cases hk

private theorem local_free_tags (hwt : StateWf σₜ) (hws : StateWf σₛ)
    (hct : TreesContain t σₜ.strs l.1) (hcs : TreesContain t σₛ.strs l.1)
    (hat : applyWithinTrees (memoryDeallocate σₜ.scs t (l.2, n)) l.1 σₜ.strs = some tsₜ)
    (has : applyWithinTrees (memoryDeallocate σₛ.scs t (l.2, n)) l.1 σₛ.strs = some tsₛ)
    (htag : TagInterp Mt Mₜ Mₛ σₜ σₛ) :
    TagInterp Mt (Mₜ.erase (t, l.1)) (Mₛ.erase (t, l.1))
      ⟨freeMem l n σₜ.shp, tsₜ.erase l.1, σₜ.scs, σₜ.snp, σₜ.snc⟩
      ⟨freeMem l n σₛ.shp, tsₛ.erase l.1, σₛ.scs, σₛ.snp, σₛ.snc⟩ := by
  obtain ⟨htag, htd, hsd, hut, hus⟩ := htag
  have hsub : ∀ (H : TaggedHeap) (k : Tag × Block), k ∈ dom (H.erase (t, l.1)) → k ∈ dom H := by
    intro H k h
    obtain ⟨m, hm⟩ := Option.isSome_iff_exists.mp (mem_dom.mp h)
    exact mem_dom.mpr (Option.isSome_iff_exists.mpr ⟨_, (lookup_erase_some.mp hm).2⟩)
  refine ⟨?_, fun tg b h => htd tg b (mem_dom.mp (hsub _ _ (mem_dom.mpr h))),
    fun tg b h => hsd tg b (mem_dom.mp (hsub _ _ (mem_dom.mpr h))),
    fun tg _ _ h₁ h₂ => hut tg _ _ (hsub _ _ h₁) (hsub _ _ h₂),
    fun tg _ _ h₁ h₂ => hus tg _ _ (hsub _ _ h₁) (hsub _ _ h₂)⟩
  intro tg tk htk
  obtain ⟨ht, hs, hlocal, hct', hcs', hag⟩ := htag _ _ htk
  refine ⟨ht, hs, ?_, ?_, ?_, dom_agree_on_tag_upd_delete _ _ _ _ _ hag⟩
  · intro hl
    obtain ⟨hl₁, hl₂⟩ := hlocal hl
    exact ⟨fun b m hm => hl₁ b m (lookup_erase_some.mp hm).2,
      fun b m hm => hl₂ b m (lookup_erase_some.mp hm).2⟩
  · intro x sc hx
    dsimp only [heapletLookup] at hx
    obtain ⟨m, hm, hx⟩ := Option.bind_eq_some_iff.mp hx
    obtain ⟨hne, hm⟩ := lookup_erase_some.mp hm
    refine loc_controlled_dealloc_update _ _ _ _ _ _ _ _ _ hat hwt hct
      (fun ht hb _ => hne (Prod.ext ht.symm hb.symm)) (hct' x sc ?_)
    dsimp only [heapletLookup]
    rw [hm]
    exact hx
  · intro x sc hx
    dsimp only [heapletLookup] at hx
    obtain ⟨m, hm, hx⟩ := Option.bind_eq_some_iff.mp hx
    obtain ⟨hne, hm⟩ := lookup_erase_some.mp hm
    refine loc_controlled_dealloc_update _ _ _ _ _ _ _ _ _ has hws hcs
      (fun ht hb _ => hne (Prod.ext ht.symm hb.symm)) (hcs' x sc ?_)
    dsimp only [heapletLookup]
    rw [hm]
    exact hx

end LocalFree

@[rocq_alias simuliris.tree_borrows.step_laws.steps_local.sim_free_local]
theorem sim_free_local (l₀ : Loc) (t : Tag) (sz : Nat) (vₜ vₛ : Value)
    (Φ : Expr → Expr → IProp GF) (π : ThreadId) (_hlenₜ : vₜ.length = sz) (_hlenₛ : vₛ.length = sz) :
    ⊢ t $$ᵏ .local_ -∗ l₀ ↦t∗[.local_]{t} vₜ -∗ l₀ ↦s∗[.local_]{t} vₛ -∗
      (t $$ᵏ .local_ -∗ simE Φ π (.val [.poison]) (.val [.poison])) -∗
      simE Φ π (.free (.place l₀ t sz)) (.free (.place l₀ t sz)) := by
  iintro Htag Hpt Hps Hsim
  iapply sim_lift_base_step_both (Λ := borLang)
  dsimp only [stateInterp, sborGS_simulirisGS]
  iintro %Pₜ %Pₛ %σₜ %σₛ %pool %K ⟨⟨HPt, HPs, Hbor⟩, %hsafe⟩
  imodintro
  obtain ⟨hpool, hsafe⟩ := hsafe
  obtain ⟨tsₛ, hds, hpos, hcs, has⟩ :=
    pool_safe_implies (hi := safe_implies_free Pₛ σₛ l₀ t sz) hsafe hpool
  ihave %hp := borInterp_get_pure $$ Hbor
  obtain ⟨htrees, hsnp, hsnc, hscs, hws, hwt, hd⟩ := hp
  unfold borInterp
  icases Hbor with ⟨%Mc, %Mt, %Mₜ, %Mₛ, Hbor⟩
  icases bor_interp_readN_source_local $$ Hbor Hps Htag with ⟨%hds', %his⟩
  icases bor_interp_readN_target_local $$ Hbor Hpt Htag with ⟨%hdt', %hit⟩
  have hmatch : ∃ tsₜ,
      applyWithinTrees (memoryDeallocate σₛ.scs t (l₀.2, sz)) l₀.1 σₜ.strs = some tsₜ ∧
      TreesEqual σₛ.scs .forwards tsₛ tsₜ := by
    refine apply_within_trees_equal _ _ _ _ _ _ _ ?_ has htrees
    intro tr₁ tr₁' tr₂ ha₁ he' hl₁ _ hl₂
    have hc₁ : TreeContains t tr₁ := by
      unfold TreesContain TreesAtBlock at hcs
      rw [hl₁] at hcs
      exact hcs
    have hu₁ := hws.treeUnq.1 _ _ hl₁
    have hu₂ := hwt.treeUnq.1 _ _ hl₂
    have hn₁ := hws.treeNoActiveCousins _ _ hl₁
    have hn₂ : NoActiveCousins σₛ.scs tr₂ := by rw [hscs]; exact hwt.treeNoActiveCousins _ _ hl₂
    have hm₁ := hws.treeMoreActive _ _ hl₁
    have hm₂ := hwt.treeMoreActive _ _ hl₂
    obtain ⟨tr₂', ha₂⟩ := Option.isSome_iff_exists.mp (tree_equal_allows_more_deallocation _ hu₁ hu₂
      (by rw [hscs]; exact hwt.treeNotDisabled _ _ hl₂) hn₁ hn₂ hm₁ hm₂ (hwt.treeMoreInit _ _ hl₂)
      he' (wf_tree_tree_unique hu₁ _ hc₁) (Option.isSome_iff_exists.mpr ⟨_, ha₁⟩))
    exact ⟨tr₂', ha₂, tree_equal_memory_deallocate _ hu₁ hu₂ hm₁ hn₁ hm₂ hn₂ he' hc₁ ha₁ ha₂⟩
  obtain ⟨tsₜ, hat, htrees'⟩ := hmatch
  isplitr
  · ipureintro
    refine ⟨_, _, _, dealloc_base_step' Pₜ σₜ l₀ t sz tsₜ hwt ?_ hpos ?_ ?_⟩
    · intro m
      rw [← hds, ← mem_dom, ← mem_dom, hd]
    · exact (trees_equal_same_tags _ _ _ _ _ _ htrees).mp hcs
    · rw [← hscs]
      exact hat
  iintro %eₜ' %efsₜ %σₜ' %ht
  obtain ⟨ts₀, hdt, _, hct, hat₀, rfl, rfl, rfl⟩ := head_free_inv _ _ _ _ _ _ _ _ ht
  rw [hscs] at hat
  have he := Option.some.inj (hat₀.symm.trans hat)
  subst ts₀
  let σₛ' : State := ⟨freeMem l₀ sz σₛ.shp, tsₛ.erase l₀.1, σₛ.scs, σₛ.snp, σₛ.snc⟩
  have hs : BaseStep Pₛ (.free (.place l₀ t sz)) σₛ (.val [.poison]) σₛ' [] :=
    dealloc_base_step' Pₛ σₛ l₀ t sz tsₛ hws hds hpos hcs has
  iexists Expr.val [.poison], ([] : List Expr), σₛ'
  isplitr
  · imodintro
    exact pure_intro hs
  iframe HPt HPs
  unfold borInterpInner borAuth
  icases Hbor with ⟨⟨Hc, Hta, Ht, Hs⟩, Htaint, Hpub, #Hrel, %hc, %htag, -, -⟩
  dsimp only [tagToken, arrayTagTarget, arrayTagSource, arrayTag, tkToFrac]
  ihave %htk := tkmap_lookup $$ Hta Htag
  ihave %hhₜ := ghost_map_lookup $$ Ht Hpt
  ihave %hhₛ := ghost_map_lookup $$ Hs Hps
  imod ghost_map_delete $$ Ht Hpt with Ht
  imod ghost_map_delete $$ Hs Hps with Hs
  rw [partialMap_delete, partialMap_delete]
  imodintro
  isplitr [Hsim Htag]
  rotate_left
  · isplitl [Hsim Htag]
    · iapply Hsim $$ Htag
    · iapply bigSepL2_nil.mpr
      itrivial
  iexists Mc, Mt, Mₜ.erase (t, l₀.1), Mₛ.erase (t, l₀.1)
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
    refine ⟨hlt, ?_⟩
    dsimp only [σₛ']
    by_cases he : l'.1 = l₀.1
    · rw [he, Std.ExtTreeMap.getElem?_erase_self]
      trivial
    · rw [lookup_erase_ne he, ← (apply_within_trees_lookup _ _ _ _ has).2 _ (Ne.symm he)]
      exact hdis
  isplitl [Hpub]
  · iapply pubCidInterp_preserve_sub $$ Hpub
    · exact fun _ h => h
    · exact fun _ h => h
    · rfl
    · rfl
  isplit
  · unfold stateRel pubLoc
    icases Hrel with ⟨-, -, -, -, -, Hloc⟩
    dsimp only [σₛ']
    isplit
    · exact pure_intro (InvAccessors.freeMem_dom σₛ σₜ l₀ sz hd)
    isplit
    · exact pure_intro (trees_equal_delete _ _ _ _ _ htrees')
    isplit
    · exact pure_intro hsnp
    isplit
    · exact pure_intro hsnc
    isplit
    · exact pure_intro hscs
    iintro %l %hh
    obtain ⟨sc, hsc⟩ := Option.isSome_iff_exists.mp hh
    rcases freeMem_lookup_case l l₀ sz σₜ.shp with ⟨hne, hft⟩|⟨i, _, rfl, hm⟩
    case inr => rw [hm] at hsc; contradiction
    rw [hft] at hsc
    have hold := Option.isSome_iff_exists.mpr ⟨_, hsc⟩
    icases Hloc $$ %l %hold with ⟨Hpl|%hp⟩
    · ileft
      iintro %scₜ %hlu
      rw [hft, hsc] at hlu
      cases hlu
      icases Hpl $$ %sc %hsc with ⟨%scₛ, %hlu', Hsc⟩
      iexists scₛ
      iframe Hsc
      ipureintro
      rcases freeMem_lookup_case l l₀ sz σₛ.shp with ⟨_, hfs⟩|⟨i, hi, he, _⟩
      · rw [hfs, hlu']
      · exact (hne i hi he).elim
    · iright
      ipureintro
      obtain ⟨tg, tk, hk, hv, hp⟩ := hp
      refine ⟨tg, tk, hk, ?_, hp⟩
      dsimp only [heapletLookup] at hv ⊢
      rw [lookup_erase_ne]
      · exact hv
      intro heq
      have hb := (Prod.mk.inj heq).2
      change Block × Int at l l₀
      have hx : l = l₀ +ₗ (l.2 - l₀.2) := by
        refine Prod.ext ?_ ?_
        · exact hb
        · dsimp [shiftLoc, Loc']; omega
      have hbnd := hdt (l.2 - l₀.2)
      rw [← hx, hsc] at hbnd
      have hbnd' := hbnd.mp rfl
      exact hne (l.2 - l₀.2).toNat (by omega) (by rw [Int.toNat_of_nonneg hbnd'.1]; exact hx)
  isplit
  · exact pure_intro (local_free_calls (l := l₀) hwt hc htk hit hat)
  isplit
  · exact pure_intro (local_free_tags (l := l₀) hwt hws hct hcs hat has htag)
  isplit
  · exact pure_intro (base_step_wf hs hws)
  · exact pure_intro (base_step_wf ht hwt)

end Lifting

end Simuliris.TreeBorrows
