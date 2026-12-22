/-
Copyright (c) Iris developers and Simuliris developers
Released under the BSD 3-Clause license as described in LICENSE.
Port of simuliris/theories/tree_borrows/step_laws/steps_prot.v at 669e5f6.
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
import Simuliris.TreeBorrows.TreesEqual.TreesEqualAsymmetricProt
import Simuliris.TreeBorrows.TreesEqual.TreesEqualTransitivity
import Simuliris.TreeBorrows.TreesEqual.TreesEqualPreservedByAccessBase

/-! Simulation laws for one-sided accesses to protected heaplets. -/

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

private theorem protected_range {σ : State} {t : Tag} {l : Loc} {tk : TagKind}
    {it : Item} {tr : Tree Item} {vs : Value}
    (ho : ∀ i : Nat, i < vs.length →
      BorStateOwnOn (l +ₗ i) t tk σ it tr ∧ σ.shp[l +ₗ i]? = vs[i]?) :
    ∀ z, Range'Contains (l.2, vs.length) z → BorStateOwnOn (l.1, z) t tk σ it tr := by
  intro z hz
  dsimp [Range'Contains, Loc'] at hz
  let n := (z - l.2).toNat
  have hn : n < vs.length := by dsimp [n, Loc']; omega
  have he : (l.1, z) = l +ₗ n := by
    dsimp [shiftLoc, n, Loc']
    exact Prod.ext rfl (by dsimp; omega)
  rw [he]
  exact (ho n hn).1

@[rocq_alias simuliris.tree_borrows.step_laws.steps_prot.target_copy_protected]
theorem target_copy_protected (vₜ vrd : Value) (sz : Nat) (lhl lrd : Loc) (t : Tag)
    (Ψ : Expr → IProp GF) (c : CallId) (tk : TagKind) (M : CallSet)
    (L : GMap Loc LogicalProtector) (hne : sz ≠ 0)
    (hr : readRange lrd.2 sz (listToHeaplet vₜ lhl.2) = some vrd) (hb : lhl.1 = lrd.1)
    (hL : ∀ off, Range'Contains (lrd.2, sz) off →
      ∃ ae, L[(lrd.1, off)]? = some (.ensuringAccess ae)) (hM : M[t]? = some L) :
    ⊢ c @@ M -∗ t $$ᵏ tk -∗ lhl ↦t∗[tk]{t} vₜ -∗
      (lhl ↦t∗[tk]{t} vₜ -∗ t $$ᵏ tk -∗ c @@ M -∗ targetRed (Λ := borLang) (.val vrd) Ψ) -∗
      targetRed (Λ := borLang) (.copy (.place lrd t sz)) Ψ := by
  iintro Hcall Htk Hp Hsim
  have hlen := read_range_length _ _ _ _ _ hr
  subst sz
  iapply targetRed_lift_base_step (Λ := borLang)
  dsimp only [stateInterp, sborGS_simulirisGS]
  iintro %Pₜ %σₜ %Pₛ %σₛ %pool ⟨HPt, HPs, Hbor⟩
  ihave %hp := borInterp_get_pure $$ Hbor
  obtain ⟨htrees, hsnp, hsnc, hscs, hws, hwt, hd⟩ := hp
  imodintro
  unfold borInterp
  icases Hbor with ⟨%Mc, %Mt, %Mₜ, %Mₛ, Hbor⟩
  icases bor_interp_readN_target_protected σₜ σₛ Mc Mt Mₜ Mₛ t lrd lhl tk vrd.length
    vₜ vrd L M c hr hb hL hM hne $$ Hbor Hcall Hp Htk with ⟨%it, %tr, %ho⟩
  obtain ⟨htr, hl, hprot, hown⟩ := ho
  have hread := read_range_list_to_heaplet_read_memory_strict lhl lrd _ _ _ σₜ.shp hr hb
    (fun i hi => (hown i hi).2)
  have hrange := protected_range hown
  obtain ⟨hct, ts, ha⟩ := bor_state_own_enables_read false (lrd.2, vrd.length) σₜ lrd.1 tk t hwt
    (fun z hz => ⟨it, tr, hl, htr, hrange z hz⟩) hne
  isplitr
  · exact pure_intro ⟨_, _, _, copy_base_step' Pₜ σₜ lrd t _ _ _ hwt hct hread ha⟩
  iintro %e' %efs %σ₀ %ht
  obtain ⟨rfl, ts₀, v₀, rfl, rfl, hr₀, hpos⟩ := head_copy_inv _ _ _ _ _ _ _ _ ht
  obtain ⟨_, ha₀, _⟩ := hpos.resolve_right (fun h => hne h.1)
  have he := Option.some.inj (ha₀.symm.trans ha)
  have hv := Option.some.inj (hr₀.symm.trans hread)
  subst ts₀ v₀
  have htrees' : TreesEqual σₛ.scs .forwards σₛ.strs ts := by
    refine trees_equal_trans _ _ _ _ (by rw [hscs]; exact hwt.treeNotDisabled)
      hws.treeUnq hwt.treeUnq hws.treeMoreActive hwt.treeMoreActive hws.treeNoActiveCousins
      (by rw [hscs]; exact hwt.treeNoActiveCousins) htrees ?_
    rw [hscs]
    refine apply_within_trees_lift _ _ _ _ _ _ hwt.treeUnq ha ?_
    intro tr₀ tr' ht₀ _ ha'
    have hte := Option.some.inj (ht₀.symm.trans htr)
    subst tr₀
    exact tree_equal_asymmetric_read_protected _ _ (hwt.treeUnq.1 _ _ htr) hl hprot
      (asymmetric_read_prot_pre_from_bor_state_own _ _ _ _ _ _ _ hwt htr hl hrange) ha'
  unfold borInterpInner borAuth
  icases Hbor with ⟨⟨Hc, Hta, Ht, Hs⟩, Htaint, Hpub, #Hrel, %hc, %htag, -, -⟩
  dsimp only [tagToken, arrayTagTarget, arrayTag, callSetToken, callSetIs]
  ihave %hkind := tkmap_lookup $$ Hta Htk
  ihave %hh := ghost_map_lookup $$ Ht Hp
  ihave %hcall := ghost_map_lookup $$ Hc Hcall
  imodintro
  isplitr
  · exact pure_intro rfl
  isplitr [Hp Htk Hcall Hsim]
  rotate_left
  · iapply Hsim $$ Hp Htk Hcall
  iframe HPt HPs
  iexists Mc, Mt, Mₜ, Mₛ
  iframe Hc Hta Ht Hs
  isplitl [Htaint]
  · iexact Htaint
  isplitl [Hpub]
  · iapply pubCidInterp_preserve_sub $$ Hpub
    · exact fun _ h => h
    · exact fun _ h => h
    · rfl
    · rfl
  isplit
  · rw [stateRel.eq_def (GF := GF) scRel Mt Mₜ Mc { σₜ with strs := ts } σₛ]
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
    iintro %l %hx
    ihave Hpl := stateRel_pub_or_priv scRel Mt Mₜ Mc σₜ σₛ l $$ %hx Hrel
    dsimp only [pubLoc]
    iexact Hpl
  isplit
  · exact pure_intro (access_call_interp σₜ ts _ .read lrd t _ _ _ hwt ha hc)
  isplit
  · ipureintro
    refine ⟨?_, htag.2⟩
    intro tg tk' htk
    obtain ⟨hvt, hvs, hloc, hctrlₜ, hctrlₛ, hag⟩ := htag.1 tg tk' htk
    refine ⟨hvt, hvs, hloc, ?_, hctrlₛ, hag⟩
    intro l sc hx
    exact loc_controlled_read_preserved_everywhere l sc σₜ _ _ _ _ t tg tk' false
      ha rfl rfl hwt hct (hctrlₜ l sc hx)
  isplit
  · exact pure_intro hws
  · exact pure_intro (base_step_wf ht hwt)

@[rocq_alias simuliris.tree_borrows.step_laws.steps_prot.source_copy_protected]
theorem source_copy_protected (vₛ vrd : Value) (sz : Nat) (lhl lrd : Loc) (t : Tag)
    (π : ThreadId) (Ψ : Expr → IProp GF) (c : CallId) (tk : TagKind) (M : CallSet)
    (L : GMap Loc LogicalProtector) (hne : sz ≠ 0)
    (hr : readRange lrd.2 sz (listToHeaplet vₛ lhl.2) = some vrd) (hb : lhl.1 = lrd.1)
    (hL : ∀ off, Range'Contains (lrd.2, sz) off →
      ∃ ae, L[(lrd.1, off)]? = some (.ensuringAccess ae)) (hM : M[t]? = some L) :
    ⊢ c @@ M -∗ t $$ᵏ tk -∗ lhl ↦s∗[tk]{t} vₛ -∗
      (lhl ↦s∗[tk]{t} vₛ -∗ t $$ᵏ tk -∗ c @@ M -∗ sourceRed (Λ := borLang) (.val vrd) π Ψ) -∗
      sourceRed (Λ := borLang) (.copy (.place lrd t sz)) π Ψ := by
  iintro Hcall Htk Hp Hsim
  have hlen := read_range_length _ _ _ _ _ hr
  subst sz
  iapply sourceRed_lift_base_step (Λ := borLang)
  dsimp only [stateInterp, sborGS_simulirisGS]
  iintro %Pₜ %σₜ %Pₛ %σₛ %pool %K ⟨⟨HPt, HPs, Hbor⟩, -⟩
  ihave %hp := borInterp_get_pure $$ Hbor
  obtain ⟨htrees, hsnp, hsnc, hscs, hws, hwt, hd⟩ := hp
  imodintro
  unfold borInterp
  icases Hbor with ⟨%Mc, %Mt, %Mₜ, %Mₛ, Hbor⟩
  icases bor_interp_readN_source_protected σₜ σₛ Mc Mt Mₜ Mₛ t lrd lhl tk vrd.length
    vₛ vrd L M c hr hb hL hM hne $$ Hbor Hcall Hp Htk with ⟨%it, %tr, %ho⟩
  obtain ⟨htr, hl, hprot, hown⟩ := ho
  have hread := read_range_list_to_heaplet_read_memory_strict lhl lrd _ _ _ σₛ.shp hr hb
    (fun i hi => (hown i hi).2)
  have hrange := protected_range hown
  obtain ⟨hct, ts, ha⟩ := bor_state_own_enables_read false (lrd.2, vrd.length) σₛ lrd.1 tk t hws
    (fun z hz => ⟨it, tr, hl, htr, hrange z hz⟩) hne
  let σ' : State := { σₛ with strs := ts }
  have hs : BaseStep Pₛ (.copy (.place lrd t vrd.length)) σₛ (.val vrd) σ' [] :=
    copy_base_step' Pₛ σₛ lrd t _ _ _ hws hct hread ha
  iexists Expr.val vrd, σ'
  isplitr
  · exact pure_intro hs
  have htrees' : TreesEqual σₛ.scs .forwards ts σₜ.strs := by
    have hw' := base_step_wf hs hws
    refine trees_equal_trans _ _ _ _ hws.treeNotDisabled hw'.treeUnq hws.treeUnq
      hw'.treeMoreActive hws.treeMoreActive hw'.treeNoActiveCousins hws.treeNoActiveCousins
      (trees_equal_sym _ (d := .backwards) _ _ ?_) htrees
    refine apply_within_trees_lift _ _ _ _ _ _ hws.treeUnq ha ?_
    intro tr₀ tr' ht₀ _ ha'
    have hte := Option.some.inj (ht₀.symm.trans htr)
    subst tr₀
    exact tree_equal_asymmetric_read_protected _ _ (hws.treeUnq.1 _ _ htr) hl hprot
      (asymmetric_read_prot_pre_from_bor_state_own _ _ _ _ _ _ _ hws htr hl hrange) ha'
  unfold borInterpInner borAuth
  icases Hbor with ⟨⟨Hc, Hta, Ht, Hs⟩, Htaint, Hpub, #Hrel, %hc, %htag, -, -⟩
  dsimp only [tagToken, arrayTagSource, arrayTag, callSetToken, callSetIs]
  ihave %hkind := tkmap_lookup $$ Hta Htk
  ihave %hh := ghost_map_lookup $$ Hs Hp
  ihave %hcall := ghost_map_lookup $$ Hc Hcall
  imodintro
  isplitr [Hp Htk Hcall Hsim]
  rotate_left
  · iapply Hsim $$ Hp Htk Hcall
  iframe HPt HPs
  iexists Mc, Mt, Mₜ, Mₛ
  iframe Hc Hta Ht Hs
  isplitl [Htaint]
  · unfold tagTaintedInterp
    icases Htaint with ⟨%M', Hm, Hdis⟩
    iexists M'
    iframe Hm
    iintro %tg' %l' %hl'
    icases Hdis $$ %tg' %l' %hl' with ⟨Htaint, %hd'⟩
    iframe Htaint
    ipureintro
    exact disabled_tag_tree_apply_access_irreversible _ (b := false) (k := .read)
      (r := (lrd.2, vrd.length)) hd' hct hws.treeUnq ha
  isplitl [Hpub]
  · iapply pubCidInterp_preserve_sub $$ Hpub
    · exact fun _ h => h
    · exact fun _ h => h
    · rfl
    · rfl
  isplit
  · rw [stateRel.eq_def (GF := GF) scRel Mt Mₜ Mc σₜ σ']
    dsimp only [σ']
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
    iintro %l %hx
    ihave Hpl := stateRel_pub_or_priv scRel Mt Mₜ Mc σₜ σₛ l $$ %hx Hrel
    dsimp only [pubLoc]
    iexact Hpl
  isplit
  · exact pure_intro hc
  isplit
  · ipureintro
    refine ⟨?_, htag.2⟩
    intro tg tk' htk
    obtain ⟨hvt, hvs, hloc, hctrlₜ, hctrlₛ, hag⟩ := htag.1 tg tk' htk
    refine ⟨hvt, hvs, hloc, hctrlₜ, ?_, hag⟩
    intro l sc hx
    exact loc_controlled_read_preserved_everywhere l sc σₛ _ _ _ _ t tg tk' false
      ha rfl rfl hws hct (hctrlₛ l sc hx)
  isplit
  · exact pure_intro (base_step_wf hs hws)
  · exact pure_intro hwt

section ProtectedWrite

private abbrev afterWrite (σ : State) (ts : Trees) (l : Loc) (v : Value) : State :=
  { σ with shp := writeMem l v σ.shp, strs := ts }

private structure ProtectedWrite (σ : State) (ts : Trees) (lhl lrd : Loc) (v vwr v' : Value)
    (t : Tag) : Prop where
  wf : StateWf σ
  block : lhl.1 = lrd.1
  len : v.length = v'.length
  write : writeRange lhl.2 lrd.2 vwr v = some v'
  access : applyWithinTrees (memoryAccess .write σ.scs t (lrd.2, vwr.length)) lrd.1 σ.strs =
    some ts
  contains : TreesContain t σ.strs lrd.1

variable {σ σₜ σₛ : State} {ts : Trees} {lhl lrd : Loc} {v vwr v' : Value} {t : Tag}
  {Mc : CallMap} {Mt : TagMap} {H Mₜ Mₛ : TaggedHeap}

private theorem ProtectedWrite.control (h : ProtectedWrite σ ts lhl lrd v vwr v' t)
    {tg : Tag} {tk : TagKind} (ht : Mt[t]? = some (.unq .act, ())) (hk : Mt[tg]? = some (tk, ()))
    (hh : H[(t, lhl.1)]? = some (listToHeaplet v lhl.2))
    (hctrl : ∀ x sc, heapletLookup H (tg, x) = some sc → LocControlled x tg tk sc σ)
    (x : Loc) (sc : Scalar)
    (hbind : heapletLookup (H.insert (t, lhl.1) (listToHeaplet v' lhl.2)) (tg, x) = some sc) :
    LocControlled x tg tk sc (afterWrite σ ts lrd vwr) := by
  dsimp only [heapletLookup] at hbind
  obtain ⟨m, hm, hx⟩ := Option.bind_eq_some_iff.mp hbind
  rcases lookup_insert_some.mp hm with ⟨he, rfl⟩ | ⟨hne, hold⟩
  · obtain ⟨rfl, hb⟩ := Prod.mk.inj he
    have htk := (Prod.mk.inj (Option.some.inj (hk.symm.trans ht))).1
    subst tk
    have ho : ∃ old, heapletLookup H (tg, x) = some old := by
      dsimp only [heapletLookup]
      rw [hb, hh, Option.bind_some, ← Option.isSome_iff_exists, ← mem_dom,
        list_to_heaplet_dom_1 _ _ _ h.len, mem_dom]
      exact Option.isSome_iff_exists.mpr ⟨_, hx⟩
    obtain ⟨old, ho⟩ := ho
    have hc := hctrl _ _ ho
    obtain ⟨base, hv, hstart, hbound⟩ := write_range_to_list_is_Some _ _ _ _ _ h.write
    have hlookup := list_to_heaplet_lookup_Some _ _ _ _ hx
    let n := (x.2 - lhl.2).toNat
    have hn : x.2 = lhl.2 + n := by dsimp [n, Loc'] at *; omega
    rw [hn, list_to_heaplet_nth, ← hv] at hx
    obtain ⟨hin, hout⟩ := write_range_to_list_lookup_inv _ _ _ _ _ hx
    by_cases hr : lrd.2 ≤ x.2 ∧ x.2 < lrd.2 + vwr.length
    · refine loc_controlled_write_becomes_active x sc σ _ _ _ _ _ vwr old .act h.access
        rfl rfl h.wf (hb.trans h.block) rfl h.contains ?_ hc
      have heq : x.2 = lrd.2 + (↑(n - base) : Int) := by dsimp [Loc'] at *; omega
      rw [heq, list_to_heaplet_nth]
      exact (hin (by dsimp [Loc'] at *; omega)).symm
    · have heq : old = sc := by
        dsimp only [heapletLookup] at ho
        rw [hb, hh, Option.bind_some, hn, list_to_heaplet_nth] at ho
        exact Option.some.inj (ho.symm.trans (hout (by dsimp [Loc'] at *; omega)).symm)
      subst old
      have hxout := fun z : x.1 = lrd.1 ∧ lrd.2 ≤ x.2 ∧ x.2 < lrd.2 + vwr.length => hr z.2
      exact loc_controlled_access_outside x _ _ σ.scs σ _ .write _ _ _ tg tg false h.access
        (writeMem_lookup_outside _ _ _ _ hxout).symm rfl h.wf hxout hc
  · have hc := hctrl x sc (by dsimp only [heapletLookup]; rw [hold]; exact hx)
    by_cases hin : x.1 = lrd.1 ∧ lrd.2 ≤ x.2 ∧ x.2 < lrd.2 + vwr.length
    · intro hp
      exact loc_controlled_write_invalidates_others x sc σ (afterWrite σ ts lrd vwr) _ _ _ t tg tk _
        h.access rfl h.wf hin.1 hin.2 (fun he => hne (Prod.ext he.symm (hin.1.trans h.block.symm)))
        h.contains hc hp
    · exact loc_controlled_access_outside x _ _ σ.scs σ _ .write _ _ _ t tg false h.access
        (writeMem_lookup_outside _ _ _ _ hin).symm rfl h.wf hin hc

private theorem protected_write_nonempty {tg : Tag}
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

private theorem protected_write_dom {b : Block} {m m' : Heaplet}
    (hh : H[(t, b)]? = some m) :
    dom (H.insert (t, b) m') = dom H := by
  apply Std.ExtTreeSet.ext_mem
  intro k
  rw [mem_dom, lookup_insert_isSome', mem_dom]
  exact ⟨fun h => h.elim (fun he => he.symm ▸ Option.isSome_iff_exists.mpr ⟨_, hh⟩) id, Or.inr⟩

private theorem ProtectedWrite.refresh (h : ProtectedWrite σ ts lhl lrd v vwr v' t)
    (hh : H[(t, lhl.1)]? = some (listToHeaplet v lhl.2)) (tg : Tag) (x : Loc)
    (hv : (heapletLookup H (tg, x)).isSome) :
    (heapletLookup (H.insert (t, lhl.1) (listToHeaplet v' lhl.2)) (tg, x)).isSome := by
  dsimp only [heapletLookup] at hv ⊢
  by_cases he : (tg, x.1) = (t, lhl.1)
  · rw [he, Std.ExtTreeMap.getElem?_insert_self, Option.bind_some]
    cases hx : (listToHeaplet v' lhl.2)[x.2]? with
    | some => rfl
    | none =>
      rw [he, hh, Option.bind_some] at hv
      obtain ⟨sc, hsc⟩ := Option.isSome_iff_exists.mp hv
      have hbound := list_to_heaplet_lookup_Some _ _ _ _ hsc
      rw [h.len] at hbound
      exact (list_to_heaplet_lookup_None _ _ _ hx hbound).elim
  · rw [lookup_insert_ne he]
    exact hv

private theorem ProtectedWrite.target_calls (h : ProtectedWrite σₜ ts lhl lrd v vwr v' t)
    (hh : Mₜ[(t, lhl.1)]? = some (listToHeaplet v lhl.2))
    (hc : CallSetInterp (TagIsUnq Mt Mₜ) Mc σₜ) :
    CallSetInterp (TagIsUnq Mt (Mₜ.insert (t, lhl.1) (listToHeaplet v' lhl.2))) Mc
      (afterWrite σₜ ts lrd vwr) := by
  refine ⟨?_, hc.2⟩
  intro c M hm
  obtain ⟨hin, hp⟩ := hc.1 _ _ hm
  refine ⟨hin, ?_⟩
  intro tg L hl
  obtain ⟨hv, hp⟩ := hp _ _ hl
  refine ⟨hv, ?_⟩
  intro x ps hx
  refine tag_protected_preserved_by_access _ _ _ _ _ _ _ .write _ _ _ false _ _
    h.wf.treeUnq h.access hin (tag_protected_for_mono _ _ _ _ _ _ _ ?_ (hp x ps hx))
  rintro y it _ _ _ ⟨k, hk, hh'⟩
  exact ⟨k, hk, h.refresh hh _ _ hh'⟩

private theorem ProtectedWrite.target_tags (h : ProtectedWrite σₜ ts lhl lrd v vwr v' t)
    (ht : Mt[t]? = some (.unq .act, ())) (hh : Mₜ[(t, lhl.1)]? = some (listToHeaplet v lhl.2))
    (htag : TagInterp Mt Mₜ Mₛ σₜ σₛ) :
    TagInterp Mt (Mₜ.insert (t, lhl.1) (listToHeaplet v' lhl.2)) Mₛ (afterWrite σₜ ts lrd vwr) σₛ := by
  obtain ⟨htag, htd, hsd, hut, hus⟩ := htag
  refine ⟨?_, ?_, hsd, ?_, hus⟩
  · intro tg tk hk
    obtain ⟨hvt, hvs, hloc, hct, hcs, hag⟩ := htag _ _ hk
    refine ⟨hvt, hvs, ?_, h.control ht hk hh hct, hcs,
      dom_agree_on_tag_target_insert_same_dom _ _ _ _ _ _ _ hh (list_to_heaplet_dom_1 _ _ _ h.len) hag⟩
    intro he
    obtain ⟨hl₁, hl₂⟩ := hloc he
    exact ⟨protected_write_nonempty (lhl := lhl) h.len hh hl₁, hl₂⟩
  · intro tg b hd
    rw [← mem_dom, protected_write_dom hh, mem_dom] at hd
    exact htd _ _ hd
  · unfold DomUniquePerTag
    rw [protected_write_dom hh]
    exact hut

private theorem ProtectedWrite.source_tags (h : ProtectedWrite σₛ ts lhl lrd v vwr v' t)
    (ht : Mt[t]? = some (.unq .act, ())) (hh : Mₛ[(t, lhl.1)]? = some (listToHeaplet v lhl.2))
    (htag : TagInterp Mt Mₜ Mₛ σₜ σₛ) :
    TagInterp Mt Mₜ (Mₛ.insert (t, lhl.1) (listToHeaplet v' lhl.2)) σₜ (afterWrite σₛ ts lrd vwr) := by
  obtain ⟨htag, htd, hsd, hut, hus⟩ := htag
  refine ⟨?_, htd, ?_, hut, ?_⟩
  · intro tg tk hk
    obtain ⟨hvt, hvs, hloc, hct, hcs, hag⟩ := htag _ _ hk
    refine ⟨hvt, hvs, ?_, hct, h.control ht hk hh hcs,
      dom_agree_on_tag_source_insert_same_dom _ _ _ _ _ _ _ hh (list_to_heaplet_dom_1 _ _ _ h.len) hag⟩
    intro he
    obtain ⟨hl₁, hl₂⟩ := hloc he
    exact ⟨hl₁, protected_write_nonempty (lhl := lhl) h.len hh hl₂⟩
  · intro tg b hd
    rw [← mem_dom, protected_write_dom hh, mem_dom] at hd
    exact hsd _ _ hd
  · unfold DomUniquePerTag
    rw [protected_write_dom hh]
    exact hus

end ProtectedWrite

@[rocq_alias simuliris.tree_borrows.step_laws.steps_prot.target_write_protected_active]
theorem target_write_protected_active (vₜ vwr : Value) (sz : Nat) (lhl lrd : Loc) (vₜ' : Value)
    (t : Tag) (Ψ : Expr → IProp GF) (c : CallId) (M : CallSet)
    (L : GMap Loc LogicalProtector) (hne : sz ≠ 0)
    (hw : writeRange lhl.2 lrd.2 vwr vₜ = some vₜ') (hb : lhl.1 = lrd.1)
    (hlen : sz = vwr.length)
    (hL : ∀ off, Range'Contains (lrd.2, sz) off →
      ∃ ae, L[(lrd.1, off)]? = some (.ensuringAccess ae)) (hM : M[t]? = some L) :
    ⊢ c @@ M -∗ t $$ᵏ .unq .act -∗ lhl ↦t∗[.unq .act]{t} vₜ -∗
      (lhl ↦t∗[.unq .act]{t} vₜ' -∗ t $$ᵏ .unq .act -∗ c @@ M -∗
        targetRed (Λ := borLang) (.val [.poison]) Ψ) -∗
      targetRed (Λ := borLang) (.write (.place lrd t sz) (.val vwr)) Ψ := by
  iintro Hcall Htk Hp Hsim
  have hlength := write_range_same_length _ _ _ _ _ hw
  subst sz
  have hv := Option.isSome_iff_exists.mpr ⟨_, hw⟩
  obtain ⟨vold, hr⟩ := Option.isSome_iff_exists.mp (write_range_is_Some_read_range _ _ _ _ hv)
  have hold := read_range_length _ _ _ _ _ hr
  iapply targetRed_lift_base_step (Λ := borLang)
  dsimp only [stateInterp, sborGS_simulirisGS]
  iintro %Pₜ %σₜ %Pₛ %σₛ %pool ⟨HPt, HPs, Hbor⟩
  ihave %hp := borInterp_get_pure $$ Hbor
  obtain ⟨htrees, hsnp, hsnc, hscs, hws, hwt, hd⟩ := hp
  imodintro
  unfold borInterp
  icases Hbor with ⟨%Mc, %Mt, %Mₜ, %Mₛ, Hbor⟩
  icases bor_interp_readN_target_protected σₜ σₛ Mc Mt Mₜ Mₛ t lrd lhl (.unq .act) vwr.length
    vₜ vold L M c hr hb hL hM (by omega) $$ Hbor Hcall Hp Htk with ⟨%it, %tr, %ho⟩
  obtain ⟨htr, hl, hprot, hown⟩ := ho
  have hvalid : ∀ n : Nat, n < vwr.length → σₜ.shp[lrd +ₗ n]?.isSome := by
    intro n hn
    have hi : n < vold.length := by omega
    rw [(hown n hi).2, List.getElem?_eq_getElem hi]
    rfl
  obtain ⟨hp', rfl, hvalues⟩ := write_range_write_memory_smaller lhl lrd _ _ _ _ hw hb hvalid
  have hbnd := (write_range_valid_iff _ _ _ _).mpr hv
  have hrange := protected_range hown
  rw [hold] at hrange
  obtain ⟨ts, ha⟩ := bor_state_own_unq_act_enables_write false (lrd.2, vwr.length) σₜ lrd.1 t it
    hwt (fun z hz => ⟨it, tr, hl, htr, hrange z hz⟩) ⟨tr, htr, hl⟩ hprot
  have hdom : ∀ n : Nat, n < vwr.length → lrd +ₗ n ∈ dom σₜ.shp :=
    fun n hn => mem_dom.mpr (hvalid n hn)
  have hct : TreesContain t σₜ.strs lrd.1 := by
    unfold TreesContain TreesAtBlock
    rw [htr]
    exact hl.1
  have h : ProtectedWrite σₜ ts lhl lrd vₜ vwr vₜ' t := ⟨hwt, hb, hlength, hw, ha, hct⟩
  have ht : BaseStep Pₜ (.write (.place lrd t vwr.length) (.val vwr)) σₜ
      (.val [.poison]) (afterWrite σₜ ts lrd vwr) [] :=
    write_base_step' Pₜ σₜ lrd t _ _ _ rfl hdom hct ha
  have htrees' : TreesEqual σₛ.scs .forwards σₛ.strs ts := by
    refine trees_equal_trans _ _ _ _ (by rw [hscs]; exact hwt.treeNotDisabled)
      hws.treeUnq hwt.treeUnq hws.treeMoreActive hwt.treeMoreActive hws.treeNoActiveCousins
      (by rw [hscs]; exact hwt.treeNoActiveCousins) htrees ?_
    rw [hscs]
    refine apply_within_trees_lift _ _ _ _ _ _ hwt.treeUnq ha ?_
    intro tr₀ tr' ht₀ _ ha'
    have hte := Option.some.inj (ht₀.symm.trans htr)
    subst tr₀
    exact tree_equal_asymmetric_write_protected _ (hwt.treeUnq.1 _ _ htr) hl hprot
      (asymmetric_write_prot_pre_from_bor_state_own_unq _ _ _ _ _ _ hwt htr hl hprot hrange) ha'
  isplitr
  · exact pure_intro ⟨_, _, _, ht⟩
  iintro %e' %efs %σ' %hstep
  obtain ⟨ts₀, rfl, rfl, rfl, _, _, hcase⟩ := head_write_inv _ _ _ _ _ _ _ _ _ hstep
  obtain ⟨_, ha₀, _⟩ := hcase.resolve_right (fun h => hne h.1)
  have he := Option.some.inj (ha₀.symm.trans ha)
  subst ts₀
  unfold borInterpInner borAuth
  icases Hbor with ⟨⟨Hc, Hta, Ht, Hs⟩, Htaint, Hpub, #Hrel, %hc, %htag, -, -⟩
  dsimp only [tagToken, arrayTagTarget, arrayTag, tkToFrac, callSetToken, callSetIs]
  ihave %hkind := tkmap_lookup $$ Hta Htk
  ihave %hh := ghost_map_lookup $$ Ht Hp
  ihave %hcall := ghost_map_lookup $$ Hc Hcall
  change Mₜ[(t, lhl.1)]? = some (listToHeaplet vₜ lhl.2) at hh
  change Mc[c]? = some M at hcall
  imod ghost_map_update (listToHeaplet vₜ' lhl.2) $$ Ht Hp with ⟨Ht, Hp⟩
  rw [partialMap_insert]
  imodintro
  isplitr
  · exact pure_intro rfl
  isplitr [Hp Htk Hcall Hsim]
  rotate_left
  · iapply Hsim $$ Hp Htk Hcall
  iframe HPt HPs
  iexists Mc, Mt, Mₜ.insert (t, lhl.1) (listToHeaplet vₜ' lhl.2), Mₛ
  iframe Hc Hta Ht Hs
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
    · exact pure_intro (h.target_tags hkind hh htag)
    isplit
    · exact pure_intro hws
    · exact pure_intro (base_step_wf hstep hwt)
  unfold stateRel
  icases Hrel with ⟨-, -, -, -, -, Hloc⟩
  isplit
  · ipureintro
    dsimp only [afterWrite]
    rw [writeMem_dom_sane _ _ _ hdom]
    exact hd
  isplit
  · exact pure_intro htrees'
  isplit
  · exact pure_intro hsnp
  isplit
  · exact pure_intro hsnc
  isplit
  · exact pure_intro hscs
  iintro %x %hx
  by_cases hin : x.1 = lrd.1 ∧ lrd.2 ≤ x.2 ∧ x.2 < lrd.2 + vwr.length
  · iright
    ipureintro
    obtain ⟨ae, ha'⟩ := hL x.2 hin.2
    have heq : (lrd.1, x.2) = x := Prod.ext hin.1.symm rfl
    rw [heq] at ha'
    refine ⟨t, .unq .act, hkind, ?_, .inr ⟨c, ae, rfl, M, hcall, L, hM, ha'⟩⟩
    dsimp only [heapletLookup]
    rw [hin.1, ← hb, Std.ExtTreeMap.getElem?_insert_self, Option.bind_some]
    cases he : (listToHeaplet vₜ' lhl.2)[x.2]? with
    | some => rfl
    | none =>
      exfalso
      apply list_to_heaplet_lookup_None _ _ _ he
      dsimp [Loc'] at hin hbnd ⊢
      omega
  have hx' : σₜ.shp[x]?.isSome := by
    rw [← mem_dom, ← writeMem_dom_sane _ _ _ hdom, mem_dom]
    exact hx
  icases Hloc $$ %x %hx' with ⟨Hpl|%hpriv⟩
  · ileft
    unfold pubLoc
    iintro %sc %hsc
    iapply Hpl $$ %sc
    ipureintro
    exact (writeMem_lookup_outside _ _ _ _ hin).symm.trans hsc
  iright
  ipureintro
  obtain ⟨tg, tk, hk, hhl, hp⟩ := hpriv
  exact ⟨tg, tk, hk, h.refresh hh tg x hhl, hp⟩

@[rocq_alias simuliris.tree_borrows.step_laws.steps_prot.source_write_protected_active]
theorem source_write_protected_active (vₛ vwr : Value) (sz : Nat) (lhl lrd : Loc) (vₛ' : Value)
    (t : Tag) (π : ThreadId) (Ψ : Expr → IProp GF) (c : CallId) (M : CallSet)
    (L : GMap Loc LogicalProtector) (hne : sz ≠ 0)
    (hw : writeRange lhl.2 lrd.2 vwr vₛ = some vₛ') (hb : lhl.1 = lrd.1)
    (hlen : sz = vwr.length)
    (hL : ∀ off, Range'Contains (lrd.2, sz) off →
      ∃ ae, L[(lrd.1, off)]? = some (.ensuringAccess ae)) (hM : M[t]? = some L) :
    ⊢ c @@ M -∗ t $$ᵏ .unq .act -∗ lhl ↦s∗[.unq .act]{t} vₛ -∗
      (lhl ↦s∗[.unq .act]{t} vₛ' -∗ t $$ᵏ .unq .act -∗ c @@ M -∗
        sourceRed (Λ := borLang) (.val [.poison]) π Ψ) -∗
      sourceRed (Λ := borLang) (.write (.place lrd t sz) (.val vwr)) π Ψ := by
  iintro Hcall Htk Hp Hsim
  have hlength := write_range_same_length _ _ _ _ _ hw
  subst sz
  have hv := Option.isSome_iff_exists.mpr ⟨_, hw⟩
  obtain ⟨vold, hr⟩ := Option.isSome_iff_exists.mp (write_range_is_Some_read_range _ _ _ _ hv)
  have hold := read_range_length _ _ _ _ _ hr
  iapply sourceRed_lift_base_step (Λ := borLang)
  dsimp only [stateInterp, sborGS_simulirisGS]
  iintro %Pₜ %σₜ %Pₛ %σₛ %pool %K ⟨⟨HPt, HPs, Hbor⟩, -⟩
  ihave %hp := borInterp_get_pure $$ Hbor
  obtain ⟨htrees, hsnp, hsnc, hscs, hws, hwt, hd⟩ := hp
  imodintro
  unfold borInterp
  icases Hbor with ⟨%Mc, %Mt, %Mₜ, %Mₛ, Hbor⟩
  icases bor_interp_readN_source_protected σₜ σₛ Mc Mt Mₜ Mₛ t lrd lhl (.unq .act) vwr.length
    vₛ vold L M c hr hb hL hM (by omega) $$ Hbor Hcall Hp Htk with ⟨%it, %tr, %ho⟩
  obtain ⟨htr, hl, hprot, hown⟩ := ho
  have hvalid : ∀ n : Nat, n < vwr.length → σₛ.shp[lrd +ₗ n]?.isSome := by
    intro n hn
    have hi : n < vold.length := by omega
    rw [(hown n hi).2, List.getElem?_eq_getElem hi]
    rfl
  obtain ⟨hp', rfl, hvalues⟩ := write_range_write_memory_smaller lhl lrd _ _ _ _ hw hb hvalid
  have hbnd := (write_range_valid_iff _ _ _ _).mpr hv
  have hrange := protected_range hown
  rw [hold] at hrange
  obtain ⟨ts, ha⟩ := bor_state_own_unq_act_enables_write false (lrd.2, vwr.length) σₛ lrd.1 t it
    hws (fun z hz => ⟨it, tr, hl, htr, hrange z hz⟩) ⟨tr, htr, hl⟩ hprot
  have hdom : ∀ n : Nat, n < vwr.length → lrd +ₗ n ∈ dom σₛ.shp :=
    fun n hn => mem_dom.mpr (hvalid n hn)
  have hct : TreesContain t σₛ.strs lrd.1 := by
    unfold TreesContain TreesAtBlock
    rw [htr]
    exact hl.1
  have h : ProtectedWrite σₛ ts lhl lrd vₛ vwr vₛ' t := ⟨hws, hb, hlength, hw, ha, hct⟩
  have hs : BaseStep Pₛ (.write (.place lrd t vwr.length) (.val vwr)) σₛ
      (.val [.poison]) (afterWrite σₛ ts lrd vwr) [] :=
    write_base_step' Pₛ σₛ lrd t _ _ _ rfl hdom hct ha
  have htrees' : TreesEqual σₛ.scs .forwards ts σₜ.strs := by
    have hw' := base_step_wf hs hws
    refine trees_equal_trans _ _ _ _ hws.treeNotDisabled hw'.treeUnq hws.treeUnq
      hw'.treeMoreActive hws.treeMoreActive hw'.treeNoActiveCousins hws.treeNoActiveCousins
      (trees_equal_sym _ (d := .backwards) _ _ ?_) htrees
    refine apply_within_trees_lift _ _ _ _ _ _ hws.treeUnq ha ?_
    intro tr₀ tr' ht₀ _ ha'
    have hte := Option.some.inj (ht₀.symm.trans htr)
    subst tr₀
    exact tree_equal_asymmetric_write_protected _ (hws.treeUnq.1 _ _ htr) hl hprot
      (asymmetric_write_prot_pre_from_bor_state_own_unq _ _ _ _ _ _ hws htr hl hprot hrange) ha'
  iexists Expr.val [.poison], afterWrite σₛ ts lrd vwr
  isplitr
  · exact pure_intro hs
  unfold borInterpInner borAuth
  icases Hbor with ⟨⟨Hc, Hta, Ht, Hs⟩, Htaint, Hpub, #Hrel, %hc, %htag, -, -⟩
  dsimp only [tagToken, arrayTagSource, arrayTag, tkToFrac, callSetToken, callSetIs]
  ihave %hkind := tkmap_lookup $$ Hta Htk
  ihave %hh := ghost_map_lookup $$ Hs Hp
  ihave %hcall := ghost_map_lookup $$ Hc Hcall
  change Mₛ[(t, lhl.1)]? = some (listToHeaplet vₛ lhl.2) at hh
  change Mc[c]? = some M at hcall
  imod ghost_map_update (listToHeaplet vₛ' lhl.2) $$ Hs Hp with ⟨Hs, Hp⟩
  rw [partialMap_insert]
  imodintro
  isplitr [Hp Htk Hcall Hsim]
  rotate_left
  · iapply Hsim $$ Hp Htk Hcall
  iframe HPt HPs
  iexists Mc, Mt, Mₜ, Mₛ.insert (t, lhl.1) (listToHeaplet vₛ' lhl.2)
  iframe Hc Hta Ht Hs
  isplitl [Htaint]
  · unfold tagTaintedInterp
    icases Htaint with ⟨%M', Hm, Hdis⟩
    iexists M'
    iframe Hm
    iintro %tg' %l' %hl'
    icases Hdis $$ %tg' %l' %hl' with ⟨Htaint, %hd'⟩
    iframe Htaint
    ipureintro
    exact disabled_tag_tree_apply_access_irreversible _ (b := false) (k := .write)
      (r := (lrd.2, vwr.length)) hd' hct hws.treeUnq ha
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
    · exact pure_intro (h.source_tags hkind hh htag)
    isplit
    · exact pure_intro (base_step_wf hs hws)
    · exact pure_intro hwt
  unfold stateRel
  icases Hrel with ⟨-, -, -, -, -, Hloc⟩
  isplit
  · ipureintro
    dsimp only [afterWrite]
    rw [writeMem_dom_sane _ _ _ hdom]
    exact hd
  isplit
  · exact pure_intro htrees'
  isplit
  · exact pure_intro hsnp
  isplit
  · exact pure_intro hsnc
  isplit
  · exact pure_intro hscs
  iintro %x %hx
  by_cases hin : x.1 = lrd.1 ∧ lrd.2 ≤ x.2 ∧ x.2 < lrd.2 + vwr.length
  · iright
    ipureintro
    obtain ⟨ae, ha'⟩ := hL x.2 hin.2
    have heq : (lrd.1, x.2) = x := Prod.ext hin.1.symm rfl
    rw [heq] at ha'
    refine ⟨t, .unq .act, hkind, ?_, .inr ⟨c, ae, rfl, M, hcall, L, hM, ha'⟩⟩
    obtain ⟨_, _, _, _, _, hag⟩ := htag.1 _ _ hkind
    apply hag.2
    dsimp only [heapletLookup]
    rw [hin.1, ← hb, hh, Option.bind_some]
    cases he : (listToHeaplet vₛ lhl.2)[x.2]? with
    | some => rfl
    | none =>
      exfalso
      apply list_to_heaplet_lookup_None _ _ _ he
      dsimp [Loc'] at hin hbnd ⊢
      omega
  icases Hloc $$ %x %hx with ⟨Hpl|%hpriv⟩
  · ileft
    unfold pubLoc
    iintro %sc %hsc
    dsimp only [afterWrite]
    rw [writeMem_lookup_outside _ _ _ _ hin]
    iapply Hpl $$ %sc %hsc
  iright
  exact pure_intro hpriv

end Lifting
end Simuliris.TreeBorrows
