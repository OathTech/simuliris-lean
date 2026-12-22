/-
Copyright (c) Iris developers and Simuliris developers
Released under the BSD 3-Clause license as described in LICENSE.
Port of simuliris/theories/tree_borrows/step_laws/steps_opt.v at 669e5f6.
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
public import Simuliris.TreeBorrows.TreesEqual.TreesEqualBase
public import Simuliris.TreeBorrows.TreesEqual.RandomLemmas
public import Simuliris.TreeBorrows.TreesEqual.TreesEqualTransitivity

/-! Publication, protector removal and operational call reductions. -/

@[expose] public section

namespace Simuliris.TreeBorrows

open BorLang GMap Stdpp Iris Iris.BI Iris.Std BigSepM BigSepL BigSepL2

local stepindex Nat
local bi (IProp GF)

variable {GF : BundledGFunctors} [SBorGS GF]

local notation "simE" => simExpr (Λ := borLang)
local notation "simV" => sim (Λ := borLang)

section Lifting

@[rocq_alias simuliris.tree_borrows.step_laws.steps_opt.filter_unq_weak]
def filterUnqWeak : LogicalProtector → LogicalProtector
  | .deallocable => .deallocable
  | .ensuringAccess .strongly => .ensuringAccess .strongly
  | .ensuringAccess .weaklyNoChildren => .deallocable

section MakePublic

variable {σₜ σₛ : State} {Mt : TagMap} {Mₜ Mₛ : TaggedHeap} {Mc : CallMap} {M : CallSet}
  {L : GMap Loc LogicalProtector} {t : Tag} {l x : Loc} {tk : TagKind} {c : CallId}
  {vₜ vₛ : Value}

private theorem publish_length (ht : Mₜ[(t, l.1)]? = some (listToHeaplet vₜ l.2))
    (hs : Mₛ[(t, l.1)]? = some (listToHeaplet vₛ l.2))
    (ha : DomAgreeOnTag Mₜ Mₛ t) : vₜ.length = vₛ.length := by
  apply list_to_heaplet_dom_2 _ _ l.2
  apply Std.ExtTreeSet.ext_mem
  intro i
  rw [mem_dom, mem_dom]
  have h₁ := ha.1 (l.1, i)
  have h₂ := ha.2 (l.1, i)
  dsimp only [heapletLookup] at h₁ h₂
  rw [ht, hs] at h₁ h₂
  exact ⟨h₁, h₂⟩

private theorem publish_heap_ne {H : TaggedHeap} {tag : Tag} {b : Block} (hne : tag ≠ t) (x : Loc) :
    heapletLookup (H.erase (t, b)) (tag, x) = heapletLookup H (tag, x) := by
  dsimp only [heapletLookup]
  rw [lookup_erase_ne (fun h => hne (Prod.mk.inj h).1)]

private theorem publish_heap_none {H : TaggedHeap} {b : Block} {m : Heaplet}
    (hu : DomUniquePerTag H) (hm : H[(t, b)]? = some m) (x : Loc) :
    heapletLookup (H.erase (t, b)) (t, x) = none := by
  dsimp only [heapletLookup]
  cases he : (H.erase (t, b))[(t, x.1)]? with
  | none => rfl
  | some m' =>
    obtain ⟨hne, h⟩ := lookup_erase_some.mp he
    have hb := hu t x.1 b (mem_dom.mpr (Option.isSome_iff_exists.mpr ⟨_, h⟩))
      (mem_dom.mpr (Option.isSome_iff_exists.mpr ⟨_, hm⟩))
    exact False.elim (hne (by rw [hb]))

private theorem publish_tags (htag : TagInterp Mt Mₜ Mₛ σₜ σₛ) (htk : Mt[t]? = some (tk, ()))
    {b : Block} {mₜ mₛ : Heaplet} (ht : Mₜ[(t, b)]? = some mₜ) (hs : Mₛ[(t, b)]? = some mₛ)
    (hag : DomAgreeOnTag (Mₜ.erase (t, b)) (Mₛ.erase (t, b)) t) :
    TagInterp (Mt.insert t (.pub, ())) (Mₜ.erase (t, b)) (Mₛ.erase (t, b)) σₜ σₛ := by
  obtain ⟨htag, htd, hsd, hut, hus⟩ := htag
  have hsub : ∀ (H : TaggedHeap) (k : Tag × Block), k ∈ dom (H.erase (t, b)) → k ∈ dom H := by
    intro H k h
    obtain ⟨m, hm⟩ := Option.isSome_iff_exists.mp (mem_dom.mp h)
    exact mem_dom.mpr (Option.isSome_iff_exists.mpr ⟨_, (lookup_erase_some.mp hm).2⟩)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro t' tk' h
    rcases lookup_insert_some.mp h with ⟨rfl, he⟩ | ⟨hne, hold⟩
    · cases he
      obtain ⟨hvt, hvs, _⟩ := htag _ _ htk
      refine ⟨hvt, hvs, (fun h => by cases h), ?_, ?_, hag⟩
      · intro x sc hh
        rw [publish_heap_none hut ht] at hh
        contradiction
      · intro x sc hh
        rw [publish_heap_none hus hs] at hh
        contradiction
    obtain ⟨hvt, hvs, hloc, hct, hcs, ha⟩ := htag _ _ hold
    refine ⟨hvt, hvs, ?_, ?_, ?_, ?_⟩
    · intro hl
      obtain ⟨hl₁, hl₂⟩ := hloc hl
      exact ⟨fun b m hm => hl₁ b m (lookup_erase_some.mp hm).2,
        fun b m hm => hl₂ b m (lookup_erase_some.mp hm).2⟩
    · intro x sc hh
      rw [publish_heap_ne hne] at hh
      exact hct _ _ hh
    · intro x sc hh
      rw [publish_heap_ne hne] at hh
      exact hcs _ _ hh
    · constructor <;> intro x <;> rw [publish_heap_ne hne, publish_heap_ne hne]
      · exact ha.1 x
      · exact ha.2 x
  · exact fun t' b' h => lookup_insert_isSome'.mpr (.inr (htd _ _ (mem_dom.mp (hsub _ _ (mem_dom.mpr h)))))
  · exact fun t' b' h => lookup_insert_isSome'.mpr (.inr (hsd _ _ (mem_dom.mp (hsub _ _ (mem_dom.mpr h)))))
  · exact fun tg _ _ h₁ h₂ => hut tg _ _ (hsub _ _ h₁) (hsub _ _ h₂)
  · exact fun tg _ _ h₁ h₂ => hus tg _ _ (hsub _ _ h₁) (hsub _ _ h₂)

private theorem publish_loc (htag : TagInterp Mt Mₜ Mₛ σₜ σₛ) (htk : Mt[t]? = some (tk, ()))
    (ht : Mₜ[(t, l.1)]? = some (listToHeaplet vₜ l.2))
    (hs : Mₛ[(t, l.1)]? = some (listToHeaplet vₛ l.2))
    (hlen : vₜ.length = vₛ.length) (hh : (heapletLookup Mₜ (t, x)).isSome)
    (hpt : BorStatePre x t tk σₜ) (hps : BorStatePre x t tk σₛ) :
    ⊢ valueRel (GF := GF) vₜ vₛ -∗ pubLoc scRel σₜ σₛ x := by
  unfold pubLoc
  iintro Hrel %sc %hsc
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp hh
  have hlu := ha
  dsimp only [heapletLookup] at ha
  obtain ⟨m, hm, ha⟩ := Option.bind_eq_some_iff.mp ha
  have hb := htag.2.2.2.1 t l.1 x.1
    (mem_dom.mpr (Option.isSome_iff_exists.mpr ⟨_, ht⟩))
    (mem_dom.mpr (Option.isSome_iff_exists.mpr ⟨_, hm⟩))
  rw [← hb, ht] at hm
  cases hm
  obtain ⟨_, _, _, hct, hcs, _⟩ := htag.1 _ _ htk
  have hv := (hct x a hlu hpt).2
  have hx : x.2 ∈ dom (listToHeaplet vₛ l.2) := by
    rw [← list_to_heaplet_dom_1 _ _ _ hlen, mem_dom]
    exact Option.isSome_iff_exists.mpr ⟨_, ha⟩
  obtain ⟨b, hbs⟩ := Option.isSome_iff_exists.mp (mem_dom.mp hx)
  have hlookup : heapletLookup Mₛ (t, x) = some b := by
    dsimp only [heapletLookup]
    rw [← hb, hs]
    exact hbs
  have hbound := list_to_heaplet_lookup_Some _ _ _ _ hbs
  let i := (x.2 - l.2).toNat
  have hi : x.2 = l.2 + i := by dsimp [i, Loc'] at *; omega
  rw [hi, list_to_heaplet_nth] at ha hbs
  have heq := Option.some.inj (hv.symm.trans hsc)
  subst sc
  iexists b
  isplit
  · exact pure_intro (hcs _ _ hlookup hps).2
  unfold valueRel
  icases bigSepL2_lookup_acc ha hbs $$ Hrel with ⟨Hab, -⟩
  iexact Hab

private theorem publish_unique_pre {ac : TkActivationKind}
    (hws : StateWf σₛ) (hcs : σₛ.scs = σₜ.scs)
    (he : TreesEqual σₛ.scs .forwards σₛ.strs σₜ.strs)
    (hc : CallSetInterp (TagIsUnq Mt Mₜ) Mc σₜ)
    (htk : Mt[t]? = some (.unq ac, ())) (hp : PrivLoc Mt Mₜ Mc t x) :
    ac = .act ∧ (heapletLookup Mₜ (t, x)).isSome ∧
      BorStatePre x t (.unq ac) σₜ ∧ BorStatePre x t (.unq ac) σₛ := by
  obtain ⟨tk, hk, hh, h⟩ := hp
  rw [htk] at hk
  cases hk
  rcases h with h | ⟨cc, ae, h, hin⟩
  · cases h
  cases h
  obtain ⟨_, _, it, hl, _, _, _, _, hnd, _⟩ := callSetInterp_access _ _ _ _ _ _ _ hc hin
  refine ⟨rfl, hh, ⟨it, hl, fun _ => hnd⟩, ?_⟩
  obtain ⟨ha, _, it', hl', hp', _, _, _, hnd', _⟩ := callSetInterp_access _ _ _ _ _ _ _ hc hin
  obtain ⟨it₂, hl₂, hd₂, _⟩ := trees_equal_find_equal_tag_protected_initialized_not_disabled
    _ _ _ _ it' _ _ x.2 hws.treeNotDisabled hws.treeUnq (trees_equal_sym _ _ _ he)
    hl' (fun _ => hnd') ⟨cc, hp', hcs.symm ▸ ha⟩
  exact ⟨it₂, hl₂, hd₂⟩

private theorem publish_priv {t' : Tag} {Mc' : CallMap} {b : Block}
    (hne : t' ≠ t)
    (hcall : ∀ cc ps, CallSetIn' Mc cc t' x ps → CallSetIn' Mc' cc t' x ps)
    (hp : PrivLoc Mt Mₜ Mc t' x) :
    PrivLoc (Mt.insert t (.pub, ())) (Mₜ.erase (t, b)) Mc' t' x := by
  obtain ⟨tk', htk, hh, h⟩ := hp
  refine ⟨tk', lookup_insert_some.mpr (.inr ⟨hne, htk⟩), ?_, ?_⟩
  · rw [publish_heap_ne hne]
    exact hh
  rcases h with h | ⟨cc, ae, h, hc⟩
  · exact .inl h
  · exact .inr ⟨cc, ae, h, hcall _ _ hc⟩

private theorem change_call_in {t' : Tag} (hm : Mc[c]? = some M) (M' : CallSet)
    (h : M'[t']? = M[t']?) (cc : CallId) (ps : LogicalProtector)
    (hin : CallSetIn' Mc cc t' x ps) : CallSetIn' (Mc.insert c M') cc t' x ps := by
  obtain ⟨M₀, hm₀, L', hl', hx⟩ := hin
  by_cases he : cc = c
  · subst cc
    rw [hm] at hm₀
    cases hm₀
    exact ⟨_, Std.ExtTreeMap.getElem?_insert_self .., _, h.trans hl', hx⟩
  · exact ⟨_, lookup_insert_some.mpr (.inr ⟨he, hm₀⟩), _, hl', hx⟩

private theorem change_call_disjoint {P : Tag → Loc → Prop}
    (hc : CallSetInterp P Mc σₜ) (hm : Mc[c]? = some M) (M' : CallSet)
    (hsub : ∀ t, t ∈ dom M' → t ∈ dom M)
    (c₁ : CallId) (M₁ : CallSet) (c₂ : CallId) (M₂ : CallSet) (tg : Tag)
    (h₁ : (Mc.insert c M')[c₁]? = some M₁) (h₂ : (Mc.insert c M')[c₂]? = some M₂)
    (hd₁ : tg ∈ dom M₁) (hd₂ : tg ∈ dom M₂) : c₁ = c₂ := by
  rcases lookup_insert_some.mp h₁ with ⟨rfl, rfl⟩ | ⟨_, ha⟩ <;>
    rcases lookup_insert_some.mp h₂ with ⟨rfl, rfl⟩ | ⟨_, h₂⟩
  · rfl
  · exact hc.2 _ _ _ _ _ hm h₂ (hsub _ hd₁) hd₂
  · exact hc.2 _ _ _ _ _ ha hm hd₁ (hsub _ hd₂)
  · exact hc.2 _ _ _ _ _ ha h₂ hd₁ hd₂

private theorem filter_protected {ps : LogicalProtector} {P Q : Tag → Loc → Prop}
    (h : TagProtectedFor P c σₜ.strs x t ps) :
    TagProtectedFor Q c σₜ.strs x t (filterUnqWeak ps) := by
  rcases ps with _ | ⟨_|_⟩
  · intro it hi
    obtain ⟨h₁, h₂, _, h₃⟩ := h it hi
    exact ⟨h₁, h₂, (fun h => by cases h), h₃⟩
  · obtain ⟨it, hi, h₁, h₂, _, h₃⟩ := h
    exact ⟨it, hi, h₁, h₂, (fun h => by cases h), h₃⟩
  · rintro it ⟨tr, hl, hlook⟩
    obtain ⟨it', ⟨tr', hl', hlook'⟩, h₁, h₂, _, h₃⟩ := h
    rw [hl] at hl'
    cases hl'
    have he := tree_lookup_unique _ _ _ _ hlook hlook'
    subst it'
    exact ⟨h₁, (by generalize it.iprot = p at h₂ ⊢; cases p <;> exact h₂), (fun h => by cases h), h₃⟩

private theorem publish_unique_calls (hc : CallSetInterp (TagIsUnq Mt Mₜ) Mc σₜ)
    (hm : Mc[c]? = some M) (hl : M[t]? = some L) (b : Block) :
    CallSetInterp (TagIsUnq (Mt.insert t (.pub, ())) (Mₜ.erase (t, b)))
      (Mc.insert c (M.insert t (fmap filterUnqWeak L))) σₜ := by
  refine ⟨?_, change_call_disjoint hc hm _ ?hsub⟩
  case hsub =>
    intro tg hd
    rw [mem_dom, lookup_insert_isSome'] at hd
    rcases hd with rfl | h
    · exact mem_dom.mpr (Option.isSome_iff_exists.mpr ⟨_, hl⟩)
    · exact mem_dom.mpr h
  intro cc M' hm'
  rcases lookup_insert_some.mp hm' with ⟨rfl, rfl⟩ | ⟨hne, h⟩
  · obtain ⟨hin, hp⟩ := hc.1 _ _ hm
    refine ⟨hin, ?_⟩
    intro tg L' hl'
    rcases lookup_insert_some.mp hl' with ⟨rfl, rfl⟩ | ⟨hne, h⟩
    · obtain ⟨hv, hp⟩ := hp _ _ hl
      refine ⟨hv, ?_⟩
      intro x ps' hx
      rw [lookup_fmap] at hx
      obtain ⟨ps, hps, rfl⟩ := Option.map_eq_some_iff.mp hx
      exact filter_protected (σₜ := σₜ) (hp x ps hps)
    · obtain ⟨hv, hp⟩ := hp _ _ h
      refine ⟨hv, ?_⟩
      intro x ps hx
      refine tag_protected_for_mono _ _ _ _ _ _ _ ?_ (hp x ps hx)
      rintro y it ⟨tr, _, hlu⟩ _ _ ⟨a, ha, hh⟩
      have hne' : it.itag ≠ t := (tree_lookup_correct_tag hlu).symm ▸ hne
      exact ⟨a, lookup_insert_some.mpr (.inr ⟨hne', ha⟩), by rw [publish_heap_ne hne']; exact hh⟩
  · obtain ⟨hin, hp⟩ := hc.1 _ _ h
    refine ⟨hin, ?_⟩
    intro tg L' hl'
    have hne' : tg ≠ t := by
      rintro rfl
      exact hne (hc.2 _ _ _ _ _ h hm (mem_dom.mpr (Option.isSome_iff_exists.mpr ⟨_, hl'⟩))
        (mem_dom.mpr (Option.isSome_iff_exists.mpr ⟨_, hl⟩)))
    obtain ⟨hv, hp⟩ := hp _ _ hl'
    refine ⟨hv, ?_⟩
    intro x ps hx
    refine tag_protected_for_mono _ _ _ _ _ _ _ ?_ (hp x ps hx)
    rintro y it hlu _ _ ⟨a, ha, hh⟩
    have hit : it.itag ≠ t := (trees_lookup_correct_tag hlu).symm ▸ hne'
    exact ⟨a, lookup_insert_some.mpr (.inr ⟨hit, ha⟩), by rw [publish_heap_ne hit]; exact hh⟩

@[rocq_alias simuliris.tree_borrows.step_laws.steps_opt.sim_make_unique_public]
theorem sim_make_unique_public (l : Loc) (t : Tag) (ac : TkActivationKind) (scₛ scₜ : List Scalar)
    (π : ThreadId) (Φ : Expr → Expr → IProp GF) (eₜ eₛ : Expr) (c : CallId) (M : CallSet)
    (L : GMap Loc LogicalProtector) (hl : M[t]? = some L) :
    ⊢ l ↦t∗[.unq ac]{t} scₜ -∗ l ↦s∗[.unq ac]{t} scₛ -∗
      t $$ᵏ (.unq ac) -∗ c @@ M -∗
      (⌜ac = .act⌝ -∗ valueRel scₜ scₛ) -∗
      (t $$ᵏ .pub -∗ c @@ (M.insert t (fmap filterUnqWeak L)) -∗ simE Φ π eₜ eₛ) -∗
      simE Φ π eₜ eₛ := by
  iintro Hpt Hps Htk Hprot #Hv Hres
  iapply sim_updateSI (Λ := borLang)
  dsimp only [updateSI, stateInterp, sborGS_simulirisGS]
  iintro %Pₜ %σₜ %Pₛ %σₛ %pool ⟨HPt, HPs, Hbor⟩
  ihave %hp := borInterp_get_pure $$ Hbor
  obtain ⟨he, hsp, hsn, hcs, hws, hwt, hd⟩ := hp
  unfold borInterp borInterpInner borAuth
  icases Hbor with ⟨%Mc, %Mt, %Mₜ, %Mₛ, ⟨Hc, Hta, Ht, Hs⟩, Htaint, Hpub, #Hrel, %hc, %htag, -, -⟩
  dsimp only [tagToken, arrayTagTarget, arrayTagSource, arrayTag, callSetToken, callSetIs]
  ihave %htk := tkmap_lookup $$ Hta Htk
  imod tkmap_update_strong .pub () (by intro h; cases h) $$ Hta Htk with ⟨Hta, Htk⟩
  ihave %ht := ghost_map_lookup $$ Ht Hpt
  ihave %hs := ghost_map_lookup $$ Hs Hps
  change Mₜ[(t, l.1)]? = some (listToHeaplet scₜ l.2) at ht
  change Mₛ[(t, l.1)]? = some (listToHeaplet scₛ l.2) at hs
  dsimp only [tkToFrac]
  imod ghost_map_delete $$ Ht Hpt with Ht
  imod ghost_map_delete $$ Hs Hps with Hs
  rw [partialMap_delete, partialMap_delete]
  ihave %hm := ghost_map_lookup $$ Hc Hprot
  change Mc[c]? = some M at hm
  imod ghost_map_update (M.insert t (fmap filterUnqWeak L)) $$ Hc Hprot with ⟨Hc, Hprot⟩
  rw [partialMap_insert]
  have hag := (htag.1 _ _ htk).2.2.2.2.2
  have hlen := publish_length (l := l) ht hs hag
  imodintro
  isplitr [Hres Htk Hprot]
  rotate_left
  · iapply Hres $$ Htk Hprot
  iframe HPt HPs
  iexists Mc.insert c (M.insert t (fmap filterUnqWeak L)), Mt.insert t (.pub, ()),
    Mₜ.erase (t, l.1), Mₛ.erase (t, l.1)
  iframe Hc Hta Ht Hs Htaint Hpub
  isplit
  rotate_left
  · isplit
    · exact pure_intro (publish_unique_calls hc hm hl _)
    isplit
    · exact pure_intro (publish_tags htag htk ht hs (dom_agree_on_tag_upd_delete _ _ _ _ _ hag))
    isplit
    · exact pure_intro hws
    · exact pure_intro hwt
  unfold stateRel
  isplit
  · exact pure_intro hd
  isplit
  · exact pure_intro he
  isplit
  · exact pure_intro hsp
  isplit
  · exact pure_intro hsn
  isplit
  · exact pure_intro hcs
  iintro %x %hx
  icases Hrel with ⟨-, -, -, -, -, Hloc⟩
  icases Hloc $$ %x %hx with ⟨Hpl|%hp⟩
  · ileft
    iexact Hpl
  obtain ⟨t', hp⟩ := hp
  by_cases hne : t' ≠ t
  · iright
    exact pure_intro ⟨_, publish_priv hne (change_call_in hm _ (lookup_insert_ne hne)) hp⟩
  have heq := Decidable.of_not_not hne
  subst t'
  ileft
  obtain ⟨hact, hh, hpt, hps⟩ := publish_unique_pre hws hcs he hc htk hp
  iapply publish_loc (l := l) htag htk ht hs hlen hh hpt hps
  iapply Hv $$ %hact

private theorem publish_local_calls (hc : CallSetInterp (TagIsUnq Mt Mₜ) Mc σₜ)
    (htk : Mt[t]? = some (.local_, ())) (b : Block) :
    CallSetInterp (TagIsUnq (Mt.insert t (.pub, ())) (Mₜ.erase (t, b))) Mc σₜ := by
  refine ⟨?_, hc.2⟩
  intro cc M' hm
  obtain ⟨hin, hp⟩ := hc.1 _ _ hm
  refine ⟨hin, ?_⟩
  intro tg L' hl
  obtain ⟨hv, hp⟩ := hp _ _ hl
  refine ⟨hv, ?_⟩
  intro y ps hy
  refine tag_protected_for_mono _ _ _ _ _ _ _ ?_ (hp _ _ hy)
  rintro x it _ _ _ ⟨a, ha, hh⟩
  have hne : it.itag ≠ t := by intro he; rw [he, htk] at ha; cases ha
  exact ⟨a, lookup_insert_some.mpr (.inr ⟨hne, ha⟩), by rw [publish_heap_ne hne]; exact hh⟩

@[rocq_alias simuliris.tree_borrows.step_laws.steps_opt.sim_make_local_public]
theorem sim_make_local_public (l : Loc) (t : Tag) (scₛ scₜ : List Scalar)
    (π : ThreadId) (Φ : Expr → Expr → IProp GF) (eₜ eₛ : Expr) :
    ⊢ l ↦t∗[.local_]{t} scₜ -∗ l ↦s∗[.local_]{t} scₛ -∗
      t $$ᵏ .local_ -∗ valueRel scₜ scₛ -∗ (t $$ᵏ .pub -∗ simE Φ π eₜ eₛ) -∗
      simE Φ π eₜ eₛ := by
  iintro Hpt Hps Htk #Hv Hres
  iapply sim_updateSI (Λ := borLang)
  dsimp only [updateSI, stateInterp, sborGS_simulirisGS]
  iintro %Pₜ %σₜ %Pₛ %σₛ %pool ⟨HPt, HPs, Hbor⟩
  ihave %hp := borInterp_get_pure $$ Hbor
  obtain ⟨he, hsp, hsn, hcs, hws, hwt, hd⟩ := hp
  unfold borInterp borInterpInner borAuth
  icases Hbor with ⟨%Mc, %Mt, %Mₜ, %Mₛ, ⟨Hc, Hta, Ht, Hs⟩, Htaint, Hpub, #Hrel, %hc, %htag, -, -⟩
  dsimp only [tagToken, arrayTagTarget, arrayTagSource, arrayTag]
  ihave %htk := tkmap_lookup $$ Hta Htk
  imod tkmap_update_strong .pub () (by intro h; cases h) $$ Hta Htk with ⟨Hta, Htk⟩
  ihave %ht := ghost_map_lookup $$ Ht Hpt
  ihave %hs := ghost_map_lookup $$ Hs Hps
  change Mₜ[(t, l.1)]? = some (listToHeaplet scₜ l.2) at ht
  change Mₛ[(t, l.1)]? = some (listToHeaplet scₛ l.2) at hs
  dsimp only [tkToFrac]
  imod ghost_map_delete $$ Ht Hpt with Ht
  imod ghost_map_delete $$ Hs Hps with Hs
  rw [partialMap_delete, partialMap_delete]
  have hag := (htag.1 _ _ htk).2.2.2.2.2
  unfold valueRel
  ihave %hlen := bigSepL2_length $$ Hv
  imodintro
  isplitr [Hres Htk]
  rotate_left
  · iapply Hres $$ Htk
  iframe HPt HPs
  iexists Mc, Mt.insert t (.pub, ()), Mₜ.erase (t, l.1), Mₛ.erase (t, l.1)
  iframe Hc Hta Ht Hs Htaint Hpub
  isplit
  rotate_left
  · isplit
    · exact pure_intro (publish_local_calls hc htk _)
    isplit
    · exact pure_intro (publish_tags htag htk ht hs (dom_agree_on_tag_update_same_delete _ _ _ _ hag))
    isplit
    · exact pure_intro hws
    · exact pure_intro hwt
  unfold stateRel
  isplit
  · exact pure_intro hd
  isplit
  · exact pure_intro he
  isplit
  · exact pure_intro hsp
  isplit
  · exact pure_intro hsn
  isplit
  · exact pure_intro hcs
  iintro %x %hx
  icases Hrel with ⟨-, -, -, -, -, Hloc⟩
  icases Hloc $$ %x %hx with ⟨Hpl|%hp⟩
  · ileft
    iexact Hpl
  obtain ⟨t', hp⟩ := hp
  by_cases hne : t' ≠ t
  · iright
    exact pure_intro ⟨_, publish_priv hne (fun _ _ h => h) hp⟩
  have heq := Decidable.of_not_not hne
  subst t'
  ileft
  obtain ⟨tk, hk, hh, h⟩ := hp
  rw [htk] at hk
  cases hk
  iapply publish_loc (l := l) htag htk ht hs hlen hh trivial trivial
  unfold valueRel
  iexact Hv

end MakePublic

section Unprotect

variable {σₜ σₛ : State} {Mt : TagMap} {Mₜ Mₛ : TaggedHeap} {Mc : CallMap} {M : CallSet}
  {L : GMap Loc LogicalProtector} {t : Tag} {l x : Loc} {c : CallId} {vₜ vₛ : Value}

private theorem unprotect_loc (hwt : StateWf σₜ) (hws : StateWf σₛ)
    (he : TreesEqual σₛ.scs .forwards σₛ.strs σₜ.strs) (hcs : σₛ.scs = σₜ.scs)
    (htag : TagInterp Mt Mₜ Mₛ σₜ σₛ) (htk : Mt[t]? = some (.unq .act, ()))
    (hc : CallSetInterp (TagIsUnq Mt Mₜ) Mc σₜ)
    (hm : Mc[c]? = some M) (hl : M[t]? = some L)
    (ht : Mₜ[(t, l.1)]? = some (listToHeaplet vₜ l.2))
    (hs : Mₛ[(t, l.1)]? = some (listToHeaplet vₛ l.2))
    (hh : (heapletLookup Mₜ (t, x)).isSome) {cc : CallId} {ae : AccessEnsuring}
    (hin : CallSetIn' Mc cc t x (.ensuringAccess ae)) :
    ⊢ valueRel (GF := GF) vₜ vₛ -∗ pubLoc scRel σₜ σₛ x := by
  unfold pubLoc
  iintro Hv %v %hv
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp hh
  dsimp only [heapletLookup] at ha
  obtain ⟨m, h₁, ha⟩ := Option.bind_eq_some_iff.mp ha
  have hb := htag.2.2.2.1 t l.1 x.1
    (mem_dom.mpr (Option.isSome_iff_exists.mpr ⟨_, ht⟩))
    (mem_dom.mpr (Option.isSome_iff_exists.mpr ⟨_, h₁⟩))
  rw [← hb, ht] at h₁
  cases h₁
  obtain ⟨M', hm', L', hl', hx⟩ := hin
  have hcc := hc.2 _ _ _ _ _ hm hm' (mem_dom.mpr (Option.isSome_iff_exists.mpr ⟨_, hl⟩))
    (mem_dom.mpr (Option.isSome_iff_exists.mpr ⟨_, hl'⟩))
  subst cc
  rw [hm] at hm'
  cases hm'
  rw [hl] at hl'
  cases hl'
  obtain ⟨hactive, hcall⟩ := hc.1 _ _ hm
  have hp := (hcall _ _ hl).2 _ _ hx
  have hpt := protected_tags_bor_state_pre _ _ σₜ _ _ _ (.unq .act) hp
  have hbound := list_to_heaplet_lookup_Some _ _ _ _ ha
  let i := (x.2 - l.2).toNat
  have hi : x.2 = l.2 + i := by dsimp [i, Loc'] at *; omega
  rw [hi, list_to_heaplet_nth] at ha
  obtain ⟨_, _, _, hct, hcs', _⟩ := htag.1 _ _ htk
  have hlook : heapletLookup Mₜ (t, x) = some a := by
    dsimp only [heapletLookup]
    rw [← hb, ht, Option.bind_some, hi, list_to_heaplet_nth, ha]
  have heq := Option.some.inj ((hct x a hlook hpt).2.symm.trans hv)
  subst v
  unfold valueRel
  ihave %hlen := bigSepL2_length $$ Hv
  have his : i < vₛ.length := by rw [← hlen]; exact (List.getElem?_eq_some_iff.mp ha).choose
  have hbs := List.getElem?_eq_getElem (l := vₛ) his
  icases bigSepL2_lookup_acc ha hbs $$ Hv with ⟨Hab, -⟩
  iexists vₛ[i]
  iframe Hab
  ipureintro
  refine (hcs' x _ ?_ ?_).2
  · dsimp only [heapletLookup]
    rw [← hb, hs, Option.bind_some, hi, list_to_heaplet_nth, hbs]
  · exact protected_tags_bor_state_pre _ _ _ _ _ _ _ (tag_protected_for_trees_equal _ σₛ.scs _ _ _ _ _ _ _
      hwt.treeUnq hws.treeUnq (by rw [hcs]; exact hwt.treeNotDisabled) hws.treeNotDisabled
      (hcs.symm ▸ hactive) (trees_equal_sym _ _ _ he) hp)

private theorem unprotect_calls {P : Tag → Loc → Prop}
    (hc : CallSetInterp P Mc σₜ) (hm : Mc[c]? = some M) (t : Tag) :
    CallSetInterp P (Mc.insert c (M.erase t)) σₜ := by
  refine ⟨?_, change_call_disjoint hc hm _ ?hsub⟩
  case hsub =>
    intro tg hd
    obtain ⟨L', h⟩ := Option.isSome_iff_exists.mp (mem_dom.mp hd)
    exact mem_dom.mpr (Option.isSome_iff_exists.mpr ⟨_, (lookup_erase_some.mp h).2⟩)
  intro cc M' hm'
  rcases lookup_insert_some.mp hm' with ⟨rfl, rfl⟩ | ⟨_, h⟩
  · obtain ⟨hin, hp⟩ := hc.1 _ _ hm
    exact ⟨hin, fun tg L' hl' => hp tg L' (lookup_erase_some.mp hl').2⟩
  · exact hc.1 _ _ h

@[rocq_alias simuliris.tree_borrows.step_laws.steps_opt.sim_protected_unprotect]
theorem sim_protected_unprotect (M : CallSet) (L : GMap Loc LogicalProtector) (l : Loc) (c : CallId)
    (t : Tag) (tk : TagKind) (vₜ vₛ : Value) (π : ThreadId) (Φ : Expr → Expr → IProp GF)
    (eₜ eₛ : Expr) (_hl : ∀ i : Nat, i < vₜ.length → l +ₗ i ∈ dom L) (hL : M[t]? = some L) :
    ⊢ c @@ M -∗ t $$ᵏ tk -∗
      (⌜tk = .unq .act⌝ -∗ l ↦t∗[tk]{t} vₜ ∗ l ↦s∗[tk]{t} vₛ ∗ valueRel vₜ vₛ) -∗
      (c @@ (M.erase t) -∗ t $$ᵏ tk -∗
        (⌜tk = .unq .act⌝ -∗ l ↦t∗[tk]{t} vₜ ∗ l ↦s∗[tk]{t} vₛ) -∗ simE Φ π eₜ eₛ) -∗
      simE Φ π eₜ eₛ := by
  iintro Hcall Htk Hv Hsim
  iapply sim_updateSI (Λ := borLang)
  dsimp only [updateSI, stateInterp, sborGS_simulirisGS]
  iintro %Pₜ %σₜ %Pₛ %σₛ %pool ⟨HPt, HPs, Hbor⟩
  ihave %hp := borInterp_get_pure $$ Hbor
  obtain ⟨he, hsp, hsn, hcs, hws, hwt, hd⟩ := hp
  unfold borInterp borInterpInner borAuth
  icases Hbor with ⟨%Mc, %Mt, %Mₜ, %Mₛ, ⟨Hc, Hta, Ht, Hs⟩, Htaint, Hpub, #Hrel, %hc, %htag, -, -⟩
  dsimp only [tagToken, arrayTagTarget, arrayTagSource, arrayTag, callSetToken, callSetIs]
  ihave %htk := tkmap_lookup $$ Hta Htk
  ihave %hhl : ⌜tk = .unq .act → Mₜ[(t, l.1)]? = some (listToHeaplet vₜ l.2) ∧
    Mₛ[(t, l.1)]? = some (listToHeaplet vₛ l.2)⌝ $$ [Hv Ht Hs]
  · by_cases hk : tk = .unq .act
    · icases Hv $$ %hk with ⟨Hpt, Hps, -⟩
      ihave %ht := ghost_map_lookup $$ Ht Hpt
      ihave %hs := ghost_map_lookup $$ Hs Hps
      exact pure_intro (fun _ => ⟨ht, hs⟩)
    · exact pure_intro (fun heq => False.elim (hk heq))
  ihave %hm := ghost_map_lookup $$ Hc Hcall
  change Mc[c]? = some M at hm
  ihave #Hv' : (⌜tk = .unq .act⌝ -∗ valueRel vₜ vₛ) $$ [Hv]
  · iintro %hk
    icases Hv $$ %hk with ⟨-, -, Hval⟩
    iexact Hval
  imod ghost_map_update (M.erase t) $$ Hc Hcall with ⟨Hc, Hcall⟩
  rw [partialMap_insert]
  ihave Hcont := Hsim $$ Hcall Htk [Hv]
  · iintro %hk
    icases Hv $$ %hk with ⟨Hpt, Hps, -⟩
    iframe Hpt Hps
  imodintro
  iframe Hcont HPt HPs
  iexists Mc.insert c (M.erase t), Mt, Mₜ, Mₛ
  iframe Hc Hta Ht Hs Htaint Hpub %hws %hwt
  isplit
  rotate_left
  · isplit
    · exact pure_intro (unprotect_calls hc hm t)
    ipureintro
    refine ⟨?_, htag.2⟩
    intro tg k hk
    obtain ⟨ht, hs, hl, hct, hcs, hag⟩ := htag.1 _ _ hk
    exact ⟨ht, hs, hl, hct, hcs, hag⟩
  unfold stateRel
  isplit
  · exact pure_intro hd
  isplit
  · exact pure_intro he
  isplit
  · exact pure_intro hsp
  isplit
  · exact pure_intro hsn
  isplit
  · exact pure_intro hcs
  iintro %x %hx
  icases Hrel with ⟨-, -, -, -, -, Hloc⟩
  icases Hloc $$ %x %hx with ⟨Hpl|%hp⟩
  · ileft
    iexact Hpl
  obtain ⟨t', tk', hk', hh, h | ⟨cc, ae, rfl, hin⟩⟩ := hp
  · iright
    exact pure_intro ⟨_, _, hk', hh, .inl h⟩
  by_cases hne : t' ≠ t
  · iright
    exact pure_intro ⟨_, _, hk', hh, .inr ⟨cc, ae, rfl,
      change_call_in hm _ (lookup_erase_ne hne) cc _ hin⟩⟩
  have heq := Decidable.of_not_not hne
  subst t'
  ileft
  rw [hk'] at htk
  cases htk
  obtain ⟨ht, hs⟩ := hhl rfl
  iapply unprotect_loc (l := l) hwt hws he hcs htag hk' hc hm hL ht hs hh hin
  iapply Hv' $$ %rfl

end Unprotect

@[rocq_alias simuliris.tree_borrows.step_laws.steps_opt.sim_protected_unprotect_public]
theorem sim_protected_unprotect_public (M : CallSet) (L : GMap Loc LogicalProtector)
    (c : CallId) (t : Tag) (π : ThreadId) (Φ : Expr → Expr → IProp GF)
    (eₜ eₛ : Expr) (hL : M[t]? = some L) :
    ⊢ c @@ M -∗ t $$ᵏ .pub -∗
      (c @@ (M.erase t) -∗ simE Φ π eₜ eₛ) -∗ simE Φ π eₜ eₛ := by
  iintro Hc Ht Hsim
  iapply sim_protected_unprotect M L (.xH, 0) c t .pub [] [] π Φ eₜ eₛ
    (by simp) hL $$ Hc Ht []
  · iintro %he
    cases he
  iintro Hc - -
  iapply Hsim $$ Hc

@[rocq_alias simuliris.tree_borrows.step_laws.steps_opt.sim_protected_unprotect_unique_reserved]
theorem sim_protected_unprotect_unique_reserved (M : CallSet) (L : GMap Loc LogicalProtector)
    (c : CallId) (t : Tag) (π : ThreadId) (Φ : Expr → Expr → IProp GF)
    (eₜ eₛ : Expr) (hL : M[t]? = some L) :
    ⊢ c @@ M -∗ t $$ᵏ (.unq .res) -∗
      (c @@ (M.erase t) -∗ simE Φ π eₜ eₛ) -∗ simE Φ π eₜ eₛ := by
  iintro Hc Ht Hsim
  iapply sim_protected_unprotect M L (.xH, 0) c t (.unq .res) [] [] π Φ eₜ eₛ
    (by simp) hL $$ Hc Ht []
  · iintro %he
    cases he
  iintro Hc - -
  iapply Hsim $$ Hc

@[rocq_alias simuliris.tree_borrows.step_laws.steps_opt.sim_protected_unprotect_unique_active]
theorem sim_protected_unprotect_unique_active (M : CallSet) (L : GMap Loc LogicalProtector)
    (l : Loc) (c : CallId) (t : Tag) (vₜ vₛ : Value) (π : ThreadId) (Φ : Expr → Expr → IProp GF)
    (eₜ eₛ : Expr) (hl : ∀ i : Nat, i < vₜ.length → l +ₗ i ∈ dom L) (hL : M[t]? = some L) :
    ⊢ c @@ M -∗ t $$ᵏ (.unq .act) -∗
      l ↦t∗[.unq .act]{t} vₜ -∗ l ↦s∗[.unq .act]{t} vₛ -∗ valueRel vₜ vₛ -∗
      (c @@ (M.erase t) -∗ t $$ᵏ (.unq .act) -∗
        l ↦t∗[.unq .act]{t} vₜ -∗ l ↦s∗[.unq .act]{t} vₛ -∗ simE Φ π eₜ eₛ) -∗
      simE Φ π eₜ eₛ := by
  iintro Hc Ht Hpt Hps #Hv Hsim
  iapply sim_protected_unprotect M L l c t (.unq .act) vₜ vₛ π Φ eₜ eₛ hl hL $$ Hc Ht [Hpt Hps]
  · iintro -
    iframe Hpt Hps Hv
  iintro Hc Ht H
  icases H $$ %rfl with ⟨Hpt, Hps⟩
  iapply Hsim $$ Hc Ht Hpt Hps

@[rocq_alias simuliris.tree_borrows.step_laws.steps_opt.target_red_call]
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

@[rocq_alias simuliris.tree_borrows.step_laws.steps_opt.source_red_call]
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

end Simuliris.TreeBorrows
