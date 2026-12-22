/-
Copyright (c) Iris developers and Simuliris developers
Released under the BSD 3-Clause license as described in LICENSE.
Port of simuliris/theories/tree_borrows/step_laws/steps_retag.v at 669e5f6.
-/
module

public import Iris.ProofMode
public import Simuliris.BaseLogic.GenSimProg
public import Simuliris.Simulation.Slsls
public import Simuliris.TreeBorrows.Defs
public import Simuliris.TreeBorrows.ClassInstances
public import Simuliris.TreeBorrows.LogicalState
public import Simuliris.TreeBorrows.Wishlist

import Iris.Instances.Lib.GhostMap
import Simuliris.Simulation.Lifting
import Simuliris.TreeBorrows.TkmapView
import Simuliris.TreeBorrows.StepsProgress
import Simuliris.TreeBorrows.StepsInv
import Simuliris.TreeBorrows.InvAccessors
import Simuliris.TreeBorrows.TreesEqual.TreesEqualBase
import Simuliris.TreeBorrows.TreesEqual.RandomLemmas
import Simuliris.TreeBorrows.TreesEqual.TreesEqualMoreAccess
import Simuliris.TreeBorrows.TreesEqual.TreesEqualPreservedByAccess
import Simuliris.TreeBorrows.TreesEqual.TreesEqualCreateChild

/-! Tree Borrows retags with default, function-entry and public permissions. -/

@[expose] public section

namespace Simuliris.TreeBorrows

open BorLang GMap Stdpp Iris Iris.BI Iris.Std BigSepM BigSepL BigSepL2

local stepindex Nat
local bi (IProp GF)

variable {GF : BundledGFunctors} [SBorGS GF]

local notation "simE" => simExpr (Λ := borLang)
local notation "simV" => sim (Λ := borLang)

section Lifting

@[rocq_alias simuliris.tree_borrows.step_laws.steps_retag.tree_access_succeeds_heap_value]
theorem tree_access_succeeds_heap_value (σ : State) (b : Bool) (ak : AccessKind) (tg : Tag)
    (blk : Block) (off : Int) (sz : Nat)
    (hw : StateWf σ) (hc : TreesContain tg σ.strs blk)
    (ha : (applyWithinTrees (memoryAccessMaybeNonchildrenOnly b ak σ.scs tg (off, sz))
      blk σ.strs).isSome) :
    (readMem (blk, off) sz σ.shp).isSome := by
  obtain ⟨ts, ha⟩ := Option.isSome_iff_exists.mp ha
  unfold applyWithinTrees at ha
  obtain ⟨tr, hl, ha⟩ := Option.bind_eq_some_iff.mp ha
  obtain ⟨tr', hs, ha⟩ := Option.bind_eq_some_iff.mp ha
  apply readMem_is_Some
  intro m hm
  have hroot := hw.rootsActive _ _ hl
  cases tr with
  | empty => exact False.elim hroot
  | branch it sib child =>
    obtain ⟨⟨_, hd, hr⟩, rfl⟩ := hroot
    specialize hr (off + m)
    rw [mem_dom]
    change σ.shp[(blk, off + m)]?.isSome = true
    have hval : (itemLookup it (off + m) = ⟨.init, .active⟩ ∧ σ.shp[(blk, off + m)]?.isSome) ∨
        (itemLookup it (off + m) = ⟨.lazy, .disabled⟩ ∧ σ.shp[(blk, off + m)]? = none) := by
      unfold itemLookup
      cases he : it.iperm[off + m]? with
      | none => rw [he] at hr; exact .inr ⟨by simp [hd], hr⟩
      | some p =>
        rw [he] at hr
        rcases p with ⟨(_|_), _|_|_|_|_|_⟩ <;>
          first | exact .inl ⟨rfl, hr⟩ | exact .inr ⟨rfl, hr⟩ | exact False.elim hr
    rcases hval with ⟨_, hx⟩ | ⟨hx, _⟩
    · exact hx
    unfold memoryAccessMaybeNonchildrenOnly treeApplyAccess at hs
    dsimp only [mapNodes_branch, joinNodes] at hs
    obtain ⟨it', hi, hs⟩ := Option.bind_eq_some_iff.mp hs
    unfold TreesContain TreesAtBlock at hc
    rw [hl] at hc
    dsimp only [itemApplyAccess, permissionsApplyRange'] at hi
    obtain ⟨ps, hp, hi⟩ := Option.bind_eq_some_iff.mp hi
    have hh := (mem_apply_range'_success_condition _ _ _).mpr
      (Option.isSome_iff_exists.mpr ⟨_, hp⟩) (off + m)
      (by dsimp [Range'Contains, Loc']; omega)
    unfold itemLookup at hx
    have hpc := root_node_IsParentChild (hw.treeUnq.1 _ _ hl) hc
    rw [hx, relDec, ite_eq_left hpc] at hh
    generalize (if ParentChildIn tg it.itag (.branch it .empty child) then ChildRelPos.this else
      .strict (if ImmediateParentChildIn it.itag tg (.branch it .empty child) then
        .immediate else .furtherAway)) = ch at hh
    rcases maybe_non_children_only_effect_or_nop_strong b (applyAccessPerm ak) (.child ch)
      with he | he
    · rw [(he _ _).1] at hh
      cases ak <;> cases hh
    · obtain ⟨_, _, _, hc'⟩ := he false ⟨.lazy, .disabled⟩
      contradiction

-- Shared intermediate steps of steps_retag.v:87–112, 334–359 and 594–619.
private abbrev retagState (σ : State) (ts : Trees) : State :=
  ⟨σ.shp, ts, σ.scs, σ.snp.succ, σ.snc⟩

private structure RetagStep (σ : State) (mid ts : Trees) (l : Loc) (ot nt : Tag)
    (c : CallId) (pk : PointerKind) (im : InteriorMut) (sz : Nat) (rk : RetagKind) : Prop where
  wf : StateWf σ
  fresh : nt = σ.snp
  active : c ∈ σ.scs
  parent : TreesContain ot σ.strs l.1
  absent : ¬TreesContain nt σ.strs l.1
  create : applyWithinTrees (createChild σ.scs ot nt pk im rk c) l.1 σ.strs = some mid
  read : applyWithinTrees (memoryAccess .read σ.scs nt (l.2, sz)) l.1 mid = some ts
  wfMid : StateWf (retagState σ mid)
  child : TreesContain nt mid l.1

section RetagSteps

variable {σ σₛ σₜ : State} {mid ts midₛ tsₛ midₜ tsₜ : Trees} {l : Loc} {ot nt : Tag}
  {c : CallId} {pk : PointerKind} {im : InteriorMut} {sz : Nat} {rk : RetagKind}

private theorem retag_pair (l : Loc)
    (hs : StateWf σₛ) (ht : StateWf σₜ) (hcs : σₛ.scs = σₜ.scs)
    (hp : σₛ.snp = σₜ.snp) (hn : σₛ.snc = σₜ.snc)
    (he : TreesEqual σₛ.scs .forwards σₛ.strs σₜ.strs) (hc : c ∈ σₛ.scs)
    (ho : TreesContain ot σₛ.strs l.1) (hx : ¬TreesContain σₛ.snp σₛ.strs l.1)
    (ha : applyWithinTrees (createChild σₛ.scs ot σₛ.snp pk im rk c) l.1 σₛ.strs = some midₛ)
    (hr : applyWithinTrees (memoryAccess .read σₛ.scs σₛ.snp (l.2, sz)) l.1 midₛ = some tsₛ) :
    ∃ midₜ tsₜ, RetagStep σₛ midₛ tsₛ l ot σₛ.snp c pk im sz rk ∧
      RetagStep σₜ midₜ tsₜ l ot σₛ.snp c pk im sz rk ∧ TreesEqual σₛ.scs .forwards tsₛ tsₜ := by
  obtain ⟨midₜ, ha', he'⟩ := trees_equal_create_child _ _ _ _ _ _ _ _ _ _ _ _ _
    hs.treeUnq ht.treeUnq hs.treeCompat (by rw [hp, hn]; exact ht.treeCompat)
    (hs.cidAgree _ hc) ho hx he ha
  obtain ⟨hms, hns⟩ := retag_step_wf_inner hs ho hx hc ha
  have ho' := (trees_equal_same_tags _ _ _ _ _ _ he).mp ho
  have hx' := mt (trees_equal_same_tags _ _ _ _ _ l.1 he).mpr hx
  rw [hcs] at ha'
  obtain ⟨hmt, _⟩ := retag_step_wf_inner ht ho' (hp ▸ hx') (hcs ▸ hc) (hp ▸ ha')
  obtain ⟨tsₜ, hr'⟩ := Option.isSome_iff_exists.mp
    (trees_equal_allows_more_access _ _ _ _ _ .read _ (l.2, sz) he' hms.treeUnq hmt.treeUnq
      (by rw [hcs]; exact hmt.treeNotDisabled) hmt.treeMoreInit hns (fun _ => rfl)
      (Option.isSome_iff_exists.mpr ⟨_, hr⟩))
  have he'' := trees_equal_preserved_by_access _ hms.treeUnq hmt.treeUnq hms.treeMoreActive
    hmt.treeMoreActive hms.treeNoActiveCousins (by rw [hcs]; exact hmt.treeNoActiveCousins)
    he' hns hr hr'
  rw [hcs] at hr'
  exact ⟨_, _, ⟨hs, rfl, hc, ho, hx, ha, hr, hms, hns⟩,
    ⟨ht, hp, hcs ▸ hc, ho', hx', ha', hr', hmt, (trees_equal_same_tags _ _ _ _ _ _ he').mp hns⟩,
    he''⟩

private theorem RetagStep.readMem_exists (h : RetagStep σ mid ts l ot nt c pk im sz rk) :
    ∃ v, readMem l sz σ.shp = some v :=
  Option.isSome_iff_exists.mp (tree_access_succeeds_heap_value (retagState σ mid) false .read nt l.1 l.2 sz
    h.wfMid h.child (Option.isSome_iff_exists.mpr ⟨_, h.read⟩))

private theorem RetagStep.base (h : RetagStep σ mid ts l ot nt c pk im sz rk) (P : Prog) :
    BaseStep P (.retag (.val [.ptr l ot]) (.val [.callId c]) pk im sz rk) σ
      (.val [.ptr l nt]) (retagState σ ts) [] := by
  obtain ⟨_, rfl, hc, ho, hx, ha, hr, _, _⟩ := h
  exact .headImpure _ _ _ _ _ _ _ _ _ _ (.retag ..)
    (.retag _ _ _ _ _ _ _ _ _ hc ho hx ha hr)

private theorem RetagStep.inv (h : RetagStep σ mid ts l ot nt c pk im sz rk)
    {P : Prog} {e : Expr} {σ' : State} {efs : List Expr}
    (hs : BaseStep P (.retag (.val [.ptr l ot]) (.val [.callId c]) pk im sz rk) σ e σ' efs) :
    efs = [] ∧ e = .val [.ptr l nt] ∧ σ' = retagState σ ts := by
  obtain ⟨_, rfl, _, _, _, ha, hr, _, _⟩ := h
  obtain ⟨rfl, _, _, ⟨hn, _⟩ | ⟨mid', ts', rfl, rfl, _, ha', hr'⟩⟩ :=
    head_retag_inv _ _ _ _ _ _ _ _ _ _ _ _ hs
  · cases pk <;> cases im <;> cases rk <;> cases hn
  have hm := Option.some.inj (ha'.symm.trans ha)
  subst mid'
  have he := Option.some.inj (hr'.symm.trans hr)
  subst ts'
  exact ⟨rfl, rfl, rfl⟩

private theorem RetagStep.wfAfter (h : RetagStep σ mid ts l ot nt c pk im sz rk) :
    StateWf (retagState σ ts) :=
  access_step_wf_inner (σ := retagState σ mid) (b := false) (acc := .read) (off := l.2) (sz := sz) h.child h.read h.wfMid

variable {Mc : CallMap} {Mt : TagMap} {Mₜ Mₛ : TaggedHeap} {tk : TagKind} {vₜ vₛ : Value}

private theorem retag_fresh (htag : TagInterp Mt Mₜ Mₛ σₜ σₛ) : Mt[σₛ.snp]? = none := by
  cases he : Mt[σₛ.snp]? with
  | none => rfl
  | some p =>
    obtain ⟨tk, ⟨⟩⟩ := p
    exact False.elim ((Nat.lt_irrefl _) (htag.1 _ _ he).2.1)

private theorem retag_heap_fresh {M : TaggedHeap} (hf : Mt[nt]? = none)
    (hsub : ∀ (t : Tag) (b : Block), M[(t, b)]?.isSome → Mt[t]?.isSome) (b : Block) : M[(nt, b)]? = none := by
  cases he : M[(nt, b)]? with
  | none => rfl
  | some m =>
    have h := hsub nt b (by rw [he]; rfl)
    rw [hf] at h
    contradiction

private theorem retag_values (ht : RetagStep σₜ midₜ tsₜ l ot nt c pk im sz rk)
    (hws : StateWf σₛ) (hc : CallSetInterp (TagIsUnq Mt Mₜ) Mc σₜ)
    (htag : TagInterp Mt Mₜ Mₛ σₜ σₛ) (hpub : Mt[ot]? = some (.pub, ()))
    (hrt : readMem l sz σₜ.shp = some vₜ) (hrs : readMem l sz σₛ.shp = some vₛ) :
    ⊢ stateRel scRel Mt Mₜ Mc σₜ σₛ -∗ valueRel (GF := GF) vₜ vₛ := by
  have hv := create_then_access_implies_earlier_access_trees _ _ .read _ _ _ _ _ _ _ _ _ _ _
    ht.wf.treeUnq ht.parent ht.absent ht.create ht.read
  obtain ⟨hlt, hvt⟩ := readMem_values _ _ _ _ hrt
  obtain ⟨hls, hvs⟩ := readMem_values _ _ _ _ hrs
  iintro #Hrel
  unfold valueRel
  iapply (bigSepL2_forall (Φ := fun _ x y => scRel (GF := GF) x y)
    (fun _ _ _ => inferInstance)).mpr
  isplit
  · exact pure_intro (hlt.trans hls.symm)
  iintro %i %scₜ %scₛ %hit %his
  have hi : i < sz := by
    rw [← hlt]
    exact (List.getElem?_eq_some_iff.mp hit).choose
  have ht' := (hvt i hi).trans hit
  have hdom : σₜ.shp[l +ₗ i]?.isSome := Option.isSome_iff_exists.mpr ⟨_, ht'⟩
  unfold stateRel pubLoc
  icases Hrel with ⟨-, -, -, -, -, Hloc⟩
  icases Hloc $$ %(l +ₗ i) %hdom with ⟨Hpl|%hpriv⟩
  · icases Hpl $$ %scₜ %ht' with ⟨%scₛ', %hs', Hsc⟩
    have hes := Option.some.inj (hs'.symm.trans ((hvs i hi).trans his))
    subst scₛ'
    iexact Hsc
  obtain ⟨t, hp⟩ := hpriv
  have he := priv_loc_access_must_use_same_tag Mc Mₜ Mₛ Mt σₜ σₛ (l +ₗ i) t ot .read l.2 sz
    hws ht.wf hc htag hp ht.parent (by dsimp [shiftLoc, Loc']; omega) hv
  subst t
  obtain ⟨tk', htk, _, hl | ⟨_, _, hl, _⟩⟩ := hp <;> subst tk' <;> rw [hpub] at htk <;> cases htk

private theorem RetagStep.tainted (hs : RetagStep σ mid ts l ot nt c pk im sz rk) :
    ⊢ tagTaintedInterp (GF := GF) σ -∗ tagTaintedInterp (retagState σ ts) := by
  unfold tagTaintedInterp
  iintro ⟨%M, Hm, Hdis⟩
  iexists M
  iframe Hm
  iintro %t %x %hx
  icases Hdis $$ %t %x %hx with ⟨Htaint, %hd⟩
  iframe Htaint
  ipureintro
  refine disabled_tag_tree_apply_access_irreversible _ (b := false) (k := .read)
    (r := (l.2, sz)) ?_ hs.child hs.wfMid.treeUnq hs.read
  have hlt := Int.ofNat_lt.mp hd.1
  refine disabled_tag_create_child_irreversible _ ?_ hs.absent
    ⟨Int.ofNat_lt.mpr (Nat.lt_succ_of_lt hlt), hd.2⟩ hs.create
  rw [hs.fresh]
  exact (Nat.ne_of_lt hlt).symm

private theorem retag_rel (he : TreesEqual σₛ.scs .forwards tsₛ tsₜ)
    {Mc' : CallMap} {Mₜ' : TaggedHeap}
    (hf : Mt[nt]? = none)
    (hh : ∀ t, t ≠ nt → ∀ x, heapletLookup Mₜ' (t, x) = heapletLookup Mₜ (t, x))
    (hc : ∀ c' t x ps, t ≠ nt → CallSetIn' Mc c' t x ps → CallSetIn' Mc' c' t x ps) :
    ⊢ stateRel (GF := GF) scRel Mt Mₜ Mc σₜ σₛ -∗
      stateRel scRel (Mt.insert nt (tk, ())) Mₜ' Mc' (retagState σₜ tsₜ) (retagState σₛ tsₛ) := by
  unfold stateRel
  iintro ⟨%hd, -, %hp, %hn, %hcs, Hloc⟩
  isplit
  · exact pure_intro hd
  isplit
  · exact pure_intro he
  isplit
  · exact pure_intro (congrArg Nat.succ hp)
  isplit
  · exact pure_intro hn
  isplit
  · exact pure_intro hcs
  iintro %x %hx
  icases Hloc $$ %x %hx with ⟨Hpub|%hpriv⟩
  · ileft
    dsimp only [pubLoc, retagState]
    iexact Hpub
  iright
  ipureintro
  obtain ⟨t, tk', htk, hhl, htag⟩ := hpriv
  have hne : t ≠ nt := by rintro rfl; rw [hf] at htk; contradiction
  refine ⟨t, tk', lookup_insert_some.mpr (.inr ⟨hne, htk⟩), by rw [hh t hne]; exact hhl, ?_⟩
  rcases htag with h | ⟨c', ae, h, hm⟩
  · exact .inl h
  · exact .inr ⟨c', ae, h, hc _ _ _ _ hne hm⟩

private theorem retag_heap_ne {M : TaggedHeap} {m : Heaplet} {b : Block}
    (t : Tag) (hne : t ≠ nt) (x : Loc) :
    heapletLookup (M.insert (nt, b) m) (t, x) = heapletLookup M (t, x) := by
  unfold heapletLookup
  dsimp only
  rw [lookup_insert_ne (fun h => hne (Prod.mk.inj h).1)]

private theorem RetagStep.calls (ht : RetagStep σ mid ts l ot nt c pk im sz rk)
    {Mₜ' : TaggedHeap} (hf : Mt[nt]? = none)
    (hh : ∀ t, t ≠ nt → ∀ x, heapletLookup Mₜ' (t, x) = heapletLookup Mₜ (t, x))
    (hc : CallSetInterp (TagIsUnq Mt Mₜ) Mc σ) :
    CallSetInterp (TagIsUnq (Mt.insert nt (tk, ())) Mₜ') Mc (retagState σ ts) := by
  refine ⟨?_, hc.2⟩
  intro cc M hm
  obtain ⟨hin, hp⟩ := hc.1 _ _ hm
  refine ⟨hin, ?_⟩
  intro t L hl
  obtain ⟨hv, hp'⟩ := hp _ _ hl
  refine ⟨tag_valid_mono _ _ _ _ hv (Nat.le_succ _) (Nat.le_refl _), ?_⟩
  intro x ps hx
  have he := tag_protected_preserved_by_create _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    ht.wf.treeUnq (by rw [ht.fresh]; exact (Nat.ne_of_lt hv).symm) ht.create (hp' x ps hx)
  refine tag_protected_preserved_by_access nt t x σ.scs cc mid ts .read _ _ _ false ps _
    ht.wfMid.treeUnq ht.read hin (tag_protected_for_mono _ _ _ _ _ _ _ ?_ he)
  rintro y it _ _ _ ⟨a, ha, hhl⟩
  have hne : it.itag ≠ nt := by intro he; rw [he, hf] at ha; contradiction
  exact ⟨a, by rw [lookup_insert_ne hne]; exact ha, by rw [hh _ hne]; exact hhl⟩

private theorem RetagStep.control (hs : RetagStep σ mid ts l ot nt c pk im sz rk)
    {t : Tag} {x : Loc} {sc : Scalar} (hne : t ≠ nt)
    (hpub : Mt[ot]? = some (.pub, ())) (htk : Mt[t]? = some (tk, ()))
    (h : LocControlled x t tk sc σ) : LocControlled x t tk sc (retagState σ ts) := by
  refine loc_controlled_read_preserved_everywhere x sc (retagState σ mid) _ _ _ _ nt t tk false
    hs.read rfl rfl hs.wfMid hs.child ?_
  refine loc_controlled_create_child_preserved_everywhere x sc σ _ _ _ _ _ _ _ _ _ t tk
    hs.create rfl rfl hs.wf hs.wfMid hs.parent hs.absent hne ?_ h
  rintro rfl
  rw [hpub] at htk
  cases htk
  rfl

private theorem retag_heap_dom {M : TaggedHeap}
    (hsub : ∀ (t : Tag) (b : Block), M[(t, b)]?.isSome → Mt[t]?.isSome)
    (hu : DomUniquePerTag M) (hf : Mt[nt]? = none) (blk : Block) (m : Heaplet) (tk : TagKind) :
    (∀ (t : Tag) (b : Block), (M.insert (nt, blk) m)[(t, b)]?.isSome →
      (Mt.insert nt (tk, ()))[t]?.isSome) ∧ DomUniquePerTag (M.insert (nt, blk) m) := by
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
  · rw [retag_heap_fresh hf hsub] at h₂
    contradiction
  · subst t
    rw [retag_heap_fresh hf hsub] at h₁
    contradiction
  · exact hu _ _ _ (mem_dom.mpr h₁) (mem_dom.mpr h₂)

private theorem RetagStep.new_control (hs : RetagStep σ mid ts l ot nt c pk im sz rk)
    {M : TaggedHeap} {v : Value} (hf : ∀ b : Block, M[(nt, b)]? = none)
    (htk : pointerKindToTagMaybeProtected pk im rk = some tk) (hr : readMem l sz σ.shp = some v)
    (x : Loc) (sc : Scalar)
    (hh : heapletLookup (M.insert (nt, l.1) (listToHeaplet v l.2)) (nt, x) = some sc) :
    LocControlled x nt tk sc (retagState σ ts) := by
  obtain ⟨hlen, hval⟩ := readMem_values _ _ _ _ hr
  unfold heapletLookup at hh
  dsimp only at hh
  obtain ⟨m, hm, hh⟩ := Option.bind_eq_some_iff.mp hh
  rcases lookup_insert_some.mp hm with ⟨he, rfl⟩ | ⟨_, h⟩
  · have hb := (Prod.mk.inj he).2
    have hbound := list_to_heaplet_lookup_Some _ _ _ _ hh
    rw [hlen] at hbound
    let i := (x.2 - l.2).toNat
    have hi : x.2 = l.2 + i := by dsimp [i, Loc'] at *; omega
    have hlt : i < sz := by dsimp [i, Loc'] at *; omega
    rw [hi, list_to_heaplet_nth, ← hval i hlt] at hh
    have hex : l +ₗ i = x := Prod.ext hb.symm hi.symm
    rw [hex] at hh
    exact loc_controlled_read_after_reborrow_creates _ _ _ _ _ _ σ _ _ _ _ _ _ _ _ _
      hs.create hs.read hs.wf hs.wfMid.treeUnq hb hs.parent hs.absent hh hbound hs.active htk
  · rw [hf] at h
    contradiction

private theorem retag_heap_absent {M : TaggedHeap} (hf : Mt[nt]? = none)
    (hsub : ∀ (t : Tag) (b : Block), M[(t, b)]?.isSome → Mt[t]?.isSome)
    (x : Loc) (h : (heapletLookup M (nt, x)).isSome) : False := by
  obtain ⟨_, h⟩ := Option.isSome_iff_exists.mp h
  obtain ⟨m, hm, _⟩ := Option.bind_eq_some_iff.mp h
  have h := hsub nt x.1 (Option.isSome_iff_exists.mpr ⟨m, hm⟩)
  rw [hf] at h
  contradiction

private theorem retag_empty_dom (hf : Mt[nt]? = none)
    (htd : ∀ (t : Tag) (b : Block), Mₜ[(t, b)]?.isSome → Mt[t]?.isSome)
    (hsd : ∀ (t : Tag) (b : Block), Mₛ[(t, b)]?.isSome → Mt[t]?.isSome) :
    DomAgreeOnTag Mₜ Mₛ nt :=
  ⟨fun x h => (retag_heap_absent hf htd x h).elim, fun x h => (retag_heap_absent hf hsd x h).elim⟩

private theorem retag_tags (ht : RetagStep σₜ midₜ tsₜ l ot nt c pk im sz rk)
    (hs : RetagStep σₛ midₛ tsₛ l ot nt c pk im sz rk)
    (htag : TagInterp Mt Mₜ Mₛ σₜ σₛ) (hf : Mt[nt]? = none)
    (htk : pointerKindToTagMaybeProtected pk im rk = some tk)
    (hrt : readMem l sz σₜ.shp = some vₜ) (hrs : readMem l sz σₛ.shp = some vₛ)
    (holdₜ : ∀ {t tk' x sc}, t ≠ nt → Mt[t]? = some (tk', ()) →
      LocControlled x t tk' sc σₜ → LocControlled x t tk' sc (retagState σₜ tsₜ))
    (holdₛ : ∀ {t tk' x sc}, t ≠ nt → Mt[t]? = some (tk', ()) →
      LocControlled x t tk' sc σₛ → LocControlled x t tk' sc (retagState σₛ tsₛ)) :
    TagInterp (Mt.insert nt (tk, ()))
      (Mₜ.insert (nt, l.1) (listToHeaplet vₜ l.2)) (Mₛ.insert (nt, l.1) (listToHeaplet vₛ l.2))
      (retagState σₜ tsₜ) (retagState σₛ tsₛ) := by
  obtain ⟨htag, htd, hsd, hut, hus⟩ := htag
  have hft := retag_heap_fresh hf htd
  have hfs := retag_heap_fresh hf hsd
  obtain ⟨htd', hut'⟩ := retag_heap_dom htd hut hf l.1 (listToHeaplet vₜ l.2) tk
  obtain ⟨hsd', hus'⟩ := retag_heap_dom hsd hus hf l.1 (listToHeaplet vₛ l.2) tk
  refine ⟨?_, htd', hsd', hut', hus'⟩
  intro t tk' h
  rcases lookup_insert_some.mp h with ⟨rfl, he⟩ | ⟨hne, hold⟩
  · cases he
    refine ⟨ht.fresh ▸ Nat.lt_succ_self _, hs.fresh ▸ Nat.lt_succ_self _, ?_,
      ht.new_control hft htk hrt, hs.new_control hfs htk hrs, ?_⟩
    · rintro rfl
      cases pk <;> cases im <;> cases rk <;> cases htk
    · exact dom_agree_on_tag_update_same _ _ _ _ _ _
        (retag_empty_dom hf htd hsd)
        (list_to_heaplet_dom_1 _ _ _ ((readMem_values _ _ _ _ hrt).1.trans
          (readMem_values _ _ _ _ hrs).1.symm))
  obtain ⟨hvt, hvs, hloc, hct, hcs, hag⟩ := htag _ _ hold
  refine ⟨Nat.lt_succ_of_lt hvt, Nat.lt_succ_of_lt hvs, ?_, ?_, ?_,
    dom_agree_on_tag_upd_ne _ _ _ _ _ _ _ hne.symm hag⟩
  · intro hl
    obtain ⟨htl, hsl⟩ := hloc hl
    constructor <;> intro b m hm <;> rw [lookup_insert_ne (fun he => hne (Prod.mk.inj he).1)] at hm
    · exact htl b m hm
    · exact hsl b m hm
  · intro x sc hhl
    rw [retag_heap_ne _ hne] at hhl
    exact holdₜ hne hold (hct x sc hhl)
  · intro x sc hhl
    rw [retag_heap_ne _ hne] at hhl
    exact holdₛ hne hold (hcs x sc hhl)

end RetagSteps

@[rocq_alias simuliris.tree_borrows.step_laws.steps_retag.sim_retag_default]
theorem sim_retag_default (sz : Nat) (lₜ lₛ : Loc) (ot : Tag) (c : CallId) (pk : PointerKind)
    (tk : TagKind) (im : InteriorMut) (π : ThreadId) (Φ : Expr → Expr → IProp GF)
    (htk : pointerKindToTagUnprotected pk im = some tk) :
    ⊢ scRel (.ptr lₜ ot) (.ptr lₛ ot) -∗
      (∀ nt vₜ vₛ, ⌜vₜ.length = sz⌝ -∗ ⌜vₛ.length = sz⌝ -∗
        valueRel vₜ vₛ -∗ nt $$ᵏ tk -∗
        lₜ ↦t∗[tk]{nt} vₜ -∗ lₛ ↦s∗[tk]{nt} vₛ -∗
        simE Φ π (.val [.ptr lₜ nt]) (.val [.ptr lₛ nt])) -∗
      simE Φ π (.retag (.val [.ptr lₜ ot]) (.val [.callId c]) pk im sz .default)
        (.retag (.val [.ptr lₛ ot]) (.val [.callId c]) pk im sz .default) := by
  iintro #Hsc Hsim
  iapply sim_lift_base_step_both (Λ := borLang)
  dsimp only [stateInterp, sborGS_simulirisGS]
  iintro %Pₜ %Pₛ %σₜ %σₛ %pool %K ⟨⟨HPt, HPs, Hbor⟩, %hsafe⟩
  obtain ⟨hpool, hsafe⟩ := hsafe
  obtain ⟨c', ot', l', he₁, he₂, hin, ho, hcase⟩ :=
    pool_safe_implies (hi := safe_implies_retag Pₛ σₛ [.ptr lₛ ot] [.callId c] pk im sz .default)
      hsafe hpool
  cases he₁
  cases he₂
  rcases hcase with hn | ⟨midₛ, tsₛ, hx, ha, hr⟩
  · cases pk <;> cases im <;> cases hn
  rw [scRel]
  icases Hsc with ⟨%hl, -, Htoken⟩
  subst lₜ
  ihave %hp := borInterp_get_pure $$ Hbor
  obtain ⟨htrees, hsnp, hsnc, hscs, hws, hwt, _⟩ := hp
  obtain ⟨midₜ, tsₜ, hs, ht, he⟩ := retag_pair lₛ hws hwt hscs hsnp hsnc htrees hin ho hx ha hr
  obtain ⟨vₛ, hrs⟩ := hs.readMem_exists
  obtain ⟨vₜ, hrt⟩ := ht.readMem_exists
  unfold borInterp borInterpInner borAuth
  icases Hbor with ⟨%Mc, %Mt, %Mₜ, %Mₛ, ⟨Hc, Hta, Ht, Hs⟩, Htaint, Hpub, #Hrel, %hc, %htag, -, -⟩
  dsimp only [tagToken]
  ihave %hpub := tkmap_lookup $$ Hta Htoken
  have hf := retag_fresh htag
  imod tkmap_insert tk σₛ.snp () hf $$ Hta with ⟨Hta, Htk⟩
  have hlt := (readMem_values _ _ _ _ hrt).1
  have hls := (readMem_values _ _ _ _ hrs).1
  ihave Hval := retag_values ht hws hc htag hpub hrt hrs $$ Hrel
  imod ghost_map_array_tag_insert _ _ vₜ σₛ.snp lₛ tk (retag_heap_fresh hf htag.2.1 lₛ.1)
    $$ Ht with ⟨Hpt, Ht⟩
  imod ghost_map_array_tag_insert _ _ vₛ σₛ.snp lₛ tk (retag_heap_fresh hf htag.2.2.1 lₛ.1)
    $$ Hs with ⟨Hps, Hs⟩
  ihave Hcont := Hsim $$ %σₛ.snp %vₜ %vₛ %hlt %hls Hval Htk Hpt Hps
  imodintro
  isplitr
  · exact pure_intro ⟨_, _, _, ht.base Pₜ⟩
  iintro %e' %efs %σₜ' %hstep
  obtain ⟨rfl, rfl, rfl⟩ := ht.inv hstep
  imodintro
  iexists Expr.val [.ptr lₛ σₛ.snp], ([] : List Expr), retagState σₛ tsₛ
  isplitr
  · exact pure_intro (hs.base Pₛ)
  iframe HPt HPs Hcont
  isplitl [Hc Hta Ht Hs Htaint Hpub]
  rotate_left
  · iapply bigSepL2_nil.mpr
    itrivial
  rw [arrayTagMap, arrayTagMap, singleton_union, singleton_union]
  iexists Mc, Mt.insert σₛ.snp (tk, ()),
    Mₜ.insert (σₛ.snp, lₛ.1) (listToHeaplet vₜ lₛ.2),
    Mₛ.insert (σₛ.snp, lₛ.1) (listToHeaplet vₛ lₛ.2)
  iframe Hc Hta Ht Hs
  isplitl [Htaint]
  · iapply hs.tainted $$ Htaint
  isplitl [Hpub]
  · iapply pubCidInterp_preserve_sub $$ Hpub
    · exact fun _ h => h
    · exact fun _ h => h
    · rfl
    · rfl
  isplit
  · iapply retag_rel he hf retag_heap_ne (fun _ _ _ _ _ h => h) $$ Hrel
  isplit
  · exact pure_intro (ht.calls hf retag_heap_ne hc)
  isplit
  · exact pure_intro (retag_tags ht hs htag hf htk hrt hrs
      (fun hne => ht.control hne hpub) (fun hne => hs.control hne hpub))
  isplit
  · exact pure_intro hs.wfAfter
  · exact pure_intro ht.wfAfter

@[rocq_alias simuliris.tree_borrows.step_laws.steps_retag.seq_loc_map]
def seqLocMap {T : Type _} (l : Loc) (n : Nat) (iv : T) : GMap Loc T :=
  match n with
  | 0 => ∅
  | m + 1 => (seqLocMap l m iv).insert (l +ₗ m) iv

@[rocq_alias simuliris.tree_borrows.step_laws.steps_retag.seq_loc_set_elem]
theorem seq_loc_set_elem {T : Type _} (l : Loc) (n : Nat) (l' : Loc) (iv v : T) :
    (seqLocMap l n iv)[l']? = some v ↔ ∃ i : Nat, i < n ∧ l' = l +ₗ i ∧ v = iv := by
  induction n with
  | zero => simp [seqLocMap]
  | succ n ih =>
    rw [seqLocMap, lookup_insert_some, ih]
    constructor
    · rintro (⟨rfl, rfl⟩ | ⟨_, i, hi, rfl, rfl⟩)
      · exact ⟨n, Nat.lt_succ_self _, rfl, rfl⟩
      · exact ⟨i, Nat.lt_succ_of_lt hi, rfl, rfl⟩
    rintro ⟨i, hi, rfl, rfl⟩
    by_cases he : i = n
    · exact .inl ⟨by rw [he], rfl⟩
    · refine .inr ⟨?_, i, by omega, rfl, rfl⟩
      intro h
      exact he (Int.ofNat_inj.mp (shiftLoc_inj l h))

@[rocq_alias simuliris.tree_borrows.step_laws.steps_retag.pointer_kind_to_access_ensuring]
def pointerKindToAccessEnsuring : PointerKind → AccessEnsuring
  | .box => .weaklyNoChildren
  | _ => .strongly

section FnEntry

variable {σ : State} {mid ts : Trees} {l : Loc} {ot nt : Tag} {c : CallId}
  {pk : PointerKind} {im : InteriorMut} {sz : Nat} {Mc : CallMap} {M : CallSet}
  {Mt : TagMap} {Mₜ : TaggedHeap} {tk : TagKind} {vₜ : Value}

private theorem retag_call_fresh (hc : CallSetInterp (TagIsUnq Mt Mₜ) Mc σ)
    (hm : Mc[c]? = some M) (hp : nt = σ.snp) : M[nt]? = none := by
  cases he : M[nt]? with
  | none => rfl
  | some L =>
    have h := ((hc.1 _ _ hm).2 _ _ he).1
    rw [hp] at h
    exact False.elim (Nat.lt_irrefl _ h)

private theorem retag_call_in (hm : Mc[c]? = some M) (L : GMap Loc LogicalProtector)
    (c' : CallId) (t : Tag) (x : Loc) (ps : LogicalProtector) (hne : t ≠ nt)
    (h : CallSetIn' Mc c' t x ps) : CallSetIn' (Mc.insert c (M.insert nt L)) c' t x ps := by
  obtain ⟨M', hm', L', hl', hx⟩ := h
  by_cases he : c' = c
  · subst c'
    have he := Option.some.inj (hm'.symm.trans hm)
    subst M'
    exact ⟨_, Std.ExtTreeMap.getElem?_insert_self .., _, lookup_insert_some.mpr (.inr ⟨hne, hl'⟩), hx⟩
  · exact ⟨_, lookup_insert_some.mpr (.inr ⟨he, hm'⟩), _, hl', hx⟩

private theorem retag_new_protected (ht : RetagStep σ mid ts l ot nt c pk im sz .fnEntry)
    (Mt : TagMap) (Mₜ : TaggedHeap)
    (htk : pointerKindToTagProtected pk im = some tk) (hlt : vₜ.length = sz)
    (i : Nat) (hi : i < sz) :
    TagProtectedFor
      (TagIsUnq (Mt.insert nt (tk, ())) (Mₜ.insert (nt, l.1) (listToHeaplet vₜ l.2)))
      c ts (l +ₗ i) nt (.ensuringAccess (pointerKindToAccessEnsuring pk)) := by
  refine tag_protected_preserved_by_access_init _ _ _ _ _ _ _ .read _ _ _ false _ _
    ht.wfMid.treeUnq ht.read ht.active ?_
  have ha := ht.create
  have ho := ht.parent
  have hn := ht.absent
  unfold applyWithinTrees at ha
  obtain ⟨tr, hl, ha⟩ := Option.bind_eq_some_iff.mp ha
  obtain ⟨tr', hc, ha⟩ := Option.bind_eq_some_iff.mp ha
  cases ha
  unfold TreesContain TreesAtBlock at ho hn
  rw [hl] at ho hn
  obtain ⟨it, hit, hlook⟩ := create_child_determined tr ot pk im .fnEntry c nt ho hn _ _ hc
  refine ⟨it, ⟨tr', Std.ExtTreeMap.getElem?_insert_self .., hlook⟩, ?_⟩
  unfold createNewItem at hit
  obtain ⟨p, hp, hit⟩ := Option.bind_eq_some_iff.mp hit
  cases hit
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
  · cases pk <;> rfl
  · cases pk with
    | box =>
      intro _
      cases htk
      refine ⟨.res, Std.ExtTreeMap.getElem?_insert_self .., ?_⟩
      dsimp only [heapletLookup, shiftLoc]
      rw [Std.ExtTreeMap.getElem?_insert_self, Option.bind_some, list_to_heaplet_nth]
      exact Option.isSome_iff_exists.mpr ⟨_, List.getElem?_eq_getElem (by omega)⟩
    | mutRef | shrRef => intro h; cases h
  · intro hn
    exact False.elim (hn ⟨rfl, rfl, by dsimp [shiftLoc, Loc']; omega⟩)
  all_goals
    cases pk <;> cases im <;> simp [retagPerm, pointerKindToTagProtected] at hp htk <;>
      subst p <;> simp [itemLookup]

private theorem retag_fn_calls (ht : RetagStep σ mid ts l ot nt c pk im sz .fnEntry)
    (hc : CallSetInterp (TagIsUnq Mt Mₜ) Mc σ) (hm : Mc[c]? = some M)
    (hf : Mt[nt]? = none) (htk : pointerKindToTagProtected pk im = some tk) (hlt : vₜ.length = sz) :
    CallSetInterp (TagIsUnq (Mt.insert nt (tk, ())) (Mₜ.insert (nt, l.1) (listToHeaplet vₜ l.2)))
      (Mc.insert c (M.insert nt (seqLocMap l sz (.ensuringAccess (pointerKindToAccessEnsuring pk)))))
      (retagState σ ts) := by
  have hc' := ht.calls (tk := tk)
    (Mₜ' := Mₜ.insert (nt, l.1) (listToHeaplet vₜ l.2)) hf retag_heap_ne hc
  constructor
  · intro cc M' hm'
    rcases lookup_insert_some.mp hm' with ⟨rfl, rfl⟩ | ⟨_, h⟩
    · obtain ⟨hin, hp⟩ := hc'.1 _ _ hm
      refine ⟨hin, ?_⟩
      intro t L hl
      rcases lookup_insert_some.mp hl with ⟨rfl, rfl⟩ | ⟨_, h⟩
      · refine ⟨ht.fresh ▸ Nat.lt_succ_self _, ?_⟩
        intro x ps hx
        obtain ⟨i, hi, rfl, rfl⟩ := (seq_loc_set_elem _ _ _ _ _).mp hx
        exact retag_new_protected ht Mt Mₜ htk hlt i hi
      · exact hp t L h
    · exact hc'.1 _ _ h
  intro c₁ M₁ c₂ M₂ t hm₁ hm₂ hd₁ hd₂
  rcases lookup_insert_some.mp hm₁ with ⟨rfl, rfl⟩ | ⟨_, h₁⟩ <;>
    rcases lookup_insert_some.mp hm₂ with ⟨rfl, rfl⟩ | ⟨_, h₂⟩
  · rfl
  · rw [mem_dom, lookup_insert_isSome'] at hd₁
    rcases hd₁ with rfl | hd
    · rw [mem_dom, retag_call_fresh hc h₂ ht.fresh] at hd₂
      contradiction
    · exact hc.2 _ _ _ _ _ hm h₂ (mem_dom.mpr hd) hd₂
  · rw [mem_dom, lookup_insert_isSome'] at hd₂
    rcases hd₂ with rfl | hd
    · rw [mem_dom, retag_call_fresh hc h₁ ht.fresh] at hd₁
      contradiction
    · exact hc.2 _ _ _ _ _ h₁ hm hd₁ (mem_dom.mpr hd)
  · exact hc.2 _ _ _ _ _ h₁ h₂ hd₁ hd₂

end FnEntry

@[rocq_alias simuliris.tree_borrows.step_laws.steps_retag.sim_retag_fnentry]
theorem sim_retag_fnentry (sz : Nat) (lₜ lₛ : Loc) (ot : Tag) (c : CallId) (pk : PointerKind)
    (im : InteriorMut) (tk : TagKind) (M : CallSet) (π : ThreadId) (Φ : Expr → Expr → IProp GF)
    (htk : pointerKindToTagProtected pk im = some tk) :
    ⊢ scRel (.ptr lₜ ot) (.ptr lₛ ot) -∗ c @@ M -∗
      (∀ nt vₜ vₛ, ⌜lₜ = lₛ⌝ -∗ ⌜vₜ.length = sz⌝ -∗ ⌜vₛ.length = sz⌝ -∗
        c @@ (M.insert nt (seqLocMap lₜ sz (.ensuringAccess (pointerKindToAccessEnsuring pk)))) -∗
        valueRel vₜ vₛ -∗ nt $$ᵏ tk -∗
        lₜ ↦t∗[tk]{nt} vₜ -∗ lₛ ↦s∗[tk]{nt} vₛ -∗
        simE Φ π (.val [.ptr lₜ nt]) (.val [.ptr lₛ nt])) -∗
      simE Φ π (.retag (.val [.ptr lₜ ot]) (.val [.callId c]) pk im sz .fnEntry)
        (.retag (.val [.ptr lₛ ot]) (.val [.callId c]) pk im sz .fnEntry) := by
  iintro #Hsc Hprot Hsim
  iapply sim_lift_base_step_both (Λ := borLang)
  dsimp only [stateInterp, sborGS_simulirisGS]
  iintro %Pₜ %Pₛ %σₜ %σₛ %pool %K ⟨⟨HPt, HPs, Hbor⟩, %hsafe⟩
  obtain ⟨hpool, hsafe⟩ := hsafe
  obtain ⟨c', ot', l', he₁, he₂, hin, ho, hcase⟩ :=
    pool_safe_implies (hi := safe_implies_retag Pₛ σₛ [.ptr lₛ ot] [.callId c] pk im sz .fnEntry)
      hsafe hpool
  cases he₁
  cases he₂
  rcases hcase with hn | ⟨midₛ, tsₛ, hx, ha, hr⟩
  · cases pk <;> cases im <;> cases hn
  rw [scRel]
  icases Hsc with ⟨%hl, -, Htoken⟩
  subst lₜ
  ihave %hp := borInterp_get_pure $$ Hbor
  obtain ⟨htrees, hsnp, hsnc, hscs, hws, hwt, _⟩ := hp
  obtain ⟨midₜ, tsₜ, hs, ht, he⟩ := retag_pair lₛ hws hwt hscs hsnp hsnc htrees hin ho hx ha hr
  obtain ⟨vₛ, hrs⟩ := hs.readMem_exists
  obtain ⟨vₜ, hrt⟩ := ht.readMem_exists
  unfold borInterp borInterpInner borAuth
  icases Hbor with ⟨%Mc, %Mt, %Mₜ, %Mₛ, ⟨Hc, Hta, Ht, Hs⟩, Htaint, Hpub, #Hrel, %hc, %htag, -, -⟩
  dsimp only [tagToken]
  ihave %hpub := tkmap_lookup $$ Hta Htoken
  have hf := retag_fresh htag
  imod tkmap_insert tk σₛ.snp () hf $$ Hta with ⟨Hta, Htk⟩
  dsimp only [callSetToken, callSetIs]
  ihave %hm := ghost_map_lookup $$ Hc Hprot
  change Mc[c]? = some M at hm
  have _hmf := retag_call_fresh hc hm ht.fresh
  let L := seqLocMap lₛ sz (LogicalProtector.ensuringAccess (pointerKindToAccessEnsuring pk))
  imod ghost_map_update (M.insert σₛ.snp L) $$ Hc Hprot with ⟨Hc, Hprot⟩
  rw [partialMap_insert]
  have hlt := (readMem_values _ _ _ _ hrt).1
  have hls := (readMem_values _ _ _ _ hrs).1
  ihave Hval := retag_values ht hws hc htag hpub hrt hrs $$ Hrel
  imod ghost_map_array_tag_insert _ _ vₜ σₛ.snp lₛ tk (retag_heap_fresh hf htag.2.1 lₛ.1)
    $$ Ht with ⟨Hpt, Ht⟩
  imod ghost_map_array_tag_insert _ _ vₛ σₛ.snp lₛ tk (retag_heap_fresh hf htag.2.2.1 lₛ.1)
    $$ Hs with ⟨Hps, Hs⟩
  ihave Hcont := Hsim $$ %σₛ.snp %vₜ %vₛ %(rfl : lₛ = lₛ) %hlt %hls Hprot Hval Htk Hpt Hps
  imodintro
  isplitr
  · exact pure_intro ⟨_, _, _, ht.base Pₜ⟩
  iintro %e' %efs %σₜ' %hstep
  obtain ⟨rfl, rfl, rfl⟩ := ht.inv hstep
  imodintro
  iexists Expr.val [.ptr lₛ σₛ.snp], ([] : List Expr), retagState σₛ tsₛ
  isplitr
  · exact pure_intro (hs.base Pₛ)
  iframe HPt HPs Hcont
  isplitl [Hc Hta Ht Hs Htaint Hpub]
  rotate_left
  · iapply bigSepL2_nil.mpr
    itrivial
  rw [arrayTagMap, arrayTagMap, singleton_union, singleton_union]
  iexists Mc.insert c (M.insert σₛ.snp L), Mt.insert σₛ.snp (tk, ()),
    Mₜ.insert (σₛ.snp, lₛ.1) (listToHeaplet vₜ lₛ.2),
    Mₛ.insert (σₛ.snp, lₛ.1) (listToHeaplet vₛ lₛ.2)
  iframe Hc Hta Ht Hs
  isplitl [Htaint]
  · iapply hs.tainted $$ Htaint
  isplitl [Hpub]
  · iapply pubCidInterp_preserve_sub $$ Hpub
    · exact fun _ h => h
    · exact fun _ h => h
    · rfl
    · rfl
  isplit
  · iapply retag_rel he hf retag_heap_ne (retag_call_in hm L) $$ Hrel
  isplit
  · exact pure_intro (retag_fn_calls ht hc hm hf htk hlt)
  isplit
  · refine pure_intro (retag_tags ht hs htag hf htk hrt hrs ?_ ?_)
    · intro t tk' x sc hne hold h
      exact ht.control hne hpub hold (loc_controlled_ext _ _ _ _ _ _ rfl rfl rfl hwt h)
    · intro t tk' x sc hne hold h
      exact hs.control hne hpub hold (loc_controlled_ext _ _ _ _ _ _ rfl rfl rfl hws h)
  isplit
  · exact pure_intro hs.wfAfter
  · exact pure_intro ht.wfAfter

private theorem retag_public_tags {σₜ σₛ : State} {midₜ tsₜ midₛ tsₛ : Trees} {l : Loc}
    {ot nt : Tag} {c : CallId} {pk : PointerKind} {im : InteriorMut} {sz : Nat} {rk : RetagKind}
    {Mt : TagMap} {Mₜ Mₛ : TaggedHeap}
    (ht : RetagStep σₜ midₜ tsₜ l ot nt c pk im sz rk)
    (hs : RetagStep σₛ midₛ tsₛ l ot nt c pk im sz rk)
    (htag : TagInterp Mt Mₜ Mₛ σₜ σₛ) (hf : Mt[nt]? = none)
    (hpub : Mt[ot]? = some (.pub, ())) :
    TagInterp (Mt.insert nt (.pub, ())) Mₜ Mₛ (retagState σₜ tsₜ) (retagState σₛ tsₛ) := by
  obtain ⟨htag, htd, hsd, hut, hus⟩ := htag
  refine ⟨?_, fun t b h => lookup_insert_isSome'.mpr (.inr (htd t b h)),
    fun t b h => lookup_insert_isSome'.mpr (.inr (hsd t b h)), hut, hus⟩
  intro t tk h
  rcases lookup_insert_some.mp h with ⟨rfl, he⟩ | ⟨hne, hold⟩
  · cases he
    refine ⟨ht.fresh ▸ Nat.lt_succ_self _, hs.fresh ▸ Nat.lt_succ_self _, (fun h => by cases h),
      ?_, ?_, retag_empty_dom hf htd hsd⟩
    · intro x sc hx
      exact (retag_heap_absent hf htd x (Option.isSome_iff_exists.mpr ⟨sc, hx⟩)).elim
    · intro x sc hx
      exact (retag_heap_absent hf hsd x (Option.isSome_iff_exists.mpr ⟨sc, hx⟩)).elim
  obtain ⟨hvt, hvs, hloc, hct, hcs, hag⟩ := htag _ _ hold
  exact ⟨Nat.lt_succ_of_lt hvt, Nat.lt_succ_of_lt hvs, hloc,
    fun x sc hhl => ht.control hne hpub hold (hct x sc hhl),
    fun x sc hhl => hs.control hne hpub hold (hcs x sc hhl), hag⟩

@[rocq_alias simuliris.tree_borrows.step_laws.steps_retag.sim_retag_public]
theorem sim_retag_public (sz : Nat) (lₜ lₛ : Loc) (ot os : Tag) (c : CallId) (pk : PointerKind)
    (im : InteriorMut) (rk : RetagKind) (π : ThreadId) (Φ : Expr → Expr → IProp GF) :
    ⊢ valueRel [.ptr lₜ ot] [.ptr lₛ os] -∗
      (∀ nt, valueRel [.ptr lₜ nt] [.ptr lₛ nt] -∗
        simE Φ π (.val [.ptr lₜ nt]) (.val [.ptr lₛ nt])) -∗
      simE Φ π (.retag (.val [.ptr lₜ ot]) (.val [.callId c]) pk im sz rk)
        (.retag (.val [.ptr lₛ ot]) (.val [.callId c]) pk im sz rk) := by
  rw [valueRel, bigSepL2_singleton.to_eq]
  iintro #Hsc Hsim
  iapply sim_lift_base_step_both (Λ := borLang)
  dsimp only [stateInterp, sborGS_simulirisGS]
  iintro %Pₜ %Pₛ %σₜ %σₛ %pool %K ⟨⟨HPt, HPs, Hbor⟩, %hsafe⟩
  obtain ⟨hpool, hsafe⟩ := hsafe
  obtain ⟨c', ot', l', he₁, he₂, hin, ho, hcase⟩ :=
    pool_safe_implies (hi := safe_implies_retag Pₛ σₛ [.ptr lₛ ot] [.callId c] pk im sz rk)
      hsafe hpool
  cases he₁
  cases he₂
  rcases hcase with hn | ⟨midₛ, tsₛ, hx, ha, hr⟩
  · cases pk <;> cases im <;> cases rk <;> cases hn
  rw [scRel]
  icases Hsc with ⟨%hl, %htagEq, Htoken⟩
  subst lₜ os
  ihave %hp := borInterp_get_pure $$ Hbor
  obtain ⟨htrees, hsnp, hsnc, hscs, hws, hwt, _⟩ := hp
  obtain ⟨midₜ, tsₜ, hs, ht, he⟩ := retag_pair lₛ hws hwt hscs hsnp hsnc htrees hin ho hx ha hr
  obtain ⟨vₛ, hrs⟩ := hs.readMem_exists
  obtain ⟨vₜ, hrt⟩ := ht.readMem_exists
  unfold borInterp borInterpInner borAuth
  icases Hbor with ⟨%Mc, %Mt, %Mₜ, %Mₛ, ⟨Hc, Hta, Ht, Hs⟩, Htaint, Hpub, #Hrel, %hc, %htag, -, -⟩
  dsimp only [tagToken]
  ihave %hpub := tkmap_lookup $$ Hta Htoken
  have hf := retag_fresh htag
  imod tkmap_insert .pub σₛ.snp () hf $$ Hta with ⟨Hta, #Htk⟩
  ihave Hcont := Hsim $$ %σₛ.snp []
  · rw [valueRel, bigSepL2_singleton.to_eq]
    dsimp only [scRel, tagToken]
    iframe Htk
    isplit <;> exact pure_intro rfl
  ihave Hval := retag_values ht hws hc htag hpub hrt hrs $$ Hrel
  imodintro
  isplitr
  · exact pure_intro ⟨_, _, _, ht.base Pₜ⟩
  iintro %e' %efs %σₜ' %hstep
  obtain ⟨rfl, rfl, rfl⟩ := ht.inv hstep
  imodintro
  iexists Expr.val [.ptr lₛ σₛ.snp], ([] : List Expr), retagState σₛ tsₛ
  isplitr
  · exact pure_intro (hs.base Pₛ)
  iframe HPt HPs Hcont
  isplitl [Hc Hta Ht Hs Htaint Hpub]
  rotate_left
  · iapply bigSepL2_nil.mpr
    itrivial
  iexists Mc, Mt.insert σₛ.snp (.pub, ()), Mₜ, Mₛ
  iframe Hc Hta Ht Hs
  isplitl [Htaint]
  · iapply hs.tainted $$ Htaint
  isplitl [Hpub]
  · iapply pubCidInterp_preserve_sub $$ Hpub
    · exact fun _ h => h
    · exact fun _ h => h
    · rfl
    · rfl
  isplit
  · iapply retag_rel he hf (fun _ _ _ => rfl) (fun _ _ _ _ _ h => h) $$ Hrel
  isplit
  · exact pure_intro (ht.calls hf (fun _ _ _ => rfl) hc)
  isplit
  · exact pure_intro (retag_public_tags ht hs htag hf hpub)
  isplit
  · exact pure_intro hs.wfAfter
  · exact pure_intro ht.wfAfter

end Lifting

end Simuliris.TreeBorrows
