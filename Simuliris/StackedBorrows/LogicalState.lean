/-
Copyright (c) Iris developers and Simuliris developers
Released under the BSD 3-Clause license as described in LICENSE.
Port of simuliris/theories/stacked_borrows/logical_state.v at 669e5f6.
-/
module

public import Simuliris.BaseLogic.GenSimProg
public import Simuliris.Simulation.Slsls
public import Simuliris.Simulation.GenLogRel
public import Simuliris.StackedBorrows.TkmapView
public import Simuliris.StackedBorrows.Defs
public import Simuliris.StackedBorrows.StepsProgress
public import Simuliris.Std.FiniteMapLookup
public import Simuliris.Std.ListLookup

import Simuliris.Simulation.Lifting
import Simuliris.StackedBorrows.StepsRetag

/-! Ghost state, interpretation of borrows, and related scalars and results. -/

@[expose] public section

namespace Simuliris.StackedBorrows
open BorLang GMap Stdpp Iris Iris.BI Iris.COFE Iris.Std BigSepM BigSepL BigSepL2

local stepindex Nat
local bi (IProp GF)

abbrev CallSet := GMap PtrId (GSet Loc)
abbrev CallMap := GMap CallId CallSet
abbrev TagMap := GMap PtrId (TagKind × Unit)
abbrev TaggedHeap := GMap (PtrId × Loc) Scalar

@[rocq_alias simuliris.stacked_borrows.logical_state.bor_stateGS]
class BorStateGS (GF : BundledGFunctors) where
  callInG : GhostMapG GF CallId CallSet (GMap CallId)
  callName : GName
  tagInG : TkmapG GF PtrId Unit
  tagName : GName
  heapViewInG : GhostMapG GF (PtrId × Loc) Scalar (GMap (PtrId × Loc))
  heapViewSourceName : GName
  heapViewTargetName : GName
  pubCallInG : GhostMapG GF CallId Unit (GMap CallId)
  pubCallName : GName
  taintedTagCollection : GhostMapG GF (PtrId × Loc) Unit (GMap (PtrId × Loc))
  taintedTagsName : GName

attribute [rocq_alias simuliris.stacked_borrows.logical_state.BorStateGS] BorStateGS.mk
attribute [rocq_alias simuliris.stacked_borrows.logical_state.call_inG] BorStateGS.callInG
attribute [rocq_alias simuliris.stacked_borrows.logical_state.call_name] BorStateGS.callName
attribute [rocq_alias simuliris.stacked_borrows.logical_state.tag_inG] BorStateGS.tagInG
attribute [rocq_alias simuliris.stacked_borrows.logical_state.tag_name] BorStateGS.tagName
attribute [rocq_alias simuliris.stacked_borrows.logical_state.heap_view_inG] BorStateGS.heapViewInG
attribute [rocq_alias simuliris.stacked_borrows.logical_state.heap_view_source_name] BorStateGS.heapViewSourceName
attribute [rocq_alias simuliris.stacked_borrows.logical_state.heap_view_target_name] BorStateGS.heapViewTargetName
attribute [rocq_alias simuliris.stacked_borrows.logical_state.pub_call_inG] BorStateGS.pubCallInG
attribute [rocq_alias simuliris.stacked_borrows.logical_state.pub_call_name] BorStateGS.pubCallName
attribute [rocq_alias simuliris.stacked_borrows.logical_state.tainted_tag_collection] BorStateGS.taintedTagCollection
attribute [rocq_alias simuliris.stacked_borrows.logical_state.tainted_tags_name] BorStateGS.taintedTagsName
attribute [reducible, instance 1100] BorStateGS.callInG
attribute [reducible, instance 1100] BorStateGS.tagInG
attribute [reducible, instance 1100] BorStateGS.heapViewInG
attribute [reducible, instance 1100] BorStateGS.pubCallInG
attribute [reducible, instance 1100] BorStateGS.taintedTagCollection

export BorStateGS (callName tagName heapViewSourceName heapViewTargetName pubCallName taintedTagsName)

@[rocq_alias simuliris.stacked_borrows.logical_state.bor_stateGpreS]
class BorStateGpreS (GF : BundledGFunctors) where
  callPreInG : GhostMapG GF CallId CallSet (GMap CallId)
  tagPreInG : TkmapG GF PtrId Unit
  heapViewPreInG : GhostMapG GF (PtrId × Loc) Scalar (GMap (PtrId × Loc))
  pubCallPreInG : GhostMapG GF CallId Unit (GMap CallId)
  taintedTagPreCollection : GhostMapG GF (PtrId × Loc) Unit (GMap (PtrId × Loc))

attribute [rocq_alias simuliris.stacked_borrows.logical_state.Build_bor_stateGpreS] BorStateGpreS.mk
attribute [rocq_alias simuliris.stacked_borrows.logical_state.call_pre_inG] BorStateGpreS.callPreInG
attribute [rocq_alias simuliris.stacked_borrows.logical_state.tag_pre_inG] BorStateGpreS.tagPreInG
attribute [rocq_alias simuliris.stacked_borrows.logical_state.heap_view_pre_inG] BorStateGpreS.heapViewPreInG
attribute [rocq_alias simuliris.stacked_borrows.logical_state.pub_call_pre_inG] BorStateGpreS.pubCallPreInG
attribute [rocq_alias simuliris.stacked_borrows.logical_state.tainted_tag_pre_collection] BorStateGpreS.taintedTagPreCollection
attribute [reducible, instance] BorStateGpreS.callPreInG
attribute [reducible, instance] BorStateGpreS.tagPreInG
attribute [reducible, instance] BorStateGpreS.heapViewPreInG
attribute [reducible, instance] BorStateGpreS.pubCallPreInG
attribute [reducible, instance] BorStateGpreS.taintedTagPreCollection

@[rocq_alias simuliris.stacked_borrows.logical_state.«bor_stateΣ»]
def borStateSig : List GFunctor.{0,0,0} :=
  [⟨constOF (HeapView CallId (Agree (DiscreteO CallSet)) (GMap CallId))⟩,
   ⟨constOF (HeapView (PtrId × Loc) (Agree (DiscreteO Scalar)) (GMap (PtrId × Loc)))⟩,
   ⟨constOF (HeapView CallId (Agree (DiscreteO Unit)) (GMap CallId))⟩,
   ⟨constOF (HeapView (PtrId × Loc) (Agree (DiscreteO Unit)) (GMap (PtrId × Loc)))⟩] ++
    tkmapSig PtrId Unit

@[instance, rocq_alias simuliris.stacked_borrows.logical_state.«subG_bor_stateΣ»]
opaque subG_borStateSig (GF : BundledGFunctors) [h : SubG borStateSig GF] : BorStateGpreS GF := {
  callPreInG := ⟨SubG.elem (fs := borStateSig) 0⟩
  tagPreInG := @subG_tkmapSig GF PtrId Unit _ _ _ _ _ h.right
  heapViewPreInG := ⟨SubG.elem (fs := borStateSig) 1⟩
  pubCallPreInG := ⟨SubG.elem (fs := borStateSig) 2⟩
  taintedTagPreCollection := ⟨SubG.elem (fs := borStateSig) 3⟩
}

variable {GF : BundledGFunctors}

section StateBijection

variable (R : Scalar → Scalar → IProp GF)

@[rocq_alias simuliris.stacked_borrows.logical_state.call_set_in]
def CallSetIn (M : CallSet) (t : PtrId) (l : Loc) := ∃ L, M[t]? = some L ∧ l ∈ L

@[rocq_alias simuliris.stacked_borrows.logical_state.call_set_in']
def CallSetIn' (M : CallMap) (c : CallId) (t : PtrId) (l : Loc) :=
  ∃ M', M[c]? = some M' ∧ CallSetIn M' t l

@[rocq_alias simuliris.stacked_borrows.logical_state.pub_loc]
def pubLoc (σₜ σₛ : State) (l : Loc) : IProp GF :=
  iprop(∀ scₜ, ⌜σₜ.shp[l]? = some scₜ⌝ → ∃ scₛ, ⌜σₛ.shp[l]? = some scₛ⌝ ∗ R scₜ scₛ)

@[rocq_alias simuliris.stacked_borrows.logical_state.priv_loc]
def PrivLoc (Mtag : TagMap) (Mₜ : TaggedHeap) (Mcall : CallMap) (t : PtrId) (l : Loc) :=
  ∃ tk, Mtag[t]? = some (tk, ()) ∧ Mₜ[(t, l)]?.isSome ∧
    (tk = .local_ ∨ (tk = .unq ∧ ∃ c, CallSetIn' Mcall c t l))

@[rocq_alias simuliris.stacked_borrows.logical_state.state_rel]
def stateRel (Mtag : TagMap) (Mₜ : TaggedHeap) (Mcall : CallMap) (σₜ σₛ : State) : IProp GF :=
  iprop(⌜dom σₛ.shp = dom σₜ.shp⌝ ∗
    ⌜σₛ.sst = σₜ.sst⌝ ∗
    ⌜σₛ.snp = σₜ.snp⌝ ∗
    ⌜σₛ.snc = σₜ.snc⌝ ∗
    ⌜σₛ.scs = σₜ.scs⌝ ∗
    ∀ l : Loc, ⌜σₜ.shp[l]?.isSome⌝ → pubLoc R σₜ σₛ l ∨ ⌜∃ t, PrivLoc Mtag Mₜ Mcall t l⌝)

@[rocq_alias simuliris.stacked_borrows.logical_state.state_rel_persistent]
instance stateRel_persistent (Mtag : TagMap) (Mₜ : TaggedHeap) (Mcall : CallMap) (σₜ σₛ : State)
    [∀ scₜ scₛ, Persistent (R scₜ scₛ)] : Persistent (stateRel R Mtag Mₜ Mcall σₜ σₛ) := by
  unfold stateRel pubLoc
  infer_instance

end StateBijection

section BijectionLemmas

variable (R : Scalar → Scalar → IProp GF)
local notation "state_rel" => stateRel R

@[rocq_alias simuliris.stacked_borrows.logical_state.state_rel_get_pure]
theorem stateRel_get_pure (Mtag : TagMap) (Mₜ : TaggedHeap) (Mcall : CallMap) (σₜ σₛ : State) :
    ⊢ state_rel Mtag Mₜ Mcall σₜ σₛ -∗ ⌜σₛ.sst = σₜ.sst ∧ σₛ.snp = σₜ.snp ∧ σₛ.snc = σₜ.snc ∧ σₛ.scs = σₜ.scs⌝ := by
  unfold stateRel
  iintro ⟨%hd, %hs, %hp, %hn, %hc, -⟩
  exact pure_intro ⟨hs, hp, hn, hc⟩

@[rocq_alias simuliris.stacked_borrows.logical_state.state_rel_stacks_eq]
theorem stateRel_stacks_eq (Mtag : TagMap) (Mₜ : TaggedHeap) (Mcall : CallMap) (σₜ σₛ : State) :
    ⊢ state_rel Mtag Mₜ Mcall σₜ σₛ -∗ ⌜σₛ.sst = σₜ.sst⌝ := by
  unfold stateRel
  iintro ⟨%hd, %hs, %hp, %hn, %hc, -⟩
  exact pure_intro hs

@[rocq_alias simuliris.stacked_borrows.logical_state.state_rel_snp_eq]
theorem stateRel_snp_eq (Mtag : TagMap) (Mₜ : TaggedHeap) (Mcall : CallMap) (σₜ σₛ : State) :
    ⊢ state_rel Mtag Mₜ Mcall σₜ σₛ -∗ ⌜σₛ.snp = σₜ.snp⌝ := by
  unfold stateRel
  iintro ⟨%hd, %hs, %hp, %hn, %hc, -⟩
  exact pure_intro hp

@[rocq_alias simuliris.stacked_borrows.logical_state.state_rel_snc_eq]
theorem stateRel_snc_eq (Mtag : TagMap) (Mₜ : TaggedHeap) (Mcall : CallMap) (σₜ σₛ : State) :
    ⊢ state_rel Mtag Mₜ Mcall σₜ σₛ -∗ ⌜σₛ.snc = σₜ.snc⌝ := by
  unfold stateRel
  iintro ⟨%hd, %hs, %hp, %hn, %hc, -⟩
  exact pure_intro hn

@[rocq_alias simuliris.stacked_borrows.logical_state.state_rel_calls_eq]
theorem stateRel_calls_eq (Mtag : TagMap) (Mₜ : TaggedHeap) (Mcall : CallMap) (σₜ σₛ : State) :
    ⊢ state_rel Mtag Mₜ Mcall σₜ σₛ -∗ ⌜σₛ.scs = σₜ.scs⌝ := by
  unfold stateRel
  iintro ⟨%hd, %hs, %hp, %hn, %hc, -⟩
  exact pure_intro hc

@[rocq_alias simuliris.stacked_borrows.logical_state.state_rel_dom_eq]
theorem stateRel_dom_eq (Mtag : TagMap) (Mₜ : TaggedHeap) (Mcall : CallMap) (σₜ σₛ : State) :
    ⊢ state_rel Mtag Mₜ Mcall σₜ σₛ -∗ ⌜dom σₜ.shp = dom σₛ.shp⌝ := by
  unfold stateRel
  iintro ⟨%hd, %hs, %hp, %hn, %hc, -⟩
  exact pure_intro hd.symm

@[rocq_alias simuliris.stacked_borrows.logical_state.state_rel_upd_pub_both]
theorem stateRel_upd_pub_both (Mtag : TagMap) (Mₜ : TaggedHeap) (Mcall : CallMap) (σₜ σₛ : State)
    (l : Loc) (scₜ scₛ : Scalar) :
    ⊢ R scₜ scₛ -∗ state_rel Mtag Mₜ Mcall σₜ σₛ -∗ state_rel Mtag Mₜ Mcall
      (stateUpdMem (fun h => h.insert l scₜ) σₜ) (stateUpdMem (fun h => h.insert l scₛ) σₛ) := by
  unfold stateRel
  iintro Hs ⟨%hd, %hs, %hp, %hn, %hc, Hrel⟩
  simp only [stateUpdMem]
  isplitr
  · ipureintro
    rw [dom_insert, dom_insert, hd]
  iframe %hs %hp %hn %hc
  iintro %l' %h
  by_cases he : l' = l
  · subst l'
    ileft
    unfold pubLoc
    iintro %scₜ' %ht
    iexists scₛ
    isplitr
    · exact pure_intro Std.ExtTreeMap.getElem?_insert_self
    rw [Std.ExtTreeMap.getElem?_insert_self] at ht
    cases ht
    iexact Hs
  · rw [lookup_insert_ne he] at h
    icases Hrel $$ %l' %h with ⟨Hpub|Hpriv⟩
    · ileft
      simp only [pubLoc, lookup_insert_ne he]
      iexact Hpub
    · iright
      iexact Hpriv

@[rocq_alias simuliris.stacked_borrows.logical_state.priv_loc_upd_insert]
theorem privLoc_upd_insert (Mtag : TagMap) (Mₜ : TaggedHeap) (Mcall : CallMap)
    (t : PtrId) (l : Loc) (t' : PtrId) (l' : Loc) (sc : Scalar) (h : PrivLoc Mtag Mₜ Mcall t l) :
    PrivLoc Mtag (Mₜ.insert (t', l') sc) Mcall t l := by
  obtain ⟨tk, ht, hs, hi⟩ := h
  refine ⟨tk, ht, ?_, hi⟩
  by_cases he : (t, l) = (t', l')
  · rw [he, Std.ExtTreeMap.getElem?_insert_self]; rfl
  · rw [lookup_insert_ne he]
    exact hs

@[rocq_alias simuliris.stacked_borrows.logical_state.state_rel_upd_priv_target]
theorem stateRel_upd_priv_target (Mtag : TagMap) (Mₜ : TaggedHeap) (Mcall : CallMap) (σₜ σₛ : State)
    (l : Loc) (t : PtrId) (sc : Scalar) (hsome : σₜ.shp[l]?.isSome)
    (hpriv : PrivLoc Mtag Mₜ Mcall t l) :
    ⊢ state_rel Mtag Mₜ Mcall σₜ σₛ -∗ state_rel Mtag (Mₜ.insert (t, l) sc) Mcall
      (stateUpdMem (fun h => h.insert l sc) σₜ) σₛ := by
  unfold stateRel
  iintro ⟨%hd, %hs, %hp, %hn, %hc, Hrel⟩
  simp only [stateUpdMem]
  isplitr
  · ipureintro
    rw [dom_insert_lookup _ _ _ hsome]
    exact hd
  iframe %hs %hp %hn %hc
  iintro %l' %h
  by_cases he : l' = l
  · subst l'
    iright
    exact pure_intro ⟨t, privLoc_upd_insert _ _ _ _ _ _ _ _ hpriv⟩
  · rw [lookup_insert_ne he] at h
    icases Hrel $$ %l' %h with ⟨Hpub|%hpv⟩
    · ileft
      simp only [pubLoc, lookup_insert_ne he]
      iexact Hpub
    · iright
      obtain ⟨t', ht'⟩ := hpv
      exact pure_intro ⟨t', privLoc_upd_insert _ _ _ _ _ _ _ _ ht'⟩

@[rocq_alias simuliris.stacked_borrows.logical_state.state_rel_upd_priv_source]
theorem stateRel_upd_priv_source (Mtag : TagMap) (Mₜ : TaggedHeap) (Mcall : CallMap) (σₜ σₛ : State)
    (l : Loc) (t : PtrId) (sc : Scalar) (hsome : σₜ.shp[l]?.isSome)
    (hpriv : PrivLoc Mtag Mₜ Mcall t l) :
    ⊢ state_rel Mtag Mₜ Mcall σₜ σₛ -∗ state_rel Mtag Mₜ Mcall σₜ
      (stateUpdMem (fun h => h.insert l sc) σₛ) := by
  unfold stateRel
  iintro ⟨%hd, %hs, %hp, %hn, %hc, Hrel⟩
  simp only [stateUpdMem]
  isplitr
  · ipureintro
    have hsrc : σₛ.shp[l]?.isSome := by rw [← mem_dom, hd, mem_dom]; exact hsome
    rw [dom_insert_lookup _ _ _ hsrc]
    exact hd
  iframe %hs %hp %hn %hc
  iintro %l' %h
  by_cases he : l' = l
  · subst l'
    iright
    exact pure_intro ⟨t, hpriv⟩
  · icases Hrel $$ %l' %h with ⟨Hpub|%hpv⟩
    · ileft
      simp only [pubLoc, lookup_insert_ne he]
      iexact Hpub
    · iright
      exact pure_intro hpv

@[rocq_alias simuliris.stacked_borrows.logical_state.state_rel_pub_if_not_priv]
theorem stateRel_pub_if_not_priv (Mtag : TagMap) (Mₜ : TaggedHeap) (Mcall : CallMap) (σₜ σₛ : State) (l : Loc) :
    ⊢ ⌜σₜ.shp[l]?.isSome⌝ -∗ state_rel Mtag Mₜ Mcall σₜ σₛ -∗
      ⌜∀ t, ¬ PrivLoc Mtag Mₜ Mcall t l⌝ -∗ pubLoc R σₜ σₛ l := by
  unfold stateRel
  iintro %h ⟨-, -, -, -, -, Hrel⟩ %hn
  icases Hrel $$ %l %h with ⟨Hpub|%hp⟩
  · iexact Hpub
  · obtain ⟨t, ht⟩ := hp
    exact False.elim (hn t ht)

@[rocq_alias simuliris.stacked_borrows.logical_state.state_rel_heap_lookup_Some]
theorem stateRel_heap_lookup_Some (Mtag : TagMap) (Mₜ : TaggedHeap) (Mcall : CallMap) (σₜ σₛ : State) :
    ⊢ state_rel Mtag Mₜ Mcall σₜ σₛ -∗
      ∀ l : Loc, ⌜σₜ.shp[l]?.isSome⌝ ↔ ⌜σₛ.shp[l]?.isSome⌝ := by
  unfold stateRel
  iintro ⟨%hd, -⟩
  iintro %l
  have h : σₜ.shp[l]?.isSome ↔ σₛ.shp[l]?.isSome := by rw [← mem_dom, ← mem_dom, hd]
  isplit
  · iintro %ht
    exact pure_intro (h.mp ht)
  · iintro %hs
    exact pure_intro (h.mpr hs)

@[rocq_alias simuliris.stacked_borrows.logical_state.state_rel_pub_or_priv]
theorem stateRel_pub_or_priv (Mtag : TagMap) (Mₜ : TaggedHeap) (Mcall : CallMap) (σₜ σₛ : State) (l : Loc) :
    ⊢ ⌜σₜ.shp[l]?.isSome⌝ -∗ state_rel Mtag Mₜ Mcall σₜ σₛ -∗
      pubLoc R σₜ σₛ l ∨ ⌜∃ t, PrivLoc Mtag Mₜ Mcall t l⌝ := by
  unfold stateRel
  iintro Hsome ⟨-, -, -, -, -, Hl⟩
  iapply Hl $$ %l Hsome

@[rocq_alias simuliris.stacked_borrows.logical_state.pub_loc_lookup]
theorem pubLoc_lookup (σₜ σₛ : State) (l : Loc) :
    ⊢ ⌜σₜ.shp[l]?.isSome⌝ -∗ pubLoc R σₜ σₛ l -∗
      ∃ scₜ scₛ, ⌜σₜ.shp[l]? = some scₜ ∧ σₛ.shp[l]? = some scₛ⌝ ∗ R scₜ scₛ := by
  unfold pubLoc
  iintro %h Hpub
  obtain ⟨scₜ, ht⟩ := Option.isSome_iff_exists.mp h
  icases Hpub $$ %scₜ %ht with ⟨%scₛ, %hs, Hsc⟩
  iexists scₜ, scₛ
  iframe Hsc
  exact pure_intro ⟨ht, hs⟩

end BijectionLemmas

section CallDefs

@[rocq_alias simuliris.stacked_borrows.logical_state.call_set_is]
def callSetIs (callGname : GName) [GhostMapG GF CallId CallSet (GMap CallId)]
    (c : CallId) (M : CallSet) : IProp GF :=
  ghost_map_elem callGname (.own 1) c M

@[rocq_alias simuliris.stacked_borrows.logical_state.call_set_interp]
def CallSetInterp (M : CallMap) (σ : State) : Prop :=
  ∀ (c : CallId) (M' : CallSet), M[c]? = some M' →
    c ∈ σ.scs ∧ ∀ (t : PtrId) (L : GSet Loc), M'[t]? = some L →
      t < σ.snp ∧ ∀ l ∈ L, ∃ s pm, σ.sst[l]? = some s ∧
        Item.mk pm (.tagged t) (some c) ∈ s ∧ pm ≠ .disabled

@[rocq_alias simuliris.stacked_borrows.logical_state.loc_protected_by]
def LocProtectedBy (σ : State) (t : PtrId) (l : Loc) (c : CallId) :=
  c ∈ σ.scs ∧ t < σ.snp ∧ ∃ stk pm, σ.sst[l]? = some stk ∧
    Item.mk pm (.tagged t) (some c) ∈ stk ∧ pm ≠ .disabled

@[rocq_alias simuliris.stacked_borrows.logical_state.call_set_interp_access]
theorem callSetInterp_access (M : CallMap) (σ : State) (c : CallId) (t : PtrId) (l : Loc)
    (hi : CallSetInterp M σ) (h : CallSetIn' M c t l) : LocProtectedBy σ t l c := by
  obtain ⟨M', hm, L, hm', hl⟩ := h
  obtain ⟨hc, hi'⟩ := hi c M' hm
  obtain ⟨ht, hi''⟩ := hi' t L hm'
  exact ⟨hc, ht, hi'' l hl⟩

@[rocq_alias simuliris.stacked_borrows.logical_state.call_set_interp_remove]
theorem callSetInterp_remove (c : CallId) (M : CallMap) (σ : State)
    (hi : CallSetInterp M σ) :
    CallSetInterp (M.erase c) (stateUpdCalls (fun cs => cs \ {c}) σ) := by
  intro c' M' h
  by_cases he : c' = c
  · subst c'
    simp at h
  rw [lookup_erase_ne he] at h
  obtain ⟨hc, hp⟩ := hi c' M' h
  refine ⟨mem_diff.mpr ⟨hc, fun hh => he (mem_singleton.mp hh)⟩, ?_⟩
  intro t S hs
  obtain ⟨ht, hl⟩ := hp t S hs
  exact ⟨ht, hl⟩

@[rocq_alias simuliris.stacked_borrows.logical_state.loc_protected_by_source]
theorem locProtectedBy_source (R : Scalar → Scalar → IProp GF)
    (Mtag : TagMap) (Mₜ : TaggedHeap) (Mcall : CallMap) (σₜ σₛ : State) :
    ⊢ stateRel R Mtag Mₜ Mcall σₜ σₛ -∗
      ∀ t l c, ⌜LocProtectedBy σₜ t l c⌝ -∗ ⌜LocProtectedBy σₛ t l c⌝ := by
  unfold stateRel
  iintro ⟨-, %hs, %hp, -, %hc, -⟩ %t %l %c %h
  obtain ⟨h₁, h₂, stk, pm, hstk, hit, hpm⟩ := h
  ipureintro
  rw [LocProtectedBy, hc, hp, hs]
  exact ⟨h₁, h₂, stk, pm, hstk, hit, hpm⟩

end CallDefs

abbrev callSetToken [BorStateGS GF] := callSetIs (GF := GF) (callName GF)

scoped notation:50 c:51 " @@ " M:51 => callSetToken c M

section HeapDefs

@[rocq_alias simuliris.stacked_borrows.logical_state.bor_state_pre]
def BorStatePre (l : Loc) (t : PtrId) (tk : TagKind) (σ : State) : Prop :=
  match tk with
  | .local_ => True
  | _ => ∃ st pm pro, σ.sst[l]? = some st ∧
      Item.mk pm (.tagged t) pro ∈ st ∧ pm ≠ .disabled

@[rocq_alias simuliris.stacked_borrows.logical_state.loc_protected_bor_state_pre]
theorem locProtected_borStatePre (l : Loc) (t : PtrId) (c : CallId) (σ : State) (tk : TagKind)
    (h : LocProtectedBy σ t l c) : BorStatePre l t tk σ := by
  obtain ⟨_, _, stk, pm, hs, hit, hpm⟩ := h
  cases tk <;> first | trivial | exact ⟨stk, pm, some c, hs, hit, hpm⟩

@[rocq_alias simuliris.stacked_borrows.logical_state.bor_state_own]
def BorStateOwn (l : Loc) (t : PtrId) (tk : TagKind) (σ : State) : Prop :=
  match tk with
  | .local_ => σ.sst[l]? = some [⟨.unique, .tagged t, none⟩]
  | .unq => ∃ st, σ.sst[l]? = some st ∧ ∃ opro st', st = ⟨.unique, .tagged t, opro⟩ :: st'
  | .pub => ∃ st, σ.sst[l]? = some st ∧ t ∈ activeSRO st

@[rocq_alias simuliris.stacked_borrows.logical_state.bor_state_own_some_stack]
theorem borStateOwn_some_stack (l : Loc) (t : PtrId) (tk : TagKind) (σ : State)
    (h : BorStateOwn l t tk σ) : ∃ stk, σ.sst[l]? = some stk := by
  cases tk with
  | pub | unq => obtain ⟨stk, hs, _⟩ := h; exact ⟨stk, hs⟩
  | local_ => exact ⟨_, h⟩

@[rocq_alias simuliris.stacked_borrows.logical_state.loc_controlled]
def LocControlled (l : Loc) (t : PtrId) (tk : TagKind) (sc : Scalar) (σ : State) :=
  BorStatePre l t tk σ → BorStateOwn l t tk σ ∧ σ.shp[l]? = some sc

@[rocq_alias simuliris.stacked_borrows.logical_state.loc_controlled_local]
theorem locControlled_local (l : Loc) (t : PtrId) (sc : Scalar) (σ : State)
    (h : LocControlled l t .local_ sc σ) :
    σ.sst[l]? = some [⟨.unique, .tagged t, none⟩] ∧ σ.shp[l]? = some sc :=
  h trivial

@[rocq_alias simuliris.stacked_borrows.logical_state.loc_controlled_unq]
theorem locControlled_unq (l : Loc) (t : PtrId) (sc : Scalar) (s : Stack) (σ : State)
    (h : LocControlled l t .unq sc σ) (hs : σ.sst[l]? = some s)
    (hit : ∃ pm opro, Item.mk pm (.tagged t) opro ∈ s ∧ pm ≠ .disabled) :
    (∃ s' op, s = ⟨.unique, .tagged t, op⟩ :: s') ∧ σ.shp[l]? = some sc := by
  obtain ⟨pm, opro, hi, hp⟩ := hit
  obtain ⟨⟨st', hs', op, s', he⟩, hm⟩ := h ⟨s, pm, opro, hs, hi, hp⟩
  exact ⟨⟨s', op, (Option.some.inj (hs.symm.trans hs')).trans he⟩, hm⟩

@[rocq_alias simuliris.stacked_borrows.logical_state.loc_controlled_pub]
theorem locControlled_pub (l : Loc) (t : PtrId) (sc : Scalar) (σ : State) (s : Stack)
    (h : LocControlled l t .pub sc σ) (hs : σ.sst[l]? = some s)
    (hit : ∃ pm opro, Item.mk pm (.tagged t) opro ∈ s ∧ pm ≠ .disabled) :
    t ∈ activeSRO s ∧ σ.shp[l]? = some sc := by
  obtain ⟨pm, opro, hi, hp⟩ := hit
  obtain ⟨⟨st', hs', hact⟩, hm⟩ := h ⟨s, pm, opro, hs, hi, hp⟩
  rw [Option.some.inj (hs.symm.trans hs')]
  exact ⟨hact, hm⟩

@[rocq_alias simuliris.stacked_borrows.logical_state.loc_controlled_mem_insert_ne]
theorem locControlled_mem_insert_ne (l l' : Loc) (t : PtrId) (tk : TagKind) (sc sc' : Scalar)
    (σ : State) (he : l ≠ l') (h : LocControlled l t tk sc σ) :
    LocControlled l t tk sc (stateUpdMem (fun m => m.insert l' sc') σ) := by
  intro hp
  obtain ⟨ho, hm⟩ := h hp
  exact ⟨ho, (lookup_insert_ne he).trans hm⟩

@[rocq_alias simuliris.stacked_borrows.logical_state.loc_controlled_mem_insert]
theorem locControlled_mem_insert (l : Loc) (t : PtrId) (tk : TagKind) (sc sc' : Scalar)
    (σ : State) (h : LocControlled l t tk sc σ) :
    LocControlled l t tk sc' (stateUpdMem (fun m => m.insert l sc') σ) := by
  intro hp
  obtain ⟨ho, _⟩ := h hp
  exact ⟨ho, Std.ExtTreeMap.getElem?_insert_self⟩

section Local

@[rocq_alias simuliris.stacked_borrows.logical_state.loc_controlled_local_unique]
theorem locControlled_local_unique (l : Loc) (t t' : PtrId) (sc sc' : Scalar) (σ : State)
    (h : LocControlled l t .local_ sc σ) (h' : LocControlled l t' .local_ sc' σ) :
    t' = t ∧ sc' = sc := by
  obtain ⟨ho, hm⟩ := h trivial
  obtain ⟨ho', hm'⟩ := h' trivial
  refine ⟨?_, Option.some.inj (hm'.symm.trans hm)⟩
  simp only [BorStateOwn] at ho ho'
  rw [ho] at ho'
  cases ho'
  rfl

@[rocq_alias simuliris.stacked_borrows.logical_state.loc_controlled_local_pre]
theorem locControlled_local_pre (l : Loc) (t t' : PtrId) (tk' : TagKind) (sc : Scalar) (σ : State)
    (h : LocControlled l t .local_ sc σ) (hp : BorStatePre l t' tk' σ) :
    tk' = .local_ ∨ t' = t := by
  obtain ⟨he, _⟩ := locControlled_local _ _ _ _ h
  cases tk' with
  | local_ => exact .inl rfl
  | pub | unq =>
    obtain ⟨stk, pm, pro, hs, hi, _⟩ := hp
    rw [he] at hs
    cases hs
    cases List.mem_singleton.mp hi
    exact .inr rfl

@[rocq_alias simuliris.stacked_borrows.logical_state.bor_state_local_own_exclusive]
theorem borState_local_own_exclusive (l : Loc) (t t' : PtrId) (tk' : TagKind) (σ : State)
    (h : BorStateOwn l t .local_ σ) (h' : BorStateOwn l t' tk' σ) :
    (tk' = .unq ∨ tk' = .local_) ∧ t = t' := by
  cases tk' with
  | pub =>
    obtain ⟨st, hs, ha⟩ := h'
    rw [show σ.sst[l]? = _ from h] at hs
    cases hs
    simp [activeSRO] at ha
  | unq =>
    obtain ⟨st, hs, pro, st', rfl⟩ := h'
    rw [show σ.sst[l]? = _ from h] at hs
    cases hs
    exact ⟨.inl rfl, rfl⟩
  | local_ =>
    simp only [BorStateOwn] at h h'
    rw [h] at h'
    cases h'
    exact ⟨.inr rfl, rfl⟩

@[rocq_alias simuliris.stacked_borrows.logical_state.bor_state_unq_own_exclusive]
theorem borState_unq_own_exclusive (l : Loc) (t t' : PtrId) (tk' : TagKind) (σ : State)
    (h : BorStateOwn l t .unq σ) (h' : BorStateOwn l t' tk' σ) :
    (tk' = .unq ∨ tk' = .local_) ∧ t = t' := by
  obtain ⟨stk, hs, pro, stk', rfl⟩ := h
  cases tk' with
  | pub =>
    obtain ⟨st, hs', ha⟩ := h'
    rw [hs] at hs'
    cases hs'
    simp [activeSRO] at ha
  | unq =>
    obtain ⟨st, hs', pro', st', rfl⟩ := h'
    rw [hs'] at hs
    cases hs
    exact ⟨.inl rfl, rfl⟩
  | local_ =>
    simp only [BorStateOwn] at h'
    rw [hs] at h'
    cases h'
    exact ⟨.inr rfl, rfl⟩

@[rocq_alias simuliris.stacked_borrows.logical_state.loc_controlled_local_authoritative]
theorem locControlled_local_authoritative (l : Loc) (t t' : PtrId) (tk' : TagKind)
    (sc sc' : Scalar) (σ : State) (f : Mem → Mem)
    (h : LocControlled l t .local_ sc (stateUpdMem f σ))
    (h' : LocControlled l t' tk' sc' σ) (hne : t ≠ t') :
    LocControlled l t' tk' sc' (stateUpdMem f σ) := by
  intro hp
  obtain ⟨ho, _⟩ := h' hp
  refine ⟨ho, ?_⟩
  exact False.elim (hne (borState_local_own_exclusive l t t' tk' (stateUpdMem f σ)
    (h trivial).1 ho).2)

@[rocq_alias simuliris.stacked_borrows.logical_state.loc_controlled_protected_authoritative]
theorem locControlled_protected_authoritative (l : Loc) (t t' : PtrId) (tk' : TagKind)
    (sc sc' : Scalar) (σ : State) (f : Mem → Mem) (c : CallId)
    (hprot : LocProtectedBy (stateUpdMem f σ) t l c)
    (h : LocControlled l t .unq sc (stateUpdMem f σ))
    (h' : LocControlled l t' tk' sc' σ) (hne : t ≠ t') :
    LocControlled l t' tk' sc' (stateUpdMem f σ) := by
  intro hp
  obtain ⟨ho, _⟩ := h' hp
  refine ⟨ho, ?_⟩
  have hpre := locProtected_borStatePre _ _ _ _ .unq hprot
  obtain ⟨ho', _⟩ := h hpre
  exact False.elim (hne (borState_unq_own_exclusive l t t' tk' (stateUpdMem f σ) ho' ho).2)

end Local

@[rocq_alias simuliris.stacked_borrows.logical_state.dom_agree_on_tag]
def DomAgreeOnTag (Mₜ Mₛ : TaggedHeap) (t : PtrId) :=
  (∀ l : Loc, Mₜ[(t, l)]?.isSome → Mₛ[(t, l)]?.isSome) ∧
  (∀ l : Loc, Mₛ[(t, l)]?.isSome → Mₜ[(t, l)]?.isSome)

@[rocq_alias simuliris.stacked_borrows.logical_state.dom_agree_on_tag_upd_ne_target]
theorem domAgreeOnTag_upd_ne_target (Mₜ Mₛ : TaggedHeap) (t t' : PtrId) (l : Loc) (sc : Scalar)
    (hne : t ≠ t') (h : DomAgreeOnTag Mₜ Mₛ t') :
    DomAgreeOnTag (Mₜ.insert (t, l) sc) Mₛ t' := by
  obtain ⟨ht, hs⟩ := h
  constructor
  · intro l' h
    apply ht
    rcases lookup_insert_isSome.mp h with he | ⟨_, h'⟩
    · exact False.elim (hne (congrArg Prod.fst he.symm))
    · exact h'
  · intro l' h
    exact lookup_insert_isSome.mpr (.inr ⟨fun he => hne (congrArg Prod.fst he.symm), hs l' h⟩)

@[rocq_alias simuliris.stacked_borrows.logical_state.dom_agree_on_tag_upd_ne_source]
theorem domAgreeOnTag_upd_ne_source (Mₜ Mₛ : TaggedHeap) (t t' : PtrId) (l : Loc) (sc : Scalar)
    (hne : t ≠ t') (h : DomAgreeOnTag Mₜ Mₛ t') :
    DomAgreeOnTag Mₜ (Mₛ.insert (t, l) sc) t' := by
  obtain ⟨ht, hs⟩ := h
  constructor
  · intro l' h
    exact lookup_insert_isSome.mpr (.inr ⟨fun he => hne (congrArg Prod.fst he.symm), ht l' h⟩)
  · intro l' h
    apply hs
    rcases lookup_insert_isSome.mp h with he | ⟨_, h'⟩
    · exact False.elim (hne (congrArg Prod.fst he.symm))
    · exact h'

@[rocq_alias simuliris.stacked_borrows.logical_state.dom_agree_on_tag_upd_target]
theorem domAgreeOnTag_upd_target (Mₜ Mₛ : TaggedHeap) (t : PtrId) (l : Loc) (sc : Scalar)
    (hl : Mₜ[(t, l)]?.isSome) (h : DomAgreeOnTag Mₜ Mₛ t) :
    DomAgreeOnTag (Mₜ.insert (t, l) sc) Mₛ t := by
  obtain ⟨ht, hs⟩ := h
  constructor
  · intro l' h
    apply ht
    rcases lookup_insert_isSome.mp h with he | ⟨_, h'⟩
    · rw [he]; exact hl
    · exact h'
  · intro l' h
    exact lookup_insert_isSome'.mpr (.inr (hs l' h))

@[rocq_alias simuliris.stacked_borrows.logical_state.dom_agree_on_tag_upd_source]
theorem domAgreeOnTag_upd_source (Mₜ Mₛ : TaggedHeap) (t : PtrId) (l : Loc) (sc : Scalar)
    (hl : Mₛ[(t, l)]?.isSome) (h : DomAgreeOnTag Mₜ Mₛ t) :
    DomAgreeOnTag Mₜ (Mₛ.insert (t, l) sc) t := by
  obtain ⟨ht, hs⟩ := h
  constructor
  · intro l' h
    exact lookup_insert_isSome'.mpr (.inr (ht l' h))
  · intro l' h
    apply hs
    rcases lookup_insert_isSome.mp h with he | ⟨_, h'⟩
    · rw [he]; exact hl
    · exact h'

@[rocq_alias simuliris.stacked_borrows.logical_state.dom_agree_on_tag_lookup_target]
theorem domAgreeOnTag_lookup_target (Mₜ Mₛ : TaggedHeap) (t : PtrId) (l : Loc)
    (h : DomAgreeOnTag Mₜ Mₛ t) (hl : Mₜ[(t, l)]?.isSome) : Mₛ[(t, l)]?.isSome :=
  h.1 l hl

@[rocq_alias simuliris.stacked_borrows.logical_state.dom_agree_on_tag_lookup_source]
theorem domAgreeOnTag_lookup_source (Mₜ Mₛ : TaggedHeap) (t : PtrId) (l : Loc)
    (h : DomAgreeOnTag Mₜ Mₛ t) (hl : Mₛ[(t, l)]?.isSome) : Mₜ[(t, l)]?.isSome :=
  h.2 l hl

@[rocq_alias simuliris.stacked_borrows.logical_state.dom_agree_on_tag_not_elem]
theorem domAgreeOnTag_not_elem (Mₜ Mₛ : TaggedHeap) (t : PtrId)
    (ht : ∀ l : Loc, Mₜ[(t, l)]? = none) (hs : ∀ l : Loc, Mₛ[(t, l)]? = none) :
    DomAgreeOnTag Mₜ Mₛ t := by
  constructor <;> intro l <;> rw [ht, hs] <;> exact id

@[rocq_alias simuliris.stacked_borrows.logical_state.dom_agree_on_tag_difference]
theorem domAgreeOnTag_difference (M₁ₜ M₁ₛ M₂ₜ M₂ₛ : TaggedHeap) (t : PtrId)
    (h₁ : DomAgreeOnTag M₁ₜ M₁ₛ t) (h₂ : DomAgreeOnTag M₂ₜ M₂ₛ t) :
    DomAgreeOnTag (M₁ₜ ∖ₘ M₂ₜ) (M₁ₛ ∖ₘ M₂ₛ) t := by
  constructor <;> intro l <;> rw [lookup_difference_isSome, lookup_difference_isSome]
  · exact fun h => ⟨h₁.1 l h.1, mt (h₂.2 l) h.2⟩
  · exact fun h => ⟨h₁.2 l h.1, mt (h₂.1 l) h.2⟩

@[rocq_alias simuliris.stacked_borrows.logical_state.dom_agree_on_tag_union]
theorem domAgreeOnTag_union (M₁ₜ M₁ₛ M₂ₜ M₂ₛ : TaggedHeap) (t : PtrId)
    (h₁ : DomAgreeOnTag M₁ₜ M₁ₛ t) (h₂ : DomAgreeOnTag M₂ₜ M₂ₛ t) :
    DomAgreeOnTag (M₁ₜ ∪ₘ M₂ₜ) (M₁ₛ ∪ₘ M₂ₛ) t := by
  constructor <;> intro l <;> rw [lookup_union_isSome, lookup_union_isSome]
  · exact Or.imp (h₁.1 l) (h₂.1 l)
  · exact Or.imp (h₁.2 l) (h₂.2 l)

@[rocq_alias simuliris.stacked_borrows.logical_state.tag_interp]
def TagInterp (M : TagMap) (Mₜ Mₛ : TaggedHeap) (σₜ σₛ : State) : Prop :=
  (∀ (t : PtrId) tk, M[t]? = some (tk, ()) →
    t < σₜ.snp ∧ t < σₛ.snp ∧
    (∀ (l : Loc) scₜ, Mₜ[(t, l)]? = some scₜ → LocControlled l t tk scₜ σₜ) ∧
    (∀ (l : Loc) scₛ, Mₛ[(t, l)]? = some scₛ → LocControlled l t tk scₛ σₛ) ∧
    DomAgreeOnTag Mₜ Mₛ t) ∧
  (∀ (t : PtrId) (l : Loc), Mₜ[(t, l)]?.isSome → M[t]?.isSome) ∧
  (∀ (t : PtrId) (l : Loc), Mₛ[(t, l)]?.isSome → M[t]?.isSome)

end HeapDefs

abbrev tagToken [BorStateGS GF] (p : PtrId) (tk : TagKind) : IProp GF :=
  tkmapElem (tagName GF) p tk ()

scoped notation:50 p:51 " $$ᵏ " tk:51 => tagToken p tk

@[rocq_alias simuliris.stacked_borrows.logical_state.tk_to_frac]
def tkToFrac : TagKind → DFrac
  | .pub => .discard
  | _ => .own 1

abbrev heapViewTarget [BorStateGS GF] (tk : TagKind) (t : PtrId) (l : Loc) (sc : Scalar) : IProp GF :=
  ghost_map_elem (heapViewTargetName GF) (tkToFrac tk) (t, l) sc

abbrev heapViewSource [BorStateGS GF] (tk : TagKind) (t : PtrId) (l : Loc) (sc : Scalar) : IProp GF :=
  ghost_map_elem (heapViewSourceName GF) (tkToFrac tk) (t, l) sc

scoped notation:50 l:51 " ↦t[" tk "]{" t "} " sc:51 => heapViewTarget tk t l sc
scoped notation:50 l:51 " ↦s[" tk "]{" t "} " sc:51 => heapViewSource tk t l sc

section PublicCallIds
variable [BorStateGS GF]

@[rocq_alias simuliris.stacked_borrows.logical_state.pub_cid]
def pubCid (c : CallId) : IProp GF := ghost_map_elem (pubCallName GF) .discard c ()

@[rocq_alias simuliris.stacked_borrows.logical_state.pub_cid_persistent]
instance pubCid_persistent (c : CallId) : Persistent (pubCid (GF := GF) c) := by
  unfold pubCid
  infer_instance

@[rocq_alias simuliris.stacked_borrows.logical_state.call_id_is_public]
def callIdIsPublic (σₜ σₛ : State) (c : CallId) : IProp GF :=
  iprop(⌜c ∉ σₜ.scs ∧ c ∉ σₛ.scs ∧ c < σₜ.snc ∧ c < σₛ.snc⌝ ∨ c @@ ∅)

@[rocq_alias simuliris.stacked_borrows.logical_state.pub_cid_interp]
def pubCidInterp (σₜ σₛ : State) : IProp GF :=
  iprop(∃ M : GMap CallId Unit, ghost_map_auth (pubCallName GF) (.own 1) M ∗
    [∗map] c ↦ _u ∈ M, callIdIsPublic σₜ σₛ c ∗ pubCid c)

@[rocq_alias simuliris.stacked_borrows.logical_state.call_id_is_public_mono]
theorem callIdIsPublic_mono (σₜ σₛ σₜ' σₛ' : State) (c : CallId)
    (ht : c ∉ σₜ.scs ∧ c < σₜ.snc → c ∉ σₜ'.scs)
    (hs : c ∉ σₛ.scs ∧ c < σₛ.snc → c ∉ σₛ'.scs)
    (hlt : σₜ.snc ≤ σₜ'.snc) (hls : σₛ.snc ≤ σₛ'.snc) :
    ⊢ callIdIsPublic σₜ σₛ c -∗ callIdIsPublic σₜ' σₛ' c := by
  unfold callIdIsPublic
  iintro ⟨%ha|Hown⟩
  · ileft
    obtain ⟨hnt, hns, hct, hcs⟩ := ha
    exact pure_intro ⟨ht ⟨hnt, hct⟩, hs ⟨hns, hcs⟩,
      Nat.lt_of_lt_of_le hct hlt, Nat.lt_of_lt_of_le hcs hls⟩
  · iright
    iexact Hown

@[rocq_alias simuliris.stacked_borrows.logical_state.pub_cid_interp_preserve]
theorem pubCidInterp_preserve (σₜ σₛ σₜ' σₛ' : State)
    (ht : ∀ c : CallId, c ∈ σₜ'.scs → σₜ.snc ≤ c ∨ c ∈ σₜ.scs)
    (hs : ∀ c : CallId, c ∈ σₛ'.scs → σₛ.snc ≤ c ∨ c ∈ σₛ.scs)
    (hlt : σₜ.snc ≤ σₜ'.snc) (hls : σₛ.snc ≤ σₛ'.snc) :
    ⊢ pubCidInterp σₜ σₛ -∗ pubCidInterp σₜ' σₛ' := by
  unfold pubCidInterp
  iintro ⟨%M, Hauth, Hpub⟩
  iexists M
  iframe Hauth
  iapply bigSepM_mono $$ Hpub
  intro c _ _
  iintro ⟨Hc, $⟩
  iapply callIdIsPublic_mono _ _ _ _ _ _ _ hlt hls $$ Hc
  · rintro ⟨hn, hl⟩ h
    exact hn ((ht c h).resolve_left (Nat.not_le.mpr hl))
  · rintro ⟨hn, hl⟩ h
    exact hn ((hs c h).resolve_left (Nat.not_le.mpr hl))

@[rocq_alias simuliris.stacked_borrows.logical_state.pub_cid_interp_preserve_sub]
theorem pubCidInterp_preserve_sub (σₜ σₛ σₜ' σₛ' : State)
    (ht : σₜ'.scs ⊆ σₜ.scs) (hs : σₛ'.scs ⊆ σₛ.scs)
    (hlt : σₜ.snc = σₜ'.snc) (hls : σₛ.snc = σₛ'.snc) :
    ⊢ pubCidInterp σₜ σₛ -∗ pubCidInterp σₜ' σₛ' := by
  refine pubCidInterp_preserve σₜ σₛ σₜ' σₛ' ?_ ?_ (Nat.le_of_eq hlt) (Nat.le_of_eq hls)
  · exact fun _ h => .inr (ht _ h)
  · exact fun _ h => .inr (hs _ h)

@[rocq_alias simuliris.stacked_borrows.logical_state.pub_cid_interp_preserve_initcall]
theorem pubCidInterp_preserve_initCall (σₜ σₛ σₜ' σₛ' : State)
    (ht : σₜ'.scs ⊆ {σₜ.snc} ∪ σₜ.scs) (hs : σₛ'.scs ⊆ {σₛ.snc} ∪ σₛ.scs)
    (hlt : σₜ.snc.succ = σₜ'.snc) (hls : σₛ.snc.succ = σₛ'.snc) :
    ⊢ pubCidInterp σₜ σₛ -∗ pubCidInterp σₜ' σₛ' := by
  refine pubCidInterp_preserve σₜ σₛ σₜ' σₛ' ?_ ?_
    (by rw [← hlt]; exact Nat.le_succ _) (by rw [← hls]; exact Nat.le_succ _)
  · exact fun _ h => (mem_union.mp (ht _ h)).imp_left fun he => Nat.le_of_eq (mem_singleton.mp he).symm
  · exact fun _ h => (mem_union.mp (hs _ h)).imp_left fun he => Nat.le_of_eq (mem_singleton.mp he).symm

@[rocq_alias simuliris.stacked_borrows.logical_state.pub_cid_endcall]
theorem pubCid_endCall (σₛ σₜ : State) (c : CallId)
    (hin : c ∈ σₛ.scs) (hlts : c < σₛ.snc) (hltt : c < σₜ.snc) :
    ⊢ pubCid c -∗ pubCidInterp σₜ σₛ -∗ c @@ ∅ ∗
      pubCidInterp ⟨σₜ.shp, σₜ.sst, σₜ.scs \ {c}, σₜ.snp, σₜ.snc⟩
        ⟨σₛ.shp, σₛ.sst, σₛ.scs \ {c}, σₛ.snp, σₛ.snc⟩ := by
  unfold pubCidInterp
  iintro #Hpublic ⟨%M, Hauth, Hpub⟩
  unfold pubCid
  ihave %hl := ghost_map_lookup $$ Hauth Hpublic
  icases (bigSepM_delete hl).mp $$ Hpub with ⟨⟨Hc, -⟩, Hrest⟩
  unfold callIdIsPublic
  icases Hc with ⟨%hdead|Halive⟩
  · exact False.elim (hdead.2.1 hin)
  iframe Halive
  iexists M
  iframe Hauth
  rw (occs := .pos [2]) [← LawfulPartialMap.insert_delete_cancel hl]
  iapply (bigSepM_insert (get?_delete_eq rfl)).mpr
  isplitr [Hrest]
  · iframe Hpublic
    ileft
    ipureintro
    exact ⟨fun h => (mem_diff.mp h).2 (mem_singleton.mpr rfl),
      fun h => (mem_diff.mp h).2 (mem_singleton.mpr rfl), hltt, hlts⟩
  · iapply bigSepM_mono $$ Hrest
    intro c' u hc
    obtain ⟨_hne, _hsome⟩ := LawfulPartialMap.get?_delete_some_iff.mp hc
    iintro ⟨Hpub, $⟩
    icases Hpub with ⟨%ha|Hown⟩
    · ileft
      obtain ⟨ht, hs, hlt, hls⟩ := ha
      exact pure_intro ⟨fun h => ht (mem_diff.mp h).1, fun h => hs (mem_diff.mp h).1, hlt, hls⟩
    · iright
      iexact Hown

@[rocq_alias simuliris.stacked_borrows.logical_state.call_id_make_public]
theorem callId_make_public (σₛ σₜ : State) (c : CallId) :
    ⊢ pubCidInterp σₜ σₛ -∗ c @@ ∅ ==∗ pubCid c ∗ pubCidInterp σₜ σₛ := by
  unfold pubCidInterp
  iintro ⟨%M, Hauth, Hpub⟩ Hcall
  cases hl : get? M c with
  | some u =>
    cases u
    imodintro
    icases (bigSepM_delete hl).mp $$ Hpub with ⟨⟨Hc, #Hpublic⟩, Hrest⟩
    iframe Hpublic
    iexists M
    iframe Hauth
    iapply (bigSepM_delete hl).mpr
    iframe Hc Hrest Hpublic
  | none =>
    imod ghost_map_insert c () hl $$ Hauth with ⟨Hauth, Hel⟩
    imod ghost_map_elem_persist $$ Hel with #Hpublic
    imodintro
    unfold pubCid
    iframe Hpublic
    iexists Iris.Std.insert M c ()
    iframe Hauth
    iapply (bigSepM_insert hl).mpr
    iframe Hpub Hpublic
    unfold callIdIsPublic
    iright
    iexact Hcall

end PublicCallIds

section TaintedTags
variable [BorStateGS GF]

@[rocq_alias simuliris.stacked_borrows.logical_state.tag_tainted_for]
def tagTaintedFor (t : PtrId) (l : Loc) : IProp GF :=
  ghost_map_elem (taintedTagsName GF) .discard (t, l) ()

@[rocq_alias simuliris.stacked_borrows.logical_state.tag_tainted_interp]
def tagTaintedInterp (σₛ : State) : IProp GF :=
  iprop(∃ M : GMap (PtrId × Loc) Unit, ghost_map_auth (taintedTagsName GF) (.own 1) M ∗
    ∀ (t : PtrId) (l : Loc), ⌜M[(t, l)]?.isSome⌝ -∗
      ⌜t < σₛ.snp⌝ ∗ tagTaintedFor t l ∗ ⌜∀ (stk : Stack) (it : Item), σₛ.sst[l]? = some stk → it ∈ stk →
        it.tg ≠ .tagged t ∨ it.perm = .disabled⌝)

@[rocq_alias simuliris.stacked_borrows.logical_state.deferred_read]
def deferredRead (vₜ vₜ' : Value) (l : Loc) (t : PtrId) : IProp GF :=
  iprop((∃ i : Nat, ⌜i < vₜ.length ∧ vₜ.length = vₜ'.length⌝ ∗ tagTaintedFor t (l +ₗ i)) ∨
    ⌜vₜ' = vₜ⌝)

@[rocq_alias simuliris.stacked_borrows.logical_state.tag_tainted_interp_insert]
theorem tagTaintedInterp_insert (σₛ : State) (t : PtrId) (l : Loc) (ht : t < σₛ.snp)
    (hn : ∀ (stk : Stack) (it : Item), σₛ.sst[l]? = some stk → it ∈ stk →
        it.tg ≠ .tagged t ∨ it.perm = .disabled) :
    ⊢ tagTaintedInterp σₛ ==∗ tagTaintedInterp σₛ ∗ tagTaintedFor t l := by
  unfold tagTaintedInterp tagTaintedFor
  iintro ⟨%M, Hauth, #Hinterp⟩
  cases hl : M[(t, l)]? with
  | some u =>
    cases u
    imodintro
    have hm : M[(t, l)]?.isSome := Option.isSome_iff_exists.mpr ⟨_, hl⟩
    ihave ⟨-, $, -⟩ := Hinterp $$ %t %l %hm
    iexists M
    iframe Hauth Hinterp
  | none =>
    have hl' : get? M (t, l) = none := hl
    imod ghost_map_insert (t, l) () hl' $$ Hauth with ⟨Hauth, Hel⟩
    imod ghost_map_elem_persist $$ Hel with #He
    iframe He
    imodintro
    iexists M.insert (t, l) ()
    rw [partialMap_insert]
    iframe Hauth
    iintro %t' %l' %hs
    rcases lookup_insert_isSome.mp hs with he | ⟨_, h⟩
    · cases he
      iframe He %ht %hn
    · iapply Hinterp $$ %t' %l' %h

@[rocq_alias simuliris.stacked_borrows.logical_state.tag_tainted_interp_lookup]
theorem tagTaintedInterp_lookup (σₛ : State) (t : PtrId) (l : Loc) :
    ⊢ tagTaintedFor t l -∗ tagTaintedInterp σₛ -∗
      ⌜t < σₛ.snp⌝ ∗ ⌜∀ (stk : Stack) (it : Item), σₛ.sst[l]? = some stk → it ∈ stk →
        it.tg ≠ .tagged t ∨ it.perm = .disabled⌝ := by
  unfold tagTaintedInterp tagTaintedFor
  iintro Hel ⟨%M, Hauth, Hinterp⟩
  ihave %hl := ghost_map_lookup $$ Hauth Hel
  have hm : M[(t, l)]?.isSome := Option.isSome_iff_exists.mpr ⟨_, hl⟩
  ihave ⟨%ht, -, %hs⟩ := Hinterp $$ %t %l %hm
  iframe %ht %hs

@[rocq_alias simuliris.stacked_borrows.logical_state.is_fresh_tag]
def IsFreshTag (σ : State) (tg : Tag) : Prop :=
  match tg with
  | .untagged => True
  | .tagged t => (σ.snp : Int) ≤ t

@[rocq_alias simuliris.stacked_borrows.logical_state.tag_tainted_interp_preserve]
theorem tagTaintedInterp_preserve (σₛ σₛ' : State) (hge : σₛ'.snp ≥ σₛ.snp)
    (hupd : ∀ (l : Loc) stk', σₛ'.sst[l]? = some stk' → ∀ it ∈ stk',
      IsFreshTag σₛ it.tg ∨ it.perm = .disabled ∨ ∃ stk, σₛ.sst[l]? = some stk ∧ it ∈ stk) :
    ⊢ tagTaintedInterp σₛ -∗ tagTaintedInterp σₛ' := by
  unfold tagTaintedInterp
  iintro ⟨%M, Hauth, Hinterp⟩
  iexists M
  iframe Hauth
  iintro %t %l %hs
  ihave ⟨%hlt, $, %hstack⟩ := Hinterp $$ %t %l %hs
  isplit
  · exact pure_intro (Nat.lt_of_lt_of_le hlt hge)
  · ipureintro
    intro stk' it hstk' hit
    rcases hupd l stk' hstk' it hit with hfresh | hd | ⟨stk, hstk, hit'⟩
    · left
      intro he
      rw [he] at hfresh
      exact Nat.not_le.mpr hlt (Int.ofNat_le.mp hfresh)
    · exact .inr hd
    · exact hstack stk it hstk hit'

@[rocq_alias simuliris.stacked_borrows.logical_state.tag_tainted_interp_tagged_sublist]
theorem tagTaintedInterp_taggedSublist (σₛ σₛ' : State) (hge : σₛ'.snp ≥ σₛ.snp)
    (hupd : ∀ (l : Loc) stk', σₛ'.sst[l]? = some stk' →
      ∃ stk, σₛ.sst[l]? = some stk ∧ TaggedSublist stk' stk) :
    ⊢ tagTaintedInterp σₛ -∗ tagTaintedInterp σₛ' := by
  refine tagTaintedInterp_preserve _ _ hge ?_
  intro l stk' hs' it hit
  obtain ⟨stk, hs, hsub⟩ := hupd l stk' hs'
  obtain ⟨it', hi, ht, hc, hp⟩ := hsub it hit
  by_cases hd : it.perm = .disabled
  · exact .inr (.inl hd)
  refine .inr (.inr ⟨stk, hs, ?_⟩)
  have hperm := hp hd
  cases it
  cases it'
  simp only at ht hc hperm
  subst_vars
  exact hi

@[rocq_alias simuliris.stacked_borrows.logical_state.tag_tainted_interp_retag]
theorem tagTaintedInterp_retag (σₛ : State) (c : CallId) (l : Loc) (old : Tag) (rk : RetagKind)
    (pk : PointerKind) (T : Ty) (new : Tag) (α' : Stacks) (nxtp' : PtrId)
    (hr : retag σₛ.sst σₛ.snp σₛ.scs c l old rk pk T = some ((new, α'), nxtp')) :
    ⊢ tagTaintedInterp σₛ -∗ tagTaintedInterp ⟨σₛ.shp, α', σₛ.scs, nxtp', σₛ.snc⟩ := by
  refine tagTaintedInterp_preserve _ _ (retag_change_nxtp _ _ _ _ _ _ _ _ _ _ _ _ hr) ?_
  intro l' stk' hs it hit
  have h := retag_item_in _ _ _ _ _ _ _ _ _ _ _ _ hr l' stk'
  by_cases hd : it.perm = .disabled
  · exact .inr (.inl hd)
  cases ht : it.tg with
  | untagged => exact .inl trivial
  | tagged t =>
    by_cases hlt : t < σₛ.snp
    · exact .inr (.inr (h t it hs hit ht hd hlt))
    · exact .inl (Int.ofNat_le.mpr (Nat.le_of_not_lt hlt))

@[rocq_alias simuliris.stacked_borrows.logical_state.tag_tainted_interp_alloc]
theorem tagTaintedInterp_alloc (σ : State) (l : Loc) (n : Nat) :
    let nt := Tag.tagged σ.snp; ⊢ tagTaintedInterp σ -∗ tagTaintedInterp
      ⟨initMem l n σ.shp, initStacks σ.sst l n nt, σ.scs, σ.snp.succ, σ.snc⟩ := by
  intro nt
  iintro Htainted
  iapply tagTaintedInterp_preserve σ _ (Nat.le_succ _) $$ Htainted
  intro l' stk' hs it hit
  change (initStacks σ.sst l n nt)[l']? = some stk' at hs
  rcases initStacks_lookup_case _ _ _ _ _ _ hs with ⟨h, _⟩ | ⟨i, hi, rfl⟩
  · exact .inr (.inr ⟨_, h, hit⟩)
  · left
    rw [(initStacks_lookup ..).1 i hi] at hs
    cases hs
    cases List.mem_singleton.mp hit
    exact Int.le_refl _

end TaintedTags

section StateInterp
variable [BorStateGS GF] (R : Scalar → Scalar → IProp GF)

@[rocq_alias simuliris.stacked_borrows.logical_state.bor_auth]
def borAuth (Mcall : CallMap) (Mtag : TagMap) (Mₜ Mₛ : TaggedHeap) : IProp GF :=
  iprop(ghost_map_auth (callName GF) (.own 1) Mcall ∗
    tkmapAuth (tagName GF) 1 Mtag ∗
    ghost_map_auth (heapViewTargetName GF) (.own 1) Mₜ ∗
    ghost_map_auth (heapViewSourceName GF) (.own 1) Mₛ)

@[rocq_alias simuliris.stacked_borrows.logical_state.bor_interp]
def borInterp (σₜ σₛ : State) : IProp GF :=
  iprop(∃ (Mcall : CallMap) (Mtag : TagMap) (Mₜ Mₛ : TaggedHeap),
    borAuth Mcall Mtag Mₜ Mₛ ∗
    tagTaintedInterp σₛ ∗
    pubCidInterp σₜ σₛ ∗
    stateRel R Mtag Mₜ Mcall σₜ σₛ ∗
    ⌜CallSetInterp Mcall σₜ⌝ ∗
    ⌜TagInterp Mtag Mₜ Mₛ σₜ σₛ⌝ ∗
    ⌜StateWf σₛ⌝ ∗
    ⌜StateWf σₜ⌝)

@[rocq_alias simuliris.stacked_borrows.logical_state.bor_interp_get_pure]
theorem borInterp_get_pure (σₜ σₛ : State) :
    ⊢ borInterp R σₜ σₛ -∗ ⌜σₛ.sst = σₜ.sst ∧ σₛ.snp = σₜ.snp ∧
      σₛ.snc = σₜ.snc ∧ σₛ.scs = σₜ.scs ∧ StateWf σₛ ∧ StateWf σₜ ∧
      dom σₛ.shp = dom σₜ.shp⌝ := by
  unfold borInterp
  iintro ⟨%Mcall, %Mtag, %Mₜ, %Mₛ, -, -, -, Hstate, -, -, %hws, %hwt⟩
  ihave %h := stateRel_get_pure R $$ Hstate
  ihave %hd := stateRel_dom_eq R $$ Hstate
  obtain ⟨hs, hp, hn, hc⟩ := h
  exact pure_intro ⟨hs, hp, hn, hc, hws, hwt, hd.symm⟩

@[rocq_alias simuliris.stacked_borrows.logical_state.bor_interp_get_state_wf]
theorem borInterp_get_stateWf (σₜ σₛ : State) :
    ⊢ borInterp R σₜ σₛ -∗ ⌜StateWf σₜ⌝ ∗ ⌜StateWf σₛ⌝ := by
  unfold borInterp
  iintro ⟨%Mcall, %Mtag, %Mₜ, %Mₛ, -, -, -, -, -, -, %hws, %hwt⟩
  iframe %hwt %hws

end StateInterp

@[rocq_alias simuliris.stacked_borrows.logical_state.array_tag]
def arrayTag [BorStateGS GF] (γh : GName) (t : PtrId) (l : Loc) (dq : DFrac)
    (scs : List Scalar) : IProp GF :=
  iprop([∗list] i ↦ sc ∈ scs, ghost_map_elem γh dq (t, l +ₗ i) sc)

abbrev arrayTagTarget [BorStateGS GF] := arrayTag (GF := GF) (heapViewTargetName GF)
abbrev arrayTagSource [BorStateGS GF] := arrayTag (GF := GF) (heapViewSourceName GF)

scoped notation:50 l:51 " ↦t∗[" tk "]{" t "} " scs:51 => arrayTagTarget t l (tkToFrac tk) scs
scoped notation:50 l:51 " ↦s∗[" tk "]{" t "} " scs:51 => arrayTagSource t l (tkToFrac tk) scs

@[rocq_alias simuliris.stacked_borrows.logical_state.array_tag_map]
def arrayTagMap (l : Loc) (t : PtrId) : List Scalar → TaggedHeap
  | [] => ∅
  | sc :: v => (arrayTagMap (l +ₗ 1) t v).insert (t, l) sc

@[rocq_alias simuliris.stacked_borrows.logical_state.array_tag_map_lookup1]
theorem arrayTagMap_lookup1 (l : Loc) (t : PtrId) (v : Value) (t' : PtrId) (l' : Loc)
    (h : (arrayTagMap l t v)[(t', l')]?.isSome) :
    t' = t ∧ l.1 = l'.1 ∧ l.2 ≤ l'.2 ∧ l'.2 < l.2 + v.length := by
  induction v generalizing l with
  | nil => simp [arrayTagMap] at h
  | cons sc v ih =>
    rw [arrayTagMap, lookup_insert_isSome] at h
    rcases h with he | ⟨_, h⟩
    · cases he
      exact ⟨rfl, rfl, Int.le_refl _, by simp only [List.length_cons]; omega⟩
    · obtain ⟨ht, hl, h₁, h₂⟩ := ih _ h
      refine ⟨ht, hl, ?_, ?_⟩ <;> simp only [shiftLoc, List.length_cons] at * <;> omega

@[rocq_alias simuliris.stacked_borrows.logical_state.array_tag_map_lookup2]
theorem arrayTagMap_lookup2 (l : Loc) (t : PtrId) (v : Value) (t' : PtrId) (l' : Loc)
    (h : (arrayTagMap l t v)[(t', l')]?.isSome) :
    t' = t ∧ ∃ i : Nat, i < v.length ∧ l' = l +ₗ i := by
  obtain ⟨ht, he, h₁, h₂⟩ := arrayTagMap_lookup1 _ _ _ _ _ h
  refine ⟨ht, (l'.2 - l.2).toNat, by omega, Prod.ext he.symm ?_⟩
  simp only [shiftLoc]
  omega

private theorem shiftLoc_succ_left (l : Loc) (i : Nat) :
    l +ₗ (i.succ : Int) = l +ₗ 1 +ₗ i := by
  rw [shiftLoc_assoc, show (i.succ : Int) = 1 + i by omega]

@[rocq_alias simuliris.stacked_borrows.logical_state.array_tag_map_lookup_Some]
theorem arrayTagMap_lookup_Some (l : Loc) (t : PtrId) (v : Value) (i : Nat) (hi : i < v.length) :
    (arrayTagMap l t v)[(t, l +ₗ i)]? = v[i]? := by
  induction v generalizing l i with
  | nil => exact False.elim (Nat.not_lt_zero _ hi)
  | cons sc v ih =>
    cases i with
    | zero => rw [arrayTagMap, shiftLoc_zero_nat, Std.ExtTreeMap.getElem?_insert_self]; rfl
    | succ i =>
      have hne : (t, l +ₗ (i.succ : Int)) ≠ (t, l) := by
        intro he
        have h := congrArg Prod.snd (Prod.mk.inj he).2
        simp only [shiftLoc] at h
        omega
      rw [arrayTagMap, lookup_insert_ne hne, shiftLoc_succ_left]
      exact ih _ _ (Nat.lt_of_succ_lt_succ hi)

@[rocq_alias simuliris.stacked_borrows.logical_state.array_tag_map_lookup_None]
theorem arrayTagMap_lookup_None (t t' : PtrId) (l : Loc) (v : Value) (hne : t ≠ t') (l' : Loc) :
    (arrayTagMap l t v)[(t', l')]? = none := by
  cases he : (arrayTagMap l t v)[(t', l')]? with
  | none => rfl
  | some sc =>
    have h := arrayTagMap_lookup1 l t v t' l' (Option.isSome_iff_exists.mpr ⟨sc, he⟩)
    exact False.elim (hne h.1.symm)

@[rocq_alias simuliris.stacked_borrows.logical_state.array_tag_map_lookup_None']
theorem arrayTagMap_lookup_None' (l : Loc) (t : PtrId) (v : Value) (l' : Loc)
    (hne : ∀ i : Nat, i < v.length → l +ₗ i ≠ l') : (arrayTagMap l t v)[(t, l')]? = none := by
  cases he : (arrayTagMap l t v)[(t, l')]? with
  | none => rfl
  | some sc =>
    obtain ⟨_, i, hi, heq⟩ := arrayTagMap_lookup2 l t v t l' (Option.isSome_iff_exists.mpr ⟨sc, he⟩)
    exact False.elim (hne i hi heq.symm)

@[rocq_alias simuliris.stacked_borrows.logical_state.array_tag_map_lookup_None2]
theorem arrayTagMap_lookup_None2 (l : Loc) (t t' : PtrId) (v : Value) (l' : Loc)
    (h : (arrayTagMap l t v)[(t', l')]? = none) :
    t ≠ t' ∨ ∀ i : Nat, i < v.length → l +ₗ i ≠ l' := by
  induction v generalizing l with
  | nil => exact .inr fun _ hi => False.elim (Nat.not_lt_zero _ hi)
  | cons sc v ih =>
    rw [arrayTagMap] at h
    have hn : (t', l') ≠ (t, l) := by
      intro he
      rw [he, Std.ExtTreeMap.getElem?_insert_self] at h
      contradiction
    rw [lookup_insert_ne hn] at h
    rcases ih _ h with ht | ho
    · exact .inl ht
    by_cases he : t = t'
    · subst t'
      right
      intro i hi
      cases i with
      | zero => rw [shiftLoc_zero_nat]; exact fun hh => hn (congrArg (Prod.mk t) hh.symm)
      | succ i => rw [shiftLoc_succ_left]; exact ho i (Nat.lt_of_succ_lt_succ hi)
    · exact .inl he

@[rocq_alias simuliris.stacked_borrows.logical_state.dom_agree_on_tag_array_tag_map]
theorem domAgreeOnTag_arrayTagMap (l : Loc) (t : PtrId) (vₜ vₛ : Value)
    (he : vₜ.length = vₛ.length) :
    DomAgreeOnTag (arrayTagMap l t vₜ) (arrayTagMap l t vₛ) t := by
  constructor
  · intro l' h
    obtain ⟨_, i, hi, rfl⟩ := arrayTagMap_lookup2 _ _ _ _ _ h
    rw [he] at hi
    rw [arrayTagMap_lookup_Some _ _ _ _ hi, List.getElem?_eq_getElem hi]; rfl
  · intro l' h
    obtain ⟨_, i, hi, rfl⟩ := arrayTagMap_lookup2 _ _ _ _ _ h
    rw [← he] at hi
    rw [arrayTagMap_lookup_Some _ _ _ _ hi, List.getElem?_eq_getElem hi]; rfl

@[rocq_alias simuliris.stacked_borrows.logical_state.ghost_map_array_tag_lookup]
theorem ghostMap_arrayTag_lookup [BorStateGS GF] (γh : GName) (q : Qp) (M : TaggedHeap)
    (v : Value) (t : PtrId) (l : Loc) (dq : DFrac) :
    ⊢ ghost_map_auth γh (.own q) M -∗
      ([∗list] i ↦ sc ∈ v, ghost_map_elem γh dq (t, l +ₗ i) sc) -∗
      ⌜∀ i : Nat, i < v.length → M[(t, l +ₗ i)]? = v[i]?⌝ := by
  iintro Hauth Helem
  irevert %l Hauth Helem
  iinduction v with
  | nil =>
    iintro %l - -
    ipureintro
    exact fun _ hi => False.elim (Nat.not_lt_zero _ hi)
  | cons sc v IH =>
    iintro %l Hauth Helem
    icases bigSepL_cons.mp $$ Helem with ⟨Hsc, Hscs⟩
    ihave %hl := ghost_map_lookup $$ Hauth Hsc
    ihave %ih := IH $$ %(l +ₗ 1) Hauth [Hscs]
    · iapply bigSepL_mono $$ Hscs
      intro i _ _
      rw [shiftLoc_succ_left]
    ipureintro
    intro i hi
    cases i with
    | zero => exact hl
    | succ i =>
      rw [shiftLoc_succ_left]
      exact ih i (Nat.lt_of_succ_lt_succ hi)

@[rocq_alias simuliris.stacked_borrows.logical_state.array_tag_map_union_commute]
theorem arrayTagMap_union_commute (l : Loc) (sc : Scalar) (t : PtrId) (v : Value) (M : TaggedHeap)
    (i : Int) (hi : i > 0) :
    (arrayTagMap (l +ₗ i) t v).insert (t, l) sc ∪ₘ M =
      arrayTagMap (l +ₗ i) t v ∪ₘ M.insert (t, l) sc := by
  induction v generalizing l i with
  | nil => rw [arrayTagMap, insert_union, GMap.union_empty_left, GMap.union_empty_left]
  | cons sc' v ih =>
    have hne : (t, l +ₗ i) ≠ (t, l) := by
      intro he
      have h := congrArg Prod.snd (Prod.mk.inj he).2
      simp only [shiftLoc] at h
      omega
    rw [arrayTagMap, insert_insert_ne _ _ _ hne, shiftLoc_assoc,
      insert_union, ih l (i + 1) (by omega), insert_union]

@[rocq_alias simuliris.stacked_borrows.logical_state.ghost_map_array_tag_update]
theorem ghostMap_arrayTag_update [BorStateGS GF] (γh : GName) (M : TaggedHeap)
    (v v' : Value) (t : PtrId) (l : Loc) (hlen : v.length = v'.length) :
    ⊢ ghost_map_auth γh (.own 1) M -∗
      ([∗list] i ↦ sc ∈ v, ghost_map_elem γh (.own 1) (t, l +ₗ i) sc) ==∗
      ([∗list] i ↦ sc ∈ v', ghost_map_elem γh (.own 1) (t, l +ₗ i) sc) ∗
      ghost_map_auth γh (.own 1) (arrayTagMap l t v' ∪ₘ M) := by
  iintro Hauth Helems
  irevert %l %v' %M %hlen Hauth Helems
  iinduction v with
  | nil =>
    iintro %l %v' %M %hlen Hauth -
    cases v' with
    | cons => simp at hlen
    | nil =>
      rw [bigSepL_nil.to_eq, arrayTagMap, GMap.union_empty_left]
      iframe
  | cons sc v IH =>
    iintro %l %v' %M %hlen Hauth Helems
    icases bigSepL_cons.mp $$ Helems with ⟨Hsc, Helems⟩
    cases v' with
    | nil => simp at hlen
    | cons sc' v' =>
      have hl := Nat.succ.inj hlen
      imod ghost_map_update sc' $$ Hauth Hsc with ⟨Hauth, Hsc⟩
      imod IH $$ %(l +ₗ 1) %v' %(Iris.Std.insert M (t, l +ₗ (0 : Nat)) sc') %hl Hauth [Helems]
        with ⟨Helems, Hauth⟩
      · iapply bigSepL_mono $$ Helems
        intro i _ _
        rw [shiftLoc_succ_left]
      imodintro
      rw [bigSepL_cons.to_eq, arrayTagMap]
      iframe Hsc
      isplitl [Helems]
      · iapply bigSepL_mono $$ Helems
        intro i _ _
        rw [shiftLoc_succ_left]
      · rw [arrayTagMap_union_commute _ _ _ _ _ _ (by decide), partialMap_insert, shiftLoc_zero_nat]
        iexact Hauth

@[rocq_alias simuliris.stacked_borrows.logical_state.ghost_map_array_tag_insert]
theorem ghostMap_arrayTag_insert [BorStateGS GF] (γh : GName) (M : TaggedHeap)
    (v : Value) (t : PtrId) (l : Loc) (hn : ∀ i : Nat, i < v.length → M[(t, l +ₗ i)]? = none) :
    ⊢ ghost_map_auth γh (.own 1) M ==∗
      ([∗list] i ↦ sc ∈ v, ghost_map_elem γh (.own 1) (t, l +ₗ i) sc) ∗
      ghost_map_auth γh (.own 1) (arrayTagMap l t v ∪ₘ M) := by
  iintro Hauth
  irevert %M %l %hn Hauth
  iinduction v with
  | nil =>
    iintro %M %l %hn Hauth
    rw [bigSepL_nil.to_eq, arrayTagMap, GMap.union_empty_left]
    imodintro
    iframe
  | cons sc v IH =>
    iintro %M %l %hn Hauth
    rw [bigSepL_cons.to_eq]
    have hn' : ∀ i : Nat, i < v.length → M[(t, l +ₗ 1 +ₗ i)]? = none := by
      intro i hi
      rw [← shiftLoc_succ_left]
      exact hn _ (Nat.succ_lt_succ hi)
    imod IH $$ %M %(l +ₗ 1) %hn' Hauth with ⟨Helems, Hauth⟩
    imod ghost_map_insert (t, l +ₗ (0 : Nat)) sc $$ Hauth with ⟨Hauth, Hel⟩
    · change (arrayTagMap (l +ₗ 1) t v ∪ₘ M)[(t, l +ₗ (0 : Nat))]? = none
      rw [lookup_union, hn 0 (Nat.zero_lt_succ _), arrayTagMap_lookup_None']
      · rfl
      · intro i _ he
        have hi := shiftLoc_inj l ((shiftLoc_assoc l 1 i).symm.trans he)
        omega
    imodintro
    iframe Hel
    rw [shiftLoc_zero_nat, arrayTagMap, insert_union, partialMap_insert]
    iframe Hauth
    iapply bigSepL_mono $$ Helems
    intro i _ _
    rw [shiftLoc_succ_left]

@[rocq_alias simuliris.stacked_borrows.logical_state.ghost_map_array_tag_delete]
theorem ghostMap_arrayTag_delete [BorStateGS GF] (γh : GName) (M : TaggedHeap)
    (v : Value) (t : PtrId) (l : Loc) :
    ⊢ ghost_map_auth γh (.own 1) M -∗
      ([∗list] i ↦ sc ∈ v, ghost_map_elem γh (.own 1) (t, l +ₗ i) sc) ==∗
      ghost_map_auth γh (.own 1) (M ∖ₘ arrayTagMap l t v) := by
  iintro Hauth Helems
  iapply ghost_map_delete_big (arrayTagMap l t v) $$ Hauth [Helems]
  irevert %l Helems
  iinduction v with
  | nil =>
    iintro %l -
    rw [arrayTagMap, bigSepM_empty.to_eq]
    itrivial
  | cons sc v IH =>
    iintro %l Helems
    have hn : (arrayTagMap (l +ₗ 1) t v)[(t, l)]? = none := by
      cases he : (arrayTagMap (l +ₗ 1) t v)[(t, l)]? with
      | none => rfl
      | some x =>
        obtain ⟨_, i, _, hl⟩ := arrayTagMap_lookup2 (l +ₗ 1) t v t l
          (Option.isSome_iff_exists.mpr ⟨_, he⟩)
        have hi := congrArg Prod.snd hl
        simp only [shiftLoc] at hi
        omega
    rw [arrayTagMap, ← partialMap_insert]
    iapply (bigSepM_insert (m := arrayTagMap (l +ₗ 1) t v) (i := (t, l)) hn).mpr
    icases bigSepL_cons.mp $$ Helems with ⟨Hsc, Helems⟩
    rw [shiftLoc_zero_nat]
    iframe Hsc
    iapply IH $$ %(l +ₗ 1)
    iapply bigSepL_mono $$ Helems
    intro i _ _
    rw [shiftLoc_succ_left]

@[rocq_alias simuliris.stacked_borrows.logical_state.ghost_map_array_tag_tk]
theorem ghostMap_arrayTag_tk [BorStateGS GF] (γh : GName) (v : Value)
    (t : PtrId) (l : Loc) (tk : TagKind) :
    ⊢ ([∗list] i ↦ sc ∈ v, ghost_map_elem γh (.own 1) (t, l +ₗ i) sc) ==∗
      ([∗list] i ↦ sc ∈ v, ghost_map_elem γh (tkToFrac tk) (t, l +ₗ i) sc) := by
  cases tk with
  | unq | local_ => simp only [tkToFrac]; iintro H; imodintro; iexact H
  | pub =>
    irevert %l
    iinduction v with
    | nil => iintro %l H; simp only [bigSepL_nil.to_eq]; imodintro; iexact H
    | cons sc v IH =>
      iintro %l
      simp only [bigSepL_cons.to_eq, tkToFrac]
      iintro ⟨Hh, Hr⟩
      imod ghost_map_elem_persist $$ Hh with $
      imod IH $$ %(l +ₗ 1) [Hr] with Hr
      · iapply bigSepL_mono $$ Hr
        intro i _ _
        rw [shiftLoc_succ_left]
      imodintro
      iapply bigSepL_mono $$ Hr
      intro i _ _
      rw [shiftLoc_succ_left]

section ValRel
variable [BorStateGS GF]

@[rocq_alias simuliris.stacked_borrows.logical_state.sc_rel]
def scRel (sc₁ sc₂ : Scalar) : IProp GF :=
  match sc₁, sc₂ with
  | .int z₁, .int z₂ => iprop(⌜z₁ = z₂⌝)
  | .fnPtr f₁, .fnPtr f₂ => iprop(⌜f₁ = f₂⌝)
  | .ptr l₁ p₁, .ptr l₂ p₂ =>
    iprop(⌜l₁ = l₂⌝ ∗
      (⌜p₁ = Tag.untagged⌝ ∗ ⌜p₂ = Tag.untagged⌝ ∨
        (∃ t₁ t₂, ⌜p₁ = Tag.tagged t₁⌝ ∗ ⌜p₂ = Tag.tagged t₂⌝ ∗ ⌜t₁ = t₂⌝ ∗ t₁ $$ᵏ .pub)))
  | .callId c, .callId c' => iprop(⌜c = c'⌝ ∗ pubCid c)
  | _, .poison => iprop(True)
  | _, _ => iprop(False)

@[rocq_alias simuliris.stacked_borrows.logical_state.value_rel]
def valueRel (v₁ v₂ : Value) : IProp GF :=
  iprop([∗list] scₜ; scₛ ∈ v₁; v₂, scRel scₜ scₛ)

@[rocq_alias simuliris.stacked_borrows.logical_state.rrel]
def rrel (r₁ r₂ : Result) : IProp GF :=
  match r₁, r₂ with
  | .val v₁, .val v₂ => valueRel v₁ v₂
  | .place l₁ bor₁ T₁, .place l₂ bor₂ T₂ =>
      iprop(scRel (.ptr l₁ bor₁) (.ptr l₂ bor₂) ∧ ⌜T₁ = T₂⌝)
  | _, _ => iprop(False)

@[rocq_alias simuliris.stacked_borrows.logical_state.sc_rel_persistent]
instance scRel_persistent (scₜ scₛ : Scalar) : Persistent (scRel (GF := GF) scₜ scₛ) := by
  cases scₜ <;> cases scₛ <;> unfold scRel <;> infer_instance

@[rocq_alias simuliris.stacked_borrows.logical_state.value_rel_persistent]
instance valueRel_persistent (vₜ vₛ : Value) : Persistent (valueRel (GF := GF) vₜ vₛ) := by
  unfold valueRel
  infer_instance

@[rocq_alias simuliris.stacked_borrows.logical_state.rrel_persistent]
instance rrel_persistent (rₜ rₛ : Result) : Persistent (rrel (GF := GF) rₜ rₛ) := by
  cases rₜ <;> cases rₛ <;> unfold rrel <;> infer_instance

@[rocq_alias simuliris.stacked_borrows.logical_state.sc_rel_ptr_source]
theorem scRel_ptr_source (scₜ : Scalar) (lₛ : Loc) (tₛ : Tag) :
    scRel scₜ (.ptr lₛ tₛ) ⊢ ⌜scₜ = Scalar.ptr lₛ tₛ⌝ ∗
      (match tₛ with | .tagged t => iprop(t $$ᵏ .pub) | .untagged => iprop(True)) := by
  cases scₜ <;> unfold scRel <;> try exact false_elim
  iintro ⟨%he, ⟨⟨%hu, %hu'⟩|⟨%t₁, %t₂, %h₁, %h₂, %ht, H⟩⟩⟩
  · subst_vars
    isplit
    · exact pure_intro rfl
    · itrivial
  · subst_vars
    iframe H
    exact pure_intro rfl

@[rocq_alias simuliris.stacked_borrows.logical_state.sc_rel_fnptr_source]
theorem scRel_fnPtr_source (scₜ : Scalar) (fn : FName) :
    scRel scₜ (.fnPtr fn) ⊢ ⌜scₜ = Scalar.fnPtr fn⌝ := by
  cases scₜ <;> unfold scRel <;> try exact false_elim
  iintro %he
  exact pure_intro (congrArg Scalar.fnPtr he)

@[rocq_alias simuliris.stacked_borrows.logical_state.sc_rel_int_source]
theorem scRel_int_source (scₜ : Scalar) (z : Int) :
    scRel scₜ (.int z) ⊢ ⌜scₜ = Scalar.int z⌝ := by
  cases scₜ <;> unfold scRel <;> try exact false_elim
  iintro %he
  exact pure_intro (congrArg Scalar.int he)

@[rocq_alias simuliris.stacked_borrows.logical_state.sc_rel_cid_source]
theorem scRel_cid_source (scₜ : Scalar) (c : CallId) :
    scRel scₜ (.callId c) ⊢ ⌜scₜ = Scalar.callId c⌝ ∗ pubCid c := by
  cases scₜ <;> unfold scRel <;> try exact false_elim
  iintro ⟨%he, H⟩
  subst_vars
  iframe H
  exact pure_intro rfl

@[rocq_alias simuliris.stacked_borrows.logical_state.sc_rel_poison_target]
theorem scRel_poison_target (scₛ : Scalar) : ⊢ scRel .poison scₛ -∗ ⌜scₛ = Scalar.poison⌝ := by
  cases scₛ <;> unfold scRel <;> iintro H <;> first | exact pure_intro rfl | iexfalso; iexact H

@[rocq_alias simuliris.stacked_borrows.logical_state.sc_rel_ptr_target]
theorem scRel_ptr_target (scₛ : Scalar) (lₜ : Loc) (tₜ : Tag) :
    scRel (.ptr lₜ tₜ) scₛ ⊢ (⌜scₛ = Scalar.ptr lₜ tₜ⌝ ∗
      (match tₜ with | .tagged t => iprop(t $$ᵏ .pub) | .untagged => iprop(True))) ∨ ⌜scₛ = Scalar.poison⌝ := by
  cases scₛ <;> unfold scRel <;> try exact false_elim
  · iintro -
    iright
    exact pure_intro rfl
  iintro ⟨%he, ⟨⟨%hu, %hu'⟩|⟨%t₁, %t₂, %h₁, %h₂, %ht, H⟩⟩⟩
  · subst_vars
    ileft
    isplit
    · exact pure_intro rfl
    · itrivial
  · subst_vars
    ileft
    iframe H
    exact pure_intro rfl

@[rocq_alias simuliris.stacked_borrows.logical_state.sc_rel_fnptr_target]
theorem scRel_fnPtr_target (scₛ : Scalar) (fn : FName) :
    scRel (.fnPtr fn) scₛ ⊢ ⌜scₛ = Scalar.fnPtr fn⌝ ∨ ⌜scₛ = Scalar.poison⌝ := by
  cases scₛ <;> unfold scRel <;> try exact false_elim
  · iintro -
    iright
    exact pure_intro rfl
  iintro %he
  ileft
  exact pure_intro (congrArg Scalar.fnPtr he.symm)

@[rocq_alias simuliris.stacked_borrows.logical_state.sc_rel_int_target]
theorem scRel_int_target (scₛ : Scalar) (z : Int) :
    scRel (.int z) scₛ ⊢ ⌜scₛ = Scalar.int z⌝ ∨ ⌜scₛ = Scalar.poison⌝ := by
  cases scₛ <;> unfold scRel <;> try exact false_elim
  · iintro -
    iright
    exact pure_intro rfl
  iintro %he
  ileft
  exact pure_intro (congrArg Scalar.int he.symm)

@[rocq_alias simuliris.stacked_borrows.logical_state.sc_rel_cid_target]
theorem scRel_cid_target (scₛ : Scalar) (c : CallId) :
    scRel (.callId c) scₛ ⊢ (⌜scₛ = Scalar.callId c⌝ ∗ pubCid c) ∨ ⌜scₛ = Scalar.poison⌝ := by
  cases scₛ <;> unfold scRel <;> try exact false_elim
  · iintro -
    iright
    exact pure_intro rfl
  iintro ⟨%he, H⟩
  subst_vars
  ileft
  iframe H
  exact pure_intro rfl

@[rocq_alias simuliris.stacked_borrows.logical_state.rrel_place_source]
theorem rrel_place_source (rₜ : Result) (lₛ : Loc) (tₛ : Tag) (T : Ty) :
    rrel rₜ (.place lₛ tₛ T) ⊢ ⌜rₜ = Result.place lₛ tₛ T⌝ ∗
      (match tₛ with | .tagged t => iprop(t $$ᵏ .pub) | .untagged => iprop(True)) := by
  cases rₜ <;> unfold rrel <;> try exact false_elim
  iintro #H
  ihave Hsc := and_elim_l $$ H
  ihave %ht := and_elim_r $$ H
  icases scRel_ptr_source $$ Hsc with ⟨%he, Htag⟩
  cases he
  subst_vars
  iframe Htag
  exact pure_intro rfl

@[rocq_alias simuliris.stacked_borrows.logical_state.rrel_value_source]
theorem rrel_value_source (rₜ : Result) (vₛ : Value) :
    rrel rₜ (.val vₛ) ⊢ ∃ vₜ, ⌜rₜ = Result.val vₜ⌝ ∗ valueRel vₜ vₛ := by
  cases rₜ with
  | place => exact false_elim
  | val vₜ =>
    unfold rrel
    iintro H
    iexists vₜ
    iframe H
    exact pure_intro rfl

@[rocq_alias simuliris.stacked_borrows.logical_state.value_rel_length]
theorem valueRel_length (vₜ vₛ : Value) :
    ⊢ valueRel vₜ vₛ -∗ ⌜vₜ.length = vₛ.length⌝ := by
  unfold valueRel
  iapply bigSepL2_length

@[rocq_alias simuliris.stacked_borrows.logical_state.value_rel_empty]
theorem valueRel_empty : ⊢ valueRel [] [] := by
  unfold valueRel
  iapply bigSepL2_nil.mpr
  itrivial

@[rocq_alias simuliris.stacked_borrows.logical_state.value_rel_singleton_source]
theorem valueRel_singleton_source (vₜ : Value) (scₛ : Scalar) :
    valueRel vₜ [scₛ] ⊢ ∃ scₜ, ⌜vₜ = [scₜ]⌝ ∗ scRel scₜ scₛ := by
  iintro Hv
  ihave %hlen := valueRel_length $$ Hv
  match vₜ with
  | [] => contradiction
  | [scₜ] =>
    iexists scₜ
    isplitr [Hv]
    · exact pure_intro rfl
    unfold valueRel
    iapply bigSepL2_singleton.mp $$ Hv
  | _ :: _ :: _ => simp at hlen

@[rocq_alias simuliris.stacked_borrows.logical_state.rrel_singleton_source]
theorem rrel_singleton_source (rₜ : Result) (scₛ : Scalar) :
    rrel rₜ (.val [scₛ]) ⊢ ∃ scₜ, ⌜rₜ = Result.val [scₜ]⌝ ∗ scRel scₜ scₛ := by
  iintro H
  icases rrel_value_source $$ H with ⟨%vₜ, %hr, Hv⟩
  icases valueRel_singleton_source $$ Hv with ⟨%scₜ, %hv, Hsc⟩
  subst_vars
  iexists scₜ
  iframe Hsc
  exact pure_intro rfl

@[rocq_alias simuliris.stacked_borrows.logical_state.value_rel_lookup]
theorem valueRel_lookup (vₜ vₛ : Value) (i : Nat) (hi : (i : Int) < vₜ.length) :
    ⊢ valueRel vₜ vₛ -∗
      ∃ scₜ scₛ, ⌜vₜ[i]? = some scₜ⌝ ∗ ⌜vₛ[i]? = some scₛ⌝ ∗ scRel scₜ scₛ := by
  have hi := Int.ofNat_lt.mp hi
  unfold valueRel
  iintro Hv
  icases (bigSepL2_forall (Φ := fun _ a b => scRel (GF := GF) a b)
    (fun _ _ _ => inferInstance)).mp $$ Hv with ⟨%hlen, H⟩
  ispecialize H $$ %i %(vₜ !!! i) %(vₛ !!! i)
  iexists vₜ !!! i, vₛ !!! i
  have ht := list_lookup_lookup_total vₜ i (by rw [List.getElem?_eq_getElem hi]; rfl)
  have hs := list_lookup_lookup_total vₛ i (by rw [List.getElem?_eq_getElem (hlen ▸ hi)]; rfl)
  isplit
  · exact pure_intro ht
  isplit
  · exact pure_intro hs
  iapply H $$ %ht %hs

@[rocq_alias simuliris.stacked_borrows.logical_state.value_rel_lookup_total]
theorem valueRel_lookup_total (vₜ vₛ : Value) (i : Nat) (hi : (i : Int) < vₜ.length) :
    ⊢ valueRel vₜ vₛ -∗ scRel (vₜ !!! i) (vₛ !!! i) := by
  have hi := Int.ofNat_lt.mp hi
  unfold valueRel
  iintro Hv
  icases (bigSepL2_forall (Φ := fun _ a b => scRel (GF := GF) a b)
    (fun _ _ _ => inferInstance)).mp $$ Hv with ⟨%hlen, H⟩
  iapply H $$ %i %(vₜ !!! i) %(vₛ !!! i)
  · ipureintro
    exact list_lookup_lookup_total vₜ i (by rw [List.getElem?_eq_getElem hi]; rfl)
  · ipureintro
    exact list_lookup_lookup_total vₛ i (by rw [List.getElem?_eq_getElem (hlen ▸ hi)]; rfl)

@[rocq_alias simuliris.stacked_borrows.logical_state.rrel_value_rel]
theorem rrel_valueRel (v₁ v₂ : Value) : rrel (.val v₁) (.val v₂) ⊣⊢ valueRel v₁ v₂ := .rfl

@[rocq_alias simuliris.stacked_borrows.logical_state.rrel_sc_rel]
theorem rrel_scRel (l₁ : Loc) (tg₁ : Tag) (T₁ : Ty) (l₂ : Loc) (tg₂ : Tag) (T₂ : Ty) :
    rrel (.place l₁ tg₁ T₁) (.place l₂ tg₂ T₂) ⊣⊢
      scRel (.ptr l₁ tg₁) (.ptr l₂ tg₂) ∧ ⌜T₁ = T₂⌝ := .rfl

@[rocq_alias simuliris.stacked_borrows.logical_state.value_rel_singleton]
theorem valueRel_singleton (sc₁ sc₂ : Scalar) :
    valueRel [sc₁] [sc₂] ⊣⊢ scRel sc₁ sc₂ := by
  unfold valueRel
  exact bigSepL2_singleton

@[rocq_alias simuliris.stacked_borrows.logical_state.solve_value_rel]
private meta def solveValueRel : Lean.Elab.Tactic.TacticM Unit := do
  Lean.Elab.Tactic.evalTactic (← `(tactic| (
    rw [(valueRel_singleton ..).to_eq]
    first | exact pure_intro rfl | exact true_intro)))

local elab "solve_value_rel" : tactic => solveValueRel

@[rocq_alias simuliris.stacked_borrows.logical_state.value_rel_poison]
theorem valueRel_poison : ⊢ valueRel [.poison] [.poison] := by solve_value_rel

@[rocq_alias simuliris.stacked_borrows.logical_state.value_rel_int]
theorem valueRel_int (z : Int) : ⊢ valueRel [.int z] [.int z] := by solve_value_rel

@[rocq_alias simuliris.stacked_borrows.logical_state.value_rel_fnptr]
theorem valueRel_fnPtr (fn : FName) : ⊢ valueRel [.fnPtr fn] [.fnPtr fn] := by solve_value_rel

@[rocq_alias simuliris.stacked_borrows.logical_state.value_rel_callid]
theorem valueRel_callId (c : CallId) : pubCid c ⊢ valueRel [.callId c] [.callId c] := by
  rw [(valueRel_singleton ..).to_eq]
  iintro H
  rw [scRel]
  iframe H
  exact pure_intro rfl

@[rocq_alias simuliris.stacked_borrows.logical_state.sc_rel_ptr]
theorem scRel_ptr (l : Loc) (tg : Tag) :
    (match tg with | .tagged t => iprop(t $$ᵏ .pub) | .untagged => iprop(True)) ⊢ scRel (.ptr l tg) (.ptr l tg) := by
  rw [scRel]
  iintro H
  isplit
  · exact pure_intro rfl
  cases tg with
  | tagged t =>
    iright
    iexists t, t
    iframe H
    isplit
    · exact pure_intro rfl
    isplit <;> exact pure_intro rfl
  | untagged =>
    ileft
    isplit <;> exact pure_intro rfl

@[rocq_alias simuliris.stacked_borrows.logical_state.value_rel_ptr]
theorem valueRel_ptr (l : Loc) (tg : Tag) :
    (match tg with | .tagged t => iprop(t $$ᵏ .pub) | .untagged => iprop(True)) ⊢ valueRel [.ptr l tg] [.ptr l tg] := by
  rw [(valueRel_singleton ..).to_eq]
  exact scRel_ptr l tg

@[rocq_alias simuliris.stacked_borrows.logical_state.rrel_place]
theorem rrel_place (l : Loc) (tg : Tag) (T : Ty) :
    (match tg with | .tagged t => iprop(t $$ᵏ .pub) | .untagged => iprop(True)) ⊢
      rrel (.place l tg T) (.place l tg T) := by
  rw [(rrel_scRel ..).to_eq]
  exact and_intro (scRel_ptr l tg) (pure_intro rfl)

@[rocq_alias simuliris.stacked_borrows.logical_state.value_rel_app]
theorem valueRel_app (vₜ₁ vₛ₁ vₜ₂ vₛ₂ : Value) :
    ⊢ valueRel vₜ₁ vₛ₁ -∗ valueRel vₜ₂ vₛ₂ -∗ valueRel (vₜ₁ ++ vₜ₂) (vₛ₁ ++ vₛ₂) := by
  iintro Hv₁ Hv₂
  ihave %hlen := valueRel_length $$ Hv₁
  unfold valueRel
  iapply bigSepL2_app_wand $$ Hv₁ Hv₂

end ValRel

@[rocq_alias simuliris.stacked_borrows.logical_state.sborGS]
class SBorGS (GF : BundledGFunctors) where
  sborG_genProgG : GenSimProgGS Ident Func Func GF
  sborG_stateG : BorStateGS GF

attribute [rocq_alias simuliris.stacked_borrows.logical_state.SBorGS] SBorGS.mk
attribute [rocq_alias simuliris.stacked_borrows.logical_state.sborG_gen_progG] SBorGS.sborG_genProgG
attribute [rocq_alias simuliris.stacked_borrows.logical_state.sborG_stateG] SBorGS.sborG_stateG
attribute [reducible, instance 1100] SBorGS.sborG_genProgG SBorGS.sborG_stateG
export SBorGS (sborG_genProgG sborG_stateG)

@[rocq_alias simuliris.stacked_borrows.logical_state.«sborΣ»]
def sborSig := borStateSig ++ genProgSig Ident Func

@[rocq_alias simuliris.stacked_borrows.logical_state.sborGpreS]
class SBorGpreS (GF : BundledGFunctors) where
  sborPreStateG : BorStateGpreS GF
  sborPreProgG : GenProgGpreS GF Ident Func

attribute [rocq_alias simuliris.stacked_borrows.logical_state.SBorGpreS] SBorGpreS.mk
attribute [rocq_alias simuliris.stacked_borrows.logical_state.sbor_pre_stateG] SBorGpreS.sborPreStateG
attribute [rocq_alias simuliris.stacked_borrows.logical_state.sbor_pre_progG] SBorGpreS.sborPreProgG
attribute [reducible, instance 1000] SBorGpreS.sborPreStateG SBorGpreS.sborPreProgG

@[instance, rocq_alias simuliris.stacked_borrows.logical_state.«subG_sborΣ»]
opaque subG_sborSig (GF : BundledGFunctors) [h : SubG sborSig GF] : SBorGpreS GF := {
  sborPreStateG := @subG_borStateSig _ h.left
  sborPreProgG := @subG_genProgSig GF Ident Func _ _ _ _ _ h.right
}

@[rocq_alias simuliris.stacked_borrows.logical_state.sborGS_simulirisGS]
instance sborGS_simulirisGS [gs : SBorGS GF] : SimulirisGS (IProp GF) borLang where
  stateInterp Pₜ σₜ Pₛ σₛ _ := iprop(
    hasProg (hG := gs.sborG_genProgG.genProgInGTarget) Pₜ ∗
    hasProg (hG := gs.sborG_genProgG.genProgInGSource) Pₛ ∗
    borInterp scRel σₜ σₛ)
  extRel := fun _ => rrel
  stateInterp_pure_prim_step _ _ _ _ _ _ _ _ _ _ := by
    iintro H
    iexact H

@[rocq_alias simuliris.stacked_borrows.logical_state.log_rel]
abbrev logRel [SBorGS GF] :=
  genLogRel (Λ := borLang) (PROP := IProp GF) rrel (fun _ => iprop(True))

scoped notation:65 f:66 " @ₜ " fn:66 =>
  hasFun (hG := sborG_genProgG.genProgInGTarget) f fn
scoped notation:65 f:66 " @ₛ " fn:66 =>
  hasFun (hG := sborG_genProgG.genProgInGSource) f fn

@[rocq_alias simuliris.stacked_borrows.logical_state.hasfun_target_agree]
theorem hasfun_target_agree [gs : SBorGS GF] (f : FName) (Kₜ₁ Kₜ₂ : Func) :
    ⊢ f @ₜ Kₜ₁ -∗ f @ₜ Kₜ₂ -∗ ⌜Kₜ₁ = Kₜ₂⌝ :=
  hasFun_agree (hG := gs.sborG_genProgG.genProgInGTarget) f Kₜ₁ Kₜ₂

@[rocq_alias simuliris.stacked_borrows.logical_state.hasfun_source_agree]
theorem hasfun_source_agree [gs : SBorGS GF] (f : FName) (Kₛ₁ Kₛ₂ : Func) :
    ⊢ f @ₛ Kₛ₁ -∗ f @ₛ Kₛ₂ -∗ ⌜Kₛ₁ = Kₛ₂⌝ :=
  hasFun_agree (hG := gs.sborG_genProgG.genProgInGSource) f Kₛ₁ Kₛ₂

@[rocq_alias simuliris.stacked_borrows.logical_state.sbor_init]
theorem sbor_init [pre : SBorGpreS GF] (Pₜ Pₛ : Prog) (Tₛ : List Expr) :
    ⊢ |==> ∃ _gs : SBorGS GF,
      stateInterp (Λ := borLang) Pₜ initState Pₛ initState Tₛ ∗
      ([∗map] f ↦ fn ∈ Pₜ, f @ₜ fn) ∗
      ([∗map] f ↦ fn ∈ Pₛ, f @ₛ fn) ∗
      progsAre (Λ := borLang) Pₜ Pₛ := by
  imod ghost_map_alloc (∅ : CallMap) with ⟨%γcall, Hcall, -⟩
  imod tkmap_alloc (∅ : TagMap) with ⟨%γtag, Htag, -⟩
  imod ghost_map_alloc (∅ : TaggedHeap) with ⟨%γtgt, Htgt, -⟩
  imod ghost_map_alloc (∅ : TaggedHeap) with ⟨%γsrc, Hsrc, -⟩
  imod ghost_map_alloc (∅ : GMap CallId Unit) with ⟨%γpub, Hpub, -⟩
  imod ghost_map_alloc (∅ : GMap (PtrId × Loc) Unit) with ⟨%γtainted, Htainted, -⟩
  imod genSimProg_init Pₜ Pₛ with ⟨%g, #HPt, #HPs⟩
  imodintro
  let bor : BorStateGS GF :=
    ⟨pre.sborPreStateG.callPreInG, γcall, pre.sborPreStateG.tagPreInG, γtag,
     pre.sborPreStateG.heapViewPreInG, γtgt, γsrc, pre.sborPreStateG.pubCallPreInG, γpub,
     pre.sborPreStateG.taintedTagPreCollection, γtainted⟩
  iexists (⟨g, bor⟩ : SBorGS GF)
  isplitl [Hcall Htag Htgt Hsrc Hpub Htainted]
  · dsimp only [stateInterp, sborGS_simulirisGS]
    iframe HPt HPs
    unfold borInterp
    iexists ∅, ∅, ∅, ∅
    unfold borAuth
    iframe Hcall Htag Htgt Hsrc
    isplitl [Htainted]
    · unfold tagTaintedInterp
      iexists ∅
      iframe Htainted
      iintro %t %l %h
      simp at h
    isplitl [Hpub]
    · unfold pubCidInterp
      iexists ∅
      iframe Hpub
      iapply bigSepM_empty.mpr
      itrivial
    isplit
    · unfold stateRel
      iterate 5 (isplit; · exact pure_intro rfl)
      iintro %l %h
      simp [initState] at h
    isplit
    · ipureintro
      intro c M' h
      simp at h
    isplit
    · ipureintro
      refine ⟨?_, ?_, ?_⟩ <;> intro t l h <;> simp at h
    isplit <;> exact pure_intro wf_init_state
  isplit
  · iapply hasProg_all_funs (hG := g.genProgInGTarget) Pₜ $$ HPt
  isplit
  · iapply hasProg_all_funs (hG := g.genProgInGSource) Pₛ $$ HPs
  dsimp only [progsAre, stateInterp, sborGS_simulirisGS]
  imodintro
  iintro %Pₜ' %Pₛ' %σₜ' %σₛ' %Tₛ' ⟨#HPt', #HPs', -⟩
  ihave %ht := hasProg_agree (hG := g.genProgInGTarget) Pₜ Pₜ' $$ HPt HPt'
  ihave %hs := hasProg_agree (hG := g.genProgInGSource) Pₛ Pₛ' $$ HPs HPs'
  subst Pₜ' Pₛ'
  isplit <;> ipureintro <;> rfl

end Simuliris.StackedBorrows
