/-
Copyright (c) Iris developers and Simuliris developers
Released under the BSD 3-Clause license as described in LICENSE.
Port of simuliris/theories/tree_borrows/logical_state.v at 669e5f6.
-/
module

public import Iris.ProofMode
public import Simuliris.BaseLogic.GenSimProg
public import Simuliris.Simulation.Slsls
public import Simuliris.Simulation.GenLogRel
public import Simuliris.TreeBorrows.Defs
public import Simuliris.TreeBorrows.StepsWf
public import Simuliris.TreeBorrows.TkmapView
public import Simuliris.TreeBorrows.TreesEqual.TreesEqualBase
public import Simuliris.Std.FiniteMapDom
public import Simuliris.Std.FiniteMapLookup
public import Simuliris.Std.ListLookup

import Iris.BI.Lib.Fractional
import Iris.Instances.Lib.GhostMap
import Simuliris.Simulation.Lifting
import Simuliris.TreeBorrows.StepsProgress

/-! Heaplets, logical protectors, resource ownership and the Tree Borrows interpretation. -/

@[expose] public section

namespace Simuliris.TreeBorrows
open BorLang GMap Stdpp Iris Iris.BI Iris.COFE Iris.Std BigSepM BigSepL BigSepL2

local stepindex Nat
local bi (IProp GF)

@[rocq_alias simuliris.tree_borrows.logical_state.access_ensuring]
inductive AccessEnsuring where
  | strongly
  | weaklyNoChildren

attribute [rocq_alias simuliris.tree_borrows.logical_state.Strongly] AccessEnsuring.strongly
attribute [rocq_alias simuliris.tree_borrows.logical_state.WeaklyNoChildren] AccessEnsuring.weaklyNoChildren

@[rocq_alias simuliris.tree_borrows.logical_state.logical_protector]
inductive LogicalProtector where
  | deallocable
  | ensuringAccess (ae : AccessEnsuring)

attribute [rocq_alias simuliris.tree_borrows.logical_state.Deallocable] LogicalProtector.deallocable
attribute [rocq_alias simuliris.tree_borrows.logical_state.EnsuringAccess] LogicalProtector.ensuringAccess

abbrev CallSet := GMap Tag (GMap Loc LogicalProtector)
abbrev CallMap := GMap CallId CallSet
abbrev TagMap := GMap Tag (TagKind × Unit)
abbrev Heaplet := GMap Int Scalar
abbrev TaggedHeap := GMap (Tag × Block) Heaplet

@[rocq_alias simuliris.tree_borrows.logical_state.bor_stateGS]
class BorStateGS (GF : BundledGFunctors) where
  callInG : GhostMapG GF CallId CallSet (GMap CallId)
  callName : GName
  tagInG : TkmapG GF Tag Unit
  tagName : GName
  heapViewInG : GhostMapG GF (Tag × Block) Heaplet (GMap (Tag × Block))
  heapViewSourceName : GName
  heapViewTargetName : GName
  pubCallInG : GhostMapG GF CallId Unit (GMap CallId)
  pubCallName : GName
  taintedTagCollection : GhostMapG GF (Tag × Loc) Unit (GMap (Tag × Loc))
  taintedTagsName : GName

attribute [rocq_alias simuliris.tree_borrows.logical_state.BorStateGS] BorStateGS.mk
attribute [rocq_alias simuliris.tree_borrows.logical_state.call_inG] BorStateGS.callInG
attribute [rocq_alias simuliris.tree_borrows.logical_state.call_name] BorStateGS.callName
attribute [rocq_alias simuliris.tree_borrows.logical_state.tag_inG] BorStateGS.tagInG
attribute [rocq_alias simuliris.tree_borrows.logical_state.tag_name] BorStateGS.tagName
attribute [rocq_alias simuliris.tree_borrows.logical_state.heap_view_inG] BorStateGS.heapViewInG
attribute [rocq_alias simuliris.tree_borrows.logical_state.heap_view_source_name] BorStateGS.heapViewSourceName
attribute [rocq_alias simuliris.tree_borrows.logical_state.heap_view_target_name] BorStateGS.heapViewTargetName
attribute [rocq_alias simuliris.tree_borrows.logical_state.pub_call_inG] BorStateGS.pubCallInG
attribute [rocq_alias simuliris.tree_borrows.logical_state.pub_call_name] BorStateGS.pubCallName
attribute [rocq_alias simuliris.tree_borrows.logical_state.tainted_tag_collection] BorStateGS.taintedTagCollection
attribute [rocq_alias simuliris.tree_borrows.logical_state.tainted_tags_name] BorStateGS.taintedTagsName
attribute [reducible, instance 1100] BorStateGS.callInG
attribute [reducible, instance 1100] BorStateGS.tagInG
attribute [reducible, instance 1100] BorStateGS.heapViewInG
attribute [reducible, instance 1100] BorStateGS.pubCallInG
attribute [reducible, instance 1100] BorStateGS.taintedTagCollection

export BorStateGS (callName tagName heapViewSourceName heapViewTargetName pubCallName taintedTagsName)

@[rocq_alias simuliris.tree_borrows.logical_state.bor_stateGpreS]
class BorStateGpreS (GF : BundledGFunctors) where
  callPreInG : GhostMapG GF CallId CallSet (GMap CallId)
  tagPreInG : TkmapG GF Tag Unit
  heapViewPreInG : GhostMapG GF (Tag × Block) Heaplet (GMap (Tag × Block))
  pubCallPreInG : GhostMapG GF CallId Unit (GMap CallId)
  taintedTagPreCollection : GhostMapG GF (Tag × Loc) Unit (GMap (Tag × Loc))

attribute [rocq_alias simuliris.tree_borrows.logical_state.Build_bor_stateGpreS] BorStateGpreS.mk
attribute [rocq_alias simuliris.tree_borrows.logical_state.call_pre_inG] BorStateGpreS.callPreInG
attribute [rocq_alias simuliris.tree_borrows.logical_state.tag_pre_inG] BorStateGpreS.tagPreInG
attribute [rocq_alias simuliris.tree_borrows.logical_state.heap_view_pre_inG] BorStateGpreS.heapViewPreInG
attribute [rocq_alias simuliris.tree_borrows.logical_state.pub_call_pre_inG] BorStateGpreS.pubCallPreInG
attribute [rocq_alias simuliris.tree_borrows.logical_state.tainted_tag_pre_collection] BorStateGpreS.taintedTagPreCollection
attribute [reducible, instance] BorStateGpreS.callPreInG
attribute [reducible, instance] BorStateGpreS.tagPreInG
attribute [reducible, instance] BorStateGpreS.heapViewPreInG
attribute [reducible, instance] BorStateGpreS.pubCallPreInG
attribute [reducible, instance] BorStateGpreS.taintedTagPreCollection

@[rocq_alias simuliris.tree_borrows.logical_state.«bor_stateΣ»]
def borStateSig : List GFunctor.{0,0,0} :=
  [⟨constOF (HeapView CallId (Agree (DiscreteO CallSet)) (GMap CallId))⟩,
   ⟨constOF (HeapView (Tag × Block) (Agree (DiscreteO Heaplet)) (GMap (Tag × Block)))⟩,
   ⟨constOF (HeapView CallId (Agree (DiscreteO Unit)) (GMap CallId))⟩,
   ⟨constOF (HeapView (Tag × Loc) (Agree (DiscreteO Unit)) (GMap (Tag × Loc)))⟩] ++
    tkmapSig Tag Unit

@[instance, rocq_alias simuliris.tree_borrows.logical_state.«subG_bor_stateΣ»]
opaque subG_borStateSig (GF : BundledGFunctors) [h : SubG borStateSig GF] : BorStateGpreS GF := {
  callPreInG := ⟨SubG.elem (fs := borStateSig) 0⟩
  tagPreInG := @subG_tkmapSig GF Tag Unit _ _ _ _ _ h.right
  heapViewPreInG := ⟨SubG.elem (fs := borStateSig) 1⟩
  pubCallPreInG := ⟨SubG.elem (fs := borStateSig) 2⟩
  taintedTagPreCollection := ⟨SubG.elem (fs := borStateSig) 3⟩
}

@[rocq_alias simuliris.tree_borrows.logical_state.heaplet_lookup]
def heapletLookup (M : TaggedHeap) (k : Tag × Loc) : Option Scalar :=
  M[(k.1, k.2.1)]?.bind fun r => r[k.2.2]?

@[rocq_alias simuliris.tree_borrows.logical_state.heaplet_insert]
def heapletInsert (M : TaggedHeap) (k : Tag × Loc) (vn : Scalar) : TaggedHeap :=
  let r := M[(k.1, k.2.1)]?.getD ∅
  M.insert (k.1, k.2.1) (r.insert k.2.2 vn)

@[rocq_alias simuliris.tree_borrows.logical_state.heaplet_lookup_insert]
theorem heaplet_lookup_insert (M : TaggedHeap) (k : Tag × Loc) (v : Scalar) :
    heapletLookup (heapletInsert M k v) k = some v := by
  unfold heapletLookup heapletInsert
  cases M[(k.1, k.2.1)]? <;> simp

@[rocq_alias simuliris.tree_borrows.logical_state.heaplet_lookup_insert_ne]
theorem heaplet_lookup_insert_ne (M : TaggedHeap) (k₁ k₂ : Tag × Loc) (v : Scalar) (hn : k₁ ≠ k₂) :
    heapletLookup (heapletInsert M k₁ v) k₂ = heapletLookup M k₂ := by
  unfold heapletLookup heapletInsert
  dsimp only
  by_cases h : (k₁.1, k₁.2.1) = (k₂.1, k₂.2.1)
  · have hne : k₂.2.2 ≠ k₁.2.2 := by
      intro he
      obtain ⟨ht, hb⟩ := Prod.mk.inj h
      exact hn (Prod.ext ht (Prod.ext hb he.symm))
    rw [← h, Std.ExtTreeMap.getElem?_insert_self, Option.bind_some, lookup_insert_ne hne]
    cases M[(k₁.1, k₁.2.1)]? <;> rfl
  · rw [lookup_insert_ne (Ne.symm h)]

@[rocq_alias simuliris.tree_borrows.logical_state.heaplet_lookup_raw_insert_ne]
theorem heaplet_lookup_raw_insert_ne (k₁ k₂ : Tag × Loc) (M : TaggedHeap) (k : Tag × Block)
    (v : Heaplet) (hn : (k₁.1, k₁.2.1) ≠ (k₂.1, k₂.2.1)) (h : k = (k₁.1, k₁.2.1)) :
    heapletLookup (M.insert k v) k₂ = heapletLookup M k₂ := by
  subst k
  unfold heapletLookup
  rw [lookup_insert_ne (Ne.symm hn)]

@[rocq_alias simuliris.tree_borrows.logical_state.log_prot_le]
def LogProtLe : LogicalProtector → LogicalProtector → Prop
  | .deallocable, _ => True
  | _, .deallocable => False
  | _, .ensuringAccess .strongly => True
  | .ensuringAccess .strongly, _ => False
  | .ensuringAccess .weaklyNoChildren, .ensuringAccess .weaklyNoChildren => True

@[rocq_alias simuliris.tree_borrows.logical_state.log_prot_le_refl]
theorem log_prot_le_refl (lp : LogicalProtector) : LogProtLe lp lp := by
  rcases lp with _ | (⟨⟩ | ⟨⟩) <;> trivial

@[rocq_alias simuliris.tree_borrows.logical_state.log_prot_le_antisym]
theorem log_prot_le_antisym (lp₁ lp₂ : LogicalProtector) (h : LogProtLe lp₁ lp₂)
    (h' : LogProtLe lp₂ lp₁) : lp₁ = lp₂ := by
  rcases lp₁ with _ | (⟨⟩ | ⟨⟩) <;> rcases lp₂ with _ | (⟨⟩ | ⟨⟩) <;>
    first | rfl | contradiction

@[rocq_alias simuliris.tree_borrows.logical_state.log_prot_le_trans]
theorem log_prot_le_trans (lp₁ lp₂ lp₃ : LogicalProtector) (h : LogProtLe lp₁ lp₂)
    (h' : LogProtLe lp₂ lp₃) : LogProtLe lp₁ lp₃ := by
  rcases lp₁ with _ | (⟨⟩ | ⟨⟩) <;> rcases lp₂ with _ | (⟨⟩ | ⟨⟩) <;>
    rcases lp₃ with _ | (⟨⟩ | ⟨⟩) <;> trivial

variable {GF : BundledGFunctors}

section StateBijection

variable (R : Scalar → Scalar → IProp GF)

@[rocq_alias simuliris.tree_borrows.logical_state.call_set_in]
def CallSetIn (M : CallSet) (t : Tag) (l : Loc) (ls : LogicalProtector) :=
  ∃ L, M[t]? = some L ∧ L[l]? = some ls

@[rocq_alias simuliris.tree_borrows.logical_state.call_set_in']
def CallSetIn' (M : CallMap) (c : CallId) (t : Tag) (l : Loc) (ls : LogicalProtector) :=
  ∃ M', M[c]? = some M' ∧ CallSetIn M' t l ls

@[rocq_alias simuliris.tree_borrows.logical_state.pub_loc]
def pubLoc (σₜ σₛ : State) (l : Loc) : IProp GF :=
  iprop(∀ scₜ, ⌜σₜ.shp[l]? = some scₜ⌝ → ∃ scₛ, ⌜σₛ.shp[l]? = some scₛ⌝ ∗ R scₜ scₛ)

@[rocq_alias simuliris.tree_borrows.logical_state.priv_loc]
def PrivLoc (Mtag : TagMap) (Mₜ : TaggedHeap) (Mcall : CallMap) (t : Tag) (l : Loc) :=
  ∃ tk, Mtag[t]? = some (tk, ()) ∧ (heapletLookup Mₜ (t, l)).isSome ∧
    (tk = .local_ ∨ ∃ c ae, tk = .unq .act ∧ CallSetIn' Mcall c t l (.ensuringAccess ae))

@[rocq_alias simuliris.tree_borrows.logical_state.state_rel]
def stateRel (Mtag : TagMap) (Mₜ : TaggedHeap) (Mcall : CallMap) (σₜ σₛ : State) : IProp GF :=
  iprop(⌜dom σₛ.shp = dom σₜ.shp⌝ ∗
    ⌜TreesEqual σₛ.scs .forwards σₛ.strs σₜ.strs⌝ ∗
    ⌜σₛ.snp = σₜ.snp⌝ ∗
    ⌜σₛ.snc = σₜ.snc⌝ ∗
    ⌜σₛ.scs = σₜ.scs⌝ ∗
    ∀ l : Loc, ⌜σₜ.shp[l]?.isSome⌝ → pubLoc R σₜ σₛ l ∨ ⌜∃ t, PrivLoc Mtag Mₜ Mcall t l⌝)

@[rocq_alias simuliris.tree_borrows.logical_state.state_rel_persistent]
instance stateRel_persistent (Mtag : TagMap) (Mₜ : TaggedHeap) (Mcall : CallMap) (σₜ σₛ : State)
    [∀ scₜ scₛ, Persistent (R scₜ scₛ)] : Persistent (stateRel R Mtag Mₜ Mcall σₜ σₛ) := by
  unfold stateRel pubLoc
  infer_instance

end StateBijection

section BijectionLemmas

variable (R : Scalar → Scalar → IProp GF)
local notation "state_rel" => stateRel R

@[rocq_alias simuliris.tree_borrows.logical_state.state_rel_get_pure]
theorem stateRel_get_pure (Mtag : TagMap) (Mₜ : TaggedHeap) (Mcall : CallMap) (σₜ σₛ : State) :
    ⊢ state_rel Mtag Mₜ Mcall σₜ σₛ -∗ ⌜TreesEqual σₛ.scs .forwards σₛ.strs σₜ.strs ∧ σₛ.snp = σₜ.snp ∧ σₛ.snc = σₜ.snc ∧ σₛ.scs = σₜ.scs⌝ := by
  unfold stateRel
  iintro ⟨%hd, %hs, %hp, %hn, %hc, -⟩
  exact pure_intro ⟨hs, hp, hn, hc⟩

@[rocq_alias simuliris.tree_borrows.logical_state.state_rel_trees_eq]
theorem stateRel_trees_eq (Mtag : TagMap) (Mₜ : TaggedHeap) (Mcall : CallMap) (σₜ σₛ : State) :
    ⊢ state_rel Mtag Mₜ Mcall σₜ σₛ -∗ ⌜TreesEqual σₛ.scs .forwards σₛ.strs σₜ.strs⌝ := by
  unfold stateRel
  iintro ⟨%hd, %hs, %hp, %hn, %hc, -⟩
  exact pure_intro hs

@[rocq_alias simuliris.tree_borrows.logical_state.state_rel_trees_eq_2]
theorem stateRel_trees_eq_2 (Mtag : TagMap) (Mₜ : TaggedHeap) (Mcall : CallMap) (σₜ σₛ : State) :
    ⊢ state_rel Mtag Mₜ Mcall σₜ σₛ -∗ ⌜TreesEqual σₜ.scs .forwards σₛ.strs σₜ.strs⌝ := by
  unfold stateRel
  iintro ⟨%hd, %hs, %hp, %hn, %hc, -⟩
  ipureintro
  rw [← hc]
  exact hs

@[rocq_alias simuliris.tree_borrows.logical_state.state_rel_snp_eq]
theorem stateRel_snp_eq (Mtag : TagMap) (Mₜ : TaggedHeap) (Mcall : CallMap) (σₜ σₛ : State) :
    ⊢ state_rel Mtag Mₜ Mcall σₜ σₛ -∗ ⌜σₛ.snp = σₜ.snp⌝ := by
  unfold stateRel
  iintro ⟨%hd, %hs, %hp, %hn, %hc, -⟩
  exact pure_intro hp

@[rocq_alias simuliris.tree_borrows.logical_state.state_rel_snc_eq]
theorem stateRel_snc_eq (Mtag : TagMap) (Mₜ : TaggedHeap) (Mcall : CallMap) (σₜ σₛ : State) :
    ⊢ state_rel Mtag Mₜ Mcall σₜ σₛ -∗ ⌜σₛ.snc = σₜ.snc⌝ := by
  unfold stateRel
  iintro ⟨%hd, %hs, %hp, %hn, %hc, -⟩
  exact pure_intro hn

@[rocq_alias simuliris.tree_borrows.logical_state.state_rel_calls_eq]
theorem stateRel_calls_eq (Mtag : TagMap) (Mₜ : TaggedHeap) (Mcall : CallMap) (σₜ σₛ : State) :
    ⊢ state_rel Mtag Mₜ Mcall σₜ σₛ -∗ ⌜σₛ.scs = σₜ.scs⌝ := by
  unfold stateRel
  iintro ⟨%hd, %hs, %hp, %hn, %hc, -⟩
  exact pure_intro hc

@[rocq_alias simuliris.tree_borrows.logical_state.state_rel_dom_eq]
theorem stateRel_dom_eq (Mtag : TagMap) (Mₜ : TaggedHeap) (Mcall : CallMap) (σₜ σₛ : State) :
    ⊢ state_rel Mtag Mₜ Mcall σₜ σₛ -∗ ⌜dom σₜ.shp = dom σₛ.shp⌝ := by
  unfold stateRel
  iintro ⟨%hd, %hs, %hp, %hn, %hc, -⟩
  exact pure_intro hd.symm

@[rocq_alias simuliris.tree_borrows.logical_state.state_rel_upd_pub_both]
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

@[rocq_alias simuliris.tree_borrows.logical_state.priv_loc_upd_insert]
theorem privLoc_upd_insert (Mtag : TagMap) (Mₜ : TaggedHeap) (Mcall : CallMap)
    (t : Tag) (l : Loc) (t' : Tag) (l' : Loc) (sc : Scalar) (h : PrivLoc Mtag Mₜ Mcall t l) :
    PrivLoc Mtag (heapletInsert Mₜ (t', l') sc) Mcall t l := by
  obtain ⟨tk, ht, hs, hi⟩ := h
  refine ⟨tk, ht, ?_, hi⟩
  by_cases he : (t, l) = (t', l')
  · rw [he, heaplet_lookup_insert]; rfl
  · rw [heaplet_lookup_insert_ne _ _ _ _ (Ne.symm he)]
    exact hs

@[rocq_alias simuliris.tree_borrows.logical_state.state_rel_upd_priv_target]
theorem stateRel_upd_priv_target (Mtag : TagMap) (Mₜ : TaggedHeap) (Mcall : CallMap) (σₜ σₛ : State)
    (l : Loc) (t : Tag) (sc : Scalar) (hsome : σₜ.shp[l]?.isSome)
    (hpriv : PrivLoc Mtag Mₜ Mcall t l) :
    ⊢ state_rel Mtag Mₜ Mcall σₜ σₛ -∗ state_rel Mtag (heapletInsert Mₜ (t, l) sc) Mcall
      (stateUpdMem (fun h => h.insert l sc) σₜ) σₛ := by
  unfold stateRel
  iintro ⟨%hd, %hs, %hp, %hn, %hc, Hrel⟩
  simp only [stateUpdMem]
  isplitr
  · ipureintro
    rw [dom_insert_lookup _ _ _ hsome, hd]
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

@[rocq_alias simuliris.tree_borrows.logical_state.state_rel_upd_priv_source]
theorem stateRel_upd_priv_source (Mtag : TagMap) (Mₜ : TaggedHeap) (Mcall : CallMap) (σₜ σₛ : State)
    (l : Loc) (t : Tag) (sc : Scalar) (hsome : σₜ.shp[l]?.isSome)
    (hpriv : PrivLoc Mtag Mₜ Mcall t l) :
    ⊢ state_rel Mtag Mₜ Mcall σₜ σₛ -∗ state_rel Mtag Mₜ Mcall σₜ
      (stateUpdMem (fun h => h.insert l sc) σₛ) := by
  unfold stateRel
  iintro ⟨%hd, %hs, %hp, %hn, %hc, Hrel⟩
  simp only [stateUpdMem]
  isplitr
  · ipureintro
    have hsrc : σₛ.shp[l]?.isSome := by rw [← mem_dom, hd, mem_dom]; exact hsome
    rw [dom_insert_lookup _ _ _ hsrc, hd]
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

@[rocq_alias simuliris.tree_borrows.logical_state.state_rel_pub_if_not_priv]
theorem stateRel_pub_if_not_priv (Mtag : TagMap) (Mₜ : TaggedHeap) (Mcall : CallMap) (σₜ σₛ : State) (l : Loc) :
    ⊢ ⌜σₜ.shp[l]?.isSome⌝ -∗ state_rel Mtag Mₜ Mcall σₜ σₛ -∗
      ⌜∀ t, ¬ PrivLoc Mtag Mₜ Mcall t l⌝ -∗ pubLoc R σₜ σₛ l := by
  unfold stateRel
  iintro %h ⟨-, -, -, -, -, Hrel⟩ %hn
  icases Hrel $$ %l %h with ⟨Hpub|%hp⟩
  · iexact Hpub
  · obtain ⟨t, ht⟩ := hp
    exact False.elim (hn t ht)

@[rocq_alias simuliris.tree_borrows.logical_state.state_rel_heap_lookup_Some]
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

@[rocq_alias simuliris.tree_borrows.logical_state.state_rel_pub_or_priv]
theorem stateRel_pub_or_priv (Mtag : TagMap) (Mₜ : TaggedHeap) (Mcall : CallMap) (σₜ σₛ : State) (l : Loc) :
    ⊢ ⌜σₜ.shp[l]?.isSome⌝ -∗ state_rel Mtag Mₜ Mcall σₜ σₛ -∗
      pubLoc R σₜ σₛ l ∨ ⌜∃ t, PrivLoc Mtag Mₜ Mcall t l⌝ := by
  unfold stateRel
  iintro Hsome ⟨-, -, -, -, -, Hl⟩
  iapply Hl $$ %l Hsome

@[rocq_alias simuliris.tree_borrows.logical_state.pub_loc_lookup]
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

@[rocq_alias simuliris.tree_borrows.logical_state.call_set_is]
def callSetIs (callGname : GName) [GhostMapG GF CallId CallSet (GMap CallId)]
    (c : CallId) (M : CallSet) : IProp GF :=
  ghost_map_elem callGname (.own 1) c M

variable (noChildrenPredOn : Tag → Loc → Prop)

@[rocq_alias simuliris.tree_borrows.logical_state.protector_matches_strength]
def ProtectorMatchesStrength : LogicalProtector → Option Protector → Prop
  | .ensuringAccess .strongly, some prot => prot.strong = .strong
  | _, some prot => prot.strong = .weak
  | _, none => False

@[rocq_alias simuliris.tree_borrows.logical_state.item_protected_for]
def ItemProtectedFor (c : CallId) (it : Item) (blk : Block) (off : Int) (ps : LogicalProtector) :=
  ProtectorIsForCall c it.iprot ∧ ProtectorMatchesStrength ps it.iprot ∧
    (ps = .ensuringAccess .weaklyNoChildren → noChildrenPredOn it.itag (blk, off)) ∧
    (itemLookup it off).initialized = .init ∧ (itemLookup it off).perm ≠ .disabled ∧
    (itemLookup it off).perm ≠ .cell

@[rocq_alias simuliris.tree_borrows.logical_state.tag_protected_for]
def TagProtectedFor (c : CallId) (trs : Trees) (l : Loc) (t : Tag) (ps : LogicalProtector) :=
  match ps with
  | .ensuringAccess _ => ∃ it, TreesLookup trs l.1 t it ∧ ItemProtectedFor noChildrenPredOn c it l.1 l.2 ps
  | .deallocable => ∀ it, TreesLookup trs l.1 t it → ItemProtectedFor noChildrenPredOn c it l.1 l.2 ps

@[rocq_alias simuliris.tree_borrows.logical_state.call_set_interp]
def CallSetInterp (M : CallMap) (σ : State) : Prop :=
  (∀ (c : CallId) (M' : CallSet), M[c]? = some M' →
    c ∈ σ.scs ∧ ∀ (t : Tag) (L : GMap Loc LogicalProtector), M'[t]? = some L →
      TagValid σ.snp t ∧ ∀ (l : Loc) ps, L[l]? = some ps →
        TagProtectedFor noChildrenPredOn c σ.strs l t ps) ∧
  (∀ (c₁ : CallId) (M₁ : CallSet) (c₂ : CallId) (M₂ : CallSet) (t : Tag),
    M[c₁]? = some M₁ → M[c₂]? = some M₂ → t ∈ dom M₁ → t ∈ dom M₂ → c₁ = c₂)

@[rocq_alias simuliris.tree_borrows.logical_state.loc_protected_by]
def LocProtectedBy (σ : State) (t : Tag) (l : Loc) (c : CallId) (ps : LogicalProtector) :=
  c ∈ σ.scs ∧ TagValid σ.snp t ∧ TagProtectedFor noChildrenPredOn c σ.strs l t ps

@[rocq_alias simuliris.tree_borrows.logical_state.call_set_interp_access]
theorem callSetInterp_access (M : CallMap) (σ : State) (c : CallId) (t : Tag) (l : Loc)
    (ps : LogicalProtector) (hi : CallSetInterp noChildrenPredOn M σ) (h : CallSetIn' M c t l ps) :
    LocProtectedBy noChildrenPredOn σ t l c ps := by
  obtain ⟨M', hm, L, hm', hl⟩ := h
  obtain ⟨hc, hi'⟩ := hi.1 c M' hm
  obtain ⟨ht, hi''⟩ := hi' t L hm'
  exact ⟨hc, ht, hi'' l ps hl⟩

end CallDefs

abbrev callSetToken [BorStateGS GF] := callSetIs (GF := GF) (callName GF)

scoped notation:50 c:51 " @@ " M:51 => callSetToken c M

section HeapDefs

@[rocq_alias simuliris.tree_borrows.logical_state.bor_state_pre_unq]
def BorStatePreUnq (l : Loc) (t : Tag) (σ : State) :=
  ∃ it, TreesLookup σ.strs l.1 t it ∧
    ((itemLookup it l.2).initialized = .init → (itemLookup it l.2).perm ≠ .disabled)

@[rocq_alias simuliris.tree_borrows.logical_state.bor_state_pre]
def BorStatePre (l : Loc) (t : Tag) (tk : TagKind) (σ : State) : Prop :=
  match tk with
  | .local_ => True
  | _ => ∃ it : Item, TreesLookup σ.strs l.1 t it ∧
      ((itemLookup it l.2).initialized = PermInit.init → (itemLookup it l.2).perm ≠ .disabled)

@[rocq_alias simuliris.tree_borrows.logical_state.bor_state_pre_unq_or]
theorem bor_state_pre_unq_or (l : Loc) (t : Tag) (tk : TagKind) (σ : State)
    (h : tk = .unq .act ∨ tk = .unq .res) : BorStatePre l t tk σ = BorStatePreUnq l t σ := by
  rcases h with rfl | rfl <;> rfl

@[rocq_alias simuliris.tree_borrows.logical_state.bor_state_post_unq]
def BorStatePostUnq (l : Loc) (t : Tag) (σ : State) (it : Item) (tr : Tree Item)
    (tkk : TkActivationKind) :=
  let P := (itemLookup it l.2).perm = .frozen → ProtectorIsActive it.iprot σ.scs
  (P → match (itemLookup it l.2).perm with
    | .active => tkk = .act
    | .reserved _ => tkk = .res
    | _ => False) ∧
  ∀ it' t', TreeLookup tr t' it' →
    match relDec tr t' t with
    | .child (.strict .immediate) => (itemLookup it' l.2).perm = .disabled
    | .child _ => True
    | .foreign (.parent _) => (itemLookup it' l.2).perm ≠ .disabled
    | .foreign .cousin =>
      let lp := itemLookup it' l.2
      lp.initialized = .lazy ∨ match lp.perm with
        | .active => False
        | .cell | .disabled | .reservedIM => True
        | _ => tkk = .res ∨ ¬P

@[rocq_alias simuliris.tree_borrows.logical_state.bor_state_own_on]
def BorStateOwnOn (l : Loc) (t : Tag) (tk : TagKind) (σ : State) (it : Item) (tr : Tree Item) :=
  (itemLookup it l.2).initialized = .init ∧
  match tk with
  | .local_ => (itemLookup it l.2).perm = .active ∧ it.iprot = none ∧
      ∀ it' t', TreeLookup tr t' it' → t = t'
  | .unq tkk => BorStatePostUnq l t σ it tr tkk
  | .pub => (itemLookup it l.2).perm = .frozen ∧
      ∀ it' t', TreeLookup tr t' it' →
        match relDec tr t' t with
        | .child .this => True
        | .child (.strict _) => (itemLookup it' l.2).perm ≠ .active
        | .foreign (.parent _) => (itemLookup it' l.2).perm ≠ .disabled
        | .foreign .cousin => (itemLookup it' l.2).perm ≠ .active

theorem BorStateOwnOn.of_range {σ : State} {t : Tag} {l : Loc} {tk : TagKind}
    {it : Item} {tr : Tree Item} {sz : Nat}
    (ho : ∀ i : Nat, i < sz → BorStateOwnOn (l +ₗ i) t tk σ it tr) :
    ∀ z, Range'Contains (l.2, sz) z → BorStateOwnOn (l.1, z) t tk σ it tr := by
  intro z hz
  dsimp [Range'Contains, Loc'] at hz
  let n := (z - l.2).toNat
  have hn : n < sz := by dsimp [n, Loc']; omega
  have he : (l.1, z) = l +ₗ n := by
    dsimp [shiftLoc, n, Loc']
    exact Prod.ext rfl (by dsimp; omega)
  rw [he]
  exact ho n hn

@[rocq_alias simuliris.tree_borrows.logical_state.bor_state_own]
def BorStateOwn (l : Loc) (t : Tag) (tk : TagKind) (σ : State) :=
  ∃ it tr, TreeLookup tr t it ∧ σ.strs[l.1]? = some tr ∧ BorStateOwnOn l t tk σ it tr

@[rocq_alias simuliris.tree_borrows.logical_state.bor_state_own_some_tree]
theorem bor_state_own_some_tree (l : Loc) (t : Tag) (tk : TagKind) (σ : State)
    (h : BorStateOwn l t tk σ) : ∃ tr, σ.strs[l.1]? = some tr := by
  obtain ⟨_, tr, _, hl, _⟩ := h
  exact ⟨tr, hl⟩

@[rocq_alias simuliris.tree_borrows.logical_state.loc_controlled]
def LocControlled (l : Loc) (t : Tag) (tk : TagKind) (sc : Scalar) (σ : State) :=
  BorStatePre l t tk σ → BorStateOwn l t tk σ ∧ σ.shp[l]? = some sc

@[rocq_alias simuliris.tree_borrows.logical_state.loc_controlled_mem_insert_ne]
theorem loc_controlled_mem_insert_ne (l l' : Loc) (t : Tag) (tk : TagKind) (sc sc' : Scalar)
    (σ : State) (hn : l ≠ l') (h : LocControlled l t tk sc σ) :
    LocControlled l t tk sc (stateUpdMem (fun m => m.insert l' sc') σ) := by
  intro hp
  obtain ⟨ho, hm⟩ := h hp
  exact ⟨ho, (lookup_insert_ne hn).trans hm⟩

@[rocq_alias simuliris.tree_borrows.logical_state.loc_controlled_mem_insert]
theorem loc_controlled_mem_insert (l : Loc) (t : Tag) (tk : TagKind) (sc sc' : Scalar)
    (σ : State) (h : LocControlled l t tk sc σ) :
    LocControlled l t tk sc' (stateUpdMem (fun m => m.insert l sc') σ) := by
  intro hp
  obtain ⟨ho, _⟩ := h hp
  exact ⟨ho, Std.ExtTreeMap.getElem?_insert_self⟩

@[rocq_alias simuliris.tree_borrows.logical_state.dom_agree_on_tag]
def DomAgreeOnTag (Mₜ Mₛ : TaggedHeap) (t : Tag) :=
  (∀ l, (heapletLookup Mₜ (t, l)).isSome → (heapletLookup Mₛ (t, l)).isSome) ∧
  (∀ l, (heapletLookup Mₛ (t, l)).isSome → (heapletLookup Mₜ (t, l)).isSome)

@[rocq_alias simuliris.tree_borrows.logical_state.dom_agree_on_tag_update_same]
theorem dom_agree_on_tag_update_same (Mₜ Mₛ : TaggedHeap) (t : Tag) (blk : Block) (nm₁ nm₂ : Heaplet)
    (h : DomAgreeOnTag Mₜ Mₛ t) (hd : dom nm₁ = dom nm₂) :
    DomAgreeOnTag (Mₜ.insert (t, blk) nm₁) (Mₛ.insert (t, blk) nm₂) t := by
  obtain ⟨h₁, h₂⟩ := h
  constructor <;> intro l hx <;> unfold heapletLookup at hx ⊢ <;> by_cases he : l.1 = blk
  all_goals
    first
    | rw [he, Std.ExtTreeMap.getElem?_insert_self, Option.bind_some, ← mem_dom] at hx ⊢
      exact hd ▸ hx
    | have hn : (t, l.1) ≠ (t, blk) := fun eq => he (Prod.mk.inj eq).2
      rw [lookup_insert_ne hn] at hx ⊢
      first | exact h₁ l hx | exact h₂ l hx

@[rocq_alias simuliris.tree_borrows.logical_state.dom_agree_on_tag_update_same_delete]
theorem dom_agree_on_tag_update_same_delete (Mₜ Mₛ : TaggedHeap) (t : Tag) (blk : Block)
    (h : DomAgreeOnTag Mₜ Mₛ t) :
    DomAgreeOnTag (Mₜ.erase (t, blk)) (Mₛ.erase (t, blk)) t := by
  obtain ⟨h₁, h₂⟩ := h
  constructor <;> intro l hx <;> unfold heapletLookup at hx ⊢ <;> by_cases he : l.1 = blk
  all_goals
    first
    | solve | simp [he] at hx
    | have hn : (t, l.1) ≠ (t, blk) := fun eq => he (Prod.mk.inj eq).2
      rw [lookup_erase_ne hn] at hx ⊢
      first | exact h₁ l hx | exact h₂ l hx

@[rocq_alias simuliris.tree_borrows.logical_state.dom_agree_on_tag_upd_ne]
theorem dom_agree_on_tag_upd_ne (Mₜ Mₛ : TaggedHeap) (t t' : Tag) (blk : Block)
    (nm₁ nm₂ : Heaplet) (hne : t ≠ t') (h : DomAgreeOnTag Mₜ Mₛ t') :
    DomAgreeOnTag (Mₜ.insert (t, blk) nm₁) (Mₛ.insert (t, blk) nm₂) t' := by
  obtain ⟨h₁, h₂⟩ := h
  constructor <;> intro l hx
  all_goals
    have hn : (t', l.1) ≠ (t, blk) := fun eq => hne (Prod.mk.inj eq.symm).1
    unfold heapletLookup at hx ⊢
    rw [lookup_insert_ne hn] at hx ⊢
    first | exact h₁ l hx | exact h₂ l hx

@[rocq_alias simuliris.tree_borrows.logical_state.dom_agree_on_tag_upd_ne_delete]
theorem dom_agree_on_tag_upd_ne_delete (Mₜ Mₛ : TaggedHeap) (t t' : Tag) (blk : Block)
    (hne : t ≠ t') (h : DomAgreeOnTag Mₜ Mₛ t') :
    DomAgreeOnTag (Mₜ.erase (t, blk)) (Mₛ.erase (t, blk)) t' := by
  obtain ⟨h₁, h₂⟩ := h
  constructor <;> intro l hx
  all_goals
    have hn : (t', l.1) ≠ (t, blk) := fun eq => hne (Prod.mk.inj eq.symm).1
    unfold heapletLookup at hx ⊢
    rw [lookup_erase_ne hn] at hx ⊢
    first | exact h₁ l hx | exact h₂ l hx

@[rocq_alias simuliris.tree_borrows.logical_state.dom_agree_on_tag_upd_delete]
theorem dom_agree_on_tag_upd_delete (Mₜ Mₛ : TaggedHeap) (t t' : Tag) (blk : Block)
    (h : DomAgreeOnTag Mₜ Mₛ t') :
    DomAgreeOnTag (Mₜ.erase (t, blk)) (Mₛ.erase (t, blk)) t' := by
  by_cases he : t = t'
  · subst t
    exact dom_agree_on_tag_update_same_delete _ _ _ _ h
  · exact dom_agree_on_tag_upd_ne_delete _ _ _ _ _ he h

@[rocq_alias simuliris.tree_borrows.logical_state.dom_agree_on_tag_not_elem]
theorem dom_agree_on_tag_not_elem (Mₜ Mₛ : TaggedHeap) (t : Tag)
    (ht : ∀ l, heapletLookup Mₜ (t, l) = none) (hs : ∀ l, heapletLookup Mₛ (t, l) = none) :
    DomAgreeOnTag Mₜ Mₛ t := by
  constructor <;> intro l hx
  · simp [ht] at hx
  · simp [hs] at hx

@[rocq_alias simuliris.tree_borrows.logical_state.dom_agree_on_tag_target_insert_same_dom]
theorem dom_agree_on_tag_target_insert_same_dom (Mₛ Mₜ : TaggedHeap) (t : Tag) (blk : Block)
    (t' : Tag) (old new : Heaplet) (hl : Mₜ[(t, blk)]? = some old) (hd : dom old = dom new)
    (h : DomAgreeOnTag Mₜ Mₛ t') :
    DomAgreeOnTag (Mₜ.insert (t, blk) new) Mₛ t' := by
  obtain ⟨h₁, h₂⟩ := h
  constructor <;> intro l hx
  · apply h₁ l
    unfold heapletLookup at hx ⊢
    obtain ⟨_, hb⟩ := Option.isSome_iff_exists.mp hx
    obtain ⟨mo, hm, hval⟩ := Option.bind_eq_some_iff.mp hb
    rcases lookup_insert_some.mp hm with ⟨he, rfl⟩ | ⟨_, ho⟩
    · rw [he, hl, Option.bind_some, ← mem_dom, hd, mem_dom]
      exact Option.isSome_of_eq_some hval
    · rw [ho, Option.bind_some]
      exact Option.isSome_of_eq_some hval
  · unfold heapletLookup
    by_cases he : (t', l.1) = (t, blk)
    · have h := h₂ l hx
      unfold heapletLookup at h
      rw [he, hl, Option.bind_some, ← mem_dom, hd, mem_dom] at h
      rw [he, Std.ExtTreeMap.getElem?_insert_self, Option.bind_some]
      exact h
    · rw [lookup_insert_ne he]
      exact h₂ l hx

@[rocq_alias simuliris.tree_borrows.logical_state.dom_agree_on_tag_source_insert_same_dom]
theorem dom_agree_on_tag_source_insert_same_dom (Mₛ Mₜ : TaggedHeap) (t : Tag) (blk : Block)
    (t' : Tag) (old new : Heaplet) (hl : Mₛ[(t, blk)]? = some old) (hd : dom old = dom new)
    (h : DomAgreeOnTag Mₜ Mₛ t') :
    DomAgreeOnTag Mₜ (Mₛ.insert (t, blk) new) t' := by
  obtain ⟨h₁, h₂⟩ := h
  constructor <;> intro l hx
  · unfold heapletLookup
    by_cases he : (t', l.1) = (t, blk)
    · have h := h₁ l hx
      unfold heapletLookup at h
      rw [he, hl, Option.bind_some, ← mem_dom, hd, mem_dom] at h
      rw [he, Std.ExtTreeMap.getElem?_insert_self, Option.bind_some]
      exact h
    · rw [lookup_insert_ne he]
      exact h₁ l hx
  · apply h₂ l
    unfold heapletLookup at hx ⊢
    obtain ⟨_, hb⟩ := Option.isSome_iff_exists.mp hx
    obtain ⟨mo, hm, hval⟩ := Option.bind_eq_some_iff.mp hb
    rcases lookup_insert_some.mp hm with ⟨he, rfl⟩ | ⟨_, ho⟩
    · rw [he, hl, Option.bind_some, ← mem_dom, hd, mem_dom]
      exact Option.isSome_of_eq_some hval
    · rw [ho, Option.bind_some]
      exact Option.isSome_of_eq_some hval

@[rocq_alias simuliris.tree_borrows.logical_state.dom_unique_per_tag]
def DomUniquePerTag (M : TaggedHeap) : Prop :=
  ∀ (tg : Tag) (l₁ l₂ : Block), (tg, l₁) ∈ dom M → (tg, l₂) ∈ dom M → l₁ = l₂

@[rocq_alias simuliris.tree_borrows.logical_state.tag_interp]
def TagInterp (M : TagMap) (Mₜ Mₛ : TaggedHeap) (σₜ σₛ : State) : Prop :=
  (∀ (t : Tag) tk, M[t]? = some (tk, ()) →
    TagValid σₜ.snp t ∧ TagValid σₛ.snp t ∧
    (tk = .local_ → (∀ (blk : Block) m, Mₜ[(t, blk)]? = some m → m ≠ ∅) ∧
      (∀ (blk : Block) m, Mₛ[(t, blk)]? = some m → m ≠ ∅)) ∧
    (∀ l scₜ, heapletLookup Mₜ (t, l) = some scₜ → LocControlled l t tk scₜ σₜ) ∧
    (∀ l scₛ, heapletLookup Mₛ (t, l) = some scₛ → LocControlled l t tk scₛ σₛ) ∧
    DomAgreeOnTag Mₜ Mₛ t) ∧
  (∀ (t : Tag) (blk : Block), Mₜ[(t, blk)]?.isSome → M[t]?.isSome) ∧
  (∀ (t : Tag) (blk : Block), Mₛ[(t, blk)]?.isSome → M[t]?.isSome) ∧
  DomUniquePerTag Mₜ ∧ DomUniquePerTag Mₛ

end HeapDefs

abbrev tagToken [BorStateGS GF] (p : Tag) (tk : TagKind) : IProp GF :=
  tkmapElem (tagName GF) p tk ()

scoped notation:50 p:51 " $$ᵏ " tk:51 => tagToken p tk

@[rocq_alias simuliris.tree_borrows.logical_state.tk_to_frac]
def tkToFrac : TagKind → DFrac
  | .pub => .discard
  | _ => .own 1

section PublicCallIds
variable [BorStateGS GF]

@[rocq_alias simuliris.tree_borrows.logical_state.pub_cid]
def pubCid (c : CallId) : IProp GF := ghost_map_elem (pubCallName GF) .discard c ()

@[rocq_alias simuliris.tree_borrows.logical_state.pub_cid_persistent]
instance pubCid_persistent (c : CallId) : Persistent (pubCid (GF := GF) c) := by
  unfold pubCid
  infer_instance

@[rocq_alias simuliris.tree_borrows.logical_state.call_id_is_public]
def callIdIsPublic (σₜ σₛ : State) (c : CallId) : IProp GF :=
  iprop(⌜c ∉ σₜ.scs ∧ c ∉ σₛ.scs ∧ c < σₜ.snc ∧ c < σₛ.snc⌝ ∨ c @@ ∅)

@[rocq_alias simuliris.tree_borrows.logical_state.pub_cid_interp]
def pubCidInterp (σₜ σₛ : State) : IProp GF :=
  iprop(∃ M : GMap CallId Unit, ghost_map_auth (pubCallName GF) (.own 1) M ∗
    [∗map] c ↦ _u ∈ M, callIdIsPublic σₜ σₛ c ∗ pubCid c)

@[rocq_alias simuliris.tree_borrows.logical_state.call_id_is_public_mono]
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

@[rocq_alias simuliris.tree_borrows.logical_state.pub_cid_interp_preserve]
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

@[rocq_alias simuliris.tree_borrows.logical_state.pub_cid_interp_preserve_sub]
theorem pubCidInterp_preserve_sub (σₜ σₛ σₜ' σₛ' : State)
    (ht : σₜ'.scs ⊆ σₜ.scs) (hs : σₛ'.scs ⊆ σₛ.scs)
    (hlt : σₜ.snc = σₜ'.snc) (hls : σₛ.snc = σₛ'.snc) :
    ⊢ pubCidInterp σₜ σₛ -∗ pubCidInterp σₜ' σₛ' := by
  refine pubCidInterp_preserve σₜ σₛ σₜ' σₛ' ?_ ?_ (Nat.le_of_eq hlt) (Nat.le_of_eq hls)
  · exact fun _ h => .inr (ht _ h)
  · exact fun _ h => .inr (hs _ h)

@[rocq_alias simuliris.tree_borrows.logical_state.pub_cid_interp_preserve_initcall]
theorem pubCidInterp_preserve_initCall (σₜ σₛ σₜ' σₛ' : State)
    (ht : σₜ'.scs ⊆ {σₜ.snc} ∪ σₜ.scs) (hs : σₛ'.scs ⊆ {σₛ.snc} ∪ σₛ.scs)
    (hlt : σₜ.snc.succ = σₜ'.snc) (hls : σₛ.snc.succ = σₛ'.snc) :
    ⊢ pubCidInterp σₜ σₛ -∗ pubCidInterp σₜ' σₛ' := by
  refine pubCidInterp_preserve σₜ σₛ σₜ' σₛ' ?_ ?_
    (by rw [← hlt]; exact Nat.le_succ _) (by rw [← hls]; exact Nat.le_succ _)
  · exact fun _ h => (mem_union.mp (ht _ h)).imp_left fun he => Nat.le_of_eq (mem_singleton.mp he).symm
  · exact fun _ h => (mem_union.mp (hs _ h)).imp_left fun he => Nat.le_of_eq (mem_singleton.mp he).symm

@[rocq_alias simuliris.tree_borrows.logical_state.pub_cid_endcall]
theorem pubCid_endCall (σₛ σₜ : State) (c : CallId)
    (hin : c ∈ σₛ.scs) (hlts : c < σₛ.snc) (hltt : c < σₜ.snc) :
    ⊢ pubCid c -∗ pubCidInterp σₜ σₛ -∗ c @@ ∅ ∗
      pubCidInterp ⟨σₜ.shp, σₜ.strs, σₜ.scs \ {c}, σₜ.snp, σₜ.snc⟩
        ⟨σₛ.shp, σₛ.strs, σₛ.scs \ {c}, σₛ.snp, σₛ.snc⟩ := by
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

@[rocq_alias simuliris.tree_borrows.logical_state.call_id_make_public]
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

@[rocq_alias simuliris.tree_borrows.logical_state.tag_tainted_for]
def tagTaintedFor (t : Tag) (l : Loc) : IProp GF :=
  ghost_map_elem (taintedTagsName GF) .discard (t, l) ()

@[rocq_alias simuliris.tree_borrows.logical_state.tag_tainted_interp]
def tagTaintedInterp (σₛ : State) : IProp GF :=
  iprop(∃ M : GMap (Tag × Loc) Unit, ghost_map_auth (taintedTagsName GF) (.own 1) M ∗
    ∀ (t : Tag) (l : Loc), ⌜M[(t, l)]?.isSome⌝ -∗
      tagTaintedFor t l ∗ ⌜DisabledTag σₛ.scs σₛ.strs σₛ.snp t l⌝)

@[rocq_alias simuliris.tree_borrows.logical_state.ispoison]
def isPoison (vₜ : Value) (l : Loc) (t : Tag) (sz : Nat) : IProp GF :=
  iprop(∃ i : Nat, ⌜i < vₜ.length ∧ vₜ = List.replicate sz .poison⌝ ∗ tagTaintedFor t (l +ₗ i))

@[rocq_alias simuliris.tree_borrows.logical_state.ispoison_length]
theorem isPoison_length (vₜ : Value) (l : Loc) (t : Tag) (sz : Nat) :
    ⊢ isPoison vₜ l t sz -∗ ⌜vₜ.length = sz⌝ := by
  unfold isPoison
  iintro ⟨%i, %hi, -⟩
  ipureintro
  rw [hi.2, List.length_replicate]

@[rocq_alias simuliris.tree_borrows.logical_state.tag_tainted_interp_insert]
theorem tagTaintedInterp_insert (σₛ : State) (t : Tag) (l : Loc) (hn : DisabledTag σₛ.scs σₛ.strs σₛ.snp t l) :
    ⊢ tagTaintedInterp σₛ ==∗ tagTaintedInterp σₛ ∗ tagTaintedFor t l := by
  unfold tagTaintedInterp tagTaintedFor
  iintro ⟨%M, Hauth, #Hinterp⟩
  cases hl : M[(t, l)]? with
  | some u =>
    cases u
    imodintro
    have hm : M[(t, l)]?.isSome := Option.isSome_of_eq_some hl
    ihave ⟨$, -⟩ := Hinterp $$ %t %l %hm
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
      iframe He %hn
    · iapply Hinterp $$ %t' %l' %h

@[rocq_alias simuliris.tree_borrows.logical_state.tag_tainted_interp_lookup]
theorem tagTaintedInterp_lookup (σₛ : State) (t : Tag) (l : Loc) :
    ⊢ tagTaintedFor t l -∗ tagTaintedInterp σₛ -∗
      ⌜DisabledTag σₛ.scs σₛ.strs σₛ.snp t l⌝ := by
  unfold tagTaintedInterp tagTaintedFor
  iintro Hel ⟨%M, Hauth, Hinterp⟩
  ihave %hl := ghost_map_lookup $$ Hauth Hel
  have hm : M[(t, l)]?.isSome := Option.isSome_of_eq_some hl
  ihave ⟨-, %hs⟩ := Hinterp $$ %t %l %hm
  iframe %hs

end TaintedTags

@[rocq_alias simuliris.tree_borrows.logical_state.tag_is_unq]
def TagIsUnq (Mtag : TagMap) (Mₜ : TaggedHeap) (tg : Tag) (l : Loc) :=
  ∃ tkp, Mtag[tg]? = some (.unq tkp, ()) ∧ (heapletLookup Mₜ (tg, l)).isSome

section StateInterp
variable [BorStateGS GF] (R : Scalar → Scalar → IProp GF)

@[rocq_alias simuliris.tree_borrows.logical_state.bor_auth]
def borAuth (Mcall : CallMap) (Mtag : TagMap) (Mₜ Mₛ : TaggedHeap) : IProp GF :=
  iprop(ghost_map_auth (callName GF) (.own 1) Mcall ∗
    tkmapAuth (tagName GF) 1 Mtag ∗
    ghost_map_auth (heapViewTargetName GF) (.own 1) Mₜ ∗
    ghost_map_auth (heapViewSourceName GF) (.own 1) Mₛ)

@[rocq_alias simuliris.tree_borrows.logical_state.bor_interp_inner]
def borInterpInner (σₜ σₛ : State) (Mcall : CallMap) (Mtag : TagMap) (Mₜ Mₛ : TaggedHeap) : IProp GF :=
  iprop(borAuth Mcall Mtag Mₜ Mₛ ∗
    tagTaintedInterp σₛ ∗
    pubCidInterp σₜ σₛ ∗
    stateRel R Mtag Mₜ Mcall σₜ σₛ ∗
    ⌜CallSetInterp (TagIsUnq Mtag Mₜ) Mcall σₜ⌝ ∗
    ⌜TagInterp Mtag Mₜ Mₛ σₜ σₛ⌝ ∗
    ⌜StateWf σₛ⌝ ∗
    ⌜StateWf σₜ⌝)

@[rocq_alias simuliris.tree_borrows.logical_state.bor_interp]
def borInterp (σₜ σₛ : State) : IProp GF :=
  iprop(∃ (Mcall : CallMap) (Mtag : TagMap) (Mₜ Mₛ : TaggedHeap),
    borInterpInner R σₜ σₛ Mcall Mtag Mₜ Mₛ)

@[rocq_alias simuliris.tree_borrows.logical_state.bor_interp_get_pure]
theorem borInterp_get_pure (σₜ σₛ : State) :
    ⊢ borInterp R σₜ σₛ -∗ ⌜TreesEqual σₛ.scs .forwards σₛ.strs σₜ.strs ∧ σₛ.snp = σₜ.snp ∧
      σₛ.snc = σₜ.snc ∧ σₛ.scs = σₜ.scs ∧ StateWf σₛ ∧ StateWf σₜ ∧
      dom σₛ.shp = dom σₜ.shp⌝ := by
  unfold borInterp borInterpInner
  iintro ⟨%Mcall, %Mtag, %Mₜ, %Mₛ, -, -, -, Hstate, -, -, %hws, %hwt⟩
  ihave %h := stateRel_get_pure R $$ Hstate
  ihave %hd := stateRel_dom_eq R $$ Hstate
  obtain ⟨hs, hp, hn, hc⟩ := h
  exact pure_intro ⟨hs, hp, hn, hc, hws, hwt, hd.symm⟩

@[rocq_alias simuliris.tree_borrows.logical_state.bor_interp_get_state_wf]
theorem borInterp_get_stateWf (σₜ σₛ : State) :
    ⊢ borInterp R σₜ σₛ -∗ ⌜StateWf σₜ⌝ ∗ ⌜StateWf σₛ⌝ := by
  unfold borInterp borInterpInner
  iintro ⟨%Mcall, %Mtag, %Mₜ, %Mₛ, -, -, -, -, -, -, %hws, %hwt⟩
  iframe %hwt %hws

end StateInterp

@[rocq_alias simuliris.tree_borrows.logical_state.list_to_heaplet]
def listToHeaplet {A : Type _} : List A → Int → GMap Int A
  | [], _ => ∅
  | sc :: scr, idx => (listToHeaplet scr (idx + 1)).insert idx sc

@[rocq_alias simuliris.tree_borrows.logical_state.array_tag]
def arrayTag [BorStateGS GF] (γh : GName) (t : Tag) (l : Loc) (dq : DFrac)
    (scs : List Scalar) : IProp GF :=
  ghost_map_elem γh dq (t, l.1) (listToHeaplet scs l.2)

abbrev arrayTagTarget [BorStateGS GF] := arrayTag (GF := GF) (heapViewTargetName GF)
abbrev arrayTagSource [BorStateGS GF] := arrayTag (GF := GF) (heapViewSourceName GF)

scoped notation:50 l:51 " ↦t∗[" tk "]{" t "} " scs:51 => arrayTagTarget t l (tkToFrac tk) scs
scoped notation:50 l:51 " ↦s∗[" tk "]{" t "} " scs:51 => arrayTagSource t l (tkToFrac tk) scs

@[rocq_alias simuliris.tree_borrows.logical_state.array_tag_map]
def arrayTagMap (l : Loc) (t : Tag) (v : List Scalar) : TaggedHeap :=
  (∅ : TaggedHeap).insert (t, l.1) (listToHeaplet v l.2)

@[rocq_alias simuliris.tree_borrows.logical_state.list_to_heaplet_empty_length]
theorem list_to_heaplet_empty_length {A : Type _} (lst : List A) (idx : Int) :
    listToHeaplet lst idx = ∅ ↔ lst.length = 0 := by
  cases lst with
  | nil => simp [listToHeaplet]
  | cons hd tl =>
    constructor
    · intro h
      have he : (∅ : GMap Int A)[idx]? = some hd := by
        rw [← h, listToHeaplet, Std.ExtTreeMap.getElem?_insert_self]
      contradiction
    · simp

theorem TaggedHeap.nonempty_after_write {H : TaggedHeap} {t tg : Tag}
    {blk : Block} {off : Int} {v v' : Value}
    (hlen : v.length = v'.length) (hh : H[(t, blk)]? = some (listToHeaplet v off))
    (hloc : ∀ (b : Block) (m : Heaplet), H[(tg, b)]? = some m → m ≠ ∅)
    (b : Block) (m : Heaplet) (hm : (H.insert (t, blk) (listToHeaplet v' off))[(tg, b)]? = some m) :
    m ≠ ∅ := by
  rcases lookup_insert_some.mp hm with ⟨he, rfl⟩ | ⟨_, h⟩
  · obtain ⟨rfl, _⟩ := Prod.mk.inj he
    intro he
    exact hloc _ _ hh ((list_to_heaplet_empty_length ..).mpr
      (hlen.trans ((list_to_heaplet_empty_length ..).mp he)))
  · exact hloc b m h

@[rocq_alias simuliris.tree_borrows.logical_state.list_to_heaplet_lookup_Some]
theorem list_to_heaplet_lookup_Some {A : Type _} (lst : List A) (idx lu : Int) (r : A)
    (h : (listToHeaplet lst idx)[lu]? = some r) : idx ≤ lu ∧ lu < idx + lst.length := by
  induction lst generalizing idx with
  | nil => simp [listToHeaplet] at h
  | cons hd tl ih =>
    rw [listToHeaplet] at h
    rw [List.length_cons]
    rcases lookup_insert_some.mp h with ⟨rfl, rfl⟩ | ⟨_, hh⟩
    · omega
    · have := ih _ hh
      omega

@[rocq_alias simuliris.tree_borrows.logical_state.list_to_heaplet_lookup_None]
theorem list_to_heaplet_lookup_None {A : Type _} (lst : List A) (idx lu : Int)
    (h : (listToHeaplet lst idx)[lu]? = none) : ¬(idx ≤ lu ∧ lu < idx + lst.length) := by
  induction lst generalizing idx with
  | nil => simp
  | cons hd tl ih =>
    rw [listToHeaplet] at h
    rw [List.length_cons]
    by_cases he : lu = idx
    · simp [he] at h
    · rw [lookup_insert_ne he] at h
      have := ih _ h
      omega

@[rocq_alias simuliris.tree_borrows.logical_state.list_to_heaplet_nth]
theorem list_to_heaplet_nth {A : Type _} (lst : List A) (idx : Int) (off : Nat) :
    (listToHeaplet lst idx)[idx + off]? = lst[off]? := by
  induction lst generalizing idx off with
  | nil => simp [listToHeaplet]
  | cons hd tl ih =>
    cases off with
    | zero => simp [listToHeaplet]
    | succ off =>
      rw [listToHeaplet, lookup_insert_ne (by omega), List.getElem?_cons_succ, ← ih (idx + 1) off,
        show idx + ↑(off + 1) = idx + 1 + ↑off by omega]

@[rocq_alias simuliris.tree_borrows.logical_state.list_to_heaplet_dom]
theorem list_to_heaplet_dom {A : Type _} (lst : List A) (base i : Int) :
    (base ≤ i ∧ i < base + lst.length) ↔ i ∈ dom (listToHeaplet lst base) := by
  rw [mem_dom]
  constructor
  · intro h
    cases hl : (listToHeaplet lst base)[i]? with
    | some => rfl
    | none => exact False.elim (list_to_heaplet_lookup_None _ _ _ hl h)
  · intro h
    obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp h
    exact list_to_heaplet_lookup_Some _ _ _ r hr

@[rocq_alias simuliris.tree_borrows.logical_state.list_to_heaplet_dom_1]
theorem list_to_heaplet_dom_1 {A : Type _} (lst₁ lst₂ : List A) (idx : Int)
    (hlen : lst₁.length = lst₂.length) :
    dom (listToHeaplet lst₁ idx) = dom (listToHeaplet lst₂ idx) := by
  apply LawfulSet.ext
  intro x
  rw [mem_dom, mem_dom]
  constructor <;> intro h
  · obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp h
    have hb := list_to_heaplet_lookup_Some _ _ _ y hy
    cases he : (listToHeaplet lst₂ idx)[x]? with
    | some => rfl
    | none => exact False.elim (list_to_heaplet_lookup_None _ _ _ he (by omega))
  · obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp h
    have hb := list_to_heaplet_lookup_Some _ _ _ y hy
    cases he : (listToHeaplet lst₁ idx)[x]? with
    | some => rfl
    | none => exact False.elim (list_to_heaplet_lookup_None _ _ _ he (by omega))

@[rocq_alias simuliris.tree_borrows.logical_state.list_to_heaplet_dom_2]
theorem list_to_heaplet_dom_2 {A : Type _} (lst₁ lst₂ : List A) (idx : Int)
    (hd : dom (listToHeaplet lst₁ idx) = dom (listToHeaplet lst₂ idx)) :
    lst₁.length = lst₂.length := by
  cases lst₁ with
  | nil =>
    cases lst₂ with
    | nil => rfl
    | cons y ys =>
      have hm := (list_to_heaplet_dom (y :: ys) idx idx).mp (by simp; omega)
      rw [← hd] at hm
      simp [listToHeaplet] at hm
  | cons x xs =>
    cases lst₂ with
    | nil =>
      have hm := (list_to_heaplet_dom (x :: xs) idx idx).mp (by simp; omega)
      rw [hd] at hm
      simp [listToHeaplet] at hm
    | cons y ys =>
      apply Nat.le_antisymm
      · have hm := (list_to_heaplet_dom (x :: xs) idx (idx + xs.length)).mp
          (by simp only [List.length_cons]; omega)
        rw [hd, ← list_to_heaplet_dom] at hm
        simp only [List.length_cons] at hm ⊢
        omega
      · have hm := (list_to_heaplet_dom (y :: ys) idx (idx + ys.length)).mp
          (by simp only [List.length_cons]; omega)
        rw [← hd, ← list_to_heaplet_dom] at hm
        simp only [List.length_cons] at hm ⊢
        omega

@[rocq_alias simuliris.tree_borrows.logical_state.read_range]
def readRange {T : Type _} : Int → Nat → GMap Int T → Option (List T)
  | _, 0, _ => some []
  | base, sz + 1, M =>
    M[base]?.bind fun hd => (readRange (1 + base) sz M).bind fun tl => some (hd :: tl)

@[rocq_alias simuliris.tree_borrows.logical_state.read_range_length]
theorem read_range_length (T : Type _) (base : Int) (sz : Nat) (M : GMap Int T) (vs : List T)
    (h : readRange base sz M = some vs) : vs.length = sz := by
  induction sz generalizing vs base with
  | zero => cases h; rfl
  | succ sz ih =>
    rw [readRange] at h
    obtain ⟨v₀, hv, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨vS, hs, h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    rw [List.length_cons, ih _ _ hs]

@[rocq_alias simuliris.tree_borrows.logical_state.read_range_valid_iff]
theorem read_range_valid_iff (T : Type _) (base : Int) (sz : Nat) (M : GMap Int T) :
    (∀ i, base ≤ i ∧ i < base + sz → i ∈ dom M) ↔ (readRange base sz M).isSome := by
  induction sz generalizing base with
  | zero => simp [readRange]; intros; omega
  | succ sz ih =>
    rw [readRange]
    obtain ⟨ihl, ihr⟩ := ih (1 + base)
    constructor
    · intro h
      obtain ⟨v₀, hv⟩ := exists_lookup_of_mem_dom (h base (by omega))
      obtain ⟨vS, hs⟩ := Option.isSome_iff_exists.mp (ihl fun i hi => h i (by omega))
      rw [hv, Option.bind_some, hs, Option.bind_some]
      rfl
    · intro h i hi
      obtain ⟨_, h⟩ := Option.isSome_iff_exists.mp h
      obtain ⟨v₀, hv, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨vS, hs, h⟩ := Option.bind_eq_some_iff.mp h
      by_cases he : base = i
      · subst i
        exact mem_dom_of_lookup hv
      · exact ihr (Option.isSome_of_eq_some hs) i (by omega)

@[rocq_alias simuliris.tree_borrows.logical_state.read_range_lookup_nth]
theorem read_range_lookup_nth (T : Type _) (base : Int) (sz : Nat) (M : GMap Int T) (vs : List T)
    (h : readRange base sz M = some vs) (k : Nat) (v : T) (hv : vs[k]? = some v) :
    M[base + k]? = some v := by
  induction k generalizing base sz vs with
  | zero =>
    cases vs with
    | nil => contradiction
    | cons x xs =>
      cases hv
      cases sz with
      | zero => simp [readRange] at h
      | succ sz =>
        rw [readRange] at h
        obtain ⟨v', hv', h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨vs', hs, h⟩ := Option.bind_eq_some_iff.mp h
        cases h
        simpa using hv'
  | succ k ih =>
    cases vs with
    | nil => simp at hv
    | cons x xs =>
      rw [List.getElem?_cons_succ] at hv
      cases sz with
      | zero => simp [readRange] at h
      | succ sz =>
        rw [readRange] at h
        obtain ⟨v', hv', h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨vs', hs, h⟩ := Option.bind_eq_some_iff.mp h
        cases h
        rw [show base + ↑(k + 1) = 1 + base + ↑k by omega]
        exact ih _ _ _ hs hv

@[rocq_alias simuliris.tree_borrows.logical_state.read_range_lookup_nth_inverse]
theorem read_range_lookup_nth_inverse (T : Type _) (base : Int) (sz : Nat) (M : GMap Int T)
    (vs : List T) (h : readRange base sz M = some vs) (k : Nat) (v : T)
    (hl : M[base + k]? = some v) (hk : k < sz) : vs[k]? = some v := by
  rw [← read_range_length _ _ _ _ _ h] at hk
  have hh := List.getElem?_eq_getElem hk
  have hm := read_range_lookup_nth _ _ _ _ _ h _ _ hh
  rw [hl] at hm
  exact hh.trans hm.symm

@[rocq_alias simuliris.tree_borrows.logical_state.read_range_list_to_heaplet_read_memory_strict]
theorem read_range_list_to_heaplet_read_memory_strict (lhl lrd : Loc) (sz : Nat)
    (vₜ vrd : Value) (hp : Mem) (hr : readRange lrd.2 sz (listToHeaplet vₜ lhl.2) = some vrd)
    (he : lhl.1 = lrd.1)
    (hh : ∀ i : Nat, i < vrd.length → hp[lrd +ₗ i]? = vrd[i]?) :
    readMem lrd sz hp = some vrd := by
  obtain ⟨blk, off⟩ := lhl
  obtain ⟨b, rd⟩ := lrd
  change blk = b at he
  subst b
  change Int at off rd
  change readRange rd sz (listToHeaplet vₜ off) = some vrd at hr
  have hlen := read_range_length _ _ _ _ _ hr
  apply readMem_values' _ _ _ _ hlen
  intro i hi
  have hb := (read_range_valid_iff _ _ _ _).mpr (Option.isSome_of_eq_some hr)
  simp only [← list_to_heaplet_dom] at hb
  obtain ⟨os, hos⟩ : ∃ os : Nat, off + os = rd := by
    have := hb rd (by omega)
    exact ⟨(rd - off).toNat, by omega⟩
  subst rd
  have hbound := hb (off + ↑(os + i)) (by omega)
  dsimp only [shiftLoc] at hh ⊢
  refine (hh i (by omega)).trans ?_
  symm
  cases hx : vrd[i]? with
  | none => have := List.getElem?_eq_none_iff.mp hx; omega
  | some x =>
    -- Lines 1017–1018 also identify the value in the original list.
    -- The strict memory hypothesis has already given the desired equality.
    have _hlist : vₜ[os + i]? = some x := by
      have hl := read_range_lookup_nth _ _ _ _ _ hr i x hx
      rw [show off + ↑os + ↑i = off + ↑(os + i) by omega, list_to_heaplet_nth] at hl
      exact hl
    rfl

@[rocq_alias simuliris.tree_borrows.logical_state.read_range_list_to_heaplet_read_memory]
theorem read_range_list_to_heaplet_read_memory (lhl lrd : Loc) (sz : Nat)
    (vₜ vrd : Value) (hp : Mem) (hr : readRange lrd.2 sz (listToHeaplet vₜ lhl.2) = some vrd)
    (he : lhl.1 = lrd.1)
    (hh : ∀ i : Nat, i < vₜ.length → hp[lhl +ₗ i]? = vₜ[i]?) :
    readMem lrd sz hp = some vrd := by
  obtain ⟨blk, off⟩ := lhl
  obtain ⟨b, rd⟩ := lrd
  change blk = b at he
  subst b
  change Int at off rd
  change readRange rd sz (listToHeaplet vₜ off) = some vrd at hr
  have hlen := read_range_length _ _ _ _ _ hr
  apply readMem_values' _ _ _ _ hlen
  intro i hi
  have hb := (read_range_valid_iff _ _ _ _).mpr (Option.isSome_of_eq_some hr)
  simp only [← list_to_heaplet_dom] at hb
  obtain ⟨os, hos⟩ : ∃ os : Nat, off + os = rd := by
    have := hb rd (by omega)
    exact ⟨(rd - off).toNat, by omega⟩
  subst rd
  have hbound := hb (off + ↑(os + i)) (by omega)
  dsimp only [shiftLoc] at hh ⊢
  rw [show off + ↑os + ↑i = off + ↑(os + i) by omega, hh (os + i) (by omega)]
  symm
  cases hx : vrd[i]? with
  | none => have := List.getElem?_eq_none_iff.mp hx; omega
  | some x =>
    have hl := read_range_lookup_nth _ _ _ _ _ hr i x hx
    rw [show off + ↑os + ↑i = off + ↑(os + i) by omega, list_to_heaplet_nth] at hl
    exact hl.symm

@[rocq_alias simuliris.tree_borrows.logical_state.write_range_to_list]
def writeRangeToList {T : Type _} : Nat → List T → List T → List T
  | _, [], into => into
  | base, hd :: tl, into => (writeRangeToList (base + 1) tl into).set base hd

@[rocq_alias simuliris.tree_borrows.logical_state.write_range]
def writeRange {T : Type _} (hlBase start : Int) (vals into : List T) : Option (List T) :=
  if hlBase ≤ start ∧ start + vals.length ≤ hlBase + into.length then
    some (writeRangeToList (start - hlBase).toNat vals into)
  else none

@[rocq_alias simuliris.tree_borrows.logical_state.write_range_valid_iff]
theorem write_range_valid_iff {T : Type _} (hlBase start : Int) (vals into : List T) :
    (hlBase ≤ start ∧ start + vals.length ≤ hlBase + into.length) ↔
      (writeRange hlBase start vals into).isSome := by
  unfold writeRange
  split <;> simp_all

@[rocq_alias simuliris.tree_borrows.logical_state.write_range_is_Some_read_range]
theorem write_range_is_Some_read_range {T : Type _} (hlBase start : Int) (vals into : List T)
    (h : (writeRange hlBase start vals into).isSome) :
    (readRange start vals.length (listToHeaplet into hlBase)).isSome := by
  have hb := (write_range_valid_iff _ _ _ _).mpr h
  apply (read_range_valid_iff _ _ _ _).mp
  intro i hi
  apply (list_to_heaplet_dom _ _ _).mp
  omega

@[rocq_alias simuliris.tree_borrows.logical_state.write_range_to_list_is_Some]
theorem write_range_to_list_is_Some {T : Type _} (hlBase start : Int) (vals into out : List T)
    (h : writeRange hlBase start vals into = some out) :
    ∃ base, writeRangeToList base vals into = out ∧ start = hlBase + base ∧
      (base : Int) + vals.length ≤ into.length := by
  unfold writeRange at h
  split at h
  · exact ⟨(start - hlBase).toNat, Option.some.inj h, by omega⟩
  · contradiction

@[rocq_alias simuliris.tree_borrows.logical_state.write_range_to_list_same_length]
theorem write_range_to_list_same_length {T : Type _} (base : Nat) (vals into out : List T)
    (h : writeRangeToList base vals into = out) : into.length = out.length := by
  subst out
  induction vals generalizing base into with
  | nil => rfl
  | cons v vals ih => rw [writeRangeToList, List.length_set, ← ih]

@[rocq_alias simuliris.tree_borrows.logical_state.write_range_to_list_length]
theorem write_range_to_list_length {T : Type _} (base : Nat) (vals into : List T) :
    (writeRangeToList base vals into).length = into.length :=
  (write_range_to_list_same_length _ _ _ _ rfl).symm

@[rocq_alias simuliris.tree_borrows.logical_state.write_range_same_length]
theorem write_range_same_length {T : Type _} (hlBase start : Int) (vals into out : List T)
    (h : writeRange hlBase start vals into = some out) : into.length = out.length := by
  obtain ⟨base, hw, _⟩ := write_range_to_list_is_Some _ _ _ _ _ h
  exact write_range_to_list_same_length base _ _ _ hw

@[rocq_alias simuliris.tree_borrows.logical_state.write_mem_insert]
theorem write_mem_insert (l : Loc) (vs : Value) (hp : Mem) (li : Loc) (vi : Scalar)
    (hli : l.1 = li.1 → li.2 < l.2) :
    writeMem l vs (hp.insert li vi) = (writeMem l vs hp).insert li vi := by
  induction vs generalizing hp l with
  | nil => rfl
  | cons v vs ih =>
    rw [writeMem, writeMem, ← ih]
    · rw [insert_insert_ne _ _ _ (show li ≠ l from fun he => by
        subst l
        exact (Int.lt_irrefl _) (hli rfl))]
    · intro h
      exact Int.lt_trans (hli h) (Int.lt_add_of_pos_right _ (by decide))

@[rocq_alias simuliris.tree_borrows.logical_state.write_range_write_memory]
theorem write_range_write_memory (lhl lwr : Loc) (vₜ vwr vₜ' : Value)
    (hp : Mem) (h : writeRange lhl.2 lwr.2 vwr vₜ = some vₜ') (he : lhl.1 = lwr.1)
    (hi : ∀ i : Nat, i < vₜ.length → hp[lhl +ₗ i]? = vₜ[i]?) :
    ∃ hp', writeMem lwr vwr hp = hp' ∧
      ∀ i : Nat, i < vₜ.length → hp'[lhl +ₗ i]? = vₜ'[i]? := by
  obtain ⟨base, hw, hb, hl⟩ := write_range_to_list_is_Some _ _ _ _ _ h
  clear h
  obtain ⟨blk, off⟩ := lhl
  obtain ⟨b, wr⟩ := lwr
  change blk = b at he
  subst b
  change Int at off wr
  change wr = off + base at hb
  induction vwr generalizing vₜ' base wr with
  | nil =>
    rw [writeRangeToList] at hw
    subst vₜ'
    exact ⟨hp, rfl, hi⟩
  | cons v vs ih =>
    rw [List.length_cons] at hl
    rw [writeRangeToList] at hw
    generalize htail : writeRangeToList (base + 1) vs vₜ = vₜ₁ at hw
    dsimp only [shiftLoc] at hi
    obtain ⟨hp', hh, hh'⟩ := ih vₜ₁ (base + 1) htail (by omega) (wr + 1) (by omega)
    rw [writeMem, write_mem_insert _ _ _ _ _ (by intro _; exact Int.lt_add_of_pos_right _ (by decide))]
    change writeMem (blk, wr + 1) vs hp = hp' at hh
    dsimp only [shiftLoc] at hh' ⊢
    rw [hh]
    refine ⟨_, rfl, ?_⟩
    intro idx hidx
    by_cases he : idx = base
    · subst idx
      rw [hb, Std.ExtTreeMap.getElem?_insert_self, ← hw,
        List.getElem?_set_self (by rw [← write_range_to_list_same_length _ _ _ _ htail]; omega)]
    · rw [lookup_insert_ne (show (blk, off + ↑idx) ≠ (blk, wr) by
        intro he'; have := (Prod.mk.inj he').2; omega), hh' idx hidx, ← hw,
        List.getElem?_set_ne (Ne.symm he)]

@[rocq_alias simuliris.tree_borrows.logical_state.write_range_write_memory_smaller]
theorem write_range_write_memory_smaller (lhl lwr : Loc) (vₜ vwr vₜ' : Value)
    (hp : Mem) (h : writeRange lhl.2 lwr.2 vwr vₜ = some vₜ') (he : lhl.1 = lwr.1)
    (hi : ∀ i : Nat, i < vwr.length → hp[lwr +ₗ i]?.isSome) :
    ∃ hp', writeMem lwr vwr hp = hp' ∧
      ∀ i : Nat, i < vwr.length → hp'[lwr +ₗ i]? = vwr[i]? := by
  obtain ⟨base, hw, hb, hl⟩ := write_range_to_list_is_Some _ _ _ _ _ h
  clear h
  obtain ⟨blk, off⟩ := lhl
  obtain ⟨b, wr⟩ := lwr
  change blk = b at he
  subst b
  change Int at off wr
  change wr = off + base at hb
  induction vwr generalizing vₜ' base wr with
  | nil =>
    rw [writeRangeToList] at hw
    subst vₜ'
    exact ⟨hp, rfl, fun i hi => by simp at hi⟩
  | cons v vs ih =>
    rw [List.length_cons] at hl
    rw [writeRangeToList] at hw
    generalize htail : writeRangeToList (base + 1) vs vₜ = vₜ₁ at hw
    dsimp only [shiftLoc] at hi
    have hi' : ∀ i : Nat, i < vs.length → hp[((blk, wr + 1) : Loc) +ₗ i]?.isSome := by
      intro i hii
      dsimp only [shiftLoc]
      rw [show wr + 1 + ↑i = wr + ↑(i + 1) by omega]
      exact hi (i + 1) (by simpa)
    obtain ⟨hp', hh, hh'⟩ := ih vₜ₁ (base + 1) htail (by omega) (wr + 1) hi' (by omega)
    rw [writeMem, write_mem_insert _ _ _ _ _ (by intro _; exact Int.lt_add_of_pos_right _ (by decide))]
    change writeMem (blk, wr + 1) vs hp = hp' at hh
    dsimp only [shiftLoc] at hh' ⊢
    rw [hh]
    refine ⟨_, rfl, ?_⟩
    intro idx hidx
    cases idx with
    | zero => simp
    | succ idx =>
      rw [lookup_insert_ne (show (blk, wr + ↑(idx + 1)) ≠ (blk, wr) by
        intro he; have := (Prod.mk.inj he).2; omega), List.getElem?_cons_succ,
        ← hh' idx (by simpa using hidx), show wr + ↑(idx + 1) = wr + 1 + ↑idx by omega]

@[rocq_alias simuliris.tree_borrows.logical_state.write_range_to_list_lookup_inv]
theorem write_range_to_list_lookup_inv {T : Type _} (b : Nat) (vnew vold : List T) (i : Nat)
    (r : Option T) (h : (writeRangeToList b vnew vold)[i]? = r) :
    (b ≤ i ∧ i < b + vnew.length ∧ i < vold.length → r = vnew[i - b]?) ∧
     (¬(b ≤ i ∧ i < b + vnew.length ∧ i < vold.length) → r = vold[i]?) := by
  induction vnew generalizing b vold i r with
  | nil => exact ⟨by simp; omega, fun _ => h.symm⟩
  | cons v vs ih =>
    rw [writeRangeToList] at h
    rw [List.length_cons]
    by_cases hi : i = b ∧ i < vold.length
    · obtain ⟨rfl, hlt⟩ := hi
      rw [List.getElem?_set_self (by rw [write_range_to_list_length]; exact hlt)] at h
      subst r
      exact ⟨fun _ => by simp, by omega⟩
    · have he : ((writeRangeToList (b + 1) vs vold).set b v)[i]? =
          (writeRangeToList (b + 1) vs vold)[i]? := by
        by_cases he : i = b
        · subst i
          rw [List.getElem?_eq_none (by rw [List.length_set, write_range_to_list_length]; omega),
            List.getElem?_eq_none (by rw [write_range_to_list_length]; omega)]
        · exact List.getElem?_set_ne (Ne.symm he)
      rw [he] at h
      obtain ⟨h₁, h₂⟩ := ih _ _ _ _ h
      constructor
      · intro ht
        rw [show i - b = (i - (b + 1)) + 1 by omega, List.getElem?_cons_succ]
        exact h₁ (by omega)
      · intro hn
        exact h₂ (by omega)

@[rocq_alias simuliris.tree_borrows.logical_state.write_range_to_list_lookup]
theorem write_range_to_list_lookup {T : Type _} (b : Nat) (vnew vold : List T) (i : Nat)
    (r : Option T) (h : (b ≤ i ∧ i < b + vnew.length ∧ i < vold.length → r = vnew[i - b]?) ∧
     (¬(b ≤ i ∧ i < b + vnew.length ∧ i < vold.length) → r = vold[i]?)) :
    (writeRangeToList b vnew vold)[i]? = r := by
  induction vnew generalizing b vold i r with
  | nil => exact (h.2 (by simp; omega)).symm
  | cons v vs ih =>
    simp only [List.length_cons] at h
    obtain ⟨h₁, h₂⟩ := h
    rw [writeRangeToList]
    by_cases hi : i = b ∧ i < vold.length
    · obtain ⟨rfl, hlt⟩ := hi
      rw [List.getElem?_set_self (by rw [write_range_to_list_length]; exact hlt)]
      simpa using (h₁ (by omega)).symm
    · have he : ((writeRangeToList (b + 1) vs vold).set b v)[i]? =
          (writeRangeToList (b + 1) vs vold)[i]? := by
        by_cases he : i = b
        · subst i
          rw [List.getElem?_eq_none (by rw [List.length_set, write_range_to_list_length]; omega),
            List.getElem?_eq_none (by rw [write_range_to_list_length]; omega)]
        · exact List.getElem?_set_ne (Ne.symm he)
      rw [he]
      apply ih
      constructor
      · intro ht
        rw [show i - b = (i - (b + 1)) + 1 by omega, List.getElem?_cons_succ] at h₁
        exact h₁ (by omega)
      · intro hn
        exact h₂ (by omega)

@[rocq_alias simuliris.tree_borrows.logical_state.write_range_to_to_list]
theorem write_range_to_to_list {T : Type _} (b₁ b₂ : Int) (vnew vold : List T)
    (h : b₁ ≤ b₂ ∧ b₂ + vnew.length ≤ b₁ + vold.length) :
    writeRange b₁ b₂ vnew vold = some (writeRangeToList (b₂ - b₁).toNat vnew vold) := by
  rw [writeRange, ite_eq_left h]

@[rocq_alias simuliris.tree_borrows.logical_state.read_list_range]
def readListRange {T : Type _} : Nat → Nat → List T → Option (List T)
  | _, 0, _ => some []
  | base, size + 1, lst =>
      lst[base]?.bind fun v₀ => (readListRange (base + 1) size lst).bind fun vs => some (v₀ :: vs)

@[rocq_alias simuliris.tree_borrows.logical_state.read_range_heaplet_to_list]
theorem read_range_heaplet_to_list {T : Type _} (base₁ base₂ : Int) (size : Nat) (lst : List T)
    (hb : base₁ ≤ base₂) :
    readRange base₂ size (listToHeaplet lst base₁) =
      readListRange (base₂ - base₁).toNat size lst := by
  induction size generalizing base₁ base₂ with
  | zero => rfl
  | succ sz ih =>
    obtain ⟨idx, rfl⟩ : ∃ idx : Nat, base₂ = base₁ + idx := ⟨(base₂ - base₁).toNat, by omega⟩
    rw [readRange, readListRange, list_to_heaplet_nth,
      show (base₁ + ↑idx - base₁).toNat = idx by omega]
    cases lst[idx]? with
    | none => rfl
    | some v =>
      rw [Option.bind_some, Option.bind_some, ih _ _ (by omega),
        show (1 + (base₁ + ↑idx) - base₁).toNat = idx + 1 by omega]

@[rocq_alias simuliris.tree_borrows.logical_state.ghost_map_array_tag_update]
theorem ghost_map_array_tag_update [BorStateGS GF] (γh : GName) (M : TaggedHeap)
    (v v' : Value) (t : Tag) (l : Loc) (_hlen : v.length = v'.length) :
    ⊢ ghost_map_auth γh (.own 1) M -∗ arrayTag γh t l (.own 1) v ==∗
      arrayTag γh t l (.own 1) v' ∗ ghost_map_auth γh (.own 1) (arrayTagMap l t v' ∪ₘ M) := by
  iintro Hauth Hel
  rw [arrayTagMap, singleton_union]
  unfold arrayTag
  imod ghost_map_update (listToHeaplet v' l.2) $$ Hauth Hel with ⟨Hauth, Hel⟩
  imodintro
  rw [partialMap_insert]
  iframe

@[rocq_alias simuliris.tree_borrows.logical_state.ghost_map_array_tag_insert]
theorem ghost_map_array_tag_insert [BorStateGS GF] (γh : GName) (M : TaggedHeap)
    (v : Value) (t : Tag) (l : Loc) (tk : TagKind) (hn : M[(t, l.1)]? = none) :
    ⊢ ghost_map_auth γh (.own 1) M ==∗ arrayTag γh t l (tkToFrac tk) v ∗
      ghost_map_auth γh (.own 1) (arrayTagMap l t v ∪ₘ M) := by
  iintro Hauth
  have hn' : get? M (t, l.1) = none := hn
  imod ghost_map_insert (t, l.1) (listToHeaplet v l.2) hn' $$ Hauth with ⟨Hauth, Hel⟩
  rw [partialMap_insert, arrayTagMap, singleton_union]
  iframe Hauth
  unfold arrayTag
  cases tk <;> simp only [tkToFrac]
  · imod ghost_map_elem_persist $$ Hel with Hel
    imodintro
    iexact Hel
  all_goals imodintro; iexact Hel

section ValRel
variable [BorStateGS GF]

@[rocq_alias simuliris.tree_borrows.logical_state.sc_rel]
def scRel (sc₁ sc₂ : Scalar) : IProp GF :=
  match sc₁, sc₂ with
  | .int z₁, .int z₂ => iprop(⌜z₁ = z₂⌝)
  | .fnPtr f₁, .fnPtr f₂ => iprop(⌜f₁ = f₂⌝)
  | .ptr l₁ p₁, .ptr l₂ p₂ => iprop(⌜l₁ = l₂⌝ ∗ ⌜p₁ = p₂⌝ ∗ p₁ $$ᵏ .pub)
  | .callId c, .callId c' => iprop(⌜c = c'⌝ ∗ pubCid c)
  | _, .poison => iprop(True)
  | _, _ => iprop(False)

@[rocq_alias simuliris.tree_borrows.logical_state.sc_rel_source_poison]
theorem scRel_source_poison (t : Scalar) : ⊢ scRel t .poison := by
  cases t <;> exact true_intro

@[rocq_alias simuliris.tree_borrows.logical_state.value_rel]
def valueRel (v₁ v₂ : Value) : IProp GF :=
  iprop([∗list] scₜ; scₛ ∈ v₁; v₂, scRel scₜ scₛ)

@[rocq_alias simuliris.tree_borrows.logical_state.rrel]
def rrel (r₁ r₂ : Result) : IProp GF :=
  match r₁, r₂ with
  | .val v₁, .val v₂ => valueRel v₁ v₂
  | .place l₁ bor₁ T₁, .place l₂ bor₂ T₂ =>
      iprop(scRel (.ptr l₁ bor₁) (.ptr l₂ bor₂) ∧ ⌜T₁ = T₂⌝)
  | _, _ => iprop(False)

@[rocq_alias simuliris.tree_borrows.logical_state.sc_rel_persistent]
instance scRel_persistent (scₜ scₛ : Scalar) : Persistent (scRel (GF := GF) scₜ scₛ) := by
  cases scₜ <;> cases scₛ <;> unfold scRel <;> infer_instance

@[rocq_alias simuliris.tree_borrows.logical_state.value_rel_persistent]
instance valueRel_persistent (vₜ vₛ : Value) : Persistent (valueRel (GF := GF) vₜ vₛ) := by
  unfold valueRel
  infer_instance

@[rocq_alias simuliris.tree_borrows.logical_state.rrel_persistent]
instance rrel_persistent (rₜ rₛ : Result) : Persistent (rrel (GF := GF) rₜ rₛ) := by
  cases rₜ <;> cases rₛ <;> unfold rrel <;> infer_instance

@[rocq_alias simuliris.tree_borrows.logical_state.sc_rel_ptr_source]
theorem scRel_ptr_source (scₜ : Scalar) (lₛ : Loc) (tₛ : Tag) :
    ⊢ scRel scₜ (.ptr lₛ tₛ) -∗ ⌜scₜ = Scalar.ptr lₛ tₛ⌝ ∗ tₛ $$ᵏ .pub := by
  iintro H
  cases scₜ <;> unfold scRel <;> try (iexfalso; iexact H)
  icases H with ⟨%he, %ht, H⟩
  subst_vars
  iframe H
  exact pure_intro rfl

@[rocq_alias simuliris.tree_borrows.logical_state.sc_rel_fnptr_source]
theorem scRel_fnPtr_source (scₜ : Scalar) (fn : FName) :
    ⊢ scRel scₜ (.fnPtr fn) -∗ ⌜scₜ = Scalar.fnPtr fn⌝ := by
  cases scₜ <;> unfold scRel <;> try (iintro H; iexfalso; iexact H)
  iintro %he
  exact pure_intro (congrArg Scalar.fnPtr he)

@[rocq_alias simuliris.tree_borrows.logical_state.sc_rel_int_source]
theorem scRel_int_source (scₜ : Scalar) (z : Int) :
    ⊢ scRel scₜ (.int z) -∗ ⌜scₜ = Scalar.int z⌝ := by
  cases scₜ <;> unfold scRel <;> try (iintro H; iexfalso; iexact H)
  iintro %he
  exact pure_intro (congrArg Scalar.int he)

@[rocq_alias simuliris.tree_borrows.logical_state.sc_rel_cid_source]
theorem scRel_cid_source (scₜ : Scalar) (c : CallId) :
    ⊢ scRel scₜ (.callId c) -∗ ⌜scₜ = Scalar.callId c⌝ ∗ pubCid c := by
  cases scₜ <;> unfold scRel <;> try (iintro H; iexfalso; iexact H)
  iintro ⟨%he, H⟩
  subst_vars
  iframe H
  exact pure_intro rfl

@[rocq_alias simuliris.tree_borrows.logical_state.sc_rel_poison_target]
theorem scRel_poison_target (scₛ : Scalar) : ⊢ scRel .poison scₛ -∗ ⌜scₛ = Scalar.poison⌝ := by
  cases scₛ <;> unfold scRel <;> iintro H <;> first | exact pure_intro rfl | iexfalso; iexact H

@[rocq_alias simuliris.tree_borrows.logical_state.sc_rel_ptr_target]
theorem scRel_ptr_target (scₛ : Scalar) (lₜ : Loc) (tₜ : Tag) :
    ⊢ scRel (.ptr lₜ tₜ) scₛ -∗ (⌜scₛ = Scalar.ptr lₜ tₜ⌝ ∗ tₜ $$ᵏ .pub) ∨ ⌜scₛ = Scalar.poison⌝ := by
  iintro H
  cases scₛ <;> unfold scRel <;> try (iexfalso; iexact H)
  · iright
    exact pure_intro rfl
  ileft
  icases H with ⟨%he, %ht, H⟩
  subst_vars
  iframe H
  exact pure_intro rfl

@[rocq_alias simuliris.tree_borrows.logical_state.sc_rel_fnptr_target]
theorem scRel_fnPtr_target (scₛ : Scalar) (fn : FName) :
    ⊢ scRel (.fnPtr fn) scₛ -∗ ⌜scₛ = Scalar.fnPtr fn⌝ ∨ ⌜scₛ = Scalar.poison⌝ := by
  cases scₛ <;> unfold scRel <;> try (iintro H; iexfalso; iexact H)
  · iintro -
    iright
    exact pure_intro rfl
  iintro %he
  ileft
  exact pure_intro (congrArg Scalar.fnPtr he.symm)

@[rocq_alias simuliris.tree_borrows.logical_state.sc_rel_int_target]
theorem scRel_int_target (scₛ : Scalar) (z : Int) :
    ⊢ scRel (.int z) scₛ -∗ ⌜scₛ = Scalar.int z⌝ ∨ ⌜scₛ = Scalar.poison⌝ := by
  cases scₛ <;> unfold scRel <;> try (iintro H; iexfalso; iexact H)
  · iintro -
    iright
    exact pure_intro rfl
  iintro %he
  ileft
  exact pure_intro (congrArg Scalar.int he.symm)

@[rocq_alias simuliris.tree_borrows.logical_state.sc_rel_cid_target]
theorem scRel_cid_target (scₛ : Scalar) (c : CallId) :
    ⊢ scRel (.callId c) scₛ -∗ (⌜scₛ = Scalar.callId c⌝ ∗ pubCid c) ∨ ⌜scₛ = Scalar.poison⌝ := by
  cases scₛ <;> unfold scRel <;> try (iintro H; iexfalso; iexact H)
  · iintro -
    iright
    exact pure_intro rfl
  iintro ⟨%he, H⟩
  subst_vars
  ileft
  iframe H
  exact pure_intro rfl

@[rocq_alias simuliris.tree_borrows.logical_state.rrel_place_source]
theorem rrel_place_source (rₜ : Result) (lₛ : Loc) (tₛ : Tag) (T : Nat) :
    ⊢ rrel rₜ (.place lₛ tₛ T) -∗ ⌜rₜ = Result.place lₛ tₛ T⌝ ∗ tₛ $$ᵏ .pub := by
  iintro #H
  cases rₜ <;> unfold rrel <;> try (iexfalso; iexact H)
  ihave Hsc := and_elim_l $$ H
  ihave %ht := and_elim_r $$ H
  icases scRel_ptr_source $$ Hsc with ⟨%he, Htag⟩
  cases he
  subst_vars
  iframe Htag
  exact pure_intro rfl

@[rocq_alias simuliris.tree_borrows.logical_state.rrel_value_source]
theorem rrel_value_source (rₜ : Result) (vₛ : Value) :
    ⊢ rrel rₜ (.val vₛ) -∗ ∃ vₜ, ⌜rₜ = Result.val vₜ⌝ ∗ valueRel vₜ vₛ := by
  cases rₜ with
  | place => unfold rrel; iintro H; iexfalso; iexact H
  | val vₜ =>
    unfold rrel
    iintro H
    iexists vₜ
    iframe H
    exact pure_intro rfl

@[rocq_alias simuliris.tree_borrows.logical_state.value_rel_length]
theorem valueRel_length (vₜ vₛ : Value) :
    ⊢ valueRel vₜ vₛ -∗ ⌜vₜ.length = vₛ.length⌝ := by
  unfold valueRel
  iapply bigSepL2_length

@[rocq_alias simuliris.tree_borrows.logical_state.value_rel_empty]
theorem valueRel_empty : ⊢ valueRel [] [] := by
  unfold valueRel
  iapply bigSepL2_nil.mpr
  itrivial

@[rocq_alias simuliris.tree_borrows.logical_state.value_rel_singleton_source]
theorem valueRel_singleton_source (vₜ : Value) (scₛ : Scalar) :
    ⊢ valueRel vₜ [scₛ] -∗ ∃ scₜ, ⌜vₜ = [scₜ]⌝ ∗ scRel scₜ scₛ := by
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

@[rocq_alias simuliris.tree_borrows.logical_state.rrel_singleton_source]
theorem rrel_singleton_source (rₜ : Result) (scₛ : Scalar) :
    ⊢ rrel rₜ (.val [scₛ]) -∗ ∃ scₜ, ⌜rₜ = Result.val [scₜ]⌝ ∗ scRel scₜ scₛ := by
  iintro H
  icases rrel_value_source $$ H with ⟨%vₜ, %hr, Hv⟩
  icases valueRel_singleton_source $$ Hv with ⟨%scₜ, %hv, Hsc⟩
  subst_vars
  iexists scₜ
  iframe Hsc
  exact pure_intro rfl

@[rocq_alias simuliris.tree_borrows.logical_state.value_rel_lookup]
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

@[rocq_alias simuliris.tree_borrows.logical_state.value_rel_lookup_total]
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

@[rocq_alias simuliris.tree_borrows.logical_state.rrel_value_rel]
theorem rrel_valueRel (v₁ v₂ : Value) : rrel (.val v₁) (.val v₂) ⊣⊢ valueRel v₁ v₂ := .rfl

@[rocq_alias simuliris.tree_borrows.logical_state.rrel_sc_rel]
theorem rrel_scRel (l₁ : Loc) (tg₁ : Tag) (T₁ : Nat) (l₂ : Loc) (tg₂ : Tag) (T₂ : Nat) :
    rrel (.place l₁ tg₁ T₁) (.place l₂ tg₂ T₂) ⊣⊢
      scRel (.ptr l₁ tg₁) (.ptr l₂ tg₂) ∧ ⌜T₁ = T₂⌝ := .rfl

@[rocq_alias simuliris.tree_borrows.logical_state.value_rel_singleton]
theorem valueRel_singleton (sc₁ sc₂ : Scalar) :
    valueRel [sc₁] [sc₂] ⊣⊢ scRel sc₁ sc₂ := by
  unfold valueRel
  exact bigSepL2_singleton

@[rocq_alias simuliris.tree_borrows.logical_state.solve_value_rel]
private meta def solveValueRel : Lean.Elab.Tactic.TacticM Unit := do
  Lean.Elab.Tactic.evalTactic (← `(tactic| (
    rw [(valueRel_singleton ..).to_eq]
    first | exact pure_intro rfl | exact true_intro)))

local elab "solve_value_rel" : tactic => solveValueRel

@[rocq_alias simuliris.tree_borrows.logical_state.value_rel_poison]
theorem valueRel_poison : ⊢ valueRel [.poison] [.poison] := by solve_value_rel

@[rocq_alias simuliris.tree_borrows.logical_state.value_rel_int]
theorem valueRel_int (z : Int) : ⊢ valueRel [.int z] [.int z] := by solve_value_rel

@[rocq_alias simuliris.tree_borrows.logical_state.value_rel_fnptr]
theorem valueRel_fnPtr (fn : FName) : ⊢ valueRel [.fnPtr fn] [.fnPtr fn] := by solve_value_rel

@[rocq_alias simuliris.tree_borrows.logical_state.value_rel_callid]
theorem valueRel_callId (c : CallId) : pubCid c ⊢ valueRel [.callId c] [.callId c] := by
  rw [(valueRel_singleton ..).to_eq]
  iintro H
  rw [scRel]
  iframe H
  exact pure_intro rfl

@[rocq_alias simuliris.tree_borrows.logical_state.sc_rel_ptr]
theorem scRel_ptr (l : Loc) (tg : Tag) : tg $$ᵏ .pub ⊢ scRel (.ptr l tg) (.ptr l tg) := by
  rw [scRel]
  iintro H
  isplit
  · exact pure_intro rfl
  iframe H
  exact pure_intro rfl

@[rocq_alias simuliris.tree_borrows.logical_state.value_rel_ptr]
theorem valueRel_ptr (l : Loc) (tg : Tag) :
    tg $$ᵏ .pub ⊢ valueRel [.ptr l tg] [.ptr l tg] := by
  rw [(valueRel_singleton ..).to_eq]
  exact scRel_ptr l tg

@[rocq_alias simuliris.tree_borrows.logical_state.rrel_place]
theorem rrel_place (l : Loc) (tg : Tag) (T : Nat) :
    tg $$ᵏ .pub ⊢
      rrel (.place l tg T) (.place l tg T) := by
  rw [(rrel_scRel ..).to_eq]
  exact and_intro (scRel_ptr l tg) (pure_intro rfl)

@[rocq_alias simuliris.tree_borrows.logical_state.value_rel_app]
theorem valueRel_app (vₜ₁ vₛ₁ vₜ₂ vₛ₂ : Value) :
    ⊢ valueRel vₜ₁ vₛ₁ -∗ valueRel vₜ₂ vₛ₂ -∗ valueRel (vₜ₁ ++ vₜ₂) (vₛ₁ ++ vₛ₂) := by
  iintro Hv₁ Hv₂
  ihave %hlen := valueRel_length $$ Hv₁
  unfold valueRel
  iapply bigSepL2_app_wand $$ Hv₁ Hv₂

@[rocq_alias simuliris.tree_borrows.logical_state.will_read_in_simulation]
def willReadInSimulation (vsrc vtgt : Value) (_lrd : Loc) (_t : Tag) : IProp GF :=
  valueRel vtgt vsrc

end ValRel

@[rocq_alias simuliris.tree_borrows.logical_state.sborGS]
class SBorGS (GF : BundledGFunctors) where
  sborG_genProgG : GenSimProgGS Ident Func Func GF
  sborG_stateG : BorStateGS GF

attribute [rocq_alias simuliris.tree_borrows.logical_state.SBorGS] SBorGS.mk
attribute [rocq_alias simuliris.tree_borrows.logical_state.sborG_gen_progG] SBorGS.sborG_genProgG
attribute [rocq_alias simuliris.tree_borrows.logical_state.sborG_stateG] SBorGS.sborG_stateG
attribute [reducible, instance 1100] SBorGS.sborG_genProgG SBorGS.sborG_stateG
export SBorGS (sborG_genProgG sborG_stateG)

@[rocq_alias simuliris.tree_borrows.logical_state.«sborΣ»]
def sborSig := borStateSig ++ genProgSig Ident Func

@[rocq_alias simuliris.tree_borrows.logical_state.sborGpreS]
class SBorGpreS (GF : BundledGFunctors) where
  sborPreStateG : BorStateGpreS GF
  sborPreProgG : GenProgGpreS GF Ident Func

attribute [rocq_alias simuliris.tree_borrows.logical_state.SBorGpreS] SBorGpreS.mk
attribute [rocq_alias simuliris.tree_borrows.logical_state.sbor_pre_stateG] SBorGpreS.sborPreStateG
attribute [rocq_alias simuliris.tree_borrows.logical_state.sbor_pre_progG] SBorGpreS.sborPreProgG
attribute [reducible, instance 1000] SBorGpreS.sborPreStateG SBorGpreS.sborPreProgG

@[instance, rocq_alias simuliris.tree_borrows.logical_state.«subG_sborΣ»]
opaque subG_sborSig (GF : BundledGFunctors) [h : SubG sborSig GF] : SBorGpreS GF := {
  sborPreStateG := @subG_borStateSig _ h.left
  sborPreProgG := @subG_genProgSig GF Ident Func _ _ _ _ _ h.right
}

@[rocq_alias simuliris.tree_borrows.logical_state.sborGS_simulirisGS]
instance sborGS_simulirisGS [gs : SBorGS GF] : SimulirisGS (IProp GF) borLang where
  stateInterp Pₜ σₜ Pₛ σₛ _ := iprop(
    hasProg (hG := gs.sborG_genProgG.genProgInGTarget) Pₜ ∗
    hasProg (hG := gs.sborG_genProgG.genProgInGSource) Pₛ ∗
    borInterp scRel σₜ σₛ)
  extRel := fun _ => rrel
  stateInterp_pure_prim_step _ _ _ _ _ _ _ _ _ _ := by
    iintro H
    iexact H

@[rocq_alias simuliris.tree_borrows.logical_state.log_rel]
abbrev logRel [SBorGS GF] :=
  genLogRel (Λ := borLang) (PROP := IProp GF) rrel (fun _ => iprop(True))

scoped notation:65 f:66 " @ₜ " fn:66 =>
  hasFun (hG := sborG_genProgG.genProgInGTarget) f fn
scoped notation:65 f:66 " @ₛ " fn:66 =>
  hasFun (hG := sborG_genProgG.genProgInGSource) f fn

@[rocq_alias simuliris.tree_borrows.logical_state.hasfun_target_agree]
theorem hasfun_target_agree [gs : SBorGS GF] (f : FName) (Kₜ₁ Kₜ₂ : Func) :
    ⊢ f @ₜ Kₜ₁ -∗ f @ₜ Kₜ₂ -∗ ⌜Kₜ₁ = Kₜ₂⌝ :=
  hasFun_agree (hG := gs.sborG_genProgG.genProgInGTarget) f Kₜ₁ Kₜ₂

@[rocq_alias simuliris.tree_borrows.logical_state.hasfun_source_agree]
theorem hasfun_source_agree [gs : SBorGS GF] (f : FName) (Kₛ₁ Kₛ₂ : Func) :
    ⊢ f @ₛ Kₛ₁ -∗ f @ₛ Kₛ₂ -∗ ⌜Kₛ₁ = Kₛ₂⌝ :=
  hasFun_agree (hG := gs.sborG_genProgG.genProgInGSource) f Kₛ₁ Kₛ₂

@[rocq_alias simuliris.tree_borrows.logical_state.sbor_init]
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
  imod ghost_map_alloc (∅ : GMap (Tag × Loc) Unit) with ⟨%γtainted, Htainted, -⟩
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
    unfold borInterpInner borAuth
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
      isplit
      · exact pure_intro rfl
      isplit
      · exact pure_intro (trees_equal_empty _ _)
      iterate 3 (isplit; · exact pure_intro rfl)
      iintro %l %h
      simp [initState] at h
    isplit
    · ipureintro
      constructor
      · intro c M' h
        simp at h
      · intro c₁ M₁ c₂ M₂ t h
        simp at h
    isplit
    · ipureintro
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro t tk h
        simp at h
      · intro t l h
        simp at h
      · intro t l h
        simp at h
      · intro t b b' h
        simp at h
      · intro t b b' h
        simp at h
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

end Simuliris.TreeBorrows
