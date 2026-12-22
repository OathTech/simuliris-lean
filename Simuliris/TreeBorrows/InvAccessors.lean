/-
Copyright (c) Iris developers and Simuliris developers
Released under the BSD 3-Clause license as described in LICENSE.
Port of simuliris/theories/tree_borrows/inv_accessors.v at 669e5f6.
-/
module

public import Simuliris.BaseLogic.GenSimProg
public import Simuliris.Simulation.Slsls
public import Simuliris.TreeBorrows.Defs
public import Simuliris.TreeBorrows.LogicalState

import Simuliris.Simulation.Lifting
import Simuliris.TreeBorrows.TkmapView
import Simuliris.TreeBorrows.StepsProgress
import Simuliris.TreeBorrows.StepsInv
import Simuliris.TreeBorrows.TreesEqual.TreesEqualBase
import Simuliris.TreeBorrows.TreesEqual.RandomLemmas

/-! Reading local and protected heaplets through the borrow interpretation. -/

@[expose] public section

namespace Simuliris.TreeBorrows

open BorLang GMap Stdpp Iris Iris.BI Iris.Std BigSepM BigSepL BigSepL2

local stepindex Nat
local bi (IProp GF)

variable {GF : BundledGFunctors}

section Lemmas
local notation "bor_interp" => borInterp scRel
local notation "bor_interp_inner" => borInterpInner scRel

@[rocq_alias simuliris.tree_borrows.inv_accessors.init_mem_dom_L]
theorem initMem_dom_L (l : Loc) (n : Nat) (h : Mem) :
    dom (initMem l n h) = dom h ∪ dom (initMem l n ∅) := by
  apply LawfulSet.ext
  intro l'
  rw [initMem_dom]

@[rocq_alias simuliris.tree_borrows.inv_accessors.fresh_block_det]
theorem freshBlock_det (σₛ σₜ : State) (hd : dom σₛ.shp = dom σₜ.shp) :
    freshBlock σₛ.shp = freshBlock σₜ.shp := by
  unfold freshBlock
  rw [hd]

@[rocq_alias simuliris.tree_borrows.inv_accessors.free_mem_dom]
theorem InvAccessors.freeMem_dom (σₜ σₛ : State) (l : Loc) (n : Nat) (hd : dom σₜ.shp = dom σₛ.shp) :
    dom (freeMem l n σₜ.shp) = dom (freeMem l n σₛ.shp) := by
  induction n generalizing l with
  | zero => exact hd
  | succ n ih => rw [freeMem, freeMem, dom_erase, dom_erase, ih]

@[rocq_alias simuliris.tree_borrows.inv_accessors.extend_trees_preserve]
theorem extend_trees_preserve (off : Int) (sz : Nat) (σ : State) :
    let blk := freshBlock σ.shp
    let _nt := σ.snp
    let α' := extendTrees σ.snp blk off sz σ.strs
    StateWf σ → ∀ (bb : Block) tree, σ.strs[bb]? = some tree → α'[bb]? = some tree := by
  intro blk nt α' hw b tree hl
  unfold α' extendTrees
  rw [lookup_insert_ne _]
  · exact hl
  · intro he
    have hm : b ∈ dom σ.strs := mem_dom.mpr (Option.isSome_iff_exists.mpr ⟨_, hl⟩)
    rw [hw.dom, he] at hm
    obtain ⟨⟨b', z⟩, hb, hz⟩ := (FiniteSet.mem_map _ _ _).mp hm
    change b' = blk at hb
    subst b'
    exact is_fresh_block _ z hz

@[rocq_alias simuliris.tree_borrows.inv_accessors.extend_trees_find_item]
theorem extend_trees_find_item (σ : State) (t : Tag) (it : Item) (off : Int) (sz : Nat) (loc : Loc) :
    let blk := freshBlock σ.shp
    let _l : Loc := (blk, 0)
    let _nt := σ.snp
    let α' := extendTrees σ.snp blk off sz σ.strs
    StateWf σ → TreesLookup σ.strs loc.1 t it → TreesLookup α' loc.1 t it := by
  intro blk l nt α' hw h
  obtain ⟨tr, hl, ht⟩ := h
  exact ⟨tr, extend_trees_preserve _ _ _ hw _ _ hl, ht⟩

@[rocq_alias simuliris.tree_borrows.inv_accessors.exists_node_init_tree]
theorem exists_node_init_tree (tg : Tag) (off : Int) (sz : Nat) (P : Item → Prop) :
    ExistsNode P (initTree tg off sz) ↔ P ⟨tg, none, .disabled, initPerms .active off sz⟩ := by
  simp [initTree, ExistsNode, foldNodes, foldSubtrees, root, initialItem]

@[rocq_alias simuliris.tree_borrows.inv_accessors.every_node_init_tree]
theorem every_node_init_tree (tg : Tag) (off : Int) (sz : Nat) (P : Item → Prop) :
    EveryNode P (initTree tg off sz) ↔ P ⟨tg, none, .disabled, initPerms .active off sz⟩ := by
  simp [initTree, EveryNode, foldNodes, foldSubtrees, root, initialItem]

@[rocq_alias simuliris.tree_borrows.inv_accessors.tree_lookup_init_tree]
theorem tree_lookup_init_tree (t : Tag) (off : Int) (sz : Nat) :
    TreeLookup (initTree t off sz) t (initialItem t off sz) := by
  constructor
  · exact (exists_node_init_tree _ _ _ _).mpr rfl
  · exact (every_node_init_tree _ _ _ _).mpr fun _ => rfl

@[rocq_alias simuliris.tree_borrows.inv_accessors.extend_trees_find_item_rev]
theorem extend_trees_find_item_rev (σ : State) (t : Tag) (it : Item) (off : Int)
    (sz : Nat) (loc : Loc) :
    let blk := freshBlock σ.shp
    let _l : Loc := (blk, 0)
    let nt := σ.snp
    let α' := extendTrees σ.snp blk off sz σ.strs
    StateWf σ → TreesLookup α' loc.1 t it →
      TreesLookup σ.strs loc.1 t it ∨ (it = ⟨nt, none, .disabled, initPerms .active off sz⟩ ∧
        loc.1 = blk) := by
  intro blk l nt α' _hw h
  obtain ⟨tr, hl, he, hd⟩ := h
  unfold α' extendTrees at hl
  rcases lookup_insert_some.mp hl with ⟨hb, rfl⟩ | ⟨_, hl⟩
  · right
    refine ⟨?_, hb⟩
    unfold initTree at he hd
    rw [TreeContains_branch] at he
    rw [TreeItemDetermined_branch] at hd
    rcases he with ht | ht | ht
    · exact (hd.1 ht).symm
    · exact False.elim ht
    · exact False.elim ht
  · exact .inl ⟨tr, hl, he, hd⟩

@[rocq_alias simuliris.tree_borrows.inv_accessors.init_mem_preserve]
theorem initMem_preserve (σ : State) (n : Nat) :
    let blk := freshBlock σ.shp
    let l : Loc := (blk, 0)
    let _nt := σ.snp
    let h' := initMem l n σ.shp
    ∀ (l' : Loc) sc, σ.shp[l']? = some sc → h'[l']? = some sc := by
  intro blk l nt h' l' sc hs
  unfold h'
  rw [(initMem_lookup _ _ _).2 l']
  · exact hs
  · intro i _ he
    subst l'
    exact is_fresh_block σ.shp (0 + i) (mem_dom.mpr (Option.isSome_iff_exists.mpr ⟨_, hs⟩))

@[rocq_alias simuliris.tree_borrows.inv_accessors.loc_controlled_alloc_update]
theorem loc_controlled_alloc_update (σ : State) (l' : Loc) (off : Int) (sz n : Nat)
    (t : Tag) (tk : TagKind) (sc : Scalar) :
    let blk := freshBlock σ.shp
    let l : Loc := (blk, 0)
    let nt := σ.snp
    let h' := initMem l n σ.shp
    let α' := extendTrees σ.snp blk off sz σ.strs
    let σ' : State := ⟨h', α', σ.scs, σ.snp.succ, σ.snc⟩
    t ≠ nt → StateWf σ → LocControlled l' t tk sc σ → LocControlled l' t tk sc σ' := by
  intro blk l nt h' α' σ' hn hw hc hp
  have hp' : BorStatePre l' t tk σ := by
    cases tk with
    | local_ => trivial
    | pub | unq =>
      obtain ⟨it, hl, hi⟩ := hp
      refine ⟨it, ?_, hi⟩
      rcases extend_trees_find_item_rev σ t it off sz l' hw hl with h | ⟨he, _⟩
      · exact h
      · have ht := trees_lookup_correct_tag hl
        rw [he] at ht
        exact False.elim (hn ht.symm)
  obtain ⟨⟨it, tr, hl, ht, hi, ho⟩, hm⟩ := hc hp'
  exact ⟨⟨it, tr, hl, extend_trees_preserve _ _ _ hw _ _ ht, hi, ho⟩, initMem_preserve _ _ _ _ hm⟩

variable [BorStateGS GF]

@[rocq_alias simuliris.tree_borrows.inv_accessors.bor_interp_local_shapes_tree_target]
theorem bor_interp_local_shapes_tree_target (σₜ σₛ : State)
    (Mcall : CallMap) (Mtag : TagMap) (Mₜ Mₛ : TaggedHeap) (t : Tag) (l : Loc) (scs : Value) :
    ⊢ bor_interp_inner σₜ σₛ Mcall Mtag Mₜ Mₛ -∗ l ↦t∗[.local_]{t} scs -∗ t $$ᵏ .local_ -∗
      ⌜∃ it, σₜ.strs[l.1]? = some (.branch it .empty .empty) ∧
        RootInvariant l.1 it σₜ.shp ∧ t = it.itag⌝ := by
  unfold borInterpInner borAuth
  iintro ⟨⟨Hc, HtagAuth, HtAuth, HsAuth⟩, Htainted, Hpub, #Hrel, %hc, %ht, %hws, %hwt⟩
  iintro Hp Htag
  ihave %hTag := tkmap_lookup $$ HtagAuth Htag
  obtain ⟨_, _, hlocal, htgt, hsrc, _⟩ := ht.1 _ _ hTag
  dsimp only [arrayTagTarget, arrayTag]
  ihave %hl := ghost_map_lookup $$ HtAuth Hp
  change Mₜ[(t, l.1)]? = some (listToHeaplet scs l.2) at hl
  ipureintro
  have hn := (hlocal rfl).1 _ _ hl
  rw [ne_eq, list_to_heaplet_empty_length] at hn
  specialize htgt l
  dsimp only [heapletLookup] at htgt
  rw [hl, Option.bind_some] at htgt
  have hnth := list_to_heaplet_nth scs l.2 0
  rw [Int.natCast_zero, Int.add_zero] at hnth
  rw [hnth] at htgt
  have hx := List.getElem?_eq_getElem (show 0 < scs.length by omega)
  obtain ⟨⟨it, tr, _, htr, _, _, _, hothers⟩, _⟩ := htgt _ hx True.intro
  have hroot := hwt.rootsActive _ _ htr
  cases tr with
  | empty => exact False.elim hroot
  | branch r s c =>
    obtain ⟨hr, rfl⟩ := hroot
    have hu := hwt.treeUnq.1 _ _ htr
    have hu₁ := wf_tree_tree_unique hu r.itag (.inl rfl)
    obtain ⟨i₁, hi₁⟩ := unique_implies_lookup hu₁
    have he₁ := hothers i₁ _ hi₁
    refine ⟨r, ?_, hr, he₁⟩
    rw [htr]
    cases c with
    | empty => rfl
    | branch a s c =>
      have hu₂ := wf_tree_tree_unique hu a.itag (.inr (.inr (.inl rfl)))
      obtain ⟨i₂, hi₂⟩ := unique_implies_lookup hu₂
      have he₂ := hothers i₂ _ hi₂
      have he := he₁.symm.trans he₂
      simp only [TreeUnique, treeCountTg_branch, treeCountTg_empty, hasTag, IsTag, he,
        decide_true, ite_true] at hu₂
      omega

@[rocq_alias simuliris.tree_borrows.inv_accessors.bor_interp_local_shapes_tree_source]
theorem bor_interp_local_shapes_tree_source (σₜ σₛ : State)
    (Mcall : CallMap) (Mtag : TagMap) (Mₜ Mₛ : TaggedHeap) (t : Tag) (l : Loc) (scs : Value) :
    ⊢ bor_interp_inner σₜ σₛ Mcall Mtag Mₜ Mₛ -∗ l ↦s∗[.local_]{t} scs -∗ t $$ᵏ .local_ -∗
      ⌜∃ it, σₛ.strs[l.1]? = some (.branch it .empty .empty) ∧
        RootInvariant l.1 it σₛ.shp ∧ t = it.itag⌝ := by
  unfold borInterpInner borAuth
  iintro ⟨⟨Hc, HtagAuth, HtAuth, HsAuth⟩, Htainted, Hpub, #Hrel, %hc, %ht, %hws, %hwt⟩
  iintro Hp Htag
  ihave %hTag := tkmap_lookup $$ HtagAuth Htag
  obtain ⟨_, _, hlocal, htgt, hsrc, _⟩ := ht.1 _ _ hTag
  dsimp only [arrayTagSource, arrayTag]
  ihave %hl := ghost_map_lookup $$ HsAuth Hp
  change Mₛ[(t, l.1)]? = some (listToHeaplet scs l.2) at hl
  ipureintro
  have hn := (hlocal rfl).2 _ _ hl
  rw [ne_eq, list_to_heaplet_empty_length] at hn
  specialize hsrc l
  dsimp only [heapletLookup] at hsrc
  rw [hl, Option.bind_some] at hsrc
  have hnth := list_to_heaplet_nth scs l.2 0
  rw [Int.natCast_zero, Int.add_zero] at hnth
  rw [hnth] at hsrc
  have hx := List.getElem?_eq_getElem (show 0 < scs.length by omega)
  obtain ⟨⟨it, tr, _, htr, _, _, _, hothers⟩, _⟩ := hsrc _ hx True.intro
  have hroot := hws.rootsActive _ _ htr
  cases tr with
  | empty => exact False.elim hroot
  | branch r s c =>
    obtain ⟨hr, rfl⟩ := hroot
    have hu := hws.treeUnq.1 _ _ htr
    have hu₁ := wf_tree_tree_unique hu r.itag (.inl rfl)
    obtain ⟨i₁, hi₁⟩ := unique_implies_lookup hu₁
    have he₁ := hothers i₁ _ hi₁
    refine ⟨r, ?_, hr, he₁⟩
    rw [htr]
    cases c with
    | empty => rfl
    | branch a s c =>
      have hu₂ := wf_tree_tree_unique hu a.itag (.inr (.inr (.inl rfl)))
      obtain ⟨i₂, hi₂⟩ := unique_implies_lookup hu₂
      have he₂ := hothers i₂ _ hi₂
      have he := he₁.symm.trans he₂
      simp only [TreeUnique, treeCountTg_branch, treeCountTg_empty, hasTag, IsTag, he,
        decide_true, ite_true] at hu₂
      omega

@[rocq_alias simuliris.tree_borrows.inv_accessors.bor_interp_readN_target_local]
theorem bor_interp_readN_target_local (σₜ σₛ : State)
    (Mcall : CallMap) (Mtag : TagMap) (Mₜ Mₛ : TaggedHeap) (t : Tag) (l : Loc) (scs : Value) :
    ⊢ bor_interp_inner σₜ σₛ Mcall Mtag Mₜ Mₛ -∗ l ↦t∗[.local_]{t} scs -∗ t $$ᵏ .local_ -∗
      ⌜∀ i : Nat, i < scs.length → σₜ.shp[l +ₗ i]? = scs[i]?⌝ ∗
      ⌜∃ it, σₜ.strs[l.1]? = some (.branch it .empty .empty) ∧
        RootInvariant l.1 it σₜ.shp ∧ t = it.itag⌝ := by
  unfold borInterpInner borAuth
  iintro ⟨⟨Hc, HtagAuth, HtAuth, HsAuth⟩, Htainted, Hpub, #Hrel, %hc, %ht, %hws, %hwt⟩
  iintro Hp Htag
  ihave %hTag := tkmap_lookup $$ HtagAuth Htag
  obtain ⟨_, _, hlocal, htgt, hsrc, _⟩ := ht.1 _ _ hTag
  dsimp only [arrayTagTarget, arrayTag]
  ihave %hl := ghost_map_lookup $$ HtAuth Hp
  change Mₜ[(t, l.1)]? = some (listToHeaplet scs l.2) at hl
  ihave %hshape := bor_interp_local_shapes_tree_target σₜ σₛ Mcall Mtag Mₜ Mₛ t l scs $$
    [Hc HtagAuth HtAuth HsAuth Htainted Hpub] [Hp] Htag
  · unfold borInterpInner borAuth
    iframe Hc HtagAuth HtAuth HsAuth Htainted Hpub Hrel %hc %ht %hws %hwt
  · unfold arrayTagTarget arrayTag
    iexact Hp
  isplit
  · ipureintro
    intro i hi
    have hsc := List.getElem?_eq_getElem hi
    rw [hsc]
    apply (htgt (l +ₗ i) _ ?_ True.intro).2
    dsimp only [heapletLookup, shiftLoc]
    rw [hl, Option.bind_some, list_to_heaplet_nth, hsc]
  · exact pure_intro hshape

@[rocq_alias simuliris.tree_borrows.inv_accessors.bor_interp_readN_source_local]
theorem bor_interp_readN_source_local (σₜ σₛ : State)
    (Mcall : CallMap) (Mtag : TagMap) (Mₜ Mₛ : TaggedHeap) (t : Tag) (l : Loc) (scs : Value) :
    ⊢ bor_interp_inner σₜ σₛ Mcall Mtag Mₜ Mₛ -∗ l ↦s∗[.local_]{t} scs -∗ t $$ᵏ .local_ -∗
      ⌜∀ i : Nat, i < scs.length → σₛ.shp[l +ₗ i]? = scs[i]?⌝ ∗
      ⌜∃ it, σₛ.strs[l.1]? = some (.branch it .empty .empty) ∧
        RootInvariant l.1 it σₛ.shp ∧ t = it.itag⌝ := by
  unfold borInterpInner borAuth
  iintro ⟨⟨Hc, HtagAuth, HtAuth, HsAuth⟩, Htainted, Hpub, #Hrel, %hc, %ht, %hws, %hwt⟩
  iintro Hp Htag
  ihave %hTag := tkmap_lookup $$ HtagAuth Htag
  obtain ⟨_, _, hlocal, htgt, hsrc, _⟩ := ht.1 _ _ hTag
  dsimp only [arrayTagSource, arrayTag]
  ihave %hl := ghost_map_lookup $$ HsAuth Hp
  change Mₛ[(t, l.1)]? = some (listToHeaplet scs l.2) at hl
  ihave %hshape := bor_interp_local_shapes_tree_source σₜ σₛ Mcall Mtag Mₜ Mₛ t l scs $$
    [Hc HtagAuth HtAuth HsAuth Htainted Hpub] [Hp] Htag
  · unfold borInterpInner borAuth
    iframe Hc HtagAuth HtAuth HsAuth Htainted Hpub Hrel %hc %ht %hws %hwt
  · unfold arrayTagSource arrayTag
    iexact Hp
  isplit
  · ipureintro
    intro i hi
    have hsc := List.getElem?_eq_getElem hi
    rw [hsc]
    apply (hsrc (l +ₗ i) _ ?_ True.intro).2
    dsimp only [heapletLookup, shiftLoc]
    rw [hl, Option.bind_some, list_to_heaplet_nth, hsc]
  · exact pure_intro hshape

@[rocq_alias simuliris.tree_borrows.inv_accessors.protected_tags_bor_state_pre]
theorem protected_tags_bor_state_pre (P : Tag → Loc → Prop) (c : CallId) (σ : State) (l : Loc)
    (tg : Tag) (ae : AccessEnsuring) (tk : TagKind)
    (hp : TagProtectedFor P c σ.strs l tg (.ensuringAccess ae)) : BorStatePre l tg tk σ := by
  obtain ⟨it, hl, _, _, _, _, hn, _⟩ := hp
  cases tk with
  | pub | unq => exact ⟨it, hl, fun _ => hn⟩
  | local_ => trivial

@[rocq_alias simuliris.tree_borrows.inv_accessors.bor_interp_readN_target_protected]
theorem bor_interp_readN_target_protected (σₜ σₛ : State)
    (Mcall : CallMap) (Mtag : TagMap) (Mₜ Mₛ : TaggedHeap) (t : Tag) (lrd lhl : Loc)
    (tk : TagKind) (sz : Nat) (scshl scsrd : Value) (L : GMap Loc LogicalProtector)
    (M : CallSet) (c : CallId)
    (hrr : readRange lrd.2 sz (listToHeaplet scshl lhl.2) = some scsrd)
    (hb : lhl.1 = lrd.1)
    (hl : ∀ off, Range'Contains (lrd.2, sz) off →
      ∃ ae, L[(lrd.1, off)]? = some (.ensuringAccess ae))
    (hm : M[t]? = some L) (hn : scsrd.length ≠ 0) :
    ⊢ bor_interp_inner σₜ σₛ Mcall Mtag Mₜ Mₛ -∗ c @@ M -∗
      lhl ↦t∗[tk]{t} scshl -∗ t $$ᵏ tk -∗
      ∃ it tr, ⌜σₜ.strs[lrd.1]? = some tr ∧ TreeLookup tr t it ∧
        ProtectorIsActive it.iprot σₜ.scs ∧ ∀ i : Nat, i < scsrd.length →
          BorStateOwnOn (lrd +ₗ i) t tk σₜ it tr ∧ σₜ.shp[lrd +ₗ i]? = scsrd[i]?⌝ := by
  unfold borInterpInner borAuth
  iintro ⟨⟨Hc, HtagAuth, HtAuth, HsAuth⟩, Htainted, Hpub, #Hrel, %hc, %ht, %hws, %hwt⟩
  iintro Hprot Hp Htag
  ihave %hTag := tkmap_lookup $$ HtagAuth Htag
  dsimp only [arrayTagTarget, arrayTag, callSetToken, callSetIs]
  ihave %hh := ghost_map_lookup $$ HtAuth Hp
  ihave %hc' := ghost_map_lookup $$ Hc Hprot
  change Mₜ[(t, lhl.1)]? = some (listToHeaplet scshl lhl.2) at hh
  obtain ⟨_, _, _, htgt, hsrc, _⟩ := ht.1 _ _ hTag
  obtain ⟨hac, hc⟩ := hc.1 _ _ hc'
  obtain ⟨hv, hc⟩ := hc _ _ hm
  have hsz := read_range_length _ _ _ _ _ hrr
  have hnsz : sz ≠ 0 := hsz ▸ hn
  obtain ⟨ae₁, ha₁⟩ := hl lrd.2 (by dsimp [Range'Contains, Loc']; omega)
  obtain ⟨it₁, ⟨tr₁, htr₁, hit₁⟩, hfor, _⟩ := hc _ _ ha₁
  change σₜ.strs[lrd.1]? = some tr₁ at htr₁
  iexists it₁, tr₁
  ipureintro
  refine ⟨htr₁, hit₁, ⟨c, hfor, hac⟩, ?_⟩
  intro i hi
  have hsc := List.getElem?_eq_getElem hi
  have hschl := read_range_lookup_nth _ _ _ _ _ hrr i _ hsc
  have bounds := list_to_heaplet_lookup_Some _ _ _ _ hschl
  obtain ⟨ird, _⟩ : ∃ ird : Nat, lhl.2 + ird = lrd.2 + i :=
    ⟨(lrd.2 + i - lhl.2).toNat, by unfold Loc' at *; omega⟩
  have hh' : heapletLookup Mₜ (t, lrd +ₗ i) = some scsrd[i] := by
    dsimp only [heapletLookup, shiftLoc]
    rw [← hb, hh, Option.bind_some]
    exact hschl
  obtain ⟨ae, ha⟩ := hl (lrd.2 + i) (by dsimp [Range'Contains, Loc']; omega)
  have hp := hc _ _ ha
  obtain ⟨ho, hmem⟩ := htgt _ _ hh' (protected_tags_bor_state_pre _ _ _ _ _ _ _ hp)
  obtain ⟨it, ⟨tr, htr, hit⟩, _⟩ := hp
  have ht₁ : tr = tr₁ := Option.some.inj (htr.symm.trans htr₁)
  subst tr
  have hi₁ := RandomLemmas.tree_lookup_unique _ _ _ _ hit hit₁
  subst it
  obtain ⟨it', tr', hit', htr', hown⟩ := ho
  have htrEq : tr' = tr₁ := Option.some.inj (htr'.symm.trans htr₁)
  subst tr'
  have hitEq := RandomLemmas.tree_lookup_unique _ _ _ _ hit' hit₁
  subst it'
  exact ⟨hown, hmem.trans hsc.symm⟩

@[rocq_alias simuliris.tree_borrows.inv_accessors.wf_trees_parents_not_disabled_self]
theorem wf_trees_parents_not_disabled_self (trs : Trees) (C : CallIdSet) (tg : Tag) (it : Item)
    (blk : Block) (off : Int) (hw : WfTrees trs) (hn : EachTreeProtectedParentsNotDisabled C trs)
    (hl : TreesLookup trs blk tg it) (ha : ProtectorIsActive it.iprot C)
    (hi : (itemLookup it off).initialized = .init) (hd : (itemLookup it off).perm = .disabled) :
    False := by
  obtain ⟨tr, htr, hit⟩ := hl
  have hu := hw.1 _ _ htr
  have ht := tree_lookup_correct_tag hit
  subst tg
  have h := (every_child_ParentChildIn _ _ _ hu (hu _ hit.1)).mp (hn _ _ htr it.itag off)
    it hit.2 _ (hu _ hit.1) (.inl rfl)
  rw [everyNode_eqv_universal] at h
  rcases h it (tree_lookup_to_exists_node _ _ _ hit) rfl hi ha with he | he
  · exact he hd
  · rw [hd] at he
    contradiction

@[rocq_alias simuliris.tree_borrows.inv_accessors.cell_node_perms_eq_up_to_C]
theorem cell_node_perms_eq_up_to_C (C : CallIdSet) (tr₁ tr₂ : Tree Item) (tg : Tag)
    (off : Int) (pr : Option Protector) (d : Direction) (lp₁ lp₂ : LazyPermission)
    (h : PermEqUpToC C tr₁ tr₂ tg off pr d lp₁ lp₂) (hc : lp₁.perm = .cell) :
    lp₂.perm = .cell := by
  obtain ⟨i₁, p₁⟩ := lp₁
  obtain ⟨i₂, p₂⟩ := lp₂
  change p₁ = .cell at hc
  subst p₁
  cases h with
  | refl => rfl
  | pseudoDisabled _ _ h₁ _ =>
    cases h₁ with | cousinActive _ _ _ _ _ _ _ _ _ hne => exact False.elim (hne rfl)
  | disabledParent _ _ _ _ _ _ he => exact he.mp rfl
  | directional _ _ _ hd => cases d <;> unfold DirectionalSimulation at hd <;> cases hd

@[rocq_alias simuliris.tree_borrows.inv_accessors.cell_nodes_trees_equal]
theorem cell_nodes_trees_equal (C : CallIdSet) (d : Direction) (trs₁ trs₂ : Trees) (l : Loc)
    (tg : Tag) (it₁ it₂ : Item) (_hw₁ : WfTrees trs₁) (_hw₂ : WfTrees trs₂)
    (he : TreesEqual C d trs₁ trs₂)
    (hl₁ : TreesLookup trs₁ l.1 tg it₁) (hl₂ : TreesLookup trs₂ l.1 tg it₂)
    (hc : (itemLookup it₁ l.2).perm = .cell) : (itemLookup it₂ l.2).perm = .cell := by
  obtain ⟨tr₁, htr₁, hit₁⟩ := hl₁
  obtain ⟨tr₂, htr₂, hit₂⟩ := hl₂
  have h := he l.1
  rw [htr₁, htr₂] at h
  cases h with
  | some he' =>
    obtain ⟨it₁', it₂', h₁, h₂, hi⟩ := he'.2.2 _ hit₁.1
    have ht₁ := RandomLemmas.tree_lookup_unique _ _ _ _ h₁ hit₁
    have ht₂ := RandomLemmas.tree_lookup_unique _ _ _ _ h₂ hit₂
    subst it₁' it₂'
    obtain ⟨_, hp⟩ := hi l.2
    cases h₁ : itemLookup it₁ l.2
    cases h₂ : itemLookup it₂ l.2
    rw [h₁, h₂] at hp
    rw [h₁] at hc
    exact cell_node_perms_eq_up_to_C _ _ _ _ _ _ _ _ _ hp hc

@[rocq_alias simuliris.tree_borrows.inv_accessors.tag_protected_for_trees_equal]
theorem tag_protected_for_trees_equal (P : Tag → Loc → Prop) (C : CallIdSet) (c : CallId)
    (d : Direction) (trs₁ trs₂ : Trees) (l : Loc) (tg : Tag) (ps : LogicalProtector)
    (_hw₁ : WfTrees trs₁) (hw₂ : WfTrees trs₂) (_hn₁ : EachTreeProtectedParentsNotDisabled C trs₁)
    (hn₂ : EachTreeProtectedParentsNotDisabled C trs₂) (hc : c ∈ C) (he : TreesEqual C d trs₁ trs₂)
    (hp : TagProtectedFor P c trs₁ l tg ps) : TagProtectedFor P c trs₂ l tg ps := by
  cases ps with
  | deallocable =>
    rintro it₂ ⟨tr₂, htr₂, hit₂⟩
    have he' := he l.1
    rw [htr₂] at he'
    generalize htr₁ : trs₁[l.1]? = x at he'
    obtain @⟨tr₁, _, he₁₂⟩ := he'
    obtain ⟨it₁, hit₁, hi⟩ := tree_equal_transfer_lookup_2 C he₁₂ hit₂
    obtain ⟨hfor, hstr, _, hini, _, hnc⟩ := hp it₁ ⟨tr₁, htr₁, hit₁⟩
    obtain ⟨heProt, hePerm⟩ := hi l.2
    have heInit := perm_eq_up_to_C_same_init _ _ _ _ _ _ _ _ _ hePerm
    rw [hini] at heInit
    refine ⟨by rw [← heProt]; exact hfor, by rw [← heProt]; exact hstr, ?_, heInit.symm, ?_, ?_⟩
    · intro h; contradiction
    · intro hd
      exact wf_trees_parents_not_disabled_self _ _ _ _ _ _ hw₂ hn₂ ⟨tr₂, htr₂, hit₂⟩
        ⟨c, by rw [← heProt]; exact hfor, hc⟩ heInit.symm hd
    · intro hcell
      exact hnc (cell_node_perms_eq_up_to_C _ _ _ _ _ _ _ _ _ (perm_eq_up_to_C_sym C hePerm) hcell)
  | ensuringAccess ae =>
    obtain ⟨it₁, ⟨tr₁, htr₁, hit₁⟩, hfor, hstr, hx, hini, _, hnc⟩ := hp
    have he' := he l.1
    rw [htr₁] at he'
    generalize htr₂ : trs₂[l.1]? = y at he'
    obtain @⟨_, tr₂, he₁₂⟩ := he'
    obtain ⟨it₂, hit₂, hi⟩ := tree_equal_transfer_lookup_1 C he₁₂ hit₁
    refine ⟨it₂, ⟨tr₂, htr₂, hit₂⟩, ?_⟩
    obtain ⟨heProt, hePerm⟩ := hi l.2
    have heInit := perm_eq_up_to_C_same_init _ _ _ _ _ _ _ _ _ hePerm
    rw [hini] at heInit
    refine ⟨by rw [← heProt]; exact hfor, by rw [← heProt]; exact hstr, ?_, heInit.symm, ?_, ?_⟩
    · intro ha
      rw [tree_lookup_correct_tag hit₂, ← tree_lookup_correct_tag hit₁]
      exact hx ha
    · intro hd
      exact wf_trees_parents_not_disabled_self _ _ _ _ _ _ hw₂ hn₂ ⟨tr₂, htr₂, hit₂⟩
        ⟨c, by rw [← heProt]; exact hfor, hc⟩ heInit.symm hd
    · intro hcell
      exact hnc (cell_node_perms_eq_up_to_C _ _ _ _ _ _ _ _ _ (perm_eq_up_to_C_sym C hePerm) hcell)

@[rocq_alias simuliris.tree_borrows.inv_accessors.bor_interp_readN_source_protected]
theorem bor_interp_readN_source_protected (σₜ σₛ : State)
    (Mcall : CallMap) (Mtag : TagMap) (Mₜ Mₛ : TaggedHeap) (t : Tag) (lrd lhl : Loc)
    (tk : TagKind) (sz : Nat) (scshl scsrd : Value) (L : GMap Loc LogicalProtector)
    (M : CallSet) (c : CallId)
    (hrr : readRange lrd.2 sz (listToHeaplet scshl lhl.2) = some scsrd)
    (hb : lhl.1 = lrd.1)
    (hl : ∀ off, Range'Contains (lrd.2, sz) off →
      ∃ ae, L[(lrd.1, off)]? = some (.ensuringAccess ae))
    (hm : M[t]? = some L) (hn : scsrd.length ≠ 0) :
    ⊢ bor_interp_inner σₜ σₛ Mcall Mtag Mₜ Mₛ -∗ c @@ M -∗
      lhl ↦s∗[tk]{t} scshl -∗ t $$ᵏ tk -∗
      ∃ it tr, ⌜σₛ.strs[lrd.1]? = some tr ∧ TreeLookup tr t it ∧
        ProtectorIsActive it.iprot σₛ.scs ∧ ∀ i : Nat, i < scsrd.length →
          BorStateOwnOn (lrd +ₗ i) t tk σₛ it tr ∧ σₛ.shp[lrd +ₗ i]? = scsrd[i]?⌝ := by
  unfold borInterpInner borAuth
  iintro ⟨⟨Hc, HtagAuth, HtAuth, HsAuth⟩, Htainted, Hpub, #Hrel, %hc, %ht, %hws, %hwt⟩
  iintro Hprot Hp Htag
  unfold stateRel
  icases Hrel with ⟨%hdom, %he, %hsnp, %hsnc, %hscs, -⟩
  ihave %hTag := tkmap_lookup $$ HtagAuth Htag
  dsimp only [arrayTagSource, arrayTag, callSetToken, callSetIs]
  ihave %hh := ghost_map_lookup $$ HsAuth Hp
  ihave %hc' := ghost_map_lookup $$ Hc Hprot
  change Mₛ[(t, lhl.1)]? = some (listToHeaplet scshl lhl.2) at hh
  obtain ⟨_, _, _, htgt, hsrc, _⟩ := ht.1 _ _ hTag
  obtain ⟨hac, hc⟩ := hc.1 _ _ hc'
  obtain ⟨hv, hc⟩ := hc _ _ hm
  have hsz := read_range_length _ _ _ _ _ hrr
  have hnsz : sz ≠ 0 := hsz ▸ hn
  obtain ⟨ae₁, ha₁⟩ := hl lrd.2 (by dsimp [Range'Contains, Loc']; omega)
  obtain ⟨it₁, ⟨tr₁, htr₁, hit₁⟩, hfor, _⟩ := hc _ _ ha₁
  change σₜ.strs[lrd.1]? = some tr₁ at htr₁
  have he' := he lrd.1
  rw [htr₁] at he'
  obtain ⟨tr₂, htr₂, he₂⟩ : ∃ tr₂, σₛ.strs[lrd.1]? = some tr₂ ∧
      TreeEqual σₛ.scs .forwards tr₂ tr₁ := by
    generalize σₛ.strs[lrd.1]? = x at he' ⊢
    cases he' with | some h => exact ⟨_, rfl, h⟩
  obtain ⟨it₂, hit₂, hi₂⟩ := tree_equal_transfer_lookup_2 _ he₂ hit₁
  have hprot := (hi₂ 0).1
  iexists it₂, tr₂
  ipureintro
  refine ⟨htr₂, hit₂, ⟨c, by rw [hprot]; exact hfor, by rw [hscs]; exact hac⟩, ?_⟩
  intro i hi
  have hsc := List.getElem?_eq_getElem hi
  have hschl := read_range_lookup_nth _ _ _ _ _ hrr i _ hsc
  have bounds := list_to_heaplet_lookup_Some _ _ _ _ hschl
  obtain ⟨ird, _⟩ : ∃ ird : Nat, lhl.2 + ird = lrd.2 + i :=
    ⟨(lrd.2 + i - lhl.2).toNat, by unfold Loc' at *; omega⟩
  have hh' : heapletLookup Mₛ (t, lrd +ₗ i) = some scsrd[i] := by
    dsimp only [heapletLookup, shiftLoc]
    rw [← hb, hh, Option.bind_some]
    exact hschl
  obtain ⟨ae, ha⟩ := hl (lrd.2 + i) (by dsimp [Range'Contains, Loc']; omega)
  have hp := hc _ _ ha
  obtain ⟨ho, hmem⟩ := hsrc _ _ hh' (protected_tags_bor_state_pre _ _ _ _ _ _ _ (tag_protected_for_trees_equal _ σₛ.scs _ _ _ _ _ _ _
    hwt.treeUnq hws.treeUnq (by rw [hscs]; exact hwt.treeNotDisabled) hws.treeNotDisabled
    (by rw [hscs]; exact hac) (trees_equal_sym _ _ _ he) hp))
  obtain ⟨it', tr', hit', htr', hown⟩ := ho
  have htrEq : tr' = tr₂ := Option.some.inj (htr'.symm.trans htr₂)
  subst tr'
  have hitEq := RandomLemmas.tree_lookup_unique _ _ _ _ hit' hit₂
  subst it'
  exact ⟨hown, hmem.trans hsc.symm⟩

@[rocq_alias simuliris.tree_borrows.inv_accessors.bor_interp_readN_target]
theorem bor_interp_readN_target (σₜ σₛ : State)
    (Mcall : CallMap) (Mtag : TagMap) (Mₜ Mₛ : TaggedHeap) (t : Tag) (tk : TagKind)
    (l : Loc) (vₜ : Value) :
    ⊢ bor_interp_inner σₜ σₛ Mcall Mtag Mₜ Mₛ -∗ l ↦t∗[tk]{t} vₜ -∗ t $$ᵏ tk -∗
      ⌜∀ i : Nat, i < vₜ.length → LocControlled (l +ₗ i) t tk (vₜ !!! i) σₜ⌝ := by
  unfold borInterpInner borAuth
  iintro ⟨⟨Hc, HtagAuth, HtAuth, HsAuth⟩, Htainted, Hpub, #Hrel, %hc, %ht, %hws, %hwt⟩
  iintro Hp Htag
  ihave %hTag := tkmap_lookup $$ HtagAuth Htag
  obtain ⟨_, _, hlocal, htgt, hsrc, _⟩ := ht.1 _ _ hTag
  dsimp only [arrayTagTarget, arrayTag]
  ihave %hh := ghost_map_lookup $$ HtAuth Hp
  change Mₜ[(t, l.1)]? = some (listToHeaplet vₜ l.2) at hh
  ipureintro
  intro i hi
  apply htgt
  dsimp only [heapletLookup, shiftLoc]
  rw [hh, Option.bind_some, list_to_heaplet_nth]
  exact list_lookup_lookup_total _ _ (by rw [List.getElem?_eq_getElem hi]; rfl)

@[rocq_alias simuliris.tree_borrows.inv_accessors.bor_interp_readN_source]
theorem bor_interp_readN_source (σₜ σₛ : State)
    (Mcall : CallMap) (Mtag : TagMap) (Mₜ Mₛ : TaggedHeap) (t : Tag) (tk : TagKind)
    (l : Loc) (vₛ : Value) :
    ⊢ bor_interp_inner σₜ σₛ Mcall Mtag Mₜ Mₛ -∗ l ↦s∗[tk]{t} vₛ -∗ t $$ᵏ tk -∗
      ⌜∀ i : Nat, i < vₛ.length → LocControlled (l +ₗ i) t tk (vₛ !!! i) σₛ⌝ := by
  unfold borInterpInner borAuth
  iintro ⟨⟨Hc, HtagAuth, HtAuth, HsAuth⟩, Htainted, Hpub, #Hrel, %hc, %ht, %hws, %hwt⟩
  iintro Hp Htag
  ihave %hTag := tkmap_lookup $$ HtagAuth Htag
  obtain ⟨_, _, hlocal, htgt, hsrc, _⟩ := ht.1 _ _ hTag
  dsimp only [arrayTagSource, arrayTag]
  ihave %hh := ghost_map_lookup $$ HsAuth Hp
  change Mₛ[(t, l.1)]? = some (listToHeaplet vₛ l.2) at hh
  ipureintro
  intro i hi
  apply hsrc
  dsimp only [heapletLookup, shiftLoc]
  rw [hh, Option.bind_some, list_to_heaplet_nth]
  exact list_lookup_lookup_total _ _ (by rw [List.getElem?_eq_getElem hi]; rfl)

@[rocq_alias simuliris.tree_borrows.inv_accessors.bor_interp_readN_source_after_accesss]
theorem bor_interp_readN_source_after_accesss (b : Bool) (σₜ σₛ : State)
    (Mcall : CallMap) (Mtag : TagMap) (Mₜ Mₛ : TaggedHeap) (t : Tag) (lrd lhl : Loc)
    (tk : TagKind) (sz : Nat) (scshl scsrd : Value)
    (hrr : readRange lrd.2 sz (listToHeaplet scshl lhl.2) = some scsrd) (hb : lhl.1 = lrd.1)
    (hn : scsrd.length ≠ 0) (hcontains : TreesContain t σₛ.strs lrd.1)
    (ha : (applyWithinTrees (memoryAccessMaybeNonchildrenOnly b .read σₛ.scs t
      (lrd.2, scsrd.length)) lrd.1 σₛ.strs).isSome) :
    ⊢ bor_interp_inner σₜ σₛ Mcall Mtag Mₜ Mₛ -∗ lhl ↦s∗[tk]{t} scshl -∗ t $$ᵏ tk -∗
      ∃ it tr, ⌜σₛ.strs[lrd.1]? = some tr ∧ TreeLookup tr t it ∧
        ∀ i : Nat, i < scsrd.length → BorStateOwnOn (lrd +ₗ i) t tk σₛ it tr ∧
          σₛ.shp[lrd +ₗ i]? = scsrd[i]?⌝ := by
  unfold borInterpInner borAuth
  iintro ⟨⟨Hc, HtagAuth, HtAuth, HsAuth⟩, Htainted, Hpub, #Hrel, %hc, %ht, %hws, %hwt⟩
  iintro Hp Htag
  unfold stateRel
  icases Hrel with ⟨%hdom, %he, %hsnp, %hsnc, %hscs, -⟩
  ihave %hTag := tkmap_lookup $$ HtagAuth Htag
  obtain ⟨_, _, hlocal, htgt, hsrc, _⟩ := ht.1 _ _ hTag
  dsimp only [arrayTagSource, arrayTag]
  ihave %hh := ghost_map_lookup $$ HsAuth Hp
  change Mₛ[(t, lhl.1)]? = some (listToHeaplet scshl lhl.2) at hh
  obtain ⟨trs', htrs⟩ := Option.isSome_iff_exists.mp ha
  unfold applyWithinTrees at htrs
  obtain ⟨tr, htr, htrs⟩ := Option.bind_eq_some_iff.mp htrs
  obtain ⟨tr₁, htr₁, htrs⟩ := Option.bind_eq_some_iff.mp htrs
  cases htrs
  rw [TreesContain, TreesAtBlock, htr] at hcontains
  obtain ⟨it, hit⟩ := unique_implies_lookup (hws.treeUnq.1 _ _ htr t hcontains)
  have hsz := read_range_length _ _ _ _ _ hrr
  have hnsz : sz ≠ 0 := hsz ▸ hn
  iexists it, tr
  ipureintro
  refine ⟨htr, hit, ?_⟩
  intro i hi
  have hsc := List.getElem?_eq_getElem hi
  have hschl := read_range_lookup_nth _ _ _ _ _ hrr i _ hsc
  have bounds := list_to_heaplet_lookup_Some _ _ _ _ hschl
  obtain ⟨ird, _⟩ : ∃ ird : Nat, lhl.2 + ird = lrd.2 + i :=
    ⟨(lrd.2 + i - lhl.2).toNat, by unfold Loc' at *; omega⟩
  have hh' : heapletLookup Mₛ (t, lrd +ₗ i) = some scsrd[i] := by
    dsimp only [heapletLookup, shiftLoc]
    rw [← hb, hh, Option.bind_some]
    exact hschl
  suffices hpre : BorStatePre (lrd +ₗ i) t tk σₛ by
    obtain ⟨⟨it', tr', hit', htr', hown⟩, hmem⟩ := hsrc _ _ hh' hpre
    have htrEq : tr' = tr := Option.some.inj (htr'.symm.trans htr)
    subst tr'
    have hitEq := RandomLemmas.tree_lookup_unique _ _ _ _ hit' hit
    subst it'
    exact ⟨hown, hmem.trans hsc.symm⟩
  suffices hnd : (itemLookup it (lrd.2 + i)).perm ≠ .disabled by
    cases tk with
    | local_ => trivial
    | pub | unq => exact ⟨it, ⟨tr, htr, hit⟩, fun _ => hnd⟩
  unfold memoryAccessMaybeNonchildrenOnly at htr₁
  have ha' := (apply_access_success_condition _ _ _ _ _).mpr (Option.isSome_iff_exists.mpr ⟨_, htr₁⟩)
  rw [everyNode_eqv_universal] at ha'
  specialize ha' it (exists_determined_exists _ _ _ hit.1 hit.2)
  dsimp only [itemApplyAccess, permissionsApplyRange'] at ha'
  rw [is_Some_ignore_bind, ← mem_apply_range'_success_condition] at ha'
  specialize ha' (lrd.2 + i) (by dsimp [Range'Contains, Loc']; omega)
  rw [tree_lookup_correct_tag hit, rel_dec_refl, maybe_non_children_only_no_effect _ _ (.child .this) _ _
    (by intro x h; cases h)] at ha'
  dsimp only [applyAccessPerm] at ha'
  obtain ⟨_, ha'⟩ := Option.isSome_iff_exists.mp ha'
  obtain ⟨p, hperm, ha'⟩ := Option.bind_eq_some_iff.mp ha'
  intro hd
  unfold itemLookup at hd
  rw [hd] at hperm
  cases hperm

@[rocq_alias simuliris.tree_borrows.inv_accessors.bor_interp_readN_target_after_accesss]
theorem bor_interp_readN_target_after_accesss (b : Bool) (σₜ σₛ : State)
    (Mcall : CallMap) (Mtag : TagMap) (Mₜ Mₛ : TaggedHeap) (t : Tag) (lrd lhl : Loc)
    (tk : TagKind) (sz : Nat) (scshl scsrd : Value)
    (hrr : readRange lrd.2 sz (listToHeaplet scshl lhl.2) = some scsrd) (hb : lhl.1 = lrd.1)
    (hn : scsrd.length ≠ 0) (hcontains : TreesContain t σₜ.strs lrd.1)
    (ha : (applyWithinTrees (memoryAccessMaybeNonchildrenOnly b .read σₜ.scs t
      (lrd.2, scsrd.length)) lrd.1 σₜ.strs).isSome) :
    ⊢ bor_interp_inner σₜ σₛ Mcall Mtag Mₜ Mₛ -∗ lhl ↦t∗[tk]{t} scshl -∗ t $$ᵏ tk -∗
      ∃ it tr, ⌜σₜ.strs[lrd.1]? = some tr ∧ TreeLookup tr t it ∧
        ∀ i : Nat, i < scsrd.length → BorStateOwnOn (lrd +ₗ i) t tk σₜ it tr ∧
          σₜ.shp[lrd +ₗ i]? = scsrd[i]?⌝ := by
  unfold borInterpInner borAuth
  iintro ⟨⟨Hc, HtagAuth, HtAuth, HsAuth⟩, Htainted, Hpub, #Hrel, %hc, %ht, %hws, %hwt⟩
  iintro Hp Htag
  unfold stateRel
  icases Hrel with ⟨%hdom, %he, %hsnp, %hsnc, %hscs, -⟩
  ihave %hTag := tkmap_lookup $$ HtagAuth Htag
  obtain ⟨_, _, hlocal, htgt, hsrc, _⟩ := ht.1 _ _ hTag
  dsimp only [arrayTagTarget, arrayTag]
  ihave %hh := ghost_map_lookup $$ HtAuth Hp
  change Mₜ[(t, lhl.1)]? = some (listToHeaplet scshl lhl.2) at hh
  obtain ⟨trs', htrs⟩ := Option.isSome_iff_exists.mp ha
  unfold applyWithinTrees at htrs
  obtain ⟨tr, htr, htrs⟩ := Option.bind_eq_some_iff.mp htrs
  obtain ⟨tr₁, htr₁, htrs⟩ := Option.bind_eq_some_iff.mp htrs
  cases htrs
  rw [TreesContain, TreesAtBlock, htr] at hcontains
  obtain ⟨it, hit⟩ := unique_implies_lookup (hwt.treeUnq.1 _ _ htr t hcontains)
  have hsz := read_range_length _ _ _ _ _ hrr
  have hnsz : sz ≠ 0 := hsz ▸ hn
  iexists it, tr
  ipureintro
  refine ⟨htr, hit, ?_⟩
  intro i hi
  have hsc := List.getElem?_eq_getElem hi
  have hschl := read_range_lookup_nth _ _ _ _ _ hrr i _ hsc
  have bounds := list_to_heaplet_lookup_Some _ _ _ _ hschl
  obtain ⟨ird, _⟩ : ∃ ird : Nat, lhl.2 + ird = lrd.2 + i :=
    ⟨(lrd.2 + i - lhl.2).toNat, by unfold Loc' at *; omega⟩
  have hh' : heapletLookup Mₜ (t, lrd +ₗ i) = some scsrd[i] := by
    dsimp only [heapletLookup, shiftLoc]
    rw [← hb, hh, Option.bind_some]
    exact hschl
  suffices hpre : BorStatePre (lrd +ₗ i) t tk σₜ by
    obtain ⟨⟨it', tr', hit', htr', hown⟩, hmem⟩ := htgt _ _ hh' hpre
    have htrEq : tr' = tr := Option.some.inj (htr'.symm.trans htr)
    subst tr'
    have hitEq := RandomLemmas.tree_lookup_unique _ _ _ _ hit' hit
    subst it'
    exact ⟨hown, hmem.trans hsc.symm⟩
  suffices hnd : (itemLookup it (lrd.2 + i)).perm ≠ .disabled by
    cases tk with
    | local_ => trivial
    | pub | unq => exact ⟨it, ⟨tr, htr, hit⟩, fun _ => hnd⟩
  unfold memoryAccessMaybeNonchildrenOnly at htr₁
  have ha' := (apply_access_success_condition _ _ _ _ _).mpr (Option.isSome_iff_exists.mpr ⟨_, htr₁⟩)
  rw [everyNode_eqv_universal] at ha'
  specialize ha' it (exists_determined_exists _ _ _ hit.1 hit.2)
  dsimp only [itemApplyAccess, permissionsApplyRange'] at ha'
  rw [is_Some_ignore_bind, ← mem_apply_range'_success_condition] at ha'
  specialize ha' (lrd.2 + i) (by dsimp [Range'Contains, Loc']; omega)
  rw [tree_lookup_correct_tag hit, rel_dec_refl, maybe_non_children_only_no_effect _ _ (.child .this) _ _
    (by intro x h; cases h)] at ha'
  dsimp only [applyAccessPerm] at ha'
  obtain ⟨_, ha'⟩ := Option.isSome_iff_exists.mp ha'
  obtain ⟨p, hperm, ha'⟩ := Option.bind_eq_some_iff.mp ha'
  intro hd
  unfold itemLookup at hd
  rw [hd] at hperm
  cases hperm

@[rocq_alias simuliris.tree_borrows.inv_accessors.loc_controlled_dealloc_update]
theorem loc_controlled_dealloc_update (σ : State) (l l' : Loc) (sz : Nat) (α' : Trees)
    (accTg luTg : Tag) (tk : TagKind) (sc : Scalar)
    (hd : applyWithinTrees (memoryDeallocate σ.scs accTg (l.2, sz)) l.1 σ.strs = some α')
    (hw : StateWf σ) (hc : TreesContain accTg σ.strs l.1)
    (hp : accTg = luTg → l.1 = l'.1 → tk ≠ .local_) (h : LocControlled l' luTg tk sc σ) :
    LocControlled l' luTg tk sc ⟨freeMem l sz σ.shp, α'.erase l.1, σ.scs, σ.snp, σ.snc⟩ := by
  intro hpre
  have hfree := (freeMem_lookup l sz σ.shp).2
  cases tk with
  | pub | unq =>
    obtain ⟨it', ⟨tr', htr', hit'⟩, hn⟩ := hpre
    unfold applyWithinTrees at hd
    obtain ⟨trl, htrl, hd⟩ := Option.bind_eq_some_iff.mp hd
    obtain ⟨trl', htrl', hd⟩ := Option.bind_eq_some_iff.mp hd
    cases hd
    dsimp only at htr' ⊢
    rw [erase_insert] at htr'
    obtain ⟨hne, hl⟩ := lookup_erase_some.mp htr'
    obtain ⟨⟨it, tr, hit, htr, hi⟩, hm⟩ := h ⟨it', ⟨tr', hl, hit'⟩, hn⟩
    refine ⟨⟨it, tr, hit, ?_, hi⟩, ?_⟩
    · dsimp only
      rw [erase_insert, lookup_erase_ne hne]
      exact htr
    · rw [hfree _ (fun _ _ he => hne (by rw [he]; rfl))]
      exact hm
  | local_ =>
    obtain ⟨⟨it, tr, hit, htr, hi, ha, hn, hothers⟩, hm⟩ := h True.intro
    by_cases he : l.1 = l'.1
    · rw [TreesContain, TreesAtBlock, he, htr] at hc
      obtain ⟨it₂, hl₂⟩ := unique_implies_lookup (wf_tree_tree_unique (hw.treeUnq.1 _ _ htr) _ hc)
      exact False.elim (hp (hothers _ _ hl₂).symm he rfl)
    · refine ⟨⟨it, tr, hit, ?_, hi, ha, hn, hothers⟩, ?_⟩
      · unfold applyWithinTrees at hd
        obtain ⟨trl, htrl, hd⟩ := Option.bind_eq_some_iff.mp hd
        obtain ⟨trl', htrl', hd⟩ := Option.bind_eq_some_iff.mp hd
        cases hd
        dsimp only
        rw [erase_insert, lookup_erase_ne (Ne.symm he)]
        exact htr
      · dsimp only
        rw [hfree _ (fun _ _ he' => he (congrArg Prod.fst he').symm)]
        exact hm

end Lemmas
end Simuliris.TreeBorrows
