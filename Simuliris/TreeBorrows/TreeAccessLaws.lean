/-
Copyright (c) Iris developers and Simuliris developers
Released under the BSD 3-Clause license as described in LICENSE.
Port of simuliris/theories/tree_borrows/tree_access_laws.v at 669e5f6.
-/
module

public import Simuliris.BaseLogic.GenSimProg
public import Simuliris.Simulation.Slsls
public import Simuliris.TreeBorrows.Defs
public import Simuliris.TreeBorrows.ClassInstances
public import Simuliris.TreeBorrows.LogicalState
public import Simuliris.TreeBorrows.TreesEqual.TreesEqualBase
public import Simuliris.TreeBorrows.TreesEqual.RandomLemmas

import Simuliris.Simulation.Lifting
import Simuliris.TreeBorrows.TkmapView
import Simuliris.TreeBorrows.StepsProgress
import Simuliris.TreeBorrows.StepsInv
import Simuliris.TreeBorrows.InvAccessors

/-! Access laws for maps of trees and for individual trees. -/

@[expose] public section

namespace Simuliris.TreeBorrows

open BorLang GMap Stdpp

@[rocq_alias simuliris.tree_borrows.tree_access_laws.trees_at_block_projection]
theorem trees_at_block_projection (trs : Trees) (tr : Tree Item) (blk : Block)
    (P : Tree Item → Prop) (he : TreesAtBlock P trs blk) (hl : trs[blk]? = some tr) :
    P tr := by
  rw [TreesAtBlock, hl] at he
  exact he

@[rocq_alias simuliris.tree_borrows.tree_access_laws.trees_contain_trees_lookup_1]
theorem trees_contain_trees_lookup_1 (trs : Trees) (blk : Block) (tg : Tag)
    (hw : WfTrees trs) (he : TreesContain tg trs blk) : ∃ it, TreesLookup trs blk tg it := by
  unfold TreesContain TreesAtBlock at he
  cases hl : trs[blk]? with
  | none => rw [hl] at he; contradiction
  | some tr =>
    rw [hl] at he
    obtain ⟨it, hd⟩ := unique_lookup tr tg (hw.1 blk tr hl tg he)
    exact ⟨it, tr, hl, he, hd⟩

@[rocq_alias simuliris.tree_borrows.tree_access_laws.trees_contain_trees_lookup_2]
theorem trees_contain_trees_lookup_2 (it : Item) (trs : Trees) (blk : Block) (tg : Tag)
    (hl : TreesLookup trs blk tg it) : TreesContain tg trs blk := by
  obtain ⟨tr, ht, hl⟩ := hl
  rw [TreesContain, TreesAtBlock, ht]
  exact hl.1

@[rocq_alias simuliris.tree_borrows.tree_access_laws.trees_rel_dec]
def treesRelDec (trs : Trees) (blk : Block) (tg tg' : Tag) : RelPos :=
  match trs[blk]? with
  | none => .child .this
  | some tr => relDec tr tg tg'

@[rocq_alias simuliris.tree_borrows.tree_access_laws.trees_rel_dec_refl]
theorem trees_rel_dec_refl (trs : Trees) (blk : Block) (tg : Tag) :
    treesRelDec trs blk tg tg = .child .this := by
  unfold treesRelDec
  split
  · rfl
  · exact rel_dec_refl _ _

@[rocq_alias simuliris.tree_borrows.tree_access_laws.apply_trees_access_lookup_inout]
theorem apply_trees_access_lookup_inout (b : Bool) (cids : CallIdSet) (trs : Trees) (kind : AccessKind)
    (blk : Block) (off1 : Int) (sz : Nat) (accTg luTg : Tag) (trs' : Trees) (itold : Item)
    (ha : applyWithinTrees (memoryAccessMaybeNonchildrenOnly b kind cids accTg (off1, sz))
      blk trs = some trs') (hw : WfTrees trs)
    (hl : TreesLookup trs blk luTg itold) :
    ∃ itnew, TreesLookup trs' blk luTg itnew ∧ itold.initp = itnew.initp ∧
      itold.iprot = itnew.iprot ∧ ∀ offi : Int,
      let permold := itemLookup itold offi
      let permnew := itemLookup itnew offi
      (off1 ≤ offi ∧ offi < off1 + sz →
        maybeNonChildrenOnly b (applyAccessPerm kind) (treesRelDec trs blk accTg luTg)
          (decide (ProtectorIsActive itnew.iprot cids)) permold = some permnew) ∧
      (¬ (off1 ≤ offi ∧ offi < off1 + sz) → permold = permnew) := by
  obtain ⟨_, _⟩ := hw
  unfold applyWithinTrees at ha
  obtain ⟨tr, htr, ha⟩ := Option.bind_eq_some_iff.mp ha
  obtain ⟨tr', hacc, ha⟩ := Option.bind_eq_some_iff.mp ha
  cases ha
  have he := trees_at_block_projection _ _ _ _
    (trees_contain_trees_lookup_2 _ _ _ _ hl) htr
  obtain ⟨tr₀, htr₀, _, hd⟩ := hl
  have heq := Option.some.inj (htr₀.symm.trans htr)
  subst tr₀
  obtain ⟨itnew, hit, he', hd'⟩ := apply_access_spec_per_node he hd hacc
  obtain ⟨_, hp, hi⟩ := item_apply_access_preserves_metadata _ _ hit.symm
  refine ⟨itnew, ⟨tr', Std.ExtTreeMap.getElem?_insert_self, he', hd'⟩, hi, hp, ?_⟩
  intro offi
  replace hit := hit.symm
  dsimp only [itemApplyAccess, permissionsApplyRange'] at hit
  obtain ⟨ps, hf, hit⟩ := Option.bind_eq_some_iff.mp hit
  cases hit
  have hs := mem_apply_range'_spec _ _ offi _ _ hf
  constructor
  · intro hin
    rw [ite_eq_left (show Range'Contains (off1, sz) offi from hin)] at hs
    obtain ⟨v, hv, hv'⟩ := hs
    have ht := tree_determined_specifies_tag _ _ _ he hd
    dsimp only [itemLookup, treesRelDec]
    rw [htr, hv, Option.getD_some, ← ht]
    exact hv'
  · intro hout
    rw [ite_eq_right (show ¬ Range'Contains (off1, sz) offi from hout)] at hs
    dsimp only [itemLookup]
    rw [hs]

@[rocq_alias simuliris.tree_borrows.tree_access_laws.apply_trees_access_lookup_general]
theorem apply_trees_access_lookup_general (b : Bool) (offi : Int) (cids : CallIdSet) (trs : Trees) (kind : AccessKind)
    (blk : Block) (off1 : Int) (sz : Nat) (accTg luTg : Tag) (trs' : Trees) (itold : Item)
    (ha : applyWithinTrees (memoryAccessMaybeNonchildrenOnly b kind cids accTg (off1, sz))
      blk trs = some trs') (hw : WfTrees trs)
    (hin : off1 ≤ offi ∧ offi < off1 + sz) (hl : TreesLookup trs blk luTg itold) :
    ∃ itnew, TreesLookup trs' blk luTg itnew ∧
      let permold := itemLookup itold offi
      let permnew := itemLookup itnew offi
      itold.initp = itnew.initp ∧ itold.iprot = itnew.iprot ∧
      maybeNonChildrenOnly b (applyAccessPerm kind) (treesRelDec trs blk accTg luTg)
        (decide (ProtectorIsActive itnew.iprot cids)) permold = some permnew := by
  obtain ⟨_, _⟩ := hw
  unfold applyWithinTrees at ha
  obtain ⟨tr, htr, ha⟩ := Option.bind_eq_some_iff.mp ha
  obtain ⟨tr', hacc, ha⟩ := Option.bind_eq_some_iff.mp ha
  cases ha
  have he := trees_at_block_projection _ _ _ _
    (trees_contain_trees_lookup_2 _ _ _ _ hl) htr
  obtain ⟨tr₀, htr₀, _, hd⟩ := hl
  have heq := Option.some.inj (htr₀.symm.trans htr)
  subst tr₀
  obtain ⟨itnew, hit, he', hd'⟩ := apply_access_spec_per_node he hd hacc
  obtain ⟨_, hp, hi⟩ := item_apply_access_preserves_metadata _ _ hit.symm
  refine ⟨itnew, ⟨tr', Std.ExtTreeMap.getElem?_insert_self, he', hd'⟩, hi, hp, ?_⟩
  replace hit := hit.symm
  dsimp only [itemApplyAccess, permissionsApplyRange'] at hit
  obtain ⟨ps, hf, hit⟩ := Option.bind_eq_some_iff.mp hit
  cases hit
  have hs := mem_apply_range'_spec _ _ offi _ _ hf
  rw [ite_eq_left (show Range'Contains (off1, sz) offi from hin)] at hs
  obtain ⟨v, hv, hv'⟩ := hs
  have ht := tree_determined_specifies_tag _ _ _ he hd
  dsimp only [itemLookup, treesRelDec]
  rw [htr, hv, Option.getD_some, ← ht]
  exact hv'

@[rocq_alias simuliris.tree_borrows.tree_access_laws.apply_trees_access_lookup_outside]
theorem apply_trees_access_lookup_outside (blki : Block) (offi : Int)
    (cids : CallIdSet) (trs : Trees) (kind : AccessKind)
    (blk : Block) (off1 : Int) (sz : Nat) (accTg luTg : Tag) (trs' : Trees) (itold : Item) (b : Bool)
    (ha : applyWithinTrees (memoryAccessMaybeNonchildrenOnly b kind cids accTg (off1, sz))
      blk trs = some trs') (hw : WfTrees trs)
    (hout : ¬ (blki = blk ∧ off1 ≤ offi ∧ offi < off1 + sz))
    (hl : TreesLookup trs blki luTg itold) :
    ∃ itnew, TreesLookup trs' blki luTg itnew ∧
      let permold := itemLookup itold offi
      let permnew := itemLookup itnew offi
      itold.initp = itnew.initp ∧ itold.iprot = itnew.iprot ∧ permold = permnew := by
  obtain ⟨_, _⟩ := hw
  unfold applyWithinTrees at ha
  obtain ⟨tr, htr, ha⟩ := Option.bind_eq_some_iff.mp ha
  obtain ⟨tr', hacc, ha⟩ := Option.bind_eq_some_iff.mp ha
  cases ha
  by_cases hb : blki = blk
  case neg =>
    obtain ⟨tr₀, htr₀, ht⟩ := hl
    exact ⟨itold, ⟨tr₀, by rw [lookup_insert_ne hb, htr₀], ht⟩, rfl, rfl, rfl⟩
  subst blki
  have he := trees_at_block_projection _ _ _ _
    (trees_contain_trees_lookup_2 _ _ _ _ hl) htr
  obtain ⟨tr₀, htr₀, _, hd⟩ := hl
  have heq := Option.some.inj (htr₀.symm.trans htr)
  subst tr₀
  obtain ⟨itnew, hit, he', hd'⟩ := apply_access_spec_per_node he hd hacc
  refine ⟨itnew, ⟨tr', Std.ExtTreeMap.getElem?_insert_self, he', hd'⟩, ?_⟩
  replace hit := hit.symm
  dsimp only [itemApplyAccess, permissionsApplyRange'] at hit
  obtain ⟨ps, hf, hit⟩ := Option.bind_eq_some_iff.mp hit
  cases hit
  have hs := mem_apply_range'_spec _ _ offi _ _ hf
  refine ⟨rfl, rfl, ?_⟩
  rw [ite_eq_right (show ¬ Range'Contains (off1, sz) offi from fun h => hout ⟨rfl, h⟩)] at hs
  dsimp only [itemLookup]
  rw [hs]

@[rocq_alias simuliris.tree_borrows.tree_access_laws.apply_trees_access_lookup_same_tag]
theorem apply_trees_access_lookup_same_tag (cids : CallIdSet) (trs : Trees) (kind : AccessKind)
    (blk : Block) (off1 : Int) (sz : Nat) (offi : Int) (tg : Tag) (trs' : Trees) (b : Bool)
    (ha : applyWithinTrees (memoryAccessMaybeNonchildrenOnly b kind cids tg (off1, sz))
      blk trs = some trs') (hw : WfTrees trs)
    (hin : off1 ≤ offi ∧ offi < off1 + sz) (he : TreesContain tg trs blk) :
    ∃ itold itnew, TreesLookup trs blk tg itold ∧ TreesLookup trs' blk tg itnew ∧
      let permold := itemLookup itold offi
      let permnew := itemLookup itnew offi
      itold.initp = itnew.initp ∧ itold.iprot = itnew.iprot ∧
      maybeNonChildrenOnly b (applyAccessPerm kind) (.child .this)
        (decide (ProtectorIsActive itnew.iprot cids)) permold = some permnew := by
  obtain ⟨itold, hl⟩ := trees_contain_trees_lookup_1 _ _ _ hw he
  obtain ⟨itnew, hs⟩ := apply_trees_access_lookup_general _ _ _ _ _ _ _ _ _ _ _ _ ha hw hin hl
  rw [trees_rel_dec_refl] at hs
  exact ⟨itold, itnew, hl, hs⟩

@[rocq_alias simuliris.tree_borrows.tree_access_laws.apply_trees_access_lookup_general_rev]
theorem apply_trees_access_lookup_general_rev (offi : Int)
    (cids : CallIdSet) (trs : Trees) (kind : AccessKind)
    (blk : Block) (off1 : Int) (sz : Nat) (accTg luTg : Tag) (trs' : Trees) (itnew : Item) (b : Bool)
    (ha : applyWithinTrees (memoryAccessMaybeNonchildrenOnly b kind cids accTg (off1, sz))
      blk trs = some trs') (hw : WfTrees trs)
    (hin : off1 ≤ offi ∧ offi < off1 + sz) (hl : TreesLookup trs' blk luTg itnew) :
    ∃ itold, TreesLookup trs blk luTg itold ∧
      let permold := itemLookup itold offi
      let permnew := itemLookup itnew offi
      itold.initp = itnew.initp ∧ itold.iprot = itnew.iprot ∧
      maybeNonChildrenOnly b (applyAccessPerm kind) (treesRelDec trs blk accTg luTg)
        (decide (ProtectorIsActive itnew.iprot cids)) permold = some permnew := by
  have hw' := apply_within_trees_wf ha (memory_access_tag_count _ _ _ _ _) hw
  have ha' := ha
  unfold applyWithinTrees at ha
  obtain ⟨tr, htr, ha⟩ := Option.bind_eq_some_iff.mp ha
  obtain ⟨tr', hacc, ha⟩ := Option.bind_eq_some_iff.mp ha
  cases ha
  obtain ⟨tr₀, htr₀, hl⟩ := hl
  rw [Std.ExtTreeMap.getElem?_insert_self] at htr₀
  cases htr₀
  have hu := wf_tree_tree_unique (hw'.1 _ _ Std.ExtTreeMap.getElem?_insert_self) _ hl.1
  unfold TreeUnique at hu
  rw [← memory_access_tag_count _ _ _ _ _ _ _ _ hacc] at hu
  have he := unique_exists hu
  obtain ⟨itold, hd⟩ := unique_lookup _ _ hu
  have ho : TreesLookup trs blk luTg itold := ⟨tr, htr, he, hd⟩
  obtain ⟨it', ⟨tr₁, htr₁, hl'⟩, hs⟩ :=
    apply_trees_access_lookup_general _ _ _ _ _ _ _ _ _ _ _ _ ha' hw hin ho
  rw [Std.ExtTreeMap.getElem?_insert_self] at htr₁
  cases htr₁
  have heq := RandomLemmas.tree_lookup_unique _ _ _ _ hl' hl
  subst it'
  exact ⟨itold, ho, hs⟩

@[rocq_alias simuliris.tree_borrows.tree_access_laws.apply_trees_access_lookup_outside_rev]
theorem apply_trees_access_lookup_outside_rev (blki : Block) (offi : Int)
    (cids : CallIdSet) (trs : Trees) (kind : AccessKind)
    (blk : Block) (off1 : Int) (sz : Nat) (accTg luTg : Tag) (trs' : Trees) (itnew : Item) (b : Bool)
    (ha : applyWithinTrees (memoryAccessMaybeNonchildrenOnly b kind cids accTg (off1, sz))
      blk trs = some trs') (hw : WfTrees trs)
    (hout : ¬ (blki = blk ∧ off1 ≤ offi ∧ offi < off1 + sz))
    (hl : TreesLookup trs' blki luTg itnew) :
    ∃ itold, TreesLookup trs blki luTg itold ∧
      let permold := itemLookup itold offi
      let permnew := itemLookup itnew offi
      itold.initp = itnew.initp ∧ itold.iprot = itnew.iprot ∧ permold = permnew := by
  have hw' := apply_within_trees_wf ha (memory_access_tag_count _ _ _ _ _) hw
  have ha' := ha
  unfold applyWithinTrees at ha
  obtain ⟨tr, htr, ha⟩ := Option.bind_eq_some_iff.mp ha
  obtain ⟨tr', hacc, ha⟩ := Option.bind_eq_some_iff.mp ha
  cases ha
  by_cases hb : blki = blk
  case neg =>
    obtain ⟨tr₀, htr₀, ht⟩ := hl
    rw [lookup_insert_ne hb] at htr₀
    exact ⟨itnew, ⟨tr₀, htr₀, ht⟩, rfl, rfl, rfl⟩
  subst blki
  have he := trees_at_block_projection _ _ _ _
    (trees_contain_trees_lookup_2 _ _ _ _ hl) Std.ExtTreeMap.getElem?_insert_self
  obtain ⟨tr₀, htr₀, hl⟩ := hl
  rw [Std.ExtTreeMap.getElem?_insert_self] at htr₀
  cases htr₀
  have hu : TreeUnique luTg tr := by
    have hu' := wf_tree_tree_unique (hw'.1 _ _ Std.ExtTreeMap.getElem?_insert_self) _ he
    unfold TreeUnique
    rw [tree_apply_access_same_count hacc]
    exact hu'
  obtain ⟨itold, hd⟩ := unique_lookup _ _ hu
  have ho : TreesLookup trs blk luTg itold := ⟨tr, htr, unique_exists hu, hd⟩
  obtain ⟨it', ⟨tr₁, htr₁, hl'⟩, hs⟩ :=
    apply_trees_access_lookup_outside _ _ _ _ _ _ _ _ _ _ _ _ _ ha' hw hout ho
  rw [Std.ExtTreeMap.getElem?_insert_self] at htr₁
  cases htr₁
  have heq := RandomLemmas.tree_lookup_unique _ _ _ _ hl' hl
  subst it'
  exact ⟨itold, ho, hs⟩

@[rocq_alias simuliris.tree_borrows.tree_access_laws.wf_tree_wf_singleton_any]
theorem wf_tree_wf_singleton_any (z : Block) (tr : Tree Item) (hw : WfTree tr) :
    WfTrees ((∅ : Trees).insert z tr) := by
  constructor
  · intro blk t hl
    rcases lookup_insert_some.mp hl with ⟨rfl, rfl⟩ | ⟨_, h⟩
    · exact hw
    · simp at h
  · intro b₁ b₂ t₁ t₂ tg h₁ h₂ _ _
    rcases lookup_insert_some.mp h₁ with ⟨rfl, rfl⟩ | ⟨_, h⟩
    · rcases lookup_insert_some.mp h₂ with ⟨rfl, rfl⟩ | ⟨_, h⟩
      · rfl
      · simp at h
    · simp at h

@[rocq_alias simuliris.tree_borrows.tree_access_laws.wf_tree_wf_singleton]
theorem wf_tree_wf_singleton (tr : Tree Item) (hw : WfTree tr) :
    WfTrees ((∅ : Trees).insert .xH tr) := wf_tree_wf_singleton_any _ _ hw

@[rocq_alias simuliris.tree_borrows.tree_access_laws.tree_access_lookup_general]
theorem tree_access_lookup_general (offi : Int) (cids : CallIdSet) (tr : Tree Item) (kind : AccessKind)
    (off1 : Int) (sz : Nat) (accTg luTg : Tag) (tr' : Tree Item) (itold : Item) (b : Bool)
    (ha : memoryAccessMaybeNonchildrenOnly b kind cids accTg (off1, sz) tr = some tr')
    (hw : WfTree tr) (hin : off1 ≤ offi ∧ offi < off1 + sz)
    (hl : TreeLookup tr luTg itold) :
    ∃ itnew, TreeLookup tr' luTg itnew ∧
      let permold := itemLookup itold offi
      let permnew := itemLookup itnew offi
      itold.initp = itnew.initp ∧ itold.iprot = itnew.iprot ∧
      maybeNonChildrenOnly b (applyAccessPerm kind) (relDec tr accTg luTg)
        (decide (ProtectorIsActive itnew.iprot cids)) permold = some permnew := by
  have hs : applyWithinTrees (memoryAccessMaybeNonchildrenOnly b kind cids accTg (off1, sz))
      .xH ((∅ : Trees).insert .xH tr) = some ((∅ : Trees).insert .xH tr') := by
    rw [applyWithinTrees, Std.ExtTreeMap.getElem?_insert_self, Option.bind_some, ha,
      Option.bind_some, insert_insert_same]
  obtain ⟨it, ⟨tr₁, htr₁, hl₁⟩, hp⟩ :=
    apply_trees_access_lookup_general _ offi _ _ _ _ _ _ _ _ _ _ hs
      (wf_tree_wf_singleton _ hw) hin ⟨_, Std.ExtTreeMap.getElem?_insert_self, hl⟩
  rw [Std.ExtTreeMap.getElem?_insert_self] at htr₁
  cases htr₁
  rw [treesRelDec, Std.ExtTreeMap.getElem?_insert_self] at hp
  exact ⟨it, hl₁, hp⟩

@[rocq_alias simuliris.tree_borrows.tree_access_laws.tree_access_lookup_outside]
theorem tree_access_lookup_outside (offi : Int) (cids : CallIdSet) (tr : Tree Item) (kind : AccessKind)
    (off1 : Int) (sz : Nat) (accTg luTg : Tag) (tr' : Tree Item) (itold : Item) (b : Bool)
    (ha : memoryAccessMaybeNonchildrenOnly b kind cids accTg (off1, sz) tr = some tr')
    (hw : WfTree tr) (hout : ¬ (off1 ≤ offi ∧ offi < off1 + sz))
    (hl : TreeLookup tr luTg itold) :
    ∃ itnew, TreeLookup tr' luTg itnew ∧
      let permold := itemLookup itold offi
      let permnew := itemLookup itnew offi
      itold.initp = itnew.initp ∧ itold.iprot = itnew.iprot ∧ permold = permnew := by
  have hs : applyWithinTrees (memoryAccessMaybeNonchildrenOnly b kind cids accTg (off1, sz))
      .xH ((∅ : Trees).insert .xH tr) = some ((∅ : Trees).insert .xH tr') := by
    rw [applyWithinTrees, Std.ExtTreeMap.getElem?_insert_self, Option.bind_some, ha,
      Option.bind_some, insert_insert_same]
  obtain ⟨it, ⟨tr₁, htr₁, hl₁⟩, hp⟩ :=
    apply_trees_access_lookup_outside .xH offi _ _ _ _ _ _ _ _ _ _ _ hs
      (wf_tree_wf_singleton _ hw) (fun h => hout h.2) ⟨_, Std.ExtTreeMap.getElem?_insert_self, hl⟩
  rw [Std.ExtTreeMap.getElem?_insert_self] at htr₁
  cases htr₁
  exact ⟨it, hl₁, hp⟩

@[rocq_alias simuliris.tree_borrows.tree_access_laws.tree_access_lookup_general_rev]
theorem tree_access_lookup_general_rev (offi : Int) (cids : CallIdSet) (tr : Tree Item) (kind : AccessKind)
    (off1 : Int) (sz : Nat) (accTg luTg : Tag) (tr' : Tree Item) (itnew : Item) (b : Bool)
    (ha : memoryAccessMaybeNonchildrenOnly b kind cids accTg (off1, sz) tr = some tr')
    (hw : WfTree tr) (hin : off1 ≤ offi ∧ offi < off1 + sz)
    (hl : TreeLookup tr' luTg itnew) :
    ∃ itold, TreeLookup tr luTg itold ∧
      let permold := itemLookup itold offi
      let permnew := itemLookup itnew offi
      itold.initp = itnew.initp ∧ itold.iprot = itnew.iprot ∧
      maybeNonChildrenOnly b (applyAccessPerm kind) (relDec tr accTg luTg)
        (decide (ProtectorIsActive itnew.iprot cids)) permold = some permnew := by
  have hs : applyWithinTrees (memoryAccessMaybeNonchildrenOnly b kind cids accTg (off1, sz))
      .xH ((∅ : Trees).insert .xH tr) = some ((∅ : Trees).insert .xH tr') := by
    rw [applyWithinTrees, Std.ExtTreeMap.getElem?_insert_self, Option.bind_some, ha,
      Option.bind_some, insert_insert_same]
  obtain ⟨it, ⟨tr₁, htr₁, hl₁⟩, hp⟩ :=
    apply_trees_access_lookup_general_rev offi _ _ _ _ _ _ _ _ _ _ _ hs
      (wf_tree_wf_singleton _ hw) hin ⟨_, Std.ExtTreeMap.getElem?_insert_self, hl⟩
  rw [Std.ExtTreeMap.getElem?_insert_self] at htr₁
  cases htr₁
  rw [treesRelDec, Std.ExtTreeMap.getElem?_insert_self] at hp
  exact ⟨it, hl₁, hp⟩

@[rocq_alias simuliris.tree_borrows.tree_access_laws.tree_access_lookup_outside_rev]
theorem tree_access_lookup_outside_rev (offi : Int) (cids : CallIdSet) (tr : Tree Item) (kind : AccessKind)
    (off1 : Int) (sz : Nat) (accTg luTg : Tag) (tr' : Tree Item) (itnew : Item) (b : Bool)
    (ha : memoryAccessMaybeNonchildrenOnly b kind cids accTg (off1, sz) tr = some tr')
    (hw : WfTree tr) (hout : ¬ (off1 ≤ offi ∧ offi < off1 + sz))
    (hl : TreeLookup tr' luTg itnew) :
    ∃ itold, TreeLookup tr luTg itold ∧
      let permold := itemLookup itold offi
      let permnew := itemLookup itnew offi
      itold.initp = itnew.initp ∧ itold.iprot = itnew.iprot ∧ permold = permnew := by
  have hs : applyWithinTrees (memoryAccessMaybeNonchildrenOnly b kind cids accTg (off1, sz))
      .xH ((∅ : Trees).insert .xH tr) = some ((∅ : Trees).insert .xH tr') := by
    rw [applyWithinTrees, Std.ExtTreeMap.getElem?_insert_self, Option.bind_some, ha,
      Option.bind_some, insert_insert_same]
  obtain ⟨it, ⟨tr₁, htr₁, hl₁⟩, hp⟩ :=
    apply_trees_access_lookup_outside_rev .xH offi _ _ _ _ _ _ _ _ _ _ _ hs
      (wf_tree_wf_singleton _ hw) (fun h => hout h.2) ⟨_, Std.ExtTreeMap.getElem?_insert_self, hl⟩
  rw [Std.ExtTreeMap.getElem?_insert_self] at htr₁
  cases htr₁
  exact ⟨it, hl₁, hp⟩

-- Repeated bind inversion in the permission laws below. The second bind
-- validates the result without changing the permission.
private theorem validated_access {acc : AccessKind} {rel : RelPos} {isprot : Bool}
    {itmo itmn : LazyPermission} (h : applyAccessPerm acc rel isprot itmo = some itmn) :
    applyAccessPermInner acc rel isprot itmo.perm = some itmn.perm ∧
    itmn.initialized = mostInit itmo.initialized (requiresInit rel) := by
  dsimp only [applyAccessPerm] at h
  obtain ⟨x, hx, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨y, hy, h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  split at hy
  · cases isprot
    · cases hy; exact ⟨hx, rfl⟩
    · cases x <;> cases hy <;> exact ⟨hx, rfl⟩
  · cases hy; exact ⟨hx, rfl⟩

@[rocq_alias simuliris.tree_borrows.tree_access_laws.apply_access_perm_access_remains_disabled]
theorem apply_access_perm_access_remains_disabled (b : Bool) (acc : AccessKind) (rel : RelPos)
    (isprot : Bool) (itmo itmn : LazyPermission)
    (ha : maybeNonChildrenOnly b (applyAccessPerm acc) rel isprot itmo = some itmn)
    (hp : itmo.perm = .disabled) : itmn.perm = .disabled := by
  rcases maybe_non_children_only_effect_or_nop b (applyAccessPerm acc) rel with he|he <;>
    rw [he] at ha
  · have hx := (validated_access ha).1
    rw [hp] at hx
    cases acc <;> cases rel <;> first | exact Option.some.inj hx.symm | cases hx
  · cases ha
    exact hp

@[rocq_alias simuliris.tree_borrows.tree_access_laws.apply_access_perm_read_frozen]
theorem apply_access_perm_read_frozen (b : Bool) (rel : RelPos)
    (isprot : Bool) (itmo itmn : LazyPermission)
    (ha : maybeNonChildrenOnly b (applyAccessPerm .read) rel isprot itmo = some itmn)
    (hp : itmo.perm = .frozen) : itmn.perm = .frozen := by
  rcases maybe_non_children_only_effect_or_nop b (applyAccessPerm .read) rel with he|he <;>
    rw [he] at ha
  · have hx := (validated_access ha).1
    rw [hp] at hx
    cases rel <;> exact Option.some.inj hx.symm
  · cases ha
    exact hp

@[rocq_alias simuliris.tree_borrows.tree_access_laws.apply_access_perm_access_conflicted]
theorem apply_access_perm_access_conflicted (b : Bool) (kk : AccessKind) (rel : RelPos)
    (isprot : Bool) (itmo itmn : LazyPermission) (cc : ResConflicted)
    (ha : maybeNonChildrenOnly b (applyAccessPerm kk) rel isprot itmo = some itmn)
    (hp : itmo.perm = .reserved .conflicted) (hq : itmn.perm = .reserved cc) :
    cc = .conflicted := by
  rcases maybe_non_children_only_effect_or_nop b (applyAccessPerm kk) rel with he|he <;>
    rw [he] at ha
  · have hx := (validated_access ha).1
    rw [hp, hq] at hx
    cases kk <;> cases rel <;> cases isprot <;> cases hx <;> rfl
  · cases ha
    exact Permission.reserved.inj (hq.symm.trans hp)

@[rocq_alias simuliris.tree_borrows.tree_access_laws.apply_access_perm_access_reserved_backwards]
theorem apply_access_perm_access_reserved_backwards (b : Bool) (kk : AccessKind) (rel : RelPos)
    (isprot : Bool) (itmo itmn : LazyPermission) (acc : ResConflicted)
    (ha : maybeNonChildrenOnly b (applyAccessPerm kk) rel isprot itmo = some itmn)
    (hq : itmn.perm = .reserved acc) : ∃ a, itmo.perm = .reserved a := by
  rcases maybe_non_children_only_effect_or_nop b (applyAccessPerm kk) rel with he|he <;>
    rw [he] at ha
  · have hx := (validated_access ha).1
    rw [hq] at hx
    rcases hp : itmo.perm with _|a|_|_|_|_
    all_goals first | exact ⟨_, rfl⟩ | rw [hp] at hx; cases kk <;> cases rel <;> cases isprot <;> cases hx
  · cases ha
    exact ⟨_, hq⟩

@[rocq_alias simuliris.tree_borrows.tree_access_laws.apply_access_perm_access_reserved_im_backwards]
theorem apply_access_perm_access_reserved_im_backwards (b : Bool) (kk : AccessKind) (rel : RelPos)
    (isprot : Bool) (itmo itmn : LazyPermission)
    (ha : maybeNonChildrenOnly b (applyAccessPerm kk) rel isprot itmo = some itmn)
    (hq : itmn.perm = .reservedIM) : itmo.perm = .reservedIM := by
  rcases maybe_non_children_only_effect_or_nop b (applyAccessPerm kk) rel with he|he <;>
    rw [he] at ha
  · have hx := (validated_access ha).1
    rw [hq] at hx
    rcases hp : itmo.perm with _|(_|_)|_|_|_|_
    all_goals first | rfl | rw [hp] at hx; cases kk <;> cases rel <;> cases isprot <;> cases hx
  · cases ha
    exact hq

@[rocq_alias simuliris.tree_borrows.tree_access_laws.apply_access_perm_initialized]
theorem apply_access_perm_initialized (b : Bool) (acc : AccessKind) (rel : RelPos)
    (isprot : Bool) (itmo itmn : LazyPermission)
    (ha : maybeNonChildrenOnly b (applyAccessPerm acc) rel isprot itmo = some itmn)
    (hp : itmo.initialized = .init) : itmn.initialized = .init := by
  rcases maybe_non_children_only_effect_or_nop b (applyAccessPerm acc) rel with he|he <;>
    rw [he] at ha
  · have hx := (validated_access ha).2
    rw [hx, hp]
    rfl
  · cases ha
    exact hp

@[rocq_alias simuliris.tree_borrows.tree_access_laws.rel_dec_concat_cousin]
theorem rel_dec_concat_cousin (tr : Tree Item) (t1 t2 t3 : Tag) (hw : WfTree tr)
    (hu1 : TreeUnique t1 tr) (hu2 : TreeUnique t2 tr) (hu3 : TreeUnique t3 tr) (b : Immediacy)
    (h1 : relDec tr t1 t2 = .foreign .cousin)
    (h2 : relDec tr t2 t3 = .foreign (.parent b)) :
    relDec tr t1 t3 = .foreign .cousin := by
  have hc1 := unique_exists hu1
  have hc2 := unique_exists hu2
  have hc3 := unique_exists hu3
  unfold relDec at h2 ⊢
  split at h2
  · contradiction
  split at h2
  case isFalse => cases h2
  rename_i h23
  split
  · rename_i h31
    unfold relDec at h1
    rw [ite_eq_left (ParentChild_transitive _ _ _ _ h23 h31)] at h1
    contradiction
  split
  · rename_i h13
    exact (cousins_have_disjoint_children _ _ (hw _ hc3) (hw _ hc1) (hw _ hc2) h1 h13 h23).elim
  rfl

@[rocq_alias simuliris.tree_borrows.tree_access_laws.rel_dec_concat_parent]
theorem rel_dec_concat_parent (tr : Tree Item) (t1 t2 t3 : Tag) (_hw : WfTree tr)
    (hu1 : TreeUnique t1 tr) (hu2 : TreeUnique t2 tr) (hu3 : TreeUnique t3 tr)
    (b1 b2 : Immediacy) (h1 : relDec tr t1 t2 = .foreign (.parent b1))
    (h2 : relDec tr t2 t3 = .foreign (.parent b2)) :
    ∃ b3, relDec tr t1 t3 = .foreign (.parent b3) := by
  -- The three membership facts of lines 544–546 precede the case split.
  -- Transitivity alone rules out the contradictory branches.
  have _hc1 := unique_exists hu1
  have _hc2 := unique_exists hu2
  have _hc3 := unique_exists hu3
  unfold relDec at h1 h2 ⊢
  split at h1
  · contradiction
  split at h1
  case isFalse => cases h1
  rename_i hn21 h12
  split at h2
  · contradiction
  split at h2
  case isFalse => cases h2
  rename_i h23
  split
  · rename_i h31
    exact (hn21 (ParentChild_transitive _ _ _ _ h23 h31)).elim
  rw [ite_eq_left (ParentChild_transitive _ _ _ _ h12 h23)]
  exact ⟨_, rfl⟩

@[rocq_alias simuliris.tree_borrows.tree_access_laws.rel_dec_concat_foreign]
theorem rel_dec_concat_foreign (tr : Tree Item) (t1 t2 t3 : Tag) (hw : WfTree tr)
    (hu1 : TreeUnique t1 tr) (hu2 : TreeUnique t2 tr) (hu3 : TreeUnique t3 tr)
    (p1 : ForeignRelPos) (b2 : Immediacy) (h1 : relDec tr t1 t2 = .foreign p1)
    (h2 : relDec tr t2 t3 = .foreign (.parent b2)) :
    ∃ p2, relDec tr t1 t3 = .foreign p2 := by
  cases p1 with
  | parent b1 =>
    obtain ⟨b, hb⟩ := rel_dec_concat_parent tr t1 t2 t3 hw hu1 hu2 hu3 b1 b2 h1 h2
    exact ⟨_, hb⟩
  | cousin => exact ⟨_, rel_dec_concat_cousin tr t1 t2 t3 hw hu1 hu2 hu3 b2 h1 h2⟩

@[rocq_alias simuliris.tree_borrows.tree_access_laws.rel_dec_parent_parent_is_parent]
theorem rel_dec_parent_parent_is_parent (tr : Tree Item) (ttop tmid tbot : Tag) (d1 d2 : Immediacy)
    (fp : ForeignRelPos) (hw : WfTree tr) (hu1 : TreeContains ttop tr) (hu2 : TreeContains tmid tr)
    (hu3 : TreeContains tbot tr) (ht : relDec tr ttop tbot = .foreign (.parent d1))
    (hm : relDec tr tmid tbot = .foreign (.parent d2)) (hf : relDec tr ttop tmid = .foreign fp) :
    ∃ d3, fp = .parent d3 := by
  unfold relDec at ht hm
  split at ht
  · contradiction
  split at ht
  case isFalse => cases ht
  rename_i ht'
  split at hm
  · contradiction
  split at hm
  case isFalse => cases hm
  rename_i hm'
  cases fp
  · exact ⟨_, rfl⟩
  · exact (cousins_have_disjoint_children _ _ (hw _ hu3) (hw _ hu1) (hw _ hu2) hf ht' hm').elim

@[rocq_alias simuliris.tree_borrows.tree_access_laws.priv_loc_access_must_use_same_tag]
theorem priv_loc_access_must_use_same_tag (Mcall : CallMap) (Mₜ Mₛ : TaggedHeap) (Mtag : TagMap)
    (σₜ σₛ : State) (l : Loc) (tprv tacc : Tag) (ak : AccessKind) (off1 : Int) (sz : Nat)
    (_hws : StateWf σₛ) (hwt : StateWf σₜ) (hc : CallSetInterp (TagIsUnq Mtag Mₜ) Mcall σₜ)
    (ht : TagInterp Mtag Mₜ Mₛ σₜ σₛ) (hprv : PrivLoc Mtag Mₜ Mcall tprv l)
    (he : TreesContain tacc σₜ.strs l.1) (hin : off1 ≤ l.2 ∧ l.2 < off1 + sz)
    (ha : (applyWithinTrees (memoryAccess ak σₜ.scs tacc (off1, sz)) l.1 σₜ.strs).isSome) :
    tprv = tacc := by
  obtain ⟨trs', ha⟩ := Option.isSome_iff_exists.mp ha
  obtain ⟨itacc, hacc⟩ := trees_contain_trees_lookup_1 _ _ _ hwt.treeUnq he
  obtain ⟨tk, htk, hhl, hkind⟩ := hprv
  obtain ⟨v, hhl⟩ := Option.isSome_iff_exists.mp hhl
  obtain ⟨_, _, _, htgt, _, _⟩ := ht.1 _ _ htk
  rcases hkind with rfl | ⟨cc, ae, rfl, hcc⟩
  · obtain ⟨⟨_, tr, _, htr, _, _, _, hothers⟩, _⟩ := htgt _ _ hhl trivial
    obtain ⟨tr₀, htr₀, hit⟩ := hacc
    have heq := Option.some.inj (htr.symm.trans htr₀)
    subst tr₀
    exact hothers _ _ hit
  obtain ⟨hccv, _, it, hit, hprot, _, _, _, hnd, _⟩ := callSetInterp_access _ _ _ _ _ _ _ hc hcc
  obtain ⟨⟨it', tr, hit', htr, hi, hactive, hothers⟩, _⟩ :=
    htgt _ _ hhl ⟨it, hit, fun _ => hnd⟩
  obtain ⟨tr₀, htr₀, hit⟩ := hit
  have heq := Option.some.inj (htr.symm.trans htr₀)
  subst tr₀
  have heq' := RandomLemmas.tree_lookup_unique _ _ _ _ hit hit'
  subst it'
  have hpa : ProtectorIsActive it.iprot σₜ.scs := ⟨cc, hprot, hccv⟩
  specialize hactive (fun _ => hpa)
  have hap : (itemLookup it l.2).perm = .active := by
    cases hp : (itemLookup it l.2).perm <;> rw [hp] at hactive <;> first | rfl | contradiction
  obtain ⟨itnew, _, _, hp, hpr⟩ := apply_trees_access_lookup_general false _ _ _ _ _ _ _ _ _ _ _
    ha hwt.treeUnq hin ⟨tr, htr, hit⟩
  rw [treesRelDec, htr, ← hp, decide_eq_true hpa] at hpr
  have hia : itemLookup it l.2 = ⟨.init, .active⟩ := by
    generalize itemLookup it l.2 = lp at hi hap ⊢
    cases lp
    simp only at hi hap
    subst_vars
    rfl
  rw [hia] at hpr
  dsimp only [maybeNonChildrenOnly, Bool.false_eq_true, ite_false, applyAccessPerm] at hpr
  obtain ⟨p, hperm, hpr⟩ := Option.bind_eq_some_iff.mp hpr
  obtain ⟨q, hval, hpr⟩ := Option.bind_eq_some_iff.mp hpr
  cases hr : relDec tr tacc tprv with
  | foreign f =>
    rw [hr] at hperm
    cases ak <;> cases hperm <;> cases hval
  | child c =>
    obtain ⟨tr₁, htr₁, hitacc⟩ := hacc
    have heq₁ := Option.some.inj (htr.symm.trans htr₁)
    subst tr₁
    cases c with
    | this =>
      exact (rel_this_antisym (lookup_implies_contains hitacc) (lookup_implies_contains hit) hr).symm
    | strict d =>
      unfold relDec at hr
      split at hr
      case isFalse => contradiction
      rename_i hpc
      split at hr
      · cases hr
      rcases hpc with heq|hpc
      · exact heq
      have hw := hwt.treeUnq.1 _ _ htr
      have hcont := lookup_implies_contains hit
      obtain ⟨tsw, hs1, hs2⟩ := immediate_sandwich _ _ _ hw (hw _ hcont) hpc
      have hs := Immediate_is_StrictParentChild _ _ _ hs1
      have hsw := contains_child (.inr hs) hcont
      obtain ⟨isw, hd⟩ := wf_tree_tree_item_determined hw _ hsw
      have hlu : TreeLookup tr tsw isw := ⟨hsw, hd⟩
      obtain ⟨_, _, _, _, hasw⟩ := apply_trees_access_lookup_general false _ _ _ _ _ _ _ _ _ _ _
        ha hwt.treeUnq hin ⟨tr, htr, hlu⟩
      rw [treesRelDec, htr] at hasw
      dsimp only [maybeNonChildrenOnly, Bool.false_eq_true, ite_false] at hasw
      rw [relDec, ite_eq_left hs2] at hasw
      have ho := hothers _ _ hlu
      have hn : ¬ ParentChildIn tsw tprv tr :=
        fun h => strict_parent_self_impossible hsw (ParentChild_StrictParentChild h hs)
      rw [relDec, ite_eq_left (show ParentChildIn tprv tsw tr from .inr hs), ite_eq_right hn,
        ite_eq_left hs1] at ho
      obtain ⟨psw, hpsw, hasw⟩ := Option.bind_eq_some_iff.mp hasw
      obtain ⟨qsw, hqsw, hasw⟩ := Option.bind_eq_some_iff.mp hasw
      change (itemLookup isw l.2).perm = .disabled at ho
      rw [ho] at hpsw
      cases ak <;> cases hpsw

@[rocq_alias simuliris.tree_borrows.tree_access_laws.rel_pos_shallow_eq]
def RelPosShallowEq (rp1 rp2 : RelPos) : Prop :=
  match rp1, rp2 with
  | .child _, .child _ | .foreign _, .foreign _ => True
  | _, _ => False

@[rocq_alias simuliris.tree_borrows.tree_access_laws.apply_access_perm_shallow]
theorem apply_access_perm_shallow (ak : AccessKind) (rp1 rp2 : RelPos) (b : Bool)
    (lp : LazyPermission) (h : RelPosShallowEq rp1 rp2) :
    applyAccessPerm ak rp1 b lp = applyAccessPerm ak rp2 b lp := by
  cases rp1 <;> cases rp2 <;> first | contradiction | cases ak <;> rfl

@[rocq_alias simuliris.tree_borrows.tree_access_laws.create_then_access_implies_earlier_access]
theorem create_then_access_implies_earlier_access (tr : Tree Item)
    (ak : AccessKind) (cc : CallId) (cids : CallIdSet)
    (par cld : Tag) (pk : PointerKind) (im : InteriorMut) (rk : RetagKind) (off : Int) (sz : Nat)
    (tr' tr'' : Tree Item) (hw : WfTree tr) (hc : TreeContains par tr) (hn : ¬ TreeContains cld tr)
    (hchild : createChild cids par cld pk im rk cc tr = some tr')
    (hread : memoryAccess ak cids cld (off, sz) tr' = some tr'') :
    (memoryAccess ak cids par (off, sz) tr).isSome := by
  apply (apply_access_success_condition _ _ _ _ (applyAccessPerm ak)).mp
  rw [everyNode_eqv_universal]
  intro it hit
  have he : TreeContains it.itag tr := (existsNode_eqv_existential _ _).mpr ⟨it, hit, rfl⟩
  have _hlu := exists_node_to_tree_lookup tr it hw hit
  dsimp only [itemApplyAccess, permissionsApplyRange']
  refine option_bind_always_some _ _ ?_ (fun _ => rfl)
  apply (mem_apply_range'_success_condition _ _ _).mp
  intro offi hin
  unfold createChild at hchild
  obtain ⟨itnew, hnew, hchild⟩ := Option.bind_eq_some_iff.mp hchild
  cases hchild
  have hall := (apply_access_success_condition _ _ _ _ (applyAccessPerm ak)).mpr
    (Option.isSome_iff_exists.mpr ⟨_, hread⟩)
  have hnode := (everyNode_eqv_universal _ _).mp hall it (insert_preserves_exists _ _ _ _ hit)
  dsimp only [itemApplyAccess, permissionsApplyRange'] at hnode
  obtain ⟨_, hnode⟩ := Option.isSome_iff_exists.mp hnode
  obtain ⟨ps, hps, hnode⟩ := Option.bind_eq_some_iff.mp hnode
  have hp := (mem_apply_range'_success_condition _ _ _).mpr
    (Option.isSome_iff_exists.mpr ⟨_, hps⟩) offi hin
  change (applyAccessPerm ak (relDec tr par it.itag) (decide (ProtectorIsActive it.iprot cids))
    (itemLookup it offi)).isSome
  rw [apply_access_perm_shallow ak _ (relDec (insertChildAt tr itnew (IsTag par)) cld it.itag)]
  · exact hp
  have ht : itnew.itag = cld := new_item_has_tag _ _ _ _ _ _ hnew
  have hpne : cld ≠ par := fun h => hn (h.symm ▸ hc)
  have hine : cld ≠ it.itag := fun h => hn (h.symm ▸ he)
  have hpi : ¬ IsTag par itnew := fun h => hpne (ht.symm.trans h)
  have hii : ¬ IsTag it.itag itnew := fun h => hine (ht.symm.trans h)
  unfold relDec
  by_cases hpc : ParentChildIn it.itag par tr
  · have h1 := (insert_eqv_rel _ _ _ _ (IsTag par) hii hpi).mp hpc
    have h2 := insert_produces_ParentChild _ _ _ tr ht hpne
    rw [ite_eq_left hpc, ite_eq_left (ParentChild_transitive _ _ _ _ h1 h2)]
    trivial
  · rw [ite_eq_right hpc, ite_eq_right (show ¬ ParentChildIn it.itag cld
        (insertChildAt tr itnew (IsTag par)) from ?_)]
    · trivial
    rintro (heq|hs)
    · exact hine heq.symm
    apply hpc
    by_cases hnpc : it.itag = par
    · exact .inl hnpc
    subst cld
    exact .inr (insert_produces_minimal_ParentChild _ _ _ _ hii hpi hnpc hn hs)

@[rocq_alias simuliris.tree_borrows.tree_access_laws.create_then_access_implies_earlier_access_trees]
theorem create_then_access_implies_earlier_access_trees (trs : Trees) (blk : Block)
    (ak : AccessKind) (cc : CallId) (cids : CallIdSet)
    (par cld : Tag) (pk : PointerKind) (im : InteriorMut) (rk : RetagKind) (off : Int) (sz : Nat)
    (trs' trs'' : Trees) (hw : WfTrees trs) (hc : TreesContain par trs blk)
    (hn : ¬ TreesContain cld trs blk)
    (hchild : applyWithinTrees (createChild cids par cld pk im rk cc) blk trs = some trs')
    (hread : applyWithinTrees (memoryAccess ak cids cld (off, sz)) blk trs' = some trs'') :
    (applyWithinTrees (memoryAccess ak cids par (off, sz)) blk trs).isSome := by
  unfold applyWithinTrees at hchild
  obtain ⟨tr, htr, hchild⟩ := Option.bind_eq_some_iff.mp hchild
  obtain ⟨tr', hnew, hchild⟩ := Option.bind_eq_some_iff.mp hchild
  cases hchild
  rw [applyWithinTrees, Std.ExtTreeMap.getElem?_insert_self, Option.bind_some] at hread
  obtain ⟨tr'', hr, hread⟩ := Option.bind_eq_some_iff.mp hread
  rw [applyWithinTrees, htr, Option.bind_some]
  refine option_bind_always_some _ _ ?_ (fun _ => rfl)
  rw [TreesContain, TreesAtBlock, htr] at hc hn
  exact create_then_access_implies_earlier_access _ _ _ _ _ _ _ _ _ _ _ _ _
    (hw.1 _ _ htr) hc hn hnew hr

@[rocq_alias simuliris.tree_borrows.tree_access_laws.local_access_preserves_unchanged_one_tree]
theorem local_access_preserves_unchanged_one_tree (acc : AccessKind) (σ : State) (t : Tag)
    (blk : Block) (offₕ offᵣ : Int) (sc : Value) (sz : Nat) (tr : Tree Item)
    (_hw : StateWf σ) (_hwt : WfTree tr)
    (hlen : sz = 0 ∨ offₕ ≤ offᵣ ∧ offᵣ + sz ≤ offₕ + sc.length)
    (hh : ∀ i : Nat, i < sc.length → σ.shp[(blk, offₕ) +ₗ i]? = sc[i]?)
    (htr : ∃ it, tr = .branch it .empty .empty ∧ RootInvariant blk it σ.shp ∧ t = it.itag) :
    memoryAccess acc σ.scs t (offᵣ, sz) tr = some tr := by
  obtain ⟨it, rfl, ⟨hprot, _, hroot⟩, rfl⟩ := htr
  dsimp only [memoryAccess, memoryAccessMaybeNonchildrenOnly, treeApplyAccess, mapNodes, foldNodes, foldSubtrees, root,
    Function.comp_apply, joinNodes, itemApplyAccess, permissionsApplyRange', memApplyRange']
  rw [mem_apply_locs_id]
  · rfl
  intro offi hin
  obtain ⟨n, rfl⟩ : ∃ n : Nat, offi = offₕ + n := ⟨(offi - offₕ).toNat, by omega⟩
  have hn : n < sc.length := by omega
  specialize hh n hn
  rw [List.getElem?_eq_getElem hn] at hh
  dsimp only [shiftLoc] at hh
  specialize hroot (offₕ + n)
  have hp : it.iperm[offₕ + n]? = some ⟨.init, .active⟩ := by
    split at hroot
    · assumption
    all_goals first | contradiction | rw [hroot] at hh; contradiction
  refine ⟨_, hp, ?_⟩
  rw [hprot, relDec, ite_eq_left (show ParentChildIn it.itag it.itag _ from .inl rfl)]
  cases acc <;> rfl

@[rocq_alias simuliris.tree_borrows.tree_access_laws.local_access_preserves_unchanged]
theorem local_access_preserves_unchanged (acc : AccessKind) (σ : State) (t : Tag)
    (blk : Block) (offₕ offᵣ : Int) (sc : Value) (sz : Nat) (hw : StateWf σ)
    (hlen : sz = 0 ∨ offₕ ≤ offᵣ ∧ offᵣ + sz ≤ offₕ + sc.length)
    (hh : ∀ i : Nat, i < sc.length → σ.shp[(blk, offₕ) +ₗ i]? = sc[i]?)
    (htr : ∃ it, σ.strs[blk]? = some (.branch it .empty .empty) ∧
      RootInvariant blk it σ.shp ∧ t = it.itag) :
    applyWithinTrees (memoryAccess acc σ.scs t (offᵣ, sz)) blk σ.strs = some σ.strs := by
  obtain ⟨it, hl, hit⟩ := htr
  rw [applyWithinTrees, hl, Option.bind_some,
    local_access_preserves_unchanged_one_tree acc σ t blk offₕ offᵣ sc sz _ hw
      (hw.treeUnq.1 _ _ hl) hlen hh ⟨it, rfl, hit⟩, Option.bind_some, insert_id hl]

end Simuliris.TreeBorrows
