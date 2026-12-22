/-
Copyright (c) Iris developers and Simuliris developers
Released under the BSD 3-Clause license as described in LICENSE.
Port of simuliris/theories/tree_borrows/trees_equal/trees_equal_endcall_law_2.v at 669e5f6.
-/
module

public import Iris.ProofMode
public import Simuliris.BaseLogic.GenSimProg
public import Simuliris.Simulation.Slsls
public import Simuliris.TreeBorrows.Defs
public import Simuliris.TreeBorrows.ClassInstances
public import Simuliris.TreeBorrows.TreesEqual.TreesEqualBase

import Iris.Instances.Lib.GhostMap
import Simuliris.Simulation.Lifting
import Simuliris.TreeBorrows.TkmapView
import Simuliris.TreeBorrows.StepsProgress
import Simuliris.TreeBorrows.StepsInv
import Simuliris.TreeBorrows.TreeAccessLaws
import Simuliris.TreeBorrows.LogicalState
import Simuliris.TreeBorrows.InvAccessors
import Simuliris.TreeBorrows.TreesEqual.RandomLemmas
import Simuliris.TreeBorrows.TreesEqual.TreesEqualPreservedByAccess
import Simuliris.TreeBorrows.TreesEqual.TreesEqualMoreAccess

/-! Matching the protected access schedule on related trees at call end. -/

@[expose] public section

namespace Simuliris.TreeBorrows

open Stdpp GMap Iris.Std Iris.Std.LawfulSet

section Utils
variable (C : CallIdSet)

@[rocq_alias simuliris.tree_borrows.trees_equal.trees_equal_endcall_law_2.parents_not_disabled_child_not_prot_init]
theorem parents_not_disabled_child_not_prot_init (tr : Tree Item) (tg₁ tg₂ : Tag)
    (it₁ it₂ : Item) (off : Int) (hw : WfTree tr) (hh : ProtectedParentsNotDisabled C tr)
    (hl₁ : TreeLookup tr tg₁ it₁) (hl₂ : TreeLookup tr tg₂ it₂) (hpc : ParentChildIn tg₁ tg₂ tr)
    (hp : (itemLookup it₁ off).perm = .disabled) (hi : (itemLookup it₂ off).initialized = .init)
    (hn : (itemLookup it₂ off).perm ≠ .cell) (ha : ProtectorIsActive it₂.iprot C) :
    False := by
  have h := (every_child_ParentChildIn _ _ _ hw (hw tg₁ hl₁.1)).mp (hh tg₁ off)
    it₁ hl₁.2 tg₂ (hw tg₂ hl₂.1) hpc
  have hx := (everyNode_eqv_universal _ _).mp h it₂ (tree_lookup_to_exists_node _ _ _ hl₂)
    (tree_lookup_correct_tag hl₂) hi ha
  exact hx.elim (fun h => h hp) hn

@[rocq_alias simuliris.tree_borrows.trees_equal.trees_equal_endcall_law_2.disabled_in_practice_not_prot_init]
theorem disabled_in_practice_not_prot_init (tr : Tree Item) (tg₁ tg₂ : Tag) (it : Item) (off : Int)
    (hw : WfTree tr) (hc : NoActiveCousins C tr) (hh : ProtectedParentsNotDisabled C tr)
    (hl : TreeLookup tr tg₂ it) (hi : (itemLookup it off).initialized = .init)
    (hn : (itemLookup it off).perm ≠ .cell) (hp : ProtectorIsActive it.iprot C)
    (hd : DisabledInPractice C tr tg₂ tg₁ off) : False := by
  obtain ⟨w, incl, hr, hlw, hd⟩ := hd
  have hpc : ParentChildIn tg₁ tg₂ tr := by
    unfold relDec at hr
    split at hr
    · assumption
    · contradiction
  by_cases he : (itemLookup w off).perm = .disabled
  · exact parents_not_disabled_child_not_prot_init C _ _ _ _ _ _ hw hh hlw hl hpc he hi hn hp
  generalize hx : itemLookup w off = p at hd he
  cases hd with
  | init => exact he rfl
  | pseudo p _ hd =>
    cases hd with
    | disabled => exact he rfl
    | cousinActive tc ic _ _ hr' hlc _ hact _ _ =>
      refine hc _ _ _ _ off hl hlc ?_ (.inr ⟨.inl ⟨hp, hn⟩, hi⟩) (by rw [hact])
      rw [rel_dec_flip2, relDec, ite_eq_right, ite_eq_right]
      · rfl
      · exact fun h => cousins_have_disjoint_children _ _ (hw _ hl.1) (hw _ hlw.1)
          (hw _ hlc.1) hr' hpc h
      · intro h
        have h' := ParentChild_transitive _ _ _ _ hpc h
        unfold relDec at hr'
        rw [ite_eq_left h'] at hr'
        split at hr' <;> cases hr'

@[rocq_alias simuliris.tree_borrows.trees_equal.trees_equal_endcall_law_2.perm_eq_up_to_C_same_cell]
theorem perm_eq_up_to_C_same_cell (d : Direction) (tr₁ tr₂ : Tree Item) (tg : Tag)
    (off : Int) (prot : Option Protector) (it₁ it₂ : Item) (_hw₁ : WfTree tr₁)
    (_hw₂ : WfTree tr₂) (_hl₁ : TreeLookup tr₁ tg it₁) (_hl₂ : TreeLookup tr₂ tg it₂)
    (h : PermEqUpToC C tr₁ tr₂ tg off prot d (itemLookup it₁ off) (itemLookup it₂ off)) :
    (itemLookup it₁ off).perm = .cell ↔ (itemLookup it₂ off).perm = .cell := by
  generalize itemLookup it₁ off = x, itemLookup it₂ off = y at h ⊢
  cases h with
  | pseudoDisabled _ _ h₁ h₂ =>
    cases h₁ <;> cases h₂ <;> constructor <;> intro h <;> contradiction
  | directional p q _ hr => cases d <;> cases hr <;> simp
  | disabledParent _ _ _ _ _ _ hc => exact hc
  | _ => simp

@[rocq_alias simuliris.tree_borrows.trees_equal.trees_equal_endcall_law_2.perm_eq_up_to_C_same_protected_active]
theorem perm_eq_up_to_C_same_protected_active (d : Direction) (tr₁ tr₂ : Tree Item) (tg : Tag)
    (off : Int) (prot : Option Protector) (it₁ it₂ : Item) (ev₁ : Tag) (ev₂ : CallId)
    (hw₁ : WfTree tr₁) (hw₂ : WfTree tr₂)
    (hn₁ : ProtectedParentsNotDisabled C tr₁) (hn₂ : ProtectedParentsNotDisabled C tr₂)
    (hc₁ : NoActiveCousins C tr₁) (hc₂ : NoActiveCousins C tr₂)
    (hi₁ : ItemWf it₁ ev₁ ev₂) (hi₂ : ItemWf it₂ ev₁ ev₂)
    (hl₁ : TreeLookup tr₁ tg it₁) (hl₂ : TreeLookup tr₂ tg it₂)
    (hp₁ : prot = it₁.iprot) (hp₂ : prot = it₂.iprot) (hp : ProtectorIsActive prot C)
    (hnc₁ : (itemLookup it₁ off).perm ≠ .cell) (hnc₂ : (itemLookup it₂ off).perm ≠ .cell)
    (h : PermEqUpToC C tr₁ tr₂ tg off prot d (itemLookup it₁ off) (itemLookup it₂ off)) :
    (itemLookup it₁ off).perm = .active ↔ (itemLookup it₂ off).perm = .active := by
  have ha₁ := item_wf_item_lookup_active _ _ _ off hi₁
  have ha₂ := item_wf_item_lookup_active _ _ _ off hi₂
  generalize hx : itemLookup it₁ off = x, hy : itemLookup it₂ off = y at h ha₁ ha₂ ⊢
  cases h with
  | pseudoDisabled _ _ _ _ =>
    constructor
    · intro h; cases ha₁ h
    · intro h; cases ha₂ h
  | disabledParent w _ _ hd₁ hd₂ _ _ =>
    constructor
    · intro h
      exact (disabled_in_practice_not_prot_init C _ _ _ _ _ hw₁ hc₁ hn₁ hl₁
        (by rw [hx]; exact ha₁ h) hnc₁ (hp₁ ▸ hp) hd₁).elim
    · intro h
      exact (disabled_in_practice_not_prot_init C _ _ _ _ _ hw₂ hc₂ hn₂ hl₂
        (by rw [hy]; exact ha₂ h) hnc₂ (hp₂ ▸ hp) hd₂).elim
  | directional p q _ hr => cases d <;> cases hr <;> first | contradiction | simp
  | _ => simp

@[rocq_alias simuliris.tree_borrows.trees_equal.trees_equal_endcall_law_2.tree_equals_protected_initialized_one]
theorem tree_equals_protected_initialized_one (d : Direction) (tr₁ tr₂ : Tree Item)
    (cid : CallId) (ev₁ : Tag) (ev₂ : CallId)
    (hu₁ : ∀ tg, TreeContains tg tr₁ → TreeUnique tg tr₁)
    (hu₂ : ∀ tg, TreeContains tg tr₂ → TreeUnique tg tr₂)
    (hn₁ : ProtectedParentsNotDisabled C tr₁) (hn₂ : ProtectedParentsNotDisabled C tr₂)
    (hc₁ : NoActiveCousins C tr₁) (hc₂ : NoActiveCousins C tr₂)
    (hi₁ : TreeItemsCompatNexts tr₁ ev₁ ev₂) (hi₂ : TreeItemsCompatNexts tr₂ ev₁ ev₂)
    (hc : cid ∈ C) (he : TreeEqual C d tr₁ tr₂) :
    treeGetAllProtectedTagsInitializedLocs cid tr₁ ⊆
      treeGetAllProtectedTagsInitializedLocs cid tr₂ := by
  rintro ⟨tg, A⟩ hm
  obtain ⟨x, hx, hp, hv⟩ := (tree_all_protected_initialized_elem_of _ _ _ _ hu₁).mp hm
  obtain ⟨y, hy, heq⟩ := tree_equal_transfer_lookup_1 C he hx
  apply (tree_all_protected_initialized_elem_of _ _ _ _ hu₂).mpr
  refine ⟨y, hy, by rw [← item_eq_up_to_C_same_iprot C _ _ _ _ _ _ heq]; exact hp, ?_⟩
  intro z v
  obtain ⟨hpp, he'⟩ := heq z
  have hcell := perm_eq_up_to_C_same_cell C _ _ _ _ _ _ _ _ hu₁ hu₂ hx hy he'
  rw [hv, ← perm_eq_up_to_C_same_init C _ _ _ _ _ _ _ _ he', ne_eq, ne_eq, ← hcell]
  by_cases hn : (itemLookup x z).perm = .cell
  · simp [hn]
  have hw₁ := (everyNode_eqv_universal _ _).mp hi₁ _ (tree_lookup_to_exists_node _ _ _ hx)
  have hw₂ := (everyNode_eqv_universal _ _).mp hi₂ _ (tree_lookup_to_exists_node _ _ _ hy)
  rw [perm_eq_up_to_C_same_protected_active C _ _ _ _ _ _ _ _ _ _ hu₁ hu₂ hn₁ hn₂ hc₁ hc₂
    hw₁ hw₂ hx hy rfl hpp ⟨cid, hp, hc⟩ hn (mt hcell.mpr hn) he']

@[rocq_alias simuliris.tree_borrows.trees_equal.trees_equal_endcall_law_2.tree_equals_protected_initialized]
theorem tree_equals_protected_initialized (d : Direction) (tr₁ tr₂ : Tree Item)
    (cid : CallId) (ev₁ : Tag) (ev₂ : CallId)
    (hu₁ : ∀ tg, TreeContains tg tr₁ → TreeUnique tg tr₁)
    (hu₂ : ∀ tg, TreeContains tg tr₂ → TreeUnique tg tr₂)
    (hn₁ : ProtectedParentsNotDisabled C tr₁) (hn₂ : ProtectedParentsNotDisabled C tr₂)
    (hc₁ : NoActiveCousins C tr₁) (hc₂ : NoActiveCousins C tr₂)
    (hi₁ : TreeItemsCompatNexts tr₁ ev₁ ev₂) (hi₂ : TreeItemsCompatNexts tr₂ ev₁ ev₂)
    (hc : cid ∈ C) (he : TreeEqual C d tr₁ tr₂) :
    treeGetAllProtectedTagsInitializedLocs cid tr₁ =
      treeGetAllProtectedTagsInitializedLocs cid tr₂ := by
  apply LawfulSet.ext
  intro x
  exact ⟨tree_equals_protected_initialized_one C _ _ _ _ _ _ hu₁ hu₂ hn₁ hn₂ hc₁ hc₂ hi₁ hi₂ hc he x,
    tree_equals_protected_initialized_one C _ _ _ _ _ _ hu₂ hu₁ hn₂ hn₁ hc₂ hc₁ hi₂ hi₁ hc
      (tree_equal_sym C _ _ he) x⟩

@[rocq_alias simuliris.tree_borrows.trees_equal.trees_equal_endcall_law_2.tree_equals_access_many_helper_2]
theorem tree_equals_access_many_helper_2 (tg : Tag) (L : GMap Int AccessKind)
    (tr₁ tr₁' tr₂ : Tree Item) (hw₁ : WfTree tr₁) (hw₂ : WfTree tr₂)
    (hi : ParentsMoreInit tr₂) (hn : ProtectedParentsNotDisabled C tr₂)
    (hma₁ : ParentsMoreActive tr₁) (hma₂ : ParentsMoreActive tr₂)
    (hc₁ : NoActiveCousins C tr₁) (hc₂ : NoActiveCousins C tr₂)
    (he : TreeEqual C .forwards tr₁ tr₂)
    (hu : TreeUnique tg tr₁) :
    let fn := fun (tr : Tree Item) =>
      mapFold (fun l acc (t : Option (Tree Item)) =>
        t.bind (memoryAccessNonchildrenOnly acc C tg (l, 1))) (some tr) L
    fn tr₁ = some tr₁' → ∃ tr₂', fn tr₂ = some tr₂' ∧ TreeEqual C .forwards tr₁' tr₂' := by
  dsimp only
  map_fold_weak_ind L as off k L hn' hfirst ih in tr₁'
  · intro h; cases h
    exact ⟨tr₂, by simp [mapFold, FoldCode.enumerate, Std.ExtTreeMap.toList_eq_nil_iff.mpr rfl], he⟩
  intro ha
  obtain ⟨s, hs, ha⟩ := Option.bind_eq_some_iff.mp ha
  obtain ⟨t, ht, he'⟩ := ih _ hs
  rw [hfirst, ht]
  have hu' : TreeUnique tg s := by
    rw [TreeUnique, ← tree_access_many_helper_2 C tg L _ _ _ hs]
    exact hu
  have hw₁' := preserve_tag_count_wf (tree_access_many_helper_2 C tg L) hw₁ hs
  have hw₂' := preserve_tag_count_wf (tree_access_many_helper_2 C tg L) hw₂ ht
  have h₁ := unique_exists hu
  have h₂ := (he.1 _).mp h₁
  have hn₂ := tree_access_many_protected_not_disabled_helper_2 C tg L hw₂ h₂ hi hn ht
  have hi₂ := tree_access_many_more_init_helper_2 C tg L hw₂ h₂ hi ht
  obtain ⟨t', ht'⟩ := Option.isSome_iff_exists.mp
    (tree_equal_allows_more_access_nonchildren_only C (k := k) (r := (off, 1))
      (wf_tree_tree_unique hw₁') (wf_tree_tree_unique hw₂')
      hn₂ hi₂ (fun _ => rfl) he' hu' (Option.isSome_iff_exists.mpr ⟨_, ha⟩))
  refine ⟨t', ht', tree_equal_preserved_by_memory_access_nonchildren_only C
    (wf_tree_tree_unique hw₁') (wf_tree_tree_unique hw₂') ?_ ?_ ?_ ?_ he' (unique_exists hu') ha ht'⟩
  · exact tree_access_many_more_active_helper_2 C tg L hw₁ h₁ hma₁ hs
  · exact tree_access_many_no_cousins_helper_2 C tg L hw₁ h₁ hc₁ hs
  · exact tree_access_many_more_active_helper_2 C tg L hw₂ h₂ hma₂ ht
  · exact tree_access_many_no_cousins_helper_2 C tg L hw₂ h₂ hc₂ ht

@[rocq_alias simuliris.tree_borrows.trees_equal.trees_equal_endcall_law_2.tree_equals_access_many_helper_1]
theorem tree_equals_access_many_helper_1 (E : List (Tag × GMap Int AccessKind))
    (tr₁ tr₁' tr₂ : Tree Item) (hw₁ : WfTree tr₁) (hw₂ : WfTree tr₂)
    (hi : ParentsMoreInit tr₂) (hn : ProtectedParentsNotDisabled C tr₂)
    (hma₁ : ParentsMoreActive tr₁) (hma₂ : ParentsMoreActive tr₂)
    (hc₁ : NoActiveCousins C tr₁) (hc₂ : NoActiveCousins C tr₂)
    (he : TreeEqual C .forwards tr₁ tr₂)
    (hu : ∀ tg A, (tg, A) ∈ E → TreeUnique tg tr₁) :
    let fn := fun (tr : Tree Item) =>
      E.foldr (fun (tg, L) (t : Option (Tree Item)) => t.bind fun t₁ =>
        mapFold (fun l acc (t₂ : Option (Tree Item)) =>
          t₂.bind (memoryAccessNonchildrenOnly acc C tg (l, 1))) (some t₁) L) (some tr)
    fn tr₁ = some tr₁' → ∃ tr₂', fn tr₂ = some tr₂' ∧ TreeEqual C .forwards tr₁' tr₂' := by
  dsimp only
  induction E generalizing tr₁' with
  | nil => intro ha; cases ha; exact ⟨tr₂, rfl, he⟩
  | cons ts E ih =>
    obtain ⟨tg, A⟩ := ts
    dsimp only [List.foldr_cons]
    intro ha
    obtain ⟨s, hs, ha⟩ := Option.bind_eq_some_iff.mp ha
    obtain ⟨t, ht, he'⟩ := ih _ (fun tg L h => hu tg L (.tail _ h)) hs
    rw [ht]
    have h₁ : ∀ tg L, (tg, L) ∈ E → TreeContains tg tr₁ :=
      fun tg L h => unique_exists (hu tg L (.tail _ h))
    have h₂ : ∀ tg L, (tg, L) ∈ E → TreeContains tg tr₂ :=
      fun tg L h => (he.1 tg).mp (h₁ tg L h)
    refine tree_equals_access_many_helper_2 C tg A s tr₁' t
      (preserve_tag_count_wf (tree_access_many_helper_1 C E) hw₁ hs)
      (preserve_tag_count_wf (tree_access_many_helper_1 C E) hw₂ ht)
      (tree_access_many_more_init_helper_1 C E hw₂ h₂ hi ht)
      (tree_access_many_protected_not_disabled_helper_1 C E hw₂ h₂ hi hn ht)
      (tree_access_many_more_active_helper_1 C E hw₁ h₁ hma₁ hs)
      (tree_access_many_more_active_helper_1 C E hw₂ h₂ hma₂ ht)
      (tree_access_many_no_cousins_helper_1 C E hw₁ h₁ hc₁ hs)
      (tree_access_many_no_cousins_helper_1 C E hw₂ h₂ hc₂ ht) he' ?_ ha
    rw [TreeUnique, ← tree_access_many_helper_1 C E _ _ _ hs]
    exact hu _ A (.head _)

@[rocq_alias simuliris.tree_borrows.trees_equal.trees_equal_endcall_law_2.tree_equals_access_all_protected_initialized']
theorem tree_equals_access_all_protected_initialized' (tr₁ tr₁' tr₂ : Tree Item)
    (cid : CallId) (ev₁ : Tag) (ev₂ : CallId)
    (hw₁ : WfTree tr₁) (hw₂ : WfTree tr₂)
    (hi₂ : ParentsMoreInit tr₂)
    (hma₁ : ParentsMoreActive tr₁) (hma₂ : ParentsMoreActive tr₂)
    (hn₁ : ProtectedParentsNotDisabled C tr₁) (hn₂ : ProtectedParentsNotDisabled C tr₂)
    (hc₁ : NoActiveCousins C tr₁) (hc₂ : NoActiveCousins C tr₂)
    (hcompat₁ : TreeItemsCompatNexts tr₁ ev₁ ev₂) (hcompat₂ : TreeItemsCompatNexts tr₂ ev₁ ev₂)
    (hc : cid ∈ C) (he : TreeEqual C .forwards tr₁ tr₂)
    (ha : treeAccessAllProtectedInitialized C cid tr₁ = some tr₁') :
    ∃ tr₂', treeAccessAllProtectedInitialized C cid tr₂ = some tr₂' ∧ TreeEqual C .forwards tr₁' tr₂' := by
  have heq := tree_equals_protected_initialized C _ _ _ _ _ _
    (wf_tree_tree_unique hw₁) (wf_tree_tree_unique hw₂) hn₁ hn₂ hc₁ hc₂
    hcompat₁ hcompat₂ hc he
  unfold treeAccessAllProtectedInitialized
  rw [← heq]
  refine tree_equals_access_many_helper_1 C (FoldCode.enumerate FoldCode.code (treeGetAllProtectedTagsInitializedLocs cid tr₁).toList)
    _ _ _ hw₁ hw₂ hi₂ hn₂ hma₁ hma₂ hc₁ hc₂ he ?_ ha
  intro tg A hm
  obtain ⟨a, hl, _⟩ := (tree_all_protected_initialized_elem_of _ _ _ _ hw₁).mp
    (Std.ExtTreeSet.mem_toList.mp ((FoldCode.perm _ _).mem_iff.mp hm))
  exact wf_tree_tree_unique hw₁ _ (lookup_implies_contains hl)

@[rocq_alias simuliris.tree_borrows.trees_equal.trees_equal_endcall_law_2.trees_equal_access_all_protected_initialized]
theorem trees_equal_access_all_protected_initialized (trs₁ trs₁' trs₂ : Trees)
    (cid : CallId) (ev₁ : Tag) (ev₂ : CallId)
    (hw₁ : WfTrees trs₁) (hw₂ : WfTrees trs₂)
    (hi₂ : EachTreeParentsMoreInit trs₂)
    (hma₁ : EachTreeParentsMoreActive trs₁) (hma₂ : EachTreeParentsMoreActive trs₂)
    (hn₁ : EachTreeProtectedParentsNotDisabled C trs₁) (hn₂ : EachTreeProtectedParentsNotDisabled C trs₂)
    (hc₁ : EachTreeNoActiveCousins C trs₁) (hc₂ : EachTreeNoActiveCousins C trs₂)
    (hcompat₁ : TreesCompatNexts trs₁ ev₁ ev₂) (hcompat₂ : TreesCompatNexts trs₂ ev₁ ev₂)
    (hc : cid ∈ C) (he : TreesEqual C .forwards trs₁ trs₂)
    (ha : treesAccessAllProtectedInitialized C cid trs₁ = some trs₁') :
    ∃ trs₂', treesAccessAllProtectedInitialized C cid trs₂ = some trs₂' ∧ TreesEqual C .forwards trs₁' trs₂' := by
  have hp := trees_access_all_protected_initialized_pointwise_1 ha
  have hstep := fun b s s' t (hs : trs₁[b]? = some s) (ht : trs₂[b]? = some t) =>
    tree_equals_access_all_protected_initialized' C s s' t cid ev₁ ev₂
      (hw₁.1 _ _ hs) (hw₂.1 _ _ ht) (hi₂ _ _ ht) (hma₁ _ _ hs) (hma₂ _ _ ht)
      (hn₁ _ _ hs) (hn₂ _ _ ht) (hc₁ _ _ hs) (hc₂ _ _ ht)
      (hcompat₁ _ _ hs) (hcompat₂ _ _ ht) hc
  obtain ⟨trs₂', ht⟩ := trees_access_all_protected_initialized_pointwise_2
      (C := C) (cid := cid) (trs := trs₂) (by
    intro b t ht
    have he' := he b
    rw [ht] at he'
    generalize hs : trs₁[b]? = x at he'
    obtain @⟨s, _, h⟩ := he'
    obtain ⟨s', _, hs'⟩ := (hp b).1 s hs
    obtain ⟨t', ht', _⟩ := hstep _ _ _ _ hs ht h hs'
    exact ⟨_, ht'⟩)
  refine ⟨trs₂', ht, ?_⟩
  intro b
  obtain ⟨hs₁, hs₂⟩ := hp b
  obtain ⟨ht₁, ht₂⟩ := trees_access_all_protected_initialized_pointwise_1 ht b
  specialize he b
  generalize hs : trs₁[b]? = x at he
  generalize ht : trs₂[b]? = y at he
  cases he with
  | none =>
    rw [hs₂ hs, ht₂ ht]
    exact .none
  | some he =>
    obtain ⟨s', hls, hs'⟩ := hs₁ _ hs
    obtain ⟨t', hlt, ht'⟩ := ht₁ _ ht
    rw [hls, hlt]
    obtain ⟨u, hu, he'⟩ := hstep _ _ _ _ hs ht he hs'
    rw [ht'] at hu
    cases hu
    exact .some he'

@[rocq_alias simuliris.tree_borrows.trees_equal.trees_equal_endcall_law_2.disabled_tag_at_access_many_helper_2]
theorem disabled_tag_at_access_many_helper_2 (L : GMap Int AccessKind)
    (tr tr' : Tree Item) (tg acc : Tag) (l : Int) :
    DisabledTagAt C tr tg l → TreeContains acc tr → WfTree tr →
    let fn := fun (tr : Tree Item) =>
      mapFold (fun l k (t : Option (Tree Item)) =>
        t.bind (memoryAccessNonchildrenOnly k C acc (l, 1))) (some tr) L
    fn tr = some tr' → DisabledTagAt C tr' tg l := by
  dsimp only
  map_fold_weak_ind L as off k L hn _ ih in tr'
  · intro hd _ _ h; cases h; exact hd
  intro hd hc hw ha
  obtain ⟨mid, hm, ha⟩ := Option.bind_eq_some_iff.mp ha
  have h := tree_access_many_helper_2 C acc L
  exact disabled_tag_at_tree_apply_access_irreversible C (b := true) (k := k) (r := (off, 1))
    (ih _ hd hc hw hm) (preserve_tag_count_contains h hc hm) (preserve_tag_count_wf h hw hm) ha

@[rocq_alias simuliris.tree_borrows.trees_equal.trees_equal_endcall_law_2.disabled_tag_at_access_many_helper_1]
theorem disabled_tag_at_access_many_helper_1 (E : List (Tag × GMap Int AccessKind))
    (tr tr' : Tree Item) (tg : Tag) (l : Int) :
    DisabledTagAt C tr tg l → WfTree tr → (∀ tg A, (tg, A) ∈ E → TreeContains tg tr) →
    let fn := fun (tr : Tree Item) =>
      E.foldr (fun (tg, L) (t : Option (Tree Item)) => t.bind fun t₁ =>
        mapFold (fun l acc (t₂ : Option (Tree Item)) =>
          t₂.bind (memoryAccessNonchildrenOnly acc C tg (l, 1))) (some t₁) L) (some tr)
    fn tr = some tr' → DisabledTagAt C tr' tg l := by
  dsimp only
  induction E generalizing tr' with
  | nil => intro hd _ _ ha; cases ha; exact hd
  | cons ts E ih =>
    obtain ⟨acc, A⟩ := ts
    intro hd hw hc ha
    dsimp only [List.foldr_cons] at ha
    obtain ⟨mid, hm, ha⟩ := Option.bind_eq_some_iff.mp ha
    have h := tree_access_many_helper_1 C E
    exact disabled_tag_at_access_many_helper_2 C A mid tr' tg acc l
      (ih _ hd hw (fun t L h => hc t L (.tail _ h)) hm)
      (preserve_tag_count_contains h (hc _ A (.head _)) hm) (preserve_tag_count_wf h hw hm) ha

@[rocq_alias simuliris.tree_borrows.trees_equal.trees_equal_endcall_law_2.disabled_tag_at_access_all_protected_initialized]
theorem disabled_tag_at_access_all_protected_initialized (cid : CallId)
    (tr tr' : Tree Item) (tg : Tag) (l : Int) (hd : DisabledTagAt C tr tg l) (hw : WfTree tr)
    (ha : treeAccessAllProtectedInitialized C cid tr = some tr') : DisabledTagAt C tr' tg l := by
  refine disabled_tag_at_access_many_helper_1 C (FoldCode.enumerate FoldCode.code (treeGetAllProtectedTagsInitializedLocs cid tr).toList)
    tr tr' tg l hd hw ?_ ha
  intro t A hm
  obtain ⟨a, hl, _⟩ := (tree_all_protected_initialized_elem_of _ _ _ _ hw).mp
    (Std.ExtTreeSet.mem_toList.mp ((FoldCode.perm _ _).mem_iff.mp hm))
  exact hl.1

@[rocq_alias simuliris.tree_borrows.trees_equal.trees_equal_endcall_law_2.disabled_tag_access_all_protected_initialized]
theorem disabled_tag_access_all_protected_initialized (cid : CallId) (nxtp : Int)
    (trs trs' : Trees) (tg : Tag) (l : Loc) (hd : DisabledTag C trs nxtp tg l) (hw : WfTrees trs)
    (ha : treesAccessAllProtectedInitialized C cid trs = some trs') :
    DisabledTag C trs' nxtp tg l := by
  obtain ⟨h₁, h₂⟩ := trees_access_all_protected_initialized_pointwise_1 ha l.1
  obtain ⟨hv, hd⟩ := hd
  refine ⟨hv, ?_⟩
  cases hl : trs[l.1]? with
  | none => rw [h₂ hl]; trivial
  | some tr =>
    obtain ⟨tr', hl', ha'⟩ := h₁ _ hl
    rw [hl']
    rw [hl] at hd
    exact hd.imp (fun h => disabled_tag_at_access_all_protected_initialized C cid _ _ _ _ h
      (hw.1 _ _ hl) ha') (fun h hc => h (preserve_tag_count_contains_2
        (tree_access_all_protected_initialized_tag_count C cid) hc ha'))

end Utils
end Simuliris.TreeBorrows
