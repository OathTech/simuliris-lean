/-
Copyright (c) Iris developers and Simuliris developers
Released under the BSD 3-Clause license as described in LICENSE.
Port of simuliris/theories/tree_borrows/trees_equal/trees_equal_initcall.v at 669e5f6.
-/
module

public import Iris.ProofMode
public import Simuliris.BaseLogic.GenSimProg
public import Simuliris.Simulation.Slsls
public import Simuliris.Simulation.GenLogRel
public import Simuliris.TreeBorrows.Defs
public import Simuliris.TreeBorrows.StepsWf
public import Simuliris.TreeBorrows.TreesEqual.TreesEqualBase

import Iris.BI.Lib.Fractional
import Iris.Instances.Lib.GhostMap
import Simuliris.Simulation.Lifting
import Simuliris.TreeBorrows.TkmapView
import Simuliris.TreeBorrows.StepsProgress
import Simuliris.TreeBorrows.TreesEqual.RandomLemmas

/-! Preservation of tree equality when starting a fresh call. -/

@[expose] public section

namespace Simuliris.TreeBorrows

open Iris.Std.LawfulSet

@[rocq_alias simuliris.tree_borrows.trees_equal.trees_equal_initcall.call_is_active_mono]
theorem call_is_active_mono (C₁ C₂ : CallIdSet) (cid : CallId)
    (hs : C₁ ⊆ C₂) (h : CallIsActive cid C₁) : CallIsActive cid C₂ :=
  hs _ h

@[rocq_alias simuliris.tree_borrows.trees_equal.trees_equal_initcall.protector_is_active_mono]
theorem protector_is_active_mono (C₁ C₂ : CallIdSet) (prot : Option Protector)
    (hs : C₁ ⊆ C₂) (h : ProtectorIsActive prot C₁) : ProtectorIsActive prot C₂ := by
  obtain ⟨c, hc, ha⟩ := h
  exact ⟨c, hc, call_is_active_mono _ _ _ hs ha⟩

@[rocq_alias simuliris.tree_borrows.trees_equal.trees_equal_initcall.pseudo_conflicted_mono]
theorem pseudo_conflicted_mono (C₁ C₂ : CallIdSet) (tr : Tree Item) (tg : Tag) (off : Int)
    (rc : ResConflicted) (hs : C₁ ⊆ C₂) (h : PseudoConflicted C₁ tr tg off rc) :
    PseudoConflicted C₂ tr tg off rc := by
  cases h with
  | conflicted => exact .conflicted
  | cousinInit t it hr hl hp hd hi hc =>
    exact .cousinInit t it hr hl (protector_is_active_mono _ _ _ hs hp) hd hi hc

@[rocq_alias simuliris.tree_borrows.trees_equal.trees_equal_initcall.protector_not_active_extend]
theorem protector_not_active_extend {p c C} (hw : ∀ c' : Nat, ProtectorIsForCall c' p → c' < c)
    (hn : ¬ProtectorIsActive p C) : ¬ProtectorIsActive p (C ∪ {c}) := by
  rintro ⟨cc, hp, ha⟩
  rcases mem_union.mp ha with h|h
  · exact hn ⟨cc, hp, h⟩
  · exact (Nat.ne_of_lt (hw _ hp)) (mem_singleton.mp h)

@[rocq_alias simuliris.tree_borrows.trees_equal.trees_equal_initcall.pseudo_disabled_mono]
theorem pseudo_disabled_mono (C₁ : CallIdSet) (nxtc : CallId) (tr₁ : Tree Item) (tg : Tag) (l : Int)
    (p₁ : Permission) (cid : Option Protector) (h : PseudoDisabled C₁ tr₁ tg l p₁ cid) :
    PseudoDisabled (C₁ ∪ {nxtc}) tr₁ tg l p₁ cid := by
  cases h with
  | disabled => exact .disabled _
  | cousinActive t it _ _ hr hl hp ha him hc =>
    exact .cousinActive t it _ _ hr hl (protector_is_active_mono _ _ _ union_subset_left hp) ha him hc

@[rocq_alias simuliris.tree_borrows.trees_equal.trees_equal_initcall.is_disabled_mono]
theorem is_disabled_mono (C₁ : CallIdSet) (nxtc : CallId) (tr₁ : Tree Item) (tg : Tag) (l : Int)
    (p₁ : LazyPermission) (cid : Option Protector) (h : IsDisabled C₁ tr₁ tg l p₁ cid) :
    IsDisabled (C₁ ∪ {nxtc}) tr₁ tg l p₁ cid := by
  cases h with
  | init => exact .init _
  | pseudo _ _ hp => exact .pseudo _ _ (pseudo_disabled_mono _ _ _ _ _ _ _ hp)

@[rocq_alias simuliris.tree_borrows.trees_equal.trees_equal_initcall.disabled_in_practice_mono]
theorem disabled_in_practice_mono (C₁ : CallIdSet) (nxtc : CallId) (tr₁ : Tree Item)
    (tg tg₂ : Tag) (l : Int) (h : DisabledInPractice C₁ tr₁ tg tg₂ l) :
    DisabledInPractice (C₁ ∪ {nxtc}) tr₁ tg tg₂ l := by
  obtain ⟨it, inc, hr, hl, hd⟩ := h
  exact .parent it inc hr hl (is_disabled_mono _ _ _ _ _ _ _ hd)

@[rocq_alias simuliris.tree_borrows.trees_equal.trees_equal_initcall.disabled_tag_at_mono]
theorem disabled_tag_at_mono (C₁ : CallIdSet) (nxtc : CallId) (tr₁ : Tree Item) (tg : Tag) (l : Int)
    (h : DisabledTagAt C₁ tr₁ tg l) : DisabledTagAt (C₁ ∪ {nxtc}) tr₁ tg l := by
  obtain ⟨w, hw⟩ := h
  exact ⟨w, disabled_in_practice_mono _ _ _ _ _ _ hw⟩

@[rocq_alias simuliris.tree_borrows.trees_equal.trees_equal_initcall.disabled_tag_mono]
theorem disabled_tag_mono (C₁ : CallIdSet) (nxtc : CallId) (trs : Trees) (nxtp : Int) (tg : Tag) (l : Loc)
    (h : DisabledTag C₁ trs nxtp tg l) : DisabledTag (C₁ ∪ {nxtc}) trs nxtp tg l := by
  obtain ⟨ht, hd⟩ := h
  refine ⟨ht, ?_⟩
  cases he : trs[l.1]? with
  | none => trivial
  | some tr =>
    rw [he] at hd
    exact Or.imp_left (disabled_tag_at_mono _ _ _ _ _) hd

@[rocq_alias simuliris.tree_borrows.trees_equal.trees_equal_initcall.perm_eq_up_to_C_mono]
theorem perm_eq_up_to_C_mono (C₁ : CallIdSet) (nxtc : CallId) (tr₁ tr₂ : Tree Item) (tg : Tag)
    (l : Int) (cid : Option Protector) (lp₁ lp₂ : LazyPermission) {d nxtp}
    (hw : ∀ cc, ProtectorIsForCall cc cid → cc < nxtc)
    (_hw₁ : TreeItemsCompatNexts tr₁ nxtp nxtc) (_hw₂ : TreeItemsCompatNexts tr₂ nxtp nxtc)
    (_hu₁ : WfTree tr₁) (_hu₂ : WfTree tr₂)
    (h : PermEqUpToC C₁ tr₁ tr₂ tg l cid d lp₁ lp₂) :
    PermEqUpToC (C₁ ∪ {nxtc}) tr₁ tr₂ tg l cid d lp₁ lp₂ := by
  have hs : C₁ ⊆ C₁ ∪ {nxtc} := union_subset_left
  cases h with
  | refl => exact .refl _
  | pseudo _ _ _ hp h₁ h₂ =>
    exact .pseudo _ _ _ (protector_is_active_mono _ _ _ hs hp)
      (pseudo_conflicted_mono _ _ _ _ _ _ hs h₁) (pseudo_conflicted_mono _ _ _ _ _ _ hs h₂)
  | pseudoPostProt _ _ _ hn => exact .pseudoPostProt _ _ _ (protector_not_active_extend hw hn)
  | pseudoDisabled _ _ h₁ h₂ =>
    exact .pseudoDisabled _ _ (pseudo_disabled_mono _ _ _ _ _ _ _ h₁)
      (pseudo_disabled_mono _ _ _ _ _ _ _ h₂)
  | disabledParent w _ _ h₁ h₂ hi hc =>
    exact .disabledParent w _ _ (disabled_in_practice_mono _ _ _ _ _ _ h₁)
      (disabled_in_practice_mono _ _ _ _ _ _ h₂) hi hc
  | frozenParent _ _ _ w hf => exact .frozenParent _ _ _ w hf
  | directional p₁ p₂ ini hd =>
    apply PermEqUpToC.directional
    cases d <;> cases hd with
    | active hn => exact .active _ (protector_not_active_extend hw hn)
    | resConfl hp => exact .resConfl _ (protector_is_active_mono _ _ _ hs hp)

@[rocq_alias simuliris.tree_borrows.trees_equal.trees_equal_initcall.loc_eq_up_to_C_mono]
theorem loc_eq_up_to_C_mono (C₁ : CallIdSet) (d : Direction) (tr₁ tr₂ : Tree Item) (tg : Tag)
    (it₁ it₂ : Item) (nxtc : CallId) (nxtp : Tag) (l : Int)
    (hw : ItemWf it₁ nxtp nxtc)
    (hw₁ : TreeItemsCompatNexts tr₁ nxtp nxtc) (hw₂ : TreeItemsCompatNexts tr₂ nxtp nxtc)
    (hu₁ : WfTree tr₁) (hu₂ : WfTree tr₂)
    (h : LocEqUpToC C₁ tr₁ tr₂ tg d it₁ it₂ l) :
    LocEqUpToC (C₁ ∪ {nxtc}) tr₁ tr₂ tg d it₁ it₂ l :=
  ⟨h.1, perm_eq_up_to_C_mono _ _ _ _ _ _ _ _ _ hw.cidValid hw₁ hw₂ hu₁ hu₂ h.2⟩

@[rocq_alias simuliris.tree_borrows.trees_equal.trees_equal_initcall.item_eq_up_to_C_mono]
theorem item_eq_up_to_C_mono (C₁ : CallIdSet) (d : Direction) (tr₁ tr₂ : Tree Item) (tg : Tag)
    (it₁ it₂ : Item) (nxtc : CallId) (nxtp : Tag)
    (hw : ItemWf it₁ nxtp nxtc)
    (hw₁ : TreeItemsCompatNexts tr₁ nxtp nxtc) (hw₂ : TreeItemsCompatNexts tr₂ nxtp nxtc)
    (hu₁ : WfTree tr₁) (hu₂ : WfTree tr₂)
    (h : ItemEqUpToC C₁ tr₁ tr₂ tg d it₁ it₂) :
    ItemEqUpToC (C₁ ∪ {nxtc}) tr₁ tr₂ tg d it₁ it₂ :=
  fun l => loc_eq_up_to_C_mono _ _ _ _ _ _ _ _ _ _ hw hw₁ hw₂ hu₁ hu₂ (h l)

@[rocq_alias simuliris.tree_borrows.trees_equal.trees_equal_initcall.tree_equal_mono]
theorem tree_equal_mono (C₁ : CallIdSet) (d : Direction) (tr₁ tr₂ : Tree Item)
    (nxtc : CallId) (nxtp : Tag)
    (hw₁ : TreeItemsCompatNexts tr₁ nxtp nxtc) (hw₂ : TreeItemsCompatNexts tr₂ nxtp nxtc)
    (hu₁ : WfTree tr₁) (hu₂ : WfTree tr₂) (h : TreeEqual C₁ d tr₁ tr₂) :
    TreeEqual (C₁ ∪ {nxtc}) d tr₁ tr₂ := by
  refine ⟨h.1, h.2.1, ?_⟩
  intro tg hc
  obtain ⟨it₁, it₂, hl₁, hl₂, he⟩ := h.2.2 tg hc
  refine ⟨it₁, it₂, hl₁, hl₂, item_eq_up_to_C_mono _ _ _ _ _ _ _ _ _ ?_ hw₁ hw₂ hu₁ hu₂ he⟩
  rw [← tree_lookup_correct_tag hl₁] at hl₁
  exact (everyNode_eqv_universal _ _).mp hw₁ _ (tree_lookup_to_exists_node _ _ _ hl₁)

@[rocq_alias simuliris.tree_borrows.trees_equal.trees_equal_initcall.trees_equal_mono]
theorem trees_equal_mono (C₁ : CallIdSet) (d : Direction) (trs₁ trs₂ : Trees)
    (nxtc : CallId) (nxtp : Tag)
    (hw₁ : TreesCompatNexts trs₁ nxtp nxtc) (hw₂ : TreesCompatNexts trs₂ nxtp nxtc)
    (hu₁ : WfTrees trs₁) (hu₂ : WfTrees trs₂) (h : TreesEqual C₁ d trs₁ trs₂) :
    TreesEqual (C₁ ∪ {nxtc}) d trs₁ trs₂ := by
  intro blk
  specialize h blk
  generalize hl₁ : trs₁[blk]? = x at h ⊢
  generalize hl₂ : trs₂[blk]? = y at h ⊢
  cases h with
  | none => exact .none
  | some he => exact .some (tree_equal_mono _ _ _ _ _ _ (hw₁ _ _ hl₁) (hw₂ _ _ hl₂)
      (hu₁.1 _ _ hl₁) (hu₂.1 _ _ hl₂) he)

end Simuliris.TreeBorrows
