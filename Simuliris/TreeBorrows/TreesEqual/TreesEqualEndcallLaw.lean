/-
Copyright (c) Iris developers and Simuliris developers
Released under the BSD 3-Clause license as described in LICENSE.
Port of simuliris/theories/tree_borrows/trees_equal/trees_equal_endcall_law.v at 669e5f6.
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

/-! The accesses at call end turn pseudo-conflicts and pseudo-disabling into concrete permissions. -/

@[expose] public section

namespace Simuliris.TreeBorrows

open Stdpp GMap Iris.Std Iris.Std.LawfulSet

@[rocq_alias simuliris.tree_borrows.trees_equal.trees_equal_endcall_law.is_pseudo_conflicted_by_in']
def IsPseudoConflictedByIn' (C : CallIdSet) (tr : Tree Item) (tg tc : Tag) (it : Item)
    (L : GMap Int AccessKind) (acc : ResConflicted) : Prop :=
  TreeLookup tr tg it ∧ ProtectorIsActive it.iprot C ∧ relDec tr tg tc = .foreign .cousin ∧
    ∃ ic l, l ∈ dom L ∧ TreeLookup tr tc ic ∧ (itemLookup it l).perm = .reserved acc

@[rocq_alias simuliris.tree_borrows.trees_equal.trees_equal_endcall_law.is_pseudo_conflicted_by_in]
def IsPseudoConflictedByIn (C : CallIdSet) (tr : Tree Item) (tg : Tag) (it : Item)
    (S : GSet (Tag × GMap Int AccessKind)) (acc : ResConflicted) : Prop :=
  ∃ tc L, (tc, L) ∈ S ∧ IsPseudoConflictedByIn' C tr tg tc it L acc

@[rocq_alias simuliris.tree_borrows.trees_equal.trees_equal_endcall_law.is_pseudo_disabled_by_in']
def IsPseudoDisabledByIn' (C : CallIdSet) (tr : Tree Item) (tg tc : Tag) (it : Item)
    (L : GMap Int AccessKind) (lp : Permission) : Prop :=
  TreeLookup tr tg it ∧ relDec tr tg tc = .foreign .cousin ∧
    ∃ ic, ∃ l : Int, L[l]? = some .write ∧ TreeLookup tr tc ic ∧
      ProtectorIsActive ic.iprot C ∧ itemLookup ic l = ⟨.init, .active⟩ ∧
      itemLookup it l = ⟨.lazy, lp⟩ ∧ lp ≠ .reservedIM ∧ lp ≠ .cell

@[rocq_alias simuliris.tree_borrows.trees_equal.trees_equal_endcall_law.is_pseudo_disabled_by_in]
def IsPseudoDisabledByIn (C : CallIdSet) (tr : Tree Item) (tg : Tag) (it : Item)
    (S : GSet (Tag × GMap Int AccessKind)) (lp : Permission) : Prop :=
  ∃ tc L, (tc, L) ∈ S ∧ IsPseudoDisabledByIn' C tr tg tc it L lp

@[rocq_alias simuliris.tree_borrows.trees_equal.trees_equal_endcall_law.tree_access_many_pseudo_confl_helper_2_pers]
theorem tree_access_many_pseudo_confl_helper_2_pers (C : CallIdSet) (tg : Tag)
    (L : GMap Int AccessKind) (tr tr' : Tree Item) (S : GSet (Tag × GMap Int AccessKind))
    (hw : WfTree tr) (_hu : TreeUnique tg tr) :
    let fn := fun (L : GMap Int AccessKind) (tr : Tree Item) =>
      mapFold (fun l acc (t : Option (Tree Item)) =>
        t.bind (memoryAccessNonchildrenOnly acc C tg (l, 1))) (some tr) L
    fn L tr = some tr' →
    (∀ t it p, IsPseudoConflictedByIn C tr t it S p → p = .conflicted) →
    ∀ t it p, IsPseudoConflictedByIn C tr' t it S p → p = .conflicted := by
  intro fn ha hold
  revert ha
  dsimp only [fn]
  map_fold_weak_ind L as off v L hn _ ih in tr'
  · intro he; cases he; exact hold
  intro ha
  obtain ⟨mid, hm, ha⟩ := Option.bind_eq_some_iff.mp ha
  specialize ih _ hm
  rintro t it p ⟨tc, A, hA, hl, hp, hr, ic, l, hm', hlc, hv⟩
  have hw' := preserve_tag_count_wf (tree_access_many_helper_2 C tg L) hw hm
  rw [← access_same_rel_dec ha] at hr
  by_cases he : l = off
  · subst l
    have hin : off ≤ off ∧ off < off + ((1 : Nat) : Int) := by omega
    obtain ⟨it', hl', _, hp', hs⟩ := tree_access_lookup_general_rev _ _ _ _ _ _ _ _ _ _ true ha hw' hin hl
    obtain ⟨ic', hlc', _, hpc', hs'⟩ := tree_access_lookup_general_rev _ _ _ _ _ _ _ _ _ _ true ha hw' hin hlc
    obtain ⟨a, hv'⟩ := apply_access_perm_access_reserved_backwards _ _ _ _ _ _ _ hs hv
    have he := ih _ _ _ ⟨tc, A, hA, hl', by rw [hp']; exact hp, hr, ic', off, hm', hlc', hv'⟩
    subst a
    exact apply_access_perm_access_conflicted _ _ _ _ _ _ _ hs hv' hv
  · have hout : ¬(off ≤ l ∧ l < off + ((1 : Nat) : Int)) := by omega
    obtain ⟨it', hl', _, hp', hs⟩ := tree_access_lookup_outside_rev _ _ _ _ _ _ _ _ _ _ true ha hw' hout hl
    obtain ⟨ic', hlc', _, hpc', hs'⟩ := tree_access_lookup_outside_rev _ _ _ _ _ _ _ _ _ _ true ha hw' hout hlc
    exact ih _ _ _ ⟨tc, A, hA, hl', by rw [hp']; exact hp, hr, ic', l, hm', hlc',
      by rw [hs]; exact hv⟩

private theorem lazy_after_write (b : Bool) (before : LazyPermission) (p : Permission)
    (h : maybeNonChildrenOnly true (applyAccessPerm .write) (.foreign .cousin) b before =
      some ⟨.lazy, p⟩) (him : p ≠ .reservedIM) (hcell : p ≠ .cell) : p = .disabled := by
  rw [maybe_non_children_only_no_effect _ _ _ _ _ (by intro i he; cases he)] at h
  rcases before with ⟨(_|_), _|(_|_)|_|_|_|_⟩ <;> cases b <;>
    simp [applyAccessPerm, applyAccessPermInner, mostInit, requiresInit] at h <;> subst p <;> first | rfl | contradiction

private theorem active_before_access (k : AccessKind) (tr : Tree Item) (tg tc : Tag)
    (before : LazyPermission) (hn : before ≠ ⟨.lazy, .active⟩)
    (hs : maybeNonChildrenOnly true (applyAccessPerm k) (relDec tr tg tc) true before =
      some ⟨.init, .active⟩) :
    (ParentChildIn tc tg tr ∧ k = .write) ∨ before = ⟨.init, .active⟩ := by
  rcases maybe_non_children_only_effect_or_nop_strong true (applyAccessPerm k)
      (relDec tr tg tc) with he|he
  · rw [(he true before).1] at hs
    unfold relDec at hs
    split at hs
    · cases k
      · rcases before with ⟨(_|_), _|(_|_)|_|_|_|_⟩ <;>
          first | exact .inr rfl | contradiction | cases hs
      · exact .inl ⟨by assumption, rfl⟩
    · cases k <;> rcases before with ⟨(_|_), _|(_|_)|_|_|_|_⟩ <;>
        first | exact .inr rfl | contradiction | cases hs
  · rw [(he true before).1] at hs
    exact .inr (Option.some.inj hs)

private theorem not_im_or_cell_before_access (k : AccessKind) (r : RelPos) (b : Bool)
    (q p : Permission)
    (hs : maybeNonChildrenOnly true (applyAccessPerm k) r b ⟨.lazy, q⟩ =
      some ⟨.lazy, p⟩)
    (hno : b = true → q = .reservedIM → False)
    (him : p ≠ .reservedIM) (hcell : p ≠ .cell) : q ≠ .reservedIM ∧ q ≠ .cell := by
  rcases maybe_non_children_only_effect_or_nop_strong true (applyAccessPerm k) r with hf|hf
  · rw [(hf _ _).1] at hs
    constructor <;> intro he <;> subst q <;> cases k <;> cases r <;> cases b <;>
      first | exact hno rfl rfl | simp [applyAccessPerm, applyAccessPermInner,
        mostInit, requiresInit] at hs; subst p; contradiction | cases hs
  · rw [(hf _ _).1] at hs
    have he := Option.some.inj hs
    cases he
    exact ⟨him, hcell⟩

@[rocq_alias simuliris.tree_borrows.trees_equal.trees_equal_endcall_law.tree_access_many_pseudo_dis_helper_2_pers]
theorem tree_access_many_pseudo_dis_helper_2_pers (C : CallIdSet) (tg : Tag)
    (L : GMap Int AccessKind) (tr tr' : Tree Item) (S : GSet (Tag × GMap Int AccessKind))
    (nxtp : Tag) (nxtc : CallId) (hw : WfTree tr) (hu : TreeUnique tg tr)
    (hcompat : TreeItemsCompatNexts tr nxtp nxtc) :
    let fn := fun (L : GMap Int AccessKind) (tr : Tree Item) =>
      mapFold (fun l acc (t : Option (Tree Item)) =>
        t.bind (memoryAccessNonchildrenOnly acc C tg (l, 1))) (some tr) L
    fn L tr = some tr' →
    (∀ t it p, IsPseudoDisabledByIn C tr t it S p → p = .disabled) →
    ∀ t it p, IsPseudoDisabledByIn C tr' t it S p → p = .disabled := by
  intro fn ha hold
  revert ha
  dsimp only [fn]
  map_fold_weak_ind L as off v L hn _ ih in tr'
  · intro he; cases he; exact hold
  intro ha
  obtain ⟨mid, hm, ha⟩ := Option.bind_eq_some_iff.mp ha
  specialize ih _ hm
  rintro t it p ⟨tc, A, hA, hl, hr, ic, l, hm', hlc, hpc, hac, hv, him, hcell⟩
  have hu' : TreeUnique tg mid := by
    rw [TreeUnique, ← tree_access_many_helper_2 C tg L _ _ _ hm]
    exact hu
  have hw' := preserve_tag_count_wf (tree_access_many_helper_2 C tg L) hw hm
  have hcomp := tree_access_many_compat_nexts_helper_2 C tg L nxtp nxtc _ _ hcompat hm
  rw [← access_same_rel_dec ha] at hr
  by_cases he : l = off
  · subst l
    have hin : off ≤ off ∧ off < off + ((1 : Nat) : Int) := by omega
    obtain ⟨it', hl', _, hp', hs⟩ := tree_access_lookup_general_rev _ _ _ _ _ _ _ _ _ _ true ha hw' hin hl
    obtain ⟨ic', hlc', _, hpc', hs'⟩ := tree_access_lookup_general_rev _ _ _ _ _ _ _ _ _ _ true ha hw' hin hlc
    rw [decide_eq_true hpc, hac] at hs'
    have hno : itemLookup ic' off ≠ ⟨.lazy, .active⟩ := by
      intro he
      have hi := (everyNode_eqv_universal _ _).mp hcomp _ (tree_lookup_to_exists_node _ _ _ hlc')
      unfold itemLookup at he
      cases hx : ic'.iperm[off]? with
      | none =>
        rw [hx, Option.getD_none] at he
        exact hi.defaultPermValid (congrArg LazyPermission.perm he)
      | some a =>
        rw [hx, Option.getD_some] at he
        subst a
        cases hi.permsValid _ _ hx rfl
    have hnoIM : ProtectorIsActive it.iprot C → (itemLookup it' off).perm = .reservedIM → False := by
      rw [← hp']
      rintro ⟨c, hc, _⟩
      have hi := (everyNode_eqv_universal _ _).mp hcomp _ (tree_lookup_to_exists_node _ _ _ hl')
      apply hi.permsReservedIMProtected _ off
      cases he : it'.iprot with
      | some => rfl
      | none => rw [he] at hc; cases hc
    rw [hv] at hs
    rcases active_before_access _ _ _ _ _ hno hs' with ⟨hpc', rfl⟩|hact
    · have hr' : relDec mid tg t = .foreign .cousin := by
        unfold relDec
        rw [ite_eq_right (fun h => cousins_have_disjoint_children _ _ hu' (hw' _ hl'.1)
          (hw' _ hlc'.1) hr h hpc')]
        rw [ite_eq_right]
        intro h
        have h' := ParentChild_transitive _ _ _ _ hpc' h
        unfold relDec at hr
        rw [ite_eq_left h'] at hr
        cases hr
      rw [hr'] at hs
      exact lazy_after_write _ _ _ hs him hcell
    · cases he : itemLookup it' off with
      | mk ini q =>
        rw [he] at hs hnoIM
        cases ini with
        | init => cases apply_access_perm_initialized _ _ _ _ _ _ hs rfl
        | lazy =>
          obtain ⟨hne, hncell⟩ := not_im_or_cell_before_access _ _ _ _ _ hs
            (fun hb => hnoIM (of_decide_eq_true hb)) him hcell
          have hq := ih _ _ _ ⟨tc, A, hA, hl', hr, ic', off, hm', hlc',
            by rw [hpc']; exact hpc, hact, he, hne, hncell⟩
          subst q
          exact apply_access_perm_access_remains_disabled _ _ _ _ _ _ hs rfl
  · have hout : ¬(off ≤ l ∧ l < off + ((1 : Nat) : Int)) := by omega
    obtain ⟨it', hl', _, hp', hs⟩ := tree_access_lookup_outside_rev _ _ _ _ _ _ _ _ _ _ true ha hw' hout hl
    obtain ⟨ic', hlc', _, hpc', hs'⟩ := tree_access_lookup_outside_rev _ _ _ _ _ _ _ _ _ _ true ha hw' hout hlc
    exact ih _ _ _ ⟨tc, A, hA, hl', hr, ic', l, hm', hlc', by rw [hpc']; exact hpc,
      hs'.trans hac, hs.trans hv, him, hcell⟩

@[rocq_alias simuliris.tree_borrows.trees_equal.trees_equal_endcall_law.tree_access_many_pseudo_confl_helper_2_news]
theorem tree_access_many_pseudo_confl_helper_2_news (C : CallIdSet) (tg : Tag)
    (L : GMap Int AccessKind) (tr tr' : Tree Item)
    (hw : WfTree tr) (_hu : TreeUnique tg tr) :
    let fn := fun (L : GMap Int AccessKind) (tr : Tree Item) =>
      mapFold (fun l acc (t : Option (Tree Item)) =>
        t.bind (memoryAccessNonchildrenOnly acc C tg (l, 1))) (some tr) L
    fn L tr = some tr' →
    ∀ t it p, IsPseudoConflictedByIn' C tr' t tg it L p → p = .conflicted := by
  intro fn ha
  revert ha
  dsimp only [fn]
  map_fold_weak_ind L as off v L hn _ ih in tr'
  · rintro ha t it p ⟨_, _, _, _, l, hm, _⟩
    rw [mem_dom] at hm; simp at hm
  intro ha
  obtain ⟨mid, hm, ha⟩ := Option.bind_eq_some_iff.mp ha
  specialize ih _ hm
  rintro t it p ⟨hl, hp, hr, ic, l, hm', hlc, hv⟩
  have hw' := preserve_tag_count_wf (tree_access_many_helper_2 C tg L) hw hm
  rw [← access_same_rel_dec ha] at hr
  by_cases he : l = off
  · subst l
    have hin : off ≤ off ∧ off < off + ((1 : Nat) : Int) := by omega
    obtain ⟨it', hl', _, hp', hs⟩ := tree_access_lookup_general_rev _ _ _ _ _ _ _ _ _ _ true ha hw' hin hl
    obtain ⟨ic', hlc', _, hpc', hs'⟩ := tree_access_lookup_general_rev _ _ _ _ _ _ _ _ _ _ true ha hw' hin hlc
    rw [rel_dec_flip2, hr] at hs
    obtain ⟨a, hv'⟩ := apply_access_perm_access_reserved_backwards _ _ _ _ _ _ _ hs hv
    rw [decide_eq_true hp] at hs
    simp only [maybeNonChildrenOnly, nonchildrenOnly, relPosInv, ↓reduceIte,
      applyAccessPerm, applyAccessPermInner, hv'] at hs
    cases v <;> cases a <;> cases hi : (itemLookup it' off).initialized <;>
      simp [hi, requiresInit, mostInit] at hs <;>
      rw [← hs] at hv <;> cases hv <;> rfl
  · have hout : ¬(off ≤ l ∧ l < off + ((1 : Nat) : Int)) := by omega
    obtain ⟨it', hl', _, hp', hs⟩ := tree_access_lookup_outside_rev _ _ _ _ _ _ _ _ _ _ true ha hw' hout hl
    obtain ⟨ic', hlc', _, hpc', hs'⟩ := tree_access_lookup_outside_rev _ _ _ _ _ _ _ _ _ _ true ha hw' hout hlc
    rw [mem_dom, lookup_insert_ne he, ← mem_dom] at hm'
    exact ih _ _ _ ⟨hl', by rw [hp']; exact hp, hr, ic', l, hm', hlc',
      by rw [hs]; exact hv⟩

@[rocq_alias simuliris.tree_borrows.trees_equal.trees_equal_endcall_law.tree_access_many_pseudo_dis_helper_2_news]
theorem tree_access_many_pseudo_dis_helper_2_news (C : CallIdSet) (tg : Tag)
    (L : GMap Int AccessKind) (tr tr' : Tree Item)
    (hw : WfTree tr) (_hu : TreeUnique tg tr) :
    let fn := fun (L : GMap Int AccessKind) (tr : Tree Item) =>
      mapFold (fun l acc (t : Option (Tree Item)) =>
        t.bind (memoryAccessNonchildrenOnly acc C tg (l, 1))) (some tr) L
    fn L tr = some tr' →
    ∀ t it p, IsPseudoDisabledByIn' C tr' t tg it L p → p = .disabled := by
  intro fn ha
  revert ha
  dsimp only [fn]
  map_fold_weak_ind L as off v L hn _ ih in tr'
  · rintro ha t it p ⟨_, _, _, l, hm, _⟩
    simp at hm
  intro ha
  obtain ⟨mid, hm, ha⟩ := Option.bind_eq_some_iff.mp ha
  specialize ih _ hm
  rintro t it p ⟨hl, hr, ic, l, hm', hlc, hpc, hac, hv, him, hcell⟩
  have hw' := preserve_tag_count_wf (tree_access_many_helper_2 C tg L) hw hm
  rw [← access_same_rel_dec ha] at hr
  by_cases he : l = off
  · subst l
    have hin : off ≤ off ∧ off < off + ((1 : Nat) : Int) := by omega
    obtain ⟨it', hl', _, hp', hs⟩ := tree_access_lookup_general_rev _ _ _ _ _ _ _ _ _ _ true ha hw' hin hl
    obtain ⟨ic', hlc', _, hpc', hs'⟩ := tree_access_lookup_general_rev _ _ _ _ _ _ _ _ _ _ true ha hw' hin hlc
    rw [rel_dec_flip2, hr] at hs
    rw [Std.ExtTreeMap.getElem?_insert_self] at hm'
    cases hm'
    rw [hv] at hs
    exact lazy_after_write _ _ _ hs him hcell
  · have hout : ¬(off ≤ l ∧ l < off + ((1 : Nat) : Int)) := by omega
    obtain ⟨it', hl', _, hp', hs⟩ := tree_access_lookup_outside_rev _ _ _ _ _ _ _ _ _ _ true ha hw' hout hl
    obtain ⟨ic', hlc', _, hpc', hs'⟩ := tree_access_lookup_outside_rev _ _ _ _ _ _ _ _ _ _ true ha hw' hout hlc
    rw [lookup_insert_ne he] at hm'
    exact ih _ _ _ ⟨hl', hr, ic', l, hm', hlc', by rw [hpc']; exact hpc,
      hs'.trans hac, hs.trans hv, him, hcell⟩

@[rocq_alias simuliris.tree_borrows.trees_equal.trees_equal_endcall_law.tree_access_many_pseudo_confl_helper_2]
theorem tree_access_many_pseudo_confl_helper_2 (C : CallIdSet) (tg : Tag)
    (L : GMap Int AccessKind) (tr tr' : Tree Item) (S : GSet (Tag × GMap Int AccessKind))
    (hw : WfTree tr) (hu : TreeUnique tg tr) :
    let fn := fun (L : GMap Int AccessKind) (tr : Tree Item) =>
      mapFold (fun l acc (t : Option (Tree Item)) =>
        t.bind (memoryAccessNonchildrenOnly acc C tg (l, 1))) (some tr) L
    fn L tr = some tr' →
    (∀ t it p, IsPseudoConflictedByIn C tr t it S p → p = .conflicted) →
    ∀ t it p, IsPseudoConflictedByIn C tr' t it (S ∪ {(tg, L)}) p → p = .conflicted := by
  rintro fn ha hold t it p ⟨tc, A, hm, h⟩
  rcases mem_union.mp hm with hS|he
  · exact tree_access_many_pseudo_confl_helper_2_pers C tg L tr tr' S
      hw hu ha hold _ _ _ ⟨tc, A, hS, h⟩
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (mem_singleton.mp he)
    exact tree_access_many_pseudo_confl_helper_2_news C _ _ tr tr' hw hu ha _ _ _ h

@[rocq_alias simuliris.tree_borrows.trees_equal.trees_equal_endcall_law.tree_access_many_pseudo_dis_helper_2]
theorem tree_access_many_pseudo_dis_helper_2 (C : CallIdSet) (tg : Tag)
    (L : GMap Int AccessKind) (tr tr' : Tree Item) (S : GSet (Tag × GMap Int AccessKind))
    (nxtp : Tag) (nxtc : CallId) (hw : WfTree tr) (hu : TreeUnique tg tr)
    (hcompat : TreeItemsCompatNexts tr nxtp nxtc) :
    let fn := fun (L : GMap Int AccessKind) (tr : Tree Item) =>
      mapFold (fun l acc (t : Option (Tree Item)) =>
        t.bind (memoryAccessNonchildrenOnly acc C tg (l, 1))) (some tr) L
    fn L tr = some tr' →
    (∀ t it p, IsPseudoDisabledByIn C tr t it S p → p = .disabled) →
    ∀ t it p, IsPseudoDisabledByIn C tr' t it (S ∪ {(tg, L)}) p → p = .disabled := by
  rintro fn ha hold t it p ⟨tc, A, hm, h⟩
  rcases mem_union.mp hm with hS|he
  · exact tree_access_many_pseudo_dis_helper_2_pers C tg L tr tr' S nxtp nxtc
      hw hu hcompat ha hold _ _ _ ⟨tc, A, hS, h⟩
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (mem_singleton.mp he)
    exact tree_access_many_pseudo_dis_helper_2_news C _ _ tr tr' hw hu ha _ _ _ h

@[rocq_alias simuliris.tree_borrows.trees_equal.trees_equal_endcall_law.tree_access_many_pseudo_confl_helper_1]
theorem tree_access_many_pseudo_confl_helper_1 (C : CallIdSet)
    (L : List (Tag × GMap Int AccessKind)) (tr tr' : Tree Item)
    (hw : WfTree tr) (hu : ∀ tg S, (tg, S) ∈ L → TreeUnique tg tr) :
    let fn := fun (E : List (Tag × GMap Int AccessKind)) (tr : Tree Item) =>
      E.foldr (fun (tg, L) (t : Option (Tree Item)) => t.bind fun t₁ =>
        mapFold (fun l acc (t₂ : Option (Tree Item)) =>
          t₂.bind (memoryAccessNonchildrenOnly acc C tg (l, 1))) (some t₁) L) (some tr)
    fn L tr = some tr' →
    (∀ t it p, IsPseudoConflictedByIn C tr t it ∅ p → p = .conflicted) →
    ∀ t it p, IsPseudoConflictedByIn C tr' t it (ofList L) p →
      p = .conflicted := by
  intro fn ha h
  induction L generalizing tr' with
  | nil =>
    cases ha
    rw [ofList_nil]
    exact h
  | cons ts L ih =>
    obtain ⟨tg, S⟩ := ts
    dsimp only [fn, List.foldr_cons] at ha
    obtain ⟨mid, hm, ha⟩ := Option.bind_eq_some_iff.mp ha
    specialize ih _ (fun t A ht => hu t A (.tail _ ht)) hm
    have hw' := preserve_tag_count_wf (tree_access_many_helper_1 C L) hw hm
    have hu' : TreeUnique tg mid := by
      rw [TreeUnique, ← tree_access_many_helper_1 C L _ _ _ hm]
      exact hu _ S (.head _)
    rw [ofList_cons, LawfulSet.insert_union, union_comm]
    exact tree_access_many_pseudo_confl_helper_2 C tg S mid tr' _ hw' hu' ha ih

@[rocq_alias simuliris.tree_borrows.trees_equal.trees_equal_endcall_law.tree_access_many_pseudo_dis_helper_1]
theorem tree_access_many_pseudo_dis_helper_1 (C : CallIdSet)
    (L : List (Tag × GMap Int AccessKind)) (tr tr' : Tree Item) (nxtp : Tag) (nxtc : CallId)
    (hw : WfTree tr) (hu : ∀ tg S, (tg, S) ∈ L → TreeUnique tg tr)
    (hc : TreeItemsCompatNexts tr nxtp nxtc) :
    let fn := fun (E : List (Tag × GMap Int AccessKind)) (tr : Tree Item) =>
      E.foldr (fun (tg, L) (t : Option (Tree Item)) => t.bind fun t₁ =>
        mapFold (fun l acc (t₂ : Option (Tree Item)) =>
          t₂.bind (memoryAccessNonchildrenOnly acc C tg (l, 1))) (some t₁) L) (some tr)
    fn L tr = some tr' →
    (∀ t it p, IsPseudoDisabledByIn C tr t it ∅ p → p = .disabled) →
    ∀ t it p, IsPseudoDisabledByIn C tr' t it (ofList L) p →
      p = .disabled := by
  intro fn ha h
  induction L generalizing tr' with
  | nil =>
    cases ha
    rw [ofList_nil]
    exact h
  | cons ts L ih =>
    obtain ⟨tg, S⟩ := ts
    dsimp only [fn, List.foldr_cons] at ha
    obtain ⟨mid, hm, ha⟩ := Option.bind_eq_some_iff.mp ha
    specialize ih _ (fun t A ht => hu t A (.tail _ ht)) hm
    have hw' := preserve_tag_count_wf (tree_access_many_helper_1 C L) hw hm
    have hu' : TreeUnique tg mid := by
      rw [TreeUnique, ← tree_access_many_helper_1 C L _ _ _ hm]
      exact hu _ S (.head _)
    have hc' := tree_access_many_compat_nexts_helper_1 C L nxtp nxtc _ _ hc hm
    rw [ofList_cons, LawfulSet.insert_union, union_comm]
    exact tree_access_many_pseudo_dis_helper_2 C tg S mid tr' _ nxtp nxtc hw' hu' hc' ha ih

@[rocq_alias simuliris.tree_borrows.trees_equal.trees_equal_endcall_law.tree_access_many_pseudo_confl_becomes_real]
theorem tree_access_many_pseudo_confl_becomes_real (C : CallIdSet)
    (cid : CallId) (tr tr' : Tree Item)
    (hw : WfTree tr) :
    treeAccessAllProtectedInitialized C cid tr = some tr' →
    ∀ t it p, IsPseudoConflictedByIn C tr' t it (treeGetAllProtectedTagsInitializedLocs cid tr) p →
      p = .conflicted := by
  intro ha
  let L := (FoldCode.enumerate FoldCode.code (treeGetAllProtectedTagsInitializedLocs cid tr).toList)
  have he : ofList L = treeGetAllProtectedTagsInitializedLocs cid tr := by
    apply LawfulSet.ext
    intro x
    rw [← mem_ofList, ← Std.ExtTreeSet.mem_toList]
    exact (FoldCode.perm _ _).mem_iff
  rw [← he]
  refine tree_access_many_pseudo_confl_helper_1 C L tr tr' hw ?_ ha ?_
  · intro tg S hm
    have hm' := (mem_ofList (S := GSet (Tag × GMap Int AccessKind))).mp hm
    rw [he] at hm'
    obtain ⟨it, hl, _⟩ := (tree_all_protected_initialized_elem_of _ _ _ _ hw).mp hm'
    exact wf_tree_tree_unique hw _ (lookup_implies_contains hl)
  · rintro t it p ⟨_, _, h, _⟩
    simp at h

@[rocq_alias simuliris.tree_borrows.trees_equal.trees_equal_endcall_law.tree_access_many_pseudo_dis_becomes_real]
theorem tree_access_many_pseudo_dis_becomes_real (C : CallIdSet)
    (cid : CallId) (tr tr' : Tree Item) (nxtp : Tag) (nxtc : CallId)
    (hw : WfTree tr)
    (hc : TreeItemsCompatNexts tr nxtp nxtc) :
    treeAccessAllProtectedInitialized C cid tr = some tr' →
    ∀ t it p, IsPseudoDisabledByIn C tr' t it (treeGetAllProtectedTagsInitializedLocs cid tr) p →
      p = .disabled := by
  intro ha
  let L := (FoldCode.enumerate FoldCode.code (treeGetAllProtectedTagsInitializedLocs cid tr).toList)
  have he : ofList L = treeGetAllProtectedTagsInitializedLocs cid tr := by
    apply LawfulSet.ext
    intro x
    rw [← mem_ofList, ← Std.ExtTreeSet.mem_toList]
    exact (FoldCode.perm _ _).mem_iff
  rw [← he]
  refine tree_access_many_pseudo_dis_helper_1 C L tr tr' nxtp nxtc hw ?_ hc ha ?_
  · intro tg S hm
    have hm' := (mem_ofList (S := GSet (Tag × GMap Int AccessKind))).mp hm
    rw [he] at hm'
    obtain ⟨it, hl, _⟩ := (tree_all_protected_initialized_elem_of _ _ _ _ hw).mp hm'
    exact wf_tree_tree_unique hw _ (lookup_implies_contains hl)
  · rintro t it p ⟨_, _, h, _⟩
    simp at h

@[rocq_alias simuliris.tree_borrows.trees_equal.trees_equal_endcall_law.tree_access_many_preserve_protector_2]
theorem tree_access_many_preserve_protector_2 (C : CallIdSet) (tg : Tag) (L : GMap Int AccessKind)
    (tr tr' : Tree Item) (hw : WfTree tr) :
    let fn := fun (L : GMap Int AccessKind) (tr : Tree Item) =>
      mapFold (fun l acc (t : Option (Tree Item)) =>
        t.bind (memoryAccessNonchildrenOnly acc C tg (l, 1))) (some tr) L
    fn L tr = some tr' →
    ∀ t it it', TreeLookup tr t it → TreeLookup tr' t it' →
      it.iprot = it'.iprot := by
  intro fn ha
  revert ha
  dsimp only [fn]
  map_fold_weak_ind L as off k L hn _ ih in tr'
  · intro he t it it' hl hl'
    cases he
    rw [RandomLemmas.tree_lookup_unique _ _ _ _ hl hl']

  intro ha
  obtain ⟨mid, hm, ha⟩ := Option.bind_eq_some_iff.mp ha
  specialize ih _ hm
  intro t it it' hl hl'
  have hw' := preserve_tag_count_wf (tree_access_many_helper_2 C tg L) hw hm
  have hx := count_gt0_exists.mpr (lookup_implies_contains hl')
  rw [← memory_access_tag_count true k C tg (off, 1) _ _ _ ha] at hx
  obtain ⟨im, hlm⟩ := unique_implies_lookup (wf_tree_tree_unique hw' _ (count_gt0_exists.mp hx))
  obtain ⟨post, hs, hc, hd⟩ := apply_access_spec_per_node
    (fn := maybeNonChildrenOnly true (applyAccessPerm k)) (cids := C) (r := (off, 1))
    (accessTag := tg) hlm.1 hlm.2 ha
  obtain rfl := RandomLemmas.tree_lookup_unique _ _ _ _ ⟨hc, hd⟩ hl'
  exact (ih _ _ _ hl hlm).trans (item_apply_access_preserves_metadata _ _ hs.symm).2.1

@[rocq_alias simuliris.tree_borrows.trees_equal.trees_equal_endcall_law.tree_access_many_preserve_protector_1]
theorem tree_access_many_preserve_protector_1 (C : CallIdSet) (L : List (Tag × GMap Int AccessKind))
    (tr tr' : Tree Item) (hw : WfTree tr) :
    let fn := fun (E : List (Tag × GMap Int AccessKind)) (tr : Tree Item) =>
      E.foldr (fun (tg, L) (t : Option (Tree Item)) => t.bind fun t₁ =>
        mapFold (fun l acc (t₂ : Option (Tree Item)) =>
          t₂.bind (memoryAccessNonchildrenOnly acc C tg (l, 1))) (some t₁) L) (some tr)
    fn L tr = some tr' →
    ∀ t it it', TreeLookup tr t it → TreeLookup tr' t it' →
      it.iprot = it'.iprot := by
  intro fn ha
  revert ha
  dsimp only [fn]
  induction L generalizing tr'
  · intro he t it it' hl hl'
    cases he
    rw [RandomLemmas.tree_lookup_unique _ _ _ _ hl hl']
  rename_i ts L ih
  obtain ⟨tg, A⟩ := ts
  rw [List.foldr_cons]
  intro ha
  obtain ⟨mid, hm, ha⟩ := Option.bind_eq_some_iff.mp ha
  specialize ih _ hm
  intro t it it' hl hl'
  have hw' := preserve_tag_count_wf (tree_access_many_helper_1 C L) hw hm
  have hx := count_gt0_exists.mpr (lookup_implies_contains hl')
  rw [← tree_access_many_helper_2 C tg A _ _ _ ha] at hx
  obtain ⟨im, hlm⟩ := unique_implies_lookup (wf_tree_tree_unique hw' _ (count_gt0_exists.mp hx))
  exact (ih _ _ _ hl hlm).trans
    (tree_access_many_preserve_protector_2 C tg A _ _ hw' ha _ _ _ hlm hl')

@[rocq_alias simuliris.tree_borrows.trees_equal.trees_equal_endcall_law.tree_access_many_preserve_protector]
theorem tree_access_many_preserve_protector (C : CallIdSet) (cid : CallId)
    (tr tr' : Tree Item) (hw : WfTree tr) :
    treeAccessAllProtectedInitialized C cid tr = some tr' →
    ∀ t it it', TreeLookup tr t it → TreeLookup tr' t it' →
      it.iprot = it'.iprot := by
  exact tree_access_many_preserve_protector_1 C (FoldCode.enumerate FoldCode.code (treeGetAllProtectedTagsInitializedLocs cid tr).toList)
    tr tr' hw

@[rocq_alias simuliris.tree_borrows.trees_equal.trees_equal_endcall_law.tree_access_initialzed_equally_initialized]
theorem tree_access_initialzed_equally_initialized (b : Bool) (k : AccessKind) (C : CallIdSet)
    (tg : Tag) (a : Item) (tr tr' : Tree Item) (off : Int) (sz : Nat) (z : Int)
    (hw : WfTree tr) (hm : ParentsMoreInit tr) (hla : TreeLookup tr tg a)
    (hi : off ≤ z ∧ z < off + sz → (itemLookup a z).initialized = .init)
    (ha : memoryAccessMaybeNonchildrenOnly b k C tg (off, sz) tr = some tr')
    (t : Tag) (it it' : Item) (hl : TreeLookup tr t it) (hl' : TreeLookup tr' t it') :
    (itemLookup it z).initialized = (itemLookup it' z).initialized := by
  by_cases hin : off ≤ z ∧ z < off + sz
  case neg =>
    obtain ⟨post, hlp, _, _, hs⟩ := tree_access_lookup_outside _ _ _ _ _ _ _ _ _ _ b ha hw hin hl
    obtain rfl := tree_determined_unify hlp.1 hlp.2 hl'.2
    rw [hs]
  obtain ⟨post, hlp, _, _, hs⟩ := tree_access_lookup_general _ _ _ _ _ _ _ _ _ _ b ha hw hin hl
  obtain rfl := tree_determined_unify hlp.1 hlp.2 hl'.2
  rcases maybe_non_children_only_effect_or_nop_strong b (applyAccessPerm k)
      (relDec tr tg t) with he|he
  case inr =>
    rw [(he _ _).1] at hs
    rw [Option.some.inj hs]
  rw [(he _ _).1] at hs
  dsimp only [applyAccessPerm] at hs
  obtain ⟨pn, hn, hs⟩ := Option.bind_eq_some_iff.mp hs
  obtain ⟨pp, hp, hs⟩ := Option.bind_eq_some_iff.mp hs
  rw [← Option.some.inj hs]
  dsimp only
  rw [RandomLemmas.most_init_comm]
  unfold relDec
  split
  · rename_i hpc
    have hc := (every_child_ParentChildIn _ _ _ hw (wf_tree_tree_unique hw _ hl.1)).mp (hm t)
      _ hl.2 _ (wf_tree_tree_unique hw _ hla.1) hpc
    exact (everyNode_eqv_universal _ _).mp hc _ (exists_determined_exists _ _ _ hla.1 hla.2)
      (tree_lookup_correct_tag hla) z (hi hin)
  · rfl

private theorem validate_eq (ini : PermInit) (b : Bool) (pn pp : Permission)
    (hp : (match ini with
      | .init => if b then (match pn with | .disabled => none | _ => some pn) else some pn
      | .lazy => some pn) = some pp) : pn = pp := by
  cases ini <;> cases b <;> cases pn <;> cases hp <;> rfl

@[rocq_alias simuliris.tree_borrows.trees_equal.trees_equal_endcall_law.tree_access_protected_active_initialized_equally]
theorem tree_access_protected_active_initialized_equally (k : AccessKind) (C : CallIdSet)
    (tg : Tag) (a : Item) (tr tr' : Tree Item) (off : Int) (sz : Nat) (z : Int)
    (hw : WfTree tr) (hm : ParentsMoreInit tr) (hm' : ParentsMoreActive tr)
    (hc : NoActiveCousins C tr) (hla : TreeLookup tr tg a) (hpa : ProtectorIsActive a.iprot C)
    (hi : off ≤ z ∧ z < off + sz → ∃ p, itemLookup a z = ⟨.init, p⟩ ∧
      p ≠ .cell ∧ (k = .write → p = .active))
    (ha : memoryAccessNonchildrenOnly k C tg (off, sz) tr = some tr')
    (t : Tag) (it it' : Item) (hl : TreeLookup tr t it) (hl' : TreeLookup tr' t it') :
    itemLookup it z = ⟨.init, .active⟩ ↔ itemLookup it' z = ⟨.init, .active⟩ := by
  have hie := tree_access_initialzed_equally_initialized true k C tg a tr tr' off sz z hw hm hla
    (fun hin => by obtain ⟨p, hp, _⟩ := hi hin; rw [hp]) ha t it it' hl hl'
  by_cases hin : off ≤ z ∧ z < off + sz
  case neg =>
    obtain ⟨post, hlp, _, _, hs⟩ := tree_access_lookup_outside _ _ _ _ _ _ _ _ _ _ true ha hw hin hl
    obtain rfl := tree_determined_unify hlp.1 hlp.2 hl'.2
    rw [hs]
  obtain ⟨post, hlp, _, _, hs⟩ := tree_access_lookup_general _ _ _ _ _ _ _ _ _ _ true ha hw hin hl
  obtain rfl := tree_determined_unify hlp.1 hlp.2 hl'.2
  obtain ⟨p, heq, hnc, hwr⟩ := hi hin
  rcases maybe_non_children_only_effect_or_nop_strong true (applyAccessPerm k)
      (relDec tr tg t) with he|he
  case inr =>
    rw [(he _ _).1] at hs
    rw [Option.some.inj hs]
  rw [(he _ _).1] at hs
  dsimp only [applyAccessPerm] at hs
  obtain ⟨pn, hn, hs⟩ := Option.bind_eq_some_iff.mp hs
  obtain ⟨pp, hp, hs⟩ := Option.bind_eq_some_iff.mp hs
  have hne := (he false ⟨.init, .active⟩).2.resolve_left (by simp)
  have hpn := validate_eq _ _ _ _ hp
  subst pp
  rw [← Option.some.inj hs] at hie ⊢
  dsimp only at hie ⊢
  rw [RandomLemmas.most_init_comm] at hie ⊢
  rw [← hie]
  unfold relDec at hn hne
  split at hn
  · rename_i hpc
    constructor
    · intro hi'
      rw [hi'] at hn ⊢
      cases k <;> cases hn <;> rfl
    · intro hnew
      obtain ⟨hi', rfl⟩ := LazyPermission.mk.inj hnew
      have hact : (itemLookup it z).perm = .active := by
        cases k with
        | read =>
          cases hx : (itemLookup it z).perm <;> rw [hx] at hn <;> cases hn
        | write =>
          have hmact := (every_child_ParentChildIn _ _ _ hw (hw _ hl.1)).mp (hm' t)
            _ hl.2 _ (hw _ hla.1) hpc
          have hp' := (everyNode_eqv_universal _ _).mp hmact _ (tree_lookup_to_exists_node _ _ _ hla)
            (tree_lookup_correct_tag hla) z (by rw [heq, hwr rfl])
          exact hp'.resolve_right fun he' => by rw [he'] at hn; cases hn
      rw [← hi', ← hact]
  · rename_i hpc
    rw [ite_eq_right hpc] at hne
    by_cases hpc' : ParentChildIn tg t tr
    · rw [ite_eq_left hpc'] at hne
      exact (hne _ rfl).elim
    rw [ite_eq_right hpc'] at hn
    constructor
    · intro hi'
      apply False.elim
      refine hc _ _ _ _ z hla hl ?_ ?_ (by rw [hi'])
      · rw [relDec, ite_eq_right hpc, ite_eq_right hpc']
      · right
        rw [heq]
        exact ⟨.inl ⟨hpa, hnc⟩, rfl⟩
    · intro hnew
      obtain ⟨_, rfl⟩ := LazyPermission.mk.inj hnew
      generalize (decide (ProtectorIsActive post.iprot C)) = b at hn
      generalize (itemLookup it z).perm = q at hn
      cases k <;> cases b <;> rcases q with _|(_|_)|_|_|_|_ <;> cases hn

@[rocq_alias simuliris.tree_borrows.trees_equal.trees_equal_endcall_law.tree_access_equally_cell]
theorem tree_access_equally_cell (k : AccessKind) (C : CallIdSet)
    (tg : Tag) (a : Item) (tr tr' : Tree Item) (off : Int) (sz : Nat)
    (hw : WfTree tr) (_hla : TreeLookup tr tg a)
    (ha : memoryAccessNonchildrenOnly k C tg (off, sz) tr = some tr')
    (z : Int) (t : Tag) (it it' : Item) (hl : TreeLookup tr t it) (hl' : TreeLookup tr' t it') :
    (itemLookup it z).perm = .cell ↔ (itemLookup it' z).perm = .cell := by
  by_cases hin : off ≤ z ∧ z < off + sz
  case neg =>
    obtain ⟨post, hlp, _, _, hs⟩ := tree_access_lookup_outside _ _ _ _ _ _ _ _ _ _ true ha hw hin hl
    obtain rfl := tree_determined_unify hlp.1 hlp.2 hl'.2
    rw [hs]
  obtain ⟨post, hlp, _, _, hs⟩ := tree_access_lookup_general _ _ _ _ _ _ _ _ _ _ true ha hw hin hl
  obtain rfl := tree_determined_unify hlp.1 hlp.2 hl'.2
  rcases maybe_non_children_only_effect_or_nop_strong true (applyAccessPerm k)
      (relDec tr tg t) with he|he
  case inr =>
    rw [(he _ _).1] at hs
    rw [Option.some.inj hs]
  rw [(he _ _).1] at hs
  dsimp only [applyAccessPerm] at hs
  obtain ⟨pn, hn, hs⟩ := Option.bind_eq_some_iff.mp hs
  obtain ⟨pp, hp, hs⟩ := Option.bind_eq_some_iff.mp hs
  rw [← Option.some.inj hs]
  dsimp only
  rw [← validate_eq _ _ _ _ hp]
  constructor
  · intro h
    rw [h] at hn
    generalize relDec tr tg t = r at hn
    cases k <;> cases r <;> cases hn <;> rfl
  · intro h
    subst pn
    generalize (decide (ProtectorIsActive post.iprot C)) = b at hn
    generalize relDec tr tg t = r at hn
    generalize (itemLookup it z).perm = q at hn ⊢
    cases k <;> cases r <;> cases b <;> rcases q with _|(_|_)|_|_|_|_ <;> cases hn <;> rfl

@[rocq_alias simuliris.tree_borrows.trees_equal.trees_equal_endcall_law.tree_access_many_more_initialized_2]
theorem tree_access_many_more_initialized_2 (C : CallIdSet) (tg : Tag) (L : GMap Int AccessKind)
    (tr tr' : Tree Item) (hw : WfTree tr) :
    let fn := fun (L : GMap Int AccessKind) (tr : Tree Item) =>
      mapFold (fun l acc (t : Option (Tree Item)) =>
        t.bind (memoryAccessNonchildrenOnly acc C tg (l, 1))) (some tr) L
    fn L tr = some tr' →
    ∀ t it it' l, TreeLookup tr t it → TreeLookup tr' t it' →
      (itemLookup it l).initialized = .init → (itemLookup it' l).initialized = .init := by
  intro fn ha
  revert ha
  dsimp only [fn]
  map_fold_weak_ind L as off k L hn _ ih in tr'
  · intro he t it it' l hl hl'
    cases he
    rw [RandomLemmas.tree_lookup_unique _ _ _ _ hl hl']
    exact fun h => h

  intro ha
  obtain ⟨mid, hm, ha⟩ := Option.bind_eq_some_iff.mp ha
  specialize ih _ hm
  intro t it it' l hl hl'
  have hw' := preserve_tag_count_wf (tree_access_many_helper_2 C tg L) hw hm
  intro hi
  by_cases he : l = off
  · subst l
    have hin : off ≤ off ∧ off < off + ((1 : Nat) : Int) := by omega
    obtain ⟨im, hlm, _, hp, hs⟩ := tree_access_lookup_general_rev _ _ _ _ _ _ _ _ _ _ true ha hw' hin hl'
    have hi' := ih _ _ _ _ hl hlm hi
    rcases maybe_non_children_only_effect_or_nop true (applyAccessPerm k) (relDec mid tg t) with hf|hf
    · rw [hf] at hs
      dsimp only [applyAccessPerm] at hs
      obtain ⟨pn, _, hs⟩ := Option.bind_eq_some_iff.mp hs
      obtain ⟨pp, _, hs⟩ := Option.bind_eq_some_iff.mp hs
      rw [← Option.some.inj hs]
      simp [hi', mostInit]
    · rw [hf] at hs
      rw [← Option.some.inj hs]
      exact hi'
  · have hout : ¬(off ≤ l ∧ l < off + ((1 : Nat) : Int)) := by omega
    obtain ⟨im, hlm, _, _, hs⟩ := tree_access_lookup_outside_rev _ _ _ _ _ _ _ _ _ _ true ha hw' hout hl'
    rw [← hs]
    exact ih _ _ _ _ hl hlm hi

@[rocq_alias simuliris.tree_borrows.trees_equal.trees_equal_endcall_law.tree_access_many_more_active_initialized_2]
theorem tree_access_many_more_active_initialized_2 (C : CallIdSet) (tg : Tag) (L : GMap Int AccessKind)
    (tr tr' : Tree Item) (hw : WfTree tr) :
    let fn := fun (L : GMap Int AccessKind) (tr : Tree Item) =>
      mapFold (fun l acc (t : Option (Tree Item)) =>
        t.bind (memoryAccessNonchildrenOnly acc C tg (l, 1))) (some tr) L
    fn L tr = some tr' →
    ∀ t it it' l, TreeLookup tr t it → TreeLookup tr' t it' →
      ProtectorIsActive it.iprot C → itemLookup it l = ⟨.init, .active⟩ →
      itemLookup it' l = ⟨.init, .active⟩ := by
  intro fn ha
  revert ha
  dsimp only [fn]
  map_fold_weak_ind L as off k L hn _ ih in tr'
  · intro he t it it' l hl hl'
    cases he
    rw [RandomLemmas.tree_lookup_unique _ _ _ _ hl hl']
    exact fun _ h => h

  intro ha
  obtain ⟨mid, hm, ha⟩ := Option.bind_eq_some_iff.mp ha
  specialize ih _ hm
  intro t it it' l hl hl'
  have hw' := preserve_tag_count_wf (tree_access_many_helper_2 C tg L) hw hm
  intro hprot hi
  by_cases he : l = off
  · subst l
    have hin : off ≤ off ∧ off < off + ((1 : Nat) : Int) := by omega
    obtain ⟨im, hlm, _, hp, hs⟩ := tree_access_lookup_general_rev _ _ _ _ _ _ _ _ _ _ true ha hw' hin hl'
    have hi' := ih _ _ _ _ hl hlm hprot hi
    rcases maybe_non_children_only_effect_or_nop true (applyAccessPerm k) (relDec mid tg t) with hf|hf
    · rw [hf] at hs
      have hpm := tree_access_many_preserve_protector_2 C tg L _ _ hw hm _ _ _ hl hlm
      rw [← hp, ← hpm, decide_eq_true hprot, hi'] at hs
      generalize relDec mid tg t = r at hs
      cases k <;> cases r <;> first | exact (Option.some.inj hs).symm | cases hs
    · rw [hf] at hs
      rw [← Option.some.inj hs]
      exact hi'
  · have hout : ¬(off ≤ l ∧ l < off + ((1 : Nat) : Int)) := by omega
    obtain ⟨im, hlm, _, _, hs⟩ := tree_access_lookup_outside_rev _ _ _ _ _ _ _ _ _ _ true ha hw' hout hl'
    rw [← hs]
    exact ih _ _ _ _ hl hlm hprot hi

@[rocq_alias simuliris.tree_borrows.trees_equal.trees_equal_endcall_law.tree_access_many_equally_initialized_2]
theorem tree_access_many_equally_initialized_2 (C : CallIdSet) (tg : Tag) (L : GMap Int AccessKind)
    (tr tr' : Tree Item) (hw : WfTree tr) (hmi : ParentsMoreInit tr) :
    TreeContains tg tr →
    (∀ z a, z ∈ dom L → TreeLookup tr tg a → (itemLookup a z).initialized = .init) →
    let fn := fun (L : GMap Int AccessKind) (tr : Tree Item) =>
      mapFold (fun l acc (t : Option (Tree Item)) =>
        t.bind (memoryAccessNonchildrenOnly acc C tg (l, 1))) (some tr) L
    fn L tr = some tr' →
    ∀ t it it' l, TreeLookup tr t it → TreeLookup tr' t it' →
      (itemLookup it l).initialized = (itemLookup it' l).initialized := by
  intro hcont
  intro hi fn ha
  revert hi ha
  dsimp only [fn]
  map_fold_weak_ind L as off k L hn _ ih in tr'
  · intro _ he t it it' l hl hl'
    cases he
    rw [RandomLemmas.tree_lookup_unique _ _ _ _ hl hl']

  intro hi ha
  obtain ⟨mid, hm, ha⟩ := Option.bind_eq_some_iff.mp ha
  intro t it it' l hl hl'
  have hw' := preserve_tag_count_wf (tree_access_many_helper_2 C tg L) hw hm
  have hmi' := tree_access_many_more_init_helper_2 C tg L hw hcont hmi hm
  have hu' : TreeUnique tg mid := by
    rw [TreeUnique, ← tree_access_many_helper_2 C tg L _ _ _ hm]
    exact hw _ hcont
  have hut : TreeUnique t mid := by
    rw [TreeUnique, ← tree_access_many_helper_2 C tg L _ _ _ hm]
    exact hw _ hl.1
  obtain ⟨im, hlm⟩ := unique_implies_lookup hut
  obtain ⟨am, hlam⟩ := unique_implies_lookup hu'
  obtain ⟨a, hla⟩ := unique_implies_lookup (hw _ hcont)
  specialize ih _ (fun z x hz hx => hi z x (mem_dom.mpr (lookup_insert_isSome.mpr
    (by by_cases he : z = off; exact .inl he; exact .inr ⟨he, mem_dom.mp hz⟩))) hx) hm
  rw [ih _ _ _ l hl hlm]
  refine tree_access_initialzed_equally_initialized true k C tg am _ _ off 1 l
    hw' hmi' hlam ?_ ha _ _ _ hlm hl'
  intro hin
  have he : l = off := by omega
  subst l
  exact tree_access_many_more_initialized_2 C tg L _ _ hw hm _ _ _ off hla hlam
    (hi _ _ (mem_dom.mpr (lookup_insert_isSome.mpr (.inl rfl))) hla)

@[rocq_alias simuliris.tree_borrows.trees_equal.trees_equal_endcall_law.tree_access_many_equally_cell_2]
theorem tree_access_many_equally_cell_2 (C : CallIdSet) (tg : Tag) (a : Item) (L : GMap Int AccessKind)
    (tr tr' : Tree Item) (hw : WfTree tr) (hla : TreeLookup tr tg a) :
    let fn := fun (L : GMap Int AccessKind) (tr : Tree Item) =>
      mapFold (fun l acc (t : Option (Tree Item)) =>
        t.bind (memoryAccessNonchildrenOnly acc C tg (l, 1))) (some tr) L
    fn L tr = some tr' →
    ∀ t it it' l, TreeLookup tr t it → TreeLookup tr' t it' →
      ((itemLookup it l).perm = .cell ↔ (itemLookup it' l).perm = .cell) := by
  intro fn ha
  revert ha
  dsimp only [fn]
  map_fold_weak_ind L as off k L hn _ ih in tr'
  · intro he t it it' l hl hl'
    cases he
    rw [RandomLemmas.tree_lookup_unique _ _ _ _ hl hl']

  intro ha
  obtain ⟨mid, hm, ha⟩ := Option.bind_eq_some_iff.mp ha
  specialize ih _ hm
  intro t it it' l hl hl'
  have hw' := preserve_tag_count_wf (tree_access_many_helper_2 C tg L) hw hm
  have hcont := hla.1
  have hu' : TreeUnique tg mid := by
    rw [TreeUnique, ← tree_access_many_helper_2 C tg L _ _ _ hm]
    exact hw _ hcont
  have hut : TreeUnique t mid := by
    rw [TreeUnique, ← tree_access_many_helper_2 C tg L _ _ _ hm]
    exact hw _ hl.1
  obtain ⟨im, hlm⟩ := unique_implies_lookup hut
  obtain ⟨am, hlam⟩ := unique_implies_lookup hu'
  exact (ih _ _ _ l hl hlm).trans
    (tree_access_equally_cell k C tg am _ _ off 1 hw' hlam ha _ _ _ _ hlm hl')

@[rocq_alias simuliris.tree_borrows.trees_equal.trees_equal_endcall_law.tree_access_many_equally_active_initialized_2]
theorem tree_access_many_equally_active_initialized_2 (C : CallIdSet) (tg : Tag) (a : Item) (L : GMap Int AccessKind)
    (tr tr' : Tree Item) (hw : WfTree tr) (hmi : ParentsMoreInit tr)
    (hma : ParentsMoreActive tr) (hnc : NoActiveCousins C tr)
    (hla : TreeLookup tr tg a) (hprot : ProtectorIsActive a.iprot C) :
    (∀ (z : Int) v, L[z]? = some v → ∃ p, itemLookup a z = ⟨.init, p⟩ ∧
      p ≠ .cell ∧ (v = .write → p = .active)) →
    let fn := fun (L : GMap Int AccessKind) (tr : Tree Item) =>
      mapFold (fun l acc (t : Option (Tree Item)) =>
        t.bind (memoryAccessNonchildrenOnly acc C tg (l, 1))) (some tr) L
    fn L tr = some tr' →
    ∀ t it it' l, TreeLookup tr t it → TreeLookup tr' t it' →
      (itemLookup it l = ⟨.init, .active⟩ ↔ itemLookup it' l = ⟨.init, .active⟩) := by
  intro hi fn ha
  revert hi ha
  dsimp only [fn]
  map_fold_weak_ind L as off k L hn _ ih in tr'
  · intro _ he t it it' l hl hl'
    cases he
    rw [RandomLemmas.tree_lookup_unique _ _ _ _ hl hl']

  intro hi ha
  obtain ⟨mid, hm, ha⟩ := Option.bind_eq_some_iff.mp ha
  intro t it it' l hl hl'
  have hw' := preserve_tag_count_wf (tree_access_many_helper_2 C tg L) hw hm
  have hcont := hla.1
  have hmi' := tree_access_many_more_init_helper_2 C tg L hw hcont hmi hm
  have hma' := tree_access_many_more_active_helper_2 C tg L hw hcont hma hm
  have hnc' := tree_access_many_no_cousins_helper_2 C tg L hw hcont hnc hm
  have hu' : TreeUnique tg mid := by
    rw [TreeUnique, ← tree_access_many_helper_2 C tg L _ _ _ hm]
    exact hw _ hcont
  have hut : TreeUnique t mid := by
    rw [TreeUnique, ← tree_access_many_helper_2 C tg L _ _ _ hm]
    exact hw _ hl.1
  obtain ⟨im, hlm⟩ := unique_implies_lookup hut
  obtain ⟨am, hlam⟩ := unique_implies_lookup hu'
  specialize ih _ (fun z v hz => hi z v (by
    have he : z ≠ off := fun he => by subst z; rw [hn] at hz; cases hz
    rw [lookup_insert_ne he, hz])) hm
  rw [ih _ _ _ l hl hlm]
  have hpp := tree_access_many_preserve_protector_2 C tg L _ _ hw hm _ _ _ hla hlam
  refine tree_access_protected_active_initialized_equally k C tg am _ _ off 1 l
    hw' hmi' hma' hnc' hlam (by rw [← hpp]; exact hprot) ?_ ha _ _ _ hlm hl'
  intro hin
  have he : l = off := by omega
  subst l
  obtain ⟨p, hp, hnc, hwr⟩ := hi off k (by rw [Std.ExtTreeMap.getElem?_insert_self])
  have hcell := tree_access_many_equally_cell_2 C tg a L _ _ hw hla hm _ _ _ off hla hlam
  have hi' := tree_access_many_more_initialized_2 C tg L _ _ hw hm _ _ _ off hla hlam (by rw [hp])
  cases he : itemLookup am off with
  | mk ini q =>
    rw [he] at hi' hcell
    change ini = .init at hi'
    subst ini
    refine ⟨q, rfl, fun h => hnc ?_, fun h => ?_⟩
    · rw [hp] at hcell
      exact hcell.mpr h
    · rw [hwr h] at hp
      have hh := tree_access_many_more_active_initialized_2 C tg L _ _ hw hm _ _ _ off hla hlam hprot hp
      rw [he] at hh
      exact (LazyPermission.mk.inj hh).2

@[rocq_alias simuliris.tree_borrows.trees_equal.trees_equal_endcall_law.tree_access_many_more_initialized_1]
theorem tree_access_many_more_initialized_1 (C : CallIdSet) (L : List (Tag × GMap Int AccessKind))
    (tr tr' : Tree Item) (hw : WfTree tr) :
    let fn := fun (E : List (Tag × GMap Int AccessKind)) (tr : Tree Item) =>
      E.foldr (fun (tg, L) (t : Option (Tree Item)) => t.bind fun t₁ =>
        mapFold (fun l acc (t₂ : Option (Tree Item)) =>
          t₂.bind (memoryAccessNonchildrenOnly acc C tg (l, 1))) (some t₁) L) (some tr)
    fn L tr = some tr' →
    ∀ t it it' l, TreeLookup tr t it → TreeLookup tr' t it' →
      (itemLookup it l).initialized = .init → (itemLookup it' l).initialized = .init := by
  intro fn ha
  revert ha
  dsimp only [fn]
  induction L generalizing tr'
  · intro he t it it' l hl hl'
    cases he
    rw [RandomLemmas.tree_lookup_unique _ _ _ _ hl hl']
    exact fun h => h
  rename_i ts L ih
  obtain ⟨tg, A⟩ := ts
  rw [List.foldr_cons]
  intro ha
  obtain ⟨mid, hm, ha⟩ := Option.bind_eq_some_iff.mp ha
  specialize ih _ hm
  intro t it it' l hl hl'
  have hw' := preserve_tag_count_wf (tree_access_many_helper_1 C L) hw hm
  have hx := count_gt0_exists.mpr (lookup_implies_contains hl')
  rw [← tree_access_many_helper_2 C tg A _ _ _ ha] at hx
  obtain ⟨im, hlm⟩ := unique_implies_lookup (wf_tree_tree_unique hw' _ (count_gt0_exists.mp hx))
  exact fun hi => tree_access_many_more_initialized_2 C tg A _ _ hw' ha _ _ _ l hlm hl'
    (ih _ _ _ _ hl hlm hi)

@[rocq_alias simuliris.tree_borrows.trees_equal.trees_equal_endcall_law.tree_access_many_equally_cell_1]
theorem tree_access_many_equally_cell_1 (C : CallIdSet) (L : List (Tag × GMap Int AccessKind))
    (tr tr' : Tree Item) (hw : WfTree tr) :
    (∀ tg A, (tg, A) ∈ L → TreeContains tg tr) →
    let fn := fun (E : List (Tag × GMap Int AccessKind)) (tr : Tree Item) =>
      E.foldr (fun (tg, L) (t : Option (Tree Item)) => t.bind fun t₁ =>
        mapFold (fun l acc (t₂ : Option (Tree Item)) =>
          t₂.bind (memoryAccessNonchildrenOnly acc C tg (l, 1))) (some t₁) L) (some tr)
    fn L tr = some tr' →
    ∀ t it it' l, TreeLookup tr t it → TreeLookup tr' t it' →
      ((itemLookup it l).perm = .cell ↔ (itemLookup it' l).perm = .cell) := by
  intro hi fn ha
  revert hi ha
  dsimp only [fn]
  induction L generalizing tr'
  · intro _ he t it it' l hl hl'
    cases he
    rw [RandomLemmas.tree_lookup_unique _ _ _ _ hl hl']
  rename_i ts L ih
  obtain ⟨tg, A⟩ := ts
  rw [List.foldr_cons]
  intro hi ha
  obtain ⟨mid, hm, ha⟩ := Option.bind_eq_some_iff.mp ha
  specialize ih _ (fun t A h => hi t A (.tail _ h)) hm
  intro t it it' l hl hl'
  have hw' := preserve_tag_count_wf (tree_access_many_helper_1 C L) hw hm
  have hx := count_gt0_exists.mpr (lookup_implies_contains hl')
  rw [← tree_access_many_helper_2 C tg A _ _ _ ha] at hx
  obtain ⟨im, hlm⟩ := unique_implies_lookup (wf_tree_tree_unique hw' _ (count_gt0_exists.mp hx))
  have hu : TreeUnique tg mid := by
    rw [TreeUnique, ← tree_access_many_helper_1 C L _ _ _ hm]
    exact hw _ (hi _ A (.head _))
  obtain ⟨am, hlam⟩ := unique_implies_lookup hu
  exact (ih _ _ _ _ hl hlm).trans
    (tree_access_many_equally_cell_2 C tg am A _ _ hw' hlam ha _ _ _ _ hlm hl')

@[rocq_alias simuliris.tree_borrows.trees_equal.trees_equal_endcall_law.tree_access_many_more_active_initialized_1]
theorem tree_access_many_more_active_initialized_1 (C : CallIdSet) (L : List (Tag × GMap Int AccessKind))
    (tr tr' : Tree Item) (hw : WfTree tr) (hmi : ParentsMoreInit tr) :
    (∀ tg A, (tg, A) ∈ L → TreeContains tg tr ∧
      ∀ z a, z ∈ dom A → TreeLookup tr tg a → (itemLookup a z).initialized = .init) →
    let fn := fun (E : List (Tag × GMap Int AccessKind)) (tr : Tree Item) =>
      E.foldr (fun (tg, L) (t : Option (Tree Item)) => t.bind fun t₁ =>
        mapFold (fun l acc (t₂ : Option (Tree Item)) =>
          t₂.bind (memoryAccessNonchildrenOnly acc C tg (l, 1))) (some t₁) L) (some tr)
    fn L tr = some tr' →
    ∀ t it it' l, TreeLookup tr t it → TreeLookup tr' t it' →
      ProtectorIsActive it.iprot C → itemLookup it l = ⟨.init, .active⟩ →
      itemLookup it' l = ⟨.init, .active⟩ := by
  intro hi fn ha
  revert hi ha
  dsimp only [fn]
  induction L generalizing tr'
  · intro _ he t it it' l hl hl'
    cases he
    rw [RandomLemmas.tree_lookup_unique _ _ _ _ hl hl']
    exact fun _ h => h
  rename_i ts L ih
  obtain ⟨tg, A⟩ := ts
  rw [List.foldr_cons]
  intro hi ha
  obtain ⟨mid, hm, ha⟩ := Option.bind_eq_some_iff.mp ha
  intro t it it' l hl hl'
  have hw' := preserve_tag_count_wf (tree_access_many_helper_1 C L) hw hm
  -- As at lines 841–852, carry initialization and the two accessed-tag
  -- lookups through the tail. The final implication only needs the lookup at t.
  have _hmi' := tree_access_many_more_init_helper_1 C L hw
    (fun t A h => (hi t A (.tail _ h)).1) hmi hm
  have hu := hw _ (hi tg A (.head _)).1
  have hu' : TreeUnique tg mid := by
    rw [TreeUnique, ← tree_access_many_helper_1 C L _ _ _ hm]
    exact hu
  have hut : TreeUnique t mid := by
    rw [TreeUnique, ← tree_access_many_helper_1 C L _ _ _ hm]
    exact hw _ hl.1
  obtain ⟨im, hlm⟩ := unique_implies_lookup hut
  obtain ⟨am, _hlam⟩ := unique_implies_lookup hu'
  obtain ⟨a, _hla⟩ := unique_implies_lookup hu
  specialize ih _ (fun t A h => hi t A (.tail _ h)) hm
  intro hprot hv
  have hp := tree_access_many_preserve_protector_1 C L _ _ hw hm _ _ _ hl hlm
  exact tree_access_many_more_active_initialized_2 C tg A _ _ hw' ha _ _ _ _ hlm hl'
    (by rw [← hp]; exact hprot) (ih _ _ _ _ hl hlm hprot hv)

@[rocq_alias simuliris.tree_borrows.trees_equal.trees_equal_endcall_law.tree_access_many_equally_initialized_1]
theorem tree_access_many_equally_initialized_1 (C : CallIdSet) (L : List (Tag × GMap Int AccessKind))
    (tr tr' : Tree Item) (hw : WfTree tr) (hmi : ParentsMoreInit tr) :
    (∀ tg A, (tg, A) ∈ L → TreeContains tg tr ∧
      ∀ z a, z ∈ dom A → TreeLookup tr tg a → (itemLookup a z).initialized = .init) →
    let fn := fun (E : List (Tag × GMap Int AccessKind)) (tr : Tree Item) =>
      E.foldr (fun (tg, L) (t : Option (Tree Item)) => t.bind fun t₁ =>
        mapFold (fun l acc (t₂ : Option (Tree Item)) =>
          t₂.bind (memoryAccessNonchildrenOnly acc C tg (l, 1))) (some t₁) L) (some tr)
    fn L tr = some tr' →
    ∀ t it it' l, TreeLookup tr t it → TreeLookup tr' t it' →
      ((itemLookup it l).initialized = (itemLookup it' l).initialized) := by
  intro hi fn ha
  revert hi ha
  dsimp only [fn]
  induction L generalizing tr'
  · intro _ he t it it' l hl hl'
    cases he
    rw [RandomLemmas.tree_lookup_unique _ _ _ _ hl hl']
  rename_i ts L ih
  obtain ⟨tg, A⟩ := ts
  rw [List.foldr_cons]
  intro hi ha
  obtain ⟨mid, hm, ha⟩ := Option.bind_eq_some_iff.mp ha
  specialize ih _ (fun t A h => hi t A (.tail _ h)) hm
  intro t it it' l hl hl'
  have hw' := preserve_tag_count_wf (tree_access_many_helper_1 C L) hw hm
  have hmi' := tree_access_many_more_init_helper_1 C L hw
    (fun t A h => (hi t A (.tail _ h)).1) hmi hm
  obtain ⟨hcont, hin⟩ := hi tg A (.head _)
  have hu' : TreeUnique tg mid := by
    rw [TreeUnique, ← tree_access_many_helper_1 C L _ _ _ hm]
    exact hw _ hcont
  have hut : TreeUnique t mid := by
    rw [TreeUnique, ← tree_access_many_helper_1 C L _ _ _ hm]
    exact hw _ hl.1
  obtain ⟨im, hlm⟩ := unique_implies_lookup hut
  obtain ⟨am, _hlam⟩ := unique_implies_lookup hu'
  obtain ⟨a, hla⟩ := unique_implies_lookup (hw _ hcont)
  rw [ih _ _ _ l hl hlm]
  refine tree_access_many_equally_initialized_2 C tg A mid tr' hw' hmi' (unique_exists hu') ?_
    ha _ _ _ _ hlm hl'
  intro z x hz hx
  exact tree_access_many_more_initialized_1 C L _ _ hw hm _ _ _ z hla hx (hin z a hz hla)

@[rocq_alias simuliris.tree_borrows.trees_equal.trees_equal_endcall_law.tree_access_many_equally_active_initialized_1]
theorem tree_access_many_equally_active_initialized_1 (C : CallIdSet) (L : List (Tag × GMap Int AccessKind))
    (tr tr' : Tree Item) (hw : WfTree tr) (hmi : ParentsMoreInit tr)
    (hma : ParentsMoreActive tr) (hnc : NoActiveCousins C tr) :
    (∀ tg A, (tg, A) ∈ L → ∃ a, TreeLookup tr tg a ∧ ProtectorIsActive a.iprot C ∧
      ∀ (z : Int) v, A[z]? = some v → ∃ p, itemLookup a z = ⟨.init, p⟩ ∧
        p ≠ .cell ∧ (v = .write → p = .active)) →
    let fn := fun (E : List (Tag × GMap Int AccessKind)) (tr : Tree Item) =>
      E.foldr (fun (tg, L) (t : Option (Tree Item)) => t.bind fun t₁ =>
        mapFold (fun l acc (t₂ : Option (Tree Item)) =>
          t₂.bind (memoryAccessNonchildrenOnly acc C tg (l, 1))) (some t₁) L) (some tr)
    fn L tr = some tr' →
    ∀ t it it' l, TreeLookup tr t it → TreeLookup tr' t it' →
      (itemLookup it l = ⟨.init, .active⟩ ↔ itemLookup it' l = ⟨.init, .active⟩) := by
  intro hi fn ha
  revert hi ha
  dsimp only [fn]
  induction L generalizing tr'
  · intro _ he t it it' l hl hl'
    cases he
    rw [RandomLemmas.tree_lookup_unique _ _ _ _ hl hl']
  rename_i ts L ih
  obtain ⟨tg, A⟩ := ts
  rw [List.foldr_cons]
  intro hi ha
  obtain ⟨mid, hm, ha⟩ := Option.bind_eq_some_iff.mp ha
  specialize ih _ (fun t A h => hi t A (.tail _ h)) hm
  intro t it it' l hl hl'
  have hw' := preserve_tag_count_wf (tree_access_many_helper_1 C L) hw hm
  have hmem : ∀ t S, (t, S) ∈ L → TreeContains t tr := by
    intro t S h
    obtain ⟨_, h, _⟩ := hi t S (.tail _ h)
    exact h.1
  have hmi' := tree_access_many_more_init_helper_1 C L hw hmem hmi hm
  have hma' := tree_access_many_more_active_helper_1 C L hw hmem hma hm
  have hnc' := tree_access_many_no_cousins_helper_1 C L hw hmem hnc hm
  obtain ⟨a, hla, hprot, hinit⟩ := hi tg A (.head _)
  have hcont := hla.1
  have hu' : TreeUnique tg mid := by
    rw [TreeUnique, ← tree_access_many_helper_1 C L _ _ _ hm]
    exact hw _ hcont
  have hut : TreeUnique t mid := by
    rw [TreeUnique, ← tree_access_many_helper_1 C L _ _ _ hm]
    exact hw _ hl.1
  obtain ⟨im, hlm⟩ := unique_implies_lookup hut
  obtain ⟨am, hlam⟩ := unique_implies_lookup hu'
  rw [ih _ _ _ l hl hlm]
  have hpp := tree_access_many_preserve_protector_1 C L _ _ hw hm _ _ _ hla hlam
  refine tree_access_many_equally_active_initialized_2 C tg am A _ _ hw' hmi' hma' hnc'
    hlam (by rw [← hpp]; exact hprot) ?_ ha _ _ _ _ hlm hl'
  intro z k hz
  obtain ⟨p, hp, hnc, hwr⟩ := hinit z k hz
  have hi' := tree_access_many_more_initialized_1 C L _ _ hw hm _ _ _ z hla hlam (by rw [hp])
  have hcell := tree_access_many_equally_cell_1 C L _ _ hw hmem hm _ _ _ z hla hlam
  cases he : itemLookup am z with
  | mk ini q =>
    rw [he] at hi' hcell
    change ini = .init at hi'
    subst ini
    refine ⟨q, rfl, fun h => hnc ?_, fun h => ?_⟩
    · rw [hp] at hcell
      exact hcell.mpr h
    · rw [hwr h] at hp
      have hh : itemLookup am z = ⟨.init, .active⟩ := by
        refine tree_access_many_more_active_initialized_1 C L _ _ hw hmi ?_ hm _ _ _ z hla hlam hprot hp
        intro t S hs
        obtain ⟨x, hx, _, hv⟩ := hi t S (.tail _ hs)
        refine ⟨hx.1, ?_⟩
        intro i y hdom hy
        obtain ⟨v, hv'⟩ := Option.isSome_iff_exists.mp (mem_dom.mp hdom)
        obtain rfl := RandomLemmas.tree_lookup_unique _ _ _ _ hx hy
        obtain ⟨_, h, _⟩ := hv _ _ hv'
        rw [h]
      rw [he] at hh
      exact (LazyPermission.mk.inj hh).2

@[rocq_alias simuliris.tree_borrows.trees_equal.trees_equal_endcall_law.tree_access_many_more_initialized]
theorem tree_access_many_more_initialized (C : CallIdSet) (cid : CallId)
    (tr tr' : Tree Item) (hw : WfTree tr) :
    treeAccessAllProtectedInitialized C cid tr = some tr' →
    ∀ t it it' l, TreeLookup tr t it → TreeLookup tr' t it' →
      (itemLookup it l).initialized = .init → (itemLookup it' l).initialized = .init := by
  exact tree_access_many_more_initialized_1 C
    (FoldCode.enumerate FoldCode.code (treeGetAllProtectedTagsInitializedLocs cid tr).toList)
    tr tr' hw

@[rocq_alias simuliris.tree_borrows.trees_equal.trees_equal_endcall_law.tree_access_many_more_active_initialized]
theorem tree_access_many_more_active_initialized (C : CallIdSet) (cid : CallId)
    (tr tr' : Tree Item) (hw : WfTree tr) (hmi : ParentsMoreInit tr) :
    treeAccessAllProtectedInitialized C cid tr = some tr' →
    ∀ t it it' l, TreeLookup tr t it → TreeLookup tr' t it' →
      ProtectorIsActive it.iprot C → itemLookup it l = ⟨.init, .active⟩ →
      itemLookup it' l = ⟨.init, .active⟩ := by
  refine tree_access_many_more_active_initialized_1 C
    (FoldCode.enumerate FoldCode.code (treeGetAllProtectedTagsInitializedLocs cid tr).toList)
    tr tr' hw hmi ?_
  intro tg A hm
  obtain ⟨a, hla, hp, hv⟩ := (tree_all_protected_initialized_elem_of _ _ _ _ hw).mp
    (Std.ExtTreeSet.mem_toList.mp ((FoldCode.perm _ _).mem_iff.mp hm))
  refine ⟨hla.1, ?_⟩
  intro z x hdom hx
  obtain ⟨v, h⟩ := Option.isSome_iff_exists.mp (mem_dom.mp hdom)
  obtain rfl := tree_determined_unify hla.1 hla.2 hx.2
  exact ((hv z v).mp h).1

@[rocq_alias simuliris.tree_borrows.trees_equal.trees_equal_endcall_law.tree_access_many_equally_cell]
theorem tree_access_many_equally_cell (C : CallIdSet) (cid : CallId)
    (tr tr' : Tree Item) (hw : WfTree tr) :
    treeAccessAllProtectedInitialized C cid tr = some tr' →
    ∀ t it it' l, TreeLookup tr t it → TreeLookup tr' t it' →
      ((itemLookup it l).perm = .cell ↔ (itemLookup it' l).perm = .cell) := by
  refine tree_access_many_equally_cell_1 C
    (FoldCode.enumerate FoldCode.code (treeGetAllProtectedTagsInitializedLocs cid tr).toList)
    tr tr' hw ?_
  intro tg A hm
  obtain ⟨a, hla, hp, hv⟩ := (tree_all_protected_initialized_elem_of _ _ _ _ hw).mp
    (Std.ExtTreeSet.mem_toList.mp ((FoldCode.perm _ _).mem_iff.mp hm))
  exact hla.1

@[rocq_alias simuliris.tree_borrows.trees_equal.trees_equal_endcall_law.tree_access_many_equally_initialized]
theorem tree_access_many_equally_initialized (C : CallIdSet) (cid : CallId)
    (tr tr' : Tree Item) (hw : WfTree tr) (hmi : ParentsMoreInit tr) :
    treeAccessAllProtectedInitialized C cid tr = some tr' →
    ∀ t it it' l, TreeLookup tr t it → TreeLookup tr' t it' →
      ((itemLookup it l).initialized = (itemLookup it' l).initialized) := by
  refine tree_access_many_equally_initialized_1 C
    (FoldCode.enumerate FoldCode.code (treeGetAllProtectedTagsInitializedLocs cid tr).toList)
    tr tr' hw hmi ?_
  intro tg A hm
  obtain ⟨a, hla, hp, hv⟩ := (tree_all_protected_initialized_elem_of _ _ _ _ hw).mp
    (Std.ExtTreeSet.mem_toList.mp ((FoldCode.perm _ _).mem_iff.mp hm))
  refine ⟨hla.1, ?_⟩
  intro z x hdom hx
  obtain ⟨v, h⟩ := Option.isSome_iff_exists.mp (mem_dom.mp hdom)
  obtain rfl := tree_determined_unify hla.1 hla.2 hx.2
  exact ((hv z v).mp h).1

@[rocq_alias simuliris.tree_borrows.trees_equal.trees_equal_endcall_law.tree_access_many_equally_active_initialized]
theorem tree_access_many_equally_active_initialized (C : CallIdSet) (cid : CallId)
    (tr tr' : Tree Item) (hw : WfTree tr) (hmi : ParentsMoreInit tr)
    (hma : ParentsMoreActive tr) (hnc : NoActiveCousins C tr) :
    cid ∈ C →
    treeAccessAllProtectedInitialized C cid tr = some tr' →
    ∀ t it it' l, TreeLookup tr t it → TreeLookup tr' t it' →
      (itemLookup it l = ⟨.init, .active⟩ ↔ itemLookup it' l = ⟨.init, .active⟩) := by
  intro hc
  refine tree_access_many_equally_active_initialized_1 C
    (FoldCode.enumerate FoldCode.code (treeGetAllProtectedTagsInitializedLocs cid tr).toList)
    tr tr' hw hmi hma hnc ?_
  intro tg A hm
  obtain ⟨a, hla, hp, hv⟩ := (tree_all_protected_initialized_elem_of _ _ _ _ hw).mp
    (Std.ExtTreeSet.mem_toList.mp ((FoldCode.perm _ _).mem_iff.mp hm))
  refine ⟨a, hla, ⟨cid, hp, hc⟩, ?_⟩
  intro z k h
  obtain ⟨hi, hn, hact⟩ := (hv z k).mp h
  cases he : itemLookup a z with
  | mk ini p =>
    rw [he] at hi hn hact
    change ini = .init at hi
    subst ini
    exact ⟨p, rfl, hn, hact.mp⟩

@[rocq_alias simuliris.tree_borrows.trees_equal.trees_equal_endcall_law.protector_is_inactive_cids_mono]
theorem protector_is_inactive_cids_mono {prot : Option Protector} {C C' : CallIdSet}
    (hsub : C' ⊆ C) (hn : ¬ProtectorIsActive prot C) : ¬ProtectorIsActive prot C' := by
  rintro ⟨c, hc, ha⟩
  exact hn ⟨c, hc, hsub _ ha⟩

private theorem end_action_same (p q : LazyPermission) (k : AccessKind)
    (hi : p.initialized = q.initialized) (hc : p.perm = .cell ↔ q.perm = .cell)
    (ha : p = ⟨.init, .active⟩ ↔ q = ⟨.init, .active⟩) :
    (p.initialized = .init ∧ p.perm ≠ .cell ∧ (k = .write ↔ p.perm = .active)) ↔
    (q.initialized = .init ∧ q.perm ≠ .cell ∧ (k = .write ↔ q.perm = .active)) := by
  rw [← hi, ne_eq, ne_eq, ← hc]
  apply and_congr_right
  intro hin
  rcases p with ⟨i, x⟩
  rcases q with ⟨j, y⟩
  dsimp at hin hi
  subst i j
  simp only [LazyPermission.mk.injEq, true_and] at ha
  rw [ha]

@[rocq_alias simuliris.tree_borrows.trees_equal.trees_equal_endcall_law.tree_get_all_protected_initialized_idemp]
theorem tree_get_all_protected_initialized_idemp (C : CallIdSet) (cid : CallId)
    (tr tr' : Tree Item) (hw : WfTree tr) (hmi : ParentsMoreInit tr)
    (hma : ParentsMoreActive tr) (hnc : NoActiveCousins C tr) (hc : cid ∈ C)
    (ha : treeAccessAllProtectedInitialized C cid tr = some tr') :
    treeGetAllProtectedTagsInitializedLocs cid tr = treeGetAllProtectedTagsInitializedLocs cid tr' := by
  have hcnt := tree_access_many_helper_1 C
    (FoldCode.enumerate FoldCode.code (treeGetAllProtectedTagsInitializedLocs cid tr).toList)
  have hw' := preserve_tag_count_wf hcnt hw ha
  -- The pin derives the other three post-access invariants here (1059–1065).
  -- Only well-formedness is needed to characterize set membership below.
  have _hmi' := tree_access_all_protected_initialized_more_init hw hmi ha
  have _hma' := tree_access_all_protected_initialized_more_active hw hma ha
  have _hnc' := tree_access_all_protected_initialized_no_cousins hw hnc ha
  have hu : ∀ tg, TreeUnique tg tr ↔ TreeUnique tg tr' := by
    intro tg
    rw [TreeUnique, TreeUnique, hcnt tr tr' tg ha]
  have hp := tree_access_many_preserve_protector C cid _ _ hw ha
  have hi := tree_access_many_equally_initialized C cid _ _ hw hmi ha
  have hcell := tree_access_many_equally_cell C cid _ _ hw ha
  have hact := tree_access_many_equally_active_initialized C cid _ _ hw hmi hma hnc hc ha
  apply LawfulSet.ext
  rintro ⟨tg, A⟩
  rw [tree_all_protected_initialized_elem_of _ _ _ _ hw,
    tree_all_protected_initialized_elem_of _ _ _ _ hw']
  constructor
  · rintro ⟨x, hx, hprot, hh⟩
    obtain ⟨y, hy⟩ := unique_implies_lookup ((hu _).mp (hw _ hx.1))
    refine ⟨y, hy, by rw [← hp _ _ _ hx hy]; exact hprot, ?_⟩
    intro z k
    exact (hh z k).trans (end_action_same _ _ _ (hi _ _ _ z hx hy)
      (hcell _ _ _ z hx hy) (hact _ _ _ z hx hy))
  · rintro ⟨y, hy, hprot, hh⟩
    obtain ⟨x, hx⟩ := unique_implies_lookup ((hu _).mpr (hw' _ hy.1))
    refine ⟨x, hx, by rw [hp _ _ _ hx hy]; exact hprot, ?_⟩
    intro z k
    exact (hh z k).trans (end_action_same _ _ _ (hi _ _ _ z hx hy)
      (hcell _ _ _ z hx hy) (hact _ _ _ z hx hy)).symm

private theorem removed_call_inactive {C : CallIdSet} {cid : CallId} {prot : Option Protector}
    (hp : ProtectorIsForCall cid prot) : ¬ProtectorIsActive prot (C \ {cid}) := by
  rintro ⟨c, hc, ha⟩
  exact (mem_diff.mp ha).2 (mem_singleton.mpr (Option.some.inj (hc.symm.trans hp)))

private theorem remove_conflict_witness {C : CallIdSet} {cid : CallId} {tr : Tree Item}
    {tg : Tag} {it : Item} {l : Int} {r : ResConflicted}
    (hw : WfTree tr)
    (hreal : ∀ p, IsPseudoConflictedByIn C tr tg it
      (treeGetAllProtectedTagsInitializedLocs cid tr) p → p = .conflicted)
    (hl : TreeLookup tr tg it) (hp : ProtectorIsActive it.iprot C)
    (hv : (itemLookup it l).perm = .reserved r)
    (h : PseudoConflicted C tr tg l r) :
    PseudoConflicted (C \ {cid}) tr tg l r := by
  cases h with
  | conflicted => exact .conflicted
  | cousinInit tc ic hr hlc hpc hd hi hn =>
    obtain ⟨c, hc, ha⟩ := hpc
    by_cases he : c = cid
    · subst c
      suffices ResConflicted.activable = .conflicted by contradiction
      refine hreal _ ⟨tc, memEnumerateSat protectorEndAction ic.iperm, ?_,
        hl, hp, hr, ic, l, ?_, hlc, hv⟩
      · exact (tree_all_protected_initialized_elem_of _ _ _ _ hw).mpr
          ⟨ic, hlc, hc, mem_enumerate_initalized ic⟩
      · refine mem_dom.mpr (Option.isSome_iff_exists.mpr ⟨
          if (itemLookup ic l).perm = .active then .write else .read, ?_⟩)
        refine (mem_enumerate_initalized _ _ _).mpr ⟨hi, hn, ?_⟩
        by_cases he : (itemLookup ic l).perm = .active <;> simp [he]
    · exact .cousinInit tc ic hr hlc
        ⟨c, hc, mem_diff.mpr ⟨ha, fun h => he (mem_singleton.mp h)⟩⟩ hd hi hn

private theorem remove_disabled_witness {C : CallIdSet} {cid : CallId} {tr : Tree Item}
    {tg : Tag} {it : Item} {l : Int} {p : Permission} {prot : Option Protector}
    (hw : WfTree tr)
    (hreal : ∀ p, IsPseudoDisabledByIn C tr tg it
      (treeGetAllProtectedTagsInitializedLocs cid tr) p → p = .disabled)
    (hl : TreeLookup tr tg it) (hv : itemLookup it l = ⟨.lazy, p⟩)
    (h : PseudoDisabled C tr tg l p prot) :
    PseudoDisabled (C \ {cid}) tr tg l p prot := by
  cases h with
  | disabled => exact .disabled _
  | cousinActive tc ic p prot hr hlc hpc hact him hn =>
    obtain ⟨c, hc, ha⟩ := hpc
    by_cases he : c = cid
    · subst c
      suffices p = .disabled by subst p; exact .disabled _
      refine hreal _ ⟨tc, memEnumerateSat protectorEndAction ic.iperm, ?_,
        hl, hr, ic, l, ?_, hlc, ⟨cid, hc, ha⟩, hact, hv, him, hn⟩
      · exact (tree_all_protected_initialized_elem_of _ _ _ _ hw).mpr
          ⟨ic, hlc, hc, mem_enumerate_initalized ic⟩
      · apply (mem_enumerate_initalized _ _ _).mpr
        rw [hact]
        exact ⟨rfl, by decide, by simp⟩
    · exact .cousinActive tc ic p prot hr hlc
        ⟨c, hc, mem_diff.mpr ⟨ha, fun h => he (mem_singleton.mp h)⟩⟩ hact him hn

private theorem remove_disabled_parent {C : CallIdSet} {cid : CallId} {tr : Tree Item}
    {tg w : Tag} {l : Int} (hw : WfTree tr)
    (hreal : ∀ tg it p, IsPseudoDisabledByIn C tr tg it
      (treeGetAllProtectedTagsInitializedLocs cid tr) p → p = .disabled)
    (h : DisabledInPractice C tr tg w l) : DisabledInPractice (C \ {cid}) tr tg w l := by
  obtain ⟨x, incl, hr, hl, hd⟩ := h
  refine .parent x incl hr hl ?_
  generalize he : itemLookup x l = v at hd ⊢
  cases hd with
  | init => exact .init _
  | pseudo p prot h => exact .pseudo p _ (remove_disabled_witness hw (hreal _ _) hl he h)

@[rocq_alias simuliris.tree_borrows.trees_equal.trees_equal_endcall_law.tree_equal_remove_call]
theorem tree_equal_remove_call (C : CallIdSet)
    (tr₁' tr₂' tr₁ tr₂ : Tree Item) (cid : CallId) (nxtp : Tag) (nxtc : CallId)
    (hw₁ : WfTree tr₁) (hw₂ : WfTree tr₂)
    (hmi₁ : ParentsMoreInit tr₁) (hmi₂ : ParentsMoreInit tr₂)
    (hcompat₁ : TreeItemsCompatNexts tr₁ nxtp nxtc) (hcompat₂ : TreeItemsCompatNexts tr₂ nxtp nxtc)
    (hma₁ : ParentsMoreActive tr₁) (hma₂ : ParentsMoreActive tr₂)
    (hnc₁ : NoActiveCousins C tr₁) (hnc₂ : NoActiveCousins C tr₂)
    (hnd₁ : ProtectedParentsNotDisabled C tr₁) (hnd₂ : ProtectedParentsNotDisabled C tr₂)
    (hc : cid ∈ C)
    (ha₁ : treeAccessAllProtectedInitialized C cid tr₁ = some tr₁')
    (ha₂ : treeAccessAllProtectedInitialized C cid tr₂ = some tr₂')
    (he : TreeEqual C .forwards tr₁' tr₂') :
    TreeEqual (C \ {cid}) .forwards tr₁' tr₂' := by
  refine ⟨he.1, he.2.1, ?_⟩
  intro tg ht
  obtain ⟨x, y, hl₁, hl₂, heq⟩ := he.2.2 tg ht
  refine ⟨x, y, hl₁, hl₂, ?_⟩
  have hf₁ := tree_access_many_pseudo_confl_becomes_real C cid _ _ hw₁ ha₁
  have hf₂ := tree_access_many_pseudo_confl_becomes_real C cid _ _ hw₂ ha₂
  have hd₁ := tree_access_many_pseudo_dis_becomes_real C cid _ _ _ _ hw₁ hcompat₁ ha₁
  have hd₂ := tree_access_many_pseudo_dis_becomes_real C cid _ _ _ _ hw₂ hcompat₂ ha₂
  rw [tree_get_all_protected_initialized_idemp C cid _ _ hw₁ hmi₁ hma₁ hnc₁ hc ha₁] at hf₁ hd₁
  rw [tree_get_all_protected_initialized_idemp C cid _ _ hw₂ hmi₂ hma₂ hnc₂ hc ha₂] at hf₂ hd₂
  -- Keep the full preservation step of lines 1133–1144 on both trees.
  -- Only the two well-formedness facts are used by the permission cases.
  have hw₁' := preserve_tag_count_wf (tree_access_all_protected_initialized_tag_count C cid)
    hw₁ ha₁
  have hw₂' := preserve_tag_count_wf (tree_access_all_protected_initialized_tag_count C cid)
    hw₂ ha₂
  have _hmi₁' := tree_access_all_protected_initialized_more_init hw₁ hmi₁ ha₁
  have _hmi₂' := tree_access_all_protected_initialized_more_init hw₂ hmi₂ ha₂
  have _hma₁' := tree_access_all_protected_initialized_more_active hw₁ hma₁ ha₁
  have _hma₂' := tree_access_all_protected_initialized_more_active hw₂ hma₂ ha₂
  have _hnc₁' := tree_access_all_protected_initialized_no_cousins hw₁ hnc₁ ha₁
  have _hnc₂' := tree_access_all_protected_initialized_no_cousins hw₂ hnc₂ ha₂
  have _hnd₁' := tree_access_all_protected_initialized_protected_not_disabled
    hw₁ hmi₁ hnd₁ ha₁
  have _hnd₂' := tree_access_all_protected_initialized_protected_not_disabled
    hw₂ hmi₂ hnd₂ ha₂
  have _hcompat₁' := tree_access_all_protected_initialized_compat_nexts C cid nxtp nxtc
    _ _ hcompat₁ ha₁
  have _hcompat₂' := tree_access_all_protected_initialized_compat_nexts C cid nxtp nxtc
    _ _ hcompat₂ ha₂
  have hsub : C \ {cid} ⊆ C := fun _ h => (mem_diff.mp h).1
  intro l
  obtain ⟨hp, hv⟩ := heq l
  refine ⟨hp, ?_⟩
  generalize hx : itemLookup x l = v at hv ⊢
  generalize hy : itemLookup y l = u at hv ⊢
  cases hv with
  | refl => exact .refl _
  | pseudo ini r s hprot hf hg =>
    obtain ⟨c, hcall, ha⟩ := hprot
    by_cases h : c = cid
    · subst c
      exact .pseudoPostProt ini r s (removed_call_inactive hcall)
    · have hp' : ProtectorIsActive x.iprot C := ⟨c, hcall, ha⟩
      exact .pseudo ini r s ⟨c, hcall, mem_diff.mpr ⟨ha, fun hm => h (mem_singleton.mp hm)⟩⟩
        (remove_conflict_witness hw₁' (hf₁ _ _) hl₁ hp' (by rw [hx]) hf)
        (remove_conflict_witness hw₂' (hf₂ _ _) hl₂ (hp ▸ hp') (by rw [hy]) hg)
  | pseudoPostProt ini r s h =>
    exact .pseudoPostProt ini r s (protector_is_inactive_cids_mono hsub h)
  | pseudoDisabled p q hf hg =>
    exact .pseudoDisabled p q (remove_disabled_witness hw₁' (hd₁ _ _) hl₁ hx hf)
      (remove_disabled_witness hw₂' (hd₂ _ _) hl₂ hy hg)
  | disabledParent w p q hd hd' hi hcell =>
    exact .disabledParent w _ _ (remove_disabled_parent hw₁' hd₁ hd)
      (remove_disabled_parent hw₂' hd₂ hd') hi hcell
  | frozenParent ini r s w h => exact .frozenParent ini r s w h
  | directional p q ini h =>
    change OneSidedSim _ p q at h
    cases h with
    | active h => exact .directional _ _ ini (.active _ (protector_is_inactive_cids_mono hsub h))
    | resConfl h =>
      obtain ⟨c, hcall, ha⟩ := h
      by_cases h : c = cid
      · subst c
        exact .pseudoPostProt ini _ _ (removed_call_inactive hcall)
      · exact .directional _ _ ini (.resConfl _
          ⟨c, hcall, mem_diff.mpr ⟨ha, fun hm => h (mem_singleton.mp hm)⟩⟩)

@[rocq_alias simuliris.tree_borrows.trees_equal.trees_equal_endcall_law.trees_equal_remove_call]
theorem trees_equal_remove_call (C : CallIdSet)
    (trs₁' trs₂' trs₁ trs₂ : Trees) (cid : CallId) (nxtp : Tag) (nxtc : CallId)
    (hw₁ : WfTrees trs₁) (hw₂ : WfTrees trs₂)
    (hmi₁ : EachTreeParentsMoreInit trs₁) (hmi₂ : EachTreeParentsMoreInit trs₂)
    (hcompat₁ : TreesCompatNexts trs₁ nxtp nxtc) (hcompat₂ : TreesCompatNexts trs₂ nxtp nxtc)
    (hma₁ : EachTreeParentsMoreActive trs₁) (hma₂ : EachTreeParentsMoreActive trs₂)
    (hnc₁ : EachTreeNoActiveCousins C trs₁) (hnc₂ : EachTreeNoActiveCousins C trs₂)
    (hnd₁ : EachTreeProtectedParentsNotDisabled C trs₁) (hnd₂ : EachTreeProtectedParentsNotDisabled C trs₂)
    (hc : cid ∈ C)
    (ha₁ : treesAccessAllProtectedInitialized C cid trs₁ = some trs₁')
    (ha₂ : treesAccessAllProtectedInitialized C cid trs₂ = some trs₂')
    (he : TreesEqual C .forwards trs₁' trs₂') :
    TreesEqual (C \ {cid}) .forwards trs₁' trs₂' := by
  intro blk
  specialize he blk
  generalize hx : trs₁'[blk]? = x at he ⊢
  generalize hy : trs₂'[blk]? = y at he ⊢
  cases he with
  | none => exact .none
  | some he =>
    obtain ⟨a, hla, haa⟩ := trees_access_all_protected_initialized_backwards ha₁ _ _ hx
    obtain ⟨b, hlb, hab⟩ := trees_access_all_protected_initialized_backwards ha₂ _ _ hy
    exact .some (tree_equal_remove_call C _ _ a b cid nxtp nxtc
      (hw₁.1 _ _ hla) (hw₂.1 _ _ hlb) (hmi₁ _ _ hla) (hmi₂ _ _ hlb)
      (hcompat₁ _ _ hla) (hcompat₂ _ _ hlb) (hma₁ _ _ hla) (hma₂ _ _ hlb)
      (hnc₁ _ _ hla) (hnc₂ _ _ hlb) (hnd₁ _ _ hla) (hnd₂ _ _ hlb) hc haa hab he)

@[rocq_alias simuliris.tree_borrows.trees_equal.trees_equal_endcall_law.disabled_tag_at_remove_call]
theorem disabled_tag_at_remove_call (C : CallIdSet)
    (nxtp : Tag) (nxtc : CallId) (tr tr' : Tree Item) (cid : CallId) (tg : Tag) (l : Int)
    (hw : WfTree tr)
    (hmi : ParentsMoreInit tr)
    (hcompat : TreeItemsCompatNexts tr nxtp nxtc)
    (hma : ParentsMoreActive tr)
    (hnc : NoActiveCousins C tr)
    (_hnd : ProtectedParentsNotDisabled C tr)
    (hc : cid ∈ C)
    (ha : treeAccessAllProtectedInitialized C cid tr = some tr')
    (hd : DisabledTagAt C tr' tg l) :
    DisabledTagAt (C \ {cid}) tr' tg l := by
  obtain ⟨w, hwit⟩ := hd
  have he := tree_get_all_protected_initialized_idemp C cid _ _ hw hmi hma hnc hc ha
  have hd := tree_access_many_pseudo_dis_becomes_real C cid _ _ _ _ hw hcompat ha
  have hw' := preserve_tag_count_wf (tree_access_all_protected_initialized_tag_count C cid)
    hw ha
  rw [he] at hd
  obtain ⟨x, incl, hr, hl, h⟩ := hwit
  refine ⟨w, .parent x incl hr hl ?_⟩
  generalize heq : itemLookup x l = v at h ⊢
  cases h with
  | init => exact .init _
  | pseudo p prot h =>
    refine .pseudo p _ ?_
    cases h with
    | disabled => exact .disabled _
    | cousinActive tc ic p prot hrel hlu hp hact him hn =>
      obtain ⟨c, hfor, hactive⟩ := hp
      by_cases he : c = cid
      case neg =>
        exact .cousinActive tc ic p _ hrel hlu
          ⟨c, hfor, mem_diff.mpr ⟨hactive, fun h => he (mem_singleton.mp h)⟩⟩ hact him hn
      subst c
      suffices p = .disabled by subst p; exact .disabled _
      refine hd _ _ p ⟨tc, memEnumerateSat protectorEndAction ic.iperm, ?_,
        hl, hrel, ic, l, ?_, hlu, ⟨cid, hfor, hactive⟩, hact, heq, him, hn⟩
      · exact (tree_all_protected_initialized_elem_of _ _ _ _ hw').mpr
          ⟨ic, hlu, hfor, mem_enumerate_initalized ic⟩
      · apply (mem_enumerate_sat_elem_of _ _ _ _).mpr
        unfold itemLookup at hact
        cases hx : ic.iperm[l]? with
        | none => rw [hx] at hact; cases hact
        | some lp =>
          rw [hx, Option.getD_some] at hact
          subst lp
          exact ⟨_, rfl, rfl⟩

@[rocq_alias simuliris.tree_borrows.trees_equal.trees_equal_endcall_law.disabled_tag_remove_call]
theorem disabled_tag_remove_call (C : CallIdSet)
    (nxtp : Tag) (nxtc : CallId) (trs trs' : Trees) (cid : CallId) (tg : Tag) (l : Loc)
    (hw : WfTrees trs)
    (hmi : EachTreeParentsMoreInit trs)
    (hcompat : TreesCompatNexts trs nxtp nxtc)
    (hma : EachTreeParentsMoreActive trs)
    (hnc : EachTreeNoActiveCousins C trs)
    (hnd : EachTreeProtectedParentsNotDisabled C trs)
    (hc : cid ∈ C)
    (ha : treesAccessAllProtectedInitialized C cid trs = some trs')
    (hd : DisabledTag C trs' nxtp tg l) :
    DisabledTag (C \ {cid}) trs' nxtp tg l := by
  obtain ⟨hvalid, hd⟩ := hd
  refine ⟨hvalid, ?_⟩
  cases hl : trs'[l.1]? with
  | none => trivial
  | some tr' =>
    rw [hl] at hd
    obtain ⟨tr, ht, ha'⟩ := trees_access_all_protected_initialized_backwards ha _ _ hl
    exact Or.imp_left (disabled_tag_at_remove_call C nxtp nxtc tr tr' cid tg l.2
      (hw.1 _ _ ht) (hmi _ _ ht) (hcompat _ _ ht) (hma _ _ ht) (hnc _ _ ht)
      (hnd _ _ ht) hc ha') hd

end Simuliris.TreeBorrows
