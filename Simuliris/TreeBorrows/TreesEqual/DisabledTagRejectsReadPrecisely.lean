/-
Copyright (c) Iris developers and Simuliris developers
Released under the BSD 3-Clause license as described in LICENSE.
Port of simuliris/theories/tree_borrows/trees_equal/disabled_tag_rejects_read_precisely.v at 669e5f6.
-/
module

public import Iris.ProofMode
public import Simuliris.BaseLogic.GenSimProg
public import Simuliris.Simulation.Slsls
public import Simuliris.Simulation.GenLogRel
public import Simuliris.TreeBorrows.Defs
public import Simuliris.TreeBorrows.StepsWf
public import Simuliris.TreeBorrows.TreesEqual.DisabledInPractice

import Iris.BI.Lib.Fractional
import Iris.Instances.Lib.GhostMap
import Simuliris.Simulation.Lifting
import Simuliris.TreeBorrows.TkmapView
import Simuliris.TreeBorrows.StepsProgress
import Simuliris.TreeBorrows.TreesEqual.RandomLemmas

/-! Disabled tags preclude access. Classify failed reads with no interior mutability. -/

@[expose] public section

namespace Simuliris.TreeBorrows

open Stdpp GMap
variable (C : CallIdSet)

private theorem child_access_succeeds_at {tr tr' : Tree Item} {acc : AccessKind} {tg wit : Tag}
    {it : Item} {l : Int} {b : Bool} {r : Range'}
    (hr : Range'Contains r l) (hl : TreeLookup tr wit it)
    (ha : memoryAccessMaybeNonchildrenOnly b acc C tg r tr = some tr') :
    (maybeNonChildrenOnly b (applyAccessPerm acc) (relDec tr tg it.itag)
      (decide (ProtectorIsActive it.iprot C)) (itemLookup it l)).isSome := by
  obtain ⟨it', hi, _⟩ := apply_access_spec_per_node
    (fn := maybeNonChildrenOnly b (applyAccessPerm acc)) (cids := C) (r := r) (accessTag := tg)
    hl.1 hl.2 ha
  have h := Option.isSome_iff_exists.mpr ⟨it', hi.symm⟩
  dsimp only [itemApplyAccess, permissionsApplyRange'] at h
  exact (mem_apply_range'_success_condition _ _ _).mpr (is_Some_ignore_bind.mp h) _ hr

@[rocq_alias simuliris.tree_borrows.trees_equal.disabled_tag_rejects_read_precisely.pseudo_disabled_no_child_access]
theorem pseudo_disabled_no_child_access (tr : Tree Item) (acc : AccessKind) (tg : Tag)
    (it : Item) (l : Int) (b : Bool) (r : Range') (lp : Permission)
    (hw : WfTree tr) (hr : Range'Contains r l) (hp : ParentChildIn it.itag tg tr)
    (hl : TreeLookup tr it.itag it) (hi : itemLookup it l = ⟨.lazy, lp⟩)
    (hd : PseudoDisabled C tr it.itag l lp it.iprot) :
    memoryAccessMaybeNonchildrenOnly b acc C tg r tr = none := by
  cases hd with
  | disabled =>
    cases he : memoryAccessMaybeNonchildrenOnly b acc C tg r tr with
    | none => rfl
    | some tr' =>
      have hs := child_access_succeeds_at C hr hl he
      rw [relDec, ite_eq_left hp,
        maybe_non_children_only_no_effect _ _ _ _ _ (by intro i h; cases h), hi] at hs
      cases acc <;> cases hs
  | cousinActive tc ic _ _ hrel hc hprot hact _ _ =>
    cases he : memoryAccessMaybeNonchildrenOnly b acc C tg r tr with
    | none => rfl
    | some tr' =>
      have hs := child_access_succeeds_at C hr hc he
      have hf : relDec tr tg ic.itag = .foreign .cousin := by
        have htag := tree_lookup_correct_tag hc
        subst tc
        have hn : ¬ ParentChildIn ic.itag tg tr := fun h =>
          cousins_have_disjoint_children it.itag ic.itag (hw _ (contains_child hp hl.1))
            (hw _ hl.1) (hw _ hc.1) hrel hp h
        have hn' : ¬ ParentChildIn tg ic.itag tr := by
          intro h
          unfold relDec at hrel
          split at hrel
          · contradiction
          · rw [ite_eq_left (ParentChild_transitive _ _ _ _ hp h)] at hrel
            cases hrel
        rw [relDec, ite_eq_right hn, ite_eq_right hn']
      rw [hf, maybe_non_children_only_no_effect _ _ _ _ _ (by intro i h; cases h),
        decide_eq_true hprot, hact] at hs
      cases acc <;> cases hs

@[rocq_alias simuliris.tree_borrows.trees_equal.disabled_tag_rejects_read_precisely.is_disabled_no_child_access]
theorem is_disabled_no_child_access (tr : Tree Item) (acc : AccessKind) (tg wit : Tag)
    (it : Item) (l : Int) (b : Bool) (r : Range') (hw : WfTree tr) (hr : Range'Contains r l)
    (hp : ParentChildIn wit tg tr) (hl : TreeLookup tr wit it)
    (hd : IsDisabled C tr wit l (itemLookup it l) it.iprot) :
    memoryAccessMaybeNonchildrenOnly b acc C tg r tr = none := by
  have ht := tree_lookup_correct_tag hl
  subst wit
  generalize hi : itemLookup it l = p at hd
  cases hd with
  | init =>
    cases he : memoryAccessMaybeNonchildrenOnly b acc C tg r tr with
    | none => rfl
    | some tr' =>
      have hs := child_access_succeeds_at C hr hl he
      rw [relDec, ite_eq_left hp,
        maybe_non_children_only_no_effect _ _ _ _ _ (by intro i h; cases h), hi] at hs
      cases acc <;> cases hs
  | pseudo lp _ hd => exact pseudo_disabled_no_child_access C tr acc tg it l b r lp hw hr hp hl hi hd

@[rocq_alias simuliris.tree_borrows.trees_equal.disabled_tag_rejects_read_precisely.disabled_in_practice_no_access]
theorem disabled_in_practice_no_access (tr : Tree Item) (acc : AccessKind) (wit tg : Tag)
    (l : Int) (b : Bool) (r : Range') (hw : WfTree tr) (hr : Range'Contains r l)
    (hd : DisabledInPractice C tr tg wit l) :
    memoryAccessMaybeNonchildrenOnly b acc C tg r tr = none := by
  cases hd with
  | parent it incl hrel hl hd =>
    refine is_disabled_no_child_access C tr acc tg wit it l b r hw hr ?_ hl hd
    unfold relDec at hrel
    split at hrel
    · assumption
    · contradiction

@[rocq_alias simuliris.tree_borrows.trees_equal.disabled_tag_rejects_read_precisely.disabled_tag_no_access]
theorem disabled_tag_no_access (b : Bool) (tr : Tree Item) (acc : AccessKind) (tg : Tag)
    (l : Int) (r : Range') (hw : WfTree tr) (hd : DisabledTagAt C tr tg l)
    (hr : Range'Contains r l) : memoryAccessMaybeNonchildrenOnly b acc C tg r tr = none := by
  obtain ⟨wit, hd⟩ := hd
  exact disabled_in_practice_no_access C tr acc wit tg l b r hw hr hd

private theorem foreign_read_failure (it : Item) (l : Int) (pos : ForeignRelPos)
    (hn : ItemProtectedAllParentsNotDisabled C l it it)
    (hf : applyAccessPerm .read (.foreign pos) (decide (ProtectorIsActive it.iprot C))
      (itemLookup it l) = none) :
    itemLookup it l = ⟨.init, .active⟩ ∧ ProtectorIsActive it.iprot C := by
  unfold ItemProtectedAllParentsNotDisabled at hn
  generalize itemLookup it l = p at hf hn ⊢
  by_cases hp : ProtectorIsActive it.iprot C
  · rw [decide_eq_true hp] at hf
    rcases p with ⟨(_|_), _|(_|_)|_|_|_|_⟩ <;> try cases hf
    · exact ⟨rfl, hp⟩
    · rcases hn rfl hp with h | h
      · exact False.elim (h rfl)
      · cases h
  · rw [decide_eq_false hp] at hf
    rcases p with ⟨(_|_), _|(_|_)|_|_|_|_⟩ <;> cases hf

@[rocq_alias simuliris.tree_borrows.trees_equal.disabled_tag_rejects_read_precisely.read_fails_disabled_tag_or_prot_act_child]
theorem read_fails_disabled_tag_or_prot_act_child (b : Bool) (tg : Tag) (ittg : Item)
    (r : Range') (tr : Tree Item) (hw : WfTree tr) (hn : ProtectedParentsNotDisabled C tr)
    (hna : NoActiveCousins C tr) (hl : TreeLookup tr tg ittg)
    (hno : ∀ l, Range'Contains r l →
      (itemLookup ittg l).perm ≠ .reservedIM ∧ (itemLookup ittg l).perm ≠ .cell)
    (hf : memoryAccessMaybeNonchildrenOnly b .read C tg r tr = none) :
    ∃ l, Range'Contains r l ∧ (DisabledTagAt C tr tg l ∨ (ActiveChild C tr tg l ∧ b = false)) := by
  have he := (apply_access_fail_condition tr C tg r
    (maybeNonChildrenOnly b (applyAccessPerm .read))).mpr hf
  obtain ⟨it, hex, hi⟩ := (existsNode_eqv_existential _ _).mp he
  have hit := exists_node_to_tree_lookup _ _ hw hex
  dsimp only [itemApplyAccess, permissionsApplyRange'] at hi
  rw [Option.bind_eq_none_iff] at hi
  have hfail := (mem_apply_range'_fail_condition it.iperm
    (fun old => maybeNonChildrenOnly b (applyAccessPerm .read) (relDec tr tg it.itag)
      (decide (ProtectorIsActive it.iprot C)) (old.getD ⟨.lazy, it.initp⟩)) r).mp (by
        cases ha : memApplyRange' _ r it.iperm with
        | none => rfl
        | some m => exact False.elim (by have h := hi m ha; cases h))
  obtain ⟨l, hr, hp⟩ := hfail
  change maybeNonChildrenOnly b (applyAccessPerm .read) (relDec tr tg it.itag)
    (decide (ProtectorIsActive it.iprot C)) (itemLookup it l) = none at hp
  have hu := hw _ hit.1
  have hn' := (every_child_ParentChildIn _ _ _ hw hu).mp (hn it.itag l) it hit.2 _ hu (.inl rfl)
  have hself := (every_node_iff_every_lookup (fun t h => unique_lookup _ _ (hw t h))).mp hn'
    _ _ hit rfl
  refine ⟨l, hr, ?_⟩
  cases hrel : relDec tr tg it.itag with
  | foreign pos =>
    rw [hrel] at hp
    cases pos with
    | parent ii =>
      cases b with
      | true => contradiction
      | false =>
        have h := foreign_read_failure C it l (.parent ii) hself hp
        exact .inr ⟨⟨it, ii, hit, by rw [rel_dec_flip2, hrel]; rfl, h⟩, rfl⟩
    | cousin =>
      rw [maybe_non_children_only_no_effect _ _ _ _ _ (by intro i h; cases h)] at hp
      obtain ⟨ha, hp⟩ := foreign_read_failure C it l .cousin hself hp
      refine .inl ⟨tg, .parent ittg .this (rel_dec_refl ..) hl ?_⟩
      specialize hna _ _ _ _ l hl hit hrel
      have hna' : ¬ActiveOrProtInit C ittg l := fun h => hna h (by rw [ha])
      have hni := hno l hr
      unfold ActiveOrProtInit at hna'
      generalize itemLookup ittg l = p at hna' hni ⊢
      rcases p with ⟨(_|_), p⟩
      · rcases p with _|(_|_)|_|_|_|_
        · exact False.elim (hni.2 rfl)
        · exact False.elim (hna' (.inr ⟨.inr (.inr (.inr rfl)), rfl⟩))
        · exact False.elim (hna' (.inr ⟨.inr (.inr (.inl rfl)), rfl⟩))
        · exact False.elim (hni.1 rfl)
        · exact False.elim (hna' (.inl rfl))
        · exact False.elim (hna' (.inr ⟨.inr (.inl rfl), rfl⟩))
        · exact .init _
      · exact .pseudo _ _ (.cousinActive _ it p _ hrel hit hp ha hni.1 hni.2)
  | child incl =>
    rw [hrel, maybe_non_children_only_no_effect _ _ _ _ _ (by intro i h; cases h)] at hp
    refine .inl ⟨it.itag, .parent it incl hrel hit ?_⟩
    generalize itemLookup it l = p at hp ⊢
    rcases p with ⟨ini, _|(_|_)|_|_|_|_⟩ <;>
      dsimp only [applyAccessPerm, applyAccessPermInner, requiresInit] at hp
    case disabled =>
      cases ini
      · exact .init _
      · exact .pseudo _ _ (.disabled _)
    all_goals
      rw [RandomLemmas.most_init_comm] at hp
      cases h : decide (ProtectorIsActive it.iprot C) <;> rw [h] at hp <;> cases hp

end Simuliris.TreeBorrows
