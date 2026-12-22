/-
Copyright (c) Iris developers and Simuliris developers
Released under the BSD 3-Clause license as described in LICENSE.
Port of simuliris/theories/tree_borrows/trees_equal/trees_equal_preserved_by_access_base.v at 669e5f6.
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

/-! Preservation of disabling, Cell and frozen ancestor witnesses through access. -/

@[expose] public section

namespace Simuliris.TreeBorrows

open GMap

variable (C : CallIdSet)

-- The common bind inversion and per-offset specification.
private theorem item_effect {it it' : Item} {f rel r} (l : Int)
    (ha : some it' = itemApplyAccess f C rel r it) :
    it'.iprot = it.iprot ∧
    if Range'Contains r l then
      f rel (decide (ProtectorIsActive it.iprot C)) (itemLookup it l) = some (itemLookup it' l)
    else itemLookup it' l = itemLookup it l := by
  dsimp only [itemApplyAccess, permissionsApplyRange'] at ha
  obtain ⟨ps, hps, ha⟩ := Option.bind_eq_some_iff.mp ha.symm
  cases ha
  refine ⟨rfl, ?_⟩
  have h := mem_apply_range'_spec _ _ l _ _ hps
  dsimp only [itemLookup]
  split at h
  · obtain ⟨v, hv, hs⟩ := h
    rw [ite_eq_left (by assumption), hv, Option.getD_some]
    exact hs
  · rw [ite_eq_right (by assumption), h]

@[rocq_alias simuliris.tree_borrows.trees_equal.trees_equal_preserved_by_access_base.access_preserves_pseudo_disabled]
theorem access_preserves_pseudo_disabled (lp : Permission) (pr : Option Protector) (b : Bool)
    {tr tg l k acc r tr'} (hd : PseudoDisabled C tr tg l lp pr)
    (ha : treeApplyAccess (maybeNonChildrenOnly b (applyAccessPerm k)) C acc r tr = some tr') :
    PseudoDisabled C tr' tg l lp pr := by
  cases hd with
  | disabled => exact .disabled _
  | cousinActive tc ic _ _ hr hl hp hi him hc =>
    obtain ⟨ic', hs, hl'⟩ := apply_access_spec_per_node hl.1 hl.2 ha
    obtain ⟨hp', he⟩ := item_effect C l hs
    refine .cousinActive tc ic' _ _ (by rw [← access_same_rel_dec ha]; exact hr) hl'
      (by rw [hp']; exact hp) ?_ him hc
    split at he
    · rw [hi, decide_eq_true hp] at he
      generalize relDec tr acc ic.itag = rel at he
      cases b <;> cases k <;> rcases rel with (⟨_⟩|_)|_ <;>
        first | exact (Option.some.inj he).symm | contradiction
    · exact he.trans hi

@[rocq_alias simuliris.tree_borrows.trees_equal.trees_equal_preserved_by_access_base.disabled_tree_apply_access_irreversible]
theorem disabled_tree_apply_access_irreversible {tr tr' tg acc k r l b it}
    (hl : TreeLookup tr tg it) (hd : (itemLookup it l).perm = .disabled)
    (ha : treeApplyAccess (maybeNonChildrenOnly b (applyAccessPerm k)) C acc r tr = some tr') :
    ∃ it', TreeLookup tr' tg it' ∧ (itemLookup it' l).perm = .disabled := by
  obtain ⟨it', hs, hl'⟩ := apply_access_spec_per_node hl.1 hl.2 ha
  refine ⟨it', hl', ?_⟩
  have he := (item_effect C l hs).2
  split at he
  · rcases maybe_non_children_only_effect_or_nop b (applyAccessPerm k) (relDec tr acc it.itag)
      with hf|hf
    · rw [hf] at he
      unfold applyAccessPerm at he
      rw [hd] at he
      generalize relDec tr acc it.itag = rel at he
      generalize (itemLookup it l).initialized = ini at he
      generalize decide (ProtectorIsActive it.iprot C) = ip at he
      cases k <;> cases rel <;> cases ini <;> cases ip <;>
        first | contradiction | rw [← Option.some.inj he]
    · rw [hf] at he
      rw [← Option.some.inj he, hd]
  · rw [he, hd]

@[rocq_alias simuliris.tree_borrows.trees_equal.trees_equal_preserved_by_access_base.is_disabled_tree_apply_access_child]
theorem is_disabled_tree_apply_access_child {tr tr' tg acc k r l b it}
    (hl : TreeLookup tr tg it) (hd : IsDisabled C tr tg l (itemLookup it l) it.iprot)
    (hc : TreeContains acc tr) (hw : WfTree tr) (hin : Range'Contains r l)
    (ha : treeApplyAccess (maybeNonChildrenOnly b (applyAccessPerm k)) C acc r tr = some tr') :
    ¬ParentChildIn tg acc tr := by
  intro hpc
  obtain ⟨it', hs, _⟩ := apply_access_spec_per_node hl.1 hl.2 ha
  have he := (item_effect C l hs).2
  rw [ite_eq_left hin, tree_lookup_correct_tag hl] at he
  by_cases hdis : (itemLookup it l).perm = .disabled
  · rw [relDec, ite_eq_left hpc, maybe_non_children_only_no_effect _ _ _ _ _ (by intro i h; cases h)] at he
    unfold applyAccessPerm at he
    rw [hdis] at he
    cases k <;> contradiction
  generalize itemLookup it l = p at hd hdis
  cases hd with
  | init => exact (hdis rfl).elim
  | pseudo _ _ h =>
    cases h with
    | disabled => exact (hdis rfl).elim
    | cousinActive tc ic _ _ hcs hlc hp hi _ _ =>
      obtain ⟨ic', hs', _⟩ := apply_access_spec_per_node hlc.1 hlc.2 ha
      have he' := (item_effect C l hs').2
      have hn₁ := cousins_have_disjoint_children _ _ (hw _ hc) (hw _ hl.1) (hw _ hlc.1) hcs hpc
      have hn₂ : ¬ParentChildIn acc tc tr := by
        intro hpc'
        unfold relDec at hcs
        have hx : ParentChildIn tg tc tr := ParentChild_transitive _ _ _ _ hpc hpc'
        rw [ite_eq_left hx] at hcs
        split at hcs <;> cases hcs
      rw [ite_eq_left hin, tree_lookup_correct_tag hlc, relDec, ite_eq_right hn₁, ite_eq_right hn₂,
        maybe_non_children_only_no_effect _ _ _ _ _ (by intro i h; cases h), decide_eq_true hp, hi] at he'
      cases k <;> contradiction

@[rocq_alias simuliris.tree_borrows.trees_equal.trees_equal_preserved_by_access_base.is_disabled_tree_apply_access_irreversible]
theorem is_disabled_tree_apply_access_irreversible {tr tr' tg acc k r l b it}
    (hl : TreeLookup tr tg it) (hd : IsDisabled C tr tg l (itemLookup it l) it.iprot)
    (hc : TreeContains acc tr) (hw : WfTree tr)
    (ha : treeApplyAccess (maybeNonChildrenOnly b (applyAccessPerm k)) C acc r tr = some tr') :
    ∃ it', TreeLookup tr' tg it' ∧ it.iprot = it'.iprot ∧
      IsDisabled C tr' tg l (itemLookup it' l) it'.iprot := by
  obtain ⟨it', hs, hl'⟩ := apply_access_spec_per_node hl.1 hl.2 ha
  obtain ⟨hp', he⟩ := item_effect C l hs
  refine ⟨it', hl', hp'.symm, ?_⟩
  by_cases hdis : (itemLookup it l).perm = .disabled
  · obtain ⟨it₂, hl₂, hd₂⟩ := disabled_tree_apply_access_irreversible C hl hdis ha
    have heq := tree_determined_unify hl'.1 hl'.2 hl₂.2
    subst it₂
    generalize itemLookup it' l = p at hd₂ ⊢
    rcases p with ⟨(_|_), p⟩ <;> cases hd₂
    · exact .init _
    · exact .pseudo _ _ (.disabled _)
  have hchild := fun hin => is_disabled_tree_apply_access_child C hl hd hc hw hin ha
  generalize hlu : itemLookup it l = p at hd hdis he
  cases hd with
  | init => exact (hdis rfl).elim
  | pseudo lp _ h =>
    cases h with
    | disabled => exact (hdis rfl).elim
    | cousinActive tc ic _ _ hcs hlc hp hi him hcell =>
      obtain ⟨ic', hs', _⟩ := apply_access_spec_per_node hlc.1 hlc.2 ha
      have hspec := (item_effect C l hs').2
      have hsame : itemLookup it' l = ⟨.lazy, lp⟩ →
          IsDisabled C tr' tg l (itemLookup it' l) it'.iprot := by
        intro he'
        rw [he', hp']
        exact .pseudo _ _ (access_preserves_pseudo_disabled C _ _ b
          (.cousinActive tc ic _ _ hcs hlc hp hi him hcell) ha)
      split at he
      case isFalse => exact hsame he
      case isTrue hin =>
        rw [ite_eq_left hin] at hspec
        rw [tree_lookup_correct_tag hl, relDec, ite_eq_right (hchild hin)] at he
        generalize (if ParentChildIn acc tg tr then
          ForeignRelPos.parent (if ImmediateParentChildIn acc tg tr then .immediate else .furtherAway)
          else .cousin) = fr at he
        rcases maybe_non_children_only_effect_or_nop b (applyAccessPerm k) (.foreign fr) with hf|hf
        case inr =>
          rw [hf] at he
          exact hsame (Option.some.inj he).symm
        rw [hf] at he
        unfold applyAccessPerm at he
        rw [RandomLemmas.most_init_comm] at he
        generalize decide (ProtectorIsActive it.iprot C) = ip at he
        cases k <;> cases ip <;> rcases lp with _|(_|_)|_|_|_|_ <;>
          first | exact (him rfl).elim | exact (hcell rfl).elim |
            (rw [← Option.some.inj he, hp']
             exact .pseudo _ _ (access_preserves_pseudo_disabled C _ _ b
               (.cousinActive tc ic _ _ hcs hlc hp hi (by intro h; cases h) (by intro h; cases h)) ha))

@[rocq_alias simuliris.tree_borrows.trees_equal.trees_equal_preserved_by_access_base.becomes_frozen]
def BecomesFrozen (k : AccessKind) (r : Int × Nat) (l : Int) (b : Bool) (tr : Tree Item)
    (acc tg : Tag) : Prop :=
  if Range'Contains r l then k = .read ∨ ∃ i, b = true ∧ relDec tr acc tg = .foreign (.parent i)
  else True

@[rocq_alias simuliris.tree_borrows.trees_equal.trees_equal_preserved_by_access_base.becomes_disabled]
def BecomesDisabled (k : AccessKind) (r : Int × Nat) (l : Int) (b : Bool) (tr : Tree Item)
    (acc tg : Tag) : Prop :=
  if Range'Contains r l then
    k = .write ∧ ∃ f, relDec tr acc tg = .foreign f ∧ ∀ i, f = .parent i → b = false
  else False

@[rocq_alias simuliris.tree_borrows.trees_equal.trees_equal_preserved_by_access_base.becomes_not_both]
theorem becomes_not_both (k : AccessKind) (r : Int × Nat) (l : Int) (b : Bool) (tr : Tree Item)
    (acc tg : Tag) (hf : BecomesFrozen k r l b tr acc tg)
    (hd : BecomesDisabled k r l b tr acc tg) : False := by
  unfold BecomesFrozen at hf
  unfold BecomesDisabled at hd
  split at hf
  · rw [ite_eq_left (by assumption)] at hd
    obtain ⟨rfl, f, hr, hb⟩ := hd
    rcases hf with h|⟨i, rfl, hi⟩
    · contradiction
    rw [hi] at hr
    cases hr
    exact Bool.noConfusion (hb _ rfl)
  · rw [ite_eq_right (by assumption)] at hd
    exact hd

@[rocq_alias simuliris.tree_borrows.trees_equal.trees_equal_preserved_by_access_base.cell_item_apply_access_irreversible]
theorem cell_item_apply_access_irreversible {rd k r b it it'}
    (hs : itemApplyAccess (maybeNonChildrenOnly b (applyAccessPerm k)) C rd r it = some it') :
    ∀ l, (itemLookup it l).perm = .cell ↔ (itemLookup it' l).perm = .cell := by
  intro l
  have he := (item_effect C l hs.symm).2
  split at he
  · rcases maybe_non_children_only_effect_or_nop b (applyAccessPerm k) rd with hf|hf
    case inr =>
      rw [hf] at he
      rw [Option.some.inj he]
    rw [hf] at he
    generalize itemLookup it l = p at he ⊢
    generalize decide (ProtectorIsActive it.iprot C) = ip at he
    rcases p with ⟨(_|_), _|(_|_)|_|_|_|_⟩ <;> cases k <;> cases rd <;> cases ip <;>
      first | contradiction | (rw [← Option.some.inj he] <;> simp)
  · rw [he]

@[rocq_alias simuliris.tree_borrows.trees_equal.trees_equal_preserved_by_access_base.cell_tree_apply_access_irreversible]
theorem cell_tree_apply_access_irreversible {tr tr' tg acc k r b it}
    (hl : TreeLookup tr tg it)
    (ha : treeApplyAccess (maybeNonChildrenOnly b (applyAccessPerm k)) C acc r tr = some tr') :
    ∃ it', TreeLookup tr' tg it' ∧ ∀ l, (itemLookup it l).perm = .cell ↔ (itemLookup it' l).perm = .cell := by
  obtain ⟨it', hs, hl'⟩ := apply_access_spec_per_node hl.1 hl.2 ha
  exact ⟨it', hl', cell_item_apply_access_irreversible C hs.symm⟩

@[rocq_alias simuliris.tree_borrows.trees_equal.trees_equal_preserved_by_access_base.frozen_tree_apply_access_irreversible]
theorem frozen_tree_apply_access_irreversible {tr tr' tg acc k r l b it}
    (hl : TreeLookup tr tg it) (hf : (itemLookup it l).perm = .frozen)
    (hi : (itemLookup it l).initialized = .init)
    (ha : treeApplyAccess (maybeNonChildrenOnly b (applyAccessPerm k)) C acc r tr = some tr') :
    ∃ it', TreeLookup tr' tg it' ∧
      let p := itemLookup it' l
      let bf := BecomesFrozen k r l b tr acc it.itag
      let bd := BecomesDisabled k r l b tr acc it.itag
      p.initialized = .init ∧ (p.perm = .frozen ∧ bf ∨
        p.perm = .disabled ∧ bd ∧ ¬ProtectorIsActive it'.iprot C) := by
  obtain ⟨it', hs, hl'⟩ := apply_access_spec_per_node hl.1 hl.2 ha
  obtain ⟨hp, he⟩ := item_effect C l hs
  refine ⟨it', hl', ?_⟩
  dsimp only [BecomesFrozen, BecomesDisabled]
  rw [hp]
  split at he
  case isFalse hn =>
    rw [ite_eq_right hn, ite_eq_right hn, he]
    exact ⟨hi, .inl ⟨hf, trivial⟩⟩
  case isTrue hin =>
    rw [ite_eq_left hin, ite_eq_left hin]
    rcases maybe_non_children_only_effect_or_nop_strong b (applyAccessPerm k)
        (relDec tr acc it.itag) with ha'|hn
    case inr =>
      obtain ⟨he', hb, i, hr⟩ := hn (decide (ProtectorIsActive it.iprot C)) (itemLookup it l)
      rw [he'] at he
      rw [← Option.some.inj he]
      exact ⟨hi, .inl ⟨hf, .inr ⟨i, hb, hr⟩⟩⟩
    obtain ⟨he', hb⟩ := ha' (decide (ProtectorIsActive it.iprot C)) (itemLookup it l)
    rw [he'] at he
    unfold applyAccessPerm at he
    rw [hf, hi] at he
    generalize relDec tr acc it.itag = rel at he hb ⊢
    cases k with
    | read =>
      cases rel <;> cases hact : decide (ProtectorIsActive it.iprot C) <;>
        rw [hact] at he <;> rw [← Option.some.inj he] <;> exact ⟨rfl, .inl ⟨rfl, .inl rfl⟩⟩
    | write =>
      cases rel with
      | child => contradiction
      | foreign f =>
        by_cases hact : ProtectorIsActive it.iprot C
        · rw [decide_eq_true hact] at he
          contradiction
        rw [decide_eq_false hact] at he
        rw [← Option.some.inj he]
        refine ⟨rfl, .inr ⟨rfl, ⟨rfl, f, rfl, ?_⟩, hact⟩⟩
        rintro i rfl
        rcases hb with hb|hb
        · exact Bool.eq_false_iff.mpr hb
        · exact (hb i rfl).elim

@[rocq_alias simuliris.tree_borrows.trees_equal.trees_equal_preserved_by_access_base.parent_has_perm_similarly_disabled_after_access]
theorem parent_has_perm_similarly_disabled_after_access {pp tr tr' tg acc k r l b it}
    (hl : TreeLookup tr tg it) (hf : (itemLookup it l).perm = pp)
    (him : pp ≠ .reservedIM) (hc : pp ≠ .cell)
    (hi : (itemLookup it l).initialized = .init)
    (ha : treeApplyAccess (maybeNonChildrenOnly b (applyAccessPerm k)) C acc r tr = some tr') :
    ∃ it', TreeLookup tr' tg it' ∧
      let p := itemLookup it' l
      let bd := BecomesDisabled k r l b tr acc it.itag
      p.initialized = .init ∧ (bd → p.perm = .disabled ∧ ¬ProtectorIsActive it'.iprot C) := by
  obtain ⟨it', hs, hl'⟩ := apply_access_spec_per_node hl.1 hl.2 ha
  obtain ⟨hp, he⟩ := item_effect C l hs
  refine ⟨it', hl', ?_⟩
  dsimp only [BecomesDisabled]
  rw [hp]
  split at he
  case isFalse hn =>
    rw [ite_eq_right hn, he]
    exact ⟨hi, False.elim⟩
  case isTrue hin =>
    rw [ite_eq_left hin]
    rcases maybe_non_children_only_effect_or_nop_strong b (applyAccessPerm k)
        (relDec tr acc it.itag) with ha'|hn
    case inr =>
      obtain ⟨he', hb, i, hr⟩ := hn (decide (ProtectorIsActive it.iprot C)) (itemLookup it l)
      rw [he'] at he
      rw [← Option.some.inj he]
      refine ⟨hi, ?_⟩
      rintro ⟨_, f, hrel, hb'⟩
      rw [hr] at hrel
      cases hrel
      exact (Bool.noConfusion (hb.symm.trans (hb' i rfl)))
    rw [(ha' _ _).1] at he
    unfold applyAccessPerm at he
    rw [hf, hi] at he
    constructor
    · obtain ⟨new, _, he⟩ := Option.bind_eq_some_iff.mp he
      obtain ⟨validated, _, he⟩ := Option.bind_eq_some_iff.mp he
      rw [← Option.some.inj he]
      cases requiresInit (relDec tr acc it.itag) <;> rfl
    · rintro ⟨rfl, f, hrel, _⟩
      rw [hrel] at he
      by_cases hact : ProtectorIsActive it.iprot C
      · rw [decide_eq_true hact] at he
        cases pp <;> contradiction
      rw [decide_eq_false hact] at he
      refine ⟨?_, hact⟩
      cases pp <;> first | contradiction | rw [← Option.some.inj he]

@[rocq_alias simuliris.tree_borrows.trees_equal.trees_equal_preserved_by_access_base.disabled_in_practice_tree_apply_access_irreversible]
theorem disabled_in_practice_tree_apply_access_irreversible {tr tr' tg acc k r w l b}
    (hd : DisabledInPractice C tr tg w l) (hc : TreeContains acc tr) (hw : WfTree tr)
    (ha : treeApplyAccess (maybeNonChildrenOnly b (applyAccessPerm k)) C acc r tr = some tr') :
    DisabledInPractice C tr' tg w l := by
  obtain ⟨it, inc, hr, hl, hp⟩ := hd
  obtain ⟨it', hl', _, hp'⟩ := is_disabled_tree_apply_access_irreversible C hl hp hc hw ha
  exact .parent it' inc (by rw [← access_same_rel_dec ha]; exact hr) hl' hp'

@[rocq_alias simuliris.tree_borrows.trees_equal.trees_equal_preserved_by_access_base.disabled_tag_at_tree_apply_access_irreversible]
theorem disabled_tag_at_tree_apply_access_irreversible {tr tr' tg acc k r l b}
    (hd : DisabledTagAt C tr tg l) (hc : TreeContains acc tr) (hw : WfTree tr)
    (ha : treeApplyAccess (maybeNonChildrenOnly b (applyAccessPerm k)) C acc r tr = some tr') :
    DisabledTagAt C tr' tg l := by
  obtain ⟨w, h⟩ := hd
  exact ⟨w, disabled_in_practice_tree_apply_access_irreversible C h hc hw ha⟩

@[rocq_alias simuliris.tree_borrows.trees_equal.trees_equal_preserved_by_access_base.disabled_tag_tree_apply_access_irreversible]
theorem disabled_tag_tree_apply_access_irreversible {trs trs' tg acc k r blk l b nxtp}
    (hd : DisabledTag C trs nxtp tg l) (hc : TreesContain acc trs blk) (hw : WfTrees trs)
    (ha : applyWithinTrees (treeApplyAccess (maybeNonChildrenOnly b (applyAccessPerm k)) C acc r)
      blk trs = some trs') :
    DisabledTag C trs' nxtp tg l := by
  unfold applyWithinTrees at ha
  obtain ⟨tr, ht, ha⟩ := Option.bind_eq_some_iff.mp ha
  obtain ⟨tr', ha', ha⟩ := Option.bind_eq_some_iff.mp ha
  cases ha
  by_cases he : l.1 = blk
  case neg =>
    unfold DisabledTag
    rw [lookup_insert_ne he]
    exact hd
  subst blk
  unfold TreesContain TreesAtBlock at hc
  rw [ht] at hc
  obtain ⟨hv, hd⟩ := hd
  refine ⟨hv, ?_⟩
  rw [Std.ExtTreeMap.getElem?_insert_self]
  rw [ht] at hd
  rcases hd with hd|hn
  · exact Or.inl (disabled_tag_at_tree_apply_access_irreversible C hd hc (hw.1 _ _ ht) ha')
  · exact Or.inr (fun h => hn ((access_preserves_tags ha').mpr h))

end Simuliris.TreeBorrows
