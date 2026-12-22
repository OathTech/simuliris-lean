/-
Copyright (c) Iris developers and Simuliris developers
Released under the BSD 3-Clause license as described in LICENSE.
Port of simuliris/theories/tree_borrows/trees_equal/trees_equal_create_child.v at 669e5f6.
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

/-! Creating a child preserves old witnesses and the tree relation. -/

@[expose] public section

namespace Simuliris.TreeBorrows

open Stdpp GMap

section Utils
variable (C : CallIdSet)

@[rocq_alias simuliris.tree_borrows.trees_equal.trees_equal_create_child.create_child_irreversible]
theorem create_child_irreversible {tr tr' : Tree Item} {tg old new : Tag}
    {it : Item} {pk : PointerKind} {im : InteriorMut} {rk : RetagKind} {cid : CallId}
    (hl : TreeLookup tr tg it) (hne : new ≠ tg)
    (ha : createChild C old new pk im rk cid tr = some tr') : TreeLookup tr' tg it := by
  unfold createChild at ha
  obtain ⟨x, hx, ha⟩ := Option.bind_eq_some_iff.mp ha
  cases ha
  have ht := new_item_has_tag _ _ _ _ _ _ hx
  refine ⟨insert_preserves_exists x tr (IsTag old) _ hl.1, ?_⟩
  exact (insert_true_preserves_every tr x (IsTag old) (fun y => IsTag tg y → y = it)
    (fun h => (hne (ht.symm.trans h)).elim)).mp hl.2

@[rocq_alias simuliris.tree_borrows.trees_equal.trees_equal_create_child.disabled_in_practice_create_child_irreversible]
theorem disabled_in_practice_create_child_irreversible
    {tr tr' : Tree Item} {tg old new : Tag}
    {pk : PointerKind} {im : InteriorMut} {rk : RetagKind} {cid : CallId} {w : Tag} {l : Int}
    (hne : new ≠ tg) (hne' : new ≠ w) (hn : ¬TreeContains new tr)
    (hd : DisabledInPractice C tr tg w l)
    (ha : createChild C old new pk im rk cid tr = some tr') :
    DisabledInPractice C tr' tg w l := by
  obtain ⟨x, incl, hr, hl, hp⟩ := hd
  refine .parent x incl ((create_child_same_rel_dec hne hne' ha).symm.trans hr)
    (create_child_irreversible C hl hne' ha) ?_
  generalize itemLookup x l = p at hp ⊢
  cases hp with
  | init => exact .init _
  | pseudo lp _ h =>
    refine .pseudo lp _ ?_
    cases h with
    | disabled => exact .disabled _
    | cousinActive tc ic _ _ hrc hlc hpc hv him hc =>
      have hne'' : new ≠ tc := by rintro rfl; exact hn hlc.1
      exact .cousinActive tc ic _ _ ((create_child_same_rel_dec hne' hne'' ha).symm.trans hrc)
        (create_child_irreversible C hlc hne'' ha) hpc hv him hc

@[rocq_alias simuliris.tree_borrows.trees_equal.trees_equal_create_child.disabled_tag_at_create_child_irreversible]
theorem disabled_tag_at_create_child_irreversible
    {tr tr' : Tree Item} {tg old new : Tag}
    {pk : PointerKind} {im : InteriorMut} {rk : RetagKind} {cid : CallId} {l : Int}
    (hne : new ≠ tg) (hn : ¬TreeContains new tr)
    (hd : DisabledTagAt C tr tg l)
    (ha : createChild C old new pk im rk cid tr = some tr') :
    DisabledTagAt C tr' tg l := by
  obtain ⟨w, hd⟩ := hd
  refine ⟨w, disabled_in_practice_create_child_irreversible C hne ?_ hn hd ha⟩
  intro he
  subst w
  obtain ⟨_, _, _, hl, _⟩ := hd
  exact hn hl.1

@[rocq_alias simuliris.tree_borrows.trees_equal.trees_equal_create_child.disabled_tag_create_child_irreversible]
theorem disabled_tag_create_child_irreversible {trs trs' : Trees} {blk : Block} {tg old new : Tag}
    {pk : PointerKind} {im : InteriorMut} {rk : RetagKind} {cid : CallId} {l : Loc} {nxtp : Int}
    (hne : new ≠ tg) (hn : ¬TreesContain new trs blk) (hd : DisabledTag C trs nxtp tg l)
    (ha : applyWithinTrees (createChild C old new pk im rk cid) blk trs = some trs') :
    DisabledTag C trs' nxtp tg l := by
  unfold applyWithinTrees at ha
  obtain ⟨tr, hl, ha⟩ := Option.bind_eq_some_iff.mp ha
  obtain ⟨tr', hs, ha⟩ := Option.bind_eq_some_iff.mp ha
  cases ha
  obtain ⟨hv, hd⟩ := hd
  refine ⟨hv, ?_⟩
  by_cases he : l.1 = blk
  · subst blk
    rw [Std.ExtTreeMap.getElem?_insert_self]
    rw [hl] at hd
    unfold TreesContain TreesAtBlock at hn
    rw [hl] at hn
    exact hd.imp (fun h => disabled_tag_at_create_child_irreversible C hne hn h hs)
      (fun h hc => h (insertion_minimal_tags hne hc hs))
  · rw [lookup_insert_ne he]
    exact hd

@[rocq_alias simuliris.tree_borrows.trees_equal.trees_equal_create_child.frozen_in_practice_create_child_irreversible]
theorem frozen_in_practice_create_child_irreversible
    {tr tr' : Tree Item} {tg old new : Tag}
    {pk : PointerKind} {im : InteriorMut} {rk : RetagKind} {cid : CallId} {w : Tag} {l : Int}
    (hne : new ≠ tg) (hne' : new ≠ w)
    (hf : FrozenInPractice tr tg w l)
    (ha : createChild C old new pk im rk cid tr = some tr') :
    FrozenInPractice tr' tg w l := by
  obtain ⟨x, incl, hr, hl, hp, hi⟩ := hf
  exact .mk x incl ((create_child_same_rel_dec hne hne' ha).symm.trans hr)
    (create_child_irreversible C hl hne' ha) hp hi

@[rocq_alias simuliris.tree_borrows.trees_equal.trees_equal_create_child.rel_dec_equal_ParentChildIn_equiv]
theorem rel_dec_equal_ParentChildIn_equiv (tr₁ tr₂ : Tree Item)
    (hc : ∀ tg, TreeContains tg tr₁ ↔ TreeContains tg tr₂)
    (he : ∀ t u, relDec tr₁ t u = relDec tr₂ t u) (t u : Tag) :
    (ParentChildIn t u tr₁ ↔ ParentChildIn t u tr₂) ∧
    (ImmediateParentChildIn t u tr₁ ↔ ImmediateParentChildIn t u tr₂) := by
  specialize he u t
  unfold relDec at he
  by_cases h₁ : ParentChildIn t u tr₁ <;> by_cases h₂ : ParentChildIn t u tr₂ <;>
    simp only [h₁, h₂, ↓reduceIte] at he
  case pos =>
    refine ⟨iff_of_true h₁ h₂, ?_⟩
    by_cases hin : TreeContains t tr₁
    case neg =>
      exact iff_of_true (ImmediateParentChildIn_parent_not_in _ _ _ hin)
        (ImmediateParentChildIn_parent_not_in _ _ _ (mt (hc t).mpr hin))
    have hin' := (hc t).mp hin
    by_cases h : t = u
    · subst u
      exact iff_of_false (fun hp => strict_parent_self_impossible hin (Immediate_is_StrictParentChild _ _ _ hp))
        (fun hp => strict_parent_self_impossible hin' (Immediate_is_StrictParentChild _ _ _ hp))
    have hn₁ : ¬ParentChildIn u t tr₁ := fun h' => strict_parent_self_impossible hin
      (StrictParentChild_transitive _ _ _ _ (h₁.resolve_left h) (h'.resolve_left (Ne.symm h)))
    have hn₂ : ¬ParentChildIn u t tr₂ := fun h' => strict_parent_self_impossible hin'
      (StrictParentChild_transitive _ _ _ _ (h₂.resolve_left h) (h'.resolve_left (Ne.symm h)))
    rw [ite_eq_right hn₁, ite_eq_right hn₂] at he
    by_cases hi₁ : ImmediateParentChildIn t u tr₁ <;> by_cases hi₂ : ImmediateParentChildIn t u tr₂ <;>
      simp [hi₁, hi₂] at he ⊢
  · contradiction
  · contradiction
  · exact ⟨iff_of_false h₁ h₂, iff_of_false
      (fun h => h₁ (.inr (Immediate_is_StrictParentChild _ _ _ h)))
      (fun h => h₂ (.inr (Immediate_is_StrictParentChild _ _ _ h)))⟩

@[rocq_alias simuliris.tree_borrows.trees_equal.trees_equal_create_child.rel_dec_equal_ParentChildIn_equiv_lift]
theorem rel_dec_equal_ParentChildIn_equiv_lift (tr₁ tr₂ : Tree Item)
    (hc : ∀ tg, TreeContains tg tr₁ ↔ TreeContains tg tr₂)
    (he : ∀ t u, relDec tr₁ t u = relDec tr₂ t u) :
    (∀ t u, ParentChildIn t u tr₁ ↔ ParentChildIn t u tr₂) ∧
    (∀ t u, StrictParentChildIn t u tr₁ ↔ StrictParentChildIn t u tr₂) ∧
    (∀ t u, ImmediateParentChildIn t u tr₁ ↔ ImmediateParentChildIn t u tr₂) := by
  have hh := rel_dec_equal_ParentChildIn_equiv _ _ hc he
  refine ⟨fun t u => (hh t u).1, ?_, fun t u => (hh t u).2⟩
  intro t u
  by_cases hin : TreeContains t tr₁
  case neg =>
    have absent : ∀ tr, ¬TreeContains t tr → StrictParentChildIn t u tr := by
      intro tr hn
      rw [StrictParentChildIn, everySubtree_eqv_universal]
      intro br hb ht
      exfalso
      apply hn
      rw [TreeContains, existsNode_iff_exists_root, existsSubtree_eqv_existential]
      exact ⟨br, hb, ht⟩
    exact iff_of_true (absent _ hin) (absent _ (mt (hc _).mpr hin))
  by_cases h : t = u
  · subst u
    exact iff_of_false (strict_parent_self_impossible hin) (strict_parent_self_impossible ((hc _).mp hin))
  exact ⟨fun hs => ((hh t u).1.mp (.inr hs)).resolve_left h,
    fun hs => ((hh t u).1.mpr (.inr hs)).resolve_left h⟩

private theorem parent_after_insert {tr₁ tr₂ : Tree Item} {old : Tag} {x : Item}
    (h₁ : TreeContains old tr₁) (h₂ : TreeContains old tr₂)
    (hn₁ : ¬TreeContains x.itag tr₁) (hn₂ : ¬TreeContains x.itag tr₂)
    (he : ∀ t u, StrictParentChildIn t u tr₁ ↔ StrictParentChildIn t u tr₂)
    (t u : Tag) :
    ParentChildIn t u (insertChildAt tr₁ x (IsTag old)) ↔
    ParentChildIn t u (insertChildAt tr₂ x (IsTag old)) := by
  have hne : x.itag ≠ old := fun h => hn₁ (h.symm ▸ h₁)
  by_cases ht : t = x.itag <;> by_cases hu : u = x.itag
  · subst t u
    exact iff_of_true (.inl rfl) (.inl rfl)
  · subst t
    exact iff_of_false (fun h => inserted_not_strict_parent _ _ _ h₁ hn₁ _
      (h.resolve_left (Ne.symm hu))) (fun h => inserted_not_strict_parent _ _ _ h₂ hn₂ _
      (h.resolve_left (Ne.symm hu)))
  · subst u
    have hp₁ := insert_produces_ParentChild old x.itag x tr₁ rfl hne
    have hp₂ := insert_produces_ParentChild old x.itag x tr₂ rfl hne
    by_cases ho : t = old
    · subst t
      exact iff_of_true hp₁ hp₂
    constructor
    · intro hp
      have hs := insert_produces_minimal_ParentChild _ _ _ _ (Ne.symm ht) hne ho hn₁
        (hp.resolve_left ht)
      exact ParentChild_transitive _ _ _ _ (.inr
        ((insert_eqv_strict_rel _ _ _ _ _ (Ne.symm ht) hne).mp ((he _ _).mp hs))) hp₂
    · intro hp
      have hs := insert_produces_minimal_ParentChild _ _ _ _ (Ne.symm ht) hne ho hn₂
        (hp.resolve_left ht)
      exact ParentChild_transitive _ _ _ _ (.inr
        ((insert_eqv_strict_rel _ _ _ _ _ (Ne.symm ht) hne).mp ((he _ _).mpr hs))) hp₁
  · exact or_congr_right <|
      (insert_eqv_strict_rel t u x _ _ (Ne.symm ht) (Ne.symm hu)).symm.trans
        ((he _ _).trans (insert_eqv_strict_rel _ _ _ _ _ (Ne.symm ht) (Ne.symm hu)))

private theorem immediate_after_insert {tr₁ tr₂ : Tree Item} {old : Tag} {x : Item}
    (h₁ : TreeContains old tr₁) (h₂ : TreeContains old tr₂)
    (hn₁ : ¬TreeContains x.itag tr₁) (hn₂ : ¬TreeContains x.itag tr₂)
    (hw₁ : WfTree (insertChildAt tr₁ x (IsTag old)))
    (hw₂ : WfTree (insertChildAt tr₂ x (IsTag old)))
    (hc : ∀ t, TreeContains t tr₁ ↔ TreeContains t tr₂)
    (he : ∀ t u, ImmediateParentChildIn t u tr₁ ↔ ImmediateParentChildIn t u tr₂)
    (t u : Tag) :
    ImmediateParentChildIn t u (insertChildAt tr₁ x (IsTag old)) ↔
    ImmediateParentChildIn t u (insertChildAt tr₂ x (IsTag old)) := by
  have hne : x.itag ≠ old := fun h => hn₁ (h.symm ▸ h₁)
  by_cases ht : t = x.itag <;> by_cases hu : u = x.itag
  · subst t u
    have hu₁ := hw₁ x.itag (insert_true_produces_exists x _ _ _ rfl h₁)
    have hu₂ := hw₂ x.itag (insert_true_produces_exists x _ _ _ rfl h₂)
    exact iff_of_false (fun h => immediate_parent_child_not_equal _ _ _ hu₁ hu₁ h rfl)
      (fun h => immediate_parent_child_not_equal _ _ _ hu₂ hu₂ h rfl)
  · subst t
    exact iff_of_false (fun h => inserted_not_strict_parent _ _ _ h₁ hn₁ _
      (Immediate_is_StrictParentChild _ _ _ h)) (fun h => inserted_not_strict_parent _ _ _ h₂ hn₂ _
      (Immediate_is_StrictParentChild _ _ _ h))
  · subst u
    by_cases ho : t = old
    · subst t
      exact iff_of_true (insert_produces_ImmediateParentChild _ _ _ hne)
        (insert_produces_ImmediateParentChild _ _ _ hne)
    by_cases hin : TreeContains t tr₁
    case neg =>
      have hn' := mt (hc _).mpr hin
      exact iff_of_true (ImmediateParentChildIn_parent_not_in _ _ _ (fun h => hin
        (remove_false_preserves_exists x (IsTag old) (IsTag t) (Ne.symm ht) _ h)))
        (ImmediateParentChildIn_parent_not_in _ _ _ (fun h => hn'
          (remove_false_preserves_exists x (IsTag old) (IsTag t) (Ne.symm ht) _ h)))
    exact iff_of_false (fun h => ho (ImmediateParentChild_of_insert_is_parent _ _ _ _
      hn₁ hin (Ne.symm hne) h).symm) (fun h => ho (ImmediateParentChild_of_insert_is_parent _ _ _ _
      hn₂ ((hc t).mp hin) (Ne.symm hne) h).symm)
  · exact (insert_eqv_imm_rel t u x _ _ (Ne.symm ht) (Ne.symm hu)).symm.trans
      ((he _ _).trans (insert_eqv_imm_rel _ _ _ _ _ (Ne.symm ht) (Ne.symm hu)))

private theorem cousin_after_insert {tr : Tree Item} {old t u : Tag} {x : Item}
    (ht : x.itag ≠ t) (hu : x.itag ≠ u) (hr : relDec tr t u = .foreign .cousin) :
    relDec (insertChildAt tr x (IsTag old)) t u = .foreign .cousin := by
  have h₁ : ¬ParentChildIn u t tr := by
    intro h
    rw [relDec, ite_eq_left h] at hr
    cases hr
  have h₂ : ¬ParentChildIn t u tr := by
    intro h
    rw [relDec, ite_eq_right h₁, ite_eq_left h] at hr
    cases hr
  rw [relDec, ite_eq_right, ite_eq_right]
  · rintro (he|hs)
    · exact h₂ (.inl he)
    · exact h₂ (.inr ((insert_eqv_strict_rel _ _ _ _ _ ht hu).mpr hs))
  · rintro (he|hs)
    · exact h₁ (.inl he)
    · exact h₁ (.inr ((insert_eqv_strict_rel _ _ _ _ _ hu ht).mpr hs))

private theorem conflict_after_insert {tr : Tree Item} {old tg : Tag} {x : Item} {l : Int}
    {r : ResConflicted} (hne : x.itag ≠ tg) (hn : ¬TreeContains x.itag tr)
    (h : PseudoConflicted C tr tg l r) :
    PseudoConflicted C (insertChildAt tr x (IsTag old)) tg l r := by
  cases h with
  | conflicted => exact .conflicted
  | cousinInit tc ic hr hl hp hd hi hc =>
    have ht : x.itag ≠ tc := by rintro he; subst tc; exact hn hl.1
    refine .cousinInit tc ic (cousin_after_insert hne ht hr) ?_ hp hd hi hc
    exact ⟨insert_preserves_exists _ _ _ _ hl.1,
      (insert_true_preserves_every _ _ _ (fun y => IsTag tc y → y = ic)
        (fun h => (ht h).elim)).mp hl.2⟩

private theorem pseudo_disabled_after_insert {tr : Tree Item} {old tg : Tag} {x : Item} {l : Int}
    {p : Permission} {prot : Option Protector} (hne : x.itag ≠ tg) (hn : ¬TreeContains x.itag tr)
    (h : PseudoDisabled C tr tg l p prot) :
    PseudoDisabled C (insertChildAt tr x (IsTag old)) tg l p prot := by
  cases h with
  | disabled => exact .disabled _
  | cousinActive tc ic _ _ hr hl hp hv him hc =>
    have ht : x.itag ≠ tc := by rintro he; subst tc; exact hn hl.1
    refine .cousinActive tc ic _ _ (cousin_after_insert hne ht hr) ?_ hp hv him hc
    exact ⟨insert_preserves_exists _ _ _ _ hl.1,
      (insert_true_preserves_every _ _ _ (fun y => IsTag tc y → y = ic)
        (fun h => (ht h).elim)).mp hl.2⟩

private theorem fresh_witness {tr : Tree Item} {new w : Tag} {ev : CallId} {x : Item}
    (hw : WfTree tr) (hi : TreeItemsCompatNexts tr new ev)
    (hl : TreeLookup tr w x) : new ≠ w := by
  have ht := tree_determined_specifies_tag _ _ _ hl.1 hl.2
  have hx := (every_node_iff_every_lookup (wf_tree_tree_item_determined hw)).mp hi _ _ hl
  exact Ne.symm (Nat.ne_of_lt (hx.tagValid w ht))

@[rocq_alias simuliris.tree_borrows.trees_equal.trees_equal_create_child.tree_equal_create_child]
theorem tree_equal_create_child (d : Direction) (tr₁ tr₂ tr₁' : Tree Item)
    (new old : Tag) (pk : PointerKind) (im : InteriorMut) (rk : RetagKind) (cid ev : CallId)
    (hw₁ : WfTree tr₁) (hw₂ : WfTree tr₂)
    (hi₁ : TreeItemsCompatNexts tr₁ new ev) (hi₂ : TreeItemsCompatNexts tr₂ new ev)
    (hc : cid < ev) (ho₁ : TreeContains old tr₁) (hn₁ : ¬TreeContains new tr₁)
    (he : TreeEqual C d tr₁ tr₂)
    (ha : createChild C old new pk im rk cid tr₁ = some tr₁') :
    ∃ tr₂', createChild C old new pk im rk cid tr₂ = some tr₂' ∧ TreeEqual C d tr₁' tr₂' := by
  obtain ⟨h₁, h₂, h₃⟩ := he
  unfold createChild at ha
  obtain ⟨x, hx, ha⟩ := Option.bind_eq_some_iff.mp ha
  cases ha
  have ht : x.itag = new := new_item_has_tag _ _ _ _ _ _ hx
  subst new
  have ho₂ := (h₁ _).mp ho₁
  have hn₂ := mt (h₁ _).mpr hn₁
  have hxwf := create_new_item_wf hc hx
  have hcreate : ∀ tr, createChild C old x.itag pk im rk cid tr =
      some (insertChildAt tr x (IsTag old)) := by
    intro tr
    rw [createChild, hx]
    rfl
  have hw₁' := (insert_child_wf hxwf hx (hcreate tr₁) hi₁ hw₁).2
  have hw₂' := (insert_child_wf hxwf hx (hcreate tr₂) hi₂ hw₂).2
  refine ⟨_, hcreate tr₂, ?_⟩
  obtain ⟨_, hstrict, himm⟩ := rel_dec_equal_ParentChildIn_equiv_lift _ _ h₁ h₂
  refine ⟨?_, ?_, ?_⟩
  · intro tg
    by_cases h : tg = x.itag
    · subst tg
      exact iff_of_true (insert_true_produces_exists _ _ _ _ rfl ho₁)
        (insert_true_produces_exists _ _ _ _ rfl ho₂)
    have ht : ¬IsTag tg x := Ne.symm h
    exact ⟨fun hp => insert_preserves_exists _ _ _ _ ((h₁ _).mp
      (insert_false_infer_exists x _ _ (IsTag tg) ht hp)),
      fun hp => insert_preserves_exists _ _ _ _ ((h₁ _).mpr
        (insert_false_infer_exists x _ _ (IsTag tg) ht hp))⟩
  · exact same_parent_childs_agree (parent_after_insert ho₁ ho₂ hn₁ hn₂ hstrict)
      (immediate_after_insert ho₁ ho₂ hn₁ hn₂ hw₁' hw₂' h₁ himm)
  · intro tg hcont
    by_cases hne : x.itag = tg
    · subst tg
      exact ⟨x, x,
        ⟨insert_true_produces_exists _ _ _ _ rfl ho₁, inserted_determined _ _ _ _ rfl hn₁⟩,
        ⟨insert_true_produces_exists _ _ _ _ rfl ho₂, inserted_determined _ _ _ _ rfl hn₂⟩,
        item_eq_up_to_C_reflexive _⟩
    have hold := remove_false_preserves_exists x (IsTag old) (IsTag tg) hne _ hcont
    obtain ⟨a, b, ha, hb, heq⟩ := h₃ tg hold
    have keep {tr : Tree Item} {i : Item} (hl : TreeLookup tr tg i) :
        TreeLookup (insertChildAt tr x (IsTag old)) tg i :=
      ⟨insert_preserves_exists _ _ _ _ hl.1,
       (insert_true_preserves_every _ _ _ (fun y => IsTag tg y → y = i)
         (fun h => (hne h).elim)).mp hl.2⟩
    refine ⟨a, b, keep ha, keep hb, ?_⟩
    intro l
    obtain ⟨hp, hv⟩ := heq l
    refine ⟨hp, ?_⟩
    generalize itemLookup a l = p, itemLookup b l = q at hv ⊢
    cases hv with
    | refl => exact .refl _
    | pseudo ini r s h h₁ h₂ =>
      exact .pseudo ini r s h (conflict_after_insert C hne hn₁ h₁) (conflict_after_insert C hne hn₂ h₂)
    | pseudoPostProt ini r s h => exact .pseudoPostProt ini r s h
    | pseudoDisabled p q h₁ h₂ =>
      exact .pseudoDisabled p q (pseudo_disabled_after_insert C hne hn₁ h₁)
        (pseudo_disabled_after_insert C hne hn₂ h₂)
    | disabledParent w _ _ hd₁ hd₂ hi hc =>
      have hn : x.itag ≠ w := by
        obtain ⟨_, _, _, hl, _⟩ := hd₁
        exact fresh_witness hw₁ hi₁ hl
      exact .disabledParent w _ _
        (disabled_in_practice_create_child_irreversible C hne hn hn₁ hd₁ (hcreate _))
        (disabled_in_practice_create_child_irreversible C hne hn hn₂ hd₂ (hcreate _)) hi hc
    | frozenParent ini r s w hf =>
      refine .frozenParent ini r s w ?_
      cases d with
      | forwards =>
        obtain ⟨x', inc, hr, hl, hp', hi⟩ := hf
        exact frozen_in_practice_create_child_irreversible C hne (fresh_witness hw₁ hi₁ hl)
          (.mk x' inc hr hl hp' hi) (hcreate _)
      | backwards =>
        obtain ⟨x', inc, hr, hl, hp', hi⟩ := hf
        exact frozen_in_practice_create_child_irreversible C hne (fresh_witness hw₂ hi₂ hl)
          (.mk x' inc hr hl hp' hi) (hcreate _)
    | directional p q ini h => exact .directional p q ini h

@[rocq_alias simuliris.tree_borrows.trees_equal.trees_equal_create_child.trees_equal_create_child]
theorem trees_equal_create_child (d : Direction) (trs₁ trs₂ trs₁' : Trees)
    (blk : Block) (new old : Tag) (pk : PointerKind) (im : InteriorMut) (rk : RetagKind)
    (cid nxtc : CallId) (hw₁ : WfTrees trs₁) (hw₂ : WfTrees trs₂)
    (hi₁ : TreesCompatNexts trs₁ new nxtc) (hi₂ : TreesCompatNexts trs₂ new nxtc)
    (hc : cid < nxtc) (ho : TreesContain old trs₁ blk) (hn : ¬TreesContain new trs₁ blk)
    (he : TreesEqual C d trs₁ trs₂)
    (ha : applyWithinTrees (createChild C old new pk im rk cid) blk trs₁ = some trs₁') :
    ∃ trs₂', applyWithinTrees (createChild C old new pk im rk cid) blk trs₂ = some trs₂' ∧
      TreesEqual C d trs₁' trs₂' := by
  unfold applyWithinTrees at ha
  obtain ⟨tr₁, hl₁, ha⟩ := Option.bind_eq_some_iff.mp ha
  obtain ⟨tr₁', ha₁, ha⟩ := Option.bind_eq_some_iff.mp ha
  cases ha
  have hx := ha₁
  unfold createChild at hx
  obtain ⟨x, hx', hx⟩ := Option.bind_eq_some_iff.mp hx
  have he' := he blk
  rw [hl₁] at he'
  generalize hl₂ : trs₂[blk]? = v at he'
  obtain @⟨_, tr₂, he'⟩ := he'
  unfold TreesContain TreesAtBlock at ho hn
  rw [hl₁] at ho hn
  obtain ⟨tr₂', ha₂, heq⟩ := tree_equal_create_child C d _ _ _ _ _ _ _ _ _ _
    (hw₁.1 _ _ hl₁) (hw₂.1 _ _ hl₂) (hi₁ _ _ hl₁) (hi₂ _ _ hl₂) hc ho hn he' ha₁
  refine ⟨trs₂.insert blk (insertChildAt tr₂ x (IsTag old)), ?_, ?_⟩
  · rw [applyWithinTrees, hl₂]
    dsimp only [createChild, Option.bind_some]
    rw [hx']
    rfl
  intro k
  by_cases h : k = blk
  · subst k
    rw [Std.ExtTreeMap.getElem?_insert_self, Std.ExtTreeMap.getElem?_insert_self]
    unfold createChild at ha₂
    obtain ⟨y, hy, ha₂⟩ := Option.bind_eq_some_iff.mp ha₂
    cases ha₂
    cases Option.some.inj (hy.symm.trans hx')
    exact .some heq
  · rw [lookup_insert_ne h, lookup_insert_ne h]
    exact he k

end Utils
end Simuliris.TreeBorrows
