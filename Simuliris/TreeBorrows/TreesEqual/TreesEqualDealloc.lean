/-
Copyright (c) Iris developers and Simuliris developers
Released under the BSD 3-Clause license as described in LICENSE.
Port of simuliris/theories/tree_borrows/trees_equal/trees_equal_dealloc.v at 669e5f6.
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
import Simuliris.TreeBorrows.TreesEqual.TreesEqualMoreAccess
import Simuliris.TreeBorrows.TreesEqual.TreesEqualPreservedByAccess

/-! Transfer of deallocation and its strong-protector check. -/

@[expose] public section

namespace Simuliris.TreeBorrows

variable (C : CallIdSet)

private theorem end_action_disabled_parent {tr tg it w l}
    (hu : ∀ t, TreeContains t tr → TreeUnique t tr)
    (hp : ProtectedParentsNotDisabled C tr) (hn : NoActiveCousins C tr)
    (ha : ProtectorIsActive (Item.iprot it) C) (hl : TreeLookup tr tg it)
    (hi : (itemLookup it l).initialized = .init) (hc : (itemLookup it l).perm ≠ .cell)
    (hd : DisabledInPractice C tr tg w l) : False := by
  obtain ⟨iw, _, hr, hlw, hdw⟩ := hd
  have hpc : ParentChildIn w tg tr := by
    unfold relDec at hr
    split at hr <;> first | assumption | contradiction
  by_cases hdis : (itemLookup iw l).perm = .disabled
  · have hev := (every_child_ParentChildIn _ _ _ hu (hu _ hlw.1)).mp (hp w l)
      iw hlw.2 tg (hu _ hl.1) hpc
    have h := (every_node_iff_every_lookup (fun t ht => unique_lookup _ _ (hu t ht))).mp hev
      _ _ hl (tree_lookup_correct_tag hl) hi ha
    exact h.elim (fun h => h hdis) hc
  generalize itemLookup iw l = p at hdw hdis
  cases hdw with
  | init => exact hdis rfl
  | pseudo _ _ h =>
    cases h with
    | disabled => exact hdis rfl
    | cousinActive tc ic _ _ hcs hlc _ ha' _ _ =>
      refine hn _ _ _ _ l hl hlc ?_ (.inr ⟨.inl ⟨ha, hc⟩, hi⟩) (by rw [ha'])
      have hn₁ := cousins_have_disjoint_children _ _ (hu _ hl.1) (hu _ hlw.1) (hu _ hlc.1) hcs hpc
      have hn₂ : ¬ParentChildIn tg tc tr := by
        intro h
        have hx : ParentChildIn w tc tr := ParentChild_transitive _ _ _ _ hpc h
        unfold relDec at hcs
        rw [ite_eq_left hx] at hcs
        split at hcs <;> cases hcs
      rw [relDec, ite_eq_right hn₁, ite_eq_right hn₂]

@[rocq_alias simuliris.tree_borrows.trees_equal.trees_equal_dealloc.trees_equal_same_protector_end_action]
theorem trees_equal_same_protector_end_action {tr₁ tr₂ tg d it₁ it₂}
    (_hu₁ : ∀ t, TreeContains t tr₁ → TreeUnique t tr₁)
    (hu₂ : ∀ t, TreeContains t tr₂ → TreeUnique t tr₂)
    (hp : ProtectedParentsNotDisabled C tr₂) (hn : NoActiveCousins C tr₂)
    (he : TreeEqual C d tr₁ tr₂) (ha : ProtectorIsActive (Item.iprot it₁) C)
    (hl₁ : TreeLookup tr₁ tg it₁) (hl₂ : TreeLookup tr₂ tg it₂) :
    ∀ l, protectorEndAction (itemLookup it₁ l) = protectorEndAction (itemLookup it₂ l) := by
  intro l
  obtain ⟨it₁', it₂', hl₁', hl₂', he'⟩ := he.2.2 _ hl₁.1
  obtain rfl := tree_lookup_unique _ _ _ _ hl₁ hl₁'
  obtain rfl := tree_lookup_unique _ _ _ _ hl₂ hl₂'
  obtain ⟨hprot, he'⟩ := he' l
  rw [hprot] at ha
  generalize itemLookup it₁ l = x at he' ⊢
  generalize hy : itemLookup it₂ l = y at he' ⊢
  cases he' with
  | refl | pseudo | pseudoPostProt | pseudoDisabled | frozenParent => rfl
  | disabledParent w p q _ hd hi hc =>
    rw [protectorEndAction, protectorEndAction, hi]
    cases he : y.initialized with
    | lazy => rfl
    | init =>
      by_cases hcell : y.perm = .cell
      · rw [hcell, hc.mpr hcell]
      exact (end_action_disabled_parent C hu₂ hp hn ha hl₂ (by rw [hy]; exact he)
        (by rw [hy]; exact hcell) hd).elim
  | directional _ _ _ hd =>
    rw [← hprot] at ha
    cases d <;> cases hd <;> first | rfl | contradiction

@[rocq_alias simuliris.tree_borrows.trees_equal.trees_equal_dealloc.tree_equal_allows_more_deallocation]
theorem tree_equal_allows_more_deallocation {tr₁ tr₂ acc r}
    (hu₁ : ∀ t, TreeContains t tr₁ → TreeUnique t tr₁)
    (hu₂ : ∀ t, TreeContains t tr₂ → TreeUnique t tr₂)
    (hp : ProtectedParentsNotDisabled C tr₂)
    (hn₁ : NoActiveCousins C tr₁) (hn₂ : NoActiveCousins C tr₂)
    (hm₁ : ParentsMoreActive tr₁) (hm₂ : ParentsMoreActive tr₂)
    (hi : ParentsMoreInit tr₂)
    (he : TreeEqual C .forwards tr₁ tr₂) (hu : TreeUnique acc tr₁)
    (hd : (memoryDeallocate C acc r tr₁).isSome) :
    (memoryDeallocate C acc r tr₂).isSome := by
  dsimp only [memoryDeallocate] at hd ⊢
  obtain ⟨_, hd⟩ := Option.isSome_iff_exists.mp hd
  obtain ⟨pw₁, hw₁, hd⟩ := Option.bind_eq_some_iff.mp hd
  have hj := Option.isSome_iff_exists.mpr ⟨_, hd⟩
  obtain ⟨pw₂, hw₂⟩ := Option.isSome_iff_exists.mp
    (tree_equal_allows_more_access C hu₁ hu₂ hp hi (fun _ => rfl) he hu
      (Option.isSome_iff_exists.mpr ⟨_, hw₁⟩))
  have hwu₁ := preserve_tag_count_wf (memory_access_tag_count false .write C acc r) hu₁ hw₁
  have hwu₂ := preserve_tag_count_wf (memory_access_tag_count false .write C acc r) hu₂ hw₂
  have he' := tree_equal_preserved_by_memory_access C hu₁ hu₂ hm₁ hn₁ hm₂ hn₂ he
    (unique_exists hu) hw₁ hw₂
  have hacc := (he.1 _).mp (unique_exists hu)
  have hi' := memory_access_compat_parents_more_init (b := false) hu₂ hacc hi hw₂
  have hp' := memory_access_compat_parents_not_disabled (b := false) hu₂ hacc hi' hp hw₂
  have hn' := memory_access_compat_no_active_cousins (b := false) hu₂ hacc hn₂ hw₂
  rw [hw₂, Option.bind_some, join_success_condition, everyNode_map, everyNode_eqv_universal]
  intro it₂ hit₂
  have hl₂ := exists_node_to_tree_lookup _ _ (fun t ht =>
    (tree_apply_access_preserve_unique hw₂).mp (hu₂ _ ((access_preserves_tags hw₂).mpr ht))) hit₂
  have hc := (he.1 _).mpr ((access_preserves_tags hw₂).mpr hl₂.1)
  obtain ⟨it₁', it₂', ht₁, ht₂, heq⟩ := he.2.2 _ hc
  have hprot₂ := (tree_apply_access_preserves_protector C ht₂ hl₂ hw₂).symm
  obtain ⟨it₁, hl₁⟩ := unique_implies_lookup (hwu₁ _ ((access_preserves_tags hw₁).mp ht₁.1))
  have hprot₁ := (tree_apply_access_preserves_protector C ht₁ hl₁ hw₁).symm
  have ht := tree_lookup_correct_tag hl₁
  rw [join_success_condition, everyNode_map, everyNode_eqv_universal] at hj
  specialize hj it₁ (tree_lookup_to_exists_node _ it₁.itag _ (by rw [ht]; exact hl₁))
  dsimp only [Function.comp_apply] at hj ⊢
  have hcheck := is_Some_if_neg _ _ hj
  rw [← hprot₂, ← (heq 0).1, hprot₁]
  by_cases hs : ProtectorIsStrong it₁.iprot
  case neg => rw [decide_eq_false hs, Bool.false_and]; rfl
  rw [decide_eq_true hs, Bool.true_and] at hcheck ⊢
  by_cases ha : ProtectorIsActive it₁.iprot C
  case neg => rw [decide_eq_false ha, Bool.false_and]; rfl
  rw [decide_eq_true ha, Bool.true_and] at hcheck ⊢
  have hn : ¬GMap.ExistsEntry (fun _ lp => (protectorEndAction lp).isSome) it₂.iperm := by
    rintro ⟨off, lp, hl, hpa⟩
    have heff := trees_equal_same_protector_end_action C hwu₁ hwu₂ hp' hn' he' ha hl₁ hl₂ off
    apply of_decide_eq_false hcheck
    unfold itemLookup at heff
    rw [hl, Option.getD_some] at heff
    rw [← heff] at hpa
    cases heo : it₁.iperm[off]? with
    | none => rw [heo] at hpa; contradiction
    | some lp' =>
      rw [heo, Option.getD_some] at hpa
      exact ⟨off, lp', heo, hpa⟩
  rw [decide_eq_false hn]
  rfl

end Simuliris.TreeBorrows
