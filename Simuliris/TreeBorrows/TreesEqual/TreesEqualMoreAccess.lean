/-
Copyright (c) Iris developers and Simuliris developers
Released under the BSD 3-Clause license as described in LICENSE.
Port of simuliris/theories/tree_borrows/trees_equal/trees_equal_more_access.v at 669e5f6.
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

/-! Access success transferred along directional tree equality. -/

@[expose] public section

namespace Simuliris.TreeBorrows

variable (C : CallIdSet)

-- Project a successful node update to one offset. The protected-cousin
-- cases discard the wrapper, the ancestor cases unpack the bind.
private theorem item_access_at {f tr acc r it l}
    (h : (itemApplyAccess f C (relDec tr acc (Item.itag it)) r it).isSome)
    (hin : Range'Contains r l) :
    (f (relDec tr acc it.itag) (decide (ProtectorIsActive it.iprot C)) (itemLookup it l)).isSome := by
  dsimp only [itemApplyAccess, permissionsApplyRange'] at h
  rw [is_Some_ignore_bind] at h
  exact (mem_apply_range'_success_condition _ _ _).mpr h l hin

private theorem item_access_at_bind {f tr acc r it l}
    (h : (itemApplyAccess f C (relDec tr acc (Item.itag it)) r it).isSome)
    (hin : Range'Contains r l) :
    (f (relDec tr acc it.itag) (decide (ProtectorIsActive it.iprot C)) (itemLookup it l)).isSome := by
  obtain ⟨_, h⟩ := Option.isSome_iff_exists.mp h
  dsimp only [itemApplyAccess] at h
  obtain ⟨ps, hps, he⟩ := Option.bind_eq_some_iff.mp h
  cases he
  unfold permissionsApplyRange' at hps
  exact (mem_apply_range'_success_condition _ _ _).mpr
    (Option.isSome_iff_exists.mpr ⟨ps, hps⟩) l hin

@[rocq_alias simuliris.tree_borrows.trees_equal.trees_equal_more_access.cousin_write_for_initialized_protected_nondisabled_is_ub]
theorem cousin_write_for_initialized_protected_nondisabled_is_ub {it l acc tr r tg b}
    (hl : TreeLookup tr tg it) (hp : ProtectorIsActive it.iprot C)
    (hi : (itemLookup it l).initialized = .init)
    (hc : (itemLookup it l).perm ≠ .cell)
    (hr : relDec tr acc tg = .foreign .cousin) (hin : Range'Contains r l) :
    ¬(treeApplyAccess (maybeNonChildrenOnly b (applyAccessPerm .write)) C acc r tr).isSome := by
  intro h
  have ha := (everyNode_eqv_universal _ _).mp ((apply_access_success_condition ..).mpr h)
    it (exists_determined_exists _ _ _ hl.1 hl.2)
  have hs := item_access_at C ha hin
  rw [tree_determined_specifies_tag _ _ _ hl.1 hl.2, hr, decide_eq_true hp,
    maybe_non_children_only_no_effect _ _ _ _ _ (by intro i h; cases h)] at hs
  generalize itemLookup it l = lp at hi hc hs
  rcases lp with ⟨ini, _|c|_|_|_|_⟩ <;> cases hi <;> first | exact hc rfl | contradiction

@[rocq_alias simuliris.tree_borrows.trees_equal.trees_equal_more_access.pseudo_conflicted_allows_more_access]
theorem pseudo_conflicted_allows_more_access {tr₁ tr₂ tg l c₁ c₂ k rel ip ini acc r it₁ b}
    (h₁ : PseudoConflicted C tr₁ tg l c₁) (h₂ : PseudoConflicted C tr₂ tg l c₂)
    (hu : TreeUnique acc tr₁) (ht : TreeUnique tg tr₁)
    (hw : ∀ t, TreeContains t tr₁ → TreeUnique t tr₁)
    (hg : (treeApplyAccess (maybeNonChildrenOnly b (applyAccessPerm k)) C acc r tr₁).isSome)
    (_hp : ip = decide (ProtectorIsActive it₁.iprot C)) (hr : rel = relDec tr₁ acc tg)
    (_hl : itemLookup it₁ l = ⟨ini, .reserved c₁⟩) (hin : Range'Contains r l) :
    (applyAccessPerm k rel ip ⟨ini, .reserved c₁⟩).isSome →
    (applyAccessPerm k rel ip ⟨ini, .reserved c₂⟩).isSome := by
  cases k <;> cases rel with
  | foreign fr =>
    cases ini <;> cases ip <;> cases c₁ <;> cases c₂ <;> intro h <;> first | rfl | contradiction
  | child ch =>
    cases ip <;> cases h₁ <;> cases h₂ <;> intro h <;>
      first | exact h | (cases ini <;> rfl) | contradiction | skip
    all_goals
      rename_i tc itc hc hl hp _ hi hn
      have hrel := child_of_this_is_foreign_for_cousin ht (hw _ hl.1) hu hc (by rw [← hr]; trivial)
      exact False.elim (cousin_write_for_initialized_protected_nondisabled_is_ub C hl hp hi hn hrel hin hg)

@[rocq_alias simuliris.tree_borrows.trees_equal.trees_equal_more_access.pseudo_conflicted_post_prot_allows_more_access]
theorem pseudo_conflicted_post_prot_allows_more_access {tr₁ tg l c₁ c₂ k rel ip ini acc r it₁ b}
    (_hu : TreeUnique acc tr₁) (_ht : TreeUnique tg tr₁)
    (_hw : ∀ t, TreeContains t tr₁ → TreeUnique t tr₁)
    (_hg : (treeApplyAccess (maybeNonChildrenOnly b (applyAccessPerm k)) C acc r tr₁).isSome)
    (hn : ¬ProtectorIsActive it₁.iprot C)
    (hp : ip = decide (ProtectorIsActive it₁.iprot C)) (_hr : rel = relDec tr₁ acc tg)
    (_hl : itemLookup it₁ l = ⟨ini, .reserved c₁⟩) (_hin : Range'Contains r l) :
    (applyAccessPerm k rel ip ⟨ini, .reserved c₁⟩).isSome →
    (applyAccessPerm k rel ip ⟨ini, .reserved c₂⟩).isSome := by
  rw [hp, decide_eq_false hn]
  cases k <;> cases rel <;> cases ini <;> cases c₁ <;> cases c₂ <;> intro h <;> rfl

private theorem child_cousin_rel {tr acc t tc ch}
    (hu : TreeUnique acc tr) (ht : TreeUnique t tr) (hc : TreeUnique tc tr)
    (hr : relDec tr acc t = .child ch) (hcs : relDec tr t tc = .foreign .cousin) :
    relDec tr acc tc = .foreign .cousin := by
  have hp : ParentChildIn t acc tr := by
    unfold relDec at hr
    split at hr <;> first | assumption | contradiction
  have hn₁ := cousins_have_disjoint_children _ _ hu ht hc hcs hp
  have hn₂ : ¬ParentChildIn acc tc tr := by
    intro ha
    have hx := ParentChild_transitive _ _ _ _ hp ha
    unfold relDec at hcs
    rw [ite_eq_left hx] at hcs
    split at hcs <;> cases hcs
  rw [relDec, ite_eq_right hn₁, ite_eq_right hn₂]

@[rocq_alias simuliris.tree_borrows.trees_equal.trees_equal_more_access.pseudo_disabled_allows_more_access]
theorem pseudo_disabled_allows_more_access {tr₁ tr₂ tg l p₁ p₂ k rel ip acc r it₁ b}
    (h₁ : PseudoDisabled C tr₁ tg l p₁ (Item.iprot it₁))
    (_h₂ : PseudoDisabled C tr₂ tg l p₂ it₁.iprot)
    (hu : TreeUnique acc tr₁) (ht : TreeUnique tg tr₁)
    (hw : ∀ t, TreeContains t tr₁ → TreeUnique t tr₁)
    (hg : (treeApplyAccess (maybeNonChildrenOnly b (applyAccessPerm k)) C acc r tr₁).isSome)
    (_hp : ip = decide (ProtectorIsActive it₁.iprot C)) (hr : rel = relDec tr₁ acc tg)
    (_hl : itemLookup it₁ l = ⟨.lazy, p₁⟩) (hin : Range'Contains r l) :
    (applyAccessPerm k rel ip ⟨.lazy, p₁⟩).isSome →
    (applyAccessPerm k rel ip ⟨.lazy, p₂⟩).isSome := by
  cases rel with
  | child ch =>
    cases h₁ with
    | disabled => cases k <;> intro h <;> contradiction
    | cousinActive tc itc _ _ hcs hl hp ha _ _ =>
      exfalso
      have hnode := (everyNode_eqv_universal _ _).mp ((apply_access_success_condition ..).mpr hg)
        itc (tree_lookup_to_exists_node _ _ _ hl)
      have hs := item_access_at C hnode hin
      rw [tree_lookup_correct_tag hl, child_cousin_rel hu ht (hw _ hl.1) hr.symm hcs,
        decide_eq_true hp, ha, maybe_non_children_only_no_effect _ _ _ _ _ (by intro i h; cases h)] at hs
      cases k <;> contradiction
  | foreign fr =>
    intro _
    cases k <;> cases ip <;> rcases p₂ with _|(_|_)|_|_|_|_ <;> rfl

@[rocq_alias simuliris.tree_borrows.trees_equal.trees_equal_more_access.frozen_in_practice_rejects_child_write]
theorem frozen_in_practice_rejects_child_write {tr tg w l b acc r}
    (hin : Range'Contains r l) (hw : ∀ t, TreeContains t tr → TreeUnique t tr)
    (hf : FrozenInPractice tr tg w l)
    (ha : (treeApplyAccess (maybeNonChildrenOnly b (applyAccessPerm .write)) C acc r tr).isSome)
    (hr : ∃ x, relDec tr acc tg = .child x) : False := by
  obtain ⟨it, _, hr', hl, hp, _⟩ := hf
  have hnode := (every_node_iff_every_lookup (fun t ht => unique_lookup _ _ (hw t ht))).mp
    ((apply_access_success_condition ..).mpr ha) _ _ hl
  obtain ⟨_, hr⟩ := hr
  obtain ⟨x, hx⟩ := rel_dec_child_transitive hr hr'
  have hs := item_access_at_bind C hnode hin
  rw [tree_determined_specifies_tag _ _ _ hl.1 hl.2, hx, maybeNonChildrenOnly,
    if_fun_absorb_args, if_fun_absorb_args, if_fun_absorb_args, if_fun_absorb_args] at hs
  dsimp only [nonchildrenOnly] at hs
  rw [ite_self] at hs
  unfold applyAccessPerm at hs
  rw [hp] at hs
  contradiction

-- loc_eq_up_to_C_allows_more_access, disabled-parent case, child side.
private theorem disabled_parent_rejects_child {tr tg w l b k acc r ch}
    (hu : TreeUnique acc tr) (hw : ∀ t, TreeContains t tr → TreeUnique t tr)
    (hg : (treeApplyAccess (maybeNonChildrenOnly b (applyAccessPerm k)) C acc r tr).isSome)
    (hin : Range'Contains r l) (hr : relDec tr acc tg = .child ch)
    (hd : DisabledInPractice C tr tg w l) : False := by
  obtain ⟨iw, _, hrw, hlw, hdw⟩ := hd
  have hev := (every_node_iff_every_lookup (fun t ht => unique_lookup _ _ (hw t ht))).mp
    ((apply_access_success_condition ..).mpr hg)
  have hparent : ParentChildIn w acc tr := by
    unfold relDec at hr hrw
    apply ParentChild_transitive _ tg _ _
    · split at hrw <;> first | assumption | contradiction
    · split at hr <;> first | assumption | contradiction
  have hchild : ∃ i, relDec tr acc w = .child i := by
    rw [relDec, ite_eq_left hparent]
    exact ⟨_, rfl⟩
  obtain ⟨_, hrel⟩ := hchild
  by_cases hd : (itemLookup iw l).perm = .disabled
  · have hs := item_access_at_bind C (hev _ _ hlw) hin
    rw [tree_determined_specifies_tag _ _ _ hlw.1 hlw.2, hrel, maybeNonChildrenOnly,
      if_fun_absorb_args, if_fun_absorb_args, if_fun_absorb_args, if_fun_absorb_args] at hs
    dsimp only [nonchildrenOnly] at hs
    rw [ite_self] at hs
    obtain ⟨_, hs⟩ := Option.isSome_iff_exists.mp hs
    unfold applyAccessPerm at hs
    obtain ⟨_, hinner, _⟩ := Option.bind_eq_some_iff.mp hs
    rw [hd] at hinner
    cases k <;> contradiction
  generalize itemLookup iw l = pw at hd hdw
  cases hdw with
  | init => exact hd rfl
  | pseudo _ _ h =>
    cases h with
    | disabled => exact hd rfl
    | cousinActive tc ic _ _ hcs hl hp ha _ _ =>
      have hs := item_access_at C (hev _ _ hl) hin
      have hr' := child_cousin_rel hu (hw _ hlw.1) (hw _ hl.1) hrel hcs
      rw [tree_determined_specifies_tag _ _ _ hl.1 hl.2, hr',
        maybe_non_children_only_no_effect _ _ _ _ _ (by intro i h; cases h), ha, decide_eq_true hp] at hs
      cases k <;> contradiction

-- On the foreign side the protected non-Cell child must still be lazy.
private theorem disabled_parent_lazy {tr tg w it l}
    (hl : TreeLookup tr tg it) (hw : ∀ t, TreeContains t tr → TreeUnique t tr)
    (hp : ProtectedParentsNotDisabled C tr) (hi : ParentsMoreInit tr)
    (hd : DisabledInPractice C tr tg w l) (ha : ProtectorIsActive it.iprot C)
    (hc : (itemLookup it l).perm ≠ .cell) : (itemLookup it l).initialized = .lazy := by
  obtain ⟨iw, _, hrw, hlw, hdw⟩ := hd
  have hpc : ParentChildIn w tg tr := by
    unfold relDec at hrw
    split at hrw <;> first | assumption | contradiction
  have hchild : ∀ P, EveryChild w P tr → P iw it := by
    intro P he
    have hev := (every_child_ParentChildIn _ _ _ hw (hw _ hlw.1)).mp he iw hlw.2 tg (hw _ hl.1) hpc
    exact (everyNode_eqv_universal _ _).mp hev it (exists_determined_exists _ _ _ hl.1 hl.2)
      (tree_lookup_correct_tag hl)
  cases he : (itemLookup it l).initialized with
  | lazy => rfl
  | init =>
    generalize hlook : itemLookup iw l = pw at hdw
    cases hdw with
    | init =>
      have hnd := (hchild _ (hp w l) he ha).resolve_right hc
      exact (hnd (by rw [hlook])).elim
    | pseudo =>
      have hinit := hchild _ (hi w) l he
      rw [hlook] at hinit
      contradiction

private theorem disabled_parent_foreign {tr tg w it l k fr}
    (hl : TreeLookup tr tg it) (hw : ∀ t, TreeContains t tr → TreeUnique t tr)
    (hp : ProtectedParentsNotDisabled C tr) (hi : ParentsMoreInit tr)
    (hd : DisabledInPractice C tr tg w l) :
    (applyAccessPerm k (.foreign fr) (decide (ProtectorIsActive it.iprot C)) (itemLookup it l)).isSome := by
  by_cases ha : ProtectorIsActive it.iprot C
  · rw [decide_eq_true ha]
    by_cases hc : (itemLookup it l).perm = .cell
    · unfold applyAccessPerm
      rw [hc]
      cases k <;> cases (itemLookup it l).initialized <;> rfl
    · have h := disabled_parent_lazy C hl hw hp hi hd ha hc
      unfold applyAccessPerm
      rw [h]
      cases k <;> rcases (itemLookup it l).perm with _|(_|_)|_|_|_|_ <;> rfl
  · rw [decide_eq_false ha]
    generalize itemLookup it l = lp
    rcases lp with ⟨(_|_), _|(_|_)|_|_|_|_⟩ <;> cases k <;> rfl

@[rocq_alias simuliris.tree_borrows.trees_equal.trees_equal_more_access.loc_eq_up_to_C_allows_more_access]
theorem loc_eq_up_to_C_allows_more_access {d tr₁ tr₂ tg it₁ it₂ l k acc r b}
    (htg₁ : Item.itag it₁ = tg) (htg₂ : Item.itag it₂ = tg)
    (hu : TreeUnique acc tr₁) (_hu₂ : TreeUnique acc tr₂)
    (ht : TreeUnique tg tr₁) (hl₂ : TreeLookup tr₂ tg it₂)
    (hsame : ∀ t t', relDec tr₁ t t' = relDec tr₂ t t')
    (hnd : ProtectedParentsNotDisabled C tr₂) (hmi : ParentsMoreInit tr₂)
    (hg : (treeApplyAccess (maybeNonChildrenOnly b (applyAccessPerm k)) C acc r tr₁).isSome)
    (hw₁ : ∀ t, TreeContains t tr₁ → TreeUnique t tr₁)
    (hw₂ : ∀ t, TreeContains t tr₂ → TreeUnique t tr₂)
    (hin : Range'Contains r l) (hdir : k = .write → d = .forwards)
    (he : LocEqUpToC C tr₁ tr₂ tg d it₁ it₂ l)
    (ha : (maybeNonChildrenOnly b (applyAccessPerm k) (relDec tr₁ acc it₁.itag)
      (decide (ProtectorIsActive it₁.iprot C)) (itemLookup it₁ l)).isSome) :
    (maybeNonChildrenOnly b (applyAccessPerm k) (relDec tr₂ acc it₂.itag)
      (decide (ProtectorIsActive it₂.iprot C)) (itemLookup it₂ l)).isSome := by
  obtain ⟨hp, he⟩ := he
  rw [htg₁] at ha
  rw [htg₂, ← hsame, ← hp]
  rcases maybe_non_children_only_effect_or_nop b (applyAccessPerm k) (relDec tr₁ acc tg) with hf|hf
  case inr => rw [hf]; rfl
  rw [hf] at ha ⊢
  generalize hx : itemLookup it₁ l = x at he ha
  generalize hy : itemLookup it₂ l = y at he ⊢
  cases he with
  | refl => exact ha
  | pseudo _ _ _ _ h₁ h₂ =>
    exact pseudo_conflicted_allows_more_access C h₁ h₂ hu ht hw₁ hg rfl rfl hx hin ha
  | pseudoPostProt _ _ _ hn =>
    exact pseudo_conflicted_post_prot_allows_more_access C hu ht hw₁ hg hn rfl rfl hx hin ha
  | pseudoDisabled _ _ h₁ h₂ =>
    exact pseudo_disabled_allows_more_access C h₁ h₂ hu ht hw₁ hg rfl rfl hx hin ha
  | disabledParent w _ _ hd₁ hd₂ _ _ =>
    cases hr : relDec tr₁ acc tg with
    | child => exact (disabled_parent_rejects_child C hu hw₁ hg hin hr hd₁).elim
    | foreign =>
      rw [← hy, hp]
      exact disabled_parent_foreign C hl₂ hw₂ hnd hmi hd₂
  | frozenParent ini c₁ c₂ w hf =>
    cases k with
    | read =>
      cases relDec tr₁ acc tg <;> cases ini <;> cases decide (ProtectorIsActive it₁.iprot C) <;>
        cases c₂ <;> rfl
    | write =>
      cases hr : relDec tr₁ acc tg with
      | foreign fr =>
        rw [hr] at ha
        generalize decide (ProtectorIsActive it₁.iprot C) = ip at ha ⊢
        cases ini <;> cases ip <;> cases c₁ <;> cases c₂ <;> first | rfl | contradiction
      | child ch =>
        have he := hdir rfl
        subst d
        exact (frozen_in_practice_rejects_child_write C hin hw₁ hf hg ⟨_, hr⟩).elim
  | directional p₁ p₂ ini hd =>
    cases k with
    | read =>
      cases d <;> cases hd with
      | active hn =>
        rw [decide_eq_false hn] at ha ⊢
        cases relDec tr₁ acc tg <;> cases ini <;> rfl
      | resConfl hp =>
        rw [decide_eq_true hp] at ha ⊢
        cases relDec tr₁ acc tg <;> cases ini <;> rfl
    | write =>
      have he := hdir rfl
      subst d
      cases hd with
      | active hn =>
        rw [decide_eq_false hn] at ha ⊢
        cases relDec tr₁ acc tg <;> cases ini <;> rfl
      | resConfl hp =>
        rw [decide_eq_true hp] at ha ⊢
        cases hr : relDec tr₁ acc tg <;> rw [hr] at ha <;> cases ini <;> first | rfl | contradiction

@[rocq_alias simuliris.tree_borrows.trees_equal.trees_equal_more_access.item_eq_up_to_C_allows_more_access]
theorem item_eq_up_to_C_allows_more_access (b : Bool) {d tr₁ tr₂ tg it₁ it₂ k acc r}
    (htg₁ : Item.itag it₁ = tg) (htg₂ : Item.itag it₂ = tg)
    (hu : TreeUnique acc tr₁) (hu₂ : TreeUnique acc tr₂)
    (ht : TreeUnique tg tr₁) (hl₂ : TreeLookup tr₂ tg it₂)
    (hsame : ∀ t t', relDec tr₁ t t' = relDec tr₂ t t')
    (hnd : ProtectedParentsNotDisabled C tr₂) (hmi : ParentsMoreInit tr₂)
    (hg : (treeApplyAccess (maybeNonChildrenOnly b (applyAccessPerm k)) C acc r tr₁).isSome)
    (hw₁ : ∀ t, TreeContains t tr₁ → TreeUnique t tr₁)
    (hw₂ : ∀ t, TreeContains t tr₂ → TreeUnique t tr₂)
    (hdir : k = .write → d = .forwards) (he : ItemEqUpToC C tr₁ tr₂ tg d it₁ it₂)
    (ha : (itemApplyAccess (maybeNonChildrenOnly b (applyAccessPerm k)) C
      (relDec tr₁ acc it₁.itag) r it₁).isSome) :
    (itemApplyAccess (maybeNonChildrenOnly b (applyAccessPerm k)) C
      (relDec tr₂ acc it₂.itag) r it₂).isSome := by
  dsimp only [itemApplyAccess, permissionsApplyRange'] at ha ⊢
  rw [is_Some_ignore_bind, ← mem_apply_range'_success_condition] at ha ⊢
  intro l hin
  exact loc_eq_up_to_C_allows_more_access C htg₁ htg₂ hu hu₂ ht hl₂ hsame hnd hmi hg hw₁ hw₂
    hin hdir (he l) (ha l hin)

@[rocq_alias simuliris.tree_borrows.trees_equal.trees_equal_more_access.tree_equal_allows_more_access_maybe_nonchildren_only]
theorem tree_equal_allows_more_access_maybe_nonchildren_only (b : Bool) {d tr₁ tr₂ k acc r}
    (hw₁ : ∀ t, TreeContains t tr₁ → TreeUnique t tr₁)
    (hw₂ : ∀ t, TreeContains t tr₂ → TreeUnique t tr₂)
    (hnd : ProtectedParentsNotDisabled C tr₂) (hmi : ParentsMoreInit tr₂)
    (hdir : k = AccessKind.write → d = Direction.forwards)
    (he : TreeEqual C d tr₁ tr₂) (hu : TreeUnique acc tr₁)
    (ha : (treeApplyAccess (maybeNonChildrenOnly b (applyAccessPerm k)) C acc r tr₁).isSome) :
    (treeApplyAccess (maybeNonChildrenOnly b (applyAccessPerm k)) C acc r tr₂).isSome := by
  apply (apply_access_success_condition ..).mp
  have hev := (every_node_iff_every_lookup (tree_equal_implies_globally_unique_1 C he)).mp
    ((apply_access_success_condition ..).mpr ha)
  apply (every_node_iff_every_lookup (tree_equal_implies_globally_unique_2 C he)).mpr
  intro tg it₂ hl₂
  obtain ⟨it₁, hl₁, he'⟩ := tree_equal_transfer_lookup_2 C he hl₂
  exact item_eq_up_to_C_allows_more_access C b
    (tree_determined_specifies_tag _ _ _ hl₁.1 hl₁.2)
    (tree_determined_specifies_tag _ _ _ hl₂.1 hl₂.2)
    hu (hw₂ _ ((he.1 _).mp (unique_exists hu))) (hw₁ _ hl₁.1) hl₂ he.2.1 hnd hmi ha
    hw₁ hw₂ hdir he' (hev _ _ hl₁)

@[rocq_alias simuliris.tree_borrows.trees_equal.trees_equal_more_access.tree_equal_allows_more_access]
theorem tree_equal_allows_more_access {d tr₁ tr₂ k acc r}
    (hw₁ : ∀ t, TreeContains t tr₁ → TreeUnique t tr₁)
    (hw₂ : ∀ t, TreeContains t tr₂ → TreeUnique t tr₂)
    (hnd : ProtectedParentsNotDisabled C tr₂) (hmi : ParentsMoreInit tr₂)
    (hdir : k = AccessKind.write → d = Direction.forwards)
    (he : TreeEqual C d tr₁ tr₂) (hu : TreeUnique acc tr₁)
    (ha : (memoryAccess k C acc r tr₁).isSome) :
    (memoryAccess k C acc r tr₂).isSome :=
  tree_equal_allows_more_access_maybe_nonchildren_only C false hw₁ hw₂ hnd hmi hdir he hu ha

@[rocq_alias simuliris.tree_borrows.trees_equal.trees_equal_more_access.tree_equal_allows_more_access_nonchildren_only]
theorem tree_equal_allows_more_access_nonchildren_only {d tr₁ tr₂ k acc r}
    (hw₁ : ∀ t, TreeContains t tr₁ → TreeUnique t tr₁)
    (hw₂ : ∀ t, TreeContains t tr₂ → TreeUnique t tr₂)
    (hnd : ProtectedParentsNotDisabled C tr₂) (hmi : ParentsMoreInit tr₂)
    (hdir : k = AccessKind.write → d = Direction.forwards)
    (he : TreeEqual C d tr₁ tr₂) (hu : TreeUnique acc tr₁)
    (ha : (memoryAccessNonchildrenOnly k C acc r tr₁).isSome) :
    (memoryAccessNonchildrenOnly k C acc r tr₂).isSome :=
  tree_equal_allows_more_access_maybe_nonchildren_only C true hw₁ hw₂ hnd hmi hdir he hu ha

@[rocq_alias simuliris.tree_borrows.trees_equal.trees_equal_more_access.trees_equal_allows_more_access]
theorem trees_equal_allows_more_access (d : Direction) (trs₁ trs₂ : Trees) (blk : Block)
    (k : AccessKind) (acc : Tag) (r : Range')
    (he : TreesEqual C d trs₁ trs₂) (hw₁ : WfTrees trs₁) (hw₂ : WfTrees trs₂)
    (hnd : EachTreeProtectedParentsNotDisabled C trs₂) (hmi : EachTreeParentsMoreInit trs₂)
    (hc : TreesContain acc trs₁ blk) (hdir : k = .write → d = .forwards)
    (ha : (applyWithinTrees (memoryAccess k C acc r) blk trs₁).isSome) :
    (applyWithinTrees (memoryAccess k C acc r) blk trs₂).isSome := by
  unfold applyWithinTrees at ha ⊢
  obtain ⟨_, ha⟩ := Option.isSome_iff_exists.mp ha
  obtain ⟨tr₁, h₁, ha⟩ := Option.bind_eq_some_iff.mp ha
  obtain ⟨tr₁', ha₁, ha⟩ := Option.bind_eq_some_iff.mp ha
  specialize he blk
  rw [h₁] at he
  generalize h₂ : trs₂[blk]? = y at he
  obtain @⟨_, tr₂, heq⟩ := he
  unfold TreesContain TreesAtBlock at hc
  rw [h₁] at hc
  have hu₁ := wf_tree_tree_unique (hw₁.1 _ _ h₁)
  have ha₂ := tree_equal_allows_more_access C hu₁ (wf_tree_tree_unique (hw₂.1 _ _ h₂))
    (hnd _ _ h₂) (hmi _ _ h₂) hdir heq (hu₁ _ hc) (Option.isSome_iff_exists.mpr ⟨_, ha₁⟩)
  obtain ⟨tr₂', ha₂⟩ := Option.isSome_iff_exists.mp ha₂
  rw [Option.bind_some, ha₂]
  rfl

end Simuliris.TreeBorrows
