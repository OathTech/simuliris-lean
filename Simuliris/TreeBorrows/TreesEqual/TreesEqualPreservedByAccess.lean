/-
Copyright (c) Iris developers and Simuliris developers
Released under the BSD 3-Clause license as described in LICENSE.
Port of simuliris/theories/tree_borrows/trees_equal/trees_equal_preserved_by_access.v at 669e5f6.
-/
module

public import Iris.ProofMode
public import Simuliris.BaseLogic.GenSimProg
public import Simuliris.Simulation.Slsls
public import Simuliris.Simulation.GenLogRel
public import Simuliris.TreeBorrows.Defs
public import Simuliris.TreeBorrows.StepsWf
public import Simuliris.TreeBorrows.TreesEqual.TreesEqualBase
public import Simuliris.TreeBorrows.TreesEqual.TreesEqualPreservedByAccessBase

import Iris.BI.Lib.Fractional
import Iris.Instances.Lib.GhostMap
import Simuliris.Simulation.Lifting
import Simuliris.TreeBorrows.TkmapView
import Simuliris.TreeBorrows.StepsProgress
import Simuliris.TreeBorrows.TreesEqual.RandomLemmas
import Simuliris.TreeBorrows.TreesEqual.TreesEqualTransitivity

/-! Tree equality after paired accesses and deallocation. -/

@[expose] public section

namespace Simuliris.TreeBorrows

variable (C : CallIdSet)

-- Unwrap the new permission map and specialize its specification at l.
private theorem access_at_offset {it it' : Item} {f rel r} (l : Int)
    (ha : itemApplyAccess f C rel r it = some it') :
    if Range'Contains r l then
      f rel (decide (ProtectorIsActive it.iprot C)) (itemLookup it l) = some (itemLookup it' l)
    else itemLookup it' l = itemLookup it l := by
  dsimp only [itemApplyAccess, permissionsApplyRange'] at ha
  obtain ⟨ps, hps, ha⟩ := Option.bind_eq_some_iff.mp ha
  cases ha
  have h := mem_apply_range'_spec _ _ l _ _ hps
  dsimp only [itemLookup]
  split at h
  · obtain ⟨v, hv, hs⟩ := h
    rw [ite_eq_left (by assumption), hv, Option.getD_some]
    exact hs
  · rw [ite_eq_right (by assumption), h]

@[rocq_alias simuliris.tree_borrows.trees_equal.trees_equal_preserved_by_access.access_preserves_pseudo_conflicted_activable]
theorem access_preserves_pseudo_conflicted_activable (b : Bool) {tr tg l k acc r tr'}
    (h : PseudoConflicted C tr tg l .activable)
    (ha : treeApplyAccess (maybeNonChildrenOnly b (applyAccessPerm k)) C acc r tr = some tr') :
    PseudoConflicted C tr' tg l .activable := by
  cases h with
  | cousinInit tc ic hr hl hp hd hi hc =>
    obtain ⟨ic', hs, hl'⟩ := apply_access_spec_per_node hl.1 hl.2 ha
    have hp' := (item_apply_access_preserves_metadata _ _ hs.symm).2.1
    have he := access_at_offset C l hs.symm
    have hnew : (itemLookup ic' l).perm ≠ .disabled ∧ (itemLookup ic' l).initialized = .init ∧
        (itemLookup ic' l).perm ≠ .cell := by
      split at he
      case isFalse => rw [he]; exact ⟨hd, hi, hc⟩
      rcases maybe_non_children_only_effect_or_nop b (applyAccessPerm k) (relDec tr acc ic.itag)
        with hf|hf
      case inr =>
        rw [hf] at he
        rw [← Option.some.inj he]
        exact ⟨hd, hi, hc⟩
      rw [hf, decide_eq_true hp] at he
      unfold applyAccessPerm at he
      rw [hi] at he
      obtain ⟨p, hinner, he⟩ := Option.bind_eq_some_iff.mp he
      obtain ⟨p', hcheck, he⟩ := Option.bind_eq_some_iff.mp he
      rw [← Option.some.inj he]
      rw [RandomLemmas.most_init_comm, most_init_absorb] at hcheck ⊢
      have hpp : p = p' ∧ p' ≠ .disabled := by
        cases p <;> first | contradiction | (cases hcheck; exact ⟨rfl, by intro h; cases h⟩)
      refine ⟨hpp.2, rfl, ?_⟩
      intro heq
      have hcell : p = .cell := hpp.1.trans heq
      rw [hcell] at hinner
      generalize relDec tr acc ic.itag = rel at hinner
      generalize (itemLookup ic l).perm = pp at hinner hc
      cases k <;> cases rel <;> rcases pp with _|(_|_)|_|_|_|_ <;>
        first | exact hc rfl | cases hinner
    exact .cousinInit tc ic' (by rw [← access_same_rel_dec ha]; exact hr) hl'
      (hp' ▸ hp) hnew.1 hnew.2.1 hnew.2.2

@[rocq_alias simuliris.tree_borrows.trees_equal.trees_equal_preserved_by_access.access_preserves_pseudo_conflicted]
theorem access_preserves_pseudo_conflicted (b : Bool) {tr tg l k acc r c tr'}
    (h : PseudoConflicted C tr tg l c)
    (ha : treeApplyAccess (maybeNonChildrenOnly b (applyAccessPerm k)) C acc r tr = some tr') :
    PseudoConflicted C tr' tg l c := by
  cases c with
  | conflicted => exact .conflicted
  | activable => exact access_preserves_pseudo_conflicted_activable C b h ha

@[rocq_alias simuliris.tree_borrows.trees_equal.trees_equal_preserved_by_access.frozen_in_practice_tree_apply_access_irreversible]
theorem frozen_in_practice_tree_apply_access_irreversible {tr tr' tg acc k r w l b}
    (hf : FrozenInPractice tr tg w l) (_hc : TreeContains acc tr) (_hu : WfTree tr)
    (ha : treeApplyAccess (maybeNonChildrenOnly b (applyAccessPerm k)) C acc r tr = some tr') :
    let bf := BecomesFrozen k r l b tr acc w
    let bd := BecomesDisabled k r l b tr acc w
    (FrozenInPractice tr' tg w l ∧ bf) ∨ (ParentHasPerm .disabled tr' tg w l ∧ bd) := by
  obtain ⟨it, inc, hr, hl, hp, hi⟩ := hf
  have ht := tree_lookup_correct_tag hl
  subst w
  obtain ⟨it', hl', hi', he⟩ := frozen_tree_apply_access_irreversible C hl hp hi ha
  rw [access_same_rel_dec ha] at hr
  rcases he with ⟨hp', hf⟩|⟨hp', hd, _⟩
  · exact .inl ⟨.mk it' inc hr hl' hp' hi', hf⟩
  · exact .inr ⟨.mk it' inc hr hl' hp' hi', hd⟩

@[rocq_alias simuliris.tree_borrows.trees_equal.trees_equal_preserved_by_access.parent_has_perm_similarly_disabled]
theorem parent_has_perm_similarly_disabled {p tr tr' tg acc k r w l b}
    (hf : ParentHasPerm p tr tg w l) (him : p ≠ .reservedIM) (hc : p ≠ .cell)
    (_hacc : TreeContains acc tr) (_hu : WfTree tr)
    (ha : treeApplyAccess (maybeNonChildrenOnly b (applyAccessPerm k)) C acc r tr = some tr') :
    let bd := BecomesDisabled k r l b tr acc w
    bd → ParentHasPerm .disabled tr' tg w l := by
  obtain ⟨it, inc, hr, hl, hp, hi⟩ := hf
  have ht := tree_lookup_correct_tag hl
  subst w
  obtain ⟨it', hl', hi', he⟩ := parent_has_perm_similarly_disabled_after_access C hl hp him hc hi ha
  intro bd hd
  exact .mk it' inc (by rw [← access_same_rel_dec ha, hr]) hl' (he hd).1 hi'

@[rocq_alias simuliris.tree_borrows.trees_equal.trees_equal_preserved_by_access.item_apply_access_effect_on_initialized]
theorem item_apply_access_effect_on_initialized {it it' l b k rel r}
    (ha : itemApplyAccess (maybeNonChildrenOnly b (applyAccessPerm k)) C rel r it = some it') :
    (itemLookup it' l).initialized =
      if Range'Contains r l then mostInit (itemLookup it l).initialized (requiresInit rel)
      else (itemLookup it l).initialized := by
  have he := access_at_offset C l ha
  split at he
  case isFalse hn => rw [ite_eq_right hn, he]
  case isTrue hin =>
    rw [ite_eq_left hin]
    rw [most_init_comm]
    unfold maybeNonChildrenOnly at he
    split at he
    · rcases rel with (_|i)|ch
      · rw [← Option.some.inj he]
        rfl
      · dsimp only [nonchildrenOnly, applyAccessPerm] at he
        obtain ⟨new, _, h⟩ := Option.bind_eq_some_iff.mp he
        obtain ⟨validated, _, heq⟩ := Option.bind_eq_some_iff.mp h
        rw [← Option.some.inj heq]
        dsimp only [requiresInit, mostInit]
        exact most_init_noop
      · dsimp only [nonchildrenOnly, applyAccessPerm] at he
        obtain ⟨new, _, h⟩ := Option.bind_eq_some_iff.mp he
        obtain ⟨validated, _, heq⟩ := Option.bind_eq_some_iff.mp h
        rw [← Option.some.inj heq]
        dsimp only [requiresInit, mostInit]
        exact most_init_absorb
    · dsimp only [applyAccessPerm] at he
      obtain ⟨new, _, h⟩ := Option.bind_eq_some_iff.mp he
      obtain ⟨validated, _, heq⟩ := Option.bind_eq_some_iff.mp h
      rw [← Option.some.inj heq]
      exact most_init_comm _ _

-- In all three Reserved cases the state machine either unifies the
-- permissions or keeps the respective conflict bits with a common
-- initialization flag. The caller supplies the appropriate witnesses.
private theorem reserved_access {k rel ip ini c₁ c₂ q₁ q₂}
    (h₁ : applyAccessPerm k rel ip ⟨ini, .reserved c₁⟩ = some q₁)
    (h₂ : applyAccessPerm k rel ip ⟨ini, .reserved c₂⟩ = some q₂) :
    q₁ = q₂ ∨ ∃ i, q₁ = ⟨i, .reserved c₁⟩ ∧ q₂ = ⟨i, .reserved c₂⟩ := by
  cases k <;> cases rel <;> cases ip <;> cases ini <;> cases c₁ <;> cases c₂ <;>
    first | contradiction |
      (rw [← Option.some.inj h₁, ← Option.some.inj h₂]
       first | exact .inl rfl | exact .inr ⟨_, rfl, rfl⟩)

private theorem directional_access {tr₁ tr₂ tg l cid d p₁ p₂ ini k rel q₁ q₂}
    (hd : DirectionalSimulation d (ProtectorIsActive cid C) p₁ p₂)
    (h₁ : applyAccessPerm k rel (decide (ProtectorIsActive cid C)) ⟨ini, p₁⟩ = some q₁)
    (h₂ : applyAccessPerm k rel (decide (ProtectorIsActive cid C)) ⟨ini, p₂⟩ = some q₂) :
    PermEqUpToC C tr₁ tr₂ tg l cid d q₁ q₂ := by
  cases d <;> cases hd with
  | active hn =>
    rw [decide_eq_false hn] at h₁ h₂
    cases ini <;> cases k <;> cases rel <;>
      first | contradiction |
        (rw [← Option.some.inj h₁, ← Option.some.inj h₂]
         first | exact .refl _ | exact .directional _ _ _ (OneSidedSim.active _ hn))
  | resConfl hp =>
    rw [decide_eq_true hp] at h₁ h₂
    cases ini <;> cases k <;> cases rel <;>
      first | contradiction |
        (rw [← Option.some.inj h₁, ← Option.some.inj h₂]
         first | exact .refl _ | exact .directional _ _ _ (OneSidedSim.resConfl _ hp))

-- When both old permissions are pseudo-disabled, the second access
-- cannot be a child access, even at a lazily initialized offset.
private theorem pseudo_disabled_not_child {tr tr' tg acc k r l b it p ip q}
    (hu : WfTree tr) (hl : TreeLookup tr tg it) (hc : TreeContains acc tr)
    (hin : Range'Contains r l)
    (ha : treeApplyAccess (maybeNonChildrenOnly b (applyAccessPerm k)) C acc r tr = some tr')
    (hd : PseudoDisabled C tr tg l p it.iprot)
    (hs : applyAccessPerm k (relDec tr acc it.itag) ip ⟨.lazy, p⟩ = some q) :
    ¬ParentChildIn it.itag acc tr := by
  intro hpc
  cases hd with
  | disabled =>
    rw [relDec, ite_eq_left hpc] at hs
    cases k <;> contradiction
  | cousinActive tc ic _ _ hcs hlc hp hi _ _ =>
    obtain ⟨ic', hs', _⟩ := apply_access_spec_per_node hlc.1 hlc.2 ha
    have he := access_at_offset C l hs'.symm
    rw [tree_lookup_correct_tag hl] at hpc
    have hn₁ := cousins_have_disjoint_children _ _ (hu _ hc) (hu _ hl.1) (hu _ hlc.1) hcs hpc
    have hn₂ : ¬ParentChildIn acc tc tr := by
      intro hpc'
      have hx : ParentChildIn tg tc tr := ParentChild_transitive _ _ _ _ hpc hpc'
      unfold relDec at hcs
      rw [ite_eq_left hx] at hcs
      split at hcs <;> cases hcs
    rw [ite_eq_left hin, tree_lookup_correct_tag hlc, relDec, ite_eq_right hn₁, ite_eq_right hn₂,
      maybe_non_children_only_no_effect _ _ _ _ _ (by intro i h; cases h), decide_eq_true hp, hi] at he
    cases k <;> contradiction

private theorem pseudo_disabled_foreign {tr tr' tg acc k r l b p prot ip q fr}
    (hd : PseudoDisabled C tr tg l p prot)
    (ha : treeApplyAccess (maybeNonChildrenOnly b (applyAccessPerm k)) C acc r tr = some tr')
    (hs : applyAccessPerm k (.foreign fr) ip ⟨.lazy, p⟩ = some q) :
    ∃ p', q = ⟨.lazy, p'⟩ ∧ PseudoDisabled C tr' tg l p' prot := by
  unfold applyAccessPerm at hs
  obtain ⟨new, he, hs⟩ := Option.bind_eq_some_iff.mp hs
  refine ⟨new, (Option.some.inj hs).symm, access_preserves_pseudo_disabled C _ _ b ?_ ha⟩
  cases hd with
  | disabled =>
    cases k <;> cases ip <;> rw [← Option.some.inj he] <;> exact .disabled _
  | cousinActive tc ic _ _ hcs hl hp hi him hc =>
    refine .cousinActive tc ic _ _ hcs hl hp hi ?_ ?_
    all_goals
      cases ip <;> cases k <;> rcases p with _|(_|_)|_|_|_|_ <;>
        first | contradiction | (rw [← Option.some.inj he]; intro h; cases h)

-- Orient the two trees at the frozen witness. The other parent is
-- Frozen or Active. A disabling write must disable both of them.
private theorem frozen_parent_effect {tr₁ tr₂ tr₁' tr₂' tg w l b k acc r}
    (hu₁ : WfTree tr₁) (hu₂ : WfTree tr₂)
    (hm₁ : ParentsMoreActive tr₁) (hn₁ : NoActiveCousins C tr₁)
    (he : TreeEqual C .forwards tr₁ tr₂)
    (hc₁ : TreeContains acc tr₁) (hc₂ : TreeContains acc tr₂)
    (ha₁ : treeApplyAccess (maybeNonChildrenOnly b (applyAccessPerm k)) C acc r tr₁ = some tr₁')
    (ha₂ : treeApplyAccess (maybeNonChildrenOnly b (applyAccessPerm k)) C acc r tr₂ = some tr₂')
    (hf : FrozenInPractice tr₁ tg w l) :
    FrozenInPractice tr₁' tg w l ∨
      ∃ t, DisabledInPractice C tr₁' tg t l ∧ DisabledInPractice C tr₂' tg t l := by
  rcases trees_equal_transfer_frozen_in_practice_many C hu₁ hm₁ hn₁ hf with
    ⟨hf, ht⟩|⟨t, hd, ht⟩
  case inr =>
    exact .inr ⟨t, disabled_in_practice_tree_apply_access_irreversible C hd hc₁ hu₁ ha₁,
      disabled_in_practice_tree_apply_access_irreversible C (ht _ _ he) hc₂ hu₂ ha₂⟩
  obtain ⟨p, hp, hp'⟩ := ht _ _ he
  rcases frozen_in_practice_tree_apply_access_irreversible C hf hc₁ hu₁ ha₁ with
    ⟨hf', _⟩|⟨hd, hbd⟩
  · exact .inl hf'
  have hbd' : BecomesDisabled k r l b tr₂ acc w := by
    unfold BecomesDisabled at hbd ⊢
    rw [← he.2.1]
    exact hbd
  have hd' := parent_has_perm_similarly_disabled C hp
    (by rcases hp' with rfl|⟨rfl, _⟩ <;> intro h <;> cases h)
    (by rcases hp' with rfl|⟨rfl, _⟩ <;> intro h <;> cases h) hc₂ hu₂ ha₂ hbd'
  exact .inr ⟨w, parent_has_disabled_perm_is_pseudo_disabled C _ _ _ _ hd,
    parent_has_disabled_perm_is_pseudo_disabled C _ _ _ _ hd'⟩

@[rocq_alias simuliris.tree_borrows.trees_equal.trees_equal_preserved_by_access.perm_eq_up_to_C_preserved_by_access]
theorem perm_eq_up_to_C_preserved_by_access (b : Bool)
    {d tr₁ tr₁' tr₂ tr₂' it₁ it₁' it₂ it₂' tg l acc k r} (hu : WfTree tr₂)
    (hp : Item.iprot it₁ = Item.iprot it₂) (ht : it₁.itag = it₂.itag)
    (hr : ∀ t t', relDec tr₁ t t' = relDec tr₂ t t')
    (hu₁ : WfTree tr₁) (hu₂ : WfTree tr₂)
    (hm₁ : ParentsMoreActive tr₁) (hn₁ : NoActiveCousins C tr₁)
    (hm₂ : ParentsMoreActive tr₂) (hn₂ : NoActiveCousins C tr₂)
    (he : TreeEqual C d tr₁ tr₂)
    (heq : PermEqUpToC C tr₁ tr₂ tg l it₁.iprot d (itemLookup it₁ l) (itemLookup it₂ l))
    (ha₁ : treeApplyAccess (maybeNonChildrenOnly b (applyAccessPerm k)) C acc r tr₁ = some tr₁')
    (ha₂ : treeApplyAccess (maybeNonChildrenOnly b (applyAccessPerm k)) C acc r tr₂ = some tr₂')
    (_hl₁ : TreeLookup tr₁ tg it₁) (_hl₁' : TreeLookup tr₁' tg it₁')
    (hl₂ : TreeLookup tr₂ tg it₂) (_hl₂' : TreeLookup tr₂' tg it₂')
    (hc₂ : TreeContains acc tr₂) (hc₁ : TreeContains acc tr₁)
    (hs₁ : itemApplyAccess (maybeNonChildrenOnly b (applyAccessPerm k)) C
      (relDec tr₁ acc it₁.itag) r it₁ = some it₁')
    (hs₂ : itemApplyAccess (maybeNonChildrenOnly b (applyAccessPerm k)) C
      (relDec tr₂ acc it₂.itag) r it₂ = some it₂') :
    PermEqUpToC C tr₁' tr₂' tg l it₁'.iprot d (itemLookup it₁' l) (itemLookup it₂' l) := by
  rw [← (item_apply_access_preserves_metadata _ _ hs₁).2.1]
  -- Both offset specifications use the same relative position and protector.
  have hpair : (itemLookup it₁' l = itemLookup it₁ l ∧ itemLookup it₂' l = itemLookup it₂ l) ∨
      (Range'Contains r l ∧
       applyAccessPerm k (relDec tr₂ acc it₂.itag) (decide (ProtectorIsActive it₁.iprot C))
         (itemLookup it₁ l) = some (itemLookup it₁' l) ∧
       applyAccessPerm k (relDec tr₂ acc it₂.itag) (decide (ProtectorIsActive it₁.iprot C))
         (itemLookup it₂ l) = some (itemLookup it₂' l)) := by
    have h₁ := access_at_offset C l hs₁
    have h₂ := access_at_offset C l hs₂
    split at h₁
    case isFalse hn =>
      rw [ite_eq_right hn] at h₂
      exact .inl ⟨h₁, h₂⟩
    case isTrue hin =>
      rw [hr, ht] at h₁
      rw [ite_eq_left hin, ← hp] at h₂
      rcases maybe_non_children_only_effect_or_nop b (applyAccessPerm k) (relDec tr₂ acc it₂.itag)
        with hf|hf
      · rw [hf] at h₁ h₂
        exact .inr ⟨hin, h₁, h₂⟩
      · rw [hf] at h₁ h₂
        exact .inl ⟨(Option.some.inj h₁).symm, (Option.some.inj h₂).symm⟩
  have hinit : (itemLookup it₁ l).initialized = (itemLookup it₂ l).initialized →
      (itemLookup it₁' l).initialized = (itemLookup it₂' l).initialized := by
    intro hi
    rw [item_apply_access_effect_on_initialized C hs₁, item_apply_access_effect_on_initialized C hs₂,
      hi, ht, hr]
  have hcell : ((itemLookup it₁ l).perm = .cell ↔ (itemLookup it₂ l).perm = .cell) →
      ((itemLookup it₁' l).perm = .cell ↔ (itemLookup it₂' l).perm = .cell) := by
    rw [← cell_item_apply_access_irreversible C hs₁, ← cell_item_apply_access_irreversible C hs₂]
    exact id
  generalize itemLookup it₁ l = x at heq hpair hinit hcell
  generalize itemLookup it₂ l = y at heq hpair hinit hcell
  cases heq with
  | refl =>
    have he' : itemLookup it₁' l = itemLookup it₂' l := by
      rcases hpair with ⟨h₁, h₂⟩|⟨_, h₁, h₂⟩
      · exact h₁.trans h₂.symm
      · exact Option.some.inj (h₁.symm.trans h₂)
    rw [he']
    exact .refl _
  | pseudo ini c₁ c₂ ha h₁ h₂ =>
    have h₁' : PseudoConflicted C tr₁' tg l c₁ := by
      cases c₁ with
      | conflicted => exact .conflicted
      | activable => exact access_preserves_pseudo_conflicted_activable C b h₁ ha₁
    have h₂' : PseudoConflicted C tr₂' tg l c₂ := by
      cases c₂ with
      | conflicted => exact .conflicted
      | activable => exact access_preserves_pseudo_conflicted_activable C b h₂ ha₂
    rcases hpair with ⟨hx, hy⟩|⟨_, hx, hy⟩
    · rw [hx, hy]
      by_cases hin : Range'Contains r l
      · -- In range, the non-children-only operation was a no-op.
        exact .pseudo _ _ _ ha (access_preserves_pseudo_conflicted C b h₁ ha₁)
          (access_preserves_pseudo_conflicted C b h₂ ha₂)
      exact .pseudo _ _ _ ha h₁' h₂'
    rw [decide_eq_true ha] at hx hy
    rcases reserved_access hx hy with he|⟨i, he₁, he₂⟩
    · rw [he]; exact .refl _
    · rw [he₁, he₂]; exact .pseudo _ _ _ ha h₁' h₂'
  | pseudoPostProt ini c₁ c₂ hn =>
    rcases hpair with ⟨hx, hy⟩|⟨_, hx, hy⟩
    · rw [hx, hy]; exact .pseudoPostProt _ _ _ hn
    rw [decide_eq_false hn] at hx hy
    rcases reserved_access hx hy with he|⟨i, he₁, he₂⟩
    · rw [he]; exact .refl _
    · rw [he₁, he₂]; exact .pseudoPostProt _ _ _ hn
  | pseudoDisabled p₁ p₂ h₁ h₂ =>
    rcases hpair with ⟨hx, hy⟩|⟨hin, hx, hy⟩
    · rw [hx, hy]
      exact .pseudoDisabled _ _ (access_preserves_pseudo_disabled C _ _ b h₁ ha₁)
        (access_preserves_pseudo_disabled C _ _ b h₂ ha₂)
    have hnc := pseudo_disabled_not_child C hu hl₂ hc₂ hin ha₂ (hp ▸ h₂) hy
    rw [relDec, ite_eq_right hnc] at hx hy
    obtain ⟨_, he₁, hd₁⟩ := pseudo_disabled_foreign C h₁ ha₁ hx
    obtain ⟨_, he₂, hd₂⟩ := pseudo_disabled_foreign C h₂ ha₂ hy
    rw [he₁, he₂]
    exact .pseudoDisabled _ _ hd₁ hd₂
  | disabledParent w _ _ hd₁ hd₂ hi hc =>
    exact .disabledParent w _ _
      (disabled_in_practice_tree_apply_access_irreversible C hd₁ hc₁ hu₁ ha₁)
      (disabled_in_practice_tree_apply_access_irreversible C hd₂ hc₂ hu₂ ha₂) (hinit hi) (hcell hc)
  | frozenParent ini c₁ c₂ w hf =>
    have hfr :
        FrozenInPractice (match d with | .forwards => tr₁' | _ => tr₂') tg w l ∨
        ∃ t, DisabledInPractice C tr₁' tg t l ∧ DisabledInPractice C tr₂' tg t l := by
      cases d with
      | forwards => exact frozen_parent_effect C hu₁ hu₂ hm₁ hn₁ he hc₁ hc₂ ha₁ ha₂ hf
      | backwards =>
        rcases frozen_parent_effect C hu₂ hu₁ hm₂ hn₂ (tree_equal_sym C _ _ he)
          hc₂ hc₁ ha₂ ha₁ hf with hf'|⟨t, hd₂, hd₁⟩
        · exact .inl hf'
        · exact .inr ⟨t, hd₁, hd₂⟩
    rcases hfr with hf'|⟨t, hd₁, hd₂⟩
    case inr => exact .disabledParent t _ _ hd₁ hd₂ (hinit rfl) (hcell (by simp))
    rcases hpair with ⟨hx, hy⟩|⟨_, hx, hy⟩
    · rw [hx, hy]; exact .frozenParent _ _ _ w (by cases d <;> exact hf')
    rcases reserved_access hx hy with he|⟨i, he₁, he₂⟩
    · rw [he]; exact .refl _
    · rw [he₁, he₂]; exact .frozenParent _ _ _ w (by cases d <;> exact hf')
  | directional p₁ p₂ ini hd =>
    rcases hpair with ⟨hx, hy⟩|⟨_, hx, hy⟩
    · rw [hx, hy]; exact .directional _ _ _ hd
    · exact directional_access C hd hx hy

@[rocq_alias simuliris.tree_borrows.trees_equal.trees_equal_preserved_by_access.item_eq_up_to_C_preserved_by_access]
theorem item_eq_up_to_C_preserved_by_access (b : Bool)
    {d tr₁ tr₁' tr₂ tr₂' it₁ it₁' it₂ it₂' tg acc k r} (hu₁ : WfTree tr₁) (hu₂ : WfTree tr₂)
    (ht : Item.itag it₁ = Item.itag it₂) (hr : ∀ t t', relDec tr₁ t t' = relDec tr₂ t t')
    (hm₁ : ParentsMoreActive tr₁) (hn₁ : NoActiveCousins C tr₁)
    (hm₂ : ParentsMoreActive tr₂) (hn₂ : NoActiveCousins C tr₂)
    (he : TreeEqual C d tr₁ tr₂)
    (heq : ItemEqUpToC C tr₁ tr₂ tg d it₁ it₂)
    (ha₁ : treeApplyAccess (maybeNonChildrenOnly b (applyAccessPerm k)) C acc r tr₁ = some tr₁')
    (ha₂ : treeApplyAccess (maybeNonChildrenOnly b (applyAccessPerm k)) C acc r tr₂ = some tr₂')
    (hl₁ : TreeLookup tr₁ tg it₁) (hl₁' : TreeLookup tr₁' tg it₁')
    (hl₂ : TreeLookup tr₂ tg it₂) (hl₂' : TreeLookup tr₂' tg it₂')
    (hc₁ : TreeContains acc tr₁) (hc₂ : TreeContains acc tr₂)
    (hs₁ : itemApplyAccess (maybeNonChildrenOnly b (applyAccessPerm k)) C
      (relDec tr₁ acc it₁.itag) r it₁ = some it₁')
    (hs₂ : itemApplyAccess (maybeNonChildrenOnly b (applyAccessPerm k)) C
      (relDec tr₂ acc it₂.itag) r it₂ = some it₂') :
    ItemEqUpToC C tr₁' tr₂' tg d it₁' it₂' := by
  intro l
  constructor
  · rw [← (item_apply_access_preserves_metadata _ _ hs₁).2.1,
      ← (item_apply_access_preserves_metadata _ _ hs₂).2.1]
    exact (heq l).1
  · exact perm_eq_up_to_C_preserved_by_access C b hu₂ (heq l).1 ht hr hu₁ hu₂ hm₁ hn₁ hm₂ hn₂
      he (heq l).2 ha₁ ha₂ hl₁ hl₁' hl₂ hl₂' hc₂ hc₁ hs₁ hs₂

@[rocq_alias simuliris.tree_borrows.trees_equal.trees_equal_preserved_by_access.tree_equal_preserved_by_access_maybe_nonchildren_only]
theorem tree_equal_preserved_by_access_maybe_nonchildren_only (b : Bool)
    {d tr₁ tr₂ tr₁' tr₂' k acc r}
    (hu₁ : ∀ t, TreeContains t tr₁ → TreeUnique t tr₁)
    (hu₂ : ∀ t, TreeContains t tr₂ → TreeUnique t tr₂)
    (hm₁ : ParentsMoreActive tr₁) (hn₁ : NoActiveCousins C tr₁)
    (hm₂ : ParentsMoreActive tr₂) (hn₂ : NoActiveCousins C tr₂)
    (he : TreeEqual C d tr₁ tr₂) (hc : TreeContains acc tr₁)
    (ha₁ : treeApplyAccess (maybeNonChildrenOnly b (applyAccessPerm k)) C acc r tr₁ = some tr₁')
    (ha₂ : treeApplyAccess (maybeNonChildrenOnly b (applyAccessPerm k)) C acc r tr₂ = some tr₂') :
    TreeEqual C d tr₁' tr₂' := by
  refine ⟨?_, ?_, ?_⟩
  · intro tg
    rw [← access_preserves_tags ha₁, ← access_preserves_tags ha₂]
    exact he.1 _
  · intro tg tg'
    rw [← access_same_rel_dec ha₁, ← access_same_rel_dec ha₂]
    exact he.2.1 _ _
  · intro tg hc₁'
    have hc₁ := (access_preserves_tags ha₁).mpr hc₁'
    have hc₂ := (he.1 _).mp hc₁
    have hc₂' := (access_preserves_tags ha₂).mp hc₂
    obtain ⟨it₁, it₂, hl₁, hl₂, heq⟩ := he.2.2 _ hc₁
    obtain ⟨it₁', hs₁, _, hd₁⟩ := apply_access_spec_per_node hc₁ hl₁.2 ha₁
    obtain ⟨it₂', hs₂, _, hd₂⟩ := apply_access_spec_per_node hc₂ hl₂.2 ha₂
    refine ⟨it₁', it₂', ⟨hc₁', hd₁⟩, ⟨hc₂', hd₂⟩, ?_⟩
    exact item_eq_up_to_C_preserved_by_access C b hu₁ hu₂
      ((tree_lookup_correct_tag hl₁).trans (tree_lookup_correct_tag hl₂).symm)
      he.2.1 hm₁ hn₁ hm₂ hn₂ he heq ha₁ ha₂ hl₁ ⟨hc₁', hd₁⟩ hl₂ ⟨hc₂', hd₂⟩
      hc ((he.1 _).mp hc) hs₁.symm hs₂.symm

@[rocq_alias simuliris.tree_borrows.trees_equal.trees_equal_preserved_by_access.tree_equal_preserved_by_memory_access]
theorem tree_equal_preserved_by_memory_access {d tr₁ tr₂ tr₁' tr₂' k acc r}
    (hu₁ : ∀ t, TreeContains t tr₁ → TreeUnique t tr₁)
    (hu₂ : ∀ t, TreeContains t tr₂ → TreeUnique t tr₂)
    (hm₁ : ParentsMoreActive tr₁) (hn₁ : NoActiveCousins C tr₁)
    (hm₂ : ParentsMoreActive tr₂) (hn₂ : NoActiveCousins C tr₂)
    (he : TreeEqual C d tr₁ tr₂) (hc : TreeContains acc tr₁)
    (ha₁ : memoryAccess k C acc r tr₁ = some tr₁')
    (ha₂ : memoryAccess k C acc r tr₂ = some tr₂') :
    TreeEqual C d tr₁' tr₂' :=
  tree_equal_preserved_by_access_maybe_nonchildren_only C false hu₁ hu₂ hm₁ hn₁ hm₂ hn₂ he hc ha₁ ha₂

@[rocq_alias simuliris.tree_borrows.trees_equal.trees_equal_preserved_by_access.tree_equal_preserved_by_memory_access_nonchildren_only]
theorem tree_equal_preserved_by_memory_access_nonchildren_only {d tr₁ tr₂ tr₁' tr₂' k acc r}
    (hu₁ : ∀ t, TreeContains t tr₁ → TreeUnique t tr₁)
    (hu₂ : ∀ t, TreeContains t tr₂ → TreeUnique t tr₂)
    (hm₁ : ParentsMoreActive tr₁) (hn₁ : NoActiveCousins C tr₁)
    (hm₂ : ParentsMoreActive tr₂) (hn₂ : NoActiveCousins C tr₂)
    (he : TreeEqual C d tr₁ tr₂) (hc : TreeContains acc tr₁)
    (ha₁ : memoryAccessNonchildrenOnly k C acc r tr₁ = some tr₁')
    (ha₂ : memoryAccessNonchildrenOnly k C acc r tr₂ = some tr₂') :
    TreeEqual C d tr₁' tr₂' :=
  tree_equal_preserved_by_access_maybe_nonchildren_only C true hu₁ hu₂ hm₁ hn₁ hm₂ hn₂ he hc ha₁ ha₂

@[rocq_alias simuliris.tree_borrows.trees_equal.trees_equal_preserved_by_access.tree_equal_memory_deallocate]
theorem tree_equal_memory_deallocate {d tr₁ tr₂ tr₁' tr₂' acc r}
    (hu₁ : ∀ t, TreeContains t tr₁ → TreeUnique t tr₁)
    (hu₂ : ∀ t, TreeContains t tr₂ → TreeUnique t tr₂)
    (hm₁ : ParentsMoreActive tr₁) (hn₁ : NoActiveCousins C tr₁)
    (hm₂ : ParentsMoreActive tr₂) (hn₂ : NoActiveCousins C tr₂)
    (he : TreeEqual C d tr₁ tr₂) (hc : TreeContains acc tr₁)
    (ha₁ : memoryDeallocate C acc r tr₁ = some tr₁')
    (ha₂ : memoryDeallocate C acc r tr₂ = some tr₂') :
    TreeEqual C d tr₁' tr₂' := by
  dsimp only [memoryDeallocate] at ha₁ ha₂
  obtain ⟨pw₁, hw₁, ha₁⟩ := Option.bind_eq_some_iff.mp ha₁
  obtain ⟨pw₂, hw₂, ha₂⟩ := Option.bind_eq_some_iff.mp ha₂
  rw [← join_map_id_isSome_identical ha₁, ← join_map_id_isSome_identical ha₂]
  exact tree_equal_preserved_by_memory_access C hu₁ hu₂ hm₁ hn₁ hm₂ hn₂ he hc hw₁ hw₂

@[rocq_alias simuliris.tree_borrows.trees_equal.trees_equal_preserved_by_access.trees_equal_preserved_by_access]
theorem trees_equal_preserved_by_access {d blk trs₁ trs₂ trs₁' trs₂' k acc r}
    (hu₁ : WfTrees trs₁) (hu₂ : WfTrees trs₂)
    (hm₁ : EachTreeParentsMoreActive trs₁) (hm₂ : EachTreeParentsMoreActive trs₂)
    (hn₁ : EachTreeNoActiveCousins C trs₁) (hn₂ : EachTreeNoActiveCousins C trs₂)
    (he : TreesEqual C d trs₁ trs₂) (hc : TreesContain acc trs₁ blk)
    (ha₁ : applyWithinTrees (memoryAccess k C acc r) blk trs₁ = some trs₁')
    (ha₂ : applyWithinTrees (memoryAccess k C acc r) blk trs₂ = some trs₂') :
    TreesEqual C d trs₁' trs₂' := by
  obtain ⟨⟨tr₁, tr₁', hl₁, hl₁', hs₁⟩, hnblk₁⟩ := apply_within_trees_lookup _ _ _ _ ha₁
  obtain ⟨⟨tr₂, tr₂', hl₂, hl₂', hs₂⟩, hnblk₂⟩ := apply_within_trees_lookup _ _ _ _ ha₂
  intro blk'
  by_cases hb : blk = blk'
  case neg =>
    rw [← hnblk₁ _ hb, ← hnblk₂ _ hb]
    exact he blk'
  subst blk'
  rw [hl₁', hl₂']
  specialize he blk
  rw [hl₁, hl₂] at he
  cases he with
  | some he =>
    unfold TreesContain TreesAtBlock at hc
    rw [hl₁] at hc
    exact .some (tree_equal_preserved_by_memory_access C (wf_tree_tree_unique (hu₁.1 _ _ hl₁))
      (wf_tree_tree_unique (hu₂.1 _ _ hl₂)) (hm₁ _ _ hl₁) (hn₁ _ _ hl₁)
      (hm₂ _ _ hl₂) (hn₂ _ _ hl₂) he hc hs₁ hs₂)

end Simuliris.TreeBorrows
