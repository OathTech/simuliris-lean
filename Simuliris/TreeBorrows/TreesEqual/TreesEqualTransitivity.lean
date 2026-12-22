/-
Copyright (c) Iris developers and Simuliris developers
Released under the BSD 3-Clause license as described in LICENSE.
Port of simuliris/theories/tree_borrows/trees_equal/trees_equal_transitivity.v at 669e5f6.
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

/-! Composition of directional tree equality through a well-formed middle tree. -/

@[expose] public section

namespace Simuliris.TreeBorrows

variable (C : CallIdSet)

@[rocq_alias simuliris.tree_borrows.trees_equal.trees_equal_transitivity.trees_equal_find_equal_tag_protected_initialized_not_disabled]
theorem trees_equal_find_equal_tag_protected_initialized_not_disabled (d : Direction)
    (trs₁ trs₂ : Trees) (it₁ : Item) (tg : Tag) (blk : Block) (off : Int)
    (hp : EachTreeProtectedParentsNotDisabled C trs₂) (hw : WfTrees trs₂)
    (he : TreesEqual C d trs₁ trs₂) (hl : TreesLookup trs₁ blk tg it₁)
    (hnd : (itemLookup it₁ off).initialized = .init → (itemLookup it₁ off).perm ≠ .disabled)
    (ha : ProtectorIsActive it₁.iprot C) :
    ∃ it₂, TreesLookup trs₂ blk tg it₂ ∧
      ((itemLookup it₂ off).initialized = .init → (itemLookup it₂ off).perm ≠ .disabled) ∧
      ProtectorIsActive it₂.iprot C := by
  obtain ⟨tr₁, ht₁, hl⟩ := hl
  specialize he blk
  rw [ht₁] at he
  generalize ht₂ : trs₂[blk]? = y at he
  obtain @⟨_, tr₂, he⟩ := he
  obtain ⟨it₁', it₂, hl₁, hl₂, he⟩ := he.2.2 _ hl.1
  obtain rfl := tree_determined_unify hl.1 hl.2 hl₁.2
  obtain ⟨hprot, he⟩ := he off
  refine ⟨it₂, ⟨tr₂, ht₂, hl₂⟩, ?_, hprot ▸ ha⟩
  generalize itemLookup it₁ off = x at hnd he
  generalize hy : itemLookup it₂ off = y at he ⊢
  cases he with
  | refl => exact hnd
  | pseudo => intro _ h; cases h
  | pseudoPostProt _ _ _ hn => exact (hn ha).elim
  | pseudoDisabled => intro h; cases h
  | disabledParent =>
    intro hi hd
    have hu := hw.1 _ _ ht₂
    have huni := hu _ hl₂.1
    have hev := (every_child_ParentChildIn _ _ _ hu huni).mp (hp _ _ ht₂ tg off) it₂ hl₂.2 tg huni
      (.inl rfl)
    have hn := (everyNode_eqv_universal _ _).mp hev it₂ (exists_determined_exists _ _ _ hl₂.1 hl₂.2)
      (tree_lookup_correct_tag hl₂) (by rw [hy]; exact hi) (hprot ▸ ha)
    rw [hy, hd] at hn
    rcases hn with h|h
    · exact h rfl
    · cases h
  | frozenParent => intro _ h; cases h
  | directional _ _ _ hd =>
    intro _ h
    cases d <;> cases hd <;> cases h

-- In the disabled-parent case the witness contradicts the protected
-- parent invariant or the absence of active cousins.
private theorem useful_protector_excludes_disabled {tr tg w it off}
    (hp : ProtectedParentsNotDisabled C tr) (hn : NoActiveCousins C tr)
    (hu : ∀ t, TreeContains t tr → TreeUnique t tr) (hl : TreeLookup tr tg it)
    (ha : ProtectorIsActive it.iprot C) (hc : (itemLookup it off).perm ≠ .cell)
    (hi : (itemLookup it off).initialized = .init) (hd : DisabledInPractice C tr tg w off) :
    False := by
  obtain ⟨iw, _, hr, hlw, hdw⟩ := hd
  have hpc : ParentChildIn w tg tr := by
    unfold relDec at hr
    split at hr <;> first | assumption | contradiction
  have hev := (every_child_ParentChildIn _ _ _ hu (hu _ hlw.1)).mp (hp w off) iw hlw.2 tg
    (hu _ hl.1) hpc
  have hnd := ((everyNode_eqv_universal _ _).mp hev it (tree_lookup_to_exists_node _ _ _ hl)
    (tree_lookup_correct_tag hl) hi ha).resolve_right hc
  generalize itemLookup iw off = lp at hdw hnd
  cases hdw with
  | init => exact hnd rfl
  | pseudo _ _ h =>
    cases h with
    | disabled => exact hnd rfl
    | cousinActive tc ic _ _ hcs hlc hp' ha' _ _ =>
      refine hn _ _ _ _ off hl hlc ?_ (.inr ⟨.inl ⟨ha, hc⟩, hi⟩) (by rw [ha'])
      apply child_of_this_is_foreign_for_cousin (hu _ hlw.1) (hu _ hlc.1) (hu _ hl.1) hcs
      rw [relDec, ite_eq_left hpc]
      trivial

@[rocq_alias simuliris.tree_borrows.trees_equal.trees_equal_transitivity.tree_equal_transfer_item_usefully_protected]
theorem tree_equal_transfer_item_usefully_protected (d : Direction) (tr₁ tr₂ : Tree Item)
    (tg : Tag) (it : Item) (off : Int)
    (hp : ProtectedParentsNotDisabled C tr₁) (hn : NoActiveCousins C tr₁)
    (hu : ∀ t, TreeContains t tr₁ → TreeUnique t tr₁) (he : TreeEqual C d tr₁ tr₂)
    (hl : TreeLookup tr₁ tg it) (h : ProtectorIsActive it.iprot C ∧ (itemLookup it off).perm ≠ .disabled ∧
      (itemLookup it off).perm ≠ .cell ∧ (itemLookup it off).initialized = .init) :
    ∃ it₂, TreeLookup tr₂ tg it₂ ∧ ProtectorIsActive it₂.iprot C ∧ (itemLookup it₂ off).perm ≠ .disabled ∧
      (itemLookup it₂ off).perm ≠ .cell ∧ (itemLookup it₂ off).initialized = .init := by
  obtain ⟨ha, hnd, hc, hi⟩ := h
  obtain ⟨it₁, it₂, hl₁, hl₂, he⟩ := he.2.2 _ hl.1
  obtain rfl := RandomLemmas.tree_lookup_unique _ _ _ _ hl hl₁
  obtain ⟨hprot, he⟩ := he off
  refine ⟨it₂, hl₂, hprot ▸ ha, ?_⟩
  have hex := fun w => useful_protector_excludes_disabled C (w := w) hp hn hu hl ha hc hi
  generalize itemLookup it off = x at he hnd hc hi
  generalize itemLookup it₂ off = y at he ⊢
  cases he with
  | refl => exact ⟨hnd, hc, hi⟩
  | pseudo | frozenParent =>
    exact ⟨(fun h => by cases h), (fun h => by cases h), hi⟩
  | pseudoPostProt _ _ _ hn => exact (hn ha).elim
  | pseudoDisabled => contradiction
  | disabledParent w _ _ hd _ _ _ => exact (hex w hd).elim
  | directional _ _ _ hd =>
    cases d <;> cases hd <;> exact ⟨(fun h => by cases h), (fun h => by cases h), hi⟩

@[rocq_alias simuliris.tree_borrows.trees_equal.trees_equal_transitivity.tree_equal_transfer_pseudo_conflicted]
theorem tree_equal_transfer_pseudo_conflicted (d : Direction) (tr₁ tr₂ : Tree Item)
    (tg : Tag) (off : Int) (c : ResConflicted)
    (hp : ProtectedParentsNotDisabled C tr₁) (hn : NoActiveCousins C tr₁)
    (hu : ∀ t, TreeContains t tr₁ → TreeUnique t tr₁) (he : TreeEqual C d tr₁ tr₂)
    (h : PseudoConflicted C tr₁ tg off c) : PseudoConflicted C tr₂ tg off c := by
  cases h with
  | conflicted => exact .conflicted
  | cousinInit tc ic hr hl ha hnd hi hc =>
    obtain ⟨it₂, hl₂, ha₂, hnd₂, hc₂, hi₂⟩ :=
      tree_equal_transfer_item_usefully_protected C _ _ _ _ _ _ hp hn hu he hl ⟨ha, hnd, hc, hi⟩
    exact .cousinInit tc it₂ (by rw [← he.2.1, hr]) hl₂ ha₂ hnd₂ hi₂ hc₂

@[rocq_alias simuliris.tree_borrows.trees_equal.trees_equal_transitivity.pseudo_disabled_dec]
instance pseudoDisabledDec (tr : Tree Item) (tg : Tag) (off : Int) (pp : Permission)
    (prot : Option Protector) : Decidable (PseudoDisabled C tr tg off pp prot) := by
  by_cases hd : pp = .disabled
  · subst pp
    exact .isTrue (.disabled _)
  let P := fun it : Item => relDec tr tg it.itag = .foreign .cousin ∧
    TreeItemDetermined it.itag it tr ∧ ProtectorIsActive it.iprot C ∧
    itemLookup it off = ⟨.init, .active⟩ ∧
    match pp with
    | .reservedIM | .cell => False
    | _ => True
  letI : DecidablePred P := by
    intro it
    dsimp only [P, TreeItemDetermined]
    cases pp <;> infer_instance
  by_cases he : ExistsNode P tr
  · refine .isTrue ?_
    obtain ⟨it, hit, hr, hdet, hp, ha, hother⟩ := (existsNode_eqv_existential _ _).mp he
    refine .cousinActive it.itag it _ _ hr ⟨?_, hdet⟩ hp ha ?_ ?_
    · exact (existsNode_eqv_existential _ _).mpr ⟨it, hit, rfl⟩
    · intro heq; subst pp; exact hother
    · intro heq; subst pp; exact hother
  · refine .isFalse ?_
    intro h
    cases h with
    | disabled => exact hd rfl
    | cousinActive tc ic _ _ hcs hl hp hi him hc =>
      apply he
      have ht := tree_lookup_correct_tag hl
      subst tc
      refine (existsNode_eqv_existential _ _).mpr
        ⟨ic, tree_lookup_to_exists_node _ _ _ hl, hcs, hl.2, hp, hi, ?_⟩
      cases pp <;> trivial

@[instance, rocq_alias simuliris.tree_borrows.trees_equal.trees_equal_transitivity.is_disabled_dec]
opaque isDisabledDec (tr : Tree Item) (tg : Tag) (off : Int) (lp : LazyPermission)
    (prot : Option Protector) : Decidable (IsDisabled C tr tg off lp prot) := by
  by_cases hd : lp = ⟨.init, .disabled⟩
  · subst lp
    exact .isTrue (.init _)
  rcases lp with ⟨(_|_), pp⟩
  · exact .isFalse (by intro h; cases h; exact hd rfl)
  by_cases hp : PseudoDisabled C tr tg off pp prot
  · exact .isTrue (.pseudo _ _ hp)
  · exact .isFalse (by intro h; cases h; contradiction)

@[rocq_alias simuliris.tree_borrows.trees_equal.trees_equal_transitivity.trees_equal_decide_disabled_in_practice]
opaque trees_equal_decide_disabled_in_practice (tr : Tree Item) (tg : Tag) (off : Int)
    (hu : ∀ t, TreeContains t tr → TreeUnique t tr) (_hc : TreeContains tg tr) :
    (∃ tp ip, TreeLookup tr tp ip ∧ IsDisabled C tr tp off (itemLookup ip off) ip.iprot ∧
      ParentChildIn tp tg tr ∧ ∀ tpp ipp, TreeLookup tr tpp ipp → StrictParentChildIn tpp tp tr →
        ¬IsDisabled C tr tpp off (itemLookup ipp off) ipp.iprot) ⊕'
    (∀ tp ip, TreeLookup tr tp ip → ParentChildIn tp tg tr →
      ¬IsDisabled C tr tp off (itemLookup ip off) ip.iprot) := by
  let P := fun it : Item =>
    IsDisabled C tr it.itag off (itemLookup it off) it.iprot ∧ ParentChildIn it.itag tg tr
  letI : DecidablePred P := fun _ => inferInstanceAs (Decidable (_ ∧ _))
  by_cases he : ExistsNode P tr
  · refine .inl ?_
    obtain ⟨tp, htp, htop⟩ := find_highest_parent_with_property P inferInstance tr hu he
    obtain ⟨ip, hi, ⟨hd, hpc⟩, htag⟩ := (existsNode_eqv_existential _ _).mp htp
    subst tp
    refine ⟨ip.itag, ip, exists_node_to_tree_lookup _ _ hu hi, hd, hpc, ?_⟩
    intro tpp ipp hl hsp hdis
    apply htop _ _ hsp
    have heq := tree_lookup_correct_tag hl
    subst tpp
    exact (existsNode_eqv_existential _ _).mpr ⟨ipp, tree_lookup_to_exists_node _ _ _ hl,
      ⟨hdis, ParentChild_transitive _ _ _ _ (.inr hsp) hpc⟩, rfl⟩
  · refine .inr ?_
    intro tp ip hl hpc hdis
    have heq := tree_lookup_correct_tag hl
    subst tp
    exact he ((existsNode_eqv_existential _ _).mpr
      ⟨ip, tree_lookup_to_exists_node _ _ _ hl, hdis, hpc⟩)

@[rocq_alias simuliris.tree_borrows.trees_equal.trees_equal_transitivity.disabled_in_practice_not_active]
theorem disabled_in_practice_not_active (tr : Tree Item) (tg₁ tg₂ : Tag) (it : Item) (off : Int)
    (hw : WfTree tr) (hm : ParentsMoreActive tr) (hn : NoActiveCousins C tr)
    (hl : TreeLookup tr tg₂ it) (ha : (itemLookup it off).perm = .active)
    (hd : DisabledInPractice C tr tg₂ tg₁ off) : False := by
  obtain ⟨iw, _, hr, hlw, hdw⟩ := hd
  have hpc : ParentChildIn tg₁ tg₂ tr := by
    unfold relDec at hr
    split at hr <;> first | assumption | contradiction
  by_cases hdis : (itemLookup iw off).perm = .disabled
  · exact parents_not_disabled_child_not_active _ _ _ _ _ _ hw hm hlw hl hpc hdis ha
  generalize itemLookup iw off = lp at hdis hdw
  cases hdw with
  | init => exact hdis rfl
  | pseudo _ _ h =>
    cases h with
    | disabled => exact hdis rfl
    | cousinActive tc ic _ _ hcs hlc hp hi _ _ =>
      refine hn _ _ _ _ off hlc hl ?_ (.inr ⟨.inl ⟨hp, ?_⟩, ?_⟩) ha
      · have h₁ : ¬ParentChildIn tg₂ tc tr := by
          intro hp'
          have hx : ParentChildIn tg₁ tc tr := ParentChild_transitive _ _ _ _ hpc hp'
          unfold relDec at hcs
          rw [ite_eq_left hx] at hcs
          split at hcs <;> cases hcs
        have h₂ := cousins_have_disjoint_children _ _ (hw _ hl.1) (hw _ hlw.1) (hw _ hlc.1) hcs hpc
        rw [relDec, ite_eq_right h₁, ite_eq_right h₂]
      · rw [hi]; intro h; cases h
      · rw [hi]

@[rocq_alias simuliris.tree_borrows.trees_equal.trees_equal_transitivity.tree_equal_transfer_pseudo_disabled]
theorem tree_equal_transfer_pseudo_disabled {d tr tr₂ tg off lp pp}
    (hu : ∀ t, TreeContains t tr₂ → TreeUnique t tr₂) (hm : ParentsMoreActive tr₂)
    (hn : NoActiveCousins C tr₂) (hd : PseudoDisabled C tr₂ tg off lp pp)
    (he : TreeEqual C d tr tr₂) : PseudoDisabled C tr tg off lp pp := by
  cases hd with
  | disabled => exact .disabled _
  | cousinActive tc ic _ _ hcs hl hp hi him hc =>
    obtain ⟨ic₁, x, hl₁, hx, he'⟩ := he.2.2 _ ((he.1 _).mpr hl.1)
    obtain rfl := RandomLemmas.tree_lookup_unique _ _ _ _ hl hx
    obtain ⟨hp', he'⟩ := he' off
    refine .cousinActive tc ic₁ _ _ (by rw [he.2.1, hcs]) hl₁ (by rw [hp']; exact hp) ?_ him hc
    rw [hi] at he'
    generalize itemLookup ic₁ off = p at he' ⊢
    cases he' with
    | refl => rfl
    | disabledParent w _ _ _ hd' _ _ =>
      exact (disabled_in_practice_not_active C _ _ _ _ _ hu hm hn hl (by rw [hi]) hd').elim
    | directional _ _ _ hd' =>
      rw [← hp'] at hp
      cases d <;> cases hd'
      contradiction

@[rocq_alias simuliris.tree_borrows.trees_equal.trees_equal_transitivity.transfer_pseudo_disabled_notimm]
theorem transfer_pseudo_disabled_notimm (p₁ p₂ : Permission) (tr : Tree Item) (tg : Tag)
    (off : Int) (pp : Option Protector)
    (h : PseudoDisabled C tr tg off p₁ pp) (him : p₂ ≠ .reservedIM) (hc : p₂ ≠ .cell)
    (hd : p₁ ≠ .disabled) : PseudoDisabled C tr tg off p₂ pp := by
  cases h with
  | disabled => exact (hd rfl).elim
  | cousinActive tc ic _ _ hr hl hp hi _ _ => exact .cousinActive tc ic _ _ hr hl hp hi him hc

@[rocq_alias simuliris.tree_borrows.trees_equal.trees_equal_transitivity.conflicted_transfer_pseudo_disabled]
theorem conflicted_transfer_pseudo_disabled (c₁ c₂ : ResConflicted) (tr : Tree Item) (tg : Tag)
    (off : Int) (pp : Option Protector)
    (h : PseudoDisabled C tr tg off (.reserved c₁) pp) :
    PseudoDisabled C tr tg off (.reserved c₂) pp := by
  apply transfer_pseudo_disabled_notimm C _ _ _ _ _ _ h <;> intro h <;> cases h

@[rocq_alias simuliris.tree_borrows.trees_equal.trees_equal_transitivity.tree_equal_transfer_is_disabled]
theorem tree_equal_transfer_is_disabled {d tr tr₂ tg off lp pp}
    (hu : ∀ t, TreeContains t tr₂ → TreeUnique t tr₂) (hm : ParentsMoreActive tr₂)
    (hn : NoActiveCousins C tr₂) (hd : IsDisabled C tr₂ tg off lp pp)
    (he : TreeEqual C d tr tr₂) : IsDisabled C tr tg off lp pp := by
  cases hd with
  | init => exact .init _
  | pseudo _ _ h => exact .pseudo _ _ (tree_equal_transfer_pseudo_disabled C hu hm hn h he)

@[rocq_alias simuliris.tree_borrows.trees_equal.trees_equal_transitivity.trees_equal_transfer_disabled_in_practice_many]
theorem trees_equal_transfer_disabled_in_practice_many {tr₂ tp tc off}
    (hu : ∀ t, TreeContains t tr₂ → TreeUnique t tr₂) (hm : ParentsMoreActive tr₂)
    (hn : NoActiveCousins C tr₂)
    (hd : DisabledInPractice C tr₂ tc tp off) :
    ∃ t, DisabledInPractice C tr₂ tc t off ∧
      ∀ d tr', TreeEqual C d tr₂ tr' → DisabledInPractice C tr' tc t off := by
  obtain ⟨iw, _, hr, hl, hw⟩ := hd
  have hpc : ParentChildIn tp tc tr₂ := by
    unfold relDec at hr
    split at hr <;> first | assumption | contradiction
  rcases trees_equal_decide_disabled_in_practice C tr₂ tc off hu (contains_child hpc hl.1) with
    ⟨t, ip, hlp, hdp, hpc', htop⟩|hnone
  case inr => exact (hnone _ _ hl hpc hw).elim
  have hrel : ∃ i, relDec tr₂ tc t = .child i := by
    rw [relDec, ite_eq_left hpc']
    exact ⟨_, rfl⟩
  obtain ⟨i, hi⟩ := hrel
  refine ⟨t, .parent ip i hi hlp hdp, ?_⟩
  intro d tr' he
  obtain ⟨ip', it, hlp', hl', he'⟩ := he.2.2 _ hlp.1
  obtain rfl := RandomLemmas.tree_lookup_unique _ _ _ _ hlp hlp'
  obtain ⟨hp, he'⟩ := he' off
  refine .parent it i (by rw [← he.2.1, hi]) hl' ?_
  have hsym := tree_equal_sym C _ _ he
  have hres : ∀ ini c₁ c₂, IsDisabled C tr₂ t off ⟨ini, .reserved c₁⟩ ip.iprot →
      IsDisabled C tr' t off ⟨ini, .reserved c₂⟩ it.iprot := by
    intro ini c₁ c₂ hd
    cases hd with
    | pseudo _ _ h =>
      rw [← hp]
      exact .pseudo _ _ (conflicted_transfer_pseudo_disabled C _ _ _ _ _ _
        (tree_equal_transfer_pseudo_disabled C hu hm hn h hsym))
  generalize itemLookup ip off = x at hdp he'
  generalize hy : itemLookup it off = y at he' ⊢
  cases he' with
  | refl =>
    rw [← hp]
    exact tree_equal_transfer_is_disabled C hu hm hn hdp hsym
  | pseudo | pseudoPostProt | frozenParent => exact hres _ _ _ hdp
  | pseudoDisabled _ _ _ h =>
    rw [← hp]
    exact .pseudo _ _ h
  | disabledParent w _ _ hd₁ hd₂ _ _ =>
    obtain ⟨iw₁, i₁, hr₁, hl₁, hw₁⟩ := hd₁
    obtain ⟨iw₂, i₂, hr₂, hl₂, hw₂⟩ := hd₂
    have heq : i₁ = i₂ := by rw [he.2.1, hr₂] at hr₁; exact (RelPos.child.inj hr₁).symm
    subst i₂
    have hpcw : ParentChildIn w t tr₂ := by
      unfold relDec at hr₁
      split at hr₁ <;> first | assumption | contradiction
    rcases hpcw with rfl|hs
    · obtain rfl := RandomLemmas.tree_lookup_unique _ _ _ _ hl' hl₂
      rw [← hy]
      exact hw₂
    · exact (htop _ _ hl₁ hs hw₁).elim
  | directional p₁ p₂ ini hd =>
    cases hdp with
    | init => cases d <;> cases hd
    | pseudo _ _ h =>
      rw [← hp]
      refine .pseudo _ _ (transfer_pseudo_disabled_notimm C _ _ _ _ _ _
        (tree_equal_transfer_pseudo_disabled C hu hm hn h hsym) ?_ ?_ ?_)
      all_goals cases d <;> cases hd <;> intro heq <;> cases heq

@[rocq_alias simuliris.tree_borrows.trees_equal.trees_equal_transitivity.trees_equal_transfer_disabled_in_practice_twice]
theorem trees_equal_transfer_disabled_in_practice_twice {d₁ d₂ tr₁ tr₂ tr₃ tp tc off}
    (hu : ∀ t, TreeContains t tr₂ → TreeUnique t tr₂) (hm : ParentsMoreActive tr₂)
    (hn : NoActiveCousins C tr₂) (he₁ : TreeEqual C d₁ tr₁ tr₂)
    (he₂ : TreeEqual C d₂ tr₂ tr₃) (hd : DisabledInPractice C tr₂ tc tp off) :
    ∃ t, DisabledInPractice C tr₁ tc t off ∧ DisabledInPractice C tr₂ tc t off ∧
      DisabledInPractice C tr₃ tc t off := by
  obtain ⟨t, ht, hf⟩ := trees_equal_transfer_disabled_in_practice_many C hu hm hn hd
  exact ⟨t, hf _ _ (tree_equal_sym C _ _ he₁), ht, hf _ _ he₂⟩

@[rocq_alias simuliris.tree_borrows.trees_equal.trees_equal_transitivity.trees_equal_transfer_frozen_in_practice_many]
theorem trees_equal_transfer_frozen_in_practice_many {tr₂ tp tc off}
    (hu : ∀ t, TreeContains t tr₂ → TreeUnique t tr₂) (hm : ParentsMoreActive tr₂)
    (hn : NoActiveCousins C tr₂) (hf : FrozenInPractice tr₂ tc tp off) :
    (FrozenInPractice tr₂ tc tp off ∧
      ∀ d tr', TreeEqual C d tr₂ tr' → ∃ p, ParentHasPerm p tr' tc tp off ∧
        (p = .frozen ∨ p = .active ∧ d = .forwards)) ∨
    (∃ t, DisabledInPractice C tr₂ tc t off ∧
      ∀ d tr', TreeEqual C d tr₂ tr' → DisabledInPractice C tr' tc t off) := by
  have hf' := hf
  obtain ⟨iw, inc, hr, hl, hp, hi⟩ := hf'
  have hpc : ParentChildIn tp tc tr₂ := by
    unfold relDec at hr
    split at hr <;> first | assumption | contradiction
  rcases trees_equal_decide_disabled_in_practice C tr₂ tc off hu (contains_child hpc hl.1) with
    ⟨t, ip, hlp, hdp, hpc', htop⟩|hnone
  · right
    have hrel : ∃ i, relDec tr₂ tc t = .child i := by
      rw [relDec, ite_eq_left hpc']
      exact ⟨_, rfl⟩
    obtain ⟨i, hr⟩ := hrel
    have hd := DisabledInPractice.parent (C := C) ip i hr hlp hdp
    exact trees_equal_transfer_disabled_in_practice_many C hu hm hn hd
  refine .inl ⟨hf, ?_⟩
  intro d tr' he
  obtain ⟨iw', it, hlw', hl', he'⟩ := he.2.2 _ hl.1
  obtain rfl := RandomLemmas.tree_lookup_unique _ _ _ _ hl hlw'
  have hperm : ∃ p, itemLookup it off = ⟨.init, p⟩ ∧
      (p = .frozen ∨ p = .active ∧ d = .forwards) := by
    have h := (he' off).2
    have hval : itemLookup iw off = ⟨.init, .frozen⟩ := by
      generalize itemLookup iw off = p at hi hp ⊢
      cases p
      cases hi
      cases hp
      rfl
    rw [hval] at h
    generalize itemLookup it off = y at h ⊢
    cases h with
    | refl => exact ⟨_, rfl, .inl rfl⟩
    | disabledParent w _ _ hd _ _ _ =>
      obtain ⟨_, _, hrw, hlw, hdw⟩ := hd
      have hpcw : ParentChildIn w tp tr₂ := by
        unfold relDec at hrw
        split at hrw <;> first | assumption | contradiction
      exact (hnone _ _ hlw (ParentChild_transitive _ _ _ _ hpcw hpc) hdw).elim
    | directional _ _ _ hd =>
      cases d <;> cases hd
      exact ⟨_, rfl, .inr ⟨rfl, rfl⟩⟩
  obtain ⟨p, heq, hp⟩ := hperm
  exact ⟨p, .mk it inc (by rw [← he.2.1, hr]) hl' (by rw [heq]) (by rw [heq]), hp⟩

-- These two observations are combined in each of the disabled-parent cases.
private theorem trans_init_cell {tr tr' tg l cid p q}
    (h : PermEqUpToC C tr tr' tg l cid .forwards p q) :
    p.initialized = q.initialized ∧ (p.perm = .cell ↔ q.perm = .cell) := by
  cases h with
  | refl | pseudo | pseudoPostProt | frozenParent =>
    exact ⟨rfl, by simp⟩
  | pseudoDisabled _ _ h₁ h₂ =>
    refine ⟨rfl, ?_⟩
    cases h₁ <;> cases h₂ <;> constructor <;> intro hc <;> contradiction
  | disabledParent _ _ _ _ _ hi hc => exact ⟨hi, hc⟩
  | directional _ _ _ hd => cases hd <;> exact ⟨rfl, by simp⟩

@[rocq_alias simuliris.tree_borrows.trees_equal.trees_equal_transitivity.perm_eq_up_to_C_trans]
theorem perm_eq_up_to_C_trans {tr₁ tr₂ tr₃ tg l cid p₁ p₂ p₃}
    (hp : ProtectedParentsNotDisabled C tr₂)
    (hu₂ : ∀ t, TreeContains t tr₂ → TreeUnique t tr₂)
    (_hu₁ : ∀ t, TreeContains t tr₁ → TreeUnique t tr₁)
    (hm₂ : ParentsMoreActive tr₂) (hn₂ : NoActiveCousins C tr₂)
    (_hm₁ : ParentsMoreActive tr₁) (_hn₁ : NoActiveCousins C tr₁)
    (he₁ : TreeEqual C .forwards tr₁ tr₂) (he₂ : TreeEqual C .forwards tr₂ tr₃)
    (h₁ : PermEqUpToC C tr₁ tr₂ tg l cid .forwards p₁ p₂)
    (h₂ : PermEqUpToC C tr₂ tr₃ tg l cid .forwards p₂ p₃) :
    PermEqUpToC C tr₁ tr₃ tg l cid .forwards p₁ p₃ := by
  have hdis : ∀ w, DisabledInPractice C tr₂ tg w l →
      PermEqUpToC C tr₁ tr₃ tg l cid .forwards p₁ p₃ := by
    intro w hd
    obtain ⟨w', hd₁, _, hd₃⟩ :=
      trees_equal_transfer_disabled_in_practice_twice C hu₂ hm₂ hn₂ he₁ he₂ hd
    obtain ⟨hi₁, hc₁⟩ := trans_init_cell C h₁
    obtain ⟨hi₂, hc₂⟩ := trans_init_cell C h₂
    exact .disabledParent w' _ _ hd₁ hd₃ (hi₁.trans hi₂) (hc₁.trans hc₂)
  have hsym := tree_equal_sym C _ _ he₁
  have hfr : ∀ w ini c₁ c₃, FrozenInPractice tr₂ tg w l →
      PermEqUpToC C tr₁ tr₃ tg l cid .forwards ⟨ini, .reserved c₁⟩ ⟨ini, .reserved c₃⟩ := by
    intro w ini c₁ c₃ hf
    rcases trees_equal_transfer_frozen_in_practice_many C hu₂ hm₂ hn₂ hf with
      ⟨_, ht⟩|⟨w', _, hd⟩
    · obtain ⟨p, hw, rfl|⟨_, habs⟩⟩ := ht _ _ hsym
      · exact .frozenParent _ _ _ w hw
      · cases habs
    · exact .disabledParent w' _ _ (hd _ _ hsym) (hd _ _ he₂) rfl (by simp)
  have hd₁ := fun {p} (h : PseudoDisabled C tr₂ tg l p cid) =>
    tree_equal_transfer_pseudo_disabled C hu₂ hm₂ hn₂ h he₁
  have hd₃ := fun {p} (h : PseudoDisabled C tr₂ tg l p cid) =>
    tree_equal_transfer_pseudo_disabled C hu₂ hm₂ hn₂ h (tree_equal_sym C _ _ he₂)
  cases h₁ with
  | refl =>
    cases h₂ with
    | refl => exact .refl _
    | pseudo _ _ _ ha h h' =>
      exact .pseudo _ _ _ ha
        (tree_equal_transfer_pseudo_conflicted C _ _ _ _ _ _ hp hn₂ hu₂ hsym h) h'
    | pseudoPostProt _ _ _ hn => exact .pseudoPostProt _ _ _ hn
    | pseudoDisabled _ _ h h' => exact .pseudoDisabled _ _ (hd₁ h) h'
    | disabledParent w _ _ hd _ _ _ => exact hdis w hd
    | frozenParent _ _ _ w hf => exact hfr _ _ _ _ hf
    | directional _ _ _ hd => exact .directional _ _ _ hd
  | pseudo ini c₁ c₂ ha h hp₂ =>
    cases h₂ with
    | refl =>
      exact .pseudo _ _ _ ha h
        (tree_equal_transfer_pseudo_conflicted C _ _ _ _ _ _ hp hn₂ hu₂ he₂ hp₂)
    | pseudo _ _ _ _ _ h' => exact .pseudo _ _ _ ha h h'
    | pseudoPostProt => contradiction
    | pseudoDisabled _ _ hd h' =>
      exact .pseudoDisabled _ _ (conflicted_transfer_pseudo_disabled C _ _ _ _ _ _ (hd₁ hd)) h'
    | disabledParent w _ _ hd _ _ _ => exact hdis w hd
    | frozenParent _ _ _ w hf => exact hfr w _ _ _ hf
    | directional _ _ _ hd =>
      cases hd
      cases c₁
      · exact .directional _ _ _ (OneSidedSim.resConfl _ ha)
      · exact .refl _
  | pseudoPostProt ini c₁ c₂ hn =>
    cases h₂ with
    | refl | pseudoPostProt | frozenParent => exact .pseudoPostProt _ _ _ hn
    | pseudo => contradiction
    | pseudoDisabled _ _ hd h' =>
      exact .pseudoDisabled _ _ (conflicted_transfer_pseudo_disabled C _ _ _ _ _ _ (hd₁ hd)) h'
    | disabledParent w _ _ hd _ _ _ => exact hdis w hd
    | directional _ _ _ hd => cases hd; contradiction
  | pseudoDisabled x y h hp₂ =>
    cases h₂ with
    | refl => exact .pseudoDisabled _ _ h (hd₃ hp₂)
    | pseudo | pseudoPostProt | frozenParent =>
      exact .pseudoDisabled _ _ h (conflicted_transfer_pseudo_disabled C _ _ _ _ _ _ (hd₃ hp₂))
    | pseudoDisabled _ _ _ h' => exact .pseudoDisabled _ _ h h'
    | disabledParent w _ _ hd _ _ _ => exact hdis w hd
    | directional _ _ _ hd =>
      refine .pseudoDisabled _ _ h (transfer_pseudo_disabled_notimm C _ _ _ _ _ _ (hd₃ hp₂) ?_ ?_ ?_)
      all_goals cases hd <;> intro he <;> cases he
  | disabledParent w _ _ _ hd _ _ => exact hdis w hd
  | frozenParent ini c₁ c₂ w hf =>
    cases h₂ with
    | refl | pseudo | pseudoPostProt | frozenParent => exact .frozenParent _ _ _ w hf
    | pseudoDisabled _ _ hd h' =>
      refine .pseudoDisabled _ _ (transfer_pseudo_disabled_notimm C _ _ _ _ _ _ (hd₁ hd) ?_ ?_ ?_) h'
      all_goals intro he; cases he
    | disabledParent w _ _ hd _ _ _ => exact hdis w hd
    | directional _ _ _ hd =>
      cases hd with
      | resConfl ha =>
        cases c₁
        · exact .directional _ _ _ (OneSidedSim.resConfl _ ha)
        · exact .refl _
  | directional _ _ _ hd =>
    cases h₂ with
    | refl => exact .directional _ _ _ hd
    | pseudo _ _ _ ha _ h =>
      cases hd
      exact .pseudo _ _ _ ha .conflicted h
    | pseudoPostProt => cases hd; contradiction
    | pseudoDisabled _ _ h h' =>
      refine .pseudoDisabled _ _ (transfer_pseudo_disabled_notimm C _ _ _ _ _ _ (hd₁ h) ?_ ?_ ?_) h'
      all_goals cases hd <;> intro he <;> cases he
    | disabledParent w _ _ hd' _ _ _ => exact hdis w hd'
    | frozenParent _ _ _ w hf =>
      cases hd
      exact hfr w _ _ _ hf
    | directional _ _ _ hd' => cases hd <;> cases hd'

@[rocq_alias simuliris.tree_borrows.trees_equal.trees_equal_transitivity.item_eq_up_to_C_trans]
theorem item_eq_up_to_C_trans {tr₁ tr₂ tr₃ tg it₁ it₂ it₃}
    (hp : ProtectedParentsNotDisabled C tr₂)
    (hu₁ : ∀ t, TreeContains t tr₁ → TreeUnique t tr₁)
    (hu₂ : ∀ t, TreeContains t tr₂ → TreeUnique t tr₂)
    (hm₁ : ParentsMoreActive tr₁) (hm₂ : ParentsMoreActive tr₂)
    (hn₁ : NoActiveCousins C tr₁) (hn₂ : NoActiveCousins C tr₂)
    (he₁ : TreeEqual C .forwards tr₁ tr₂) (he₂ : TreeEqual C .forwards tr₂ tr₃)
    (h₁ : ItemEqUpToC C tr₁ tr₂ tg .forwards it₁ it₂)
    (h₂ : ItemEqUpToC C tr₂ tr₃ tg .forwards it₂ it₃) :
    ItemEqUpToC C tr₁ tr₃ tg .forwards it₁ it₃ := by
  intro l
  obtain ⟨hp₁, h₁⟩ := h₁ l
  obtain ⟨hp₂, h₂⟩ := h₂ l
  exact ⟨hp₁.trans hp₂, perm_eq_up_to_C_trans C hp hu₂ hu₁ hm₂ hn₂ hm₁ hn₁ he₁ he₂ h₁ (hp₁ ▸ h₂)⟩

@[rocq_alias simuliris.tree_borrows.trees_equal.trees_equal_transitivity.tree_equal_trans]
theorem tree_equal_trans (tr₁ tr₂ tr₃ : Tree Item)
    (hp : ProtectedParentsNotDisabled C tr₂)
    (hu₁ : ∀ t, TreeContains t tr₁ → TreeUnique t tr₁)
    (hu₂ : ∀ t, TreeContains t tr₂ → TreeUnique t tr₂)
    (hm₁ : ParentsMoreActive tr₁) (hm₂ : ParentsMoreActive tr₂)
    (hn₁ : NoActiveCousins C tr₁) (hn₂ : NoActiveCousins C tr₂)
    (he₁ : TreeEqual C .forwards tr₁ tr₂) (he₂ : TreeEqual C .forwards tr₂ tr₃) :
    TreeEqual C .forwards tr₁ tr₃ := by
  refine ⟨fun t => (he₁.1 t).trans (he₂.1 t),
    fun t t' => (he₁.2.1 t t').trans (he₂.2.1 t t'), ?_⟩
  intro tg ht
  obtain ⟨it₁, it₂, hl₁, hl₂, hi₁⟩ := he₁.2.2 _ ht
  obtain ⟨it₂', it₃, hl₂', hl₃, hi₂⟩ := he₂.2.2 _ hl₂.1
  obtain rfl := RandomLemmas.tree_lookup_unique _ _ _ _ hl₂ hl₂'
  exact ⟨it₁, it₃, hl₁, hl₃, item_eq_up_to_C_trans C hp hu₁ hu₂ hm₁ hm₂ hn₁ hn₂ he₁ he₂ hi₁ hi₂⟩

@[rocq_alias simuliris.tree_borrows.trees_equal.trees_equal_transitivity.trees_equal_trans]
theorem trees_equal_trans (trs₁ trs₂ trs₃ : Trees)
    (hp : EachTreeProtectedParentsNotDisabled C trs₂) (hu₁ : WfTrees trs₁) (hu₂ : WfTrees trs₂)
    (hm₁ : EachTreeParentsMoreActive trs₁) (hm₂ : EachTreeParentsMoreActive trs₂)
    (hn₁ : EachTreeNoActiveCousins C trs₁) (hn₂ : EachTreeNoActiveCousins C trs₂)
    (he₁ : TreesEqual C .forwards trs₁ trs₂) (he₂ : TreesEqual C .forwards trs₂ trs₃) :
    TreesEqual C .forwards trs₁ trs₃ := by
  intro blk
  specialize he₁ blk
  specialize he₂ blk
  generalize ht₁ : trs₁[blk]? = x at he₁ ⊢
  generalize ht₂ : trs₂[blk]? = y at he₁ he₂
  generalize ht₃ : trs₃[blk]? = z at he₂ ⊢
  cases he₁ with
  | none => cases he₂; exact .none
  | some h₁ =>
    obtain @⟨_, _, h₂⟩ := he₂
    exact .some (tree_equal_trans C _ _ _ (hp _ _ ht₂) (hu₁.1 _ _ ht₁) (hu₂.1 _ _ ht₂)
      (hm₁ _ _ ht₁) (hm₂ _ _ ht₂) (hn₁ _ _ ht₁) (hn₂ _ _ ht₂) h₁ h₂)

end Simuliris.TreeBorrows
