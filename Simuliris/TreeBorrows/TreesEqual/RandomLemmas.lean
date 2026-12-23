/-
Copyright (c) Iris developers and Simuliris developers
Released under the BSD 3-Clause license as described in LICENSE.
Port of simuliris/theories/tree_borrows/trees_equal/random_lemmas.v at 669e5f6.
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

/-! Lookup transfer, ancestry, active permissions and protected offsets. -/

@[expose] public section

namespace Simuliris.TreeBorrows

@[rocq_alias simuliris.tree_borrows.trees_equal.random_lemmas.every_node_iff_every_lookup]
theorem every_node_iff_every_lookup {tr : Tree Item} {prop : Item → Prop}
    (hu : ∀ tg, TreeContains tg tr → ∃ it, TreeItemDetermined tg it tr) :
    EveryNode prop tr ↔ ∀ tg it, TreeLookup tr tg it → prop it := by
  rw [everyNode_eqv_universal]
  constructor
  · rintro he tg it ⟨hx, hd⟩
    apply he
    apply existsNode_increasing _ _ _ hx
    apply everyNode_increasing _ _ _ hd
    rw [everyNode_eqv_universal]
    exact fun _ _ h h' => (h h').symm
  · intro hl it hx
    apply hl it.itag
    have he : TreeContains it.itag tr := by
      apply existsNode_increasing _ _ _ hx
      rw [everyNode_eqv_universal]
      rintro x _ rfl
      rfl
    obtain ⟨it', hd⟩ := hu _ he
    have heq := (everyNode_eqv_universal _ _).mp hd it hx rfl
    rw [← heq] at hd
    exact ⟨he, hd⟩

variable (C : CallIdSet)

@[rocq_alias simuliris.tree_borrows.trees_equal.random_lemmas.tree_equal_implies_globally_unique_1]
theorem tree_equal_implies_globally_unique_1 {d tr₁ tr₂} (h : TreeEqual C d tr₁ tr₂)
    (tg : Tag) (he : TreeContains tg tr₁) : ∃ it, TreeItemDetermined tg it tr₁ := by
  obtain ⟨it₁, _, hl, _⟩ := h.2.2 tg he
  exact ⟨it₁, hl.2⟩

@[rocq_alias simuliris.tree_borrows.trees_equal.random_lemmas.tree_equal_implies_globally_unique_2]
theorem tree_equal_implies_globally_unique_2 {d tr₁ tr₂} (h : TreeEqual C d tr₁ tr₂)
    (tg : Tag) (he : TreeContains tg tr₂) : ∃ it, TreeItemDetermined tg it tr₂ :=
  tree_equal_implies_globally_unique_1 C (tree_equal_sym C _ _ h) tg he

@[rocq_alias simuliris.tree_borrows.trees_equal.random_lemmas.tree_equal_transfer_lookup_1]
theorem tree_equal_transfer_lookup_1 {d tr₁ tr₂ tg it₁} (he : TreeEqual C d tr₁ tr₂)
    (hl : TreeLookup tr₁ tg it₁) :
    ∃ it₂, TreeLookup tr₂ tg it₂ ∧ ItemEqUpToC C tr₁ tr₂ tg d it₁ it₂ := by
  obtain ⟨it₁', it₂, hl₁, hl₂, hi⟩ := he.2.2 _ hl.1
  have heq := tree_determined_unify hl.1 hl.2 hl₁.2
  subst it₁'
  exact ⟨it₂, hl₂, hi⟩

@[rocq_alias simuliris.tree_borrows.trees_equal.random_lemmas.tree_equal_transfer_lookup_2]
theorem tree_equal_transfer_lookup_2 {d tr₁ tr₂ tg it₂} (he : TreeEqual C d tr₁ tr₂)
    (hl : TreeLookup tr₂ tg it₂) :
    ∃ it₁, TreeLookup tr₁ tg it₁ ∧ ItemEqUpToC C tr₁ tr₂ tg d it₁ it₂ := by
  obtain ⟨it₁, hl₁, hi⟩ := tree_equal_transfer_lookup_1 C (tree_equal_sym C _ _ he) hl
  refine ⟨it₁, hl₁, ?_⟩
  rw [← direction_flip_inv d]
  exact item_eq_up_to_C_sym C hi

@[rocq_alias simuliris.tree_borrows.trees_equal.random_lemmas.is_Some_ignore_bind]
theorem is_Some_ignore_bind {X Y : Type _} {o : Option X} {g : X → Y} :
    (o.bind fun x => some (g x)).isSome ↔ o.isSome := by
  cases o <;> simp

@[rocq_alias simuliris.tree_borrows.trees_equal.random_lemmas.mutual_parent_child_both_or_neither]
theorem mutual_parent_child_both_or_neither {tg tg' tr} (hr : StrictParentChildIn tg tg' tr)
    (hr' : StrictParentChildIn tg' tg tr) (br : TBranch Item) (he : ExistsSubtree (Eq br) tr) :
    TreeContains tg (ofBranch br) ↔ TreeContains tg' (ofBranch br) := by
  have transfer : ∀ t t', StrictParentChildIn t t' tr →
      TreeContains t (ofBranch br) → TreeContains t' (ofBranch br) := by
    intro t t' h hx
    rw [StrictParentChildIn, everySubtree_eqv_universal] at h
    have hroot := (existsNode_iff_exists_root _ _).mp hx
    obtain ⟨br', he', ht⟩ := (existsSubtree_eqv_existential _ _).mp hroot
    have hsub := existsSubtree_transitive _ _ _ _ he he'
    have hc := h br' hsub ht
    apply existsNode_transitive _ _ _ _ he'
    obtain ⟨⟨a, s⟩, c⟩ := br'
    exact .inr (.inr hc)
  by_cases ht : TreeContains tg (ofBranch br) <;> by_cases ht' : TreeContains tg' (ofBranch br)
  · exact iff_of_true ht ht'
  · exact False.elim (ht' (transfer _ _ hr ht))
  · exact False.elim (ht (transfer _ _ hr' ht'))
  · exact iff_of_false ht ht'

@[rocq_alias simuliris.tree_borrows.trees_equal.random_lemmas.involution_of_branch]
theorem involution_of_branch {X : Type _} {data : X} {tr₁ tr₂ : Tree X} :
    Tree.branch data tr₁ tr₂ = ofBranch ((data, tr₁), tr₂) := rfl

@[rocq_alias simuliris.tree_borrows.trees_equal.random_lemmas.strict_parent_self_impossible]
theorem strict_parent_self_impossible {tg tr} (he : TreeContains tg tr)
    (hs : StrictParentChildIn tg tg tr) : False := by
  induction tr with
  | empty => exact he
  | branch it s c ihs ihc =>
    obtain ⟨hr, hs, hc⟩ := hs
    rcases he with ht | ht | ht
    · exact ihc (hr ht) hc
    · exact ihs ht hs
    · exact ihc ht hc

@[rocq_alias simuliris.tree_borrows.trees_equal.random_lemmas.mutual_strict_parent_child_impossible]
theorem mutual_strict_parent_child_impossible {tg tg' tr} (he : TreeContains tg tr)
    (_he' : TreeContains tg' tr) (hr : StrictParentChildIn tg tg' tr)
    (hr' : StrictParentChildIn tg' tg tr) : False :=
  strict_parent_self_impossible he (StrictParentChild_transitive _ _ _ _ hr hr')

@[rocq_alias simuliris.tree_borrows.trees_equal.random_lemmas.mutual_parent_child_implies_equal]
theorem mutual_parent_child_implies_equal {tg tg' tr} (he : TreeContains tg tr)
    (he' : TreeContains tg' tr) (hr : ParentChildIn tg tg' tr) (hr' : ParentChildIn tg' tg tr) :
    tg' = tg := by
  rcases hr with h | h
  · exact h.symm
  rcases hr' with h' | h'
  · exact h'
  exact False.elim (mutual_strict_parent_child_impossible he he' h h')

@[rocq_alias simuliris.tree_borrows.trees_equal.random_lemmas.rel_this_antisym]
theorem rel_this_antisym {tr tg tg'} (he : TreeContains tg tr) (he' : TreeContains tg' tr)
    (hr : relDec tr tg tg' = .child .this) : tg = tg' := by
  unfold relDec at hr
  split at hr
  · split at hr
    · exact mutual_parent_child_implies_equal he' he (by assumption) (by assumption)
    · cases hr
  · contradiction

theorem TreeLookup.eq_of_rel_this {tr : Tree Item} {acc tg : Tag} {it i : Item}
    (hl : TreeLookup tr acc it) (hi : TreeLookup tr tg i)
    (hr : relDec tr acc tg = .child .this) : it = i := by
  cases rel_this_antisym hl.1 hi.1 hr
  exact tree_determined_unify hl.1 hl.2 hi.2

@[rocq_alias simuliris.tree_borrows.trees_equal.random_lemmas.rel_dec_refl]
theorem rel_dec_refl (tr : Tree Item) (tg : Tag) : relDec tr tg tg = .child .this := by
  simp [relDec, ParentChildIn]

@[rocq_alias simuliris.tree_borrows.trees_equal.random_lemmas.child_of_this_is_foreign_for_cousin]
theorem child_of_this_is_foreign_for_cousin {tr tgThis tgCous tgChild}
    (ht : TreeUnique tgThis tr) (hc : TreeUnique tgCous tr) (hx : TreeUnique tgChild tr)
    (hr : relDec tr tgThis tgCous = .foreign .cousin)
    (h : match relDec tr tgChild tgThis with | .child _ => True | _ => False) :
    relDec tr tgChild tgCous = .foreign .cousin := by
  cases he : relDec tr tgChild tgThis with
  | foreign p => rw [he] at h; contradiction
  | child p =>
    cases p with
    | this =>
      rw [rel_this_antisym (unique_exists hx) (unique_exists ht) he]
      exact hr
    | strict i =>
      have hn : ¬ParentChildIn tgThis tgCous tr := by
        intro hp
        unfold relDec at hr
        simp only [ite_eq_left hp] at hr
        split at hr <;> cases hr
      have htx : ParentChildIn tgThis tgChild tr := by
        unfold relDec at he
        split at he <;> first | assumption | contradiction
      have hxc : ¬ParentChildIn tgChild tgCous tr :=
        fun h' => hn (ParentChild_transitive _ _ _ _ htx h')
      have hcx : ¬ParentChildIn tgCous tgChild tr :=
        fun h' => cousins_have_disjoint_children _ _ hx ht hc hr htx h'
      simp only [relDec, ite_eq_right hcx, ite_eq_right hxc]

@[rocq_alias simuliris.tree_borrows.trees_equal.random_lemmas.if_fun_absorb_args]
theorem if_fun_absorb_args {X Y : Type _} {b : Bool} {x : X} {f g : X → Y} :
    (if b then f else g) x = if b then f x else g x := by cases b <;> rfl

@[rocq_alias simuliris.tree_borrows.trees_equal.random_lemmas.rel_dec_child_transitive]
theorem rel_dec_child_transitive {tr tg₁ tg₂ tg₃ incl₁ incl₂}
    (h₁ : relDec tr tg₁ tg₂ = .child incl₁) (h₂ : relDec tr tg₂ tg₃ = .child incl₂) :
    ∃ incl₃, relDec tr tg₁ tg₃ = .child incl₃ := by
  unfold relDec at *
  split at h₁ <;> try contradiction
  split at h₂ <;> try contradiction
  have hp : ParentChildIn tg₃ tg₁ tr := ParentChild_transitive _ tg₂ _ _ (by assumption) (by assumption)
  rw [ite_eq_left hp]
  exact ⟨_, rfl⟩

@[rocq_alias simuliris.tree_borrows.trees_equal.random_lemmas.memory_access_same_rel_dec]
theorem memory_access_same_rel_dec {tr tr' acc cids accTg range} (b : Bool)
    (ha : memoryAccessMaybeNonchildrenOnly b acc cids accTg range tr = some tr') (tg tg' : Tag) :
    relDec tr tg tg' = relDec tr' tg tg' :=
  access_same_rel_dec (fn := maybeNonChildrenOnly b (applyAccessPerm acc)) ha tg tg'

namespace RandomLemmas

@[rocq_alias simuliris.tree_borrows.trees_equal.random_lemmas.most_init_comm]
theorem most_init_comm {i i' : PermInit} : mostInit i i' = mostInit i' i := by
  cases i <;> cases i' <;> rfl

end RandomLemmas

@[rocq_alias simuliris.tree_borrows.trees_equal.random_lemmas.most_init_noop]
theorem most_init_noop {i : PermInit} : mostInit i .lazy = i := by cases i <;> rfl

@[rocq_alias simuliris.tree_borrows.trees_equal.random_lemmas.most_init_absorb]
theorem most_init_absorb {i : PermInit} : mostInit i .init = .init := by cases i <;> rfl

namespace RandomLemmas

@[rocq_alias simuliris.tree_borrows.trees_equal.random_lemmas.tree_lookup_IsTag]
theorem tree_lookup_IsTag (tr : Tree Item) (tg : Tag) (it : Item) (h : TreeLookup tr tg it) :
    IsTag tg it := by
  obtain ⟨it₂, hi, ht⟩ := (existsNode_eqv_existential (IsTag tg) tr).mp h.1
  have he := (everyNode_eqv_universal (fun x => IsTag tg x → x = it) tr).mp h.2 it₂ hi ht
  rw [← he]
  exact ht

@[rocq_alias simuliris.tree_borrows.trees_equal.random_lemmas.tree_lookup_unique]
theorem tree_lookup_unique (tr : Tree Item) (tg : Tag) (it₁ it₂ : Item)
    (h₁ : TreeLookup tr tg it₁) (h₂ : TreeLookup tr tg it₂) : it₁ = it₂ := by
  apply (everyNode_eqv_universal (fun x => IsTag tg x → x = it₂) tr).mp h₂.2 it₁
  · exact exists_determined_exists _ _ _ h₂.1 h₁.2
  · exact RandomLemmas.tree_lookup_IsTag _ _ _ h₁

end RandomLemmas

theorem TreesLookup.at_tree {trs : Trees} {blk : Block} {tg : Tag} {it : Item} {tr : Tree Item}
    (hl : TreesLookup trs blk tg it) (htr : trs[blk]? = some tr) : TreeLookup tr tg it := by
  obtain ⟨tr', htr', hit⟩ := hl
  cases Option.some.inj (htr'.symm.trans htr)
  exact hit

theorem TreesLookup.unique {trs : Trees} {blk : Block} {tg : Tag} {it it' : Item}
    (hl : TreesLookup trs blk tg it) (hl' : TreesLookup trs blk tg it') : it = it' := by
  obtain ⟨tr, htr, hit⟩ := hl
  exact RandomLemmas.tree_lookup_unique _ _ _ _ hit (hl'.at_tree htr)

@[rocq_alias simuliris.tree_borrows.trees_equal.random_lemmas.parent_has_disabled_perm_is_pseudo_disabled]
theorem parent_has_disabled_perm_is_pseudo_disabled (tr : Tree Item) (tg witness : Tag) (loc : Int)
    (h : ParentHasPerm .disabled tr tg witness loc) : DisabledInPractice C tr tg witness loc := by
  obtain ⟨it, incl, h₀, h₁, h₂, h₃⟩ := h
  refine .parent it incl h₀ h₁ ?_
  cases hh : itemLookup it loc with
  | mk ini p =>
    rw [hh] at h₂ h₃
    cases h₂
    cases h₃
    exact .init _

@[rocq_alias simuliris.tree_borrows.trees_equal.random_lemmas.if_same_guard_equal]
theorem RandomLemmas.if_same_guard_equal {P Q : Prop} {T : Type _} {x y x' y' : T} [Decidable P] [Decidable Q]
    (hi : P ↔ Q) (hx : x = x') (hy : y = y') :
    (if P then x else y) = (if Q then x' else y') := by
  by_cases hp : P
  · rw [ite_eq_left hp, ite_eq_left (hi.mp hp), hx]
  · rw [ite_eq_right hp, ite_eq_right (mt hi.mpr hp), hy]

@[rocq_alias simuliris.tree_borrows.trees_equal.random_lemmas.exists_node_to_tree_lookup]
theorem exists_node_to_tree_lookup (tr : Tree Item) (itm : Item)
    (hu : ∀ tg, TreeContains tg tr → TreeUnique tg tr) (he : ExistsNode (Eq itm) tr) :
    TreeLookup tr itm.itag itm := by
  have hc : TreeContains itm.itag tr := by
    apply existsNode_increasing _ _ _ he
    rw [everyNode_eqv_universal]
    rintro it _ rfl
    rfl
  refine ⟨hc, ?_⟩
  obtain ⟨it₂, hd⟩ := unique_lookup _ _ (hu _ hc)
  have heq := (everyNode_eqv_universal _ _).mp hd itm he rfl
  subst it₂
  exact hd

@[rocq_alias simuliris.tree_borrows.trees_equal.random_lemmas.is_Some_if]
theorem is_Some_if {A : Type _} (P : Bool) (s : A) (h : (if P then some s else none).isSome) :
    P := by cases P <;> simp_all

@[rocq_alias simuliris.tree_borrows.trees_equal.random_lemmas.is_Some_if_neg]
theorem is_Some_if_neg {A : Type _} (P : Bool) (s : A) (h : (if P then none else some s).isSome) :
    P = false := by cases P <;> simp_all

@[rocq_alias simuliris.tree_borrows.trees_equal.random_lemmas.tree_apply_access_preserves_protector]
theorem tree_apply_access_preserves_protector {tr tr' tg accTg kind range b it it'}
    (hl : TreeLookup tr tg it) (hl' : TreeLookup tr' tg it')
    (ha : treeApplyAccess (maybeNonChildrenOnly b (applyAccessPerm kind)) C accTg range tr = some tr') :
    it'.iprot = it.iprot := by
  obtain ⟨it'', hs, _, hd⟩ := apply_access_spec_per_node hl.1 hl.2 ha
  have hm := item_apply_access_preserves_metadata it it'' hs.symm
  rw [tree_determined_unify hl'.1 hl'.2 hd]
  exact hm.2.1.symm

@[rocq_alias simuliris.tree_borrows.trees_equal.random_lemmas.item_wf_item_lookup_active]
theorem item_wf_item_lookup_active (it : Item) (ev₁ : Tag) (ev₂ : CallId) (off : Int)
    (hw : ItemWf it ev₁ ev₂) (ha : (itemLookup it off).perm = .active) :
    (itemLookup it off).initialized = .init := by
  unfold itemLookup at *
  cases h : it.iperm[off]? with
  | some p =>
    rw [h] at ha
    exact hw.permsValid _ _ h ha
  | none =>
    rw [h] at ha
    exact False.elim (hw.defaultPermValid ha)

@[rocq_alias simuliris.tree_borrows.trees_equal.random_lemmas.tree_all_protected_initialized_elem_of]
theorem tree_all_protected_initialized_elem_of (cid : CallId) (tr : Tree Item) (tg : Tag)
    (lst : GMap Int AccessKind) (hu : ∀ t, TreeContains t tr → TreeUnique t tr) :
    (tg, lst) ∈ treeGetAllProtectedTagsInitializedLocs cid tr ↔
    ∃ it, TreeLookup tr tg it ∧ ProtectorIsForCall cid it.iprot ∧
      ∀ (z : Int) v, lst[z]? = some v ↔ (itemLookup it z).initialized = .init ∧
        (itemLookup it z).perm ≠ .cell ∧ (v = .write ↔ (itemLookup it z).perm = .active) := by
  rw [tree_all_protected_initialized_exists_node, existsNode_eqv_existential]
  constructor
  · rintro ⟨it, he, ht, hp⟩
    have hl := exists_node_to_tree_lookup _ _ hu he
    rw [ht] at hl
    exact ⟨it, hl, hp⟩
  · rintro ⟨it, hl, hp⟩
    exact ⟨it, tree_lookup_to_exists_node _ _ _ hl, tree_lookup_correct_tag hl, hp⟩

@[rocq_alias simuliris.tree_borrows.trees_equal.random_lemmas.parents_not_disabled_child_not_active]
theorem parents_not_disabled_child_not_active (tr : Tree Item) (tg₁ tg₂ : Tag)
    (it₁ it₂ : Item) (off : Int) (hw : WfTree tr) (hpp : ParentsMoreActive tr)
    (hl₁ : TreeLookup tr tg₁ it₁) (hl₂ : TreeLookup tr tg₂ it₂) (hc : ParentChildIn tg₁ tg₂ tr)
    (hp₁ : (itemLookup it₁ off).perm = .disabled) (hp₂ : (itemLookup it₂ off).perm = .active) :
    False := by
  have hh := (every_child_ParentChildIn _ _ _ hw (hw tg₁ hl₁.1)).mp (hpp tg₁)
    it₁ hl₁.2 tg₂ (hw tg₂ hl₂.1) hc
  rw [everyNode_eqv_universal] at hh
  have ha := hh it₂ (tree_lookup_to_exists_node _ _ _ hl₂) (tree_lookup_correct_tag hl₂) off hp₂
  rw [hp₁] at ha
  rcases ha with h | h <;> contradiction

end Simuliris.TreeBorrows
