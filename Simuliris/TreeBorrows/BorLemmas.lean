/-
Copyright (c) Iris developers and Simuliris developers
Released under the BSD 3-Clause license as described in LICENSE.
Port of simuliris/theories/tree_borrows/bor_lemmas.v at 669e5f6.
-/
module

public import Simuliris.TreeBorrows.LangBase
public import Simuliris.TreeBorrows.Notation
public import Simuliris.TreeBorrows.BorSemantics
public import Simuliris.TreeBorrows.Tree
public import Simuliris.TreeBorrows.TreeLemmas

/-! Counting, ancestry, insertion and lookup of tags in trees of items. -/

@[expose] public section

namespace Simuliris.TreeBorrows

open GMap

@[rocq_alias simuliris.tree_borrows.bor_lemmas.most_init_comm]
theorem most_init_comm (m1 m2 : PermInit) : mostInit m1 m2 = mostInit m2 m1 := by
  cases m1 <;> cases m2 <;> rfl

@[rocq_alias simuliris.tree_borrows.bor_lemmas.unique_somewhere]
theorem unique_somewhere {a b : Nat} : a + b = 1 → (a = 1 ∧ b = 0) ∨ (b = 1 ∧ a = 0) := by omega

@[rocq_alias simuliris.tree_borrows.bor_lemmas.unique_somewhere_3way]
theorem unique_somewhere_3way {a b c : Nat} :
    a + b + c = 1 → (a = 1 ∧ b = 0 ∧ c = 0) ∨ (a = 0 ∧ b = 1 ∧ c = 0) ∨
      (a = 0 ∧ b = 0 ∧ c = 1) := by omega

@[rocq_alias simuliris.tree_borrows.bor_lemmas.unique_found_here]
theorem unique_found_here {a b : Nat} : 1 + a + b = 1 → a = 0 ∧ b = 0 := by omega

@[rocq_alias simuliris.tree_borrows.bor_lemmas.absent_nowhere]
theorem absent_nowhere {a b c : Nat} : a + b + c = 0 ↔ a = 0 ∧ b = 0 ∧ c = 0 := by omega

@[rocq_alias simuliris.tree_borrows.bor_lemmas.exists_somewhere]
theorem exists_somewhere {a b c : Nat} : a + b + c ≥ 1 ↔ a ≥ 1 ∨ b ≥ 1 ∨ c ≥ 1 := by omega

section BranchEquations

variable (tg : Tag) (it : Item) (s c : Tree Item)

theorem treeCountTg_branch : treeCountTg tg (.branch it s c) =
    (if hasTag tg it then 1 else 0) + treeCountTg tg s + treeCountTg tg c := rfl

theorem treeCountTg_empty : treeCountTg tg .empty = 0 := rfl

theorem TreeContains_branch : TreeContains tg (.branch it s c) =
    (IsTag tg it ∨ TreeContains tg s ∨ TreeContains tg c) := rfl

theorem TreeItemDetermined_branch (x : Item) : TreeItemDetermined tg x (.branch it s c) =
    ((IsTag tg it → it = x) ∧ TreeItemDetermined tg x s ∧ TreeItemDetermined tg x c) := rfl

theorem StrictParentChildIn_branch (tg' : Tag) : StrictParentChildIn tg tg' (.branch it s c) =
    ((IsTag tg it → TreeContains tg' c) ∧ StrictParentChildIn tg tg' s ∧ StrictParentChildIn tg tg' c) :=
  rfl

theorem ImmediateParentChildIn_branch (tg' : Tag) : ImmediateParentChildIn tg tg' (.branch it s c) =
    ((IsTag tg it → ExistsSibling (IsTag tg') c) ∧
      ImmediateParentChildIn tg tg' s ∧ ImmediateParentChildIn tg tg' c) := rfl

end BranchEquations

@[rocq_alias simuliris.tree_borrows.bor_lemmas.unique_exists]
theorem unique_exists {tr : Tree Item} {tg : Tag} (h : TreeUnique tg tr) :
    TreeContains tg tr := by
  unfold TreeUnique at h
  induction tr with
  | empty => contradiction
  | branch data s c ihs ihc =>
    rw [treeCountTg_branch] at h
    rw [TreeContains_branch]
    by_cases ht : IsTag tg data
    · exact .inl ht
    · simp only [hasTag, ht, decide_false, Bool.false_eq_true, ite_false, Nat.zero_add] at h
      rcases unique_somewhere h with ⟨hs, _⟩ | ⟨hc, _⟩
      · exact .inr (.inl (ihs hs))
      · exact .inr (.inr (ihc hc))

@[rocq_alias simuliris.tree_borrows.bor_lemmas.count_gt0_exists]
theorem count_gt0_exists {tr : Tree Item} {tg : Tag} :
    treeCountTg tg tr ≥ 1 ↔ TreeContains tg tr := by
  induction tr with
  | empty => change (0 : Nat) ≥ 1 ↔ False; decide
  | branch data s c ihs ihc =>
    rw [treeCountTg_branch, TreeContains_branch, exists_somewhere, ihs, ihc]
    by_cases ht : IsTag tg data
    · simp [hasTag, iff_true_intro ht]
    · simp [hasTag, ht]

@[rocq_alias simuliris.tree_borrows.bor_lemmas.count_0_not_exists]
theorem count_0_not_exists (tr : Tree Item) (tg : Tag) :
    treeCountTg tg tr = 0 ↔ ¬TreeContains tg tr := by
  induction tr with
  | empty => exact ⟨fun _ => id, fun _ => rfl⟩
  | branch data s c ihs ihc =>
    rw [treeCountTg_branch, TreeContains_branch, absent_nowhere]
    constructor
    · rintro ⟨h, hs, hc⟩ (ht | ht | ht)
      · simp [hasTag, ht] at h
      · exact ihs.mp hs ht
      · exact ihc.mp hc ht
    · intro hn
      have ht : ¬IsTag tg data := fun h => hn (.inl h)
      exact ⟨by simp [hasTag, ht], ihs.mpr fun h => hn (.inr (.inl h)),
        ihc.mpr fun h => hn (.inr (.inr h))⟩

@[rocq_alias simuliris.tree_borrows.bor_lemmas.absent_determined]
theorem absent_determined (tr : Tree Item) (tg : Tag) (h : treeCountTg tg tr = 0) :
    ∀ it, TreeItemDetermined tg it tr := by
  induction tr with
  | empty => exact fun _ => True.intro
  | branch data s c ihs ihc =>
    rw [treeCountTg_branch, absent_nowhere] at h
    obtain ⟨h, hs, hc⟩ := h
    intro it
    rw [TreeItemDetermined_branch]
    refine ⟨fun ht => ?_, ihs hs it, ihc hc it⟩
    simp [hasTag, ht] at h

@[rocq_alias simuliris.tree_borrows.bor_lemmas.unique_lookup]
theorem unique_lookup (tr : Tree Item) (tg : Tag) (h : TreeUnique tg tr) :
    ∃ it, TreeItemDetermined tg it tr := by
  unfold TreeUnique at h
  induction tr with
  | empty => contradiction
  | branch data s c ihs ihc =>
    rw [treeCountTg_branch] at h
    by_cases ht : IsTag tg data
    · simp only [hasTag, decide_eq_true ht, ite_true] at h
      obtain ⟨hs, hc⟩ := unique_found_here h
      refine ⟨data, ?_⟩
      rw [TreeItemDetermined_branch]
      exact ⟨fun _ => rfl, absent_determined s tg hs data, absent_determined c tg hc data⟩
    · simp only [hasTag, ht, decide_false, Bool.false_eq_true, ite_false, Nat.zero_add] at h
      rcases unique_somewhere h with ⟨hs, hc⟩ | ⟨hc, hs⟩
      · obtain ⟨it, hi⟩ := ihs hs
        refine ⟨it, ?_⟩
        rw [TreeItemDetermined_branch]
        exact ⟨fun h => (ht h).elim, hi, absent_determined c tg hc it⟩
      · obtain ⟨it, hi⟩ := ihc hc
        refine ⟨it, ?_⟩
        rw [TreeItemDetermined_branch]
        exact ⟨fun h => (ht h).elim, absent_determined s tg hs it, hi⟩

@[rocq_alias simuliris.tree_borrows.bor_lemmas.exists_determined_exists]
theorem exists_determined_exists (tr : Tree Item) (tg : Tag) (it : Item) (h : TreeContains tg tr)
    (hd : TreeItemDetermined tg it tr) : ExistsNode (Eq it) tr := by
  induction tr with
  | empty => exact False.elim h
  | branch data s c ihs ihc =>
    rw [TreeItemDetermined_branch] at hd
    rw [TreeContains_branch] at h
    rw [ExistsNode_branch]
    rcases h with ht | hs | hc
    · exact .inl (hd.1 ht).symm
    · exact .inr (.inl (ihs hs hd.2.1))
    · exact .inr (.inr (ihc hc hd.2.2))

@[rocq_alias simuliris.tree_borrows.bor_lemmas.insert_eqv_strict_rel]
theorem insert_eqv_strict_rel (t t' : Tag) (ins : Item) (tr : Tree Item) (search : Item → Prop)
    [DecidablePred search] (hn : ¬IsTag t ins) (hn' : ¬IsTag t' ins) :
    StrictParentChildIn t t' tr ↔ StrictParentChildIn t t' (insertChildAt tr ins search) := by
  induction tr with
  | empty => rfl
  | branch data s c ihs ihc =>
    rw [StrictParentChildIn_branch, ihs, ihc, insertChildAt]
    split
    · rw [StrictParentChildIn_branch, StrictParentChildIn_branch, TreeContains_branch]
      constructor
      · rintro ⟨hd, hs, hc⟩
        exact ⟨fun h => .inr (.inl (insert_preserves_exists ins c search (IsTag t') (hd h))),
          hs, (fun h => (hn h).elim), hc, True.intro⟩
      · rintro ⟨hd, hs, _, hc, _⟩
        refine ⟨fun h => ?_, hs, hc⟩
        rcases hd h with h' | h' | h'
        · exact (hn' h').elim
        · exact insert_false_infer_exists ins c search (IsTag t') hn' h'
        · exact False.elim h'
    · rw [StrictParentChildIn_branch]
      exact ⟨fun ⟨hd, h⟩ => ⟨fun ht => insert_preserves_exists ins c search (IsTag t') (hd ht), h⟩,
        fun ⟨hd, h⟩ => ⟨fun ht => insert_false_infer_exists ins c search (IsTag t') hn' (hd ht), h⟩⟩

@[rocq_alias simuliris.tree_borrows.bor_lemmas.insert_eqv_rel]
theorem insert_eqv_rel (t t' : Tag) (ins : Item) (tr : Tree Item) (search : Item → Prop)
    [DecidablePred search] (hn : ¬IsTag t ins) (hn' : ¬IsTag t' ins) :
    ParentChildIn t t' tr ↔ ParentChildIn t t' (insertChildAt tr ins search) := by
  unfold ParentChildIn
  rw [insert_eqv_strict_rel t t' ins tr search hn hn']

@[rocq_alias simuliris.tree_borrows.bor_lemmas.insert_eqv_imm_rel]
theorem insert_eqv_imm_rel (t t' : Tag) (ins : Item) (tr : Tree Item) (search : Item → Prop)
    [DecidablePred search] (hn : ¬IsTag t ins) (hn' : ¬IsTag t' ins) :
    ImmediateParentChildIn t t' tr ↔ ImmediateParentChildIn t t' (insertChildAt tr ins search) := by
  induction tr with
  | empty => rfl
  | branch data s c ihs ihc =>
    rw [ImmediateParentChildIn_branch, ihs, ihc, insertChildAt]
    split
    · rw [ImmediateParentChildIn_branch, ImmediateParentChildIn_branch, ExistsSibling_branch,
        ← existsSibling_insert ins c search]
      constructor
      · rintro ⟨hd, hs, hc⟩
        exact ⟨fun h => .inr (hd h), hs, (fun h => (hn h).elim), hc, True.intro⟩
      · rintro ⟨hd, hs, _, hc, _⟩
        exact ⟨fun h => (hd h).resolve_left hn', hs, hc⟩
    · rw [ImmediateParentChildIn_branch, ← existsSibling_insert ins c search]

@[rocq_alias simuliris.tree_borrows.bor_lemmas.insert_produces_StrictParentChild]
theorem insert_produces_StrictParentChild (t : Tag) (ins : Item) (tr : Tree Item)
    (hn : ¬IsTag t ins) : StrictParentChildIn t ins.itag (insertChildAt tr ins (IsTag t)) := by
  induction tr with
  | empty => exact True.intro
  | branch data s c ihs ihc =>
    rw [insertChildAt]
    split
    · rw [StrictParentChildIn_branch, StrictParentChildIn_branch, TreeContains_branch]
      exact ⟨fun _ => .inl rfl, ihs, fun h => (hn h).elim, ihc, True.intro⟩
    · rename_i h
      rw [StrictParentChildIn_branch]
      exact ⟨fun he => (h he).elim, ihs, ihc⟩

@[rocq_alias simuliris.tree_borrows.bor_lemmas.insert_produces_ParentChild]
theorem insert_produces_ParentChild (t tg : Tag) (ins : Item) (tr : Tree Item)
    (ht : IsTag tg ins) (hne : tg ≠ t) : ParentChildIn t tg (insertChildAt tr ins (IsTag t)) := by
  have hn : ¬IsTag t ins := fun h => hne ((Eq.symm ht).trans h)
  have h := insert_produces_StrictParentChild t ins tr hn
  rw [show ins.itag = tg from ht] at h
  exact .inr h

@[rocq_alias simuliris.tree_borrows.bor_lemmas.insert_produces_ImmediateParentChild]
theorem insert_produces_ImmediateParentChild (t : Tag) (ins : Item) (tr : Tree Item)
    (hn : ¬IsTag t ins) : ImmediateParentChildIn t ins.itag (insertChildAt tr ins (IsTag t)) := by
  induction tr with
  | empty => exact True.intro
  | branch data s c ihs ihc =>
    rw [insertChildAt]
    split
    · rw [ImmediateParentChildIn_branch, ImmediateParentChildIn_branch, ExistsSibling_branch]
      exact ⟨fun _ => .inl rfl, ihs, fun h => (hn h).elim, ihc, True.intro⟩
    · rename_i h
      rw [ImmediateParentChildIn_branch]
      exact ⟨fun he => (h he).elim, ihs, ihc⟩

@[rocq_alias simuliris.tree_borrows.bor_lemmas.ImmediateParentChild_of_insert_is_parent]
theorem ImmediateParentChild_of_insert_is_parent (t t' : Tag) (ins : Item) (tr : Tree Item)
    (hn : ¬ExistsNode (IsTag ins.itag) tr) (he : ExistsNode (IsTag t') tr) (hne : t ≠ ins.itag)
    (hi : ImmediateParentChildIn t' ins.itag (insertChildAt tr ins (IsTag t))) : t = t' := by
  induction tr with
  | empty => exact False.elim he
  | branch it s c ihs ihc =>
    rw [ExistsNode_branch] at hn he
    rw [insertChildAt] at hi
    by_cases hs : ExistsNode (IsTag t') s
    · apply ihs (fun h => hn (.inr (.inl h))) hs
      split at hi <;> rw [ImmediateParentChildIn_branch] at hi <;> exact hi.2.1
    by_cases hc : ExistsNode (IsTag t') c
    · apply ihc (fun h => hn (.inr (.inr h))) hc
      split at hi
      · rw [ImmediateParentChildIn_branch, ImmediateParentChildIn_branch] at hi
        exact hi.2.2.2.1
      · rw [ImmediateParentChildIn_branch] at hi
        exact hi.2.2
    have ht := he.resolve_right (fun h => hc (h.resolve_left hs))
    split at hi
    · rename_i h
      exact (Eq.symm h).trans ht
    · rw [ImmediateParentChildIn_branch] at hi
      have h := hi.1 ht
      have ha : ¬ExistsNode (IsTag ins.itag) c := fun hn' => hn (.inr (.inr hn'))
      clear ihs ihc hi hn he hc
      exfalso
      induction c with
      | empty => exact h
      | branch x s' c' ihs' _ =>
        rw [ExistsNode_branch] at ha
        rw [insertChildAt] at h
        split at h <;> rw [ExistsSibling_branch] at h
        · rename_i hx
          apply ihs' (h.resolve_left fun hi' => hne ((Eq.symm hx).trans hi'))
          exact fun hs' => ha (.inr (.inl hs'))
        · apply ihs' (h.resolve_left fun hi' => ha (.inl hi'))
          exact fun hs' => ha (.inr (.inl hs'))

@[rocq_alias simuliris.tree_borrows.bor_lemmas.join_map_eqv_strict_rel]
theorem join_map_eqv_strict_rel (t t' : Tag) (tr tr' : Tree Item) (fn : Item → Option Item)
    (hp : ∀ it it', fn it = some it' → it.itag = it'.itag)
    (h : joinNodes (mapNodes fn tr) = some tr') :
    StrictParentChildIn t t' tr ↔ StrictParentChildIn t t' tr' := by
  induction tr generalizing tr' with
  | empty => cases h; rfl
  | branch data s c ihs ihc =>
    rw [mapNodes_branch] at h
    obtain ⟨data', s', c', rfl, hd, hs, hc⟩ := destruct_joined _ _ _ _ h
    rw [StrictParentChildIn_branch, StrictParentChildIn_branch, ihs s' hs, ihc c' hc]
    have he : TreeContains t' c ↔ TreeContains t' c' :=
      join_map_preserves_exists c c' (IsTag t') fn
        (fun x y h => by unfold IsTag; rw [hp x y h]) hc
    rw [he, show IsTag t data ↔ IsTag t data' by unfold IsTag; rw [hp _ _ hd]]

@[rocq_alias simuliris.tree_borrows.bor_lemmas.join_map_eqv_rel]
theorem join_map_eqv_rel {t t' : Tag} {tr tr' : Tree Item} {fn : Item → Option Item}
    (hp : ∀ it it', fn it = some it' → it.itag = it'.itag)
    (h : joinNodes (mapNodes fn tr) = some tr') :
    ParentChildIn t t' tr ↔ ParentChildIn t t' tr' := by
  unfold ParentChildIn
  rw [join_map_eqv_strict_rel t t' tr tr' fn hp h]

@[rocq_alias simuliris.tree_borrows.bor_lemmas.join_map_eqv_imm_rel]
theorem join_map_eqv_imm_rel {t t' : Tag} {tr tr' : Tree Item} {fn : Item → Option Item}
    (hp : ∀ it it', fn it = some it' → it.itag = it'.itag)
    (h : joinNodes (mapNodes fn tr) = some tr') :
    ImmediateParentChildIn t t' tr ↔ ImmediateParentChildIn t t' tr' := by
  induction tr generalizing tr' with
  | empty => cases h; rfl
  | branch data s c ihs ihc =>
    rw [mapNodes_branch] at h
    obtain ⟨data', s', c', rfl, hd, hs, hc⟩ := destruct_joined _ _ _ _ h
    rw [ImmediateParentChildIn_branch, ImmediateParentChildIn_branch, ihs hs, ihc hc]
    rw [join_map_preserves_exists_sibling c c' (IsTag t') fn
      (fun x y h => by unfold IsTag; rw [hp x y h]) hc,
      show IsTag t data ↔ IsTag t data' by unfold IsTag; rw [hp _ _ hd]]

@[rocq_alias simuliris.tree_borrows.bor_lemmas.Immediate_is_StrictChildTag]
theorem Immediate_is_StrictChildTag (tg : Tag) (tr : TBranch Item) (h : HasImmediateChildTag tg tr) :
    HasStrictChildTag tg tr := by
  obtain ⟨⟨_, _⟩, c⟩ := tr
  exact existsSibling_existsNode c (IsTag tg) h

@[rocq_alias simuliris.tree_borrows.bor_lemmas.Immediate_is_StrictParentChild]
theorem Immediate_is_StrictParentChild (t1 t2 : Tag) (tr : Tree Item)
    (hi : ImmediateParentChildIn t1 t2 tr) : StrictParentChildIn t1 t2 tr := by
  unfold StrictParentChildIn
  unfold ImmediateParentChildIn at hi
  rw [everySubtree_eqv_universal] at hi ⊢
  intro br h ht
  exact Immediate_is_StrictChildTag t2 br (hi br h ht)

@[rocq_alias simuliris.tree_borrows.bor_lemmas.StrictParentChild_transitive]
theorem StrictParentChild_transitive (t t' t'' : Tag) (tr : Tree Item)
    (h : StrictParentChildIn t t' tr) (h' : StrictParentChildIn t' t'' tr) :
    StrictParentChildIn t t'' tr := by
  induction tr with
  | empty => exact True.intro
  | branch data s c ihs ihc =>
    rw [StrictParentChildIn_branch] at h h' ⊢
    obtain ⟨hd, hs, hc⟩ := h
    obtain ⟨hd', hs', hc'⟩ := h'
    refine ⟨fun ht => ?_, ihs hs hs', ihc hc hc'⟩
    have he := hd ht
    clear ihc hc hd hd'
    induction c with
    | empty => exact False.elim he
    | branch it a b iha ihb =>
      rw [StrictParentChildIn_branch] at hc'
      rw [TreeContains_branch] at he ⊢
      rcases he with he | he | he
      · exact .inr (.inr (hc'.1 he))
      · exact .inr (.inl (iha hc'.2.1 he))
      · exact .inr (.inr (ihb hc'.2.2 he))

@[rocq_alias simuliris.tree_borrows.bor_lemmas.ParentChild_transitive]
theorem ParentChild_transitive (t t' t'' : Tag) (tr : Tree Item)
    (h : ParentChildIn t t' tr) (h' : ParentChildIn t' t'' tr) : ParentChildIn t t'' tr := by
  by_cases he : t = t'
  · subst t'; exact h'
  by_cases he' : t' = t''
  · subst t''; exact h
  unfold ParentChildIn at *
  exact .inr (StrictParentChild_transitive t t' t'' tr (h.resolve_left he) (h'.resolve_left he'))

@[rocq_alias simuliris.tree_borrows.bor_lemmas.insert_produces_StrictParentChild_transitive]
theorem insert_produces_StrictParentChild_transitive (t t' : Tag) (ins : Item) (tr : Tree Item)
    (hn : ¬IsTag t ins) (hn' : ¬IsTag t' ins) (h : StrictParentChildIn t t' tr) :
    StrictParentChildIn t ins.itag (insertChildAt tr ins (IsTag t')) :=
  StrictParentChild_transitive t t' ins.itag _
    ((insert_eqv_strict_rel t t' ins tr (IsTag t') hn hn').mp h)
    (insert_produces_StrictParentChild t' ins tr hn')

@[rocq_alias simuliris.tree_borrows.bor_lemmas.insert_produces_minimal_ParentChild]
theorem insert_produces_minimal_ParentChild (t t' : Tag) (ins : Item) (tr : Tree Item)
    (_hn : ¬IsTag t ins) (_hn' : ¬IsTag t' ins) (hd : t ≠ t') (ha : ¬TreeContains ins.itag tr)
    (hp : StrictParentChildIn t ins.itag (insertChildAt tr ins (IsTag t'))) :
    StrictParentChildIn t t' tr := by
  unfold TreeContains at ha
  rw [← every_not_eqv_not_exists] at ha
  induction tr with
  | empty => exact True.intro
  | branch data s c ihs ihc =>
    rw [EveryNode_branch] at ha
    rw [insertChildAt] at hp
    rw [StrictParentChildIn_branch]
    split at hp
    · rename_i ht'
      rw [StrictParentChildIn_branch, StrictParentChildIn_branch] at hp
      exact ⟨fun h => (hd ((Eq.symm h).trans ht')).elim, ihs ha.2.1 hp.2.1, ihc ha.2.2 hp.2.2.2.1⟩
    · rw [StrictParentChildIn_branch] at hp
      exact ⟨fun ht => exists_insert_requires_parent ins (IsTag t') (IsTag ins.itag) c ha.2.2
        (hp.1 ht), ihs ha.2.1 hp.2.1, ihc ha.2.2 hp.2.2⟩

@[rocq_alias simuliris.tree_borrows.bor_lemmas.inserted_empty_children]
theorem inserted_empty_children (t : Tag) (ins : Item) (tr : Tree Item)
    (hf : ¬TreeContains ins.itag tr) :
    EverySubtree (fun br => HasRootTag ins.itag br → EmptyChildren br) (insertChildAt tr ins (IsTag t)) := by
  unfold TreeContains at hf
  rw [← every_not_eqv_not_exists] at hf
  induction tr with
  | empty => exact True.intro
  | branch data s c ihs ihc =>
    rw [EveryNode_branch] at hf
    rw [insertChildAt]
    split
    · rw [EverySubtree_branch, EverySubtree_branch]
      exact ⟨fun h => (hf.1 h).elim, ihs hf.2.1, fun _ => rfl, ihc hf.2.2, True.intro⟩
    · rw [EverySubtree_branch]
      exact ⟨fun h => (hf.1 h).elim, ihs hf.2.1, ihc hf.2.2⟩

@[rocq_alias simuliris.tree_borrows.bor_lemmas.inserted_determined]
theorem inserted_determined (tgp tg : Tag) (ins : Item) (tr : Tree Item)
    (_ht : IsTag tg ins) (hf : ¬TreeContains tg tr) :
    TreeItemDetermined tg ins (insertChildAt tr ins (IsTag tgp)) := by
  unfold TreeContains at hf
  rw [← every_not_eqv_not_exists] at hf
  induction tr with
  | empty => exact True.intro
  | branch data s c ihs ihc =>
    rw [EveryNode_branch] at hf
    rw [insertChildAt]
    split
    · rw [TreeItemDetermined_branch, TreeItemDetermined_branch]
      exact ⟨fun h => (hf.1 h).elim, ihs hf.2.1, fun _ => rfl, ihc hf.2.2, True.intro⟩
    · rw [TreeItemDetermined_branch]
      exact ⟨fun h => (hf.1 h).elim, ihs hf.2.1, ihc hf.2.2⟩

@[rocq_alias simuliris.tree_borrows.bor_lemmas.inserted_count_sum]
theorem inserted_count_sum (tgp tg : Tag) (ins : Item) (tr : Tree Item)
    (ht : IsTag tg ins) (hne : tg ≠ tgp) :
    treeCountTg tg (insertChildAt tr ins (IsTag tgp)) = treeCountTg tg tr + treeCountTg tgp tr := by
  induction tr with
  | empty => rfl
  | branch data s c ihs ihc =>
    rw [insertChildAt]
    split
    · rename_i h
      have hn : ¬IsTag tg data := fun he => hne ((Eq.symm he).trans h)
      simp only [treeCountTg_branch, treeCountTg_empty, ihs, ihc, hasTag, decide_eq_true h,
        decide_eq_true ht, decide_eq_false hn, Bool.false_eq_true, ite_true, ite_false]
      omega
    · rename_i h
      simp only [treeCountTg_branch, ihs, ihc, hasTag, decide_eq_false h, Bool.false_eq_true, ite_false]
      omega

@[rocq_alias simuliris.tree_borrows.bor_lemmas.inserted_unique]
theorem inserted_unique (tgp tg : Tag) (ins : Item) (tr : Tree Item) (ht : IsTag tg ins)
    (hf : ¬TreeContains tg tr) (hu : TreeUnique tgp tr) :
    TreeUnique tg (insertChildAt tr ins (IsTag tgp)) := by
  unfold TreeUnique at hu ⊢
  rw [← count_0_not_exists] at hf
  have hne : tg ≠ tgp := by intro h; rw [h] at hf; rw [hf] at hu; contradiction
  rw [inserted_count_sum tgp tg ins tr ht hne, hf, hu]

@[rocq_alias simuliris.tree_borrows.bor_lemmas.not_strict_parent_of_self]
theorem not_strict_parent_of_self {tg : Tag} {tr : Tree Item} (h : TreeContains tg tr) :
    ¬StrictParentChildIn tg tg tr := by
  induction tr with
  | empty => exact False.elim h
  | branch data s c ihs ihc =>
    rw [TreeContains_branch] at h
    rw [StrictParentChildIn_branch]
    rintro ⟨hd, hs, hc⟩
    rcases h with h | h | h
    · exact ihc (hd h) hc
    · exact ihs h hs
    · exact ihc h hc

@[rocq_alias simuliris.tree_borrows.bor_lemmas.inserted_not_strict_parent]
theorem inserted_not_strict_parent (t : Tag) (ins : Item) (tr : Tree Item)
    (hp : TreeContains t tr) (hf : ¬TreeContains ins.itag tr) (t' : Tag) :
    ¬StrictParentChildIn ins.itag t' (insertChildAt tr ins (IsTag t)) := by
  intro hr
  have hne : t ≠ ins.itag := fun he => hf (he ▸ hp)
  have hne' : t' ≠ ins.itag := by
    intro he
    subst t'
    exact not_strict_parent_of_self (tg := ins.itag)
      (insert_true_produces_exists ins tr (IsTag t) (IsTag ins.itag) rfl hp) hr
  have hem := inserted_empty_children t ins tr hf
  clear hf
  induction tr with
  | empty => exact hp
  | branch data s c ihs ihc =>
    rw [TreeContains_branch] at hp
    rw [insertChildAt] at hr hem
    by_cases h : IsTag t data
    · rw [ite_eq_left h, StrictParentChildIn_branch, StrictParentChildIn_branch] at hr
      rw [ite_eq_left h, EverySubtree_branch, EverySubtree_branch] at hem
      rcases hp with hp | hp | hp
      · apply hne'
        exact False.elim (hr.2.2.1 rfl)
      · exact ihs hp hr.2.1 hem.2.1
      · exact ihc hp hr.2.2.2.1 hem.2.2.2.1
    · rw [ite_eq_right h, StrictParentChildIn_branch] at hr
      rw [ite_eq_right h, EverySubtree_branch] at hem
      rcases hp with hp | hp | hp
      · exact h hp
      · exact ihs hp hr.2.1 hem.2.1
      · exact ihc hp hr.2.2 hem.2.2

@[rocq_alias simuliris.tree_borrows.bor_lemmas.create_child_isSome]
theorem create_child_isSome (tr : Tree Item) (tgp tgc : Tag) (pk : PointerKind) (im : InteriorMut)
    (rk : RetagKind) (cid : CallId) (cids : CallIdSet) (tr' : Tree Item)
    (h : createChild cids tgp tgc pk im rk cid tr = some tr') :
    ∃ x, createNewItem tgc pk im rk cid = some x ∧ tr' = insertChildAt tr x (IsTag tgp) := by
  unfold createChild at h
  obtain ⟨x, hx, h⟩ := Option.bind_eq_some_iff.mp h
  exact ⟨x, hx, (Option.some.inj h).symm⟩

@[rocq_alias simuliris.tree_borrows.bor_lemmas.new_item_has_tag]
theorem new_item_has_tag (tg : Tag) (pk : PointerKind) (im : InteriorMut) (rk : RetagKind)
    (cid : CallId) (it : Item) (h : createNewItem tg pk im rk cid = some it) : IsTag tg it := by
  unfold createNewItem at h
  obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  rfl

@[rocq_alias simuliris.tree_borrows.bor_lemmas.insertion_contains]
theorem insertion_contains (tr : Tree Item) (tgp tgc : Tag) (pk : PointerKind) (im : InteriorMut)
    (rk : RetagKind) (cid : CallId) (cids : CallIdSet) (tr' : Tree Item) (hp : TreeContains tgp tr)
    (h : createChild cids tgp tgc pk im rk cid tr = some tr') : TreeContains tgc tr' := by
  obtain ⟨it, hi, rfl⟩ := create_child_isSome _ _ _ _ _ _ _ _ _ h
  exact insert_true_produces_exists it tr (IsTag tgp) (IsTag tgc) (new_item_has_tag _ _ _ _ _ _ hi) hp

@[rocq_alias simuliris.tree_borrows.bor_lemmas.insertion_order_nonstrictparent]
theorem insertion_order_nonstrictparent (tr : Tree Item) (tg tg' : Tag) (hf : ¬TreeContains tg tr)
    (tgp : Tag) (cids : CallIdSet) (pk : PointerKind) (im : InteriorMut) (rk : RetagKind)
    (cid : CallId) (tr' : Tree Item) (hp : TreeContains tgp tr)
    (h : createChild cids tgp tg pk im rk cid tr = some tr') : ¬StrictParentChildIn tg tg' tr' := by
  obtain ⟨it, hi, rfl⟩ := create_child_isSome _ _ _ _ _ _ _ _ _ h
  have ht : it.itag = tg := new_item_has_tag _ _ _ _ _ _ hi
  subst tg
  exact inserted_not_strict_parent tgp it tr hp hf tg'

@[rocq_alias simuliris.tree_borrows.bor_lemmas.insertion_order_nonparent]
theorem insertion_order_nonparent (tr : Tree Item) (tg tg' : Tag)
    (he : TreeContains tg' tr) (hf : ¬TreeContains tg tr)
    (tgp : Tag) (cids : CallIdSet) (pk : PointerKind) (im : InteriorMut) (rk : RetagKind)
    (cid : CallId) (tr' : Tree Item) (hp : TreeContains tgp tr)
    (h : createChild cids tgp tg pk im rk cid tr = some tr') : ¬ParentChildIn tg tg' tr' := by
  rintro (rfl | hr)
  · exact hf he
  · exact insertion_order_nonstrictparent tr tg tg' hf _ _ _ _ _ _ _ hp h hr

@[rocq_alias simuliris.tree_borrows.bor_lemmas.tree_determined_specifies_tag]
theorem tree_determined_specifies_tag (tr : Tree Item) (tg : Tag) (it : Item) (h : TreeContains tg tr)
    (hd : TreeItemDetermined tg it tr) : it.itag = tg := by
  obtain ⟨n, hn, ht⟩ := (existsNode_eqv_existential (IsTag tg) tr).mp h
  rw [← (everyNode_eqv_universal (fun x => IsTag tg x → x = it) tr).mp hd n hn ht]
  exact ht

@[rocq_alias simuliris.tree_borrows.bor_lemmas.create_child_determined]
theorem create_child_determined (tr : Tree Item) (tgp : Tag) (pk : PointerKind) (im : InteriorMut)
    (rk : RetagKind) (cid : CallId) (tg : Tag) (hp : TreeContains tgp tr) (hf : ¬TreeContains tg tr)
    (cids : CallIdSet) (tr' : Tree Item) (h : createChild cids tgp tg pk im rk cid tr = some tr') :
    ∃ it, createNewItem tg pk im rk cid = some it ∧ TreeContains tg tr' ∧
      TreeItemDetermined tg it tr' := by
  obtain ⟨it, hi, rfl⟩ := create_child_isSome _ _ _ _ _ _ _ _ _ h
  have ht := new_item_has_tag _ _ _ _ _ _ hi
  exact ⟨it, hi, insert_true_produces_exists it tr (IsTag tgp) (IsTag tg) ht hp,
    inserted_determined tgp tg it tr ht hf⟩

@[rocq_alias simuliris.tree_borrows.bor_lemmas.create_new_item_uniform_perm]
theorem create_new_item_uniform_perm (tg : Tag) (it : Item) (perm : Permission) (pk : PointerKind)
    (im : InteriorMut) (rk : RetagKind) (cid : CallId) (z : Loc')
    (hp : retagPerm pk im rk = some perm) (hi : createNewItem tg pk im rk cid = some it) :
    itemLazyPermAtLoc it z = ⟨.lazy, perm⟩ := by
  rw [createNewItem, hp, Option.bind_some] at hi
  cases hi
  simp [itemLazyPermAtLoc, itemLookup]

@[rocq_alias simuliris.tree_borrows.bor_lemmas.create_child_preserves_determined]
theorem create_child_preserves_determined (tg : Tag) (it : Item) (tr tr' : Tree Item)
    (tg' : Tag) (cids : CallIdSet) (tgp : Tag) (pk : PointerKind) (im : InteriorMut) (rk : RetagKind)
    (cid : CallId) (hne : tg ≠ tg') (hd : TreeItemDetermined tg it tr)
    (h : createChild cids tgp tg' pk im rk cid tr = some tr') : TreeItemDetermined tg it tr' := by
  unfold TreeItemDetermined at hd ⊢
  rw [everyNode_eqv_universal] at hd ⊢
  obtain ⟨x, hx, rfl⟩ := create_child_isSome _ _ _ _ _ _ _ _ _ h
  intro n hn ht
  apply hd n _ ht
  apply insert_false_infer_exists x tr (IsTag tgp) (Eq n) _ hn
  have different : ∀ a b : Item, a.itag ≠ b.itag → a ≠ b :=
    fun _ _ hn he => hn (congrArg Item.itag he)
  apply different
  rw [show n.itag = tg from ht, show x.itag = tg' from new_item_has_tag _ _ _ _ _ _ hx]
  exact hne

@[rocq_alias simuliris.tree_borrows.bor_lemmas.create_child_preserves_count]
theorem create_child_preserves_count (tg : Tag) (tr tr' : Tree Item)
    (tg' : Tag) (cids : CallIdSet) (tgp : Tag) (pk : PointerKind) (im : InteriorMut) (rk : RetagKind)
    (cid : CallId) (hne : tg ≠ tg')
    (h : createChild cids tgp tg' pk im rk cid tr = some tr') :
    treeCountTg tg tr = treeCountTg tg tr' := by
  induction tr generalizing tr' with
  | empty =>
    obtain ⟨_, _, rfl⟩ := create_child_isSome _ _ _ _ _ _ _ _ _ h
    rfl
  | branch data s c ihs ihc =>
    obtain ⟨it, hi, rfl⟩ := create_child_isSome _ _ _ _ _ _ _ _ _ h
    simp only [createChild, hi, Option.bind_some] at ihs ihc
    have hs := ihs _ rfl
    have hc := ihc _ rfl
    rw [insertChildAt]
    split
    · have ht : it.itag = tg' := new_item_has_tag _ _ _ _ _ _ hi
      have hn : ¬IsTag tg it := fun he => hne ((Eq.symm he).trans ht)
      simp only [treeCountTg_branch, hs, hc, treeCountTg_empty]
      simp [hasTag, hn]
    · rw [treeCountTg_branch, treeCountTg_branch, hs, hc]

@[rocq_alias simuliris.tree_borrows.bor_lemmas.tree_determined_unify]
theorem tree_determined_unify {tg : Tag} {tr : Tree Item} {it it' : Item} (he : TreeContains tg tr)
    (hd : TreeItemDetermined tg it tr) (hd' : TreeItemDetermined tg it' tr) : it = it' := by
  unfold TreeItemDetermined at hd hd'
  rw [everyNode_eqv_universal] at hd hd'
  obtain ⟨it₀, h, ht⟩ := (existsNode_eqv_existential (IsTag tg) tr).mp he
  exact (hd it₀ h ht).symm.trans (hd' it₀ h ht)

@[rocq_alias simuliris.tree_borrows.bor_lemmas.tree_apply_access_only_cares_about_rel]
theorem tree_apply_access_only_cares_about_rel {tr : Tree Item}
    {fn : CallIdSet → RelPos → Int × Nat → Item → Option Item} {cids : CallIdSet}
    {accessTag : Tag} {r : Range'} {rel1 rel2 : Tag → Tag → RelPos}
    (ha : ∀ tg tg', rel1 tg tg' = rel2 tg tg') :
    joinNodes (mapNodes (fun it => fn cids (rel1 accessTag it.itag) r it) tr) =
    joinNodes (mapNodes (fun it => fn cids (rel2 accessTag it.itag) r it) tr) := by
  induction tr with
  | empty => rfl
  | branch data s c ihs ihc =>
    rw [mapNodes_branch, mapNodes_branch, joinNodes, joinNodes, ihs, ihc, ha]

@[rocq_alias simuliris.tree_borrows.bor_lemmas.same_parent_childs_agree]
theorem same_parent_childs_agree {tr1 tr2 : Tree Item}
    (hs : ∀ tg tg', ParentChildIn tg tg' tr1 ↔ ParentChildIn tg tg' tr2)
    (hi : ∀ tg tg', ImmediateParentChildIn tg tg' tr1 ↔ ImmediateParentChildIn tg tg' tr2)
    (tg tg' : Tag) : relDec tr1 tg tg' = relDec tr2 tg tg' := by
  unfold relDec
  by_cases hp : ParentChildIn tg' tg tr1 <;> by_cases hc : ParentChildIn tg tg' tr1 <;>
    simp only [← hs, ← hi, hp, hc, ite_true, ite_false]

@[rocq_alias simuliris.tree_borrows.bor_lemmas.cousins_different]
theorem cousins_different {tr : Tree Item} (tg1 tg2 : Tag)
    (h : relDec tr tg1 tg2 = .foreign .cousin) : tg1 ≠ tg2 := by
  unfold relDec at h
  split at h
  · contradiction
  · rename_i hn
    exact fun he => hn (.inl he.symm)

@[rocq_alias simuliris.tree_borrows.bor_lemmas.exists_subtree_increasing]
theorem existsSubtree_increasing {X : Type _} {tr : Tree X} {P Q : TBranch X → Prop}
    (hi : ∀ br, P br → Q br) (he : ExistsSubtree P tr) : ExistsSubtree Q tr := by
  induction tr with
  | empty => exact False.elim he
  | branch x s c ihs ihc =>
    rw [ExistsSubtree_branch] at he ⊢
    exact he.imp (hi _) (Or.imp ihs ihc)

@[rocq_alias simuliris.tree_borrows.bor_lemmas.find_unique_subtree]
theorem find_unique_subtree {tr : Tree Item} {tg : Tag} (hu : TreeUnique tg tr) :
    ∃ br, ExistsSubtree (Eq br) tr ∧ IsTag tg (root br) := by
  induction tr with
  | empty => contradiction
  | branch data s c ihs ihc =>
    rw [TreeUnique, treeCountTg_branch] at hu
    rcases unique_somewhere_3way hu with ⟨h, _⟩ | ⟨_, hs, _⟩ | ⟨_, _, hc⟩
    · refine ⟨((data, s), c), (ExistsSubtree_branch ..).mpr (.inl rfl), ?_⟩
      by_cases ht : IsTag tg data
      · exact ht
      · simp [hasTag, ht] at h
    · obtain ⟨br, h, ht⟩ := ihs hs
      exact ⟨br, (ExistsSubtree_branch ..).mpr (.inr (.inl h)), ht⟩
    · obtain ⟨br, h, ht⟩ := ihc hc
      exact ⟨br, (ExistsSubtree_branch ..).mpr (.inr (.inr h)), ht⟩

private theorem contains_of_tagged_subtree {tr : Tree Item} {tg : Tag} {br : TBranch Item}
    (hs : ExistsSubtree (Eq br) tr) (ht : IsTag tg (root br)) : TreeContains tg tr := by
  apply (existsNode_iff_exists_root (IsTag tg) tr).mpr
  exact existsSubtree_increasing (P := Eq br) (fun _ he => he ▸ ht) hs

@[rocq_alias simuliris.tree_borrows.bor_lemmas.unique_only_one_subtree]
theorem unique_only_one_subtree {tr : Tree Item} {tg : Tag} {br1 br2 : TBranch Item}
    (hu : TreeUnique tg tr) (h1 : ExistsSubtree (Eq br1) tr) (h2 : ExistsSubtree (Eq br2) tr)
    (ht1 : IsTag tg (root br1)) (ht2 : IsTag tg (root br2)) : br1 = br2 := by
  have positive {tr : Tree Item} {br : TBranch Item} (hs : ExistsSubtree (Eq br) tr)
      (ht : IsTag tg (root br)) : treeCountTg tg tr ≥ 1 :=
    count_gt0_exists.mpr (contains_of_tagged_subtree hs ht)
  induction tr with
  | empty => exact False.elim h1
  | branch data s c ihs ihc =>
    rw [TreeUnique, treeCountTg_branch] at hu
    rw [ExistsSubtree_branch] at h1 h2
    have here (ht : IsTag tg data) : (if hasTag tg data then 1 else 0 : Nat) = 1 :=
      ite_eq_left (decide_eq_true ht)
    rcases h1 with rfl | hs | hc <;> rcases h2 with he | hs' | hc'
    · exact he.symm
    · have := here ht1
      have := positive hs' ht2
      omega
    · have := here ht1
      have := positive hc' ht2
      omega
    · subst br2
      have := here ht2
      have := positive hs ht1
      omega
    · have := positive hs ht1
      exact ihs (show treeCountTg tg s = 1 by omega) hs hs'
    · have := positive hs ht1
      have := positive hc' ht2
      omega
    · subst br2
      have := here ht2
      have := positive hc ht1
      omega
    · have := positive hc ht1
      have := positive hs' ht2
      omega
    · have := positive hc ht1
      exact ihc (show treeCountTg tg c = 1 by omega) hc hc'

@[rocq_alias simuliris.tree_borrows.bor_lemmas.unique_exists_iff_unique]
theorem unique_exists_iff_unique {tr : Tree Item} {prop : TBranch Item → Prop} (tg : Tag)
    (hu : TreeUnique tg tr) : ExistsSubtree (fun br => IsTag tg (root br) ∧ prop br) tr ↔
      EverySubtree (fun br => IsTag tg (root br) → prop br) tr := by
  constructor
  · intro he
    rw [everySubtree_eqv_universal]
    rw [existsSubtree_eqv_existential] at he
    rintro br hs ht
    obtain ⟨br', hs', ht', hp⟩ := he
    rw [unique_only_one_subtree hu hs hs' ht ht']
    exact hp
  · intro ha
    rw [everySubtree_eqv_universal] at ha
    rw [existsSubtree_eqv_existential]
    obtain ⟨br, hs, ht⟩ := find_unique_subtree hu
    exact ⟨br, hs, ht, ha br hs ht⟩

@[rocq_alias simuliris.tree_borrows.bor_lemmas.unique_found_branch_1]
theorem unique_found_branch_1 {data : Item} {tr1 tr2 : Tree Item} (tg : Tag)
    (hu : TreeUnique tg (.branch data tr1 tr2)) (hu' : TreeUnique tg tr1) :
    ¬TreeContains tg tr2 ∧ ¬IsTag tg data := by
  rw [TreeUnique, treeCountTg_branch] at hu
  unfold TreeUnique at hu'
  rcases unique_somewhere_3way hu with ⟨_, hs, hc⟩ | ⟨h, hs, hc⟩ | ⟨h, hs, hc⟩
  · omega
  · refine ⟨(count_0_not_exists ..).mp hc, fun ht => ?_⟩
    rw [ite_eq_left (show hasTag tg data = true from decide_eq_true ht)] at h
    contradiction
  · omega

@[rocq_alias simuliris.tree_borrows.bor_lemmas.unique_found_branch_2]
theorem unique_found_branch_2 {data : Item} {tr1 tr2 : Tree Item} (tg : Tag)
    (hu : TreeUnique tg (.branch data tr1 tr2)) (hu' : TreeUnique tg tr2) :
    ¬TreeContains tg tr1 ∧ ¬IsTag tg data := by
  rw [TreeUnique, treeCountTg_branch] at hu
  unfold TreeUnique at hu'
  rcases unique_somewhere_3way hu with ⟨_, hs, hc⟩ | ⟨h, hs, hc⟩ | ⟨h, hs, hc⟩
  · omega
  · omega
  · refine ⟨(count_0_not_exists ..).mp hs, fun ht => ?_⟩
    rw [ite_eq_left (show hasTag tg data = true from decide_eq_true ht)] at h
    contradiction

@[rocq_alias simuliris.tree_borrows.bor_lemmas.unique_strict_parent_child_focus_1]
theorem unique_strict_parent_child_focus_1 {data : Item} {tr1 tr2 : Tree Item} (tg1 tg2 : Tag)
    (h1 : TreeUnique tg1 (.branch data tr1 tr2)) (_h2 : TreeUnique tg2 (.branch data tr1 tr2))
    (h1' : TreeUnique tg1 tr1) (_h2' : TreeUnique tg2 tr1) :
    StrictParentChildIn tg1 tg2 tr1 ↔
      StrictParentChildIn tg1 tg2 (.branch data tr1 tr2) := by
  rw [StrictParentChildIn_branch]
  constructor
  · intro h
    obtain ⟨ha, hn⟩ := unique_found_branch_1 tg1 h1 h1'
    refine ⟨fun he => (hn he).elim, h, ?_⟩
    unfold StrictParentChildIn
    rw [everySubtree_eqv_universal]
    intro br hs ht
    exact (ha (contains_of_tagged_subtree hs ht)).elim
  · exact fun h => h.2.1

@[rocq_alias simuliris.tree_borrows.bor_lemmas.unique_immediate_parent_child_focus_1]
theorem unique_immediate_parent_child_focus_1 {data : Item} {tr1 tr2 : Tree Item} (tg1 tg2 : Tag)
    (h1 : TreeUnique tg1 (.branch data tr1 tr2)) (_h2 : TreeUnique tg2 (.branch data tr1 tr2))
    (h1' : TreeUnique tg1 tr1) (_h2' : TreeUnique tg2 tr1) :
    ImmediateParentChildIn tg1 tg2 tr1 ↔
      ImmediateParentChildIn tg1 tg2 (.branch data tr1 tr2) := by
  rw [ImmediateParentChildIn_branch]
  constructor
  · intro h
    obtain ⟨ha, hn⟩ := unique_found_branch_1 tg1 h1 h1'
    refine ⟨fun he => (hn he).elim, h, ?_⟩
    unfold ImmediateParentChildIn
    rw [everySubtree_eqv_universal]
    intro br hs ht
    exact (ha (contains_of_tagged_subtree hs ht)).elim
  · exact fun h => h.2.1

@[rocq_alias simuliris.tree_borrows.bor_lemmas.unique_strict_parent_child_focus_2]
theorem unique_strict_parent_child_focus_2 {data : Item} {tr1 tr2 : Tree Item} (tg1 tg2 : Tag)
    (h1 : TreeUnique tg1 (.branch data tr1 tr2)) (_h2 : TreeUnique tg2 (.branch data tr1 tr2))
    (h1' : TreeUnique tg1 tr2) (_h2' : TreeUnique tg2 tr2) :
    StrictParentChildIn tg1 tg2 tr2 ↔
      StrictParentChildIn tg1 tg2 (.branch data tr1 tr2) := by
  rw [StrictParentChildIn_branch]
  constructor
  · intro h
    obtain ⟨ha, hn⟩ := unique_found_branch_2 tg1 h1 h1'
    refine ⟨fun he => (hn he).elim, ?_, h⟩
    unfold StrictParentChildIn
    rw [everySubtree_eqv_universal]
    intro br hs ht
    exact (ha (contains_of_tagged_subtree hs ht)).elim
  · exact fun h => h.2.2

@[rocq_alias simuliris.tree_borrows.bor_lemmas.unique_immediate_parent_child_focus_2]
theorem unique_immediate_parent_child_focus_2 {data : Item} {tr1 tr2 : Tree Item} (tg1 tg2 : Tag)
    (h1 : TreeUnique tg1 (.branch data tr1 tr2)) (_h2 : TreeUnique tg2 (.branch data tr1 tr2))
    (h1' : TreeUnique tg1 tr2) (_h2' : TreeUnique tg2 tr2) :
    ImmediateParentChildIn tg1 tg2 tr2 ↔
      ImmediateParentChildIn tg1 tg2 (.branch data tr1 tr2) := by
  rw [ImmediateParentChildIn_branch]
  constructor
  · intro h
    obtain ⟨ha, hn⟩ := unique_found_branch_2 tg1 h1 h1'
    refine ⟨fun he => (hn he).elim, ?_, h⟩
    unfold ImmediateParentChildIn
    rw [everySubtree_eqv_universal]
    intro br hs ht
    exact (ha (contains_of_tagged_subtree hs ht)).elim
  · exact fun h => h.2.2

@[rocq_alias simuliris.tree_borrows.bor_lemmas.unique_parent_child_focus_1]
theorem unique_parent_child_focus_1 {data : Item} {tr1 tr2 : Tree Item} (tg1 tg2 : Tag)
    (h1 : TreeUnique tg1 (.branch data tr1 tr2)) (h2 : TreeUnique tg2 (.branch data tr1 tr2))
    (h1' : TreeUnique tg1 tr1) (h2' : TreeUnique tg2 tr1) :
    ParentChildIn tg1 tg2 tr1 ↔
      ParentChildIn tg1 tg2 (.branch data tr1 tr2) := by
  unfold ParentChildIn
  rw [unique_strict_parent_child_focus_1 tg1 tg2 h1 h2 h1' h2']

@[rocq_alias simuliris.tree_borrows.bor_lemmas.unique_parent_child_focus_2]
theorem unique_parent_child_focus_2 {data : Item} {tr1 tr2 : Tree Item} (tg1 tg2 : Tag)
    (h1 : TreeUnique tg1 (.branch data tr1 tr2)) (h2 : TreeUnique tg2 (.branch data tr1 tr2))
    (h1' : TreeUnique tg1 tr2) (h2' : TreeUnique tg2 tr2) :
    ParentChildIn tg1 tg2 tr2 ↔
      ParentChildIn tg1 tg2 (.branch data tr1 tr2) := by
  unfold ParentChildIn
  rw [unique_strict_parent_child_focus_2 tg1 tg2 h1 h2 h1' h2']

@[rocq_alias simuliris.tree_borrows.bor_lemmas.cousins_in_branch_1]
theorem cousins_in_branch_1 {data : Item} {tr1 tr2 : Tree Item} (tg1 tg2 : Tag)
    (h1 : TreeUnique tg1 (.branch data tr1 tr2)) (h2 : TreeUnique tg2 (.branch data tr1 tr2))
    (h1' : TreeUnique tg1 tr1) (h2' : TreeUnique tg2 tr1) :
    relDec (.branch data tr1 tr2) tg1 tg2 = .foreign .cousin ↔ relDec tr1 tg1 tg2 = .foreign .cousin := by
  unfold relDec
  simp only [← unique_parent_child_focus_1 tg1 tg2 h1 h2 h1' h2',
    ← unique_parent_child_focus_1 tg2 tg1 h2 h1 h2' h1',
    ← unique_immediate_parent_child_focus_1 tg1 tg2 h1 h2 h1' h2',
    ← unique_immediate_parent_child_focus_1 tg2 tg1 h2 h1 h2' h1']

@[rocq_alias simuliris.tree_borrows.bor_lemmas.cousins_in_branch_2]
theorem cousins_in_branch_2 {data : Item} {tr1 tr2 : Tree Item} (tg1 tg2 : Tag)
    (h1 : TreeUnique tg1 (.branch data tr1 tr2)) (h2 : TreeUnique tg2 (.branch data tr1 tr2))
    (h1' : TreeUnique tg1 tr2) (h2' : TreeUnique tg2 tr2) :
    relDec (.branch data tr1 tr2) tg1 tg2 = .foreign .cousin ↔ relDec tr2 tg1 tg2 = .foreign .cousin := by
  unfold relDec
  simp only [← unique_parent_child_focus_2 tg1 tg2 h1 h2 h1' h2',
    ← unique_parent_child_focus_2 tg2 tg1 h2 h1 h2' h1',
    ← unique_immediate_parent_child_focus_2 tg1 tg2 h1 h2 h1' h2',
    ← unique_immediate_parent_child_focus_2 tg2 tg1 h2 h1 h2' h1']

@[rocq_alias simuliris.tree_borrows.bor_lemmas.cousins_find_common_ancestor]
theorem cousins_find_common_ancestor {tr : Tree Item} (tg1 tg2 : Tag)
    (h1 : TreeUnique tg1 tr) (h2 : TreeUnique tg2 tr) (hr : relDec tr tg1 tg2 = .foreign .cousin) :
    ExistsSubtree (fun br =>
      (TreeContains tg1 br.1.2 ∧ TreeContains tg2 br.2) ∨
      (TreeContains tg2 br.1.2 ∧ TreeContains tg1 br.2) ∨
      (IsTag tg1 br.1.1 ∧ TreeContains tg2 br.1.2) ∨
      (IsTag tg2 br.1.1 ∧ TreeContains tg1 br.1.2)) tr := by
  have hu1 : EverySubtree (fun br => IsTag tg1 (root br) → ¬TreeContains tg2 br.2) tr := by
    unfold relDec at hr
    split at hr
    · cases hr
    split at hr
    · cases hr
    rename_i hn
    rw [everySubtree_eqv_universal]
    intro br hs ht he
    apply hn
    right
    unfold StrictParentChildIn
    rw [← unique_exists_iff_unique tg1 h1, existsSubtree_eqv_existential]
    exact ⟨br, hs, ht, he⟩
  have hu2 : EverySubtree (fun br => IsTag tg2 (root br) → ¬TreeContains tg1 br.2) tr := by
    unfold relDec at hr
    split at hr
    · contradiction
    rename_i hn
    rw [everySubtree_eqv_universal]
    intro br hs ht he
    apply hn
    right
    unfold StrictParentChildIn
    rw [← unique_exists_iff_unique tg2 h2, existsSubtree_eqv_existential]
    exact ⟨br, hs, ht, he⟩
  induction tr with
  | empty => contradiction
  | branch data s c ihs ihc =>
    rw [EverySubtree_branch] at hu1 hu2
    rw [ExistsSubtree_branch]
    have other (tg : Tag) (hu : TreeUnique tg (.branch data s c)) (hn : ¬IsTag tg data) :
        (TreeUnique tg s ∧ treeCountTg tg c = 0) ∨ (TreeUnique tg c ∧ treeCountTg tg s = 0) := by
      rw [TreeUnique, treeCountTg_branch] at hu
      simp only [hasTag, hn, decide_false, Bool.false_eq_true, ite_false, Nat.zero_add] at hu
      exact unique_somewhere hu
    by_cases ht1 : IsTag tg1 data <;> by_cases ht2 : IsTag tg2 data
    · exact (cousins_different _ _ hr ((Eq.symm ht1).trans ht2)).elim
    · rcases other tg2 h2 ht2 with ⟨hs, _⟩ | ⟨hc, _⟩
      · exact .inl (.inr (.inr (.inl ⟨ht1, unique_exists hs⟩)))
      · exact (hu1.1 ht1 (unique_exists hc)).elim
    · rcases other tg1 h1 ht1 with ⟨hs, _⟩ | ⟨hc, _⟩
      · exact .inl (.inr (.inr (.inr ⟨ht2, unique_exists hs⟩)))
      · exact (hu2.1 ht2 (unique_exists hc)).elim
    · rcases other tg1 h1 ht1 with ⟨hs, _⟩ | ⟨hc, _⟩ <;>
        rcases other tg2 h2 ht2 with ⟨hs', _⟩ | ⟨hc', _⟩
      · exact .inr (.inl (ihs hs hs' ((cousins_in_branch_1 _ _ h1 h2 hs hs').mp hr)
          hu1.2.1 hu2.2.1))
      · exact .inl (.inl ⟨unique_exists hs, unique_exists hc'⟩)
      · exact .inl (.inr (.inl ⟨unique_exists hs', unique_exists hc⟩))
      · exact .inr (.inr (ihc hc hc' ((cousins_in_branch_2 _ _ h1 h2 hc hc').mp hr)
          hu1.2.2 hu2.2.2))

@[rocq_alias simuliris.tree_borrows.bor_lemmas.subtree_count_lower_bound]
theorem subtree_count_lower_bound (tr : Tree Item) (tg : Tag) :
    EverySubtree (fun br => treeCountTg tg tr ≥ treeCountTg tg br.1.2 + treeCountTg tg br.2) tr := by
  induction tr with
  | empty => exact True.intro
  | branch data s c ihs ihc =>
    rw [EverySubtree_branch, treeCountTg_branch]
    refine ⟨?_, ?_, ?_⟩
    · dsimp; omega
    · rw [everySubtree_eqv_universal] at ihs ⊢
      intro br h
      have := ihs br h
      omega
    · rw [everySubtree_eqv_universal] at ihc ⊢
      intro br h
      have := ihc br h
      omega

@[rocq_alias simuliris.tree_borrows.bor_lemmas.contains_child]
theorem contains_child {tr : Tree Item} {tg tg' : Tag} (hr : ParentChildIn tg tg' tr)
    (he : TreeContains tg tr) : TreeContains tg' tr := by
  rcases hr with rfl | hs
  · exact he
  induction tr with
  | empty => exact False.elim he
  | branch data s c ihs ihc =>
    rw [StrictParentChildIn_branch] at hs
    rw [TreeContains_branch] at he ⊢
    rcases he with he | he | he
    · exact .inr (.inr (hs.1 he))
    · exact .inr (.inl (ihs he hs.2.1))
    · exact .inr (.inr (ihc he hs.2.2))

@[rocq_alias simuliris.tree_borrows.bor_lemmas.strict_child_in_subtree]
theorem strict_child_in_subtree {tg tg' : Tag} {tr : Tree Item} {data : Item} {tr1 tr2 : Tree Item}
    (hc : StrictParentChildIn tg tg' tr) (hs : ExistsSubtree (Eq ((data, tr1), tr2)) tr) :
    StrictParentChildIn tg tg' tr1 ∧ StrictParentChildIn tg tg' tr2 := by
  unfold StrictParentChildIn at *
  simp only [everySubtree_eqv_universal] at hc ⊢
  constructor <;> intro br h ht <;> apply hc br _ ht <;>
    apply existsSubtree_transitive _ _ _ _ hs <;> rw [ofBranch, ExistsSubtree_branch]
  · exact .inr (.inl h)
  · exact .inr (.inr h)

@[rocq_alias simuliris.tree_borrows.bor_lemmas.cousins_have_disjoint_strict_children]
theorem cousins_have_disjoint_strict_children {tr : Tree Item} {tg : Tag} (tg1 tg2 : Tag)
    (hu : TreeUnique tg tr) (h1 : TreeUnique tg1 tr) (h2 : TreeUnique tg2 tr)
    (hr : relDec tr tg1 tg2 = .foreign .cousin)
    (hs1 : StrictParentChildIn tg1 tg tr) (hs2 : StrictParentChildIn tg2 tg tr) : False := by
  have ha := cousins_find_common_ancestor tg1 tg2 h1 h2 hr
  rw [existsSubtree_eqv_existential] at ha
  obtain ⟨⟨⟨data, s⟩, c⟩, he, hsep⟩ := ha
  have hb := subtree_count_lower_bound tr tg
  rw [everySubtree_eqv_universal] at hb
  specialize hb ((data, s), c) he
  dsimp only at hb hsep
  have hcs : treeCountTg tg s ≥ 1 := by
    apply count_gt0_exists.mpr
    rcases hsep with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩ | ⟨_, h⟩
    · exact contains_child (.inr (strict_child_in_subtree hs1 he).1) h
    · exact contains_child (.inr (strict_child_in_subtree hs2 he).1) h
    · exact contains_child (.inr (strict_child_in_subtree hs2 he).1) h
    · exact contains_child (.inr (strict_child_in_subtree hs1 he).1) h
  have hcc : treeCountTg tg c ≥ 1 := by
    apply count_gt0_exists.mpr
    rcases hsep with ⟨_, h⟩ | ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩
    · exact contains_child (.inr (strict_child_in_subtree hs2 he).2) h
    · exact contains_child (.inr (strict_child_in_subtree hs1 he).2) h
    · rw [StrictParentChildIn, everySubtree_eqv_universal] at hs1
      exact hs1 _ he h
    · rw [StrictParentChildIn, everySubtree_eqv_universal] at hs2
      exact hs2 _ he h
  have twice : treeCountTg tg tr ≥ 2 := by omega
  rw [show treeCountTg tg tr = 1 from hu] at twice
  omega

@[rocq_alias simuliris.tree_borrows.bor_lemmas.StrictParentChild_ParentChild]
theorem StrictParentChild_ParentChild {tr : Tree Item} {tg1 tg2 tg3 : Tag}
    (h : StrictParentChildIn tg1 tg2 tr) (h' : ParentChildIn tg2 tg3 tr) :
    StrictParentChildIn tg1 tg3 tr := by
  rcases h' with rfl | h'
  · exact h
  · exact StrictParentChild_transitive _ _ _ _ h h'

@[rocq_alias simuliris.tree_borrows.bor_lemmas.ParentChild_StrictParentChild]
theorem ParentChild_StrictParentChild {tr : Tree Item} {tg1 tg2 tg3 : Tag}
    (h : ParentChildIn tg1 tg2 tr) (h' : StrictParentChildIn tg2 tg3 tr) :
    StrictParentChildIn tg1 tg3 tr := by
  rcases h with rfl | h
  · exact h'
  · exact StrictParentChild_transitive _ _ _ _ h h'

@[rocq_alias simuliris.tree_borrows.bor_lemmas.cousins_have_disjoint_children]
theorem cousins_have_disjoint_children {tr : Tree Item} {tg : Tag} (tg1 tg2 : Tag)
    (hu : TreeUnique tg tr) (h1 : TreeUnique tg1 tr) (h2 : TreeUnique tg2 tr)
    (hr : relDec tr tg1 tg2 = .foreign .cousin) (hp1 : ParentChildIn tg1 tg tr)
    (hp2 : ParentChildIn tg2 tg tr) : False := by
  have hne := cousins_different _ _ hr
  rcases hp1 with he1 | hs1 <;> rcases hp2 with he2 | hs2
  · exact hne (he1.trans he2.symm)
  · subst tg
    unfold relDec at hr
    rw [ite_eq_left (show ParentChildIn tg2 tg1 tr from .inr hs2)] at hr
    cases hr
  · subst tg
    unfold relDec at hr
    split at hr
    · cases hr
    rw [ite_eq_left (show ParentChildIn tg1 tg2 tr from .inr hs1)] at hr
    cases hr
  · exact cousins_have_disjoint_strict_children _ _ hu h1 h2 hr hs1 hs2

@[rocq_alias simuliris.tree_borrows.bor_lemmas.immediate_parent_child_not_equal]
theorem immediate_parent_child_not_equal (tr : Tree Item) (tg1 tg2 : Tag)
    (hu : TreeUnique tg1 tr) (_hu' : TreeUnique tg2 tr) (hp : ImmediateParentChildIn tg1 tg2 tr) :
    tg1 ≠ tg2 := by
  rintro rfl
  clear _hu'
  induction tr with
  | empty => contradiction
  | branch data s c ihs ihc =>
    rw [TreeUnique, treeCountTg_branch] at hu
    rw [ImmediateParentChildIn_branch] at hp
    rcases unique_somewhere_3way hu with ⟨h, _, hc⟩ | ⟨_, hs, _⟩ | ⟨_, _, hc⟩
    · by_cases ht : IsTag tg1 data
      · exact (count_0_not_exists ..).mp hc (existsSibling_existsNode _ _ (hp.1 ht))
      · simp [hasTag, ht] at h
    · exact ihs hs hp.2.1
    · exact ihc hc hp.2.2

@[rocq_alias simuliris.tree_borrows.bor_lemmas.tree_count_tg_skip_siblings]
def treeCountTgSkipSiblings (tg : Tag) : Tree Item → Nat
  | .empty => 0
  | .branch _ sl sr => treeCountTgSkipSiblings tg sl + treeCountTg tg sr

@[rocq_alias simuliris.tree_borrows.bor_lemmas.tree_count_tg_only_siblings]
def treeCountTgOnlySiblings (tg : Tag) : Tree Item → Nat
  | .empty => 0
  | .branch it sl _ => (if it.itag = tg then 1 else 0) + treeCountTgOnlySiblings tg sl

@[rocq_alias simuliris.tree_borrows.bor_lemmas.tree_count_tg_decompose]
theorem tree_count_tg_decompose (tg : Tag) (tr : Tree Item) :
    treeCountTg tg tr = treeCountTgOnlySiblings tg tr + treeCountTgSkipSiblings tg tr := by
  induction tr with
  | empty => rfl
  | branch it s c ihs ihc =>
    rw [treeCountTg_branch, treeCountTgOnlySiblings, treeCountTgSkipSiblings, ihs, ihc]
    simp only [hasTag, IsTag, decide_eq_true_eq]
    omega

@[rocq_alias simuliris.tree_borrows.bor_lemmas.exists_sibling_count]
theorem exists_sibling_count (tg : Tag) (tr : Tree Item) (h : ExistsSibling (fun it => it.itag = tg) tr) :
    treeCountTgOnlySiblings tg tr ≥ 1 := by
  induction tr with
  | empty => exact False.elim h
  | branch it s c ihs _ =>
    rw [treeCountTgOnlySiblings]
    rcases (ExistsSibling_branch ..).mp h with he | hs
    · rw [ite_eq_left he]; omega
    · have := ihs hs
      omega

@[rocq_alias simuliris.tree_borrows.bor_lemmas.exists_sibling_child_count]
theorem exists_sibling_child_count (tg1 tg2 : Tag) (tr : Tree Item)
    (h : ExistsSibling (fun it => it.itag = tg1) tr) (hr : StrictParentChildIn tg1 tg2 tr) :
    treeCountTgSkipSiblings tg2 tr ≥ 1 := by
  induction tr with
  | empty => exact False.elim h
  | branch it s c ihs _ =>
    rw [treeCountTgSkipSiblings]
    rw [StrictParentChildIn_branch] at hr
    rcases (ExistsSibling_branch ..).mp h with he | hs
    · have := count_gt0_exists.mpr (hr.1 he)
      omega
    · have := ihs hs hr.2.1
      omega

@[rocq_alias simuliris.tree_borrows.bor_lemmas.immediate_not_transitive_strong]
theorem immediate_not_transitive_strong (tr1 : Tree Item) (tg1 tg2 tg3 : Tag)
    (hu1 : TreeUnique tg1 tr1) (hu3 : TreeUnique tg3 tr1) (hi1 : ImmediateParentChildIn tg1 tg2 tr1)
    (hs2 : StrictParentChildIn tg2 tg3 tr1) (hi3 : ImmediateParentChildIn tg1 tg3 tr1) : False := by
  have hne := immediate_parent_child_not_equal tr1 tg1 tg3 hu1 hu3 hi3
  induction tr1 with
  | empty => contradiction
  | branch data s c ihs ihc =>
    rw [TreeUnique, treeCountTg_branch] at hu1 hu3
    rw [ImmediateParentChildIn_branch] at hi1 hi3
    rw [StrictParentChildIn_branch] at hs2
    rcases unique_somewhere_3way hu1 with ⟨h, _, _⟩ | ⟨_, hs, _⟩ | ⟨_, _, hc⟩
    · by_cases ht : IsTag tg1 data
      · have twice : treeCountTg tg3 c ≥ 2 := by
          rw [tree_count_tg_decompose]
          have h₁ := exists_sibling_child_count tg2 tg3 c (hi1.1 ht) hs2.2.2
          have h₂ := exists_sibling_count tg3 c (hi3.1 ht)
          omega
        omega
      · simp [hasTag, ht] at h
    · apply ihs hs _ hi1.2.1 hs2.2.1 hi3.2.1
      have hp : treeCountTg tg3 s ≥ 1 :=
        count_gt0_exists.mpr (contains_child (.inr (Immediate_is_StrictParentChild _ _ _ hi3.2.1))
          (count_gt0_exists.mp (show treeCountTg tg1 s ≥ 1 by omega)))
      unfold TreeUnique
      rcases unique_somewhere_3way hu3 with ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> omega
    · apply ihc hc _ hi1.2.2 hs2.2.2 hi3.2.2
      have hp : treeCountTg tg3 c ≥ 1 :=
        count_gt0_exists.mpr (contains_child (.inr (Immediate_is_StrictParentChild _ _ _ hi3.2.2))
          (count_gt0_exists.mp (show treeCountTg tg1 c ≥ 1 by omega)))
      unfold TreeUnique
      rcases unique_somewhere_3way hu3 with ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> omega

@[rocq_alias simuliris.tree_borrows.bor_lemmas.immediate_not_transitive]
theorem immediate_not_transitive (tr1 : Tree Item) (tg1 tg2 tg3 : Tag)
    (hu1 : TreeUnique tg1 tr1) (hu3 : TreeUnique tg3 tr1) (hi1 : ImmediateParentChildIn tg1 tg2 tr1)
    (hi2 : ImmediateParentChildIn tg2 tg3 tr1) (hi3 : ImmediateParentChildIn tg1 tg3 tr1) : False :=
  immediate_not_transitive_strong _ _ _ _ hu1 hu3 hi1 (Immediate_is_StrictParentChild _ _ _ hi2) hi3

@[rocq_alias simuliris.tree_borrows.bor_lemmas.tree_all_unique_structural_l]
theorem tree_all_unique_structural_l (it : Item) (tr1 tr2 : Tree Item)
    (ha : ∀ tg, TreeContains tg (.branch it tr1 tr2) → TreeUnique tg (.branch it tr1 tr2))
    (tg : Tag) (he : TreeContains tg tr1) : TreeUnique tg tr1 := by
  have hu := ha tg (by rw [TreeContains_branch]; exact .inr (.inl he))
  rw [TreeUnique, treeCountTg_branch] at hu
  unfold TreeUnique
  have := count_gt0_exists.mpr he
  omega

@[rocq_alias simuliris.tree_borrows.bor_lemmas.tree_all_unique_structural_r]
theorem tree_all_unique_structural_r (it : Item) (tr1 tr2 : Tree Item)
    (ha : ∀ tg, TreeContains tg (.branch it tr1 tr2) → TreeUnique tg (.branch it tr1 tr2))
    (tg : Tag) (he : TreeContains tg tr2) : TreeUnique tg tr2 := by
  have hu := ha tg (by rw [TreeContains_branch]; exact .inr (.inr he))
  rw [TreeUnique, treeCountTg_branch] at hu
  unfold TreeUnique
  have := count_gt0_exists.mpr he
  omega

@[rocq_alias simuliris.tree_borrows.bor_lemmas.exists_node_is_root_child]
theorem exists_node_is_root_child (it : Item) (tr1 tr2 : Tree Item) (tg2 : Tag) :
    let tr := Tree.branch it tr1 tr2
    (∀ tg, TreeContains tg tr → TreeUnique tg tr) →
    ExistsNode (fun it => it.itag = tg2) tr2 → ParentChildIn it.itag tg2 tr := by
  intro tr hu he
  right
  unfold StrictParentChildIn
  rw [← unique_exists_iff_unique it.itag (hu it.itag (by dsimp [tr]; rw [TreeContains_branch]; exact .inl rfl))]
  exact (ExistsSubtree_branch ..).mpr (.inl ⟨rfl, he⟩)

@[rocq_alias simuliris.tree_borrows.bor_lemmas.exists_node_exists_sibling_parent_child]
theorem exists_node_exists_sibling_parent_child (tr : Tree Item) (tg2 : Tag)
    (ha : ∀ tg, TreeContains tg tr → TreeUnique tg tr)
    (he : ExistsNode (fun it => it.itag = tg2) tr) :
    ∃ tsw, ExistsSibling (fun it => it.itag = tsw) tr ∧ ParentChildIn tsw tg2 tr := by
  induction tr with
  | empty => exact False.elim he
  | branch it s c ihs _ =>
    rw [ExistsNode_branch] at he
    rcases he with ht | hl | hr
    · exact ⟨tg2, (ExistsSibling_branch ..).mpr (.inl ht), .inl rfl⟩
    · have hu := tree_all_unique_structural_l _ _ _ ha
      obtain ⟨tsw, hsib, hp⟩ := ihs hu hl
      refine ⟨tsw, (ExistsSibling_branch ..).mpr (.inr hsib), ?_⟩
      have hts := existsSibling_existsNode _ _ hsib
      apply (unique_parent_child_focus_1 tsw tg2 (ha _ ?_) (ha _ ?_) (hu _ hts) (hu _ hl)).mp hp
      · rw [TreeContains_branch]; exact .inr (.inl hts)
      · rw [TreeContains_branch]; exact .inr (.inl hl)
    · exact ⟨it.itag, (ExistsSibling_branch ..).mpr (.inl rfl), exists_node_is_root_child _ _ _ _ ha hr⟩

@[rocq_alias simuliris.tree_borrows.bor_lemmas.immediate_sandwich]
theorem immediate_sandwich (tr : Tree Item) (tg1 tg2 : Tag)
    (ha : ∀ tg, TreeContains tg tr → TreeUnique tg tr) (hu : TreeUnique tg1 tr)
    (hp : StrictParentChildIn tg1 tg2 tr) :
    ∃ tsw, ImmediateParentChildIn tg1 tsw tr ∧ ParentChildIn tsw tg2 tr := by
  have vacuous (tr : Tree Item) (tsw : Tag) (hz : treeCountTg tg1 tr = 0) :
      ImmediateParentChildIn tg1 tsw tr := by
    rw [ImmediateParentChildIn, everySubtree_eqv_universal]
    intro br hb ht
    exact ((count_0_not_exists ..).mp hz (contains_of_tagged_subtree hb ht)).elim
  induction tr with
  | empty => contradiction
  | branch it s c ihs ihc =>
    rw [TreeUnique, treeCountTg_branch] at hu
    rw [StrictParentChildIn_branch] at hp
    have hs := tree_all_unique_structural_l _ _ _ ha
    have hc := tree_all_unique_structural_r _ _ _ ha
    have hsl (tg : Tag) (h : TreeContains tg s) : TreeUnique tg (.branch it s c) :=
      ha tg (by rw [TreeContains_branch]; exact .inr (.inl h))
    have hcr (tg : Tag) (h : TreeContains tg c) : TreeUnique tg (.branch it s c) :=
      ha tg (by rw [TreeContains_branch]; exact .inr (.inr h))
    rcases unique_somewhere_3way hu with ⟨h, hl, hr⟩ | ⟨h, hl, hr⟩ | ⟨h, hl, hr⟩
    · by_cases ht : IsTag tg1 it
      · have he := hp.1 ht
        obtain ⟨tsw, hsib, hpc⟩ := exists_node_exists_sibling_parent_child c tg2 hc he
        refine ⟨tsw, ?_, ?_⟩
        · rw [ImmediateParentChildIn_branch]
          exact ⟨fun _ => hsib, vacuous s _ hl, vacuous c _ hr⟩
        · have hts := existsSibling_existsNode _ _ hsib
          exact (unique_parent_child_focus_2 _ _ (hcr tsw hts) (hcr tg2 he)
            (hc _ hts) (hc _ he)).mp hpc
      · simp [hasTag, ht] at h
    · obtain ⟨tsw, hi, hpc⟩ := ihs hs hl hp.2.1
      refine ⟨tsw, ?_, ?_⟩
      · rw [ImmediateParentChildIn_branch]
        refine ⟨fun ht => ?_, hi, vacuous c _ hr⟩
        rw [ite_eq_left (show hasTag tg1 it = true from decide_eq_true ht)] at h
        contradiction
      · have hts := contains_child (.inr (Immediate_is_StrictParentChild _ _ _ hi))
          (count_gt0_exists.mp (show treeCountTg tg1 s ≥ 1 by omega))
        have he := contains_child hpc hts
        exact (unique_parent_child_focus_1 _ _ (hsl tsw hts) (hsl tg2 he)
          (hs _ hts) (hs _ he)).mp hpc
    · obtain ⟨tsw, hi, hpc⟩ := ihc hc hr hp.2.2
      refine ⟨tsw, ?_, ?_⟩
      · rw [ImmediateParentChildIn_branch]
        refine ⟨fun ht => ?_, vacuous s _ hl, hi⟩
        rw [ite_eq_left (show hasTag tg1 it = true from decide_eq_true ht)] at h
        contradiction
      · have hts := contains_child (.inr (Immediate_is_StrictParentChild _ _ _ hi))
          (count_gt0_exists.mp (show treeCountTg tg1 c ≥ 1 by omega))
        have he := contains_child hpc hts
        exact (unique_parent_child_focus_2 _ _ (hcr tsw hts) (hcr tg2 he)
          (hc _ hts) (hc _ he)).mp hpc

@[rocq_alias simuliris.tree_borrows.bor_lemmas.immediate_parent_not_child]
theorem immediate_parent_not_child (it1 it2 : Tag) (tr : Tree Item) (hu1 : TreeUnique it1 tr)
    (hu2 : TreeUnique it2 tr) (hi : ImmediateParentChildIn it1 it2 tr)
    (hr : ParentChildIn it2 it1 tr) : False := by
  rcases hr with he | hr
  · exact immediate_parent_child_not_equal tr it1 it2 hu1 hu2 hi he.symm
  · exact not_strict_parent_of_self (unique_exists hu1)
      (StrictParentChild_transitive _ _ _ _ (Immediate_is_StrictParentChild _ _ _ hi) hr)

@[rocq_alias simuliris.tree_borrows.bor_lemmas.immediate_not_transitive_strong_2]
theorem immediate_not_transitive_strong_2 (tr1 : Tree Item) (tg1 tg2 tg3 : Tag)
    (ha : ∀ tg, TreeContains tg tr1 → TreeUnique tg tr1) (hu1 : TreeUnique tg1 tr1)
    (_hu2 : TreeUnique tg2 tr1) (hu3 : TreeUnique tg3 tr1) (hs1 : StrictParentChildIn tg1 tg2 tr1)
    (hs2 : StrictParentChildIn tg2 tg3 tr1) (hi : ImmediateParentChildIn tg1 tg3 tr1) : False := by
  obtain ⟨tsw, h1, h2⟩ := immediate_sandwich _ _ _ ha hu1 hs1
  apply immediate_not_transitive_strong _ _ _ _ hu1 hu3 h1 _ hi
  rcases h2 with rfl | h2
  · exact hs2
  · exact StrictParentChild_transitive _ _ _ _ h2 hs2

@[rocq_alias simuliris.tree_borrows.bor_lemmas.ImmediateParentChildIn_parent_not_in]
theorem ImmediateParentChildIn_parent_not_in (tg1 tg2 : Tag) (tr : Tree Item)
    (hn : ¬TreeContains tg1 tr) : ImmediateParentChildIn tg1 tg2 tr := by
  rw [ImmediateParentChildIn, everySubtree_eqv_universal]
  intro br hb ht
  exfalso
  apply hn
  rw [TreeContains, existsNode_iff_exists_root, existsSubtree_eqv_existential]
  exact ⟨br, hb, ht⟩

@[rocq_alias simuliris.tree_borrows.bor_lemmas.every_strict_child]
def EveryStrictChild (pt : Tag) (P : Item → Prop) (tr : Tree Item) :=
  EverySubtree (fun br => br.1.1.itag = pt → EveryNode P br.2) tr

@[rocq_alias simuliris.tree_borrows.bor_lemmas.every_child]
def EveryChild (pt : Tag) (P : Item → Item → Prop) (tr : Tree Item) :=
  EverySubtree (fun br => br.1.1.itag = pt → P br.1.1 br.1.1 ∧ EveryNode (P br.1.1) br.2) tr

theorem EveryChild_branch (pt : Tag) (P : Item → Item → Prop) (it : Item) (s c : Tree Item) :
    EveryChild pt P (.branch it s c) =
    ((it.itag = pt → P it it ∧ EveryNode (P it) c) ∧ EveryChild pt P s ∧ EveryChild pt P c) := rfl

theorem EveryStrictChild_branch (pt : Tag) (P : Item → Prop) (it : Item) (s c : Tree Item) :
    EveryStrictChild pt P (.branch it s c) =
    ((it.itag = pt → EveryNode P c) ∧ EveryStrictChild pt P s ∧ EveryStrictChild pt P c) := rfl

@[rocq_alias simuliris.tree_borrows.bor_lemmas.every_child_not_in]
theorem every_child_not_in (pt : Tag) (P : Item → Item → Prop) (tr : Tree Item)
    (hn : ¬TreeContains pt tr) : EveryChild pt P tr := by
  induction tr with
  | empty => exact True.intro
  | branch it s c ihs ihc =>
    rw [TreeContains_branch] at hn
    rw [EveryChild_branch]
    exact ⟨fun ht => (hn (.inl ht)).elim, ihs fun h => hn (.inr (.inl h)),
      ihc fun h => hn (.inr (.inr h))⟩

@[rocq_alias simuliris.tree_borrows.bor_lemmas.every_strict_child_not_in]
theorem every_strict_child_not_in (pt : Tag) (P : Item → Prop) (tr : Tree Item)
    (hn : ¬TreeContains pt tr) : EveryStrictChild pt P tr := by
  induction tr with
  | empty => exact True.intro
  | branch it s c ihs ihc =>
    rw [TreeContains_branch] at hn
    rw [EveryStrictChild_branch]
    exact ⟨fun ht => (hn (.inl ht)).elim, ihs fun h => hn (.inr (.inl h)),
      ihc fun h => hn (.inr (.inr h))⟩

@[rocq_alias simuliris.tree_borrows.bor_lemmas.every_child_ParentChildIn]
theorem every_child_ParentChildIn (pt : Tag) (P : Item → Item → Prop) (tr : Tree Item)
    (ha : ∀ tg, TreeContains tg tr → TreeUnique tg tr) (hp : TreeUnique pt tr) :
    EveryChild pt P tr ↔ ∀ itp, TreeItemDetermined pt itp tr → ∀ tg', TreeUnique tg' tr →
      ParentChildIn pt tg' tr → EveryNode (fun it => it.itag = tg' → P itp it) tr := by
  have tagHere {tg : Tag} {it : Item} (h : (if hasTag tg it then 1 else 0 : Nat) = 1) :
      it.itag = tg := by
    by_cases he : it.itag = tg
    · exact he
    · simp [hasTag, IsTag, he] at h
  have tagAway {tg : Tag} {it : Item} (h : (if hasTag tg it then 1 else 0 : Nat) = 0) :
      it.itag ≠ tg := by
    intro he
    simp [hasTag, IsTag, he] at h
  have absent {t : Tree Item} {tg : Tag} (hz : treeCountTg tg t = 0) (Q : Item → Prop) :
      EveryNode (fun it => it.itag = tg → Q it) t := by
    rw [everyNode_eqv_universal]
    intro n hn ht
    exact ((count_0_not_exists ..).mp hz
      ((existsNode_eqv_existential (IsTag tg) t).mpr ⟨n, hn, ht⟩)).elim
  constructor
  · induction tr with
    | empty => contradiction
    | branch it s c ihs ihc =>
      rw [EveryChild_branch]
      rintro ⟨hfound, hl, hr⟩ itp hd tg' hu hpc
      rw [TreeItemDetermined_branch] at hd
      rw [TreeUnique, treeCountTg_branch] at hp hu
      rw [EveryNode_branch]
      rcases unique_somewhere_3way hp with ⟨he, _, _⟩ | ⟨he, hs, _⟩ | ⟨he, _, hc⟩
      · have hte := tagHere he
        obtain ⟨hself, hchildren⟩ := hfound hte
        have heq := hd.1 hte
        subst itp
        refine ⟨fun _ => hself, ?_, ?children⟩
        case children =>
          refine everyNode_increasing _ _ _ hchildren ?_
          rw [everyNode_eqv_universal]
          exact fun _ _ hh _ => hh
        rcases unique_somewhere_3way hu with ⟨he', _, _⟩ | ⟨he', _, hc'⟩ | ⟨_, hs', _⟩
        · have ht' := tagHere he'
          subst tg'
          have hh := ha it.itag (by rw [TreeContains_branch]; exact .inl rfl)
          rw [TreeUnique, treeCountTg_branch] at hh
          simp only [hasTag, IsTag, decide_true, ite_true] at hh
          apply absent _ (P it)
          rcases unique_somewhere_3way hh with ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> omega
        · rcases hpc with heq | hpc
          · exact (tagAway he' (hte.trans heq)).elim
          rw [StrictParentChildIn_branch] at hpc
          exact ((count_0_not_exists ..).mp hc' (hpc.1 hte)).elim
        · exact absent hs' (P it)
      · have ht := tagAway he
        rcases unique_somewhere_3way hu with ⟨he', hs', _⟩ | ⟨he', hs', hc'⟩ | ⟨_, hs', _⟩
        · rcases hpc with heq | hpc
          · exact (ht ((tagHere he').trans heq.symm)).elim
          rw [StrictParentChildIn_branch] at hpc
          exact ((count_0_not_exists ..).mp hs' (contains_child (.inr hpc.2.1)
            (count_gt0_exists.mp (show treeCountTg pt s ≥ 1 by omega)))).elim
        · refine ⟨fun heq => (tagAway he' heq).elim, ?_, absent hc' (P itp)⟩
          apply ihs (tree_all_unique_structural_l _ _ _ ha) hs hl itp hd.2.1 tg' hs'
          rcases hpc with heq | hpc
          · exact .inl heq
          rw [StrictParentChildIn_branch] at hpc
          exact .inr hpc.2.1
        · rcases hpc with heq | hpc
          · rw [heq] at hs; omega
          rw [StrictParentChildIn_branch] at hpc
          exact ((count_0_not_exists ..).mp hs' (contains_child (.inr hpc.2.1)
            (count_gt0_exists.mp (show treeCountTg pt s ≥ 1 by omega)))).elim
      · have ht := tagAway he
        rcases unique_somewhere_3way hu with ⟨he', _, hc'⟩ | ⟨_, _, hc'⟩ | ⟨he', hs', hc'⟩
        · rcases hpc with heq | hpc
          · exact (ht ((tagHere he').trans heq.symm)).elim
          rw [StrictParentChildIn_branch] at hpc
          exact ((count_0_not_exists ..).mp hc' (contains_child (.inr hpc.2.2)
            (count_gt0_exists.mp (show treeCountTg pt c ≥ 1 by omega)))).elim
        · rcases hpc with heq | hpc
          · rw [heq] at hc; omega
          rw [StrictParentChildIn_branch] at hpc
          exact ((count_0_not_exists ..).mp hc' (contains_child (.inr hpc.2.2)
            (count_gt0_exists.mp (show treeCountTg pt c ≥ 1 by omega)))).elim
        · refine ⟨fun heq => (tagAway he' heq).elim, absent hs' (P itp), ?_⟩
          apply ihc (tree_all_unique_structural_r _ _ _ ha) hc hr itp hd.2.2 tg' hc'
          rcases hpc with heq | hpc
          · exact .inl heq
          rw [StrictParentChildIn_branch] at hpc
          exact .inr hpc.2.2
  · have absentStrict {t : Tree Item} (hz : treeCountTg pt t = 0) (tg : Tag) :
        StrictParentChildIn pt tg t := by
      rw [StrictParentChildIn, everySubtree_eqv_universal]
      intro br hb ht
      exact ((count_0_not_exists ..).mp hz (contains_of_tagged_subtree hb ht)).elim
    induction tr with
    | empty => exact fun _ => True.intro
    | branch it s c ihs ihc =>
      intro heach
      have hp' := hp
      rw [TreeUnique, treeCountTg_branch] at hp
      rw [EveryChild_branch]
      rcases unique_somewhere_3way hp with ⟨he, hs, hc⟩ | ⟨he, hs, hc⟩ | ⟨he, hs, hc⟩
      · refine ⟨fun ht => ?_, every_child_not_in _ _ _ ((count_0_not_exists ..).mp hs),
          every_child_not_in _ _ _ ((count_0_not_exists ..).mp hc)⟩
        have hd : TreeItemDetermined pt it (.branch it s c) := by
          rw [TreeItemDetermined_branch]
          exact ⟨fun _ => rfl, absent_determined _ _ hs _, absent_determined _ _ hc _⟩
        constructor
        · have hh := heach it hd pt hp' (.inl rfl)
          rw [EveryNode_branch] at hh
          exact hh.1 ht
        · rw [everyNode_eqv_universal]
          intro n hn
          have hec : TreeContains n.itag c :=
            (existsNode_eqv_existential (IsTag n.itag) c).mpr ⟨n, hn, rfl⟩
          have hnc := tree_all_unique_structural_r _ _ _ ha _ hec
          have hng := ha n.itag (by rw [TreeContains_branch]; exact .inr (.inr hec))
          have hno := hng
          rw [TreeUnique, treeCountTg_branch, show treeCountTg n.itag c = 1 from hnc] at hno
          rcases unique_somewhere_3way hno with ⟨_, _, hz⟩ | ⟨_, _, hz⟩ | _
          · contradiction
          · contradiction
          have hpc : ParentChildIn pt n.itag (.branch it s c) := by
            right
            rw [StrictParentChildIn_branch]
            exact ⟨fun _ => hec, absentStrict hs _, absentStrict hc _⟩
          have h := heach it hd _ hng hpc
          rw [everyNode_eqv_universal] at h
          exact h n ((ExistsNode_branch ..).mpr (.inr (.inr hn))) rfl
      · have ht := tagAway he
        refine ⟨fun h => (ht h).elim, ?_, every_child_not_in _ _ _ ((count_0_not_exists ..).mp hc)⟩
        apply ihs (tree_all_unique_structural_l _ _ _ ha) hs
        intro itp hd tg hu hpc
        have hd' : TreeItemDetermined pt itp (.branch it s c) := by
          rw [TreeItemDetermined_branch]
          exact ⟨fun h => (ht h).elim, hd, absent hc (fun x => x = itp)⟩
        have hu' := ha tg (by
          rw [TreeContains_branch]
          exact .inr (.inl (count_gt0_exists.mp (by unfold TreeUnique at hu; omega))))
        have hpc' : ParentChildIn pt tg (.branch it s c) := by
          rcases hpc with heq | hpc
          · exact .inl heq
          right
          rw [StrictParentChildIn_branch]
          exact ⟨fun h => (ht h).elim, hpc, absentStrict hc _⟩
        have h := heach itp hd' tg hu' hpc'
        rw [EveryNode_branch] at h
        exact h.2.1
      · have ht := tagAway he
        refine ⟨fun h => (ht h).elim, every_child_not_in _ _ _ ((count_0_not_exists ..).mp hs), ?_⟩
        apply ihc (tree_all_unique_structural_r _ _ _ ha) hc
        intro itp hd tg hu hpc
        have hd' : TreeItemDetermined pt itp (.branch it s c) := by
          rw [TreeItemDetermined_branch]
          exact ⟨fun h => (ht h).elim, absent hs (fun x => x = itp), hd⟩
        have hu' := ha tg (by
          rw [TreeContains_branch]
          exact .inr (.inr (count_gt0_exists.mp (by unfold TreeUnique at hu; omega))))
        have hpc' : ParentChildIn pt tg (.branch it s c) := by
          rcases hpc with heq | hpc
          · exact .inl heq
          right
          rw [StrictParentChildIn_branch]
          exact ⟨fun h => (ht h).elim, absentStrict hs _, hpc⟩
        have h := heach itp hd' tg hu' hpc'
        rw [EveryNode_branch] at h
        exact h.2.2

@[rocq_alias simuliris.tree_borrows.bor_lemmas.find_highest_parent_with_property]
theorem find_highest_parent_with_property (P : Item → Prop) (d : ∀ x, Decidable (P x))
    (tr : Tree Item) (ha : ∀ k, TreeContains k tr → TreeUnique k tr) (he : ExistsNode P tr) :
    ∃ tg, ExistsNode (fun it => P it ∧ it.itag = tg) tr ∧
      ∀ tg', ExistsNode (fun it => P it ∧ it.itag = tg') tr →
        StrictParentChildIn tg' tg tr → False := by
  have contains {t : Tree Item} {tg : Tag} (h : ExistsNode (fun it => P it ∧ it.itag = tg) t) :
      TreeContains tg t := by
    rw [existsNode_eqv_existential] at h
    obtain ⟨i, hi, _, ht⟩ := h
    exact (existsNode_eqv_existential (IsTag tg) t).mpr ⟨i, hi, ht⟩
  induction tr with
  | empty => exact False.elim he
  | branch it s c ihs ihc =>
    have hs := tree_all_unique_structural_l _ _ _ ha
    have hc := tree_all_unique_structural_r _ _ _ ha
    cases d it with
    | isTrue hp =>
      refine ⟨it.itag, (ExistsNode_branch ..).mpr (.inl ⟨hp, rfl⟩), ?_⟩
      have hu := ha it.itag (by rw [TreeContains_branch]; exact .inl rfl)
      rw [TreeUnique, treeCountTg_branch] at hu
      simp only [hasTag, IsTag, decide_true, ite_true] at hu
      intro tg' h hsp
      rw [StrictParentChildIn_branch] at hsp
      rcases (ExistsNode_branch ..).mp h with ⟨_, ht⟩ | hl | hr
      · have h' := hc _ (hsp.1 ht)
        unfold TreeUnique at h'
        omega
      · have h' := hs _ (contains_child (.inr hsp.2.1) (contains hl))
        unfold TreeUnique at h'
        omega
      · have h' := hc _ (contains_child (.inr hsp.2.2) (contains hr))
        unfold TreeUnique at h'
        omega
    | isFalse hn =>
      rcases (ExistsNode_branch ..).mp he with h | hl | hr
      · exact (hn h).elim
      · obtain ⟨tg, ht, hnp⟩ := ihs hs hl
        refine ⟨tg, (ExistsNode_branch ..).mpr (.inr (.inl ht)), ?_⟩
        intro tg' h hsp
        rw [StrictParentChildIn_branch] at hsp
        rcases (ExistsNode_branch ..).mp h with ⟨hp, _⟩ | h | h
        · exact hn hp
        · exact hnp tg' h hsp.2.1
        · have hts := contains ht
          have hu := ha tg (by rw [TreeContains_branch]; exact .inr (.inl hts))
          have hu1 := hs _ hts
          have hu2 := hc _ (contains_child (.inr hsp.2.2) (contains h))
          unfold TreeUnique at hu hu1 hu2
          rw [treeCountTg_branch, hu1, hu2] at hu
          omega
      · obtain ⟨tg, ht, hnp⟩ := ihc hc hr
        refine ⟨tg, (ExistsNode_branch ..).mpr (.inr (.inr ht)), ?_⟩
        intro tg' h hsp
        rw [StrictParentChildIn_branch] at hsp
        rcases (ExistsNode_branch ..).mp h with ⟨hp, _⟩ | h | h
        · exact hn hp
        · have htc := contains ht
          have hu := ha tg (by rw [TreeContains_branch]; exact .inr (.inr htc))
          have hu1 := hs _ (contains_child (.inr hsp.2.1) (contains h))
          have hu2 := hc _ htc
          unfold TreeUnique at hu hu1 hu2
          rw [treeCountTg_branch, hu1, hu2] at hu
          omega
        · exact hnp tg' h hsp.2.2

@[rocq_alias simuliris.tree_borrows.bor_lemmas.prot_join]
def protJoin (ps1 ps2 : ProtStrong) : ProtStrong :=
  match ps1 with
  | .strong => .strong
  | .weak => ps2

@[rocq_alias simuliris.tree_borrows.bor_lemmas.prot_join_comm]
theorem prot_join_comm (ps1 ps2 : ProtStrong) : protJoin ps1 ps2 = protJoin ps2 ps1 := by
  cases ps1 <;> cases ps2 <;> rfl

@[rocq_alias simuliris.tree_borrows.bor_lemmas.prot_le]
def ProtLe : ProtStrong → ProtStrong → Prop
  | .weak, _ => True
  | .strong, .strong => True
  | .strong, _ => False

@[rocq_alias simuliris.tree_borrows.bor_lemmas.prot_le_def]
theorem prot_le_def (ps1 ps2 : ProtStrong) :
    ProtLe ps1 ps2 ↔ (ps1 = .strong → ps2 = .strong) := by
  cases ps1 <;> cases ps2 <;> simp [ProtLe]

@[rocq_alias simuliris.tree_borrows.bor_lemmas.prot_le_refl]
theorem prot_le_refl (ps : ProtStrong) : ProtLe ps ps := by cases ps <;> exact True.intro

@[rocq_alias simuliris.tree_borrows.bor_lemmas.prot_le_trans]
theorem prot_le_trans (ps1 ps2 ps3 : ProtStrong) :
    ProtLe ps1 ps2 → ProtLe ps2 ps3 → ProtLe ps1 ps3 := by
  cases ps1 <;> cases ps2 <;> cases ps3 <;> simp [ProtLe]

@[rocq_alias simuliris.tree_borrows.bor_lemmas.prot_join_is_strong]
theorem prot_join_is_strong (ps1 ps2 : ProtStrong) :
    protJoin ps1 ps2 = .strong ↔ ps1 = .strong ∨ ps2 = .strong := by
  cases ps1 <;> cases ps2 <;> simp [protJoin]

@[rocq_alias simuliris.tree_borrows.bor_lemmas.prot_join_is_weak]
theorem prot_join_is_weak (ps1 ps2 : ProtStrong) :
    protJoin ps1 ps2 = .weak ↔ ps1 = .weak ∧ ps2 = .weak := by
  cases ps1 <;> cases ps2 <;> simp [protJoin]

@[rocq_alias simuliris.tree_borrows.bor_lemmas.tree_lookup]
def TreeLookup (tr : Tree Item) (tg : Tag) (it : Item) :=
  TreeContains tg tr ∧ TreeItemDetermined tg it tr

@[rocq_alias simuliris.tree_borrows.bor_lemmas.trees_lookup]
def TreesLookup (trs : Trees) (blk : Block) (tg : Tag) (it : Item) :=
  ∃ tr, trs[blk]? = some tr ∧ TreeLookup tr tg it

@[rocq_alias simuliris.tree_borrows.bor_lemmas.lookup_implies_contains]
theorem lookup_implies_contains {tr : Tree Item} {tg : Tag} {it : Item}
    (h : TreeLookup tr tg it) : TreeContains tg tr := h.1

@[rocq_alias simuliris.tree_borrows.bor_lemmas.unique_implies_lookup]
theorem unique_implies_lookup {tr : Tag} {tg : Tree Item} (hu : TreeUnique tr tg) :
    ∃ it, TreeLookup tg tr it := by
  obtain ⟨it, hd⟩ := unique_lookup tg tr hu
  exact ⟨it, unique_exists hu, hd⟩

@[rocq_alias simuliris.tree_borrows.bor_lemmas.tree_lookup_correct_tag]
theorem tree_lookup_correct_tag {tr : Tree Item} {tg : Tag} {it : Item} (h : TreeLookup tr tg it) :
    it.itag = tg := tree_determined_specifies_tag tr tg it h.1 h.2

@[rocq_alias simuliris.tree_borrows.bor_lemmas.trees_lookup_correct_tag]
theorem trees_lookup_correct_tag {trs : Trees} {blk : Block} {tg : Tag} {it : Item}
    (h : TreesLookup trs blk tg it) : it.itag = tg := by
  obtain ⟨_, _, hl⟩ := h
  exact tree_lookup_correct_tag hl

@[rocq_alias simuliris.tree_borrows.bor_lemmas.tree_lookup_IsTag]
theorem tree_lookup_IsTag (tr : Tree Item) (tg : Tag) (it : Item) (h : TreeLookup tr tg it) :
    IsTag tg it := by
  obtain ⟨n, hn, ht⟩ := (existsNode_eqv_existential (IsTag tg) tr).mp h.1
  have he := (everyNode_eqv_universal (fun x => IsTag tg x → x = it) tr).mp h.2 n hn ht
  rw [← he]
  exact ht

@[rocq_alias simuliris.tree_borrows.bor_lemmas.tree_lookup_unique]
theorem tree_lookup_unique (tr : Tree Item) (tg : Tag) (it1 it2 : Item)
    (h1 : TreeLookup tr tg it1) (h2 : TreeLookup tr tg it2) : it1 = it2 := by
  apply (everyNode_eqv_universal (fun x => IsTag tg x → x = it2) tr).mp h2.2 it1
  · exact exists_determined_exists _ _ _ h2.1 h1.2
  · exact tree_lookup_IsTag _ _ _ h1

@[rocq_alias simuliris.tree_borrows.bor_lemmas.tree_lookup_to_exists_node]
theorem tree_lookup_to_exists_node (tr : Tree Item) (tg : Tag) (itm : Item)
    (h : TreeLookup tr tg itm) : ExistsNode (Eq itm) tr :=
  exists_determined_exists _ _ _ h.1 h.2

@[rocq_alias simuliris.tree_borrows.bor_lemmas.if_same_guard_equal]
theorem if_same_guard_equal {P Q : Prop} {T : Type _} {x y x' y' : T} [Decidable P] [Decidable Q]
    (hi : P ↔ Q) (hx : x = x') (hy : y = y') :
    (if P then x else y) = if Q then x' else y' := by
  by_cases hp : P <;> by_cases hq : Q <;> simp_all

@[rocq_alias simuliris.tree_borrows.bor_lemmas.create_child_same_rel_dec]
theorem create_child_same_rel_dec {tr tr' : Tree Item} {tg tg' tgOld tgNew : Tag} {pk : PointerKind}
    {im : InteriorMut} {rk : RetagKind} {cid : CallId} {C : CallIdSet}
    (hne : tgNew ≠ tg) (hne' : tgNew ≠ tg')
    (hi : createChild C tgOld tgNew pk im rk cid tr = some tr') :
    relDec tr tg tg' = relDec tr' tg tg' := by
  obtain ⟨it, hit, rfl⟩ := create_child_isSome _ _ _ _ _ _ _ _ _ hi
  have ht : it.itag = tgNew := new_item_has_tag _ _ _ _ _ _ hit
  subst tgNew
  unfold relDec
  apply if_same_guard_equal (insert_eqv_rel _ _ it tr (IsTag tgOld) hne' hne)
  · apply congrArg RelPos.child
    apply if_same_guard_equal (insert_eqv_rel _ _ it tr (IsTag tgOld) hne hne') rfl
    apply congrArg ChildRelPos.strict
    exact if_same_guard_equal (insert_eqv_imm_rel _ _ it tr (IsTag tgOld) hne' hne) rfl rfl
  · apply congrArg RelPos.foreign
    apply if_same_guard_equal (insert_eqv_rel _ _ it tr (IsTag tgOld) hne hne') _ rfl
    apply congrArg ForeignRelPos.parent
    exact if_same_guard_equal (insert_eqv_imm_rel _ _ it tr (IsTag tgOld) hne hne') rfl rfl

end Simuliris.TreeBorrows
