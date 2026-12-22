/-
Copyright (c) Iris developers and Simuliris developers
Released under the BSD 3-Clause license as described in LICENSE.
Port of simuliris/theories/tree_borrows/steps_preserve.v at 669e5f6.
-/
module

public import Simuliris.TreeBorrows.LangBase
public import Simuliris.TreeBorrows.Notation
public import Simuliris.TreeBorrows.BorSemantics
public import Simuliris.TreeBorrows.Tree
public import Simuliris.TreeBorrows.TreeLemmas
public import Simuliris.TreeBorrows.BorLemmas
public import Simuliris.TreeBorrows.Defs

/-! Preservation of tree metadata, reachability and initialized permissions. -/

@[expose] public section

namespace Simuliris.TreeBorrows

@[rocq_alias simuliris.tree_borrows.steps_preserve.preserve_item_metadata]
def PreserveItemMetadata (fn : Item → Option Item) :=
  ∀ it it', fn it = some it' → it.itag = it'.itag ∧ it.iprot = it'.iprot ∧ it.initp = it'.initp

@[rocq_alias simuliris.tree_borrows.steps_preserve.item_apply_access_preserves_metadata_dep]
theorem item_apply_access_preserves_metadata_dep {kind : RelPos → Bool → LazyPermission → Option LazyPermission}
    {cids : CallIdSet} {rel : Item → RelPos} {r : Range'} :
    PreserveItemMetadata (fun it => itemApplyAccess kind cids (rel it) r it) := by
  intro it it' h
  unfold itemApplyAccess at h
  dsimp only at h
  cases hps : permissionsApplyRange' ⟨.lazy, it.initp⟩ r
      (kind (rel it) (decide (ProtectorIsActive it.iprot cids))) it.iperm with
  | none => rw [hps] at h; contradiction
  | some ps =>
    rw [hps, Option.bind_some] at h
    cases h
    exact ⟨rfl, rfl, rfl⟩

@[rocq_alias simuliris.tree_borrows.steps_preserve.item_apply_access_preserves_metadata]
theorem item_apply_access_preserves_metadata {kind : RelPos → Bool → LazyPermission → Option LazyPermission}
    {cids : CallIdSet} {rel : RelPos} {r : Range'} :
    PreserveItemMetadata (fun it => itemApplyAccess kind cids rel r it) :=
  item_apply_access_preserves_metadata_dep (rel := fun _ => rel)

@[rocq_alias simuliris.tree_borrows.steps_preserve.access_eqv_immediate_rel]
theorem access_eqv_immediate_rel {t t' : Tag} {tr tr' : Tree Item}
    {fn : RelPos → Bool → LazyPermission → Option LazyPermission} {cids : CallIdSet} {tg : Tag} {r : Range'}
    (h : treeApplyAccess fn cids tg r tr = some tr') :
    ImmediateParentChildIn t t' tr ↔ ImmediateParentChildIn t t' tr' := by
  unfold treeApplyAccess at h
  dsimp only at h
  refine join_map_eqv_imm_rel ?_ h
  intro x y hxy
  exact (item_apply_access_preserves_metadata x y hxy).1

@[rocq_alias simuliris.tree_borrows.steps_preserve.access_eqv_strict_rel]
theorem access_eqv_strict_rel {t t' : Tag} {tr tr' : Tree Item}
    {fn : RelPos → Bool → LazyPermission → Option LazyPermission} {cids : CallIdSet} {tg : Tag} {r : Range'}
    (h : treeApplyAccess fn cids tg r tr = some tr') :
    StrictParentChildIn t t' tr ↔ StrictParentChildIn t t' tr' := by
  unfold treeApplyAccess at h
  dsimp only at h
  refine join_map_eqv_strict_rel _ _ _ _ _ ?_ h
  intro x y hxy
  exact (item_apply_access_preserves_metadata x y hxy).1

@[rocq_alias simuliris.tree_borrows.steps_preserve.access_eqv_rel]
theorem access_eqv_rel {t t' : Tag} {tr tr' : Tree Item}
    {fn : RelPos → Bool → LazyPermission → Option LazyPermission} {cids : CallIdSet} {tg : Tag} {r : Range'}
    (h : treeApplyAccess fn cids tg r tr = some tr') :
    ParentChildIn t t' tr ↔ ParentChildIn t t' tr' := by
  unfold ParentChildIn
  rw [access_eqv_strict_rel (t := t) (t' := t') h]

@[rocq_alias simuliris.tree_borrows.steps_preserve.access_same_rel_dec]
theorem access_same_rel_dec {tr tr' : Tree Item} {fn : RelPos → Bool → LazyPermission → Option LazyPermission}
    {cids : CallIdSet} {accTg : Tag} {r : Range'} (h : treeApplyAccess fn cids accTg r tr = some tr')
    (tg tg' : Tag) : relDec tr tg tg' = relDec tr' tg tg' := by
  unfold relDec
  simp only [access_eqv_rel (t := tg) (t' := tg') h, access_eqv_rel (t := tg') (t' := tg) h,
    access_eqv_immediate_rel (t := tg) (t' := tg') h, access_eqv_immediate_rel (t := tg') (t' := tg) h]

@[rocq_alias simuliris.tree_borrows.steps_preserve.access_preserves_tags]
theorem access_preserves_tags {tr : Tree Item} {tg : Tag} {tr' : Tree Item} {tg' : Tag}
    {app : RelPos → Bool → LazyPermission → Option LazyPermission} {cids : CallIdSet} {r : Range'}
    (h : treeApplyAccess app cids tg' r tr = some tr') : TreeContains tg tr ↔ TreeContains tg tr' := by
  unfold treeApplyAccess at h
  dsimp only at h
  unfold TreeContains
  rw [join_project_exists _ _ tr' h, existsNode_map]
  have hs := (join_success_condition _).mp (Option.isSome_iff_exists.mpr ⟨tr', h⟩)
  rw [everyNode_map] at hs
  constructor
  · intro he
    apply existsNode_increasing _ _ _ he
    rw [everyNode_eqv_universal] at hs ⊢
    intro x hx ht
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (hs x hx)
    exact ⟨y, hy, (item_apply_access_preserves_metadata x y hy).1.symm.trans ht⟩
  · intro he
    apply existsNode_increasing _ _ _ he
    rw [everyNode_eqv_universal]
    rintro x _ ⟨y, hy, ht⟩
    exact (item_apply_access_preserves_metadata x y hy).1.trans ht

@[rocq_alias simuliris.tree_borrows.steps_preserve.insertion_preserves_tags]
theorem insertion_preserves_tags {tr : Tree Item} {tg tgp tgc : Tag} {cids : CallIdSet}
    {tr' : Tree Item} {pk : PointerKind} {im : InteriorMut} {rk : RetagKind} {cid : CallId}
    (he : TreeContains tg tr) (h : createChild cids tgp tgc pk im rk cid tr = some tr') :
    TreeContains tg tr' := by
  obtain ⟨it, _, rfl⟩ := create_child_isSome _ _ _ _ _ _ _ _ _ h
  exact insert_preserves_exists it tr (IsTag tgp) (IsTag tg) he

@[rocq_alias simuliris.tree_borrows.steps_preserve.insertion_minimal_tags]
theorem insertion_minimal_tags {tr : Tree Item} {tg tgp tgc : Tag} {cids : CallIdSet}
    {tr' : Tree Item} {pk : PointerKind} {im : InteriorMut} {rk : RetagKind} {cid : CallId}
    (hne : tgc ≠ tg) (he : TreeContains tg tr') (h : createChild cids tgp tgc pk im rk cid tr = some tr') :
    TreeContains tg tr := by
  obtain ⟨it, hi, rfl⟩ := create_child_isSome _ _ _ _ _ _ _ _ _ h
  apply insert_false_infer_exists it tr (IsTag tgp) (IsTag tg) _ he
  have ht : it.itag = tgc := new_item_has_tag _ _ _ _ _ _ hi
  exact fun h => hne (ht.symm.trans h)

@[rocq_alias simuliris.tree_borrows.steps_preserve.apply_access_spec_per_node]
theorem apply_access_spec_per_node {tr : Tree Item} {affectedTag accessTag : Tag} {pre : Item}
    {fn : RelPos → Bool → LazyPermission → Option LazyPermission} {cids : CallIdSet} {r : Range'} {tr' : Tree Item}
    (he : TreeContains affectedTag tr) (hd : TreeItemDetermined affectedTag pre tr)
    (h : treeApplyAccess fn cids accessTag r tr = some tr') :
    ∃ post, some post = itemApplyAccess fn cids (relDec tr accessTag pre.itag) r pre ∧
      TreeContains affectedTag tr' ∧ TreeItemDetermined affectedTag post tr' := by
  have hx := (access_preserves_tags h).mp he
  unfold treeApplyAccess at h
  dsimp only at h
  have hs := (join_success_condition _).mp (Option.isSome_iff_exists.mpr ⟨tr', h⟩)
  rw [everyNode_map, everyNode_eqv_universal] at hs
  have hpre := exists_determined_exists _ _ _ he hd
  obtain ⟨post, hpost⟩ := Option.isSome_iff_exists.mp (hs pre hpre)
  rw [TreeItemDetermined, everyNode_eqv_universal] at hd
  refine ⟨post, hpost.symm, hx, ?_⟩
  rw [TreeItemDetermined, join_project_every _ _ _ h, everyNode_map, everyNode_eqv_universal]
  intro n hn
  by_cases ht : IsTag affectedTag n
  · refine ⟨post, ?_, fun _ => rfl⟩
    rw [hd n hn ht]
    exact hpost
  · obtain ⟨post', hpost'⟩ := Option.isSome_iff_exists.mp (hs n hn)
    exact ⟨post', hpost', fun hp =>
      (ht ((item_apply_access_preserves_metadata n post' hpost').1.trans hp)).elim⟩

@[rocq_alias simuliris.tree_borrows.steps_preserve.apply_access_perm_preserves_backward_reach]
theorem apply_access_perm_preserves_backward_reach {pre post : LazyPermission} {kind : AccessKind}
    {rel : RelPos} {b : Bool} {p0 : Permission} (h : applyAccessPerm kind rel b pre = some post) :
    Reach p0 pre.perm → Reach p0 post.perm := by
  cases b <;> cases kind <;> cases rel <;>
    rcases pre with ⟨(_ | _), (_ | (_ | _) | _ | _ | _ | _)⟩
  all_goals cases h
  all_goals try exact id
  all_goals
    rcases p0 with _ | (_ | _) | _ | _ | _ | _
    all_goals first | exact id | exact fun _ => True.intro

@[rocq_alias simuliris.tree_borrows.steps_preserve.apply_access_perm_preserves_forward_unreach]
theorem apply_access_perm_preserves_forward_unreach {pre post : LazyPermission} {kind : AccessKind}
    {rel : RelPos} {b : Bool} {p0 : Permission} (h : applyAccessPerm kind rel b pre = some post) :
    ¬Reach pre.perm p0 → ¬Reach post.perm p0 := by
  cases b <;> cases kind <;> cases rel <;>
    rcases pre with ⟨(_ | _), (_ | (_ | _) | _ | _ | _ | _)⟩
  all_goals cases h
  all_goals try exact id
  all_goals
    rcases p0 with _ | (_ | _) | _ | _ | _ | _
    all_goals first | exact id | exact fun _ => id

@[rocq_alias simuliris.tree_borrows.steps_preserve.apply_access_perm_preserves_protected_freeze_like]
theorem apply_access_perm_preserves_protected_freeze_like {pre post : LazyPermission}
    {kind : AccessKind} {rel : RelPos} (h : applyAccessPerm kind rel true pre = some post) :
    FreezeLike pre.perm → FreezeLike post.perm := by
  cases kind <;> cases rel <;>
    rcases pre with ⟨(_ | _), (_ | (_ | _) | _ | _ | _ | _)⟩
  all_goals cases h
  all_goals
    rintro (hr | ht)
    all_goals first | exact .inl True.intro | exact .inr rfl | exact False.elim hr | cases ht

@[rocq_alias simuliris.tree_borrows.steps_preserve.memory_access_preserves_backward_reach]
theorem memory_access_preserves_backward_reach {accessTag affectedTag : Tag}
    {pre : Item} {tr : Tree Item} {post : Item} {tr' : Tree Item}
    {kind : AccessKind} {cids : CallIdSet} {r : Range'} {p0 : Permission} {z : Int}
    (he : TreeContains affectedTag tr) (hd : TreeItemDetermined affectedTag pre tr)
    (_ha : TreeContains accessTag tr)
    (h : memoryAccess kind cids accessTag r tr = some tr')
    (hd' : TreeItemDetermined affectedTag post tr') :
    Reach p0 (itemPermAtLoc pre z) → Reach p0 (itemPermAtLoc post z) := by
  obtain ⟨post', hs, he', hdet⟩ := apply_access_spec_per_node (fn := applyAccessPerm kind)
    (cids := cids) (r := r) (accessTag := accessTag) he hd h
  have heq := tree_determined_unify he' hdet hd'
  subst post'
  dsimp only [itemApplyAccess, permissionsApplyRange'] at hs
  option step in hs as ps : hf
  cases hs
  have spec := mem_apply_range'_spec _ _ z _ _ hf
  dsimp only [itemPermAtLoc, itemLazyPermAtLoc, itemLookup]
  split at spec
  · obtain ⟨v, hv, hv'⟩ := spec
    rw [hv, Option.getD_some]
    exact apply_access_perm_preserves_backward_reach hv'
  · rw [spec]
    exact id

@[rocq_alias simuliris.tree_borrows.steps_preserve.memory_access_preserves_forward_unreach]
theorem memory_access_preserves_forward_unreach {accessTag affectedTag : Tag}
    {pre : Item} {tr : Tree Item} {post : Item} {tr' : Tree Item}
    {kind : AccessKind} {cids : CallIdSet} {r : Range'} {p0 : Permission} {z : Int}
    (he : TreeContains affectedTag tr) (hd : TreeItemDetermined affectedTag pre tr)
    (_ha : TreeContains accessTag tr)
    (h : memoryAccess kind cids accessTag r tr = some tr')
    (hd' : TreeItemDetermined affectedTag post tr') :
    ¬Reach (itemPermAtLoc pre z) p0 → ¬Reach (itemPermAtLoc post z) p0 := by
  obtain ⟨post', hs, he', hdet⟩ := apply_access_spec_per_node (fn := applyAccessPerm kind)
    (cids := cids) (r := r) (accessTag := accessTag) he hd h
  have heq := tree_determined_unify he' hdet hd'
  subst post'
  dsimp only [itemApplyAccess, permissionsApplyRange'] at hs
  option step in hs as ps : hf
  cases hs
  have spec := mem_apply_range'_spec _ _ z _ _ hf
  dsimp only [itemPermAtLoc, itemLazyPermAtLoc, itemLookup]
  split at spec
  · obtain ⟨v, hv, hv'⟩ := spec
    rw [hv, Option.getD_some]
    exact apply_access_perm_preserves_forward_unreach hv'
  · rw [spec]
    exact id

@[rocq_alias simuliris.tree_borrows.steps_preserve.memory_access_preserves_protected_freeze_like]
theorem memory_access_preserves_protected_freeze_like {accessTag affectedTag : Tag}
    {pre : Item} {tr : Tree Item} {post : Item} {tr' : Tree Item}
    {kind : AccessKind} {cids : CallIdSet} {r : Range'} {z : Int}
    (he : TreeContains affectedTag tr) (hd : TreeItemDetermined affectedTag pre tr)
    (_ha : TreeContains accessTag tr) (hp : ProtectorIsActive pre.iprot cids)
    (h : memoryAccess kind cids accessTag r tr = some tr')
    (hd' : TreeItemDetermined affectedTag post tr') :
    FreezeLike (itemPermAtLoc pre z) → FreezeLike (itemPermAtLoc post z) := by
  obtain ⟨post', hs, he', hdet⟩ := apply_access_spec_per_node (fn := applyAccessPerm kind)
    (cids := cids) (r := r) (accessTag := accessTag) he hd h
  have heq := tree_determined_unify he' hdet hd'
  subst post'
  dsimp only [itemApplyAccess, permissionsApplyRange'] at hs
  option step in hs as ps : hf
  cases hs
  have spec := mem_apply_range'_spec _ _ z _ _ hf
  dsimp only [itemPermAtLoc, itemLazyPermAtLoc, itemLookup]
  rw [decide_eq_true hp] at spec
  split at spec
  · obtain ⟨v, hv, hv'⟩ := spec
    rw [hv, Option.getD_some]
    exact apply_access_perm_preserves_protected_freeze_like hv'
  · rw [spec]
    exact id

@[rocq_alias simuliris.tree_borrows.steps_preserve.apply_access_perm_preserves_perminit]
theorem apply_access_perm_preserves_perminit {pre post : LazyPermission} {kind : AccessKind}
    {rel : RelPos} {b : Bool} (h : applyAccessPerm kind rel b pre = some post) :
    pre.initialized = .init → post.initialized = .init := by
  cases kind <;> cases rel <;>
    rcases pre with ⟨(_ | _), (_ | (_ | _) | _ | _ | _ | _)⟩ <;> cases b
  all_goals cases h
  all_goals intro hi
  all_goals first | rfl | cases hi

@[rocq_alias simuliris.tree_borrows.steps_preserve.memory_access_preserves_perminit]
theorem memory_access_preserves_perminit {accessTag affectedTag : Tag}
    {pre : Item} {tr : Tree Item} {post : Item} {tr' : Tree Item}
    {kind : AccessKind} {cids : CallIdSet} {r : Range'} {z : Int} {zpre zpost : LazyPermission}
    (he : TreeContains affectedTag tr) (hd : TreeItemDetermined affectedTag pre tr)
    (_ha : TreeContains accessTag tr)
    (h : memoryAccess kind cids accessTag r tr = some tr')
    (hd' : TreeItemDetermined affectedTag post tr')
    (hb : itemLazyPermAtLoc pre z = zpre) (ha : itemLazyPermAtLoc post z = zpost)
    (hi : zpre.initialized = .init) :
    zpost.initialized = .init := by
  subst zpre zpost
  obtain ⟨post', hs, he', hdet⟩ := apply_access_spec_per_node (fn := applyAccessPerm kind)
    (cids := cids) (r := r) (accessTag := accessTag) he hd h
  have heq := tree_determined_unify he' hdet hd'
  subst post'
  dsimp only [itemApplyAccess, permissionsApplyRange'] at hs
  option step in hs as ps : hf
  cases hs
  have spec := mem_apply_range'_spec _ _ z _ _ hf
  dsimp only [itemLazyPermAtLoc, itemLookup] at hi ⊢

  cases hprot : decide (ProtectorIsActive pre.iprot cids) <;> rw [hprot] at spec
  all_goals split at spec
  all_goals try (rw [spec]; exact hi)
  all_goals
    obtain ⟨v, hv, hv'⟩ := spec
    rw [hv, Option.getD_some]
    exact apply_access_perm_preserves_perminit hv' hi

@[rocq_alias simuliris.tree_borrows.steps_preserve.apply_access_perm_child_produces_perminit]
theorem apply_access_perm_child_produces_perminit {pre post : LazyPermission} {kind : AccessKind}
    {b : Bool} {rel : RelPos} (hchild : match rel with | .child _ => True | _ => False)
    (h : applyAccessPerm kind rel b pre = some post) : post.initialized = .init := by
  cases kind <;> cases rel <;> try exact False.elim hchild
  all_goals rcases pre with ⟨(_ | _), (_ | (_ | _) | _ | _ | _ | _)⟩ <;> cases b
  all_goals cases h <;> rfl

@[rocq_alias simuliris.tree_borrows.steps_preserve.memory_access_child_produces_perminit]
theorem memory_access_child_produces_perminit {accessTag affectedTag : Tag}
    {pre : Item} {tr : Tree Item} {post : Item} {tr' : Tree Item}
    {kind : AccessKind} {cids : CallIdSet} {r : Range'} {z : Int} {zpre zpost : LazyPermission}
    (he : TreeContains affectedTag tr) (hd : TreeItemDetermined affectedTag pre tr)
    (_ha : TreeContains accessTag tr)
    (h : memoryAccess kind cids accessTag r tr = some tr')
    (hrel : ParentChildIn affectedTag accessTag tr) (hr : Range'Contains r z)
    (hd' : TreeItemDetermined affectedTag post tr')
    (_hb : itemLazyPermAtLoc pre z = zpre) (ha : itemLazyPermAtLoc post z = zpost) :
    zpost.initialized = .init := by
  subst zpre zpost
  obtain ⟨post', hs, he', hdet⟩ := apply_access_spec_per_node (fn := applyAccessPerm kind)
    (cids := cids) (r := r) (accessTag := accessTag) he hd h
  have heq := tree_determined_unify he' hdet hd'
  subst post'
  rw [tree_determined_specifies_tag _ _ _ he hd, relDec, ite_eq_left hrel] at hs
  dsimp only [itemApplyAccess, permissionsApplyRange'] at hs
  option step in hs as ps : hf
  cases hs
  have spec := mem_apply_range'_spec _ _ z _ _ hf
  dsimp only [itemLazyPermAtLoc, itemLookup]
  rw [ite_eq_left hr] at spec
  obtain ⟨v, hv, hv'⟩ := spec
  rw [hv, Option.getD_some]
  exact apply_access_perm_child_produces_perminit (rel := .child _) True.intro hv'

@[rocq_alias simuliris.tree_borrows.steps_preserve.apply_access_perm_protected_initialized_preserves_active]
theorem apply_access_perm_protected_initialized_preserves_active {pre post : LazyPermission}
    {kind : AccessKind} {rel : RelPos} (h : applyAccessPerm kind rel true pre = some post) :
    pre.initialized = .init → pre.perm = .active → post.perm = .active := by
  cases kind <;> cases rel <;> rcases pre with ⟨(_ | _), (_ | ⟨c⟩ | _ | _ | _ | _)⟩
  all_goals intro hi hp
  all_goals first | contradiction | (cases h; rfl)

@[rocq_alias simuliris.tree_borrows.steps_preserve.memory_access_protected_initialized_preserves_active]
theorem memory_access_protected_initialized_preserves_active {accessTag affectedTag : Tag}
    {pre : Item} {tr : Tree Item} {post : Item} {tr' : Tree Item}
    {kind : AccessKind} {cids : CallIdSet} {r : Range'} {z : Int} {zpre zpost : LazyPermission}
    (he : TreeContains affectedTag tr) (hd : TreeItemDetermined affectedTag pre tr)
    (_ha : TreeContains accessTag tr)
    (h : memoryAccess kind cids accessTag r tr = some tr')
    (hd' : TreeItemDetermined affectedTag post tr') (hp : ProtectorIsActive pre.iprot cids)
    (hb : itemLazyPermAtLoc pre z = zpre) (ha : itemLazyPermAtLoc post z = zpost)
    (hi : zpre.initialized = .init) :
    zpre.perm = .active → zpost.perm = .active := by
  subst zpre zpost
  obtain ⟨post', hs, he', hdet⟩ := apply_access_spec_per_node (fn := applyAccessPerm kind)
    (cids := cids) (r := r) (accessTag := accessTag) he hd h
  have heq := tree_determined_unify he' hdet hd'
  subst post'
  dsimp only [itemApplyAccess, permissionsApplyRange'] at hs
  option step in hs as ps : hf
  cases hs
  have spec := mem_apply_range'_spec _ _ z _ _ hf
  dsimp only [itemLazyPermAtLoc, itemLookup] at hi ⊢
  rw [decide_eq_true hp] at spec
  split at spec
  · obtain ⟨v, hv, hv'⟩ := spec
    rw [hv, Option.getD_some]
    exact apply_access_perm_protected_initialized_preserves_active hv' hi
  · rw [spec]
    exact id

@[rocq_alias simuliris.tree_borrows.steps_preserve.apply_access_perm_protected_initialized_preserves_nondis]
theorem apply_access_perm_protected_initialized_preserves_nondis {pre post : LazyPermission}
    {kind : AccessKind} {rel : RelPos} (h : applyAccessPerm kind rel true pre = some post) :
    pre.initialized = .init → ¬Reach .disabled pre.perm → ¬Reach .disabled post.perm := by
  cases kind <;> cases rel <;>
    rcases pre with ⟨(_ | _), (_ | (_ | _) | _ | _ | _ | _)⟩
  all_goals cases h
  all_goals intro hi
  all_goals first | exact id | exact fun _ => id | cases hi

@[rocq_alias simuliris.tree_borrows.steps_preserve.memory_access_protected_initialized_preserves_nondis]
theorem memory_access_protected_initialized_preserves_nondis {accessTag affectedTag : Tag}
    {pre : Item} {tr : Tree Item} {post : Item} {tr' : Tree Item}
    {kind : AccessKind} {cids : CallIdSet} {r : Range'} {z : Int} {zpre zpost : LazyPermission}
    (he : TreeContains affectedTag tr) (hd : TreeItemDetermined affectedTag pre tr)
    (_ha : TreeContains accessTag tr)
    (h : memoryAccess kind cids accessTag r tr = some tr')
    (hd' : TreeItemDetermined affectedTag post tr') (hp : ProtectorIsActive pre.iprot cids)
    (hb : itemLazyPermAtLoc pre z = zpre) (ha : itemLazyPermAtLoc post z = zpost)
    (hi : zpre.initialized = .init) :
    ¬Reach .disabled zpre.perm → ¬Reach .disabled zpost.perm := by
  subst zpre zpost
  obtain ⟨post', hs, he', hdet⟩ := apply_access_spec_per_node (fn := applyAccessPerm kind)
    (cids := cids) (r := r) (accessTag := accessTag) he hd h
  have heq := tree_determined_unify he' hdet hd'
  subst post'
  dsimp only [itemApplyAccess, permissionsApplyRange'] at hs
  option step in hs as ps : hf
  cases hs
  have spec := mem_apply_range'_spec _ _ z _ _ hf
  dsimp only [itemLazyPermAtLoc, itemLookup] at hi ⊢
  rw [decide_eq_true hp] at spec
  split at spec
  · obtain ⟨v, hv, hv'⟩ := spec
    rw [hv, Option.getD_some]
    exact apply_access_perm_protected_initialized_preserves_nondis hv' hi
  · rw [spec]
    exact id

end Simuliris.TreeBorrows
