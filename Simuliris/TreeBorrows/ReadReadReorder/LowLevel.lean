/-
Copyright (c) Iris developers and Simuliris developers
Released under the BSD 3-Clause license as described in LICENSE.
Port of simuliris/theories/tree_borrows/read_read_reorder/low_level.v at 669e5f6.
-/
module

public import Simuliris.Std.FiniteMap
public import Simuliris.Std.FiniteMapLookup
public import Simuliris.TreeBorrows.LangBase
public import Simuliris.TreeBorrows.Notation
public import Simuliris.TreeBorrows.BorSemantics
public import Simuliris.TreeBorrows.Tree
public import Simuliris.TreeBorrows.TreeLemmas
public import Simuliris.TreeBorrows.BorLemmas
public import Simuliris.TreeBorrows.StepsPreserve
public import Simuliris.TreeBorrows.Defs

/-! Sequential reordering of adjacent reads at the level of permissions, trees and events. -/

@[expose] public section

namespace Simuliris.TreeBorrows.ReadReadReorder

open GMap

variable {X : Type _}

@[rocq_alias simuliris.tree_borrows.read_read_reorder.low_level.commutes]
def Commutes (fn₁ fn₂ : X → Option X) :=
  ∀ x₀ x₁ x₂, fn₁ x₀ = some x₁ → fn₂ x₁ = some x₂ →
    ∃ x₁', fn₂ x₀ = some x₁' ∧ fn₁ x₁' = some x₂

@[rocq_alias simuliris.tree_borrows.read_read_reorder.low_level.commutes_option]
def CommutesOption (fn₁ fn₂ : Option X → Option X) :=
  ∀ x₀ x₁ x₂, fn₁ x₀ = some x₁ → fn₂ (some x₁) = some x₂ →
    ∃ x₁', fn₂ x₀ = some x₁' ∧ fn₁ (some x₁') = some x₂

@[rocq_alias simuliris.tree_borrows.read_read_reorder.low_level.persistent_if]
def PersistentIf (P : X → Prop) (fn₁ fn₂ : X → Option X) :=
  ∀ x x₁ x₂, P x → fn₁ x = some x₁ → fn₂ x = some x₂ → ∃ x', fn₂ x₁ = some x'

@[rocq_alias simuliris.tree_borrows.read_read_reorder.low_level.persistent_if_option]
def PersistentIfOption (P : Option X → Prop) (fn₁ fn₂ : Option X → Option X) :=
  ∀ x x₁ x₂, P x → fn₁ x = some x₁ → fn₂ x = some x₂ → ∃ x', fn₂ (some x₁) = some x'

@[rocq_alias simuliris.tree_borrows.read_read_reorder.low_level.apply_access_perm_read_commutes]
theorem apply_access_perm_read_commutes {rel₁ rel₂ : RelPos} {prot : Bool} :
    Commutes (applyAccessPerm .read rel₁ prot) (applyAccessPerm .read rel₂ prot) := by
  rintro ⟨i, p⟩ p₁ p₂ h₁ h₂
  cases p
  case' reserved c => cases c
  all_goals
    cases i <;> cases prot <;> cases rel₁ <;> cases h₁ <;> cases rel₂ <;> cases h₂
    all_goals exact ⟨_, rfl, rfl⟩

@[rocq_alias simuliris.tree_borrows.read_read_reorder.low_level.apply_access_perm_read_persistent]
theorem apply_access_perm_read_persistent {rel₁ rel₂ : RelPos} {prot : Bool} :
    PersistentIf LazyPermWf (applyAccessPerm .read rel₁ prot) (applyAccessPerm .read rel₂ prot) := by
  rintro ⟨i, p⟩ p₁ p₂ wf h₁ h₂
  cases p
  case' reserved c => cases c
  all_goals
    cases i <;> cases prot <;> cases rel₁ <;> cases h₁ <;> cases rel₂ <;> cases h₂
    all_goals first | exact ⟨_, rfl⟩ | cases wf rfl

@[rocq_alias simuliris.tree_borrows.read_read_reorder.low_level.mem_apply_loc_insert_ne]
theorem mem_apply_loc_insert_ne {fn : Option X → Option X} {z : Int} {m m' : GMap Loc' X} {z₀ : Int}
    (hne : z ≠ z₀) (hs : memApplyLoc fn z m = some m') (v₀ : X) :
    memApplyLoc fn z (m.insert z₀ v₀) = some (m'.insert z₀ v₀) := by
  unfold memApplyLoc at hs ⊢
  rw [lookup_insert_ne hne]
  option step in hs as v : hv
  cases hs
  rw [hv, Option.bind_some, insert_insert_ne _ _ _ hne.symm]

@[rocq_alias simuliris.tree_borrows.read_read_reorder.low_level.mem_apply_range'_insert_outside]
theorem mem_apply_range'_insert_outside {fn : Option X → Option X} {z : Int} {sz : Nat}
    {m m' : GMap Loc' X} {z₀ : Int}
    (hout : ¬Range'Contains (z, sz) z₀) (hs : memApplyLocs fn z sz m = some m') (v₀ : X) :
    memApplyLocs fn z sz (m.insert z₀ v₀) = some (m'.insert z₀ v₀) := by
  induction sz generalizing z m m' with
  | zero =>
    rw [memApplyLocs] at hs ⊢
    cases hs
    rfl
  | succ sz ih =>
    rw [memApplyLocs] at hs ⊢
    obtain ⟨m'', hf, hs⟩ := Option.bind_eq_some_iff.mp hs
    dsimp [Range'Contains, Loc'] at hout
    rw [mem_apply_loc_insert_ne (z₀ := z₀) (by omega) hf, Option.bind_some]
    exact ih (by dsimp [Range'Contains, Loc']; omega) hs

@[rocq_alias simuliris.tree_borrows.read_read_reorder.low_level.mem_apply_range'_success_condition]
theorem mem_apply_range'_success_condition {fn : Option X → Option X} {r : Range'} {m : GMap Loc' X}
    (hall : ∀ z, Range'Contains r z → (fn m[z]?).isSome) :
    ∃ m', memApplyRange' fn r m = some m' := by
  obtain ⟨z, sz⟩ := r
  unfold memApplyRange'
  induction sz generalizing z with
  | zero => exact ⟨_, rfl⟩
  | succ sz ih =>
    obtain ⟨sub, hsub⟩ := ih (z + 1) (by
      intro y hy
      apply hall
      dsimp [Range'Contains, Loc'] at hy ⊢
      omega)
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (hall z (by dsimp [Range'Contains, Loc']; omega))
    refine ⟨sub.insert z v, ?_⟩
    change memApplyLocs fn z (sz + 1) m = _
    rw [memApplyLocs, memApplyLoc, hv, Option.bind_some, Option.bind_some]
    exact mem_apply_range'_insert_outside (by dsimp [Range'Contains, Loc']; omega) hsub _

@[rocq_alias simuliris.tree_borrows.read_read_reorder.low_level.mem_apply_range'_success_specification]
theorem mem_apply_range'_success_specification {fn : Option X → Option X} {r : Range'}
    {m m' : GMap Loc' X}
    (hall : ∀ z, Range'Contains r z → ∃ x', fn m[z]? = some x' ∧ m'[z]? = some x')
    (hrest : ∀ z, ¬Range'Contains r z → m[z]? = m'[z]?) :
    memApplyRange' fn r m = some m' := by
  have hw : ∀ z, Range'Contains r z → (fn m[z]?).isSome := by
    intro z hz
    obtain ⟨v, hf, _⟩ := hall z hz
    exact Option.isSome_iff_exists.mpr ⟨v, hf⟩
  obtain ⟨m'', hs⟩ := mem_apply_range'_success_condition hw
  rw [hs]
  apply congrArg some
  apply GMap.ext
  intro z
  have spec := mem_apply_range'_spec _ _ z _ _ hs
  split at spec
  · next hz =>
    obtain ⟨v, hv, hf⟩ := spec
    obtain ⟨v', hf', hv'⟩ := hall z hz
    rw [hv, hv', ← hf, ← hf']
  · next hz => exact spec.trans (hrest z hz)

@[rocq_alias simuliris.tree_borrows.read_read_reorder.low_level.range_foreach_commutes]
theorem range_foreach_commutes (r₁ r₂ : Range') (fn₁ fn₂ : Option X → Option X)
    (hcomm : CommutesOption fn₁ fn₂) :
    Commutes (memApplyRange' fn₁ r₁) (memApplyRange' fn₂ r₂) := by
  intro m₀ m₁ m₂ hs₁ hs₂
  have hall : ∀ z, Range'Contains r₂ z → (fn₂ m₀[z]?).isSome := by
    intro z hz₂
    have h₁ := mem_apply_range'_spec _ _ z _ _ hs₁
    have h₂ := mem_apply_range'_spec _ _ z _ _ hs₂
    rw [ite_eq_left hz₂] at h₂
    obtain ⟨x₂, _, hf₂⟩ := h₂
    apply Option.isSome_iff_exists.mpr
    split at h₁
    · obtain ⟨x₁, hv₁, hf₁⟩ := h₁
      rw [hv₁] at hf₂
      obtain ⟨x', h', _⟩ := hcomm _ _ _ hf₁ hf₂
      exact ⟨x', h'⟩
    · rw [← h₁]
      exact ⟨x₂, hf₂⟩
  obtain ⟨m₁', hs₁'⟩ := mem_apply_range'_success_condition hall
  refine ⟨m₁', hs₁', mem_apply_range'_success_specification ?_ ?_⟩
  · intro z hz₁
    have h₁ := mem_apply_range'_spec _ _ z _ _ hs₁
    have h₂ := mem_apply_range'_spec _ _ z _ _ hs₂
    have h₁' := mem_apply_range'_spec _ _ z _ _ hs₁'
    rw [ite_eq_left hz₁] at h₁
    obtain ⟨x₁, hv₁, hf₁⟩ := h₁
    by_cases hz₂ : Range'Contains r₂ z
    · rw [ite_eq_left hz₂] at h₂ h₁'
      obtain ⟨x₂, hv₂, hf₂⟩ := h₂
      obtain ⟨x₁', hv₁', hf₁'⟩ := h₁'
      rw [hv₁] at hf₂
      obtain ⟨x', h', h''⟩ := hcomm _ _ _ hf₁ hf₂
      rw [hv₁', ← hf₁', h']
      exact ⟨x₂, h'', hv₂⟩
    · rw [ite_eq_right hz₂] at h₂ h₁'
      rw [h₁', h₂]
      exact ⟨x₁, hf₁, hv₁⟩
  · intro z hz₁
    have h₁ := mem_apply_range'_spec _ _ z _ _ hs₁
    have h₁' := mem_apply_range'_spec _ _ z _ _ hs₁'
    have h₂ := mem_apply_range'_spec _ _ z _ _ hs₂
    rw [ite_eq_right hz₁] at h₁
    by_cases hz₂ : Range'Contains r₂ z
    · rw [ite_eq_left hz₂] at h₂ h₁'
      obtain ⟨x₁', hv₁', hf₁'⟩ := h₁'
      obtain ⟨x₂, hv₂, hf₂⟩ := h₂
      rw [hv₁', ← hf₁', ← h₁, hf₂, hv₂]
    · rw [ite_eq_right hz₂] at h₂ h₁'
      rw [h₁', h₂, h₁]

@[rocq_alias simuliris.tree_borrows.read_read_reorder.low_level.if_some_then]
def IfSomeThen (P : X → Prop) : Option X → Prop
  | none => True
  | some x => P x

@[rocq_alias simuliris.tree_borrows.read_read_reorder.low_level.range_foreach_persistent]
theorem range_foreach_persistent (P : X → Prop) (r₁ r₂ : Range') (fn₁ fn₂ : Option X → Option X)
    (hcomm : PersistentIfOption (IfSomeThen P) fn₁ fn₂) :
    PersistentIf (fun m => ∀ i : Int, IfSomeThen P m[i]?)
      (memApplyRange' fn₁ r₁) (memApplyRange' fn₂ r₂) := by
  intro m₀ m₁ m₂ hw hs₁ hs₂
  have hall : ∀ z, Range'Contains r₂ z → (fn₂ m₁[z]?).isSome := by
    intro z hz₂
    have h₁ := mem_apply_range'_spec _ _ z _ _ hs₁
    have h₂ := mem_apply_range'_spec _ _ z _ _ hs₂
    rw [ite_eq_left hz₂] at h₂
    obtain ⟨x₂, _, hf₂⟩ := h₂
    apply Option.isSome_iff_exists.mpr
    split at h₁
    · obtain ⟨x₁, hv₁, hf₁⟩ := h₁
      rw [hv₁]
      exact hcomm _ _ _ (hw z) hf₁ hf₂
    · rw [h₁]
      exact ⟨x₂, hf₂⟩
  exact mem_apply_range'_success_condition hall

@[rocq_alias simuliris.tree_borrows.read_read_reorder.low_level.commutes_option_build]
theorem commutes_option_build {dflt : X} {fn₁ fn₂ : X → Option X} (h : Commutes fn₁ fn₂) :
    CommutesOption (fun ox => fn₁ (ox.getD dflt)) (fun ox => fn₂ (ox.getD dflt)) := by
  intro x₀ x₁ x₂ h₁ h₂
  exact h (x₀.getD dflt) x₁ x₂ h₁ h₂

@[rocq_alias simuliris.tree_borrows.read_read_reorder.low_level.persistent_if_option_build]
theorem persistent_if_option_build {dflt : X} (P : X → Prop) {fn₁ fn₂ : X → Option X}
    (h : PersistentIf P fn₁ fn₂) (hb : P dflt) :
    PersistentIfOption (IfSomeThen P) (fun ox => fn₁ (ox.getD dflt)) (fun ox => fn₂ (ox.getD dflt)) := by
  intro x₀ x₁ x₂ hw h₁ h₂
  cases x₀ with
  | some x => exact h x _ _ hw h₁ h₂
  | none => exact h dflt _ _ hb h₁ h₂

@[rocq_alias simuliris.tree_borrows.read_read_reorder.low_level.permissions_foreach_commutes]
theorem permissions_foreach_commutes (r₁ r₂ : Range') (fn₁ fn₂ : LazyPermission → Option LazyPermission)
    (dflt : LazyPermission) (h : Commutes fn₁ fn₂) :
    Commutes (permissionsApplyRange' dflt r₁ fn₁) (permissionsApplyRange' dflt r₂ fn₂) :=
  range_foreach_commutes r₁ r₂ _ _ (commutes_option_build (dflt := dflt) h)

@[rocq_alias simuliris.tree_borrows.read_read_reorder.low_level.permissions_foreach_persistent]
theorem permissions_foreach_persistent (P : LazyPermission → Prop) (r₁ r₂ : Range')
    (fn₁ fn₂ : LazyPermission → Option LazyPermission) (dflt : LazyPermission)
    (h : PersistentIf P fn₁ fn₂) (hb : P dflt) :
    PersistentIf (fun m => ∀ i : Int, IfSomeThen P m[i]?)
      (permissionsApplyRange' dflt r₁ fn₁) (permissionsApplyRange' dflt r₂ fn₂) :=
  range_foreach_persistent P r₁ r₂ _ _ (persistent_if_option_build P h hb)

@[rocq_alias simuliris.tree_borrows.read_read_reorder.low_level.item_apply_access_read_commutes]
theorem item_apply_access_read_commutes {cids : CallIdSet} {rel₁ rel₂ : RelPos} {r₁ : Range'}
    {fn₁ fn₂ : RelPos → Bool → LazyPermission → Option LazyPermission} {r₂ : Range'}
    (hcomm : ∀ prot, Commutes (fn₁ rel₁ prot) (fn₂ rel₂ prot)) :
    Commutes (itemApplyAccess fn₁ cids rel₁ r₁) (itemApplyAccess fn₂ cids rel₂ r₂) := by
  intro it₀ it₁ it₂ h₁ h₂
  dsimp only [itemApplyAccess] at h₁ h₂
  option step in h₁ as ps₁ : hs₁
  cases h₁
  option step in h₂ as ps₂ : hs₂
  cases h₂
  obtain ⟨ps', hpre, hpost⟩ := permissions_foreach_commutes r₁ r₂ _ _
    ⟨.lazy, it₀.initp⟩ (hcomm (decide (ProtectorIsActive it₀.iprot cids))) it₀.iperm ps₁ ps₂ hs₁ hs₂
  dsimp only [itemApplyAccess]
  rw [hpre, Option.bind_some]
  refine ⟨_, rfl, ?_⟩
  dsimp only
  rw [hpost]
  rfl

@[rocq_alias simuliris.tree_borrows.read_read_reorder.low_level.item_apply_access_read_persistent]
theorem item_apply_access_read_persistent {cids : CallIdSet} {rel₁ rel₂ : RelPos} {r₁ : Range'}
    {fn₁ fn₂ : RelPos → Bool → LazyPermission → Option LazyPermission} {r₂ : Range'}
    (hcomm : ∀ prot, PersistentIf LazyPermWf (fn₁ rel₁ prot) (fn₂ rel₂ prot)) :
    PersistentIf (fun it => ∃ nxtc nxtp, ItemWf it nxtc nxtp)
      (itemApplyAccess fn₁ cids rel₁ r₁) (itemApplyAccess fn₂ cids rel₂ r₂) := by
  intro it₀ it₁ it₂ hw h₁ h₂
  dsimp only [itemApplyAccess] at h₁ h₂
  option step in h₁ as ps₁ : hs₁
  cases h₁
  option step in h₂ as ps₂ : hs₂
  cases h₂
  obtain ⟨_, _, hw⟩ := hw
  have hd : LazyPermWf ⟨.lazy, it₀.initp⟩ := fun ha => (hw.defaultPermValid ha).elim
  have hinit : ∀ i : Int, IfSomeThen LazyPermWf it₀.iperm[i]? := by
    intro i
    cases he : it₀.iperm[i]? with
    | none => trivial
    | some v => exact hw.permsValid i v he
  obtain ⟨ps', hres⟩ := permissions_foreach_persistent LazyPermWf r₁ r₂ _ _
    ⟨.lazy, it₀.initp⟩ (hcomm (decide (ProtectorIsActive it₀.iprot cids))) hd
      it₀.iperm ps₁ ps₂ hinit hs₁ hs₂
  dsimp only [itemApplyAccess]
  rw [hres]
  exact ⟨_, rfl⟩

@[rocq_alias simuliris.tree_borrows.read_read_reorder.low_level.apply_access_success_condition]
theorem apply_access_success_condition {fn : RelPos → Bool → LazyPermission → Option LazyPermission}
    {cids : CallIdSet} {accessTag : Tag} {r : Range'} {tr : Tree Item}
    (hall : EveryNode (fun it =>
      (itemApplyAccess fn cids (relDec tr accessTag it.itag) r it).isSome) tr) :
    ∃ tr', treeApplyAccess fn cids accessTag r tr = some tr' := by
  apply Option.isSome_iff_exists.mp
  dsimp only [treeApplyAccess]
  rw [join_success_condition, everyNode_map]
  exact hall

@[rocq_alias simuliris.tree_borrows.read_read_reorder.low_level.join_map_commutes]
theorem join_map_commutes {fn₁ fn₂ : CallIdSet → RelPos → Range' → Item → Option Item}
    {cids : CallIdSet} {tag₁ tag₂ : Tag} {r₁ r₂ : Range'}
    (htag₁ : ∀ it it' cs rel r, fn₁ cs rel r it = some it' → it.itag = it'.itag)
    (htag₂ : ∀ it it' cs rel r, fn₂ cs rel r it = some it' → it.itag = it'.itag)
    (hcomm : ∀ rel₁ rel₂, Commutes (fn₁ cids rel₁ r₁) (fn₂ cids rel₂ r₂)) :
    ∀ orig : Tree Item, Commutes
      (fun tr => joinNodes (mapNodes (fun it => fn₁ cids (relDec orig tag₁ it.itag) r₁ it) tr))
      (fun tr => joinNodes (mapNodes (fun it => fn₂ cids (relDec orig tag₂ it.itag) r₂ it) tr)) := by
  intro orig tr₀
  induction tr₀ <;> intro tr₁ tr₂ h₁ h₂
  case empty =>
    cases h₁
    cases h₂
    exact ⟨.empty, rfl, rfl⟩
  case branch d₀ s₀ c₀ ihs ihc =>
    dsimp only at h₁ h₂ ⊢
    rw [mapNodes_branch, joinNodes] at h₁
    option step in h₁ as d₁ : hd₁
    option step in h₁ as s₁ : hs₁
    option step in h₁ as c₁ : hc₁
    cases h₁
    rw [mapNodes_branch, joinNodes] at h₂
    option step in h₂ as d₂ : hd₂
    option step in h₂ as s₂ : hs₂
    option step in h₂ as c₂ : hc₂
    cases h₂
    obtain ⟨d', hd', hd''⟩ := hcomm _ _ _ _ _ hd₁ hd₂
    obtain ⟨s', hs', hs''⟩ := ihs _ _ hs₁ hs₂
    obtain ⟨c', hc', hc''⟩ := ihc _ _ hc₁ hc₂
    dsimp only at hs' hs'' hc' hc''
    refine ⟨.branch d' s' c', ?_, ?_⟩
    · rw [mapNodes_branch, joinNodes, htag₁ _ _ _ _ _ hd₁, hd', hs', hc']
      rfl
    · rw [mapNodes_branch, joinNodes, ← htag₂ _ _ _ _ _ hd', hd'', hs'', hc'']
      rfl

@[rocq_alias simuliris.tree_borrows.read_read_reorder.low_level.join_map_persistent]
theorem join_map_persistent {fn₁ fn₂ : CallIdSet → RelPos → Range' → Item → Option Item}
    {cids : CallIdSet} {tag₁ tag₂ : Tag} {r₁ r₂ : Range'}
    (htag₁ : ∀ it it' cs rel r, fn₁ cs rel r it = some it' → it.itag = it'.itag)
    (_htag₂ : ∀ it it' cs rel r, fn₂ cs rel r it = some it' → it.itag = it'.itag)
    (hcomm : ∀ rel₁ rel₂, PersistentIf (fun it => ∃ nxtp nxtc, ItemWf it nxtp nxtc)
      (fn₁ cids rel₁ r₁) (fn₂ cids rel₂ r₂)) :
    ∀ orig : Tree Item, PersistentIf (fun tr => ∃ nxtp nxtc, TreeItemsCompatNexts tr nxtp nxtc)
      (fun tr => joinNodes (mapNodes (fun it => fn₁ cids (relDec orig tag₁ it.itag) r₁ it) tr))
      (fun tr => joinNodes (mapNodes (fun it => fn₂ cids (relDec orig tag₂ it.itag) r₂ it) tr)) := by
  rintro orig tr₀ tr₁ tr₂ ⟨nxtp, nxtc, hw⟩
  revert tr₁ tr₂
  induction tr₀ <;> intro tr₁ tr₂ h₁ h₂
  case empty =>
    cases h₁
    cases h₂
    exact ⟨.empty, rfl⟩
  case branch d₀ s₀ c₀ ihs ihc =>
    dsimp only at h₁ h₂ ⊢
    rw [mapNodes_branch, joinNodes] at h₁
    option step in h₁ as d₁ : hd₁
    option step in h₁ as s₁ : hs₁
    option step in h₁ as c₁ : hc₁
    cases h₁
    rw [mapNodes_branch, joinNodes] at h₂
    option step in h₂ as d₂ : hd₂
    option step in h₂ as s₂ : hs₂
    option step in h₂ as c₂ : hc₂
    cases h₂
    obtain ⟨hd, hs, hc⟩ := hw
    obtain ⟨d', hd'⟩ := hcomm _ _ _ _ _ ⟨nxtp, nxtc, hd⟩ hd₁ hd₂
    obtain ⟨s', hs'⟩ := ihs hs _ _ hs₁ hs₂
    obtain ⟨c', hc'⟩ := ihc hc _ _ hc₁ hc₂
    dsimp only at hs' hc'
    refine ⟨.branch d' s' c', ?_⟩
    rw [mapNodes_branch, joinNodes, ← htag₁ _ _ _ _ _ hd₁, hd', hs', hc']
    rfl

@[rocq_alias simuliris.tree_borrows.read_read_reorder.low_level.tree_apply_access_only_cares_about_rel]
theorem tree_apply_access_only_cares_about_rel {tr : Tree Item}
    {fn : CallIdSet → RelPos → Range' → Item → Option Item} {cids : CallIdSet}
    {accessTag : Tag} {r : Range'} {tr₁ tr₂ : Tree Item}
    (h : ∀ t t', ParentChildIn t t' tr₁ ↔ ParentChildIn t t' tr₂)
    (hi : ∀ t t', ImmediateParentChildIn t t' tr₁ ↔ ImmediateParentChildIn t t' tr₂) :
    joinNodes (mapNodes (fun it => fn cids (relDec tr₁ accessTag it.itag) r it) tr) =
      joinNodes (mapNodes (fun it => fn cids (relDec tr₂ accessTag it.itag) r it) tr) := by
  induction tr with
  | empty => rfl
  | branch d s c ihs ihc =>
    rw [mapNodes_branch, mapNodes_branch, joinNodes, joinNodes, ihs, ihc]
    simp only [relDec, h, hi]

@[rocq_alias simuliris.tree_borrows.read_read_reorder.low_level.tree_apply_access_commutes]
theorem tree_apply_access_commutes {fn₁ fn₂ : RelPos → Bool → LazyPermission → Option LazyPermission}
    {cids : CallIdSet} {tag₁ tag₂ : Tag} {r₁ r₂ : Range'}
    (hcomm : ∀ rel₁ rel₂, Commutes (itemApplyAccess fn₁ cids rel₁ r₁) (itemApplyAccess fn₂ cids rel₂ r₂)) :
    Commutes (fun tr => treeApplyAccess fn₁ cids tag₁ r₁ tr)
      (fun tr => treeApplyAccess fn₂ cids tag₂ r₂ tr) := by
  intro tr₀ tr₁ tr₂ h₁ h₂
  dsimp only [treeApplyAccess] at h₁ h₂ ⊢
  have htag₁ : ∀ it it' cs rel r, itemApplyAccess fn₁ cs rel r it = some it' → it.itag = it'.itag :=
    fun it it' _ _ _ h => (item_apply_access_preserves_metadata it it' h).1
  have htag₂ : ∀ it it' cs rel r, itemApplyAccess fn₂ cs rel r it = some it' → it.itag = it'.itag :=
    fun it it' _ _ _ h => (item_apply_access_preserves_metadata it it' h).1
  rw [tree_apply_access_only_cares_about_rel (fn := itemApplyAccess fn₂) (tr₂ := tr₀)
    (fun _ _ => (join_map_eqv_rel (fun x y => htag₁ x y _ _ _) h₁).symm)
    (fun _ _ => (join_map_eqv_imm_rel (fun x y => htag₁ x y _ _ _) h₁).symm)] at h₂
  obtain ⟨tr', h', h''⟩ := join_map_commutes (tag₁ := tag₁) (tag₂ := tag₂)
    htag₁ htag₂ hcomm tr₀ tr₀ tr₁ tr₂ h₁ h₂
  refine ⟨tr', h', ?_⟩
  dsimp only at h' h''
  rw [tree_apply_access_only_cares_about_rel (fn := itemApplyAccess fn₁) (tr₂ := tr')
    (fun _ _ => join_map_eqv_rel (fun x y => htag₂ x y _ _ _) h')
    (fun _ _ => join_map_eqv_imm_rel (fun x y => htag₂ x y _ _ _) h')] at h''
  exact h''

@[rocq_alias simuliris.tree_borrows.read_read_reorder.low_level.tree_apply_access_persistent]
theorem tree_apply_access_persistent {fn₁ fn₂ : RelPos → Bool → LazyPermission → Option LazyPermission}
    {cids : CallIdSet} {tag₁ tag₂ : Tag} {r₁ r₂ : Range'}
    (hcomm : ∀ rel₁ rel₂, PersistentIf (fun it => ∃ nxtp nxtc, ItemWf it nxtp nxtc)
      (itemApplyAccess fn₁ cids rel₁ r₁) (itemApplyAccess fn₂ cids rel₂ r₂)) :
    PersistentIf (fun tr => ∃ nxtp nxtc, TreeItemsCompatNexts tr nxtp nxtc)
      (fun tr => treeApplyAccess fn₁ cids tag₁ r₁ tr) (fun tr => treeApplyAccess fn₂ cids tag₂ r₂ tr) := by
  intro tr₀ tr₁ tr₂ hw h₁ h₂
  dsimp only [treeApplyAccess] at h₁ h₂ ⊢
  have htag₁ : ∀ it it' cs rel r, itemApplyAccess fn₁ cs rel r it = some it' → it.itag = it'.itag :=
    fun it it' _ _ _ h => (item_apply_access_preserves_metadata it it' h).1
  have htag₂ : ∀ it it' cs rel r, itemApplyAccess fn₂ cs rel r it = some it' → it.itag = it'.itag :=
    fun it it' _ _ _ h => (item_apply_access_preserves_metadata it it' h).1
  have hrel : ∀ t t', ParentChildIn t t' tr₀ ↔ ParentChildIn t t' tr₁ :=
    fun _ _ => join_map_eqv_rel (fun x y => htag₁ x y _ _ _) h₁
  have himm : ∀ t t', ImmediateParentChildIn t t' tr₀ ↔ ImmediateParentChildIn t t' tr₁ :=
    fun _ _ => join_map_eqv_imm_rel (fun x y => htag₁ x y _ _ _) h₁
  rw [tree_apply_access_only_cares_about_rel (fn := itemApplyAccess fn₁) hrel himm] at h₁
  rw [tree_apply_access_only_cares_about_rel (fn := itemApplyAccess fn₂) hrel himm] at h₂
  exact join_map_persistent (tag₁ := tag₁) (tag₂ := tag₂) htag₁ htag₂ hcomm tr₁ tr₀ tr₁ tr₂ hw h₁ h₂

@[rocq_alias simuliris.tree_borrows.read_read_reorder.low_level.memory_access_read_commutes]
theorem memory_access_read_commutes {cids : CallIdSet} {tag₁ tag₂ : Tag} {r₁ r₂ : Range'} :
    Commutes (memoryAccess .read cids tag₁ r₁) (memoryAccess .read cids tag₂ r₂) := by
  apply tree_apply_access_commutes
  intro rel₁ rel₂
  apply item_apply_access_read_commutes
  intro prot
  exact apply_access_perm_read_commutes

@[rocq_alias simuliris.tree_borrows.read_read_reorder.low_level.memory_access_read_persistent]
theorem memory_access_read_persistent {cids : CallIdSet} {tag₁ tag₂ : Tag} {r₁ r₂ : Range'} :
    PersistentIf (fun tr => ∃ nxtp nxtc, TreeItemsCompatNexts tr nxtp nxtc)
      (memoryAccess .read cids tag₁ r₁) (memoryAccess .read cids tag₂ r₂) := by
  apply tree_apply_access_persistent
  intro rel₁ rel₂
  apply item_apply_access_read_persistent
  intro prot
  exact apply_access_perm_read_persistent

@[rocq_alias simuliris.tree_borrows.read_read_reorder.low_level.apply_within_trees_commutes]
theorem apply_within_trees_commutes {fn₁ fn₂ : Tree Item → Option (Tree Item)} {a₁ a₂ : Block}
    (hcomm : Commutes fn₁ fn₂) :
    Commutes (applyWithinTrees fn₁ a₁) (applyWithinTrees fn₂ a₂) := by
  intro trs₀ trs₁ trs₂ h₁ h₂
  unfold applyWithinTrees at h₁ h₂ ⊢
  obtain ⟨tr₀, hl₀, h₁⟩ := Option.bind_eq_some_iff.mp h₁
  obtain ⟨tr₁, hf₁, h₁⟩ := Option.bind_eq_some_iff.mp h₁
  cases h₁
  obtain ⟨tr₁b, hl₁, h₂⟩ := Option.bind_eq_some_iff.mp h₂
  obtain ⟨tr₂, hf₂, h₂⟩ := Option.bind_eq_some_iff.mp h₂
  cases h₂
  by_cases he : a₁ = a₂
  · subst a₂
    rw [Std.ExtTreeMap.getElem?_insert_self] at hl₁
    cases hl₁
    obtain ⟨tr', h', h''⟩ := hcomm _ _ _ hf₁ hf₂
    refine ⟨trs₀.insert a₁ tr', ?_, ?_⟩
    · rw [hl₀, Option.bind_some, h']
      rfl
    · rw [Std.ExtTreeMap.getElem?_insert_self, Option.bind_some, h'', Option.bind_some,
        insert_insert_same, insert_insert_same]
  · rw [lookup_insert_ne (Ne.symm he)] at hl₁
    refine ⟨trs₀.insert a₂ tr₂, ?_, ?_⟩
    · rw [hl₁, Option.bind_some, hf₂]
      rfl
    · rw [lookup_insert_ne he, hl₀, Option.bind_some, hf₁, Option.bind_some,
        insert_insert_ne _ _ _ (Ne.symm he)]

@[rocq_alias simuliris.tree_borrows.read_read_reorder.low_level.apply_within_trees_persistent]
theorem apply_within_trees_persistent {fn₁ fn₂ : Tree Item → Option (Tree Item)} {a₁ a₂ : Block}
    (hcomm : PersistentIf (fun tr => ∃ nxtp nxtc, TreeItemsCompatNexts tr nxtp nxtc) fn₁ fn₂) :
    PersistentIf (fun trs => ∃ nxtp nxtc, TreesCompatNexts trs nxtp nxtc)
      (applyWithinTrees fn₁ a₁) (applyWithinTrees fn₂ a₂) := by
  rintro trs₀ trs₁ trs₂ ⟨nxtp, nxtc, hw⟩ h₁ h₂
  unfold applyWithinTrees at h₁ h₂ ⊢
  obtain ⟨tr₀, hl₀, h₁⟩ := Option.bind_eq_some_iff.mp h₁
  obtain ⟨tr₁, hf₁, h₁⟩ := Option.bind_eq_some_iff.mp h₁
  cases h₁
  obtain ⟨tr₁b, hl₁, h₂⟩ := Option.bind_eq_some_iff.mp h₂
  obtain ⟨tr₂, hf₂, h₂⟩ := Option.bind_eq_some_iff.mp h₂
  cases h₂
  have hw₀ := hw a₁ tr₀ hl₀
  by_cases he : a₁ = a₂
  · subst a₂
    rw [hl₀] at hl₁
    cases hl₁
    obtain ⟨tr', h'⟩ := hcomm _ _ _ ⟨nxtp, nxtc, hw₀⟩ hf₁ hf₂
    rw [Std.ExtTreeMap.getElem?_insert_self, Option.bind_some, h']
    exact ⟨_, rfl⟩
  · rw [lookup_insert_ne (Ne.symm he), hl₁, Option.bind_some, hf₂]
    exact ⟨_, rfl⟩

@[rocq_alias simuliris.tree_borrows.read_read_reorder.low_level.apply_read_within_trees_commutes]
theorem apply_read_within_trees_commutes {cids : CallIdSet} {tg₁ : Tag} {r₁ : Range'} {a₁ : Block}
    {tg₂ : Tag} {r₂ : Range'} {a₂ : Block} :
    Commutes (applyWithinTrees (memoryAccess .read cids tg₁ r₁) a₁)
      (applyWithinTrees (memoryAccess .read cids tg₂ r₂) a₂) :=
  apply_within_trees_commutes memory_access_read_commutes

@[rocq_alias simuliris.tree_borrows.read_read_reorder.low_level.apply_read_within_trees_persistent]
theorem apply_read_within_trees_persistent {cids : CallIdSet} {tg₁ : Tag} {r₁ : Range'} {a₁ : Block}
    {tg₂ : Tag} {r₂ : Range'} {a₂ : Block} :
    PersistentIf (fun trs => ∃ nxtp nxtc, TreesCompatNexts trs nxtp nxtc)
      (applyWithinTrees (memoryAccess .read cids tg₁ r₁) a₁)
      (applyWithinTrees (memoryAccess .read cids tg₂ r₂) a₂) :=
  apply_within_trees_persistent memory_access_read_persistent

@[rocq_alias simuliris.tree_borrows.read_read_reorder.low_level.read_failure_preserved]
theorem read_failure_preserved {cids : CallIdSet} {tg₁ : Tag} {r₁ : Range'} {a₁ : Block}
    {tg₂ : Tag} {r₂ : Range'} {a₂ : Block} {trs₀ trs₁ : Trees}
    (hw : ∃ nxtp nxtc, TreesCompatNexts trs₀ nxtp nxtc)
    (h₁ : applyWithinTrees (memoryAccess .read cids tg₁ r₁) a₁ trs₀ = some trs₁) :
    applyWithinTrees (memoryAccess .read cids tg₂ r₂) a₂ trs₀ = none ↔
      applyWithinTrees (memoryAccess .read cids tg₂ r₂) a₂ trs₁ = none := by
  constructor
  · intro hf
    cases h : applyWithinTrees (memoryAccess .read cids tg₂ r₂) a₂ trs₁ with
    | none => rfl
    | some trs =>
      obtain ⟨_, h', _⟩ := apply_read_within_trees_commutes _ _ _ h₁ h
      rw [h'] at hf
      contradiction
  · intro hf
    cases h : applyWithinTrees (memoryAccess .read cids tg₂ r₂) a₂ trs₀ with
    | none => rfl
    | some trs =>
      obtain ⟨_, h'⟩ := apply_read_within_trees_persistent _ _ _ hw h₁ h
      rw [h'] at hf
      contradiction

@[rocq_alias simuliris.tree_borrows.read_read_reorder.low_level.apply_read_within_trees_same_tags]
theorem apply_read_within_trees_same_tags {tg : Tag} {trs trs' : Trees} {cids : CallIdSet}
    {tg' : Tag} {r : Range'} {blk blk' : Block}
    (ha : applyWithinTrees (memoryAccess .read cids tg' r) blk' trs = some trs') :
    TreesContain tg trs blk ↔ TreesContain tg trs' blk := by
  unfold applyWithinTrees at ha
  obtain ⟨tr, hl, ha⟩ := Option.bind_eq_some_iff.mp ha
  obtain ⟨tr', hf, ha⟩ := Option.bind_eq_some_iff.mp ha
  cases ha
  unfold TreesContain TreesAtBlock
  by_cases he : blk = blk'
  · subst blk
    rw [Std.ExtTreeMap.getElem?_insert_self, hl]
    exact access_preserves_tags hf
  · rw [lookup_insert_ne he]

@[rocq_alias simuliris.tree_borrows.read_read_reorder.low_level.CopyEvt_commutes]
theorem copyEvt_commutes {trs₀ : Trees} {cids₀ : CallIdSet} {nxtp₀ : Nat} {nxtc₀ : CallId}
    {a₁ : Block} {tg₁ : Tag} {r₁ : Range'} {v₁ : Value}
    {trs₁ : Trees} {cids₁ : CallIdSet} {nxtp₁ : Nat} {nxtc₁ : CallId}
    {a₂ : Block} {tg₂ : Tag} {r₂ : Range'} {v₂ : Value}
    {trs₂ : Trees} {cids₂ : CallIdSet} {nxtp₂ : Nat} {nxtc₂ : CallId}
    (h₁ : BorStep trs₀ cids₀ nxtp₀ nxtc₀ (.copy a₁ tg₁ r₁ v₁) trs₁ cids₁ nxtp₁ nxtc₁)
    (h₂ : BorStep trs₁ cids₁ nxtp₁ nxtc₁ (.copy a₂ tg₂ r₂ v₂) trs₂ cids₂ nxtp₂ nxtc₂) :
    ∃ trs' cids' nxtp' nxtc',
      BorStep trs₀ cids₀ nxtp₀ nxtc₀ (.copy a₂ tg₂ r₂ v₂) trs' cids' nxtp' nxtc' ∧
      BorStep trs' cids' nxtp' nxtc' (.copy a₁ tg₁ r₁ v₁) trs₂ cids₂ nxtp₂ nxtc₂ := by
  cases h₁ with
  | copy _ _ _ _ _ hex₁ ha₁ hsz₁ =>
    cases h₂ with
    | copy _ _ _ _ _ hex₂ ha₂ hsz₂ =>
      obtain ⟨trs', ha₂', ha₁'⟩ := apply_read_within_trees_commutes _ _ _ ha₁ ha₂
      refine ⟨trs', _, _, _, .copy _ _ _ _ _ ?_ ha₂' hsz₂, .copy _ _ _ _ _ ?_ ha₁' hsz₁⟩
      · rw [apply_read_within_trees_same_tags ha₂', apply_read_within_trees_same_tags ha₁',
          ← apply_read_within_trees_same_tags ha₂]
        exact hex₂
      · rw [apply_read_within_trees_same_tags ha₁', ← apply_read_within_trees_same_tags ha₂,
          ← apply_read_within_trees_same_tags ha₁]
        exact hex₁
    | zeroCopy _ _ _ _ hsz₂ =>
      exact ⟨_, _, _, _, .zeroCopy _ _ _ _ hsz₂, .copy _ _ _ _ _ hex₁ ha₁ hsz₁⟩
  | zeroCopy _ _ _ _ hsz₁ =>
    cases h₂ with
    | copy _ _ _ _ _ hex₂ ha₂ hsz₂ =>
      exact ⟨_, _, _, _, .copy _ _ _ _ _ hex₂ ha₂ hsz₂, .zeroCopy _ _ _ _ hsz₁⟩
    | zeroCopy _ _ _ _ hsz₂ =>
      exact ⟨_, _, _, _, .zeroCopy _ _ _ _ hsz₂, .zeroCopy _ _ _ _ hsz₁⟩

@[rocq_alias simuliris.tree_borrows.read_read_reorder.low_level.bor_steps_CopyEvt_commutes]
theorem bor_steps_copyEvt_commutes {trs₀ : Trees} {cids₀ : CallIdSet} {nxtp₀ : Nat} {nxtc₀ : CallId}
    {a₁ : Block} {tg₁ : Tag} {r₁ : Range'} {v₁ : Value}
    {a₂ : Block} {tg₂ : Tag} {r₂ : Range'} {v₂ : Value}
    {trs₂ : Trees} {cids₂ : CallIdSet} {nxtp₂ : Nat} {nxtc₂ : CallId}
    (hs : BorSteps trs₀ cids₀ nxtp₀ nxtc₀ [.copy a₁ tg₁ r₁ v₁, .copy a₂ tg₂ r₂ v₂]
      trs₂ cids₂ nxtp₂ nxtc₂) :
    BorSteps trs₀ cids₀ nxtp₀ nxtc₀ [.copy a₂ tg₂ r₂ v₂, .copy a₁ tg₁ r₁ v₁]
      trs₂ cids₂ nxtp₂ nxtc₂ := by
  cases hs with
  | more _ _ _ _ _ _ _ _ _ _ h₁ h =>
    cases h with
    | more _ _ _ _ _ _ _ _ _ _ h₂ h =>
      cases h
      obtain ⟨_, _, _, _, h₂', h₁'⟩ := copyEvt_commutes h₁ h₂
      exact .more _ _ _ _ _ _ _ _ _ _ h₂' (.more _ _ _ _ _ _ _ _ _ _ h₁' .done)

end Simuliris.TreeBorrows.ReadReadReorder
