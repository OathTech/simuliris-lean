/-
Copyright (c) Iris developers and Simuliris developers
Released under the BSD 3-Clause license as described in LICENSE.
Port of simuliris/theories/tree_borrows/trees_equal/trees_equal_base.v at 669e5f6.
-/
module

public import Iris.ProofMode
public import Simuliris.BaseLogic.GenSimProg
public import Simuliris.Simulation.Slsls
public import Simuliris.Simulation.GenLogRel
public import Simuliris.TreeBorrows.Defs
public import Simuliris.TreeBorrows.StepsWf
public import Simuliris.TreeBorrows.TreesEqual.DisabledInPractice

import Iris.BI.Lib.Fractional
import Iris.Instances.Lib.GhostMap
import Simuliris.Simulation.Lifting
import Simuliris.TreeBorrows.TkmapView
import Simuliris.TreeBorrows.StepsProgress

/-! Directional equality of trees up to a set of active calls. -/

@[expose] public section

namespace Simuliris.TreeBorrows

open GMap

@[rocq_alias simuliris.tree_borrows.trees_equal.trees_equal_base.tag_valid]
def TagValid (upper n : Tag) : Prop := n < upper

@[rocq_alias simuliris.tree_borrows.trees_equal.trees_equal_base.tag_valid_mono]
theorem tag_valid_mono (upper₁ upper₂ n₁ n₂ : Tag) (h : TagValid upper₁ n₁)
    (hu : upper₁ ≤ upper₂) (hn : n₂ ≤ n₁) : TagValid upper₂ n₂ := by
  exact Nat.lt_of_le_of_lt hn (Nat.lt_of_lt_of_le h hu)

section Utils
variable (C : CallIdSet)

@[rocq_alias simuliris.tree_borrows.trees_equal.trees_equal_base.direction]
inductive Direction where
  | forwards
  | backwards

attribute [rocq_alias simuliris.tree_borrows.trees_equal.trees_equal_base.Forwards] Direction.forwards
attribute [rocq_alias simuliris.tree_borrows.trees_equal.trees_equal_base.Backwards] Direction.backwards

@[rocq_alias simuliris.tree_borrows.trees_equal.trees_equal_base.pseudo_conflicted]
inductive PseudoConflicted (tr : Tree Item) (tg : Tag) (l : Int) : ResConflicted → Prop where
  | conflicted : PseudoConflicted tr tg l .conflicted
  | cousinInit (tgCous : Tag) (itCous : Item)
      (hr : relDec tr tg tgCous = .foreign .cousin)
      (hl : TreeLookup tr tgCous itCous)
      (hp : ProtectorIsActive itCous.iprot C)
      (hd : (itemLookup itCous l).perm ≠ .disabled)
      (hi : (itemLookup itCous l).initialized = .init)
      (hc : (itemLookup itCous l).perm ≠ .cell) :
      PseudoConflicted tr tg l .activable

attribute [rocq_alias simuliris.tree_borrows.trees_equal.trees_equal_base.pseudo_conflicted_conflicted] PseudoConflicted.conflicted
attribute [rocq_alias simuliris.tree_borrows.trees_equal.trees_equal_base.pseudo_conflicted_cousin_init] PseudoConflicted.cousinInit

@[rocq_alias simuliris.tree_borrows.trees_equal.trees_equal_base.parent_has_perm]
inductive ParentHasPerm (p : Permission) (tr : Tree Item) (tg witness : Tag) (l : Int) : Prop where
  | mk (itWitness : Item) (inclusive : ChildRelPos)
      (hr : relDec tr tg witness = .child inclusive)
      (hl : TreeLookup tr witness itWitness)
      (hp : (itemLookup itWitness l).perm = p)
      (hi : (itemLookup itWitness l).initialized = .init) :
      ParentHasPerm p tr tg witness l

attribute [rocq_alias simuliris.tree_borrows.trees_equal.trees_equal_base.mk_parent_has_perm] ParentHasPerm.mk

@[rocq_alias simuliris.tree_borrows.trees_equal.trees_equal_base.frozen_in_practice]
def FrozenInPractice := ParentHasPerm .frozen

@[rocq_alias simuliris.tree_borrows.trees_equal.trees_equal_base.one_sided_sim]
inductive OneSidedSim : Prop → Permission → Permission → Prop where
  | active (isprot : Prop) (h : ¬isprot) : OneSidedSim isprot .frozen .active
  | resConfl (isprot : Prop) (h : isprot) :
      OneSidedSim isprot (.reserved .conflicted) (.reserved .activable)

attribute [rocq_alias simuliris.tree_borrows.trees_equal.trees_equal_base.one_sided_sim_active] OneSidedSim.active
attribute [rocq_alias simuliris.tree_borrows.trees_equal.trees_equal_base.one_sided_sim_res_confl] OneSidedSim.resConfl

@[rocq_alias simuliris.tree_borrows.trees_equal.trees_equal_base.directional_simulation]
def DirectionalSimulation (d : Direction) (isprot : Prop) (p₁ p₂ : Permission) : Prop :=
  match d with
  | .forwards => OneSidedSim isprot p₁ p₂
  | .backwards => OneSidedSim isprot p₂ p₁

@[rocq_alias simuliris.tree_borrows.trees_equal.trees_equal_base.perm_eq_up_to_C]
inductive PermEqUpToC (tr₁ tr₂ : Tree Item) (tg : Tag) (l : Int) (cid : Option Protector)
    (d : Direction) : LazyPermission → LazyPermission → Prop where
  | refl (p) : PermEqUpToC tr₁ tr₂ tg l cid d p p
  | pseudo (ini confl₁ confl₂)
      (hp : ProtectorIsActive cid C)
      (h₁ : PseudoConflicted C tr₁ tg l confl₁) (h₂ : PseudoConflicted C tr₂ tg l confl₂) :
      PermEqUpToC tr₁ tr₂ tg l cid d ⟨ini, .reserved confl₁⟩ ⟨ini, .reserved confl₂⟩
  | pseudoPostProt (ini confl₁ confl₂) (hp : ¬ProtectorIsActive cid C) :
      PermEqUpToC tr₁ tr₂ tg l cid d ⟨ini, .reserved confl₁⟩ ⟨ini, .reserved confl₂⟩
  | pseudoDisabled (p₁ p₂)
      (h₁ : PseudoDisabled C tr₁ tg l p₁ cid) (h₂ : PseudoDisabled C tr₂ tg l p₂ cid) :
      PermEqUpToC tr₁ tr₂ tg l cid d ⟨.lazy, p₁⟩ ⟨.lazy, p₂⟩
  | disabledParent (witnessTg : Tag) (p p' : LazyPermission)
      (h₁ : DisabledInPractice C tr₁ tg witnessTg l)
      (h₂ : DisabledInPractice C tr₂ tg witnessTg l)
      (hi : p.initialized = p'.initialized) (hc : p.perm = .cell ↔ p'.perm = .cell) :
      PermEqUpToC tr₁ tr₂ tg l cid d p p'
  | frozenParent (ini confl₁ confl₂ witnessTg)
      (h : FrozenInPractice (match d with | .forwards => tr₁ | _ => tr₂) tg witnessTg l) :
      PermEqUpToC tr₁ tr₂ tg l cid d ⟨ini, .reserved confl₁⟩ ⟨ini, .reserved confl₂⟩
  | directional (p₁ p₂ ini)
      (h : DirectionalSimulation d (ProtectorIsActive cid C) p₁ p₂) :
      PermEqUpToC tr₁ tr₂ tg l cid d ⟨ini, p₁⟩ ⟨ini, p₂⟩

attribute [rocq_alias simuliris.tree_borrows.trees_equal.trees_equal_base.perm_eq_up_to_C_refl] PermEqUpToC.refl
attribute [rocq_alias simuliris.tree_borrows.trees_equal.trees_equal_base.perm_eq_up_to_C_pseudo] PermEqUpToC.pseudo
attribute [rocq_alias simuliris.tree_borrows.trees_equal.trees_equal_base.perm_eq_up_to_C_pseudo_post_prot] PermEqUpToC.pseudoPostProt
attribute [rocq_alias simuliris.tree_borrows.trees_equal.trees_equal_base.perm_eq_up_to_C_pseudo_disabled] PermEqUpToC.pseudoDisabled
attribute [rocq_alias simuliris.tree_borrows.trees_equal.trees_equal_base.perm_eq_up_to_C_disabled_parent] PermEqUpToC.disabledParent
attribute [rocq_alias simuliris.tree_borrows.trees_equal.trees_equal_base.perm_eq_up_to_C_frozen_parent] PermEqUpToC.frozenParent
attribute [rocq_alias simuliris.tree_borrows.trees_equal.trees_equal_base.perm_eq_up_to_C_directional] PermEqUpToC.directional

@[rocq_alias simuliris.tree_borrows.trees_equal.trees_equal_base.loc_eq_up_to_C]
def LocEqUpToC (tr₁ tr₂ : Tree Item) (tg : Tag) (d : Direction) (it₁ it₂ : Item) (l : Int) :=
  it₁.iprot = it₂.iprot ∧
    PermEqUpToC C tr₁ tr₂ tg l it₁.iprot d (itemLookup it₁ l) (itemLookup it₂ l)

@[rocq_alias simuliris.tree_borrows.trees_equal.trees_equal_base.item_eq_up_to_C]
def ItemEqUpToC (tr₁ tr₂ : Tree Item) (tg : Tag) (d : Direction) (it₁ it₂ : Item) :=
  ∀ l, LocEqUpToC C tr₁ tr₂ tg d it₁ it₂ l

@[rocq_alias simuliris.tree_borrows.trees_equal.trees_equal_base.tree_equal]
def TreeEqual (d : Direction) (tr₁ tr₂ : Tree Item) :=
  (∀ tg, TreeContains tg tr₁ ↔ TreeContains tg tr₂) ∧
  (∀ tg tg', relDec tr₁ tg tg' = relDec tr₂ tg tg') ∧
  (∀ tg, TreeContains tg tr₁ → ∃ it₁ it₂,
    TreeLookup tr₁ tg it₁ ∧ TreeLookup tr₂ tg it₂ ∧ ItemEqUpToC C tr₁ tr₂ tg d it₁ it₂)

@[rocq_alias simuliris.tree_borrows.trees_equal.trees_equal_base.trees_equal]
def TreesEqual (d : Direction) (t₁ t₂ : Trees) :=
  ∀ blk : Block, Option.Rel (TreeEqual C d) t₁[blk]? t₂[blk]?

@[rocq_alias simuliris.tree_borrows.trees_equal.trees_equal_base.loc_eq_up_to_C_reflexive]
theorem loc_eq_up_to_C_reflexive {d tr₁ tr₂ tg it l} : LocEqUpToC C tr₁ tr₂ tg d it it l :=
  ⟨rfl, .refl _⟩

@[rocq_alias simuliris.tree_borrows.trees_equal.trees_equal_base.item_eq_up_to_C_reflexive]
theorem item_eq_up_to_C_reflexive {d tr₁ tr₂ tg it} : ItemEqUpToC C tr₁ tr₂ tg d it it :=
  fun _ => loc_eq_up_to_C_reflexive C

@[rocq_alias simuliris.tree_borrows.trees_equal.trees_equal_base.tree_equal_reflexive]
theorem tree_equal_reflexive (d : Direction) (tr : Tree Item)
    (hu : ∀ tg, TreeContains tg tr → ∃ it, TreeItemDetermined tg it tr) : TreeEqual C d tr tr := by
  refine ⟨fun _ => .rfl, fun _ _ => rfl, ?_⟩
  intro t ht
  obtain ⟨it, hi⟩ := hu t ht
  exact ⟨it, it, ⟨ht, hi⟩, ⟨ht, hi⟩, item_eq_up_to_C_reflexive C⟩

@[rocq_alias simuliris.tree_borrows.trees_equal.trees_equal_base.trees_equal_reflexive]
theorem trees_equal_reflexive (d : Direction) (trs : Trees)
    (hu : ∀ (blk : Block) tr tg, trs[blk]? = some tr → TreeContains tg tr → ∃ it, TreeItemDetermined tg it tr) :
    TreesEqual C d trs trs := by
  intro blk
  cases h : trs[blk]? with
  | none => exact .none
  | some tr => exact .some (tree_equal_reflexive C d tr fun tg => hu blk tr tg h)

@[rocq_alias simuliris.tree_borrows.trees_equal.trees_equal_base.trees_equal_same_tags]
theorem trees_equal_same_tags (d : Direction) (trs₁ trs₂ : Trees) (tg : Tag) (blk : Block)
    (he : TreesEqual C d trs₁ trs₂) : TreesContain tg trs₁ blk ↔ TreesContain tg trs₂ blk := by
  unfold TreesContain TreesAtBlock
  have he' := he blk
  generalize trs₁[blk]? = x, trs₂[blk]? = y at he' ⊢
  cases he' with
  | some h => exact h.1 tg
  | none => rfl

@[rocq_alias simuliris.tree_borrows.trees_equal.trees_equal_base.trees_equal_empty]
theorem trees_equal_empty (d : Direction) : TreesEqual C d ∅ ∅ :=
  trees_equal_reflexive C d ∅ (by intro blk tr tg h; simp at h)

@[rocq_alias simuliris.tree_borrows.trees_equal.trees_equal_base.direction_flip]
def directionFlip : Direction → Direction
  | .forwards => .backwards
  | .backwards => .forwards

@[rocq_alias simuliris.tree_borrows.trees_equal.trees_equal_base.direction_flip_inv]
theorem direction_flip_inv (d : Direction) : directionFlip (directionFlip d) = d := by
  cases d <;> rfl

@[rocq_alias simuliris.tree_borrows.trees_equal.trees_equal_base.perm_eq_up_to_C_sym]
theorem perm_eq_up_to_C_sym {d tr₁ tr₂ tg l cid perm₁ perm₂}
    (he : PermEqUpToC C tr₁ tr₂ tg l cid d perm₁ perm₂) :
    PermEqUpToC C tr₂ tr₁ tg l cid (directionFlip d) perm₂ perm₁ := by
  cases he with
  | refl => exact .refl _
  | pseudo _ _ _ hp h₁ h₂ => exact .pseudo _ _ _ hp h₂ h₁
  | pseudoPostProt _ _ _ hp => exact .pseudoPostProt _ _ _ hp
  | pseudoDisabled _ _ h₁ h₂ => exact .pseudoDisabled _ _ h₂ h₁
  | disabledParent w _ _ h₁ h₂ hi hc => exact .disabledParent w _ _ h₂ h₁ hi.symm hc.symm
  | frozenParent _ _ _ w h => exact .frozenParent _ _ _ w (by cases d <;> exact h)
  | directional _ _ _ h => exact .directional _ _ _ (by cases d <;> exact h)

@[rocq_alias simuliris.tree_borrows.trees_equal.trees_equal_base.loc_eq_up_to_C_sym]
theorem loc_eq_up_to_C_sym {d tr₁ tr₂ tg it₁ it₂ l}
    (he : LocEqUpToC C tr₁ tr₂ tg d it₁ it₂ l) :
    LocEqUpToC C tr₂ tr₁ tg (directionFlip d) it₂ it₁ l := by
  obtain ⟨hp, he⟩ := he
  refine ⟨hp.symm, perm_eq_up_to_C_sym C ?_⟩
  rw [← hp]
  exact he

@[rocq_alias simuliris.tree_borrows.trees_equal.trees_equal_base.item_eq_up_to_C_sym]
theorem item_eq_up_to_C_sym {d tr₁ tr₂ tg it₁ it₂}
    (he : ItemEqUpToC C tr₁ tr₂ tg d it₁ it₂) :
    ItemEqUpToC C tr₂ tr₁ tg (directionFlip d) it₂ it₁ :=
  fun l => loc_eq_up_to_C_sym C (he l)

@[rocq_alias simuliris.tree_borrows.trees_equal.trees_equal_base.tree_equal_sym]
theorem tree_equal_sym {d} (tr₁ tr₂ : Tree Item) (he : TreeEqual C d tr₁ tr₂) :
    TreeEqual C (directionFlip d) tr₂ tr₁ := by
  obtain ⟨ht, hr, hi⟩ := he
  refine ⟨fun t => (ht t).symm, fun t u => (hr t u).symm, ?_⟩
  intro tg hx
  obtain ⟨it₁, it₂, l₁, l₂, he⟩ := hi tg ((ht tg).mpr hx)
  exact ⟨it₂, it₁, l₂, l₁, item_eq_up_to_C_sym C he⟩

@[rocq_alias simuliris.tree_borrows.trees_equal.trees_equal_base.trees_equal_sym]
theorem trees_equal_sym {d} (trs₁ trs₂ : Trees) (he : TreesEqual C d trs₁ trs₂) :
    TreesEqual C (directionFlip d) trs₂ trs₁ := by
  intro blk
  have he' := he blk
  generalize trs₁[blk]? = x, trs₂[blk]? = y at he' ⊢
  cases he' with
  | none => exact .none
  | some h => exact .some (tree_equal_sym C _ _ h)

@[rocq_alias simuliris.tree_borrows.trees_equal.trees_equal_base.trees_equal_insert]
theorem trees_equal_insert (d : Direction) (tr₁ tr₂ : Trees) (ttr₁ ttr₂ : Tree Item) (blk : Block)
    (he : TreesEqual C d tr₁ tr₂) (ht : TreeEqual C d ttr₁ ttr₂) :
    TreesEqual C d (tr₁.insert blk ttr₁) (tr₂.insert blk ttr₂) := by
  intro b
  by_cases h : b = blk
  · subst b
    rw [Std.ExtTreeMap.getElem?_insert_self, Std.ExtTreeMap.getElem?_insert_self]
    exact .some ht
  · rw [lookup_insert_ne h, lookup_insert_ne h]
    exact he b

@[rocq_alias simuliris.tree_borrows.trees_equal.trees_equal_base.apply_within_trees_equal]
theorem apply_within_trees_equal (d : Direction) (fn : Tree Item → Option (Tree Item)) (blk : Block)
    (tr₁ tr₁' tr₂ : Trees)
    (hf : ∀ ttr₁ ttr₁' ttr₂, fn ttr₁ = some ttr₁' → TreeEqual C d ttr₁ ttr₂ →
      tr₁[blk]? = some ttr₁ → tr₁'[blk]? = some ttr₁' → tr₂[blk]? = some ttr₂ →
      ∃ ttr₂', fn ttr₂ = some ttr₂' ∧ TreeEqual C d ttr₁' ttr₂')
    (ha : applyWithinTrees fn blk tr₁ = some tr₁') (he : TreesEqual C d tr₁ tr₂) :
    ∃ tr₂', applyWithinTrees fn blk tr₂ = some tr₂' ∧ TreesEqual C d tr₁' tr₂' := by
  unfold applyWithinTrees at ha ⊢
  have hb := he blk
  generalize h₁ : tr₁[blk]? = x, h₂ : tr₂[blk]? = y at hb ha ⊢
  cases hb with
  | none => contradiction
  | some ht =>
    rw [Option.bind_some] at ha
    obtain ⟨ttr₁', h, ha⟩ := Option.bind_eq_some_iff.mp ha
    cases ha
    obtain ⟨ttr₂', h', he'⟩ := hf _ ttr₁' _ h ht h₁ Std.ExtTreeMap.getElem?_insert_self h₂
    rw [Option.bind_some, h', Option.bind_some]
    exact ⟨_, rfl, trees_equal_insert C d _ _ _ _ _ he he'⟩

@[rocq_alias simuliris.tree_borrows.trees_equal.trees_equal_base.trees_equal_delete]
theorem trees_equal_delete (d : Direction) (tr₁ tr₂ : Trees) (blk : Block)
    (he : TreesEqual C d tr₁ tr₂) : TreesEqual C d (tr₁.erase blk) (tr₂.erase blk) := by
  intro b
  by_cases h : b = blk
  · subst b
    simp only [Std.ExtTreeMap.getElem?_erase_self]
    exact .none
  · rw [lookup_erase_ne h, lookup_erase_ne h]
    exact he b

@[rocq_alias simuliris.tree_borrows.trees_equal.trees_equal_base.trees_equal_init_trees]
theorem trees_equal_init_trees (d : Direction) (ts tt : Trees) (tg : Tag) (bl : Block) (off : Int)
    (sz : Nat) (he : TreesEqual C d ts tt) :
    TreesEqual C d (extendTrees tg bl off sz ts) (extendTrees tg bl off sz tt) :=
  trees_equal_insert C d _ _ _ _ _ he
    (tree_equal_reflexive C d _ (wf_tree_tree_item_determined (wf_init_tree tg off sz)))

@[rocq_alias simuliris.tree_borrows.trees_equal.trees_equal_base.apply_within_trees_lift]
theorem apply_within_trees_lift (d : Direction) (trs : Trees) (fn : Tree Item → Option (Tree Item))
    (blk : Block) (trs' : Trees) (hw : WfTrees trs) (ha : applyWithinTrees fn blk trs = some trs')
    (he : ∀ tr tr', trs[blk]? = some tr → trs'[blk]? = some tr' → fn tr = some tr' →
      TreeEqual C d tr tr') : TreesEqual C d trs trs' := by
  unfold applyWithinTrees at ha
  obtain ⟨tr, hl, ha⟩ := Option.bind_eq_some_iff.mp ha
  obtain ⟨tr', hf, ha⟩ := Option.bind_eq_some_iff.mp ha
  cases ha
  intro b
  by_cases h : b = blk
  · subst b
    rw [Std.ExtTreeMap.getElem?_insert_self, hl]
    exact .some (he _ _ hl Std.ExtTreeMap.getElem?_insert_self hf)
  · rw [lookup_insert_ne h]
    cases hb : trs[b]? with
    | none => exact .none
    | some t => exact .some (tree_equal_reflexive C d t
        (wf_tree_tree_item_determined (hw.1 b t hb)))

@[rocq_alias simuliris.tree_borrows.trees_equal.trees_equal_base.item_eq_up_to_C_same_iprot]
theorem item_eq_up_to_C_same_iprot (d : Direction) (tr₁ tr₂ : Tree Item) (tg : Tag) (it₁ it₂ : Item)
    (he : ItemEqUpToC C tr₁ tr₂ tg d it₁ it₂) : it₁.iprot = it₂.iprot := (he 0).1

@[rocq_alias simuliris.tree_borrows.trees_equal.trees_equal_base.perm_eq_up_to_C_same_init]
theorem perm_eq_up_to_C_same_init (d : Direction) (tr₁ tr₂ : Tree Item) (tg : Tag) (off : Int)
    (prot : Option Protector) (lp₁ lp₂ : LazyPermission)
    (he : PermEqUpToC C tr₁ tr₂ tg off prot d lp₁ lp₂) : lp₁.initialized = lp₂.initialized := by
  cases he <;> first | rfl | assumption

end Utils

@[rocq_alias simuliris.tree_borrows.trees_equal.trees_equal_base.tree_equal_asymmetric_read_pre_source]
def TreeEqualAsymmetricReadPreSource (tr : Tree Item) (range : Range') (it : Item) (accTg : Tag) :=
  ∀ off, Range'Contains range off →
    let ppAcc := itemLookup it off
    ppAcc.initialized = .init ∧ ppAcc.perm ≠ .disabled ∧
    ∀ tg' it', TreeLookup tr tg' it' →
      let pp := itemLookup it' off
      let rd := relDec tr tg' accTg
      match rd with
      | .foreign (.parent _) => pp.initialized = .init ∧ pp.perm ≠ .disabled
      | .foreign .cousin | .child (.strict _) => pp.perm = .active → pp.initialized = .init
      | _ => True

@[rocq_alias simuliris.tree_borrows.trees_equal.trees_equal_base.tree_equal_asymmetric_read_pre_protected]
def TreeEqualAsymmetricReadPreProtected (tr : Tree Item) (range : Range') (it : Item) (accTg : Tag)
    (mode : Bool) :=
  ∀ off, Range'Contains range off →
    let ppAcc := itemLookup it off
    ppAcc.initialized = .init ∧ ppAcc.perm ≠ .disabled ∧ ppAcc.perm ≠ .cell ∧
    ∀ tg' it', TreeLookup tr tg' it' →
      let pp := itemLookup it' off
      let rd := relDec tr tg' accTg
      (match rd with
      | .foreign (.parent _) => pp.initialized = .init ∧ pp.perm ≠ .disabled
      | .foreign .cousin => pp.perm ≠ .active
      | _ => True) ∧
      if mode then rd = .child (.strict .immediate) → pp.perm = .disabled
      else ppAcc.perm = .frozen ∧ ∀ i, rd = .child (.strict i) → pp.perm ≠ .active

@[rocq_alias simuliris.tree_borrows.trees_equal.trees_equal_base.tree_equal_asymmetric_write_pre_protected]
def TreeEqualAsymmetricWritePreProtected (C : CallIdSet) (tr : Tree Item) (range : Range')
    (it : Item) (accTg : Tag) :=
  ∀ off, Range'Contains range off →
    let ppAcc := itemLookup it off
    ppAcc.initialized = .init ∧ ppAcc.perm = .active ∧
    ∀ tg' it', TreeLookup tr tg' it' →
      let pp := itemLookup it' off
      let rd := relDec tr tg' accTg
      match rd with
      | .child (.strict .immediate) => pp.perm = .disabled
      | .child _ => True
      | .foreign (.parent _) => pp.initialized = .init ∧ (pp.perm = .active ∨ pp.perm = .cell)
      | .foreign .cousin =>
        match pp.perm with
        | .disabled | .cell => True
        | .reservedIM => ¬ProtectorIsActive it'.iprot C
        | _ => pp.initialized = .lazy

end Simuliris.TreeBorrows
