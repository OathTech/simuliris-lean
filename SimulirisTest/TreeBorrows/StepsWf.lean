module

import Simuliris.TreeBorrows.StepsWf

namespace Simuliris.TreeBorrows.Test
open BorLang

-- Full applications also fix the order of inferred arguments.
example (b : Bool) (t u : Tree Item) (k : AccessKind) (cs : CallIdSet) (tg : Tag) (r : Range') :
    WfTree t → memoryAccessMaybeNonchildrenOnly b k cs tg r t = some u → WfTree u :=
  @memory_access_wf b t u k cs tg r

example (tg p : Tag) (t : Tree Item) (c : CallId) :
    TreeContains tg t → TreeItemsCompatNexts t p c → (tg : Int) ≥ p → False :=
  @tree_items_compat_next_not_containing tg p t c

example (ts us : Trees) (blk : Block) (f : Tree Item → Option (Tree Item)) :
    applyWithinTrees f blk ts = some us → PreserveTreeTagCount f → WfTrees ts → WfTrees us :=
  @apply_within_trees_wf ts us blk f

private theorem afterTwoSteps {P : Prog} {σ σ' : State} {e e' e'' : Expr} {fs gs : List Expr}
    (h₁ : BaseStep P e initState e' σ fs) (h₂ : BaseStep P e' σ e'' σ' gs) :
    StateWf σ' ∧ ∀ blk, ¬TreesContain σ'.snp σ'.strs blk := by
  have hw := base_step_wf h₂ (base_step_wf h₁ wf_init_state)
  exact ⟨hw, fun blk => state_wf_nt_not_contained _ hw⟩

private theorem exitLookup {σ : State} {C : CallId} {ts : Trees}
    (hw : StateWf σ) (hc : C ∈ σ.scs)
    (h : treesAccessAllProtectedInitialized σ.scs C σ.strs = some ts)
    {b : Block} {tr : Tree Item} (ht : ts[b]? = some tr) :
    TreeRootCompatible tr b σ.shp ∧ ∃ t, σ.strs[b]? = some t ∧
      ∀ tg, treeCountTg tg t = treeCountTg tg tr := by
  obtain ⟨t, ht₀, ha⟩ := @trees_access_all_protected_initialized_backwards σ.scs σ.strs C ts h _ _ ht
  exact ⟨(endcall_step_wf_inner hc h hw).rootsActive _ _ ht, t, ht₀, fun tg =>
    tree_access_all_protected_initialized_tag_count _ _ _ _ tg ha⟩

-- The first-key equation can be instantiated with another accumulator.
private theorem foldOrder (m : GMap Int Bool) (xs : List Int) :
    mapFold (fun k _ ks => k :: ks) ([] : List Int) m ++ xs =
      mapFold (fun k _ ks => k :: ks) xs m := by
  map_fold_weak_ind m as k v m _ firstKey ih in xs
  · simp [mapFold, Stdpp.FoldCode.enumerate, Std.ExtTreeMap.toList_eq_nil_iff.mpr rfl]
  · rw [firstKey]
    exact congrArg (k :: ·) (ih xs)

section
open Stdpp
universe u

variable {K : Type} [DecidableEq K] [Pos.Countable K]
local instance : Ord K := Pos.Countable.ord K
local instance : Std.TransOrd K := Pos.Countable.transOrd K
local instance : Std.LawfulEqOrd K := Pos.Countable.lawfulEqOrd K
local instance : FoldCode K := ⟨Pos.Countable.encode, Pos.encode_inj⟩

-- The other fold may live in a different universe from the primary fold.
private theorem foldTwoUniverses (m : GMap K Bool) (n : Nat)
    (h : mapFold (fun _ _ (z : ULift.{u} Nat) => ⟨z.down + 1⟩) ⟨0⟩ m = ⟨n⟩) :
    mapFold (fun _ _ z => z + 1) 0 m = n := by
  map_fold_weak_ind m as k v old _ firstKey ih in n h
  · simpa [mapFold, FoldCode.enumerate, Std.ExtTreeMap.toList_eq_nil_iff.mpr rfl] using h
  · rw [firstKey] at h
    cases h
    exact congrArg Nat.succ (ih _ rfl)

#print axioms foldTwoUniverses
end

#print axioms map_fold_ind_strong
#print axioms wf_init_state
#print axioms tree_apply_access_compat_nexts
#print axioms alloc_step_wf
#print axioms memory_access_compat_parents_more_init
#print axioms memory_access_compat_parents_more_active
#print axioms memory_access_compat_parents_not_disabled
#print axioms memory_access_compat_no_active_cousins
#print axioms memory_access_root_unaffected
#print axioms freeMem_block_dom
#print axioms dealloc_step_wf
#print axioms access_step_wf_inner
#print axioms read_step_wf
#print axioms write_step_wf
#print axioms initcall_step_wf
#print axioms tree_all_protected_initialized_exists_node
#print axioms trees_access_all_protected_initialized_pointwise_1
#print axioms trees_access_all_protected_initialized_pointwise_2
#print axioms endcall_step_wf
#print axioms insert_child_wf
#print axioms retag_step_wf
#print axioms base_step_wf
#print axioms zero_sized_memory_access_unchanged
#print axioms afterTwoSteps
#print axioms exitLookup
#print axioms foldOrder

end Simuliris.TreeBorrows.Test
