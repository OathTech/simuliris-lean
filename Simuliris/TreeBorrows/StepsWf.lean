/-
Copyright (c) Iris developers and Simuliris developers
Released under the BSD 3-Clause license as described in LICENSE.
Port of simuliris/theories/tree_borrows/steps_wf.v at 669e5f6.
-/
module

public import Simuliris.TreeBorrows.Defs
public import Simuliris.TreeBorrows.TreeLemmas
public import Simuliris.TreeBorrows.StepsForeach
public import Simuliris.TreeBorrows.StepsPreserve
public import Simuliris.TreeBorrows.BorLemmas
public import Simuliris.Std.MapFirstKey
public import Simuliris.Std.InfiniteInt
public import Simuliris.Std.FiniteMapLookup

public meta import Lean.Elab.Tactic

/-! Preservation of well-formedness by borrow steps. -/

@[expose] public section

namespace Simuliris.TreeBorrows

open BorLang GMap Stdpp

universe w

@[rocq_alias simuliris.tree_borrows.steps_wf.map_fold_ind_strong]
theorem map_fold_ind_strong {K V B : Type _} [DecidableEq K] [Ord K] [Std.TransOrd K]
    [Std.LawfulEqOrd K] [FoldCode K] (P : B → GMap K V → Prop) (f : K → V → B → B) (b : B)
    (M : GMap K V)
    (hemp : P b ∅)
    (hstep : ∀ k v (m : GMap K V), m[k]? = none →
      (∀ (B' : Type w) (f' : K → V → B' → B') (b' : B'),
        mapFold f' b' (m.insert k v) = f' k v (mapFold f' b' m)) →
      P (mapFold f b m) m → P (f k v (mapFold f b m)) (m.insert k v)) : P (mapFold f b M) M := by
  apply map_first_key_ind (fun m => P (mapFold f b m) m) _ _ M
  · simpa [mapFold, FoldCode.enumerate, Std.ExtTreeMap.toList_eq_nil_iff.mpr rfl] using hemp
  · intro k v m hn hf ih
    rw [map_fold_insert_first_key _ _ hf]
    exact hstep k v m hn (fun _ f' b' => map_fold_insert_first_key f' b' hf) ih

section FoldTactic
open Lean Meta Elab Tactic

scoped syntax (name := mapFoldWeakInd) &"map_fold_weak_ind" ident "as"
  binderIdent binderIdent binderIdent binderIdent binderIdent binderIdent "in" ident+ : tactic
attribute [rocq_alias simuliris.tree_borrows.steps_wf.map_fold_weak_ind] mapFoldWeakInd
elab_rules : tactic
  | `(tactic| map_fold_weak_ind $m:ident as $k $v $l $hn $hf $ih in $hs:ident*) => focus do
    let isFold (map e : Lean.Expr) := e.isAppOfArity ``mapFold 9 && e.appArg! == map
    -- As in steps_wf.v:23, select the primary fold before generalizing hypotheses.
    let (map, r) ← withMainContext do
      let target ← instantiateMVars (← getMainTarget)
      let map ← getFVarFromUserName m.getId
      let some r := target.find? (fun e => isFold map e && !e.hasLooseBVars)
        | throwError "expected a mapFold over {map} in the goal"
      return (map, r)
    evalTactic (← `(tactic| revert $hs:ident*))
    withMainContext do
      let g ← getMainGoal
      let target ← instantiateMVars (← g.getType)
      let (p, w) ← withLocalDeclD `acc (← inferType r) fun acc => do
        let body := (← kabstract target r).instantiate1 acc
        -- Choose the universe for the first-key equation from the remaining fold.
        -- A goal with a single fold must also work when the equation is unused.
        let other := body.find? (isFold map)
        return (← mkLambdaFVars #[acc, map] body, (other.getD r).getAppFn.constLevels!.getLast!)
      let us := r.getAppFn.constLevels!
      let rule ← mkAppM' (mkConst ``map_fold_ind_strong (w :: us))
        #[p, r.appFn!.appFn!.appArg!, r.appFn!.appArg!, map]
      replaceMainGoal (← g.apply rule)
    evalTactic (← `(tactic| (all_goals clear $m:ident)))
    evalTactic (← `(tactic| intro $hs:ident*))
    evalTactic (← `(tactic| rotate_left))
    let names : Array (TSyntax `term) := #[k, v, l, hn, hf, ih].map fun n => ⟨n.raw[0]⟩
    evalTactic (← `(tactic| intro $names:term* $hs:ident*))
    evalTactic (← `(tactic| rotate_right))

end FoldTactic

@[rocq_alias simuliris.tree_borrows.steps_wf.item_wf_lookup]
theorem item_wf_lookup {it : Item} (l : Int) {ev1 ev2 : Nat} (h : ItemWf it ev1 ev2) :
    LazyPermWf (itemLookup it l) := by
  unfold itemLookup
  cases he : it.iperm[l]? with
  | some p => exact h.permsValid l p he
  | none => exact fun ha => (h.defaultPermValid ha).elim

@[rocq_alias simuliris.tree_borrows.steps_wf.preserves_lazy_perm_wf]
def PreservesLazyPermWf (fn : LazyPermission → Option LazyPermission) :=
  ∀ p q, fn p = some q → LazyPermWf p → LazyPermWf q

@[rocq_alias simuliris.tree_borrows.steps_wf.apply_access_perm_wf]
theorem apply_access_perm_wf (kind : AccessKind) (pos : RelPos) (isprot : Bool) :
    PreservesLazyPermWf (applyAccessPerm kind pos isprot) := by
  rintro ⟨(_ | _), (_ | (_ | _) | _ | _ | _ | _)⟩ q h hpre
  all_goals cases kind <;> cases pos <;> cases isprot <;> cases h
  all_goals first | exact hpre | exact fun _ => rfl | intro he; contradiction

@[rocq_alias simuliris.tree_borrows.steps_wf.apply_access_perm_maybe_wf]
theorem apply_access_perm_maybe_wf (b : Bool) (kind : AccessKind) (pos : RelPos) (isprot : Bool) :
    PreservesLazyPermWf (maybeNonChildrenOnly b (applyAccessPerm kind) pos isprot) := by
  intro p q
  rcases maybe_non_children_only_effect_or_nop b (applyAccessPerm kind) pos with he|he <;> rw [he]
  · exact apply_access_perm_wf _ _ _ _ _
  · rintro h
    cases h
    exact id

@[rocq_alias simuliris.tree_borrows.steps_wf.preserves_reach]
def PreservesReach (fn : LazyPermission → Option LazyPermission) :=
  ∀ p q, fn p = some q → Reach p.perm q.perm

@[rocq_alias simuliris.tree_borrows.steps_wf.apply_access_perm_reach]
theorem apply_access_perm_reach (kind : AccessKind) (pos : RelPos) (isprot : Bool) :
    PreservesReach (applyAccessPerm kind pos isprot) := by
  rintro ⟨(_ | _), (_ | (_ | _) | _ | _ | _ | _)⟩ q h
  all_goals cases kind <;> cases pos <;> cases isprot <;> cases h <;> exact True.intro

@[rocq_alias simuliris.tree_borrows.steps_wf.apply_access_perm_maybe_reach]
theorem apply_access_perm_maybe_reach (b : Bool) (kind : AccessKind) (pos : RelPos) (isprot : Bool) :
    PreservesReach (maybeNonChildrenOnly b (applyAccessPerm kind) pos isprot) := by
  intro p q
  rcases maybe_non_children_only_effect_or_nop b (applyAccessPerm kind) pos with he|he <;> rw [he]
  · exact apply_access_perm_reach _ _ _ _ _
  · intro h
    cases h
    exact reach_reflexive _ _ rfl

@[rocq_alias simuliris.tree_borrows.steps_wf.wf_tree_tree_unique]
theorem wf_tree_tree_unique {tr : Tree Item} (hw : WfTree tr) (tg : Tag) (h : TreeContains tg tr) :
    TreeUnique tg tr := hw tg h

@[rocq_alias simuliris.tree_borrows.steps_wf.wf_tree_tree_item_determined]
theorem wf_tree_tree_item_determined {tr : Tree Item} (hw : WfTree tr) (tg : Tag)
    (h : TreeContains tg tr) : ∃ it, TreeItemDetermined tg it tr :=
  unique_lookup tr tg (wf_tree_tree_unique hw tg h)

@[rocq_alias simuliris.tree_borrows.steps_wf.wf_init_state]
theorem wf_init_state : StateWf initState := by
  constructor
  · apply Iris.Std.LawfulSet.ext
    intro blk
    simp [initState]
  · constructor <;> simp [EachTreeWf, TagsUniquePerLocation, initState]
  all_goals simp [EachTreeParentsMoreInit, EachTreeParentsMoreActive,
    EachTreeProtectedParentsNotDisabled, EachTreeNoActiveCousins, TreesCompatNexts,
    TreeRootsCompatible, WfCidIncl, initState]

@[rocq_alias simuliris.tree_borrows.steps_wf.wf_item_mono]
theorem wf_item_mono {it : Item} {p p' : Tag} (hp : p ≤ p') {c c' : CallId} (hc : c ≤ c')
    (hw : ItemWf it p c) : ItemWf it p' c' :=
  ⟨fun t h => Nat.lt_of_lt_of_le (hw.tagValid t h) hp,
    fun cid h => Nat.lt_of_lt_of_le (hw.cidValid cid h) hc, hw.defaultPermValid,
    hw.permsReservedIMProtected, hw.permsValid, hw.permReachable⟩

@[rocq_alias simuliris.tree_borrows.steps_wf.tree_items_compat_nexts_mono]
theorem tree_items_compat_nexts_mono {tr : Tree Item} {p p' : Tag} (hp : p ≤ p')
    {c c' : CallId} (hc : c ≤ c') (hw : TreeItemsCompatNexts tr p c) :
    TreeItemsCompatNexts tr p' c' := by
  unfold TreeItemsCompatNexts at *
  rw [everyNode_eqv_universal] at hw ⊢
  exact fun it h => wf_item_mono hp hc (hw it h)

@[rocq_alias simuliris.tree_borrows.steps_wf.trees_compat_nexts_mono]
theorem trees_compat_nexts_mono {trs : Trees} {p p' : Tag} (hp : p ≤ p')
    {c c' : CallId} (hc : c ≤ c') (hw : TreesCompatNexts trs p c) : TreesCompatNexts trs p' c' :=
  fun b tr h => tree_items_compat_nexts_mono hp hc (hw b tr h)

@[rocq_alias simuliris.tree_borrows.steps_wf.wf_mem_tag_mono]
theorem wf_mem_tag_mono {h : Mem} {p p' : Tag} (hp : p ≤ p') (hw : WfMemTag h p) :
    WfMemTag h p' :=
  fun l l' tg he => Nat.lt_of_lt_of_le (hw l l' tg he) hp

@[rocq_alias simuliris.tree_borrows.steps_wf.preserve_tree_compat_nexts]
def PreserveTreeCompatNexts (fn : Tree Item → Option (Tree Item)) (nxtp nxtp' : Tag) (nxtc nxtc' : CallId) :=
  ∀ tr tr', TreeItemsCompatNexts tr nxtp nxtc → fn tr = some tr' → TreeItemsCompatNexts tr' nxtp' nxtc'

@[rocq_alias simuliris.tree_borrows.steps_wf.preserve_tree_tag_count]
def PreserveTreeTagCount (fn : Tree Item → Option (Tree Item)) :=
  ∀ tr tr' tg, fn tr = some tr' → treeCountTg tg tr = treeCountTg tg tr'

section
variable {fn : Tree Item → Option (Tree Item)} {tr tr' : Tree Item} {tg : Tag}

@[rocq_alias simuliris.tree_borrows.steps_wf.preserve_tag_count_wf]
theorem preserve_tag_count_wf (hf : PreserveTreeTagCount fn) (hw : WfTree tr)
    (he : fn tr = some tr') : WfTree tr' := by
  intro t ht
  rw [← count_gt0_exists, ← hf _ _ _ he, count_gt0_exists] at ht
  have h := hw t ht
  rwa [TreeUnique, hf _ _ _ he] at h

@[rocq_alias simuliris.tree_borrows.steps_wf.preserve_tag_count_contains]
theorem preserve_tag_count_contains (hf : PreserveTreeTagCount fn) (ht : TreeContains tg tr)
    (he : fn tr = some tr') : TreeContains tg tr' := by
  rwa [← count_gt0_exists, ← hf _ _ _ he, count_gt0_exists]

@[rocq_alias simuliris.tree_borrows.steps_wf.preserve_tag_count_contains_2]
theorem preserve_tag_count_contains_2 (hf : PreserveTreeTagCount fn) (ht : TreeContains tg tr')
    (he : fn tr = some tr') : TreeContains tg tr := by
  rwa [← count_gt0_exists, hf _ _ _ he, count_gt0_exists]

@[rocq_alias simuliris.tree_borrows.steps_wf.tree_empty_iff_count]
theorem tree_empty_iff_count (tr : Tree Item) : (∃ t, treeCountTg t tr ≥ 1) ↔ tr ≠ .empty := by
  cases tr with
  | empty => simp [treeCountTg_empty]
  | branch it s c =>
    refine ⟨fun _ h => by contradiction, fun _ => ⟨it.itag, ?_⟩⟩
    rw [treeCountTg_branch, ite_eq_left (show hasTag it.itag it = true by simp [hasTag, IsTag])]
    omega

@[rocq_alias simuliris.tree_borrows.steps_wf.preserve_tag_count_nonempty]
theorem preserve_tag_count_nonempty (hf : PreserveTreeTagCount fn) (ht : tr ≠ .empty)
    (he : fn tr = some tr') : tr' ≠ .empty := by
  obtain ⟨t, h⟩ := (tree_empty_iff_count tr).mpr ht
  apply (tree_empty_iff_count tr').mp
  exact ⟨t, by rwa [← hf _ _ _ he]⟩

end

section
variable {trs trs' : Trees} {p p' : Tag} {c c' : CallId} {blk : Block}
    {fn : Tree Item → Option (Tree Item)}

@[rocq_alias simuliris.tree_borrows.steps_wf.apply_within_trees_wf]
theorem apply_within_trees_wf (h : applyWithinTrees fn blk trs = some trs')
    (hf : PreserveTreeTagCount fn) (hw : WfTrees trs) : WfTrees trs' := by
  unfold applyWithinTrees at h
  obtain ⟨t, hl, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨t', hf', h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  constructor
  · intro b x hx
    rcases lookup_insert_some.mp hx with ⟨rfl, rfl⟩|⟨_, hx⟩
    · exact preserve_tag_count_wf hf (hw.1 _ _ hl) hf'
    · exact hw.1 _ _ hx
  · intro b₁ b₂ x y tg hx hy h₁ h₂
    rcases lookup_insert_some.mp hx with ⟨rfl, rfl⟩|⟨_, hx'⟩ <;>
      rcases lookup_insert_some.mp hy with ⟨rfl, rfl⟩|⟨_, hy⟩
    · rfl
    · exact hw.2 _ _ _ _ _ hl hy (preserve_tag_count_contains_2 hf h₁ hf') h₂
    · exact hw.2 _ _ _ _ _ hx' hl h₁ (preserve_tag_count_contains_2 hf h₂ hf')
    · exact hw.2 _ _ _ _ _ hx' hy h₁ h₂

@[rocq_alias simuliris.tree_borrows.steps_wf.apply_within_trees_compat]
theorem apply_within_trees_compat (h : applyWithinTrees fn blk trs = some trs')
    (ht : ∀ t, TreeItemsCompatNexts t p c → TreeItemsCompatNexts t p' c')
    (hf : PreserveTreeCompatNexts fn p p' c c') (hw : TreesCompatNexts trs p c) :
    TreesCompatNexts trs' p' c' := by
  unfold applyWithinTrees at h
  obtain ⟨t, hl, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨t', hf', h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  intro b x hx
  by_cases hb : b = blk
  · subst b
    rw [Std.ExtTreeMap.getElem?_insert_self] at hx
    cases hx
    exact hf _ _ (hw _ _ hl) hf'
  · rw [lookup_insert_ne hb] at hx
    exact ht _ (hw _ _ hx)

@[rocq_alias simuliris.tree_borrows.steps_wf.tree_items_compat_next_not_containing]
theorem tree_items_compat_next_not_containing {tg p : Tag} {tr : Tree Item} {c : CallId}
    (h : TreeContains tg tr)
    (hw : TreeItemsCompatNexts tr p c) (hle : (tg : Int) ≥ p) : False := by
  suffices ExistsNode (fun _ => False) tr from
    ((existsNode_eqv_existential _ _).mp this).elim fun _ h => h.2
  apply existsNode_increasing _ _ _ h
  apply everyNode_increasing _ _ _ hw
  apply (everyNode_eqv_universal _ _).mpr
  intro n _ hn ht
  exact Nat.not_lt_of_ge (Int.ofNat_le.mp hle) (hn.tagValid tg ht)

@[rocq_alias simuliris.tree_borrows.steps_wf.apply_within_trees_compat_both]
theorem apply_within_trees_compat_both (h : applyWithinTrees fn blk trs = some trs')
    (ht : ∀ t, TreeItemsCompatNexts t p c → TreeItemsCompatNexts t p' c')
    (hf : ∀ t t', fn t = some t' → TreeItemsCompatNexts t p c → WfTree t →
      TreeItemsCompatNexts t' p' c' ∧ WfTree t')
    (hnew : ∀ t t' tg, fn t = some t' → TreeContains tg t' → TreeContains tg t ∨ (tg : Int) ≥ p)
    (hw : TreesCompatNexts trs p c ∧ WfTrees trs) : TreesCompatNexts trs' p' c' ∧ WfTrees trs' := by
  unfold applyWithinTrees at h
  obtain ⟨t, hl, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨t', hf', h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  refine ⟨?_, ?_, ?_⟩
  · intro b x hx
    rcases lookup_insert_some.mp hx with ⟨rfl, rfl⟩|⟨_, hx⟩
    · exact (hf _ _ hf' (hw.1 _ _ hl) (hw.2.1 _ _ hl)).1
    · exact ht _ (hw.1 _ _ hx)
  · intro b x hx
    rcases lookup_insert_some.mp hx with ⟨rfl, rfl⟩|⟨_, hx⟩
    · exact (hf _ _ hf' (hw.1 _ _ hl) (hw.2.1 _ _ hl)).2
    · exact hw.2.1 _ _ hx
  · intro b₁ b₂ x y tg hx hy h₁ h₂
    rcases lookup_insert_some.mp hx with ⟨rfl, rfl⟩|⟨_, hx'⟩ <;>
      rcases lookup_insert_some.mp hy with ⟨rfl, rfl⟩|⟨_, hy⟩
    · rfl
    · rcases hnew _ _ _ hf' h₁ with ho|hge
      · exact hw.2.2 _ _ _ _ _ hl hy ho h₂
      · exact (tree_items_compat_next_not_containing h₂ (hw.1 _ _ hy) hge).elim
    · rcases hnew _ _ _ hf' h₂ with ho|hge
      · exact hw.2.2 _ _ _ _ _ hx' hl h₁ ho
      · exact (tree_items_compat_next_not_containing h₁ (hw.1 _ _ hx') hge).elim
    · exact hw.2.2 _ _ _ _ _ hx' hy h₁ h₂

@[rocq_alias simuliris.tree_borrows.steps_wf.apply_within_trees_compat_nonempty]
theorem apply_within_trees_compat_nonempty (hw : WfNonEmpty trs)
    (he : ∀ t t', t ≠ .empty → fn t = some t' → t' ≠ .empty)
    (h : applyWithinTrees fn blk trs = some trs') : WfNonEmpty trs' := by
  unfold applyWithinTrees at h
  obtain ⟨t, hl, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨t', hf', h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  intro b x hx
  rcases lookup_insert_some.mp hx with ⟨rfl, rfl⟩|⟨_, hx⟩
  · exact he _ _ (hw _ _ hl) hf'
  · exact hw _ _ hx

@[rocq_alias simuliris.tree_borrows.steps_wf.delete_trees_preserve_nonempty]
theorem delete_trees_preserve_nonempty (blk : Block) (hw : WfNonEmpty trs) :
    WfNonEmpty (trs.erase blk) :=
  fun _ _ h => hw _ _ (lookup_erase_some.mp h).2

@[rocq_alias simuliris.tree_borrows.steps_wf.apply_within_trees_bind]
theorem apply_within_trees_bind (trs : Trees) (blk : Block) (fn1 fn2 : Tree Item → Option (Tree Item)) :
    applyWithinTrees (fun x => (fn1 x).bind fn2) blk trs =
      (applyWithinTrees fn1 blk trs).bind (applyWithinTrees fn2 blk) := by
  unfold applyWithinTrees
  cases trs[blk]? with
  | none => rfl
  | some t =>
    simp only [Option.bind_some]
    cases fn1 t with
    | none => rfl
    | some t' =>
      simp only [Option.bind_some, Std.ExtTreeMap.getElem?_insert_self]
      cases fn2 t' <;> simp [insert_insert_same]

@[rocq_alias simuliris.tree_borrows.steps_wf.apply_within_trees_same_dom]
theorem apply_within_trees_same_dom (h : applyWithinTrees fn blk trs = some trs') :
    dom trs = dom trs' := by
  unfold applyWithinTrees at h
  obtain ⟨t, hl, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨t', hf', h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  rw [dom_insert]
  apply Iris.Std.LawfulSet.ext
  intro j
  rw [Iris.Std.LawfulSet.mem_union, Iris.Std.LawfulSet.mem_singleton]
  exact ⟨Or.inr, fun hj => hj.elim (fun hj => by simp [hj, hl]) id⟩

end

section
variable {C : CallIdSet} {trs : Trees} {tr : Tree Item}

@[rocq_alias simuliris.tree_borrows.steps_wf.extend_trees_wf]
theorem extend_trees_wf (blk : Block) (hw : WfTrees trs) (hw' : WfTree tr)
    (hnew : ∀ (b : Block) t tg, trs[b]? = some t → TreeContains tg tr → TreeContains tg t → False) :
    WfTrees (trs.insert blk tr) := by
  constructor
  · intro b x hx
    rcases lookup_insert_some.mp hx with ⟨rfl, rfl⟩|⟨_, hx⟩
    · exact hw'
    · exact hw.1 _ _ hx
  · intro b₁ b₂ x y tg hx hy h₁ h₂
    rcases lookup_insert_some.mp hx with ⟨rfl, rfl⟩|⟨_, hx'⟩ <;>
      rcases lookup_insert_some.mp hy with ⟨rfl, rfl⟩|⟨_, hy⟩
    · rfl
    · exact (hnew _ _ _ hy h₁ h₂).elim
    · exact (hnew _ _ _ hx' h₂ h₁).elim
    · exact hw.2 _ _ _ _ _ hx' hy h₁ h₂

@[rocq_alias simuliris.tree_borrows.steps_wf.extend_trees_compat_nexts]
theorem extend_trees_compat_nexts (blk : Block) {p : Tag} {c : CallId}
    (hw : TreesCompatNexts trs p c)
    (ht : TreeItemsCompatNexts tr p c) : TreesCompatNexts (trs.insert blk tr) p c := by
  intro b x hx
  rcases lookup_insert_some.mp hx with ⟨rfl, rfl⟩|⟨_, hx⟩
  · exact ht
  · exact hw _ _ hx

@[rocq_alias simuliris.tree_borrows.steps_wf.delete_trees_wf]
theorem delete_trees_wf (blk : Block) (hw : WfTrees trs) : WfTrees (trs.erase blk) :=
  ⟨fun _ _ h => hw.1 _ _ (lookup_erase_some.mp h).2,
    fun _ _ _ _ _ hx hy => hw.2 _ _ _ _ _ (lookup_erase_some.mp hx).2 (lookup_erase_some.mp hy).2⟩

@[rocq_alias simuliris.tree_borrows.steps_wf.delete_trees_compat_nexts]
theorem delete_trees_compat_nexts (blk : Block) {p : Tag} {c : CallId} (hw : TreesCompatNexts trs p c) :
    TreesCompatNexts (trs.erase blk) p c :=
  fun _ _ h => hw _ _ (lookup_erase_some.mp h).2

@[rocq_alias simuliris.tree_borrows.steps_wf.delete_trees_parents_more_init]
theorem delete_trees_parents_more_init (blk : Block) (hw : EachTreeParentsMoreInit trs) :
    EachTreeParentsMoreInit (trs.erase blk) :=
  fun _ _ h => hw _ _ (lookup_erase_some.mp h).2

@[rocq_alias simuliris.tree_borrows.steps_wf.delete_trees_parents_more_active]
theorem delete_trees_parents_more_active (blk : Block) (hw : EachTreeParentsMoreActive trs) :
    EachTreeParentsMoreActive (trs.erase blk) :=
  fun _ _ h => hw _ _ (lookup_erase_some.mp h).2

@[rocq_alias simuliris.tree_borrows.steps_wf.delete_trees_parents_not_disabled]
theorem delete_trees_parents_not_disabled (blk : Block) (hw : EachTreeProtectedParentsNotDisabled C trs) :
    EachTreeProtectedParentsNotDisabled C (trs.erase blk) :=
  fun _ _ h => hw _ _ (lookup_erase_some.mp h).2

@[rocq_alias simuliris.tree_borrows.steps_wf.delete_trees_no_active_cousins]
theorem delete_trees_no_active_cousins (blk : Block) (hw : EachTreeNoActiveCousins C trs) :
    EachTreeNoActiveCousins C (trs.erase blk) :=
  fun _ _ h => hw _ _ (lookup_erase_some.mp h).2

end

section
variable {tr tr' : Tree Item}

@[rocq_alias simuliris.tree_borrows.steps_wf.tree_joinmap_preserve_prop]
theorem tree_joinmap_preserve_prop {fn : Item → Option Item} {P : Item → Prop}
    (hp : ∀ it it', fn it = some it' → P it → P it') (hall : EveryNode P tr)
    (h : joinNodes (mapNodes fn tr) = some tr') : EveryNode P tr' := by
  have hs := (join_success_condition _).mp (Option.isSome_iff_exists.mpr ⟨_, h⟩)
  induction tr generalizing tr' with
  | empty => cases h; trivial
  | branch it s c ihs ihc =>
    rw [mapNodes_branch, EveryNode_branch] at hs
    obtain ⟨hi, hs, hc⟩ := hs
    obtain ⟨it', hi⟩ := Option.isSome_iff_exists.mp hi
    obtain ⟨s', hs'⟩ := Option.isSome_iff_exists.mp ((join_success_condition _).mpr hs)
    obtain ⟨c', hc'⟩ := Option.isSome_iff_exists.mp ((join_success_condition _).mpr hc)
    rw [mapNodes_branch, joinNodes, hi, Option.bind_some, hs', Option.bind_some, hc', Option.bind_some] at h
    cases h
    exact ⟨hp _ _ hi hall.1, ihs hall.2.1 hs' hs, ihc hall.2.2 hc' hc⟩

@[rocq_alias simuliris.tree_borrows.steps_wf.joinmap_preserve_tree_tag_count_dep]
theorem joinmap_preserve_tree_tag_count_dep {fn : Tree Item → Item → Option Item}
    (hf : ∀ t, PreserveItemMetadata (fn t)) :
    PreserveTreeTagCount (fun t => joinNodes (mapNodes (fn t) t)) := by
  intro t
  specialize hf t
  dsimp only
  generalize fn t = g at *
  induction t with
  | empty => intro _ _ h; cases h; rfl
  | branch it s c ihs ihc =>
    intro t' tg h
    rw [mapNodes_branch, joinNodes] at h
    obtain ⟨it', hi, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨s', hs, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨c', hc, h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    rw [treeCountTg_branch, treeCountTg_branch, ihs _ _ hs, ihc _ _ hc]
    simp only [hasTag, IsTag, (hf _ _ hi).1]

@[rocq_alias simuliris.tree_borrows.steps_wf.joinmap_preserve_tree_tag_count]
theorem joinmap_preserve_tree_tag_count {fn : Item → Option Item} (hf : PreserveItemMetadata fn) :
    PreserveTreeTagCount (fun t => joinNodes (mapNodes fn t)) :=
  joinmap_preserve_tree_tag_count_dep (fn := fun _ => fn) fun _ => hf

@[rocq_alias simuliris.tree_borrows.steps_wf.deallocate_preserve_tree_tag_count]
theorem deallocate_preserve_tree_tag_count (cids : CallIdSet) (tg : Tag) (r : Range') :
    PreserveTreeTagCount (memoryDeallocate cids tg r) := by
  intro t t' u h
  dsimp only [memoryDeallocate, memoryAccess, memoryAccessMaybeNonchildrenOnly, treeApplyAccess] at h
  obtain ⟨m, hw, h⟩ := Option.bind_eq_some_iff.mp h
  refine Eq.trans (joinmap_preserve_tree_tag_count (fn := fun it =>
    itemApplyAccess (maybeNonChildrenOnly false (applyAccessPerm .write)) cids
      (relDec t tg it.itag) r it) (item_apply_access_preserves_metadata_dep
        (rel := fun it => relDec t tg it.itag)) _ _ u hw) ?_
  refine joinmap_preserve_tree_tag_count ?_ _ _ _ h
  intro x y he
  dsimp only at he
  split at he
  · contradiction
  · cases he; exact ⟨rfl, rfl, rfl⟩

end

@[rocq_alias simuliris.tree_borrows.steps_wf.create_child_preserve_nonempty]
theorem create_child_preserve_nonempty {cids : CallIdSet} {oldt newt : Tag}
    {pk : PointerKind} {im : InteriorMut} {rk : RetagKind} {cid : CallId} {tr tr' : Tree Item}
    (h : createChild cids oldt newt pk im rk cid tr = some tr') (hne : tr ≠ .empty) :
    tr' ≠ .empty := by
  unfold createChild at h
  obtain ⟨it, _, h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  cases tr with
  | empty => contradiction
  | branch data s c => rw [insertChildAt]; split <;> intro he <;> contradiction

section
variable {tr tr' tr0 : Tree Item} {tg : Tag}
    {fn : RelPos → Bool → LazyPermission → Option LazyPermission}
    {cids : CallIdSet} {accTg : Tag} {r : Range'}

@[rocq_alias simuliris.tree_borrows.steps_wf.tree_apply_access_same_count]
theorem tree_apply_access_same_count
    (h : joinNodes (mapNodes (fun it : Item => itemApplyAccess fn cids (relDec tr0 accTg it.itag) r it)
      tr) = some tr') : treeCountTg tg tr = treeCountTg tg tr' :=
  joinmap_preserve_tree_tag_count (item_apply_access_preserves_metadata_dep
    (rel := fun it => relDec tr0 accTg it.itag)) _ _ _ h

@[rocq_alias simuliris.tree_borrows.steps_wf.tree_apply_access_preserve_unique]
theorem tree_apply_access_preserve_unique (h : treeApplyAccess fn cids accTg r tr = some tr') :
    TreeUnique tg tr ↔ TreeUnique tg tr' := by
  rw [TreeUnique, TreeUnique, tree_apply_access_same_count (tr0 := tr)
    (fn := fn) (cids := cids) (accTg := accTg) (r := r) h]

end

section
variable {fn : RelPos → Bool → LazyPermission → Option LazyPermission}
    {tr tr' : Tree Item} {cids : CallIdSet} {tg : Tag} {r : Range'}

@[rocq_alias simuliris.tree_borrows.steps_wf.tree_apply_access_wf]
theorem tree_apply_access_wf (hw : WfTree tr) (h : treeApplyAccess fn cids tg r tr = some tr') :
    WfTree tr' := by
  apply preserve_tag_count_wf _ hw h
  exact joinmap_preserve_tree_tag_count_dep
    (fn := fun t it => itemApplyAccess fn cids (relDec t tg it.itag) r it)
    fun t => item_apply_access_preserves_metadata_dep (rel := fun it => relDec t tg it.itag)

variable {nxtp : Tag} {nxtc : CallId}

@[rocq_alias simuliris.tree_borrows.steps_wf.tree_apply_access_compat_nexts]
theorem tree_apply_access_compat_nexts (hlazy : ∀ rp ip, PreservesLazyPermWf (fn rp ip))
    (hreach : ∀ rp ip, PreservesReach (fn rp ip)) (hw : TreeItemsCompatNexts tr nxtp nxtc)
    (h : treeApplyAccess fn cids tg r tr = some tr') : TreeItemsCompatNexts tr' nxtp nxtc := by
  dsimp only [treeApplyAccess] at h
  refine tree_joinmap_preserve_prop ?_ hw h
  intro it it' ha hi
  obtain ⟨h₁, h₂, h₃⟩ := item_apply_access_preserves_metadata it it' ha
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht
    exact hi.tagValid t (h₁.trans ht)
  · rw [← h₂]
    exact hi.cidValid
  · rw [← h₃]
    exact hi.defaultPermValid
  all_goals
    dsimp only [itemApplyAccess, permissionsApplyRange'] at ha
    obtain ⟨ps, hf, ha⟩ := Option.bind_eq_some_iff.mp ha
    cases ha
  · intro hs k he
    change (ps[k]?.getD ⟨.lazy, it.initp⟩).perm = .reservedIM at he
    cases hn : ps[k]? with
    | none =>
      rw [hn, Option.getD_none] at he
      have hne := is_fresh (dom it.iperm)
      rw [mem_dom, Bool.not_eq_true, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at hne
      apply hi.permsReservedIMProtected hs (fresh (dom it.iperm))
      rw [hne]
      exact he
    | some q =>
      have hsp := mem_apply_range'_spec _ _ k _ _ hf
      split at hsp
      · obtain ⟨q', heq, happ⟩ := hsp
        rw [hn] at heq he
        cases heq
        rw [Option.getD_some] at he
        have hrr := hreach _ _ _ _ happ
        rw [he] at hrr
        apply hi.permsReservedIMProtected hs k
        generalize (it.iperm[k]?.getD ⟨.lazy, it.initp⟩).perm = p at *
        rcases p with _|(_|_)|_|_|_|_ <;> first | rfl | contradiction
      · apply hi.permsReservedIMProtected hs k
        rwa [← hsp]
  · intro k q hn
    have hsp := mem_apply_range'_spec _ _ k _ _ hf
    split at hsp
    · obtain ⟨q', heq, happ⟩ := hsp
      rw [hn] at heq
      cases heq
      refine hlazy _ _ _ _ happ ?_
      cases hold : it.iperm[k]? with
      | some v => exact hi.permsValid _ _ hold
      | none => exact fun ha => (hi.defaultPermValid ha).elim
    · exact hi.permsValid k q (hsp.symm.trans hn)
  · intro hnd k q hn
    have hr := hi.permReachable hnd
    have hsp := mem_apply_range'_spec _ _ k _ _ hf
    split at hsp
    · obtain ⟨q', heq, happ⟩ := hsp
      rw [hn] at heq
      cases heq
      refine reach_transitive _ _ _ ?_ (hreach _ _ _ _ happ)
      cases hold : it.iperm[k]? with
      | some v => exact hr _ _ hold
      | none => exact reach_reflexive _ _ rfl
    · exact hr k q (hsp.symm.trans hn)

end

@[rocq_alias simuliris.tree_borrows.steps_wf.join_map_id_identical]
theorem join_map_id_identical (fn : Item → Option Item) (tr : Tree Item)
    (hf : ∀ it, ExistsNode (Eq it) tr → fn it = some it) : joinNodes (mapNodes fn tr) = some tr := by
  induction tr with
  | empty => rfl
  | branch it s c ihs ihc =>
    rw [mapNodes_branch, joinNodes, hf it (.inl rfl), Option.bind_some,
      ihs (fun x h => hf x (.inr (.inl h))), Option.bind_some,
      ihc (fun x h => hf x (.inr (.inr h))), Option.bind_some]

@[rocq_alias simuliris.tree_borrows.steps_wf.join_map_id_identical_or_fail]
theorem join_map_id_identical_or_fail {fn : Item → Option Item} {tr tr' : Tree Item}
    (hf : ∀ it x, ExistsNode (Eq it) tr → fn it = some x → x = it)
    (h : joinNodes (mapNodes fn tr) = some tr') : tr = tr' := by
  induction tr generalizing tr' with
  | empty => cases h; rfl
  | branch it s c ihs ihc =>
    rw [mapNodes_branch, joinNodes] at h
    obtain ⟨x, hx, h⟩ := Option.bind_eq_some_iff.mp h
    rw [hf it x (.inl rfl) hx] at h
    obtain ⟨s', hs, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨c', hc, h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    rw [ihs (fun y z h => hf y z (.inr (.inl h))) hs, ihc (fun y z h => hf y z (.inr (.inr h))) hc]

@[rocq_alias simuliris.tree_borrows.steps_wf.join_map_id_is_Some_identical]
theorem join_map_id_isSome_identical {P : Item → Bool} {tr tr' : Tree Item}
    (h : joinNodes (mapNodes (fun it => if P it then none else some it) tr) = some tr') :
    tr = tr' := by
  refine join_map_id_identical_or_fail ?_ h
  intro it x _ hx
  split at hx
  · contradiction
  · exact (Option.some.inj hx).symm

section
variable {b : Bool} {tr tr' : Tree Item} {acc : AccessKind} {cids : CallIdSet} {tg : Tag}
    {r : Range'} {nxtp : Tag} {nxtc : CallId}

@[rocq_alias simuliris.tree_borrows.steps_wf.memory_deallocate_wf]
theorem memory_deallocate_wf (hw : WfTree tr) (h : memoryDeallocate cids tg r tr = some tr') :
    WfTree tr' := by
  dsimp only [memoryDeallocate, memoryAccess, memoryAccessMaybeNonchildrenOnly] at h
  obtain ⟨t, ht, h⟩ := Option.bind_eq_some_iff.mp h
  have hm := tree_apply_access_wf hw ht
  rwa [← join_map_id_isSome_identical h]

@[rocq_alias simuliris.tree_borrows.steps_wf.memory_deallocate_compat_nexts]
theorem memory_deallocate_compat_nexts (hw : TreeItemsCompatNexts tr nxtp nxtc)
    (h : memoryDeallocate cids tg r tr = some tr') : TreeItemsCompatNexts tr' nxtp nxtc := by
  dsimp only [memoryDeallocate, memoryAccess, memoryAccessMaybeNonchildrenOnly] at h
  obtain ⟨t, ht, h⟩ := Option.bind_eq_some_iff.mp h
  have hm := tree_apply_access_compat_nexts (apply_access_perm_maybe_wf false .write)
    (apply_access_perm_maybe_reach false .write) hw ht
  rwa [← join_map_id_isSome_identical h]

@[rocq_alias simuliris.tree_borrows.steps_wf.memory_access_wf]
theorem memory_access_wf (hw : WfTree tr)
    (h : memoryAccessMaybeNonchildrenOnly b acc cids tg r tr = some tr') : WfTree tr' :=
  tree_apply_access_wf hw h

@[rocq_alias simuliris.tree_borrows.steps_wf.memory_access_tag_count]
theorem memory_access_tag_count (b : Bool) (acc : AccessKind) (cids : CallIdSet) (tg : Tag) (r : Range') :
    PreserveTreeTagCount (memoryAccessMaybeNonchildrenOnly b acc cids tg r) :=
  joinmap_preserve_tree_tag_count_dep
    (fn := fun t it => itemApplyAccess (maybeNonChildrenOnly b (applyAccessPerm acc)) cids (relDec t tg it.itag) r it)
    fun t => item_apply_access_preserves_metadata_dep (rel := fun it => relDec t tg it.itag)

@[rocq_alias simuliris.tree_borrows.steps_wf.memory_access_compat_nexts]
theorem memory_access_compat_nexts (hw : TreeItemsCompatNexts tr nxtp nxtc)
    (h : memoryAccessMaybeNonchildrenOnly b acc cids tg r tr = some tr') :
    TreeItemsCompatNexts tr' nxtp nxtc :=
  tree_apply_access_compat_nexts (apply_access_perm_maybe_wf b acc) (apply_access_perm_maybe_reach b acc) hw h

end

open Iris.Std

@[rocq_alias simuliris.tree_borrows.steps_wf.init_mem_singleton_dom]
theorem initMem_singleton_dom (blk : Block) (n : Int) {sz : Nat} (h : sz > 0) :
    ({blk} : GSet Block) = FiniteSet.map Prod.fst (dom (initMem (blk, n) sz ∅)) := by
  induction sz generalizing n with
  | zero => contradiction
  | succ sz ih =>
    rw [initMem, dom_insert, FiniteSet.map_union, FiniteSet.map_singleton]
    cases sz with
    | zero =>
      rw [initMem, dom_empty, FiniteSet.map_empty]
      exact LawfulSet.ext fun b => by simp
    | succ sz =>
      change _ = {blk} ∪ FiniteSet.map Prod.fst (dom (initMem (blk, n + 1) sz.succ ∅))
      rw [← ih _ (Nat.succ_pos _)]
      exact LawfulSet.ext fun b => by simp

@[rocq_alias simuliris.tree_borrows.steps_wf.same_blocks_init_extend]
theorem same_blocks_init_extend {h : Mem} (off : Int) {sz : Nat} {trs : Trees} (nxtp : Tag)
    (hn : sz > 0) (hs : SameBlocks h trs) :
    SameBlocks (initMem (freshBlock h, off) sz h) (extendTrees nxtp (freshBlock h) off sz trs) := by
  unfold SameBlocks at *
  rw [extendTrees, initMem_dom, dom_insert, FiniteSet.map_union, hs, ← initMem_singleton_dom _ _ hn]
  exact LawfulSet.ext fun b => by simp [or_comm]

@[rocq_alias simuliris.tree_borrows.steps_wf.wf_init_tree]
theorem wf_init_tree (t' : Tag) (off : Int) (sz : Nat) : WfTree (initTree t' off sz) := by
  intro tg h
  rcases h with he|h|h
  · change t' = tg at he
    subst tg
    simp [TreeUnique, initTree, treeCountTg_branch, treeCountTg_empty, hasTag, initialItem, IsTag]
  all_goals exact False.elim h

@[rocq_alias simuliris.tree_borrows.steps_wf.init_tree_compat_nexts]
theorem init_tree_compat_nexts (c : CallId) {t t' : Tag} (off : Int) (sz : Nat) (ht : t' < t) :
    TreeItemsCompatNexts (initTree t' off sz) t c := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, trivial, trivial⟩
  · rintro tg h
    change t' = tg at h
    exact h ▸ ht
  · intro cid h
    contradiction
  · exact fun h => by contradiction
  · intro h
    contradiction
  · intro k p h
    rcases mem_apply_range'_defined_lookup_Some _ _ _ _ _ h with ⟨_, rfl⟩|⟨_, hf⟩
    · exact fun _ => rfl
    · simp at hf
  · exact fun h => (h rfl).elim

@[rocq_alias simuliris.tree_borrows.steps_wf.init_tree_nonempty]
theorem init_tree_nonempty {t : Tag} {off : Int} {sz : Nat} (tr : Tree Item)
    (h : tr = initTree t off sz) : tr ≠ .empty := by
  subst tr
  intro h
  contradiction

@[rocq_alias simuliris.tree_borrows.steps_wf.init_tree_contains_only]
theorem init_tree_contains_only {tg1 : Tag} {off : Int} {sz : Nat} {tg2 : Tag}
    (h : TreeContains tg1 (initTree tg2 off sz)) : tg1 = tg2 := by
  rcases h with he|h|h
  · exact he.symm
  all_goals exact False.elim h

@[rocq_alias simuliris.tree_borrows.steps_wf.every_child_initial_tree]
theorem every_child_initial_tree {tg : Tag} {P : Item → Item → Prop} {it : Item}
    (hp : it.itag = tg → P it it) : EveryChild tg P (.branch it .empty .empty) :=
  ⟨fun ht => ⟨hp ht, trivial⟩, trivial, trivial⟩

@[rocq_alias simuliris.tree_borrows.steps_wf.extend_trees_more_init]
theorem extend_trees_more_init {trs : Trees} (n : Tag) (b : Block) (z : Int) (sz : Nat)
    (hw : EachTreeParentsMoreInit trs) : EachTreeParentsMoreInit (extendTrees n b z sz trs) := by
  intro blk tr h
  unfold extendTrees at h
  rcases lookup_insert_some.mp h with ⟨rfl, rfl⟩|⟨_, h⟩
  · intro tg
    exact every_child_initial_tree fun _ _ => id
  · exact hw _ _ h

@[rocq_alias simuliris.tree_borrows.steps_wf.extend_trees_more_active]
theorem extend_trees_more_active {trs : Trees} (n : Tag) (b : Block) (z : Int) (sz : Nat)
    (hw : EachTreeParentsMoreActive trs) : EachTreeParentsMoreActive (extendTrees n b z sz trs) := by
  intro blk tr h
  unfold extendTrees at h
  rcases lookup_insert_some.mp h with ⟨rfl, rfl⟩|⟨_, h⟩
  · intro tg
    exact every_child_initial_tree fun _ _ h => .inl h
  · exact hw _ _ h

@[rocq_alias simuliris.tree_borrows.steps_wf.extend_trees_not_disabled]
theorem extend_trees_not_disabled {C : CallIdSet} {trs : Trees} (n : Tag) (b : Block) (z : Int) (sz : Nat)
    (hw : EachTreeProtectedParentsNotDisabled C trs) : EachTreeProtectedParentsNotDisabled C (extendTrees n b z sz trs) := by
  intro blk tr h
  unfold extendTrees at h
  rcases lookup_insert_some.mp h with ⟨rfl, rfl⟩|⟨_, h⟩
  · intro tg l
    apply every_child_initial_tree
    rintro _ _ ⟨cid, hc, _⟩
    contradiction
  · exact hw _ _ h

@[rocq_alias simuliris.tree_borrows.steps_wf.extend_trees_no_active_cousins]
theorem extend_trees_no_active_cousins {C : CallIdSet} {trs : Trees} (n : Tag) (b : Block) (z : Int) (sz : Nat)
    (hw : EachTreeNoActiveCousins C trs) : EachTreeNoActiveCousins C (extendTrees n b z sz trs) := by
  intro blk tr h
  unfold extendTrees at h
  rcases lookup_insert_some.mp h with ⟨rfl, rfl⟩|⟨_, h⟩
  · intro tg1 it1 tg2 it2 off h₁ h₂ hrel
    apply (cousins_different _ _ hrel).elim
    rcases h₁.1 with h₁|h|h
    · rcases h₂.1 with h₂|h|h
      · exact h₁.symm.trans h₂
      all_goals exact False.elim h
    all_goals exact False.elim h
  · exact hw _ _ h

@[rocq_alias simuliris.tree_borrows.steps_wf.init_perms_lookup]
theorem init_perms_lookup (perm : Permission) (off : Int) (sz : Nat) (i : Int) :
    match (initPerms perm off sz)[i]? with
    | some p => p = ⟨.init, perm⟩ ∧ off ≤ i ∧ i < off + sz
    | none => ¬(off ≤ i ∧ i < off + sz) := by
  have h := mem_apply_range'_defined_spec (fun _ => LazyPermission.mk .init perm) (off, sz) i ∅ _ rfl
  unfold initPerms
  split at h
  · rename_i hr
    obtain ⟨v, hv, he⟩ := h
    rw [hv]
    exact ⟨he.symm, hr⟩
  · rename_i hr
    rw [h, Std.ExtTreeMap.getElem?_empty]
    exact hr

@[rocq_alias simuliris.tree_borrows.steps_wf.initial_item_init_mem]
theorem initial_item_init_mem (h : Mem) (tg : Tag) (sz : Nat) :
    let blk := freshBlock h
    RootInvariant blk (initialItem tg 0 sz) (initMem (blk, 0) sz h) := by
  refine ⟨rfl, rfl, ?_⟩
  intro off
  have hs := init_perms_lookup .active 0 sz off
  obtain ⟨h₁, h₂⟩ := initMem_lookup (freshBlock h, 0) sz h
  dsimp only [initialItem]
  cases hp : (initPerms .active 0 sz)[off]? with
  | some p =>
    rw [hp] at hs
    obtain ⟨rfl, h₀, hi⟩ := hs
    have hpos : (off.toNat : Int) = off := by omega
    have hm := h₁ off.toNat (by omega)
    simp only [shiftLoc, Int.zero_add, hpos] at hm
    exact Option.isSome_iff_exists.mpr ⟨_, hm⟩
  | none =>
    rw [hp] at hs
    have hm := is_fresh_block h off
    simp only [mem_dom, Bool.not_eq_true, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at hm
    refine (h₂ _ ?_).trans hm
    intro i hi he
    have he' := congrArg Prod.snd he
    change off = (0 : Int) + i at he'
    exact hs ⟨by omega, by omega⟩

@[rocq_alias simuliris.tree_borrows.steps_wf.init_mem_only_only_one_block]
theorem initMem_only_only_one_block (h : Mem) {l : Loc} (sz : Nat) {l2 : Loc}
    (hne : l.1 ≠ l2.1) : (initMem l sz h)[l2]? = h[l2]? := by
  apply (initMem_lookup l sz h).2
  intro i _ he
  have hfst := congrArg Prod.fst he.symm
  exact hne hfst

@[rocq_alias simuliris.tree_borrows.steps_wf.alloc_step_wf]
theorem alloc_step_wf {σ σ' : State} {e e' : Expr} {l : Block} {bor : Tag} {ptr : Range'}
    {efs : List Expr} (hm : MemExprStep σ.shp e (.alloc l bor ptr) σ'.shp e' efs)
    (hb : BorStep σ.strs σ.scs σ.snp σ.snc
      (.alloc l bor ptr) σ'.strs σ'.scs σ'.snp σ'.snc) (hw : StateWf σ) : StateWf σ' := by
  obtain ⟨h, trs, cids, p, c⟩ := σ
  obtain ⟨h', trs', cids', p', c'⟩ := σ'
  dsimp only at hm hb
  cases hm
  cases hb
  rename_i sz hf hn
  constructor
  · exact same_blocks_init_extend _ _ hn hw.dom
  · refine extend_trees_wf _ hw.treeUnq (wf_init_tree _ _ _) ?_
    intro b t tg ht hi ho
    have he := init_tree_contains_only hi
    subst tg
    exact tree_items_compat_next_not_containing ho (hw.treeCompat _ _ ht) (Int.le_refl _)
  · exact extend_trees_more_init _ _ _ _ hw.treeMoreInit
  · exact extend_trees_more_active _ _ _ _ hw.treeMoreActive
  · exact extend_trees_not_disabled _ _ _ _ hw.treeNotDisabled
  · exact extend_trees_no_active_cousins _ _ _ _ hw.treeNoActiveCousins
  · exact extend_trees_compat_nexts _
      (trees_compat_nexts_mono (Nat.le_succ _) (Nat.le_refl _) hw.treeCompat)
      (init_tree_compat_nexts _ _ _ (Nat.lt_succ_self _))
  · intro b t hx
    dsimp only [extendTrees] at hx
    rcases lookup_insert_some.mp hx with ⟨rfl, rfl⟩|⟨hne, hx⟩
    · exact ⟨initial_item_init_mem _ _ _, rfl⟩
    · have hr := hw.rootsActive b t hx
      cases t with
      | empty => exact hr
      | branch it s c =>
        refine ⟨⟨hr.1.1, hr.1.2.1, ?_⟩, hr.2⟩
        intro off
        dsimp only
        rw [initMem_only_only_one_block h _ (l := (freshBlock h, 0)) (l2 := (b, off)) hne.symm]
        exact hr.1.2.2 off
  · exact hw.cidAgree

@[rocq_alias simuliris.tree_borrows.steps_wf.trees_deallocate_isSome]
theorem trees_deallocate_isSome {trs : Trees} {cids : CallIdSet} {tg : Tag} {blk : Block} {m : Int} {sz : Nat}
    (h : (applyWithinTrees (memoryDeallocate cids tg (m, sz)) blk trs).isSome) :
    ∃ tr, trs[blk]? = some tr ∧ (memoryDeallocate cids tg (m, sz) tr).isSome := by
  unfold applyWithinTrees at h
  cases hx : trs[blk]? with
  | none => rw [hx] at h; contradiction
  | some tr =>
    refine ⟨tr, rfl, ?_⟩
    rw [hx, Option.bind_some] at h
    cases ht : memoryDeallocate cids tg (m, sz) tr with
    | none => rw [ht] at h; contradiction
    | some => rfl

section
variable {b1 : Bool} {acc : AccessKind} {rd : RelPos} {b : Bool} {op np : LazyPermission}

@[rocq_alias simuliris.tree_borrows.steps_wf.maybe_non_children_only_more_init]
theorem maybe_non_children_only_more_init
    (h : maybeNonChildrenOnly b1 (applyAccessPerm acc) rd b op = some np)
    (hi : op.initialized = .init) : np.initialized = .init := by
  rcases maybe_non_children_only_effect_or_nop b1 (applyAccessPerm acc) rd with he|he <;> rw [he] at h
  · dsimp only [applyAccessPerm] at h
    obtain ⟨x, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨y, _, h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    dsimp only
    rw [hi]
    rfl
  · cases h; exact hi

@[rocq_alias simuliris.tree_borrows.steps_wf.maybe_non_children_only_more_disabled]
theorem maybe_non_children_only_more_disabled
    (h : maybeNonChildrenOnly b1 (applyAccessPerm acc) rd b op = some np)
    (hd : op.perm = .disabled) : np.perm = .disabled := by
  rcases maybe_non_children_only_effect_or_nop b1 (applyAccessPerm acc) rd with he|he <;> rw [he] at h
  · dsimp only [applyAccessPerm] at h
    obtain ⟨x, hx, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨y, hy, h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    rw [hd] at hx
    cases acc <;> cases rd <;> cases hx
    all_goals split at hy <;> cases b <;> cases hy <;> rfl
  · cases h; exact hd

@[rocq_alias simuliris.tree_borrows.steps_wf.most_init_is_init]
theorem most_init_is_init (m1 m2 : PermInit) :
    mostInit m1 m2 = .init ↔ m1 = .init ∨ m2 = .init := by
  cases m1 <;> cases m2 <;> simp [mostInit]

end

section
variable {b : Bool} {tr tr' : Tree Item} {acc : AccessKind} {cids : CallIdSet} {tg : Tag} {r : Range'}

-- Both option binds, including the check on the result of a protected access.
private theorem access_perm_parts {rel : RelPos} {ip : Bool} {p q : LazyPermission}
    (h : applyAccessPerm acc rel ip p = some q) :
    applyAccessPermInner acc rel ip p.perm = some q.perm ∧
    q.initialized = mostInit p.initialized (requiresInit rel) ∧
    (q.initialized = .init → ip → q.perm ≠ .disabled) := by
  dsimp only [applyAccessPerm] at h
  obtain ⟨x, hx, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨y, hy, h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  split at hy
  · rename_i hi
    cases ip
    · cases hy; exact ⟨hx, rfl, fun _ hb => by contradiction⟩
    · cases x <;> cases hy <;> exact ⟨hx, rfl, fun _ _ he => by contradiction⟩
  · rename_i hi
    cases hy
    exact ⟨hx, rfl, fun he => by rw [hi] at he; contradiction⟩

@[rocq_alias simuliris.tree_borrows.steps_wf.memory_access_compat_parents_more_init]
theorem memory_access_compat_parents_more_init (hw : WfTree tr) (ha : TreeContains tg tr)
    (hp : ParentsMoreInit tr)
    (h : memoryAccessMaybeNonchildrenOnly b acc cids tg r tr = some tr') :
    ParentsMoreInit tr' := by
  have hua := hw tg ha
  intro par
  have hc := memory_access_tag_count b acc cids tg r
  by_cases he : TreeContains par tr
  case neg =>
    apply every_child_not_in
    rwa [← count_0_not_exists, ← hc _ _ _ h, count_0_not_exists]
  have hup := hw _ he
  have hw' := preserve_tag_count_wf hc hw h
  have hup' : TreeUnique par tr' := by rwa [TreeUnique, ← hc _ _ _ h]
  apply (every_child_ParentChildIn _ _ _ hw' hup').mpr
  intro ip' hdp' cld huc' hpc'
  obtain ⟨ic', hdc'⟩ := unique_lookup _ _ huc'
  apply (everyNode_eqv_universal _ _).mpr
  intro i hi ht
  have heq := (everyNode_eqv_universal _ _).mp hdc' i hi ht
  subst i
  have huc : TreeUnique cld tr := by rwa [TreeUnique, hc _ _ _ h]
  obtain ⟨ic, hdc⟩ := unique_lookup _ _ huc
  obtain ⟨ip, hdp⟩ := unique_lookup _ _ hup
  unfold memoryAccessMaybeNonchildrenOnly at h
  obtain ⟨jp, hjp, hep, hdp₂⟩ := apply_access_spec_per_node (unique_exists hup) hdp h
  have heqp := tree_determined_unify hep hdp₂ hdp'
  subst jp
  obtain ⟨jc, hjc, hec, hdc₂⟩ := apply_access_spec_per_node (unique_exists huc) hdc h
  have heqc := tree_determined_unify hec hdc₂ hdc'
  subst jc
  have hpc := (access_eqv_rel h).mpr hpc'
  have hpred := (every_child_ParentChildIn _ _ _ hw hup).mp (hp par) _ hdp _ huc hpc
  have htc := tree_determined_specifies_tag _ _ _ (unique_exists huc) hdc
  have htp := tree_determined_specifies_tag _ _ _ (unique_exists hup) hdp
  have hold := (everyNode_eqv_universal _ _).mp hpred ic
    (exists_determined_exists _ _ _ (unique_exists huc) hdc) htc
  dsimp only [itemApplyAccess, permissionsApplyRange'] at hjp hjc
  obtain ⟨pp, hmP, hjp⟩ := Option.bind_eq_some_iff.mp hjp.symm
  obtain ⟨pc, hmC, hjc⟩ := Option.bind_eq_some_iff.mp hjc.symm
  cases hjp
  cases hjc
  intro l
  specialize hold l
  have hsp := mem_apply_range'_spec _ _ l _ _ hmP
  have hsc := mem_apply_range'_spec _ _ l _ _ hmC
  dsimp only [itemLookup]
  by_cases hr : Range'Contains r l
  case neg =>
    rw [ite_eq_right hr] at hsp hsc
    rw [hsp, hsc]
    exact hold
  rw [ite_eq_left hr] at hsp hsc
  obtain ⟨qp, hqp, hap⟩ := hsp
  obtain ⟨qc, hqc, hac⟩ := hsc
  simp only [hqp, hqc, Option.getD_some]
  change maybeNonChildrenOnly b (applyAccessPerm acc) (relDec tr tg ip.itag)
    (decide (ProtectorIsActive ip.iprot cids)) (itemLookup ip l) = some qp at hap
  change maybeNonChildrenOnly b (applyAccessPerm acc) (relDec tr tg ic.itag)
    (decide (ProtectorIsActive ic.iprot cids)) (itemLookup ic l) = some qc at hac
  rw [htp] at hap
  rw [htc] at hac
  rcases maybe_non_children_only_effect_or_nop_strong b (applyAccessPerm acc) (relDec tr tg cld)
    with heff|hnop
  · obtain ⟨hef, hf⟩ := heff (decide (ProtectorIsActive ic.iprot cids)) (itemLookup ic l)
    rw [hef] at hac
    dsimp only [applyAccessPerm] at hac
    obtain ⟨x, _, hac⟩ := Option.bind_eq_some_iff.mp hac
    obtain ⟨y, _, hac⟩ := Option.bind_eq_some_iff.mp hac
    cases hac
    intro hi
    rcases (most_init_is_init _ _).mp hi with hpre|hchild
    · exact maybe_non_children_only_more_init hap (hold hpre)
    by_cases hct : ParentChildIn cld tg tr
    case neg =>
      rw [relDec, ite_eq_right hct] at hchild
      contradiction
    have hpt := ParentChild_transitive _ _ _ _ hpc hct
    cases b with
    | false =>
      dsimp only [maybeNonChildrenOnly, Bool.false_eq_true, ite_false, applyAccessPerm] at hap
      obtain ⟨xp, _, hap⟩ := Option.bind_eq_some_iff.mp hap
      obtain ⟨yp, _, hap⟩ := Option.bind_eq_some_iff.mp hap
      cases hap
      apply (most_init_is_init _ _).mpr
      right
      rw [relDec, ite_eq_left hpt]
      rfl
    | true =>
      rcases hf with hf|_
      · exact (hf rfl).elim
      rw [relDec, ite_eq_left hpt] at hap
      dsimp only [maybeNonChildrenOnly, nonchildrenOnly, ite_true, applyAccessPerm] at hap
      obtain ⟨xp, _, hap⟩ := Option.bind_eq_some_iff.mp hap
      obtain ⟨yp, _, hap⟩ := Option.bind_eq_some_iff.mp hap
      cases hap
      dsimp only
      rw [most_init_comm]
      rfl
  · obtain ⟨hn, hb, imm, hrel⟩ := hnop (decide (ProtectorIsActive ic.iprot cids)) (itemLookup ic l)
    subst b
    rw [hn] at hac
    cases hac
    intro hi
    cases hlook : ic.iperm[l]? with
    | none => unfold itemLookup at hi; rw [hlook] at hi; contradiction
    | some _ => exact maybe_non_children_only_more_init hap (hold hi)

private theorem foreign_not_active {p : LazyPermission} {q : LazyPermission}
    {fr : ForeignRelPos} {ip : Bool} (h : applyAccessPerm acc (.foreign fr) ip p = some q)
    (ha : q.perm = .active) : False := by
  have hx := (access_perm_parts h).1
  rw [ha] at hx
  rcases p with ⟨_, (_ | (_ | _) | _ | _ | _ | _)⟩ <;> cases ip <;> cases acc <;> cases hx

private theorem child_keeps_active_or_cell {p q : LazyPermission} {ch : ChildRelPos} {ip : Bool}
    (h : applyAccessPerm acc (.child ch) ip p = some q) (hp : p.perm = .active ∨ p.perm = .cell) :
    q.perm = .active ∨ q.perm = .cell := by
  have hx := (access_perm_parts h).1
  rcases hp with hp|hp <;> rw [hp] at hx <;> cases acc <;>
    first | exact .inl (Option.some.inj hx.symm) | exact .inr (Option.some.inj hx.symm)

private theorem effect_or_skip (b : Bool) (acc : AccessKind) (rel : RelPos)
    (ip : Bool) (p : LazyPermission) :
    (maybeNonChildrenOnly b (applyAccessPerm acc) rel ip p = applyAccessPerm acc rel ip p ∧
      (b ≠ true ∨ ∀ imm, rel ≠ .foreign (.parent imm))) ∨
    (maybeNonChildrenOnly b (applyAccessPerm acc) rel ip p = some p ∧
      b = true ∧ ∃ imm, rel = .foreign (.parent imm)) :=
  (maybe_non_children_only_effect_or_nop_strong b (applyAccessPerm acc) rel).imp
    (fun h => h ip p) (fun h => h ip p)

@[rocq_alias simuliris.tree_borrows.steps_wf.memory_access_compat_parents_more_active]
theorem memory_access_compat_parents_more_active (hw : WfTree tr) (ha : TreeContains tg tr)
    (hp : ParentsMoreActive tr)
    (h : memoryAccessMaybeNonchildrenOnly b acc cids tg r tr = some tr') :
    ParentsMoreActive tr' := by
  have hua := hw tg ha
  intro par
  have hc := memory_access_tag_count b acc cids tg r
  by_cases he : TreeContains par tr
  case neg =>
    apply every_child_not_in
    rwa [← count_0_not_exists, ← hc _ _ _ h, count_0_not_exists]
  have hup := hw _ he
  have hw' := preserve_tag_count_wf hc hw h
  have hup' : TreeUnique par tr' := by rwa [TreeUnique, ← hc _ _ _ h]
  apply (every_child_ParentChildIn _ _ _ hw' hup').mpr
  intro ip' hdp' cld huc' hpc'
  obtain ⟨ic', hdc'⟩ := unique_lookup _ _ huc'
  apply (everyNode_eqv_universal _ _).mpr
  intro i hi ht
  have heq := (everyNode_eqv_universal _ _).mp hdc' i hi ht
  subst i
  have huc : TreeUnique cld tr := by rwa [TreeUnique, hc _ _ _ h]
  obtain ⟨ic, hdc⟩ := unique_lookup _ _ huc
  obtain ⟨ip, hdp⟩ := unique_lookup _ _ hup
  unfold memoryAccessMaybeNonchildrenOnly at h
  obtain ⟨jp, hjp, hep, hdp₂⟩ := apply_access_spec_per_node (unique_exists hup) hdp h
  have heqp := tree_determined_unify hep hdp₂ hdp'
  subst jp
  obtain ⟨jc, hjc, hec, hdc₂⟩ := apply_access_spec_per_node (unique_exists huc) hdc h
  have heqc := tree_determined_unify hec hdc₂ hdc'
  subst jc
  have hpc := (access_eqv_rel h).mpr hpc'
  have hpred := (every_child_ParentChildIn _ _ _ hw hup).mp (hp par) _ hdp _ huc hpc
  have htc := tree_determined_specifies_tag _ _ _ (unique_exists huc) hdc
  have htp := tree_determined_specifies_tag _ _ _ (unique_exists hup) hdp
  have hold := (everyNode_eqv_universal _ _).mp hpred ic
    (exists_determined_exists _ _ _ (unique_exists huc) hdc) htc
  dsimp only [itemApplyAccess, permissionsApplyRange'] at hjp hjc
  obtain ⟨pp, hmP, hjp⟩ := Option.bind_eq_some_iff.mp hjp.symm
  obtain ⟨pc, hmC, hjc⟩ := Option.bind_eq_some_iff.mp hjc.symm
  cases hjp
  cases hjc
  intro l
  specialize hold l
  have hsp := mem_apply_range'_spec _ _ l _ _ hmP
  have hsc := mem_apply_range'_spec _ _ l _ _ hmC
  dsimp only [itemLookup]
  by_cases hr : Range'Contains r l
  case neg =>
    rw [ite_eq_right hr] at hsp hsc
    rw [hsp, hsc]
    exact hold
  rw [ite_eq_left hr] at hsp hsc
  obtain ⟨qp, hqp, hap⟩ := hsp
  obtain ⟨qc, hqc, hac⟩ := hsc
  simp only [hqp, hqc, Option.getD_some]
  change maybeNonChildrenOnly b (applyAccessPerm acc) (relDec tr tg ip.itag)
    (decide (ProtectorIsActive ip.iprot cids)) (itemLookup ip l) = some qp at hap
  change maybeNonChildrenOnly b (applyAccessPerm acc) (relDec tr tg ic.itag)
    (decide (ProtectorIsActive ic.iprot cids)) (itemLookup ic l) = some qc at hac
  rw [htp] at hap
  rw [htc] at hac
  by_cases hct : ParentChildIn cld tg tr
  · rcases effect_or_skip b acc (relDec tr tg cld) (decide (ProtectorIsActive ic.iprot cids)) (itemLookup ic l)
      with ⟨ec, _⟩|⟨_, _, _, hbad⟩
    case inr => rw [relDec, ite_eq_left hct] at hbad; contradiction
    rw [ec, relDec, ite_eq_left hct] at hac
    intro hactive
    have hxc := (access_perm_parts hac).1
    rw [hactive] at hxc
    have hpt := ParentChild_transitive _ _ _ _ hpc hct
    rcases effect_or_skip b acc (relDec tr tg par) (decide (ProtectorIsActive ip.iprot cids)) (itemLookup ip l)
      with ⟨ep, _⟩|⟨_, _, _, hbad⟩
    case inr => rw [relDec, ite_eq_left hpt] at hbad; contradiction
    rw [ep, relDec, ite_eq_left hpt] at hap
    cases acc with
    | read =>
      apply child_keeps_active_or_cell hap
      apply hold
      generalize (itemLookup ic l).perm = p at hxc ⊢
      cases p <;> cases hxc
      rfl
    | write =>
      have hxp := (access_perm_parts hap).1
      generalize (itemLookup ip l).perm = p at hxp
      generalize decide (ProtectorIsActive ip.iprot cids) = bp at hxp
      rcases p with _|(_|_)|_|_|_|_ <;> cases bp <;>
        first | exact .inl (Option.some.inj hxp.symm) | exact .inr (Option.some.inj hxp.symm) | cases hxp
  by_cases hpt : ParentChildIn par tg tr
  · rcases effect_or_skip b acc (relDec tr tg par) (decide (ProtectorIsActive ip.iprot cids)) (itemLookup ip l)
      with ⟨ep, _⟩|⟨_, _, _, hbad⟩
    case inr => rw [relDec, ite_eq_left hpt] at hbad; contradiction
    rw [ep, relDec, ite_eq_left hpt] at hap
    intro hactive
    rcases effect_or_skip b acc (relDec tr tg cld) (decide (ProtectorIsActive ic.iprot cids)) (itemLookup ic l)
      with ⟨ec, _⟩|⟨ec, _⟩ <;> rw [ec] at hac
    · rw [relDec, ite_eq_right hct] at hac
      exact (foreign_not_active hac hactive).elim
    · cases hac
      exact child_keeps_active_or_cell hap (hold hactive)
  rcases effect_or_skip b acc (relDec tr tg par) (decide (ProtectorIsActive ip.iprot cids)) (itemLookup ip l)
    with ⟨ep, hfp⟩|⟨ep, hb, _, hrp⟩ <;> rw [ep] at hap
  · rcases effect_or_skip b acc (relDec tr tg cld) (decide (ProtectorIsActive ic.iprot cids)) (itemLookup ic l)
      with ⟨ec, _⟩|⟨_, hb, _, hrc⟩
    · rw [ec, relDec, ite_eq_right hct] at hac
      exact fun ha => (foreign_not_active hac ha).elim
    · subst b
      rw [relDec, ite_eq_right hct] at hrc
      rw [relDec, ite_eq_right hpt] at hfp
      by_cases htc' : ParentChildIn tg cld tr
      case neg => rw [ite_eq_right htc'] at hrc; cases hrc
      rcases hfp with hno|hnop
      · exact (hno rfl).elim
      by_cases htp' : ParentChildIn tg par tr
      · rw [ite_eq_left htp'] at hnop
        exact (hnop _ rfl).elim
      exact (cousins_have_disjoint_children tg par huc hua hup
        (by rw [relDec, ite_eq_right hpt, ite_eq_right htp']) htc' hpc).elim
  · cases hap
    subst b
    rw [relDec, ite_eq_right hpt] at hrp
    by_cases htp' : ParentChildIn tg par tr
    case neg => rw [ite_eq_right htp'] at hrp; cases hrp
    rw [relDec, ite_eq_right hct, ite_eq_left (ParentChild_transitive _ _ _ _ htp' hpc)] at hac
    cases hac
    exact hold

@[rocq_alias simuliris.tree_borrows.steps_wf.memory_access_compat_parents_not_disabled]
theorem memory_access_compat_parents_not_disabled (hw : WfTree tr) (ha : TreeContains tg tr)
    (hinit : ParentsMoreInit tr') (hp : ProtectedParentsNotDisabled cids tr)
    (h : memoryAccessMaybeNonchildrenOnly b acc cids tg r tr = some tr') :
    ProtectedParentsNotDisabled cids tr' := by
  have hua := hw tg ha
  intro par l
  have hc := memory_access_tag_count b acc cids tg r
  by_cases he : TreeContains par tr
  case neg =>
    apply every_child_not_in
    rwa [← count_0_not_exists, ← hc _ _ _ h, count_0_not_exists]
  have hup := hw _ he
  have hw' := preserve_tag_count_wf hc hw h
  have hup' : TreeUnique par tr' := by rwa [TreeUnique, ← hc _ _ _ h]
  apply (every_child_ParentChildIn _ _ _ hw' hup').mpr
  intro ip' hdp' cld huc' hpc'
  obtain ⟨ic', hdc'⟩ := unique_lookup _ _ huc'
  apply (everyNode_eqv_universal _ _).mpr
  intro i hi ht
  have heq := (everyNode_eqv_universal _ _).mp hdc' i hi ht
  subst i
  have huc : TreeUnique cld tr := by rwa [TreeUnique, hc _ _ _ h]
  obtain ⟨ic, hdc⟩ := unique_lookup _ _ huc
  obtain ⟨ip, hdp⟩ := unique_lookup _ _ hup
  unfold memoryAccessMaybeNonchildrenOnly at h
  obtain ⟨jp, hjp, hep, hdp₂⟩ := apply_access_spec_per_node (unique_exists hup) hdp h
  have heqp := tree_determined_unify hep hdp₂ hdp'
  subst jp
  obtain ⟨jc, hjc, hec, hdc₂⟩ := apply_access_spec_per_node (unique_exists huc) hdc h
  have heqc := tree_determined_unify hec hdc₂ hdc'
  subst jc
  have hpc := (access_eqv_rel h).mpr hpc'
  have hpi := (every_child_ParentChildIn _ _ _ hw' hup').mp (hinit par) _ hdp' _ huc' hpc'
  have hii := (everyNode_eqv_universal _ _).mp hpi ic'
    (exists_determined_exists _ _ _ hec hdc') (tree_determined_specifies_tag _ _ _ hec hdc') l
  have hpred := (every_child_ParentChildIn _ _ _ hw hup).mp (hp par l) _ hdp _ huc hpc
  have htc := tree_determined_specifies_tag _ _ _ (unique_exists huc) hdc
  have htp := tree_determined_specifies_tag _ _ _ (unique_exists hup) hdp
  have hold := (everyNode_eqv_universal _ _).mp hpred ic
    (exists_determined_exists _ _ _ (unique_exists huc) hdc) htc
  dsimp only [itemApplyAccess, permissionsApplyRange'] at hjp hjc
  obtain ⟨pp, hmP, hjp⟩ := Option.bind_eq_some_iff.mp hjp.symm
  obtain ⟨pc, hmC, hjc⟩ := Option.bind_eq_some_iff.mp hjc.symm
  cases hjp
  cases hjc
  unfold ItemProtectedAllParentsNotDisabled at hold ⊢
  have hsp := mem_apply_range'_spec _ _ l _ _ hmP
  have hsc := mem_apply_range'_spec _ _ l _ _ hmC
  dsimp only [itemLookup] at hii ⊢
  by_cases hr : Range'Contains r l
  case neg =>
    rw [ite_eq_right hr] at hsp hsc
    rw [hsp, hsc]
    exact hold
  rw [ite_eq_left hr] at hsp hsc
  obtain ⟨qp, hqp, hap⟩ := hsp
  obtain ⟨qc, hqc, hac⟩ := hsc
  simp only [hqp, hqc, Option.getD_some] at hii ⊢
  change maybeNonChildrenOnly b (applyAccessPerm acc) (relDec tr tg ip.itag)
    (decide (ProtectorIsActive ip.iprot cids)) (itemLookup ip l) = some qp at hap
  change maybeNonChildrenOnly b (applyAccessPerm acc) (relDec tr tg ic.itag)
    (decide (ProtectorIsActive ic.iprot cids)) (itemLookup ic l) = some qc at hac
  rw [htp] at hap
  rw [htc] at hac
  intro hi hprot
  by_cases hpt : ParentChildIn par tg tr
  · rcases effect_or_skip b acc (relDec tr tg par) (decide (ProtectorIsActive ip.iprot cids)) (itemLookup ip l)
      with ⟨ep, _⟩|⟨_, _, _, hbad⟩
    case inr => rw [relDec, ite_eq_left hpt] at hbad; contradiction
    rw [ep, relDec, ite_eq_left hpt] at hap
    left
    intro hd
    have hxp := (access_perm_parts hap).1
    rw [hd] at hxp
    generalize (itemLookup ip l).perm = p at hxp
    generalize decide (ProtectorIsActive ip.iprot cids) = bp at hxp
    rcases p with _|(_|_)|_|_|_|_ <;> cases bp <;> cases acc <;> cases hxp
  have hct : ¬ParentChildIn cld tg tr :=
    fun hct => hpt (ParentChild_transitive _ _ _ _ hpc hct)
  rcases effect_or_skip b acc (relDec tr tg par) (decide (ProtectorIsActive ip.iprot cids)) (itemLookup ip l)
    with ⟨ep, hfp⟩|⟨ep, hb, _, hrp⟩ <;> rw [ep] at hap
  case inr =>
    subst b
    rw [relDec, ite_eq_right hpt] at hrp
    by_cases htp' : ParentChildIn tg par tr
    case neg => rw [ite_eq_right htp'] at hrp; cases hrp
    rw [relDec, ite_eq_right hct, ite_eq_left (ParentChild_transitive _ _ _ _ htp' hpc)] at hac
    cases hap
    cases hac
    exact hold hi hprot
  obtain ⟨hxp, hip, hvp⟩ := access_perm_parts hap
  have hip' := hii hi
  rw [relDec, ite_eq_right hpt, requiresInit, most_init_comm] at hip
  rcases effect_or_skip b acc (relDec tr tg cld) (decide (ProtectorIsActive ic.iprot cids)) (itemLookup ic l)
    with ⟨ec, _⟩|⟨_, hb, _, hrc⟩
  case inr =>
    subst b
    rcases hfp with hf|hnop
    · exact (hf rfl).elim
    rw [relDec, ite_eq_right hpt] at hnop
    by_cases htp' : ParentChildIn tg par tr
    · rw [ite_eq_left htp'] at hnop
      exact (hnop _ rfl).elim
    rw [relDec, ite_eq_right hct] at hrc
    by_cases htc' : ParentChildIn tg cld tr
    case neg => rw [ite_eq_right htc'] at hrc; cases hrc
    exact (cousins_have_disjoint_children par tg huc hup hua
      (by rw [relDec, ite_eq_right htp', ite_eq_right hpt]) hpc htc').elim
  rw [ec] at hac
  rw [relDec, ite_eq_right hpt] at hxp
  obtain ⟨hxc, hic, hvc⟩ := access_perm_parts hac
  rw [relDec, ite_eq_right hct, requiresInit, most_init_comm] at hic
  rw [relDec, ite_eq_right hct] at hxc
  have hio : (itemLookup ic l).initialized = .init := hic.symm.trans hi
  cases acc with
  | read =>
    by_cases hbp : ProtectorIsActive ip.iprot cids
    · exact .inl (hvp hip' (decide_eq_true hbp))
    rw [decide_eq_false hbp] at hxp
    rcases hold hio hprot with hpnd|hcc
    · left
      intro hd
      rw [hd] at hxp
      generalize (itemLookup ip l).perm = p at hxp hpnd
      rcases p with _|(_|_)|_|_|_|_ <;> first | exact hpnd rfl | cases hxp
    · rw [hcc] at hxc
      exact .inr (Option.some.inj hxc.symm)
  | write =>
    by_cases hcc : (itemLookup ic l).perm = .cell
    · rw [hcc] at hxc
      exact .inr (Option.some.inj hxc.symm)
    rcases hold hio hprot with _|he
    case inr => exact (hcc he).elim
    left
    intro hd
    by_cases hbp : ProtectorIsActive ip.iprot cids
    · exact hvp hip' (decide_eq_true hbp) hd
    have hv := hvc hi (decide_eq_true hprot)
    rw [decide_eq_true hprot] at hxc
    generalize (itemLookup ic l).perm = p at hxc hcc
    rcases p with _|(_|_)|_|_|_|_ <;>
      first | exact hcc rfl | exact hv (Option.some.inj hxc.symm)

-- The two foreign branches of the cousin proof share these permission cases.
private theorem foreign_write_excludes {it : Item} {l : Int} {q : LazyPermission}
    {fr : ForeignRelPos} (h : applyAccessPerm .write (.foreign fr)
      (decide (ProtectorIsActive it.iprot cids)) (itemLookup it l) = some q)
    (hp : (ProtectorIsActive it.iprot cids ∧ q.perm ≠ .cell) ∨
      q.perm = .frozen ∨ q.perm = .reserved .activable ∨ q.perm = .reserved .conflicted)
    (hi : q.initialized = .init) : False := by
  obtain ⟨hx, _, hv⟩ := access_perm_parts h
  generalize (itemLookup it l).perm = p at hx
  rcases hp with ⟨hprot, hnc⟩|hp
  · rw [decide_eq_true hprot] at hx
    have hd := hv hi (decide_eq_true hprot)
    rcases p with _|(_|_)|_|_|_|_ <;>
      first | exact hnc (Option.some.inj hx.symm) | exact hd (Option.some.inj hx.symm)
  · generalize decide (ProtectorIsActive it.iprot cids) = b at hx
    rcases hp with hp|hp|hp <;> rw [hp] at hx <;>
      rcases p with _|(_|_)|_|_|_|_ <;> cases b <;> cases hx

private theorem foreign_read_origin {it : Item} {l : Int} {q : LazyPermission}
    {fr : ForeignRelPos} (h : applyAccessPerm .read (.foreign fr)
      (decide (ProtectorIsActive it.iprot cids)) (itemLookup it l) = some q)
    (hp : (ProtectorIsActive it.iprot cids ∧ q.perm ≠ .cell) ∨
      q.perm = .frozen ∨ q.perm = .reserved .activable ∨ q.perm = .reserved .conflicted)
    (hi : q.initialized = .init) : ActiveOrProtInit cids it l := by
  obtain ⟨hx, hinit, _⟩ := access_perm_parts h
  rw [requiresInit, most_init_comm] at hinit
  have ho : (itemLookup it l).initialized = .init := hinit.symm.trans hi
  unfold ActiveOrProtInit
  generalize (itemLookup it l).perm = p at hx ⊢
  rcases p with _|(_|_)|_|_|_|_
  · have he : q.perm = .cell := Option.some.inj hx.symm
    rcases hp with ⟨_, hn⟩|hp
    · exact (hn he).elim
    · simp [he] at hp
  · exact .inr ⟨.inr (.inr (.inr rfl)), ho⟩
  · exact .inr ⟨.inr (.inr (.inl rfl)), ho⟩
  · have he : q.perm = .reservedIM := Option.some.inj hx.symm
    rw [he] at hp
    exact .inr ⟨hp, ho⟩
  · exact .inl rfl
  · exact .inr ⟨.inr (.inl rfl), ho⟩
  · have he : q.perm = .disabled := Option.some.inj hx.symm
    rw [he] at hp
    exact .inr ⟨hp, ho⟩

private theorem read_active_origin {p q : LazyPermission} {ip : Bool} {rel : RelPos}
    (h : applyAccessPerm .read rel ip p = some q) (ha : q.perm = .active) : p.perm = .active := by
  rcases rel with fr|ch
  · exact (foreign_not_active h ha).elim
  · have hx := (access_perm_parts h).1
    rw [ha] at hx
    generalize p.perm = v at hx ⊢
    cases v <;> cases hx
    rfl

@[rocq_alias simuliris.tree_borrows.steps_wf.memory_access_compat_no_active_cousins]
theorem memory_access_compat_no_active_cousins (hw : WfTree tr) (ha : TreeContains tg tr)
    (hp : NoActiveCousins cids tr)
    (h : memoryAccessMaybeNonchildrenOnly b acc cids tg r tr = some tr') :
    NoActiveCousins cids tr' := by
  intro t₁ i₁' t₂ i₂' l hl₁' hl₂' hrel ha₁ ha₂
  unfold memoryAccessMaybeNonchildrenOnly at h
  rw [← access_same_rel_dec h] at hrel
  have hc := memory_access_tag_count b acc cids tg r
  have hw' := preserve_tag_count_wf hc hw h
  have hu₁ : TreeUnique t₁ tr := by rw [TreeUnique, hc _ _ _ h]; exact hw' _ hl₁'.1
  have hu₂ : TreeUnique t₂ tr := by rw [TreeUnique, hc _ _ _ h]; exact hw' _ hl₂'.1
  obtain ⟨i₁, hl₁⟩ := unique_implies_lookup hu₁
  obtain ⟨i₂, hl₂⟩ := unique_implies_lookup hu₂
  obtain ⟨j₁, hj₁, hd₁⟩ := apply_access_spec_per_node hl₁.1 hl₁.2 h
  have he₁ := tree_lookup_unique _ _ _ _ hd₁ hl₁'
  subst j₁
  obtain ⟨j₂, hj₂, hd₂⟩ := apply_access_spec_per_node hl₂.1 hl₂.2 h
  have he₂ := tree_lookup_unique _ _ _ _ hd₂ hl₂'
  subst j₂
  dsimp only [itemApplyAccess, permissionsApplyRange'] at hj₁ hj₂
  obtain ⟨m₁, hm₁, hj₁⟩ := Option.bind_eq_some_iff.mp hj₁.symm
  obtain ⟨m₂, hm₂, hj₂⟩ := Option.bind_eq_some_iff.mp hj₂.symm
  cases hj₁
  cases hj₂
  have hs₁ := mem_apply_range'_spec _ _ l _ _ hm₁
  have hs₂ := mem_apply_range'_spec _ _ l _ _ hm₂
  dsimp only [ActiveOrProtInit, itemLookup] at ha₁ ha₂
  by_cases hr : Range'Contains r l
  case neg =>
    rw [ite_eq_right hr] at hs₁ hs₂
    rw [hs₁] at ha₁
    rw [hs₂] at ha₂
    exact hp _ _ _ _ _ hl₁ hl₂ hrel ha₁ ha₂
  rw [ite_eq_left hr] at hs₁ hs₂
  obtain ⟨q₁, hq₁, h₁⟩ := hs₁
  obtain ⟨q₂, hq₂, h₂⟩ := hs₂
  rw [hq₁, Option.getD_some] at ha₁
  rw [hq₂, Option.getD_some] at ha₂
  change maybeNonChildrenOnly b (applyAccessPerm acc) (relDec tr tg i₁.itag)
    (decide (ProtectorIsActive i₁.iprot cids)) (itemLookup i₁ l) = some q₁ at h₁
  change maybeNonChildrenOnly b (applyAccessPerm acc) (relDec tr tg i₂.itag)
    (decide (ProtectorIsActive i₂.iprot cids)) (itemLookup i₂ l) = some q₂ at h₂
  rw [tree_lookup_correct_tag hl₁, relDec] at h₁
  rw [tree_lookup_correct_tag hl₂, relDec] at h₂
  by_cases hpt₁ : ParentChildIn t₁ tg tr <;> by_cases hpt₂ : ParentChildIn t₂ tg tr
  · exact cousins_have_disjoint_children _ _ (hw _ ha) (hw _ hl₁.1) (hw _ hl₂.1) hrel hpt₁ hpt₂
  · have hn : ¬ParentChildIn tg t₂ tr := by
      intro he
      have hh := rel_dec_flip _ _ _ _ hrel
      rw [relDec, ite_eq_left (ParentChild_transitive _ _ _ _ hpt₁ he)] at hh
      contradiction
    rw [ite_eq_right hpt₂, ite_eq_right hn,
      maybe_non_children_only_no_effect _ _ _ _ _ (fun _ e => by cases e)] at h₂
    exact foreign_not_active h₂ ha₂
  · have hn : ¬ParentChildIn tg t₁ tr := by
      intro he
      rw [relDec, ite_eq_left (ParentChild_transitive _ _ _ _ hpt₂ he)] at hrel
      contradiction
    rw [ite_eq_right hpt₁, ite_eq_right hn,
      maybe_non_children_only_no_effect _ _ _ _ _ (fun _ e => by cases e)] at h₁
    rcases ha₁ with haa|⟨hpp, hi⟩
    · exact foreign_not_active h₁ haa
    cases acc with
    | write => exact foreign_write_excludes h₁ hpp hi
    | read =>
      rw [ite_eq_left hpt₂, maybe_non_children_only_no_effect _ _ _ _ _ (fun _ e => by cases e)] at h₂
      have ho₂ := read_active_origin h₂ ha₂
      exact hp _ _ _ _ _ hl₁ hl₂ hrel (foreign_read_origin h₁ hpp hi) ho₂
  · rw [ite_eq_right hpt₁] at h₁
    rw [ite_eq_right hpt₂] at h₂
    by_cases ht₁ : ParentChildIn tg t₁ tr
    · by_cases ht₂ : ParentChildIn tg t₂ tr
      · rw [ite_eq_left ht₁] at h₁
        rw [ite_eq_left ht₂] at h₂
        cases b with
        | true =>
          cases h₁
          cases h₂
          exact hp _ _ _ _ _ hl₁ hl₂ hrel ha₁ ha₂
        | false =>
          dsimp only [maybeNonChildrenOnly, Bool.false_eq_true, ite_false] at h₂
          exact foreign_not_active h₂ ha₂
      · rw [ite_eq_right ht₂, maybe_non_children_only_no_effect _ _ _ _ _ (fun _ e => by cases e)] at h₂
        exact foreign_not_active h₂ ha₂
    · rw [ite_eq_right ht₁, maybe_non_children_only_no_effect _ _ _ _ _ (fun _ e => by cases e)] at h₁
      rcases ha₁ with haa|⟨hpp, hi⟩
      · exact foreign_not_active h₁ haa
      cases acc with
      | write => exact foreign_write_excludes h₁ hpp hi
      | read =>
        have ho₂ : (itemLookup i₂ l).perm = .active := by
          rcases maybe_non_children_only_effect_or_nop b (applyAccessPerm .read)
              (.foreign (if ParentChildIn tg t₂ tr then .parent
                (if ImmediateParentChildIn tg t₂ tr then .immediate else .furtherAway) else .cousin))
            with he|he <;> rw [he] at h₂
          · exact read_active_origin h₂ ha₂
          · cases h₂
            exact ha₂
        exact hp _ _ _ _ _ hl₁ hl₂ hrel (foreign_read_origin h₁ hpp hi) ho₂

@[rocq_alias simuliris.tree_borrows.steps_wf.memory_deallocate_compat_parents_more_init]
theorem memory_deallocate_compat_parents_more_init (hw : WfTree tr)
    (ha : TreeContains tg tr) (hp : ParentsMoreInit tr)
    (h : memoryDeallocate cids tg r tr = some tr') : ParentsMoreInit tr' := by
  dsimp only [memoryDeallocate, memoryAccess] at h
  obtain ⟨x, hx, h⟩ := Option.bind_eq_some_iff.mp h
  have he := join_map_id_isSome_identical h
  subst x
  exact memory_access_compat_parents_more_init hw ha hp hx

@[rocq_alias simuliris.tree_borrows.steps_wf.memory_deallocate_compat_parents_more_active]
theorem memory_deallocate_compat_parents_more_active (hw : WfTree tr)
    (ha : TreeContains tg tr) (hp : ParentsMoreActive tr)
    (h : memoryDeallocate cids tg r tr = some tr') : ParentsMoreActive tr' := by
  dsimp only [memoryDeallocate, memoryAccess] at h
  obtain ⟨x, hx, h⟩ := Option.bind_eq_some_iff.mp h
  have he := join_map_id_isSome_identical h
  subst x
  exact memory_access_compat_parents_more_active hw ha hp hx

@[rocq_alias simuliris.tree_borrows.steps_wf.memory_deallocate_compat_protected_parents_not_disabled]
theorem memory_deallocate_compat_protected_parents_not_disabled (hw : WfTree tr)
    (ha : TreeContains tg tr) (hp : ProtectedParentsNotDisabled cids tr) (hi : ParentsMoreInit tr')
    (h : memoryDeallocate cids tg r tr = some tr') : ProtectedParentsNotDisabled cids tr' := by
  dsimp only [memoryDeallocate, memoryAccess] at h
  obtain ⟨x, hx, h⟩ := Option.bind_eq_some_iff.mp h
  have he := join_map_id_isSome_identical h
  subst x
  exact memory_access_compat_parents_not_disabled hw ha hi hp hx

@[rocq_alias simuliris.tree_borrows.steps_wf.memory_deallocate_compat_no_active_cousins]
theorem memory_deallocate_compat_no_active_cousins (hw : WfTree tr)
    (ha : TreeContains tg tr) (hp : NoActiveCousins cids tr)
    (h : memoryDeallocate cids tg r tr = some tr') : NoActiveCousins cids tr' := by
  dsimp only [memoryDeallocate, memoryAccess] at h
  obtain ⟨x, hx, h⟩ := Option.bind_eq_some_iff.mp h
  have he := join_map_id_isSome_identical h
  subst x
  exact memory_access_compat_no_active_cousins hw ha hp hx

@[rocq_alias simuliris.tree_borrows.steps_wf.free_mem_subset]
theorem freeMem_subset (h : Mem) (blk : Block) (n : Int) (sz : Nat) :
    dom (freeMem (blk, n) sz h) ⊆ dom h := by
  induction sz generalizing n with
  | zero => exact fun _ hi => hi
  | succ sz ih =>
    rw [freeMem, dom_erase]
    exact fun _ hi => ih (n + 1) _ (LawfulSet.mem_diff.mp hi).1

@[rocq_alias simuliris.tree_borrows.steps_wf.free_mem_only_only_one_block]
theorem freeMem_only_only_one_block (h : Mem) {l : Loc} (sz : Nat) {l2 : Loc}
    (hne : l.1 ≠ l2.1) : (freeMem l sz h)[l2]? = h[l2]? := by
  apply (freeMem_lookup l sz h).2
  intro i _ he
  have hfst := congrArg Prod.fst he.symm
  exact hne hfst

end

section
variable {b : Bool} {blk : Block} {trs trs' : Trees} {acc : AccessKind}
    {cids : CallIdSet} {tg : Tag} {r : Range'}

@[rocq_alias simuliris.tree_borrows.steps_wf.apply_within_trees_access_compat_parents_more_init]
theorem apply_within_trees_access_compat_parents_more_init
    (hw : WfTrees trs) (ha : TreesContain tg trs blk)
    (hp : EachTreeParentsMoreInit trs)
    (h : applyWithinTrees (memoryAccessMaybeNonchildrenOnly b acc cids tg r) blk trs = some trs') :
    EachTreeParentsMoreInit trs' := by
  unfold applyWithinTrees at h
  obtain ⟨t, hl, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨t', hf', h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  intro b' x hx
  rcases lookup_insert_some.mp hx with ⟨rfl, rfl⟩|⟨_, hx⟩
  · rw [TreesContain, TreesAtBlock, hl] at ha
    exact memory_access_compat_parents_more_init (hw.1 _ _ hl) ha (hp _ _ hl) hf'
  · exact hp _ _ hx

@[rocq_alias simuliris.tree_borrows.steps_wf.apply_within_trees_access_compat_parents_more_active]
theorem apply_within_trees_access_compat_parents_more_active
    (hw : WfTrees trs) (ha : TreesContain tg trs blk)
    (hp : EachTreeParentsMoreActive trs)
    (h : applyWithinTrees (memoryAccessMaybeNonchildrenOnly b acc cids tg r) blk trs = some trs') :
    EachTreeParentsMoreActive trs' := by
  unfold applyWithinTrees at h
  obtain ⟨t, hl, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨t', hf', h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  intro b' x hx
  rcases lookup_insert_some.mp hx with ⟨rfl, rfl⟩|⟨_, hx⟩
  · rw [TreesContain, TreesAtBlock, hl] at ha
    exact memory_access_compat_parents_more_active (hw.1 _ _ hl) ha (hp _ _ hl) hf'
  · exact hp _ _ hx

@[rocq_alias simuliris.tree_borrows.steps_wf.apply_within_trees_access_compat_protected_parents_not_disabled]
theorem apply_within_trees_access_compat_protected_parents_not_disabled
    (hw : WfTrees trs) (ha : TreesContain tg trs blk)
    (hi : EachTreeParentsMoreInit trs') (hp : EachTreeProtectedParentsNotDisabled cids trs)
    (h : applyWithinTrees (memoryAccessMaybeNonchildrenOnly b acc cids tg r) blk trs = some trs') :
    EachTreeProtectedParentsNotDisabled cids trs' := by
  unfold applyWithinTrees at h
  obtain ⟨t, hl, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨t', hf', h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  intro b' x hx
  rcases lookup_insert_some.mp hx with ⟨rfl, rfl⟩|⟨_, hx⟩
  · rw [TreesContain, TreesAtBlock, hl] at ha
    have hi' := hi _ _ Std.ExtTreeMap.getElem?_insert_self
    exact memory_access_compat_parents_not_disabled (hw.1 _ _ hl) ha hi' (hp _ _ hl) hf'
  · exact hp _ _ hx

@[rocq_alias simuliris.tree_borrows.steps_wf.apply_within_trees_access_compat_no_active_cousins]
theorem apply_within_trees_access_compat_no_active_cousins
    (hw : WfTrees trs) (ha : TreesContain tg trs blk)
    (hp : EachTreeNoActiveCousins cids trs)
    (h : applyWithinTrees (memoryAccessMaybeNonchildrenOnly b acc cids tg r) blk trs = some trs') :
    EachTreeNoActiveCousins cids trs' := by
  unfold applyWithinTrees at h
  obtain ⟨t, hl, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨t', hf', h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  intro b' x hx
  rcases lookup_insert_some.mp hx with ⟨rfl, rfl⟩|⟨_, hx⟩
  · rw [TreesContain, TreesAtBlock, hl] at ha
    exact memory_access_compat_no_active_cousins (hw.1 _ _ hl) ha (hp _ _ hl) hf'
  · exact hp _ _ hx

@[rocq_alias simuliris.tree_borrows.steps_wf.apply_within_trees_deallocate_compat_parents_more_init]
theorem apply_within_trees_deallocate_compat_parents_more_init
    (hw : WfTrees trs) (ha : TreesContain tg trs blk)
    (hp : EachTreeParentsMoreInit trs)
    (h : applyWithinTrees (memoryDeallocate cids tg r) blk trs = some trs') :
    EachTreeParentsMoreInit trs' := by
  unfold applyWithinTrees at h
  obtain ⟨t, hl, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨t', hf', h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  intro b' x hx
  rcases lookup_insert_some.mp hx with ⟨rfl, rfl⟩|⟨_, hx⟩
  · rw [TreesContain, TreesAtBlock, hl] at ha
    exact memory_deallocate_compat_parents_more_init (hw.1 _ _ hl) ha (hp _ _ hl) hf'
  · exact hp _ _ hx

@[rocq_alias simuliris.tree_borrows.steps_wf.apply_within_trees_deallocate_compat_parents_more_active]
theorem apply_within_trees_deallocate_compat_parents_more_active
    (hw : WfTrees trs) (ha : TreesContain tg trs blk)
    (hp : EachTreeParentsMoreActive trs)
    (h : applyWithinTrees (memoryDeallocate cids tg r) blk trs = some trs') :
    EachTreeParentsMoreActive trs' := by
  unfold applyWithinTrees at h
  obtain ⟨t, hl, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨t', hf', h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  intro b' x hx
  rcases lookup_insert_some.mp hx with ⟨rfl, rfl⟩|⟨_, hx⟩
  · rw [TreesContain, TreesAtBlock, hl] at ha
    exact memory_deallocate_compat_parents_more_active (hw.1 _ _ hl) ha (hp _ _ hl) hf'
  · exact hp _ _ hx

@[rocq_alias simuliris.tree_borrows.steps_wf.apply_within_trees_deallocate_compat_protected_parents_not_disabled]
theorem apply_within_trees_deallocate_compat_protected_parents_not_disabled
    (hw : WfTrees trs) (ha : TreesContain tg trs blk)
    (hi : EachTreeParentsMoreInit trs') (hp : EachTreeProtectedParentsNotDisabled cids trs)
    (h : applyWithinTrees (memoryDeallocate cids tg r) blk trs = some trs') :
    EachTreeProtectedParentsNotDisabled cids trs' := by
  unfold applyWithinTrees at h
  obtain ⟨t, hl, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨t', hf', h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  intro b' x hx
  rcases lookup_insert_some.mp hx with ⟨rfl, rfl⟩|⟨_, hx⟩
  · rw [TreesContain, TreesAtBlock, hl] at ha
    have hi' := hi _ _ Std.ExtTreeMap.getElem?_insert_self
    exact memory_deallocate_compat_protected_parents_not_disabled (hw.1 _ _ hl) ha (hp _ _ hl) hi' hf'
  · exact hp _ _ hx

@[rocq_alias simuliris.tree_borrows.steps_wf.apply_within_trees_deallocate_compat_no_active_cousins]
theorem apply_within_trees_deallocate_compat_no_active_cousins
    (hw : WfTrees trs) (ha : TreesContain tg trs blk)
    (hp : EachTreeNoActiveCousins cids trs)
    (h : applyWithinTrees (memoryDeallocate cids tg r) blk trs = some trs') :
    EachTreeNoActiveCousins cids trs' := by
  unfold applyWithinTrees at h
  obtain ⟨t, hl, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨t', hf', h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  intro b' x hx
  rcases lookup_insert_some.mp hx with ⟨rfl, rfl⟩|⟨_, hx⟩
  · rw [TreesContain, TreesAtBlock, hl] at ha
    exact memory_deallocate_compat_no_active_cousins (hw.1 _ _ hl) ha (hp _ _ hl) hf'
  · exact hp _ _ hx

@[rocq_alias simuliris.tree_borrows.steps_wf.root_node_IsParentChild]
theorem root_node_IsParentChild {it : Item} {tr2 : Tree Item} {tg : Tag} :
    let t := Tree.branch it .empty tr2
    WfTree t → TreeContains tg t → ParentChildIn it.itag tg t := by
  intro t hw h
  rcases h with ht|hs|hc
  · exact .inl ht
  · exact False.elim hs
  · exact exists_node_is_root_child _ _ _ _ hw hc

end

section
variable {b : Bool} {acc : AccessKind} {cids : CallIdSet} {tg : Tag} {off : Int} {sz : Nat}
    {tr tr' : Tree Item} {trs trs' : Trees} {blk : Block} {hp : Mem}

@[rocq_alias simuliris.tree_borrows.steps_wf.memory_access_root_unaffected]
theorem memory_access_root_unaffected (hw : WfTree tr)
    (h : memoryAccessMaybeNonchildrenOnly b acc cids tg (off, sz) tr = some tr')
    (ha : TreeContains tg tr) (hr : TreeRootCompatible tr blk hp) :
    TreeRootCompatible tr' blk hp := by
  cases tr with
  | empty => exact False.elim hr
  | branch it s c =>
    obtain ⟨⟨hprot, hdis, hroot⟩, hs⟩ := hr
    subst s
    dsimp only [memoryAccessMaybeNonchildrenOnly, treeApplyAccess] at h
    rw [mapNodes_branch, joinNodes] at h
    obtain ⟨it', hi, h⟩ := Option.bind_eq_some_iff.mp h
    rw [show ∀ f : Item → Option Item, joinNodes (mapNodes f .empty) = some .empty from fun _ => rfl,
      Option.bind_some] at h
    obtain ⟨c', _, h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    dsimp only [itemApplyAccess, permissionsApplyRange'] at hi
    obtain ⟨m, hm, hi⟩ := Option.bind_eq_some_iff.mp hi
    cases hi
    refine ⟨⟨hprot, hdis, ?_⟩, rfl⟩
    rw [hprot, relDec, ite_eq_left (root_node_IsParentChild hw ha)] at hm
    intro i
    specialize hroot i
    have hsp := mem_apply_range'_spec _ _ i _ _ hm
    dsimp only
    split at hsp
    case isFalse => rw [hsp]; exact hroot
    obtain ⟨v, hv, hacc⟩ := hsp
    rw [hv]
    generalize (if ParentChildIn tg it.itag (.branch it .empty c) then ChildRelPos.this else
      .strict (if ImmediateParentChildIn it.itag tg (.branch it .empty c) then .immediate else .furtherAway)) = ch at hacc
    rcases maybe_non_children_only_effect_or_nop b (applyAccessPerm acc) (.child ch)
      with he|he <;> rw [he] at hacc
    · rw [hdis, applyAccessPerm, most_init_comm] at hacc
      cases hlook : it.iperm[i]? with
      | none => rw [hlook] at hacc; cases acc <;> cases hacc
      | some q =>
        rw [hlook] at hroot hacc
        rcases q with ⟨(_|_), (_|_|_|_|_|_)⟩ <;> try exact False.elim hroot
        all_goals cases acc <;> cases hacc <;> exact hroot
    · cases hacc
      rw [hdis]
      cases hlook : it.iperm[i]? <;> rw [hlook] at hroot <;> exact hroot

@[rocq_alias simuliris.tree_borrows.steps_wf.memory_access_roots_unaffected]
theorem memory_access_roots_unaffected (hw : WfTrees trs)
    (h : applyWithinTrees (memoryAccessMaybeNonchildrenOnly b acc cids tg (off, sz)) blk trs = some trs')
    (ha : TreesContain tg trs blk) (hr : TreeRootsCompatible trs hp) : TreeRootsCompatible trs' hp := by
  unfold applyWithinTrees at h
  obtain ⟨t, hl, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨t', hf', h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  rw [TreesContain, TreesAtBlock, hl] at ha
  intro b' x hx
  rcases lookup_insert_some.mp hx with ⟨rfl, rfl⟩|⟨_, hx⟩
  · exact memory_access_root_unaffected (hw.1 _ _ hl) hf' ha (hr _ _ hl)
  · exact hr _ _ hx

end

open Iris.Std.LawfulSet

@[rocq_alias simuliris.tree_borrows.steps_wf.free_mem_remove_loc]
theorem freeMem_remove_loc (h : Mem) (blk : Block) (n : Int) {sz : Nat} {m : Int}
    (hm : 0 ≤ m ∧ m < sz) : dom (freeMem (blk, n) sz h) ## {(blk, n + m)} := by
  induction sz generalizing n m h with
  | zero => omega
  | succ sz ih =>
    rw [freeMem, dom_erase, disjoint_singleton_right, mem_diff, mem_singleton]
    by_cases hz : m = 0
    · simp [hz]
    · intro ho
      rw [show n + m = n + 1 + (m - 1) by omega] at ho
      exact disjoint_singleton_right.mp (ih h (n + 1) (m := m - 1) (by omega)) ho.1

@[rocq_alias simuliris.tree_borrows.steps_wf.free_mem_delete]
theorem freeMem_delete (h : Mem) (k1 k2 : Loc) (sz : Nat) :
    freeMem k1 sz (h.erase k2) = (freeMem k1 sz h).erase k2 := by
  induction sz generalizing h k1 with
  | zero => rfl
  | succ sz ih => rw [freeMem, freeMem, ih, erase_erase]

@[rocq_alias simuliris.tree_borrows.steps_wf.free_mem_block_dom]
theorem freeMem_block_dom (blk : Block) (n : Int) (sz : Nat) (h : Mem)
    (hex : ∀ m : Int, h[(blk, n + m)]?.isSome ↔ 0 ≤ m ∧ m < (sz : Int)) :
    FiniteSet.map Prod.fst (dom (freeMem (blk, n) sz h)) =
      (FiniteSet.map Prod.fst (dom h) \ {blk} : GSet Block) := by
  induction sz generalizing n h with
  | zero =>
    rw [freeMem]
    apply LawfulSet.ext
    intro b
    rw [mem_diff, mem_singleton]
    refine ⟨fun hb => ⟨hb, ?_⟩, And.left⟩
    intro he
    subst b
    obtain ⟨⟨b, z⟩, he, hm⟩ := (FiniteSet.mem_map _ _ _).mp hb
    change b = blk at he
    subst b
    specialize hex (z - n)
    rw [show n + (z - n) = z by omega] at hex
    have := hex.mp (mem_dom.mp hm)
    omega
  | succ sz ih =>
    rw [freeMem, ← freeMem_delete]
    change FiniteSet.map Prod.fst (dom (freeMem (blk, n + 1) sz (h.erase (blk, n)))) = _
    rw [ih]
    · rw [dom_erase]
      apply LawfulSet.ext
      intro b
      rw [mem_diff, mem_diff, FiniteSet.mem_map, FiniteSet.mem_map]
      constructor
      · rintro ⟨⟨l, he, hl⟩, hn⟩
        exact ⟨⟨l, he, (mem_diff.mp hl).1⟩, hn⟩
      · rintro ⟨⟨l, he, hl⟩, hn⟩
        refine ⟨⟨l, he, mem_diff.mpr ⟨hl, ?_⟩⟩, hn⟩
        intro hi
        have hle := mem_singleton.mp hi
        subst l
        exact hn (mem_singleton.mpr he.symm)
    · intro m
      specialize hex (1 + m)
      rw [← Int.add_assoc] at hex
      by_cases he : m = -1
      · subst m
        rw [show n + 1 + -1 = n by omega]
        simp
      · have hne : (blk, n + 1 + m) ≠ (blk, n) := by
          intro he
          have he' := congrArg Prod.snd he
          change n + 1 + m = n at he'
          omega
        rw [lookup_erase_ne hne, hex]
        omega

@[rocq_alias simuliris.tree_borrows.steps_wf.dealloc_step_wf]
theorem dealloc_step_wf {σ σ' : State} {e e' : Expr} {l : Block} {bor : Tag} {ptr : Range'}
    {efs : List Expr} (hm : MemExprStep σ.shp e (.dealloc l bor ptr) σ'.shp e' efs)
    (hb : BorStep σ.strs σ.scs σ.snp σ.snc
      (.dealloc l bor ptr) σ'.strs σ'.scs σ'.snp σ'.snc) (hw : StateWf σ) : StateWf σ' := by
  obtain ⟨h, trs, cids, p, c⟩ := σ
  obtain ⟨h', trs', cids', p', c'⟩ := σ'
  dsimp only at hm hb
  cases hm
  cases hb
  rename_i n sz hpos hr m ha hacc
  obtain ⟨t, hl, hu⟩ := trees_deallocate_isSome (Option.isSome_iff_exists.mpr ⟨_, hacc⟩)
  have hinit := apply_within_trees_deallocate_compat_parents_more_init
    hw.treeUnq ha hw.treeMoreInit hacc
  constructor
  · dsimp only [SameBlocks]
    rw [dom_erase, freeMem_block_dom _ _ _ _ hr, ← apply_within_trees_same_dom hacc]
    exact congrArg (fun s : GSet Block => s \ {l}) hw.dom
  · exact delete_trees_wf _ (apply_within_trees_wf hacc
      (deallocate_preserve_tree_tag_count _ _ _) hw.treeUnq)
  · exact delete_trees_parents_more_init _ hinit
  · exact delete_trees_parents_more_active _ (apply_within_trees_deallocate_compat_parents_more_active
      hw.treeUnq ha hw.treeMoreActive hacc)
  · exact delete_trees_parents_not_disabled _ (apply_within_trees_deallocate_compat_protected_parents_not_disabled
      hw.treeUnq ha hinit hw.treeNotDisabled hacc)
  · exact delete_trees_no_active_cousins _ (apply_within_trees_deallocate_compat_no_active_cousins
      hw.treeUnq ha hw.treeNoActiveCousins hacc)
  · exact delete_trees_compat_nexts _ (apply_within_trees_compat hacc (fun _ => id)
      (fun _ _ => memory_deallocate_compat_nexts) hw.treeCompat)
  · intro b tr hx
    obtain ⟨hne, hx⟩ := lookup_erase_some.mp hx
    unfold applyWithinTrees at hacc
    obtain ⟨t₁, _, hacc⟩ := Option.bind_eq_some_iff.mp hacc
    obtain ⟨t₂, _, hacc⟩ := Option.bind_eq_some_iff.mp hacc
    cases hacc
    rw [lookup_insert_ne hne] at hx
    have hr' := hw.rootsActive _ _ hx
    cases tr with
    | empty => exact hr'
    | branch it s c =>
      refine ⟨⟨hr'.1.1, hr'.1.2.1, ?_⟩, hr'.2⟩
      intro off
      dsimp only
      rw [freeMem_only_only_one_block h _ (l := (l, n)) (l2 := (b, off)) hne.symm]
      exact hr'.1.2.2 off
  · exact hw.cidAgree

@[rocq_alias simuliris.tree_borrows.steps_wf.access_step_wf_inner]
theorem access_step_wf_inner {σ : State} {b : Bool} {acc : AccessKind} {tg : Tag}
    {blk : Block} {off : Int} {sz : Nat} {trs' : Trees} (ha : TreesContain tg σ.strs blk)
    (h : applyWithinTrees (memoryAccessMaybeNonchildrenOnly b acc σ.scs tg (off, sz)) blk σ.strs = some trs')
    (hw : StateWf σ) : StateWf ⟨σ.shp, trs', σ.scs, σ.snp, σ.snc⟩ := by
  constructor
  · exact (apply_within_trees_same_dom h).symm.trans hw.dom
  · exact apply_within_trees_wf h (memory_access_tag_count _ _ _ _ _) hw.treeUnq
  · exact apply_within_trees_access_compat_parents_more_init hw.treeUnq ha hw.treeMoreInit h
  · exact apply_within_trees_access_compat_parents_more_active hw.treeUnq ha hw.treeMoreActive h
  · exact apply_within_trees_access_compat_protected_parents_not_disabled hw.treeUnq ha
      (apply_within_trees_access_compat_parents_more_init hw.treeUnq ha hw.treeMoreInit h)
      hw.treeNotDisabled h
  · exact apply_within_trees_access_compat_no_active_cousins hw.treeUnq ha hw.treeNoActiveCousins h
  · exact apply_within_trees_compat h (fun _ => id)
      (fun _ _ => memory_access_compat_nexts) hw.treeCompat
  · exact memory_access_roots_unaffected hw.treeUnq h ha hw.rootsActive
  · exact hw.cidAgree

@[rocq_alias simuliris.tree_borrows.steps_wf.read_step_wf]
theorem read_step_wf {σ σ' : State} {e e' : Expr} {l : Block} {bor : Tag} {ptr : Range'} {vl : Value}
    {efs : List Expr} (hm : MemExprStep σ.shp e (.copy l bor ptr vl) σ'.shp e' efs)
    (hb : BorStep σ.strs σ.scs σ.snp σ.snc
      (.copy l bor ptr vl) σ'.strs σ'.scs σ'.snp σ'.snc) (hw : StateWf σ) : StateWf σ' := by
  obtain ⟨h', trs', cids', p', c'⟩ := σ'
  dsimp only at hm hb
  cases hm
  cases hb with
  | copy _ _ _ _ _ ha hacc _ => exact access_step_wf_inner (σ := σ) (b := false) ha hacc hw
  | zeroCopy => exact hw

@[rocq_alias simuliris.tree_borrows.steps_wf.write_mem_dom]
theorem writeMem_dom (l : Loc) (vl : Value) (h h' : Mem)
    (defined : ∀ i : Nat, i < vl.length → l +ₗ i ∈ dom h)
    (success : writeMem l vl h = h') : dom h' = dom h := by
  induction vl generalizing l h h' with
  | nil => subst h'; rfl
  | cons v vs ih =>
    rw [← success, writeMem, ih _ _ _ _ rfl]
    · have ho := defined 0 (by simp)
      rw [Int.natCast_zero, shiftLoc_zero] at ho
      rw [dom_insert]
      apply LawfulSet.ext
      intro x
      rw [mem_union, mem_singleton]
      exact ⟨fun hx => hx.elim (fun he => he.symm ▸ ho) id, Or.inr⟩
    · intro i hi
      rw [dom_insert, mem_union]
      right
      rw [shiftLoc_assoc, show 1 + (i : Int) = ((1 + i : Nat) : Int) by omega]
      exact defined _ (by simp; omega)

@[rocq_alias simuliris.tree_borrows.steps_wf.write_mem_dom_sane]
theorem writeMem_dom_sane (l : Loc) (vl : Value) (h : Mem)
    (defined : ∀ i : Nat, i < vl.length → l +ₗ i ∈ dom h) : dom (writeMem l vl h) = dom h :=
  writeMem_dom _ _ _ _ defined rfl

@[rocq_alias simuliris.tree_borrows.steps_wf.write_mem_lookup]
theorem writeMem_lookup (l : Loc) (vl : Value) (h : Mem) :
    (∀ i : Nat, i < vl.length → (writeMem l vl h)[l +ₗ i]? = vl[i]?) ∧
    (∀ l' : Loc, (∀ i : Nat, i < vl.length → l' ≠ l +ₗ i) → (writeMem l vl h)[l']? = h[l']?) := by
  induction vl generalizing l h with
  | nil => exact ⟨fun _ hi => by simp at hi, fun _ _ => rfl⟩
  | cons v vs ih =>
    rw [writeMem]
    simp only [List.length_cons]
    obtain ⟨ih₁, ih₂⟩ := ih (l +ₗ 1) (h.insert l v)
    constructor
    · intro i hi
      cases i with
      | zero =>
        rw [shiftLoc_zero_nat, ih₂ _ ?_, Std.ExtTreeMap.getElem?_insert_self]
        · rfl
        · intro j _ e
          rw [shiftLoc_assoc] at e
          have := shiftLoc_inj l ((shiftLoc_zero l).trans e)
          omega
      | succ i =>
        rw [List.getElem?_cons_succ, ← ih₁ _ (by omega), shiftLoc_assoc,
          ← Int.natCast_one, ← Int.natCast_add, Nat.add_comm 1]
    · intro l' out
      rw [ih₂ _ ?_, lookup_insert_ne (by simpa using out 0 (by omega))]
      intro i hi
      rw [shiftLoc_assoc, ← Int.natCast_one, ← Int.natCast_add]
      exact out _ (by omega)

@[rocq_alias simuliris.tree_borrows.steps_wf.write_mem_lookup_outside]
theorem writeMem_lookup_outside (l : Loc) (vl : Value) (h : Mem) (l' : Loc)
    (hout : ¬(l'.1 = l.1 ∧ l.2 ≤ l'.2 ∧ l'.2 < l.2 + vl.length)) :
    (writeMem l vl h)[l']? = h[l']? := by
  apply (writeMem_lookup l vl h).2
  intro i hi he
  apply hout
  rw [he]
  refine ⟨rfl, ?_⟩
  change Block × Int at l
  change l.2 ≤ l.2 + (i : Int) ∧ l.2 + (i : Int) < l.2 + vl.length
  omega

@[rocq_alias simuliris.tree_borrows.steps_wf.write_mem_lookup_case]
theorem writeMem_lookup_case (l : Loc) (vl : Value) (h : Mem) (l' : Loc) :
    (∃ i : Nat, i < vl.length ∧ l' = l +ₗ i ∧ (writeMem l vl h)[l +ₗ i]? = vl[i]?) ∨
    ((∀ i : Nat, i < vl.length → l' ≠ l +ₗ i) ∧ (writeMem l vl h)[l']? = h[l']?) := by
  obtain ⟨hi, ho⟩ := writeMem_lookup l vl h
  change Block × Int at l l'
  by_cases same : l'.1 = l.1
  · by_cases inside : l.2 ≤ l'.2 ∧ l'.2 < l.2 + vl.length
    · have eq : l' = l +ₗ (l'.2 - l.2).toNat := by
        refine Prod.ext same ?_
        simp only [shiftLoc, Loc']
        omega
      have lt : (l'.2 - l.2).toNat < vl.length := by omega
      exact .inl ⟨_, lt, eq, hi _ lt⟩
    · have out : ∀ i : Nat, i < vl.length → l' ≠ l +ₗ i := by
        intro i lt e
        apply inside
        rw [e]
        simp only [shiftLoc, Loc']
        omega
      exact .inr ⟨out, ho _ out⟩
  · have out : ∀ i : Nat, i < vl.length → l' ≠ l +ₗ i :=
      fun _ _ e => same (by rw [e]; rfl)
    exact .inr ⟨out, ho _ out⟩

@[rocq_alias simuliris.tree_borrows.steps_wf.root_invariant_dom]
theorem root_invariant_dom (blk : Block) (it : Item) {h1 h2 : Mem} (h : dom h1 = dom h2) :
    RootInvariant blk it h1 ↔ RootInvariant blk it h2 := by
  unfold RootInvariant
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  apply forall_congr'
  intro z
  have hs : h1[(blk, z)]?.isSome ↔ h2[(blk, z)]?.isSome := by rw [← mem_dom, h, mem_dom]
  have hn : h1[(blk, z)]? = none ↔ h2[(blk, z)]? = none := by
    simpa using not_congr hs
  rcases it.iperm[z]? with _|⟨(_|_), (_|_|_|_|_|_)⟩ <;>
    first | exact hs | exact hn | exact Iff.rfl

@[rocq_alias simuliris.tree_borrows.steps_wf.tree_root_compatible_dom]
theorem tree_root_compatible_dom (tr : Tree Item) (blk : Block) {h1 h2 : Mem} (h : dom h1 = dom h2) :
    TreeRootCompatible tr blk h1 ↔ TreeRootCompatible tr blk h2 := by
  cases tr with
  | empty => exact Iff.rfl
  | branch it s c => exact and_congr (root_invariant_dom _ _ h) Iff.rfl

@[rocq_alias simuliris.tree_borrows.steps_wf.tree_roots_compatible_dom]
theorem tree_roots_compatible_dom (trs : Trees) {h1 h2 : Mem} (h : dom h1 = dom h2) :
    TreeRootsCompatible trs h1 ↔ TreeRootsCompatible trs h2 :=
  ⟨fun hr b t he => (tree_root_compatible_dom _ _ h).mp (hr b t he),
    fun hr b t he => (tree_root_compatible_dom _ _ h).mpr (hr b t he)⟩

@[rocq_alias simuliris.tree_borrows.steps_wf.write_step_wf]
theorem write_step_wf {σ σ' : State} {e e' : Expr} {l : Block} {bor : Tag} {ptr : Range'} {vl : Value}
    {efs : List Expr} (hm : MemExprStep σ.shp e (.write l bor ptr vl) σ'.shp e' efs)
    (hb : BorStep σ.strs σ.scs σ.snp σ.snc
      (.write l bor ptr vl) σ'.strs σ'.scs σ'.snp σ'.snc) (hw : StateWf σ) : StateWf σ' := by
  obtain ⟨h, trs, cids, p, c⟩ := σ
  obtain ⟨h', trs', cids', p', c'⟩ := σ'
  dsimp only at hm hb
  cases hm
  rename_i off sz hlen hdef
  cases hb with
  | zeroWrite _ _ _ _ hz =>
    have hv := List.eq_nil_of_length_eq_zero (hlen.trans hz)
    subst vl
    exact hw
  | write _ _ _ _ _ ha hacc _ =>
    unfold memoryAccess at hacc
    constructor
    · dsimp only [SameBlocks]
      rw [writeMem_dom _ _ _ _ hdef rfl, ← apply_within_trees_same_dom hacc]
      exact hw.dom
    · exact apply_within_trees_wf hacc (memory_access_tag_count _ _ _ _ _) hw.treeUnq
    · exact apply_within_trees_access_compat_parents_more_init hw.treeUnq ha hw.treeMoreInit hacc
    · exact apply_within_trees_access_compat_parents_more_active hw.treeUnq ha hw.treeMoreActive hacc
    · exact apply_within_trees_access_compat_protected_parents_not_disabled hw.treeUnq ha
        (apply_within_trees_access_compat_parents_more_init hw.treeUnq ha hw.treeMoreInit hacc)
        hw.treeNotDisabled hacc
    · exact apply_within_trees_access_compat_no_active_cousins hw.treeUnq ha hw.treeNoActiveCousins hacc
    · exact apply_within_trees_compat hacc (fun _ => id)
        (fun _ _ => memory_access_compat_nexts) hw.treeCompat
    · exact memory_access_roots_unaffected hw.treeUnq hacc ha
        ((tree_roots_compatible_dom _ (writeMem_dom_sane _ _ _ hdef)).mpr hw.rootsActive)
    · exact hw.cidAgree

section
variable {trs : Trees} {cids cidsnew : CallIdSet}

@[rocq_alias simuliris.tree_borrows.steps_wf.each_tree_protected_parents_not_disabled_grow]
theorem each_tree_protected_parents_not_disabled_grow (hw : WfTrees trs)
    (hnew : ∀ (blk : Block) tr, trs[blk]? = some tr →
      EveryNode (fun it => ¬ProtectorIsActive it.iprot cidsnew) tr)
    (hp : EachTreeProtectedParentsNotDisabled cids trs) :
    EachTreeProtectedParentsNotDisabled (cidsnew ∪ cids) trs := by
  intro blk tr ht tg l
  specialize hnew blk tr ht
  have hu := hw.1 _ _ ht
  by_cases he : TreeContains tg tr
  case neg => exact every_child_not_in _ _ _ he
  apply (every_child_ParentChildIn _ _ _ hu (hu _ he)).mpr
  intro ip hdp tc huc hpc
  have hold := (every_child_ParentChildIn _ _ _ hu (hu _ he)).mp (hp _ _ ht tg l) ip hdp tc huc hpc
  apply (everyNode_eqv_universal _ _).mpr
  rintro ic hc htc hi ⟨c, hpc', hm⟩
  rcases mem_union.mp hm with hn|ho
  · exact ((everyNode_eqv_universal _ _).mp hnew _ hc ⟨c, hpc', hn⟩).elim
  · exact (everyNode_eqv_universal _ _).mp hold _ hc htc hi ⟨c, hpc', ho⟩

@[rocq_alias simuliris.tree_borrows.steps_wf.each_tree_no_active_cousins_grow]
theorem each_tree_no_active_cousins_grow (_hw : WfTrees trs)
    (hnew : ∀ (blk : Block) tr, trs[blk]? = some tr →
      EveryNode (fun it => ¬ProtectorIsActive it.iprot cidsnew) tr)
    (hp : EachTreeNoActiveCousins cids trs) : EachTreeNoActiveCousins (cidsnew ∪ cids) trs := by
  intro blk tr ht t₁ i₁ t₂ i₂ off h₁ h₂ hr ha ha'
  refine hp _ _ ht _ _ _ _ _ h₁ h₂ hr ?_ ha'
  rcases ha with ha|⟨hp, hi⟩
  · exact .inl ha
  refine .inr ⟨?_, hi⟩
  rcases hp with ⟨⟨c, hc, hm⟩, hn⟩|hx
  · refine .inl ⟨⟨c, hc, ?_⟩, hn⟩
    rcases mem_union.mp hm with hnew'|hold
    · exact ((everyNode_eqv_universal _ _).mp (hnew _ _ ht) _
        (tree_lookup_to_exists_node _ _ _ h₁) ⟨c, hc, hnew'⟩).elim
    · exact hold
  · exact .inr hx

end

@[rocq_alias simuliris.tree_borrows.steps_wf.initcall_step_wf_inner]
theorem initcall_step_wf_inner {σ : State} (hw : StateWf σ) :
    StateWf ⟨σ.shp, σ.strs, {σ.snc} ∪ σ.scs, σ.snp, σ.snc.succ⟩ := by
  have hnew : ∀ (blk : Block) tr, σ.strs[blk]? = some tr →
      EveryNode (fun it => ¬ProtectorIsActive it.iprot {σ.snc}) tr := by
    intro blk tr ht
    apply (everyNode_eqv_universal _ _).mpr
    rintro it hit ⟨cid, hp, hm⟩
    have he : cid = σ.snc := mem_singleton.mp hm
    subst cid
    have hi := (everyNode_eqv_universal _ _).mp (hw.treeCompat _ _ ht) it hit
    exact Nat.lt_irrefl _ (hi.cidValid _ hp)
  refine ⟨hw.dom, hw.treeUnq, hw.treeMoreInit, hw.treeMoreActive,
    each_tree_protected_parents_not_disabled_grow hw.treeUnq hnew hw.treeNotDisabled,
    each_tree_no_active_cousins_grow hw.treeUnq hnew hw.treeNoActiveCousins,
    trees_compat_nexts_mono (Nat.le_refl _) (Nat.le_succ _) hw.treeCompat, hw.rootsActive, ?_⟩
  intro cid hm
  rcases mem_union.mp hm with hn|ho
  · rw [mem_singleton.mp hn]
    exact Nat.lt_succ_self _
  · exact Nat.lt_succ_of_lt (hw.cidAgree _ ho)

@[rocq_alias simuliris.tree_borrows.steps_wf.initcall_step_wf]
theorem initcall_step_wf {σ σ' : State} {e e' : Expr} {n : CallId}
    {efs : List Expr} (hm : MemExprStep σ.shp e (.initCall n) σ'.shp e' efs)
    (hb : BorStep σ.strs σ.scs σ.snp σ.snc
      (.initCall n) σ'.strs σ'.scs σ'.snp σ'.snc) (hw : StateWf σ) : StateWf σ' := by
  obtain ⟨h, trs, cids, p, c⟩ := σ
  obtain ⟨h', trs', cids', p', c'⟩ := σ'
  dsimp only at hm hb
  cases hm
  cases hb
  exact initcall_step_wf_inner hw

@[rocq_alias simuliris.tree_borrows.steps_wf.tree_access_many_helper_2]
theorem tree_access_many_helper_2 (C : CallIdSet) (tg : Tag) (L : GMap Int AccessKind) :
    PreserveTreeTagCount (fun tr => mapFold (fun l acc (t : Option (Tree Item)) =>
      t.bind (memoryAccessNonchildrenOnly acc C tg (l, 1))) (some tr) L) := by
  intro tr tr' tg'
  dsimp only
  map_fold_weak_ind L as z a L hn _ ih in tr'
  · intro h; cases h; rfl
  · intro h
    obtain ⟨mid, ht, h⟩ := Option.bind_eq_some_iff.mp h
    rw [ih _ ht]
    exact memory_access_tag_count true a C tg _ _ _ _ h

@[rocq_alias simuliris.tree_borrows.steps_wf.tree_access_many_helper_1]
theorem tree_access_many_helper_1 (C : CallIdSet) (E : List (Tag × GMap Int AccessKind)) :
    PreserveTreeTagCount (fun tr => E.foldr (fun (tg, L) (t : Option (Tree Item)) => t.bind fun t₁ =>
      mapFold (fun l acc (t₂ : Option (Tree Item)) =>
        t₂.bind (memoryAccessNonchildrenOnly acc C tg (l, 1))) (some t₁) L) (some tr)) := by
  intro tr tr' tg
  induction E generalizing tr' with
  | nil => intro h; cases h; rfl
  | cons kv E ih =>
    obtain ⟨tg', L⟩ := kv
    dsimp only [List.foldr_cons]
    intro h
    obtain ⟨mid, ht, h⟩ := Option.bind_eq_some_iff.mp h
    rw [ih _ ht]
    exact tree_access_many_helper_2 C tg' L _ _ _ h

@[rocq_alias simuliris.tree_borrows.steps_wf.tree_access_all_protected_initialized_tag_count]
theorem tree_access_all_protected_initialized_tag_count (C : CallIdSet) (cid : CallId) :
    PreserveTreeTagCount (treeAccessAllProtectedInitialized C cid) := by
  intro tr tr' tg
  dsimp only [treeAccessAllProtectedInitialized, setFold]
  generalize treeGetAllProtectedTagsInitializedLocs cid tr = s
  exact tree_access_many_helper_1 C (FoldCode.enumerate FoldCode.code s.toList) tr tr' tg

@[rocq_alias simuliris.tree_borrows.steps_wf.tree_access_many_root_compat_helper_2]
theorem tree_access_many_root_compat_helper_2 (C : CallIdSet) (tg : Tag) (L : GMap Int AccessKind)
    {blk : Block} {hp : Mem} {tr tr' : Tree Item}
    (he : TreeContains tg tr) (hw : WfTree tr) (hp₀ : TreeRootCompatible tr blk hp)
    (h : mapFold (fun l acc (t : Option (Tree Item)) =>
      t.bind (memoryAccessNonchildrenOnly acc C tg (l, 1))) (some tr) L = some tr') :
    TreeRootCompatible tr' blk hp := by
  revert h
  map_fold_weak_ind L as z acc L hn _ ih in tr'
  · intro h; cases h; exact hp₀
  · intro h
    obtain ⟨mid, ht, h⟩ := Option.bind_eq_some_iff.mp h
    have hm := ih ht
    have hc := tree_access_many_helper_2 C tg L
    have hw' := preserve_tag_count_wf hc hw ht
    have he' := preserve_tag_count_contains hc he ht
    exact memory_access_root_unaffected hw' h he' hm

@[rocq_alias simuliris.tree_borrows.steps_wf.tree_access_many_root_compat_helper_1]
theorem tree_access_many_root_compat_helper_1 (C : CallIdSet) (E : List (Tag × GMap Int AccessKind))
    {blk : Block} {hp : Mem} {tr tr' : Tree Item}
    (he : ∀ tg x, (tg, x) ∈ E → TreeContains tg tr) (hw : WfTree tr) (hp₀ : TreeRootCompatible tr blk hp)
    (h : E.foldr (fun (tg, L) (t : Option (Tree Item)) => t.bind fun t₁ =>
      mapFold (fun l acc (t₂ : Option (Tree Item)) =>
        t₂.bind (memoryAccessNonchildrenOnly acc C tg (l, 1))) (some t₁) L) (some tr) = some tr') :
    TreeRootCompatible tr' blk hp := by
  induction E generalizing tr tr' with
  | nil => cases h; exact hp₀
  | cons kv E ih =>
    obtain ⟨tg, L⟩ := kv
    rw [List.foldr_cons] at h
    obtain ⟨mid, ht, h⟩ := Option.bind_eq_some_iff.mp h
    have htail : ∀ t x, (t, x) ∈ E → TreeContains t tr := fun t x h => he _ _ (.tail _ h)
    have hm := ih htail hw hp₀ ht
    have hc := tree_access_many_helper_1 C E
    have hw' := preserve_tag_count_wf hc hw ht
    have he' := preserve_tag_count_contains hc (he tg L (.head _)) ht
    exact tree_access_many_root_compat_helper_2 C tg L he' hw' hm h

@[rocq_alias simuliris.tree_borrows.steps_wf.tree_access_many_more_init_helper_2]
theorem tree_access_many_more_init_helper_2 (C : CallIdSet) (tg : Tag) (L : GMap Int AccessKind)
    {tr tr' : Tree Item}
    (hw : WfTree tr) (he : TreeContains tg tr) (hp₀ : ParentsMoreInit tr)
    (h : mapFold (fun l acc (t : Option (Tree Item)) =>
      t.bind (memoryAccessNonchildrenOnly acc C tg (l, 1))) (some tr) L = some tr') :
    ParentsMoreInit tr' := by
  revert h
  map_fold_weak_ind L as z acc L hn _ ih in tr'
  · intro h; cases h; exact hp₀
  · intro h
    obtain ⟨mid, ht, h⟩ := Option.bind_eq_some_iff.mp h
    have hm := ih ht
    have hc := tree_access_many_helper_2 C tg L
    have hw' := preserve_tag_count_wf hc hw ht
    have he' : TreeContains tg mid := by
      rw [← count_gt0_exists, ← hc _ _ _ ht, count_gt0_exists]
      exact he
    exact memory_access_compat_parents_more_init hw' he' hm h

@[rocq_alias simuliris.tree_borrows.steps_wf.tree_access_many_more_init_helper_1]
theorem tree_access_many_more_init_helper_1 (C : CallIdSet) (E : List (Tag × GMap Int AccessKind))
    {tr tr' : Tree Item}
    (hw : WfTree tr) (he : ∀ tg x, (tg, x) ∈ E → TreeContains tg tr) (hp₀ : ParentsMoreInit tr)
    (h : E.foldr (fun (tg, L) (t : Option (Tree Item)) => t.bind fun t₁ =>
      mapFold (fun l acc (t₂ : Option (Tree Item)) =>
        t₂.bind (memoryAccessNonchildrenOnly acc C tg (l, 1))) (some t₁) L) (some tr) = some tr') :
    ParentsMoreInit tr' := by
  induction E generalizing tr' with
  | nil => cases h; exact hp₀
  | cons kv E ih =>
    obtain ⟨tg, L⟩ := kv
    rw [List.foldr_cons] at h
    obtain ⟨mid, ht, h⟩ := Option.bind_eq_some_iff.mp h
    have htail : ∀ t x, (t, x) ∈ E → TreeContains t tr := fun t x h => he _ _ (.tail _ h)
    have hm := ih htail ht
    have hc := tree_access_many_helper_1 C E
    have hw' := preserve_tag_count_wf hc hw ht
    have he' : TreeContains tg mid := by
      rw [← count_gt0_exists, ← hc _ _ _ ht, count_gt0_exists]
      exact he tg L (.head _)
    exact tree_access_many_more_init_helper_2 C tg L hw' he' hm h

@[rocq_alias simuliris.tree_borrows.steps_wf.tree_access_many_more_active_helper_2]
theorem tree_access_many_more_active_helper_2 (C : CallIdSet) (tg : Tag) (L : GMap Int AccessKind)
    {tr tr' : Tree Item}
    (hw : WfTree tr) (he : TreeContains tg tr) (hp₀ : ParentsMoreActive tr)
    (h : mapFold (fun l acc (t : Option (Tree Item)) =>
      t.bind (memoryAccessNonchildrenOnly acc C tg (l, 1))) (some tr) L = some tr') :
    ParentsMoreActive tr' := by
  revert h
  map_fold_weak_ind L as z acc L hn _ ih in tr'
  · intro h; cases h; exact hp₀
  · intro h
    obtain ⟨mid, ht, h⟩ := Option.bind_eq_some_iff.mp h
    have hm := ih ht
    have hc := tree_access_many_helper_2 C tg L
    have hw' := preserve_tag_count_wf hc hw ht
    have he' : TreeContains tg mid := by
      rw [← count_gt0_exists, ← hc _ _ _ ht, count_gt0_exists]
      exact he
    exact memory_access_compat_parents_more_active hw' he' hm h

@[rocq_alias simuliris.tree_borrows.steps_wf.tree_access_many_more_active_helper_1]
theorem tree_access_many_more_active_helper_1 (C : CallIdSet) (E : List (Tag × GMap Int AccessKind))
    {tr tr' : Tree Item}
    (hw : WfTree tr) (he : ∀ tg x, (tg, x) ∈ E → TreeContains tg tr) (hp₀ : ParentsMoreActive tr)
    (h : E.foldr (fun (tg, L) (t : Option (Tree Item)) => t.bind fun t₁ =>
      mapFold (fun l acc (t₂ : Option (Tree Item)) =>
        t₂.bind (memoryAccessNonchildrenOnly acc C tg (l, 1))) (some t₁) L) (some tr) = some tr') :
    ParentsMoreActive tr' := by
  induction E generalizing tr' with
  | nil => cases h; exact hp₀
  | cons kv E ih =>
    obtain ⟨tg, L⟩ := kv
    rw [List.foldr_cons] at h
    obtain ⟨mid, ht, h⟩ := Option.bind_eq_some_iff.mp h
    have htail : ∀ t x, (t, x) ∈ E → TreeContains t tr := fun t x h => he _ _ (.tail _ h)
    have hm := ih htail ht
    have hc := tree_access_many_helper_1 C E
    have hw' := preserve_tag_count_wf hc hw ht
    have he' : TreeContains tg mid := by
      rw [← count_gt0_exists, ← hc _ _ _ ht, count_gt0_exists]
      exact he tg L (.head _)
    exact tree_access_many_more_active_helper_2 C tg L hw' he' hm h

@[rocq_alias simuliris.tree_borrows.steps_wf.tree_access_many_protected_not_disabled_helper_2]
theorem tree_access_many_protected_not_disabled_helper_2 (C : CallIdSet) (tg : Tag) (L : GMap Int AccessKind)
    {tr tr' : Tree Item}
    (hw : WfTree tr) (he : TreeContains tg tr)
    (hi : ParentsMoreInit tr) (hp₀ : ProtectedParentsNotDisabled C tr)
    (h : mapFold (fun l acc (t : Option (Tree Item)) =>
      t.bind (memoryAccessNonchildrenOnly acc C tg (l, 1))) (some tr) L = some tr') :
    ProtectedParentsNotDisabled C tr' := by
  revert h
  map_fold_weak_ind L as z acc L hn hfirst ih in tr'
  · intro h; cases h; exact hp₀
  · intro h
    obtain ⟨mid, ht, h⟩ := Option.bind_eq_some_iff.mp h
    have hm := ih ht
    have hc := tree_access_many_helper_2 C tg L
    have hw' := preserve_tag_count_wf hc hw ht
    have he' : TreeContains tg mid := by
      rw [← count_gt0_exists, ← hc _ _ _ ht, count_gt0_exists]
      exact he
    have hi' : ParentsMoreInit tr' := by
      refine tree_access_many_more_init_helper_2 C tg (L.insert z acc) hw he hi ?_
      rw [hfirst, ht]
      exact h
    exact memory_access_compat_parents_not_disabled hw' he' hi' hm h

@[rocq_alias simuliris.tree_borrows.steps_wf.tree_access_many_protected_not_disabled_helper_1]
theorem tree_access_many_protected_not_disabled_helper_1 (C : CallIdSet) (E : List (Tag × GMap Int AccessKind))
    {tr tr' : Tree Item}
    (hw : WfTree tr) (he : ∀ tg x, (tg, x) ∈ E → TreeContains tg tr)
    (hi : ParentsMoreInit tr) (hp₀ : ProtectedParentsNotDisabled C tr)
    (h : E.foldr (fun (tg, L) (t : Option (Tree Item)) => t.bind fun t₁ =>
      mapFold (fun l acc (t₂ : Option (Tree Item)) =>
        t₂.bind (memoryAccessNonchildrenOnly acc C tg (l, 1))) (some t₁) L) (some tr) = some tr') :
    ProtectedParentsNotDisabled C tr' := by
  induction E generalizing tr' with
  | nil => cases h; exact hp₀
  | cons kv E ih =>
    obtain ⟨tg, L⟩ := kv
    rw [List.foldr_cons] at h
    obtain ⟨mid, ht, h⟩ := Option.bind_eq_some_iff.mp h
    have htail : ∀ t x, (t, x) ∈ E → TreeContains t tr := fun t x h => he _ _ (.tail _ h)
    have hm := ih htail ht
    have hc := tree_access_many_helper_1 C E
    have hw' := preserve_tag_count_wf hc hw ht
    have he' : TreeContains tg mid := by
      rw [← count_gt0_exists, ← hc _ _ _ ht, count_gt0_exists]
      exact he tg L (.head _)
    have hi' := tree_access_many_more_init_helper_1 C E hw htail hi ht
    exact tree_access_many_protected_not_disabled_helper_2 C tg L hw' he' hi' hm h

@[rocq_alias simuliris.tree_borrows.steps_wf.tree_access_many_no_cousins_helper_2]
theorem tree_access_many_no_cousins_helper_2 (C : CallIdSet) (tg : Tag) (L : GMap Int AccessKind)
    {tr tr' : Tree Item}
    (hw : WfTree tr) (he : TreeContains tg tr) (hp₀ : NoActiveCousins C tr)
    (h : mapFold (fun l acc (t : Option (Tree Item)) =>
      t.bind (memoryAccessNonchildrenOnly acc C tg (l, 1))) (some tr) L = some tr') :
    NoActiveCousins C tr' := by
  revert h
  map_fold_weak_ind L as z acc L hn _ ih in tr'
  · intro h; cases h; exact hp₀
  · intro h
    obtain ⟨mid, ht, h⟩ := Option.bind_eq_some_iff.mp h
    have hm := ih ht
    have hc := tree_access_many_helper_2 C tg L
    have hw' := preserve_tag_count_wf hc hw ht
    have he' : TreeContains tg mid := by
      rw [← count_gt0_exists, ← hc _ _ _ ht, count_gt0_exists]
      exact he
    exact memory_access_compat_no_active_cousins hw' he' hm h

@[rocq_alias simuliris.tree_borrows.steps_wf.tree_access_many_no_cousins_helper_1]
theorem tree_access_many_no_cousins_helper_1 (C : CallIdSet) (E : List (Tag × GMap Int AccessKind))
    {tr tr' : Tree Item}
    (hw : WfTree tr) (he : ∀ tg x, (tg, x) ∈ E → TreeContains tg tr) (hp₀ : NoActiveCousins C tr)
    (h : E.foldr (fun (tg, L) (t : Option (Tree Item)) => t.bind fun t₁ =>
      mapFold (fun l acc (t₂ : Option (Tree Item)) =>
        t₂.bind (memoryAccessNonchildrenOnly acc C tg (l, 1))) (some t₁) L) (some tr) = some tr') :
    NoActiveCousins C tr' := by
  induction E generalizing tr' with
  | nil => cases h; exact hp₀
  | cons kv E ih =>
    obtain ⟨tg, L⟩ := kv
    rw [List.foldr_cons] at h
    obtain ⟨mid, ht, h⟩ := Option.bind_eq_some_iff.mp h
    have htail : ∀ t x, (t, x) ∈ E → TreeContains t tr := fun t x h => he _ _ (.tail _ h)
    have hm := ih htail ht
    have hc := tree_access_many_helper_1 C E
    have hw' := preserve_tag_count_wf hc hw ht
    have he' : TreeContains tg mid := by
      rw [← count_gt0_exists, ← hc _ _ _ ht, count_gt0_exists]
      exact he tg L (.head _)
    exact tree_access_many_no_cousins_helper_2 C tg L hw' he' hm h

@[rocq_alias simuliris.tree_borrows.steps_wf.mem_enumerate_sat_elem_of]
theorem mem_enumerate_sat_elem_of {X Y : Type _} (fn : X → Option Y) (k : Int) (vv : Y)
    (m : GMap Int X) : (memEnumerateSat fn m)[k]? = some vv ↔
    ∃ v, m[k]? = some v ∧ fn v = some vv := by
  unfold memEnumerateSat
  revert k vv
  apply map_fold_weak_ind (fun (b : GMap Int Y) (m : GMap Int X) =>
    ∀ k vv, b[k]? = some vv ↔ ∃ v, m[k]? = some v ∧ fn v = some vv)
  · simp
  · intro k₁ v₁ m r hn ih k vv
    cases hv : fn v₁ with
    | some y =>
      constructor
      · intro h
        rcases lookup_insert_some.mp h with ⟨rfl, rfl⟩|⟨hne, he⟩
        · exact ⟨v₁, Std.ExtTreeMap.getElem?_insert_self, hv⟩
        · obtain ⟨v, hm, hf⟩ := (ih _ _).mp he
          exact ⟨v, by rwa [lookup_insert_ne hne], hf⟩
      · rintro ⟨v, hm, hf⟩
        rcases lookup_insert_some.mp hm with ⟨rfl, rfl⟩|⟨hne, hm⟩
        · rw [hv] at hf
          cases hf
          exact Std.ExtTreeMap.getElem?_insert_self
        · exact (lookup_insert_ne hne).trans ((ih k vv).mpr ⟨_, hm, hf⟩)
    | none =>
      constructor
      · intro h
        obtain ⟨v, hm, hf⟩ := (ih _ _).mp h
        have hne : k ≠ k₁ := by rintro rfl; rw [hn] at hm; contradiction
        exact ⟨v, by rwa [lookup_insert_ne hne], hf⟩
      · rintro ⟨v, hm, hf⟩
        rcases lookup_insert_some.mp hm with ⟨rfl, rfl⟩|⟨_, hm⟩
        · rw [hv] at hf; contradiction
        · exact (ih _ _).mpr ⟨v, hm, hf⟩

@[rocq_alias simuliris.tree_borrows.steps_wf.mem_enumerate_initalized]
theorem mem_enumerate_initalized (it : Item) (z : Int) (v : AccessKind) :
    (memEnumerateSat protectorEndAction it.iperm)[z]? = some v ↔
    (itemLookup it z).initialized = .init ∧ (itemLookup it z).perm ≠ .cell ∧
      (v = .write ↔ (itemLookup it z).perm = .active) := by
  constructor
  · intro h
    obtain ⟨p, hp, hi⟩ := (mem_enumerate_sat_elem_of _ _ _ _).mp h
    rw [itemLookup, hp, Option.getD_some]
    rcases p with ⟨(_|_), (_|_|_|_|_|_)⟩ <;> cases hi <;> simp
  · rintro ⟨hi, ha⟩
    apply (mem_enumerate_sat_elem_of _ _ _ _).mpr
    unfold itemLookup at hi ha
    cases hp : it.iperm[z]? with
    | none => rw [hp] at hi; contradiction
    | some p =>
      rw [hp, Option.getD_some] at hi ha
      obtain ⟨ini, p⟩ := p
      cases hi
      refine ⟨_, rfl, ?_⟩
      cases p <;> cases v <;> simp_all [protectorEndAction]

@[rocq_alias simuliris.tree_borrows.steps_wf.tree_all_protected_initialized_exists_node]
theorem tree_all_protected_initialized_exists_node (cid : CallId) (tr : Tree Item) (tg : Tag)
    (lst : GMap Int AccessKind) : (tg, lst) ∈ treeGetAllProtectedTagsInitializedLocs cid tr ↔
    ExistsNode (fun it => it.itag = tg ∧ ProtectorIsForCall cid it.iprot ∧
      ∀ z v, lst[z]? = some v ↔ (itemLookup it z).initialized = .init ∧
        (itemLookup it z).perm ≠ .cell ∧ (v = .write ↔ (itemLookup it z).perm = .active)) tr := by
  induction tr with
  | empty =>
    change (tg, lst) ∈ (∅ : GSet (Tag × GMap Int AccessKind)) ↔ False
    simp
  | branch it s c ihs ihc =>
    unfold treeGetAllProtectedTagsInitializedLocs at *
    rw [foldNodes_branch, mem_union, mem_union, ExistsNode_branch]
    constructor
    · rintro ((h|h)|h)
      · split at h
        · rename_i he
          obtain ⟨he₁, he₂⟩ := Prod.mk.inj (mem_singleton.mp h)
          subst tg lst
          left
          refine ⟨rfl, ?_, mem_enumerate_initalized it⟩
          unfold ProtectorIsForCall
          cases hl : it.iprot <;> rw [hl] at he <;> exact he.symm
        · simp at h
      · exact .inr (.inl (ihs.mp h))
      · exact .inr (.inr (ihc.mp h))
    · rintro (⟨he, hprot, hh⟩|h|h)
      · subst tg
        left; left
        have he : some cid = it.iprot.map Protector.call := by
          unfold ProtectorIsForCall at hprot
          cases hl : it.iprot <;> rw [hl] at hprot <;> exact hprot.symm
        rw [ite_eq_left he, mem_singleton]
        congr 1
        apply GMap.ext
        intro z
        apply Option.ext
        intro v
        exact (hh z v).trans (mem_enumerate_initalized _ _ _).symm
      · exact .inl (.inr (ihs.mpr h))
      · exact .inr (ihc.mpr h)

section
variable {C : CallIdSet} {cid : CallId} {tr tr' : Tree Item}

@[rocq_alias simuliris.tree_borrows.steps_wf.tree_access_all_protected_initialized_more_init]
theorem tree_access_all_protected_initialized_more_init (hw : WfTree tr)
    (hp₀ : ParentsMoreInit tr) (h : treeAccessAllProtectedInitialized C cid tr = some tr') :
    ParentsMoreInit tr' := by
  refine tree_access_many_more_init_helper_1 C
    (FoldCode.enumerate FoldCode.code (treeGetAllProtectedTagsInitializedLocs cid tr).toList) hw ?_ hp₀ h
  intro tg S he
  have hh := (tree_all_protected_initialized_exists_node cid tr tg S).mp
    (Std.ExtTreeSet.mem_toList.mp ((FoldCode.perm _ _).mem_iff.mp he))
  refine existsNode_increasing _ _ _ hh ((everyNode_eqv_universal _ _).mpr ?_)
  exact fun _ _ hx => hx.1

@[rocq_alias simuliris.tree_borrows.steps_wf.tree_access_all_protected_initialized_more_active]
theorem tree_access_all_protected_initialized_more_active (hw : WfTree tr)
    (hp₀ : ParentsMoreActive tr) (h : treeAccessAllProtectedInitialized C cid tr = some tr') :
    ParentsMoreActive tr' := by
  refine tree_access_many_more_active_helper_1 C
    (FoldCode.enumerate FoldCode.code (treeGetAllProtectedTagsInitializedLocs cid tr).toList) hw ?_ hp₀ h
  intro tg S he
  have hh := (tree_all_protected_initialized_exists_node cid tr tg S).mp
    (Std.ExtTreeSet.mem_toList.mp ((FoldCode.perm _ _).mem_iff.mp he))
  refine existsNode_increasing _ _ _ hh ((everyNode_eqv_universal _ _).mpr ?_)
  exact fun _ _ hx => hx.1

@[rocq_alias simuliris.tree_borrows.steps_wf.tree_access_all_protected_initialized_protected_not_disabled]
theorem tree_access_all_protected_initialized_protected_not_disabled (hw : WfTree tr)
    (hi : ParentsMoreInit tr) (hp₀ : ProtectedParentsNotDisabled C tr) (h : treeAccessAllProtectedInitialized C cid tr = some tr') :
    ProtectedParentsNotDisabled C tr' := by
  refine tree_access_many_protected_not_disabled_helper_1 C
    (FoldCode.enumerate FoldCode.code (treeGetAllProtectedTagsInitializedLocs cid tr).toList) hw ?_ hi hp₀ h
  intro tg S he
  have hh := (tree_all_protected_initialized_exists_node cid tr tg S).mp
    (Std.ExtTreeSet.mem_toList.mp ((FoldCode.perm _ _).mem_iff.mp he))
  refine existsNode_increasing _ _ _ hh ((everyNode_eqv_universal _ _).mpr ?_)
  exact fun _ _ hx => hx.1

@[rocq_alias simuliris.tree_borrows.steps_wf.tree_access_all_protected_initialized_no_cousins]
theorem tree_access_all_protected_initialized_no_cousins (hw : WfTree tr)
    (hp₀ : NoActiveCousins C tr) (h : treeAccessAllProtectedInitialized C cid tr = some tr') :
    NoActiveCousins C tr' := by
  refine tree_access_many_no_cousins_helper_1 C
    (FoldCode.enumerate FoldCode.code (treeGetAllProtectedTagsInitializedLocs cid tr).toList) hw ?_ hp₀ h
  intro tg S he
  have hh := (tree_all_protected_initialized_exists_node cid tr tg S).mp
    (Std.ExtTreeSet.mem_toList.mp ((FoldCode.perm _ _).mem_iff.mp he))
  refine existsNode_increasing _ _ _ hh ((everyNode_eqv_universal _ _).mpr ?_)
  exact fun _ _ hx => hx.1

@[rocq_alias simuliris.tree_borrows.steps_wf.tree_access_all_protected_initialized_root_compat]
theorem tree_access_all_protected_initialized_root_compat {blk : Block} {hp : Mem} (hw : WfTree tr)
    (hp₀ : TreeRootCompatible tr blk hp) (h : treeAccessAllProtectedInitialized C cid tr = some tr') :
    TreeRootCompatible tr' blk hp := by
  refine tree_access_many_root_compat_helper_1 C
    (FoldCode.enumerate FoldCode.code (treeGetAllProtectedTagsInitializedLocs cid tr).toList) ?_ hw hp₀ h
  intro tg S he
  have hh := (tree_all_protected_initialized_exists_node cid tr tg S).mp
    (Std.ExtTreeSet.mem_toList.mp ((FoldCode.perm _ _).mem_iff.mp he))
  refine existsNode_increasing _ _ _ hh ((everyNode_eqv_universal _ _).mpr ?_)
  exact fun _ _ hx => hx.1

end

@[rocq_alias simuliris.tree_borrows.steps_wf.tree_access_many_compat_nexts_helper_2]
theorem tree_access_many_compat_nexts_helper_2 (C : CallIdSet) (tg : Tag)
    (L : GMap Int AccessKind) (a : Tag) (b : CallId) :
    PreserveTreeCompatNexts (fun tr => mapFold (fun l acc (t : Option (Tree Item)) =>
      t.bind (memoryAccessNonchildrenOnly acc C tg (l, 1))) (some tr) L) a a b b := by
  intro tr tr' hw
  dsimp only
  map_fold_weak_ind L as z acc L hn _ ih in tr'
  · intro h; cases h; exact hw
  · intro h
    obtain ⟨mid, ht, h⟩ := Option.bind_eq_some_iff.mp h
    exact memory_access_compat_nexts (ih _ ht) h

@[rocq_alias simuliris.tree_borrows.steps_wf.tree_access_many_compat_nexts_helper_1]
theorem tree_access_many_compat_nexts_helper_1 (C : CallIdSet)
    (E : List (Tag × GMap Int AccessKind)) (a : Tag) (b : CallId) :
    PreserveTreeCompatNexts (fun tr => E.foldr (fun (tg, L) (t : Option (Tree Item)) => t.bind fun t₁ =>
      mapFold (fun l acc (t₂ : Option (Tree Item)) =>
        t₂.bind (memoryAccessNonchildrenOnly acc C tg (l, 1))) (some t₁) L) (some tr)) a a b b := by
  intro tr tr' hw
  induction E generalizing tr' with
  | nil => intro h; cases h; exact hw
  | cons kv E ih =>
    obtain ⟨tg, L⟩ := kv
    dsimp only [List.foldr_cons]
    intro h
    obtain ⟨mid, ht, h⟩ := Option.bind_eq_some_iff.mp h
    exact tree_access_many_compat_nexts_helper_2 C tg L a b _ _ (ih _ ht) h

@[rocq_alias simuliris.tree_borrows.steps_wf.tree_access_all_protected_initialized_compat_nexts]
theorem tree_access_all_protected_initialized_compat_nexts (C : CallIdSet) (cid : CallId)
    (nxtp : Tag) (nxtc : CallId) :
    PreserveTreeCompatNexts (treeAccessAllProtectedInitialized C cid) nxtp nxtp nxtc nxtc := by
  intro tr tr' hw
  exact tree_access_many_compat_nexts_helper_1 C
    (FoldCode.enumerate FoldCode.code (treeGetAllProtectedTagsInitializedLocs cid tr).toList) nxtp nxtc tr tr' hw

section
variable {C : CallIdSet} {trs : Trees} {cid : CallId} {trs' : Trees}

@[rocq_alias simuliris.tree_borrows.steps_wf.trees_access_all_protected_initialized_pointwise_1]
theorem trees_access_all_protected_initialized_pointwise_1
    (h : treesAccessAllProtectedInitialized C cid trs = some trs') (k : Block) :
    (∀ tr, trs[k]? = some tr → ∃ tr', trs'[k]? = some tr' ∧ treeAccessAllProtectedInitialized C cid tr = some tr') ∧
    (trs[k]? = none → trs'[k]? = none) := by
  let fn := fun (k : Block) (ts : Option Trees) =>
    ts.bind (applyWithinTrees (treeAccessAllProtectedInitialized C cid) k)
  let Pk := fun (ts : Trees) (tr : Tree Item) (k : Block) =>
    ∃ tr', ts[k]? = some tr' ∧ treeAccessAllProtectedInitialized C cid tr = some tr'
  let P := fun (rr : Option Trees) (S : GSet Block) => ∀ ts : Trees, S ⊆ dom trs → rr = some ts →
    ∀ k : Block, (k ∈ S → ∀ tr, trs[k]? = some tr → Pk ts tr k) ∧ (k ∉ S → ts[k]? = trs[k]?)
  suffices P (setFold fn (some trs) (dom trs)) (dom trs) by
    obtain ⟨hi, ho⟩ := this trs' (fun _ h => h) h k
    constructor
    · intro tr ht
      exact hi (mem_dom.mpr (Option.isSome_iff_exists.mpr ⟨_, ht⟩)) _ ht
    · intro hn
      exact (ho (by simp [hn])).trans hn
  apply set_fold_ind P fn (some trs)
  · intro ts _ he k
    cases he
    exact ⟨fun h => by simp at h, fun _ => rfl⟩
  · intro j S rr hn ih ts hsub he
    cases rr with
    | none => contradiction
    | some ts₁ =>
      have hs := ih ts₁ (fun x hx => hsub x (mem_union.mpr (.inr hx))) rfl
      intro x
      have hj := (hs j).2 hn
      dsimp only [fn, Option.bind_some, applyWithinTrees] at he
      rw [hj] at he
      by_cases hx : x = j
      · subst x
        refine ⟨?_, fun h => (h (mem_union.mpr (.inl (mem_singleton.mpr rfl)))).elim⟩
        intro _ t ht
        rw [ht, Option.bind_some] at he
        obtain ⟨t', ht', he⟩ := Option.bind_eq_some_iff.mp he
        cases he
        exact ⟨t', Std.ExtTreeMap.getElem?_insert_self, ht'⟩
      · obtain ⟨hi, ho⟩ := hs x
        obtain ⟨t, _, he⟩ := Option.bind_eq_some_iff.mp he
        obtain ⟨t', _, he⟩ := Option.bind_eq_some_iff.mp he
        cases he
        constructor
        · intro hx' tr htr
          have hm := (mem_union.mp hx').resolve_left (mt mem_singleton.mp hx)
          obtain ⟨tr', htr', hh⟩ := hi hm _ htr
          exact ⟨tr', by rwa [lookup_insert_ne hx], hh⟩
        · intro h
          rw [lookup_insert_ne hx]
          exact ho fun hm => h (mem_union.mpr (.inr hm))

@[rocq_alias simuliris.tree_borrows.steps_wf.trees_access_all_protected_initialized_pointwise_2]
theorem trees_access_all_protected_initialized_pointwise_2
    (h : ∀ (k : Block) tr, trs[k]? = some tr → ∃ tr', treeAccessAllProtectedInitialized C cid tr = some tr') :
    ∃ ts, treesAccessAllProtectedInitialized C cid trs = some ts := by
  let fn := fun (k : Block) (ts : Option Trees) =>
    ts.bind (applyWithinTrees (treeAccessAllProtectedInitialized C cid) k)
  let Pk := fun (k : Block) => ∀ tr, trs[k]? = some tr → ∃ tr', treeAccessAllProtectedInitialized C cid tr = some tr'
  let P := fun (rr : Option Trees) (S : GSet Block) => S ⊆ dom trs → (∀ k, k ∈ S → Pk k) →
    ∃ ts, rr = some ts ∧ ∀ k : Block, k ∉ S → ts[k]? = trs[k]?
  suffices P (setFold fn (some trs) (dom trs)) (dom trs) by
    obtain ⟨ts, he, _⟩ := this (fun _ h => h) (fun k _ => h k)
    exact ⟨ts, he⟩
  apply set_fold_ind P fn (some trs)
  · exact fun _ _ => ⟨_, rfl, fun _ _ => rfl⟩
  · intro j S rr hn ih hsub hk
    obtain ⟨ts, he, ho⟩ := ih (fun x hx => hsub x (mem_union.mpr (.inr hx)))
      fun x hx => hk x (mem_union.mpr (.inr hx))
    have hj : j ∈ ({j} ∪ S : GSet Block) := mem_union.mpr (.inl (mem_singleton.mpr rfl))
    obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp (mem_dom.mp (hsub j hj))
    obtain ⟨t', ht'⟩ := hk j hj t ht
    subst rr
    dsimp only [fn, Option.bind_some, applyWithinTrees]
    rw [ho j hn, ht, Option.bind_some, ht', Option.bind_some]
    refine ⟨_, rfl, ?_⟩
    intro k hn'
    have hne : k ≠ j := by rintro rfl; exact hn' hj
    rw [lookup_insert_ne hne]
    exact ho k fun hm => hn' (mem_union.mpr (.inr hm))

@[rocq_alias simuliris.tree_borrows.steps_wf.trees_access_all_protected_initialized_backwards]
theorem trees_access_all_protected_initialized_backwards
    (h : treesAccessAllProtectedInitialized C cid trs = some trs') (k : Block) (t' : Tree Item)
    (ht' : trs'[k]? = some t') :
    ∃ t, trs[k]? = some t ∧ treeAccessAllProtectedInitialized C cid t = some t' := by
  obtain ⟨hi, ho⟩ := trees_access_all_protected_initialized_pointwise_1 h k
  cases ht : trs[k]? with
  | some t =>
    obtain ⟨u, hu, he⟩ := hi _ ht
    rw [ht'] at hu
    cases hu
    exact ⟨t, rfl, he⟩
  | none => rw [ho ht] at ht'; contradiction

@[rocq_alias simuliris.tree_borrows.steps_wf.trees_access_all_protected_initialized_same_dom]
theorem trees_access_all_protected_initialized_same_dom
    (h : treesAccessAllProtectedInitialized C cid trs = some trs') : dom trs = dom trs' := by
  apply LawfulSet.ext
  intro k
  obtain ⟨hi, ho⟩ := trees_access_all_protected_initialized_pointwise_1 h k
  rw [mem_dom, mem_dom, Option.isSome_iff_exists, Option.isSome_iff_exists]
  constructor
  · rintro ⟨t, ht⟩
    obtain ⟨u, hu, _⟩ := hi _ ht
    exact ⟨u, hu⟩
  · rintro ⟨t', ht'⟩
    cases ht : trs[k]? with
    | some t => exact ⟨t, rfl⟩
    | none => rw [ho ht] at ht'; contradiction

@[rocq_alias simuliris.tree_borrows.steps_wf.trees_access_all_protected_initialized_contains]
theorem trees_access_all_protected_initialized_contains {trs trs' : Trees} {tg : Tag} {blk : Block}
    (he : TreesContain tg trs blk) (h : treesAccessAllProtectedInitialized C cid trs = some trs') :
    TreesContain tg trs' blk := by
  unfold TreesContain TreesAtBlock at he ⊢
  cases ht : trs[blk]? with
  | none => rw [ht] at he; exact False.elim he
  | some t =>
    rw [ht] at he
    obtain ⟨t', ht', ha⟩ := (trees_access_all_protected_initialized_pointwise_1 h blk).1 _ ht
    rw [ht']
    exact preserve_tag_count_contains (tree_access_all_protected_initialized_tag_count C cid) he ha

end

section
variable {trs : Trees} {cids cidsnew : CallIdSet}

@[rocq_alias simuliris.tree_borrows.steps_wf.each_tree_protected_parents_not_disabled_shrink]
theorem each_tree_protected_parents_not_disabled_shrink (hw : WfTrees trs) (hsub : cidsnew ⊆ cids)
    (hp : EachTreeProtectedParentsNotDisabled cids trs) :
    EachTreeProtectedParentsNotDisabled cidsnew trs := by
  intro blk tr ht tg l
  have hu := hw.1 _ _ ht
  by_cases he : TreeContains tg tr
  case neg => exact every_child_not_in _ _ _ he
  apply (every_child_ParentChildIn _ _ _ hu (hu _ he)).mpr
  intro ip hdp tc huc hpc
  have hold := (every_child_ParentChildIn _ _ _ hu (hu _ he)).mp (hp _ _ ht tg l) ip hdp tc huc hpc
  apply (everyNode_eqv_universal _ _).mpr
  rintro ic hc htc hi ⟨c, hpc', hm⟩
  exact (everyNode_eqv_universal _ _).mp hold _ hc htc hi ⟨c, hpc', hsub c hm⟩

@[rocq_alias simuliris.tree_borrows.steps_wf.each_tree_no_active_cousins_shrink]
theorem each_tree_no_active_cousins_shrink (_hw : WfTrees trs) (hsub : cidsnew ⊆ cids)
    (hp : EachTreeNoActiveCousins cids trs) : EachTreeNoActiveCousins cidsnew trs := by
  intro blk tr ht t₁ i₁ t₂ i₂ off h₁ h₂ hr ha ha'
  refine hp _ _ ht _ _ _ _ _ h₁ h₂ hr ?_ ha'
  rcases ha with ha|⟨hp, hi⟩
  · exact .inl ha
  refine .inr ⟨?_, hi⟩
  rcases hp with ⟨⟨c, hc, hm⟩, hn⟩|hx
  · exact .inl ⟨⟨c, hc, hsub c hm⟩, hn⟩
  · exact .inr hx

end

@[rocq_alias simuliris.tree_borrows.steps_wf.endcall_step_wf_inner]
theorem endcall_step_wf_inner {trs' : Trees} {c : CallId} {σ : State} (_hc : c ∈ σ.scs)
    (h : treesAccessAllProtectedInitialized σ.scs c σ.strs = some trs') (hw : StateWf σ) :
    StateWf ⟨σ.shp, trs', σ.scs \ {c}, σ.snp, σ.snc⟩ := by
  -- Collect the repeated pointwise fact of lines 2646–2682 once. The
  -- per-block proofs use its backwards consequence to recover the old tree.
  have _hpoint := trees_access_all_protected_initialized_pointwise_1 h
  have hback := trees_access_all_protected_initialized_backwards h
  have hcount := tree_access_all_protected_initialized_tag_count σ.scs c
  have hw' : WfTrees trs' := by
    constructor
    · intro k t' ht'
      obtain ⟨t, ht, hr⟩ := hback _ _ ht'
      exact preserve_tag_count_wf hcount (hw.treeUnq.1 _ _ ht) hr
    · intro b₁ b₂ t₁ t₂ tg ht₁ ht₂ he₁ he₂
      obtain ⟨u₁, hu₁, hr₁⟩ := hback _ _ ht₁
      obtain ⟨u₂, hu₂, hr₂⟩ := hback _ _ ht₂
      exact hw.treeUnq.2 _ _ _ _ _ hu₁ hu₂ (preserve_tag_count_contains_2 hcount he₁ hr₁)
        (preserve_tag_count_contains_2 hcount he₂ hr₂)
  have hsub : σ.scs \ {c} ⊆ σ.scs := fun _ hm => (mem_diff.mp hm).1
  constructor
  · exact (trees_access_all_protected_initialized_same_dom h).symm.trans hw.dom
  · exact hw'
  · intro k t' ht'
    obtain ⟨t, ht, hr⟩ := hback _ _ ht'
    exact tree_access_all_protected_initialized_more_init (hw.treeUnq.1 _ _ ht) (hw.treeMoreInit _ _ ht) hr
  · intro k t' ht'
    obtain ⟨t, ht, hr⟩ := hback _ _ ht'
    exact tree_access_all_protected_initialized_more_active (hw.treeUnq.1 _ _ ht) (hw.treeMoreActive _ _ ht) hr
  · apply each_tree_protected_parents_not_disabled_shrink hw' hsub
    intro k t' ht'
    obtain ⟨t, ht, hr⟩ := hback _ _ ht'
    exact tree_access_all_protected_initialized_protected_not_disabled (hw.treeUnq.1 _ _ ht)
      (hw.treeMoreInit _ _ ht) (hw.treeNotDisabled _ _ ht) hr
  · apply each_tree_no_active_cousins_shrink hw' hsub
    intro k t' ht'
    obtain ⟨t, ht, hr⟩ := hback _ _ ht'
    exact tree_access_all_protected_initialized_no_cousins (hw.treeUnq.1 _ _ ht)
      (hw.treeNoActiveCousins _ _ ht) hr
  · intro k t' ht'
    obtain ⟨t, ht, hr⟩ := hback _ _ ht'
    exact tree_access_all_protected_initialized_compat_nexts _ _ _ _ _ _ (hw.treeCompat _ _ ht) hr
  · intro k t' ht'
    obtain ⟨t, ht, hr⟩ := hback _ _ ht'
    exact tree_access_all_protected_initialized_root_compat (hw.treeUnq.1 _ _ ht) (hw.rootsActive _ _ ht) hr
  · exact fun _ hm => hw.cidAgree _ (hsub _ hm)

@[rocq_alias simuliris.tree_borrows.steps_wf.endcall_step_wf]
theorem endcall_step_wf {σ σ' : State} {e e' : Expr} {n : CallId}
    {efs : List Expr} (hm : MemExprStep σ.shp e (.endCall n) σ'.shp e' efs)
    (hb : BorStep σ.strs σ.scs σ.snp σ.snc
      (.endCall n) σ'.strs σ'.scs σ'.snp σ'.snc) (hw : StateWf σ) : StateWf σ' := by
  obtain ⟨h', trs', cids', p', c'⟩ := σ'
  dsimp only at hm hb
  cases hm
  cases hb with
  | endCall _ _ hel hr => exact endcall_step_wf_inner hel hr hw

@[rocq_alias simuliris.tree_borrows.steps_wf.insert_child_notfound]
theorem insert_child_notfound (tr : Tree Item) (it : Item) (P : Item → Prop) [DecidablePred P]
    (h : EveryNode (fun x => ¬P x) tr) : insertChildAt tr it P = tr := by
  induction tr with
  | empty => rfl
  | branch d s c ihs ihc =>
    rw [EveryNode_branch] at h
    rw [insertChildAt, ite_eq_right h.1, ihs h.2.1, ihc h.2.2]

section
variable {blk : Block} {cids : CallIdSet} {oldt nxtp : Tag} {pk : PointerKind} {im : InteriorMut}
    {rk : RetagKind} {cid nxtc : CallId} {tro trn : Tree Item}

@[rocq_alias simuliris.tree_borrows.steps_wf.insert_child_wf]
theorem insert_child_wf {itnew : Item} (hit : ItemWf itnew nxtp.succ nxtc)
    (hn : createNewItem nxtp pk im rk cid = some itnew)
    (h : createChild cids oldt nxtp pk im rk cid tro = some trn)
    (hc : TreeItemsCompatNexts tro nxtp nxtc) (hw : WfTree tro) :
    TreeItemsCompatNexts trn nxtp.succ nxtc ∧ WfTree trn := by
  have h₂ := h
  rw [createChild, hn, Option.bind_some] at h
  by_cases he : TreeContains oldt tro
  case neg =>
    rw [insert_child_notfound _ _ _ ((every_not_eqv_not_exists _ _).mpr he)] at h
    cases h
    exact ⟨tree_items_compat_nexts_mono (Nat.le_succ _) (Nat.le_refl _) hc, hw⟩
  constructor
  case right =>
    intro tg ht
    rw [← count_gt0_exists] at ht
    by_cases htg : tg = nxtp
    · subst tg
      have hf : ¬TreeContains nxtp tro :=
        fun hx => tree_items_compat_next_not_containing hx hc (Int.le_refl _)
      obtain ⟨it, _, _, _⟩ := create_child_determined _ _ _ _ _ _ _ he hf _ _ h₂
      cases h
      exact inserted_unique _ _ _ _ (new_item_has_tag _ _ _ _ _ _ hn) hf (hw _ he)
    · have heq := create_child_preserves_count _ _ _ _ _ _ _ _ _ _ htg h₂
      rw [← heq] at ht
      rw [TreeUnique, ← heq]
      exact hw _ (count_gt0_exists.mp ht)
  · cases h
    exact (insert_true_preserves_every tro itnew (IsTag oldt) (fun it => ItemWf it nxtp.succ nxtc) hit).mp
      (tree_items_compat_nexts_mono (Nat.le_succ _) (Nat.le_refl _) hc)

@[rocq_alias simuliris.tree_borrows.steps_wf.insert_child_parents_more_init]
theorem insert_child_parents_more_init
    (h : createChild cids oldt nxtp pk im rk cid tro = some trn)
    (hp : ParentsMoreInit tro) (hwo : WfTree tro) (hwn : WfTree trn)
    (he : TreeContains oldt tro) (hf : ¬TreeContains nxtp tro) : ParentsMoreInit trn := by
  intro tg
  have hn := insertion_contains _ _ _ _ _ _ _ _ _ he h
  have ho := insertion_preserves_tags he h
  by_cases hne : tg = nxtp
  · subst tg
    apply (every_child_ParentChildIn _ _ _ (wf_tree_tree_unique hwn) (wf_tree_tree_unique hwn _ hn)).mpr
    intro ip hdp tc hu hpc
    apply (everyNode_eqv_universal _ _).mpr
    intro ic hic htc
    have heq : ic = ip := by
      apply (everyNode_eqv_universal _ _).mp hdp ic hic
      rw [IsTag, htc]
      rcases hpc with heq|hs
      · exact heq.symm
      · exact (insertion_order_nonstrictparent _ _ _ hf _ _ _ _ _ _ _ he h hs).elim
    subst ic
    exact fun _ => id
  by_cases hin : TreeContains tg trn
  case neg => exact every_child_not_in _ _ _ hin
  have hino := insertion_minimal_tags (Ne.symm hne) hin h
  apply (every_child_ParentChildIn _ _ _ (wf_tree_tree_unique hwn) (wf_tree_tree_unique hwn _ hin)).mpr
  intro ip hdp tc hu hpc
  by_cases hnc : tc = nxtp
  · subst tc
    apply (everyNode_eqv_universal _ _).mpr
    intro ic hic htc
    obtain ⟨it, hit, _, hd⟩ := create_child_determined _ _ _ _ _ _ _ he hf _ _ h
    have heq := (everyNode_eqv_universal _ _).mp hd _ hic htc
    subst ic
    unfold createNewItem at hit
    obtain ⟨p, hperm, hit⟩ := Option.bind_eq_some_iff.mp hit
    cases hit
    intro l hi
    simp [itemLookup] at hi
  · apply (everyNode_eqv_universal _ _).mpr
    intro ic hic htc
    have hco := insertion_minimal_tags (Ne.symm hnc) (unique_exists hu) h
    obtain ⟨po, hpo⟩ := unique_lookup _ _ (hwo _ hino)
    have hr : ParentChildIn tg tc tro := by
      rcases hpc with heq|hs
      · exact .inl heq
      right
      unfold createChild at h
      obtain ⟨it, hit, h⟩ := Option.bind_eq_some_iff.mp h
      have ht := new_item_has_tag _ _ _ _ _ _ hit
      cases h
      exact (insert_eqv_strict_rel _ _ _ _ _
        (fun hx => hne (hx.symm.trans ht)) (fun hx => hnc (hx.symm.trans ht))).mpr hs
    have hold := (every_child_ParentChildIn tg _ tro (wf_tree_tree_unique hwo)
      (wf_tree_tree_unique hwo _ hino)).mp (hp tg) _ hpo tc (hwo _ hco) hr
    obtain ⟨co, hc⟩ := unique_lookup _ _ (hwo _ hco)
    have hcn := create_child_preserves_determined _ _ _ _ _ _ _ _ _ _ _ hnc hc h
    have heqc := (everyNode_eqv_universal _ _).mp hcn ic hic htc
    subst ic
    have hpn := create_child_preserves_determined _ _ _ _ _ _ _ _ _ _ _ hne hpo h
    have heqp := tree_determined_unify hin hpn hdp
    subst ip
    apply (everyNode_eqv_universal _ _).mp hold co _ htc
    obtain ⟨x, hx, hxt⟩ := (existsNode_eqv_existential _ _).mp hco
    have heq := (everyNode_eqv_universal _ _).mp hc x hx hxt
    rwa [← heq]

@[rocq_alias simuliris.tree_borrows.steps_wf.apply_within_trees_insert_child_parents_more_init]
theorem apply_within_trees_insert_child_parents_more_init
    {trso trsn : Trees}
    (h : applyWithinTrees (createChild cids oldt nxtp pk im rk cid) blk trso = some trsn)
    (hp : EachTreeParentsMoreInit trso) (hwo : WfTrees trso) (hwn : WfTrees trsn)
    (he : TreesContain oldt trso blk) (hf : ¬TreesContain nxtp trso blk) :
    EachTreeParentsMoreInit trsn := by
  unfold applyWithinTrees at h
  obtain ⟨t, hl, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨t', hf', h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  rw [TreesContain, TreesAtBlock, hl] at he hf
  intro b x hx
  rcases lookup_insert_some.mp hx with ⟨rfl, rfl⟩|⟨_, hx⟩
  · exact insert_child_parents_more_init hf' (hp _ _ hl) (hwo.1 _ _ hl)
      (hwn.1 _ _ Std.ExtTreeMap.getElem?_insert_self) he hf
  · exact hp _ _ hx

@[rocq_alias simuliris.tree_borrows.steps_wf.insert_child_parents_more_active]
theorem insert_child_parents_more_active
    (h : createChild cids oldt nxtp pk im rk cid tro = some trn)
    (hp : ParentsMoreActive tro) (hwo : WfTree tro) (hwn : WfTree trn)
    (he : TreeContains oldt tro) (hf : ¬TreeContains nxtp tro) : ParentsMoreActive trn := by
  intro tg
  have hn := insertion_contains _ _ _ _ _ _ _ _ _ he h
  have ho := insertion_preserves_tags he h
  by_cases hne : tg = nxtp
  · subst tg
    apply (every_child_ParentChildIn _ _ _ (wf_tree_tree_unique hwn) (wf_tree_tree_unique hwn _ hn)).mpr
    intro ip hdp tc hu hpc
    apply (everyNode_eqv_universal _ _).mpr
    intro ic hic htc
    have heq : ic = ip := by
      apply (everyNode_eqv_universal _ _).mp hdp ic hic
      rw [IsTag, htc]
      rcases hpc with heq|hs
      · exact heq.symm
      · exact (insertion_order_nonstrictparent _ _ _ hf _ _ _ _ _ _ _ he h hs).elim
    subst ic
    exact fun _ ha => .inl ha
  by_cases hin : TreeContains tg trn
  case neg => exact every_child_not_in _ _ _ hin
  have hino := insertion_minimal_tags (Ne.symm hne) hin h
  apply (every_child_ParentChildIn _ _ _ (wf_tree_tree_unique hwn) (wf_tree_tree_unique hwn _ hin)).mpr
  intro ip hdp tc hu hpc
  by_cases hnc : tc = nxtp
  · subst tc
    apply (everyNode_eqv_universal _ _).mpr
    intro ic hic htc
    obtain ⟨it, hit, _, hd⟩ := create_child_determined _ _ _ _ _ _ _ he hf _ _ h
    have heq := (everyNode_eqv_universal _ _).mp hd _ hic htc
    subst ic
    unfold createNewItem at hit
    obtain ⟨p, hperm, hit⟩ := Option.bind_eq_some_iff.mp hit
    cases hit
    intro l ha
    simp only [itemLookup, Std.ExtTreeMap.getElem?_empty, Option.getD_none] at ha
    subst p
    cases pk <;> cases im <;> cases rk <;> cases hperm
  · apply (everyNode_eqv_universal _ _).mpr
    intro ic hic htc
    have hco := insertion_minimal_tags (Ne.symm hnc) (unique_exists hu) h
    obtain ⟨po, hpo⟩ := unique_lookup _ _ (hwo _ hino)
    have hr : ParentChildIn tg tc tro := by
      rcases hpc with heq|hs
      · exact .inl heq
      right
      unfold createChild at h
      obtain ⟨it, hit, h⟩ := Option.bind_eq_some_iff.mp h
      have ht := new_item_has_tag _ _ _ _ _ _ hit
      cases h
      exact (insert_eqv_strict_rel _ _ _ _ _
        (fun hx => hne (hx.symm.trans ht)) (fun hx => hnc (hx.symm.trans ht))).mpr hs
    have hold := (every_child_ParentChildIn tg _ tro (wf_tree_tree_unique hwo)
      (wf_tree_tree_unique hwo _ hino)).mp (hp tg) _ hpo tc (hwo _ hco) hr
    obtain ⟨co, hc⟩ := unique_lookup _ _ (hwo _ hco)
    have hcn := create_child_preserves_determined _ _ _ _ _ _ _ _ _ _ _ hnc hc h
    have heqc := (everyNode_eqv_universal _ _).mp hcn ic hic htc
    subst ic
    have hpn := create_child_preserves_determined _ _ _ _ _ _ _ _ _ _ _ hne hpo h
    have heqp := tree_determined_unify hin hpn hdp
    subst ip
    apply (everyNode_eqv_universal _ _).mp hold co _ htc
    obtain ⟨x, hx, hxt⟩ := (existsNode_eqv_existential _ _).mp hco
    have heq := (everyNode_eqv_universal _ _).mp hc x hx hxt
    rwa [← heq]

@[rocq_alias simuliris.tree_borrows.steps_wf.apply_within_trees_insert_child_parents_more_active]
theorem apply_within_trees_insert_child_parents_more_active
    {trso trsn : Trees}
    (h : applyWithinTrees (createChild cids oldt nxtp pk im rk cid) blk trso = some trsn)
    (hp : EachTreeParentsMoreActive trso) (hwo : WfTrees trso) (hwn : WfTrees trsn)
    (he : TreesContain oldt trso blk) (hf : ¬TreesContain nxtp trso blk) :
    EachTreeParentsMoreActive trsn := by
  unfold applyWithinTrees at h
  obtain ⟨t, hl, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨t', hf', h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  rw [TreesContain, TreesAtBlock, hl] at he hf
  intro b x hx
  rcases lookup_insert_some.mp hx with ⟨rfl, rfl⟩|⟨_, hx⟩
  · exact insert_child_parents_more_active hf' (hp _ _ hl) (hwo.1 _ _ hl)
      (hwn.1 _ _ Std.ExtTreeMap.getElem?_insert_self) he hf
  · exact hp _ _ hx

@[rocq_alias simuliris.tree_borrows.steps_wf.insert_child_protected_parents_not_disabled]
theorem insert_child_protected_parents_not_disabled
    (h : createChild cids oldt nxtp pk im rk cid tro = some trn)
    (hp : ProtectedParentsNotDisabled cids tro) (hwo : WfTree tro) (hwn : WfTree trn)
    (he : TreeContains oldt tro) (hf : ¬TreeContains nxtp tro) : ProtectedParentsNotDisabled cids trn := by
  intro tg off
  have hn := insertion_contains _ _ _ _ _ _ _ _ _ he h
  have ho := insertion_preserves_tags he h
  by_cases hne : tg = nxtp
  · subst tg
    apply (every_child_ParentChildIn _ _ _ (wf_tree_tree_unique hwn) (wf_tree_tree_unique hwn _ hn)).mpr
    intro ip hdp tc hu hpc
    apply (everyNode_eqv_universal _ _).mpr
    intro ic hic htc
    obtain ⟨it, hit, he', hd⟩ := create_child_determined _ _ _ _ _ _ _ he hf _ _ h
    have hep := tree_determined_unify he' hd hdp
    have heq : ic = ip := by
      apply (everyNode_eqv_universal _ _).mp hdp ic hic
      rw [IsTag, htc]
      rcases hpc with heq|hs
      · exact heq.symm
      · exact (insertion_order_nonstrictparent _ _ _ hf _ _ _ _ _ _ _ he h hs).elim
    subst ic
    subst ip
    unfold createNewItem at hit
    obtain ⟨p, _, hit⟩ := Option.bind_eq_some_iff.mp hit
    cases hit
    intro hi
    simp [itemLookup] at hi
  by_cases hin : TreeContains tg trn
  case neg => exact every_child_not_in _ _ _ hin
  have hino := insertion_minimal_tags (Ne.symm hne) hin h
  apply (every_child_ParentChildIn _ _ _ (wf_tree_tree_unique hwn) (wf_tree_tree_unique hwn _ hin)).mpr
  intro ip hdp tc hu hpc
  by_cases hnc : tc = nxtp
  · subst tc
    apply (everyNode_eqv_universal _ _).mpr
    intro ic hic htc
    obtain ⟨it, hit, _, hd⟩ := create_child_determined _ _ _ _ _ _ _ he hf _ _ h
    have heq := (everyNode_eqv_universal _ _).mp hd _ hic htc
    subst ic
    unfold createNewItem at hit
    obtain ⟨p, hperm, hit⟩ := Option.bind_eq_some_iff.mp hit
    cases hit
    intro hi
    simp [itemLookup] at hi
  · apply (everyNode_eqv_universal _ _).mpr
    intro ic hic htc
    have hco := insertion_minimal_tags (Ne.symm hnc) (unique_exists hu) h
    obtain ⟨po, hpo⟩ := unique_lookup _ _ (hwo _ hino)
    have hr : ParentChildIn tg tc tro := by
      rcases hpc with heq|hs
      · exact .inl heq
      right
      unfold createChild at h
      obtain ⟨it, hit, h⟩ := Option.bind_eq_some_iff.mp h
      have ht := new_item_has_tag _ _ _ _ _ _ hit
      cases h
      exact (insert_eqv_strict_rel _ _ _ _ _
        (fun hx => hne (hx.symm.trans ht)) (fun hx => hnc (hx.symm.trans ht))).mpr hs
    have hold := (every_child_ParentChildIn tg _ tro (wf_tree_tree_unique hwo)
      (wf_tree_tree_unique hwo _ hino)).mp (hp tg off) _ hpo tc (hwo _ hco) hr
    obtain ⟨co, hc⟩ := unique_lookup _ _ (hwo _ hco)
    have hcn := create_child_preserves_determined _ _ _ _ _ _ _ _ _ _ _ hnc hc h
    have heqc := (everyNode_eqv_universal _ _).mp hcn ic hic htc
    subst ic
    have hpn := create_child_preserves_determined _ _ _ _ _ _ _ _ _ _ _ hne hpo h
    have heqp := tree_determined_unify hin hpn hdp
    subst ip
    apply (everyNode_eqv_universal _ _).mp hold co _ htc
    obtain ⟨x, hx, hxt⟩ := (existsNode_eqv_existential _ _).mp hco
    have heq := (everyNode_eqv_universal _ _).mp hc x hx hxt
    rwa [← heq]

@[rocq_alias simuliris.tree_borrows.steps_wf.apply_within_trees_insert_child_protected_parents_not_disabled]
theorem apply_within_trees_insert_child_protected_parents_not_disabled
    {trso trsn : Trees}
    (h : applyWithinTrees (createChild cids oldt nxtp pk im rk cid) blk trso = some trsn)
    (hp : EachTreeProtectedParentsNotDisabled cids trso) (hwo : WfTrees trso) (hwn : WfTrees trsn)
    (he : TreesContain oldt trso blk) (hf : ¬TreesContain nxtp trso blk) :
    EachTreeProtectedParentsNotDisabled cids trsn := by
  unfold applyWithinTrees at h
  obtain ⟨t, hl, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨t', hf', h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  rw [TreesContain, TreesAtBlock, hl] at he hf
  intro b x hx
  rcases lookup_insert_some.mp hx with ⟨rfl, rfl⟩|⟨_, hx⟩
  · exact insert_child_protected_parents_not_disabled hf' (hp _ _ hl) (hwo.1 _ _ hl)
      (hwn.1 _ _ Std.ExtTreeMap.getElem?_insert_self) he hf
  · exact hp _ _ hx

@[rocq_alias simuliris.tree_borrows.steps_wf.insert_child_no_active_cousins]
theorem insert_child_no_active_cousins
    (h : createChild cids oldt nxtp pk im rk cid tro = some trn)
    (hp : NoActiveCousins cids tro) (_hwo : WfTree tro) (hwn : WfTree trn)
    (he : TreeContains oldt tro) (hf : ¬TreeContains nxtp tro) : NoActiveCousins cids trn := by
  intro tg₁ it₁ tg₂ it₂
  have hn := insertion_contains _ _ _ _ _ _ _ _ _ he h
  have ho := insertion_preserves_tags he h
  intro off h₁ h₂ hcs ha₁ ha₂
  by_cases hne₁ : tg₁ = nxtp
  · subst tg₁
    obtain ⟨it, hit, hl⟩ := create_child_determined _ _ _ _ _ _ _ he hf _ _ h
    have heq := tree_lookup_unique _ _ _ _ h₁ hl
    subst it₁
    unfold createNewItem at hit
    obtain ⟨p, hperm, hit⟩ := Option.bind_eq_some_iff.mp hit
    cases hit
    simp only [ActiveOrProtInit, itemLookup, Std.ExtTreeMap.getElem?_empty, Option.getD_none] at ha₁
    rcases ha₁ with ha|⟨_, hi⟩
    · subst p
      cases pk <;> cases im <;> cases rk <;> cases hperm
    · contradiction
  by_cases hne₂ : tg₂ = nxtp
  · subst tg₂
    obtain ⟨it, hit, hl⟩ := create_child_determined _ _ _ _ _ _ _ he hf _ _ h
    have heq := tree_lookup_unique _ _ _ _ h₂ hl
    subst it₂
    unfold createNewItem at hit
    obtain ⟨p, hperm, hit⟩ := Option.bind_eq_some_iff.mp hit
    cases hit
    simp only [itemLookup, Std.ExtTreeMap.getElem?_empty, Option.getD_none] at ha₂
    subst p
    cases pk <;> cases im <;> cases rk <;> cases hperm
  have hu₁ := hwn _ h₁.1
  have hu₂ := hwn _ h₂.1
  rw [TreeUnique, ← create_child_preserves_count _ _ _ _ _ _ _ _ _ _ hne₁ h] at hu₁
  rw [TreeUnique, ← create_child_preserves_count _ _ _ _ _ _ _ _ _ _ hne₂ h] at hu₂
  obtain ⟨i₁, hi₁⟩ := unique_implies_lookup hu₁
  obtain ⟨i₂, hi₂⟩ := unique_implies_lookup hu₂
  have he₁ := tree_determined_unify h₁.1 h₁.2
    (create_child_preserves_determined _ _ _ _ _ _ _ _ _ _ _ hne₁ hi₁.2 h)
  have he₂ := tree_determined_unify h₂.1 h₂.2
    (create_child_preserves_determined _ _ _ _ _ _ _ _ _ _ _ hne₂ hi₂.2 h)
  subst i₁ i₂
  exact hp _ _ _ _ _ hi₁ hi₂ ((create_child_same_rel_dec (Ne.symm hne₁) (Ne.symm hne₂) h).trans hcs) ha₁ ha₂

@[rocq_alias simuliris.tree_borrows.steps_wf.apply_within_trees_insert_child_no_active_cousins]
theorem apply_within_trees_insert_child_no_active_cousins
    {trso trsn : Trees}
    (h : applyWithinTrees (createChild cids oldt nxtp pk im rk cid) blk trso = some trsn)
    (hp : EachTreeNoActiveCousins cids trso) (hwo : WfTrees trso) (hwn : WfTrees trsn)
    (he : TreesContain oldt trso blk) (hf : ¬TreesContain nxtp trso blk) :
    EachTreeNoActiveCousins cids trsn := by
  unfold applyWithinTrees at h
  obtain ⟨t, hl, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨t', hf', h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  rw [TreesContain, TreesAtBlock, hl] at he hf
  intro b x hx
  rcases lookup_insert_some.mp hx with ⟨rfl, rfl⟩|⟨_, hx⟩
  · exact insert_child_no_active_cousins hf' (hp _ _ hl) (hwo.1 _ _ hl)
      (hwn.1 _ _ Std.ExtTreeMap.getElem?_insert_self) he hf
  · exact hp _ _ hx

end

@[rocq_alias simuliris.tree_borrows.steps_wf.state_wf_nt_not_contained]
theorem state_wf_nt_not_contained {σ : State} (blk : Block) (hw : StateWf σ) :
    ¬TreesContain σ.snp σ.strs blk := by
  unfold TreesContain TreesAtBlock
  cases ht : σ.strs[blk]? with
  | none => exact id
  | some t =>
    intro he
    obtain ⟨it, hit, htag⟩ := (existsNode_eqv_existential _ _).mp he
    have hi := (everyNode_eqv_universal _ _).mp (hw.treeCompat _ _ ht) it hit
    exact Nat.lt_irrefl _ (hi.tagValid _ htag)

@[rocq_alias simuliris.tree_borrows.steps_wf.create_new_item_wf]
theorem create_new_item_wf {it : Item} {nt : Tag} {pk : PointerKind} {im : InteriorMut}
    {rk : RetagKind} {cid nxtc' : CallId} (hc : cid < nxtc') (h : createNewItem nt pk im rk cid = some it) :
    ItemWf it nt.succ nxtc' := by
  unfold createNewItem at h
  obtain ⟨p, hp, h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  constructor
  · intro tg ht
    change nt = tg at ht
    subst tg
    exact Nat.lt_succ_self _
  · intro c he
    cases rk
    · have he' : cid = c := Option.some.inj he
      exact he' ▸ hc
    · contradiction
  · intro he
    change p = .active at he
    subst p
    cases pk <;> cases im <;> cases rk <;> cases hp
  · intro hs z he
    cases rk
    · simp only [Std.ExtTreeMap.getElem?_empty, Option.getD_none] at he
      subst p
      cases pk <;> cases im <;> cases hp
    · contradiction
  · intro _ _ he; simp at he
  · intro _ _ _ he; simp at he

@[rocq_alias simuliris.tree_borrows.steps_wf.create_child_root_compat]
theorem create_child_root_compat (ni : Item) (fn : Item → Prop) [DecidablePred fn]
    {tr tr' : Tree Item} {blk : Block} {hp : Mem} (hr : TreeRootCompatible tr blk hp)
    (h : insertChildAt tr ni fn = tr') : TreeRootCompatible tr' blk hp := by
  subst tr'
  cases tr with
  | empty => exact hr
  | branch it s c =>
    obtain ⟨hr, hs⟩ := hr
    subst s
    rw [insertChildAt]
    split <;> exact ⟨hr, rfl⟩

section
variable {C : CallIdSet} {ot nt : Tag} {pk : PointerKind} {im : InteriorMut}
    {rk : RetagKind} {cid : CallId} {trs trs' : Trees} {blk : Block}

@[rocq_alias simuliris.tree_borrows.steps_wf.create_child_roots_compat]
theorem create_child_roots_compat {hp : Mem} (hr : TreeRootsCompatible trs hp)
    (h : applyWithinTrees (createChild C ot nt pk im rk cid) blk trs = some trs') :
    TreeRootsCompatible trs' hp := by
  unfold applyWithinTrees at h
  obtain ⟨t, hl, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨t', hf', h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  unfold createChild at hf'
  obtain ⟨x, _, hf'⟩ := Option.bind_eq_some_iff.mp hf'
  intro b tr ht
  rcases lookup_insert_some.mp ht with ⟨rfl, rfl⟩|⟨_, ht⟩
  · exact create_child_root_compat x (IsTag ot) (hr _ _ hl) (Option.some.inj hf')
  · exact hr _ _ ht

@[rocq_alias simuliris.tree_borrows.steps_wf.create_child_tree_contains]
theorem create_child_tree_contains {blk' : Block} {tg : Tag} (he : TreesContain tg trs blk')
    (h : applyWithinTrees (createChild C ot nt pk im rk cid) blk trs = some trs') :
    TreesContain tg trs' blk' := by
  unfold applyWithinTrees at h
  obtain ⟨t, hl, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨t', hf', h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  unfold TreesContain TreesAtBlock at he ⊢
  cases hx : trs[blk']? with
  | none => rw [hx] at he; exact False.elim he
  | some tr =>
    by_cases hb : blk' = blk
    · subst blk'
      rw [Std.ExtTreeMap.getElem?_insert_self]
      rw [hl] at he
      exact insertion_preserves_tags he hf'
    · rw [lookup_insert_ne hb]
      exact he

@[rocq_alias simuliris.tree_borrows.steps_wf.retag_step_wf_inner]
theorem retag_step_wf_inner {σ : State} {blk : Block} {ot : Tag} {pk : PointerKind} {im : InteriorMut}
    {rk : RetagKind} {cid : CallId} {mid : Trees} (hw : StateWf σ)
    (he : TreesContain ot σ.strs blk) (hf : ¬TreesContain σ.snp σ.strs blk) (ha : cid ∈ σ.scs)
    (h : applyWithinTrees (createChild σ.scs ot σ.snp pk im rk cid) blk σ.strs = some mid) :
    StateWf ⟨σ.shp, mid, σ.scs, σ.snp.succ, σ.snc⟩ ∧ TreesContain σ.snp mid blk := by
  obtain ⟨hcm, hwm⟩ : TreesCompatNexts mid σ.snp.succ σ.snc ∧ WfTrees mid := by
    refine apply_within_trees_compat_both h ?_ ?_ ?_ ⟨hw.treeCompat, hw.treeUnq⟩
    · exact fun _ => tree_items_compat_nexts_mono (Nat.le_succ _) (Nat.le_refl _)
    · intro tr tr' hx hco hwo
      have hcr := hx
      unfold createChild at hx
      obtain ⟨it, hit, hx⟩ := Option.bind_eq_some_iff.mp hx
      exact insert_child_wf (create_new_item_wf (hw.cidAgree _ ha) hit) hit hcr hco hwo
    · intro tr tr' tg hx ht
      by_cases hne : tg = σ.snp
      · exact .inr (Int.ofNat_le.mpr (Nat.le_of_eq hne.symm))
      · exact .inl (insertion_minimal_tags (Ne.symm hne) ht hx)
  constructor
  · exact ⟨(apply_within_trees_same_dom h).symm.trans hw.dom, hwm,
      apply_within_trees_insert_child_parents_more_init h hw.treeMoreInit hw.treeUnq hwm he hf,
      apply_within_trees_insert_child_parents_more_active h hw.treeMoreActive hw.treeUnq hwm he hf,
      apply_within_trees_insert_child_protected_parents_not_disabled h hw.treeNotDisabled hw.treeUnq hwm he hf,
      apply_within_trees_insert_child_no_active_cousins h hw.treeNoActiveCousins hw.treeUnq hwm he hf,
      hcm, create_child_roots_compat hw.rootsActive h, hw.cidAgree⟩
  · unfold applyWithinTrees at h
    obtain ⟨t, hl, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨t', hf', h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    rw [TreesContain, TreesAtBlock, Std.ExtTreeMap.getElem?_insert_self]
    rw [TreesContain, TreesAtBlock, hl] at he
    exact insertion_contains _ _ _ _ _ _ _ _ _ he hf'

end

@[rocq_alias simuliris.tree_borrows.steps_wf.retag_step_wf]
theorem retag_step_wf {σ σ' : State} {e e' : Expr} {blk : Block} {range : Range'} {ot nt : Tag}
    {pk : PointerKind} {im : InteriorMut} {rk : RetagKind} {cid : CallId}
    {efs : List Expr} (hm : MemExprStep σ.shp e (.retag blk range ot nt pk im cid rk) σ'.shp e' efs)
    (hb : BorStep σ.strs σ.scs σ.snp σ.snc
      (.retag blk range ot nt pk im cid rk) σ'.strs σ'.scs σ'.snp σ'.snc) (hw : StateWf σ) : StateWf σ' := by
  obtain ⟨h, trs, cids, p, c⟩ := σ
  obtain ⟨h', trs', cids', p', c'⟩ := σ'
  dsimp only at hm hb
  cases hm
  cases hb with
  | retag mid _ _ _ _ _ _ _ _ hel he hf hcr hread =>
    obtain ⟨hwm, he'⟩ := retag_step_wf_inner hw he hf hel hcr
    exact access_step_wf_inner (σ := ⟨h, mid, cids, nt.succ, c⟩) (b := false) (acc := .read) he' hread hwm
  | retagNoop => exact hw

@[rocq_alias simuliris.tree_borrows.steps_wf.base_step_wf]
theorem base_step_wf {P : Prog} {σ σ' : State} {e e' : Expr} {efs : List Expr}
    (hs : BaseStep P e σ e' σ' efs) (hw : StateWf σ) : StateWf σ' := by
  cases hs with
  | headPure => exact hw
  | headImpure _ _ _ ev h' α' cids' p' c' _ hm hb =>
    cases ev with
    | alloc => exact alloc_step_wf (σ := σ) (σ' := ⟨h', α', cids', p', c'⟩) hm hb hw
    | dealloc => exact dealloc_step_wf (σ := σ) (σ' := ⟨h', α', cids', p', c'⟩) hm hb hw
    | copy => exact read_step_wf (σ := σ) (σ' := ⟨h', α', cids', p', c'⟩) hm hb hw
    | write => exact write_step_wf (σ := σ) (σ' := ⟨h', α', cids', p', c'⟩) hm hb hw
    | initCall => exact initcall_step_wf (σ := σ) (σ' := ⟨h', α', cids', p', c'⟩) hm hb hw
    | endCall => exact endcall_step_wf (σ := σ) (σ' := ⟨h', α', cids', p', c'⟩) hm hb hw
    | retag => exact retag_step_wf (σ := σ) (σ' := ⟨h', α', cids', p', c'⟩) hm hb hw
    | silent => cases hm

@[rocq_alias simuliris.tree_borrows.steps_wf.mem_apply_locs_id]
theorem mem_apply_locs_id {X : Type _} (fn : Option X → Option X) (z : Int) (sz : Nat) (M : GMap Int X)
    (h : ∀ off : Int, z ≤ off ∧ off < z + sz → ∃ k, M[off]? = some k ∧ fn (some k) = some k) :
    memApplyLocs fn z sz M = some M := by
  induction sz generalizing z M with
  | zero => rfl
  | succ sz ih =>
    obtain ⟨k, hk, hf⟩ := h z (by omega)
    rw [memApplyLocs, memApplyLoc, hk, hf, Option.bind_some, insert_id hk, Option.bind_some]
    exact ih _ _ fun off ho => h off (by omega)

@[rocq_alias simuliris.tree_borrows.steps_wf.zero_sized_memory_access_unchanged]
theorem zero_sized_memory_access_unchanged (b : Bool) (acc : AccessKind) (scs : CallIdSet)
    (t : Tag) (off : Int) (tr : Tree Item) :
    memoryAccessMaybeNonchildrenOnly b acc scs t (off, 0) tr = some tr := by
  dsimp only [memoryAccessMaybeNonchildrenOnly, treeApplyAccess]
  apply join_map_id_identical
  intro it _
  dsimp only [itemApplyAccess, permissionsApplyRange', memApplyRange']
  rw [mem_apply_locs_id]
  · rfl
  · intro z h
    omega

end Simuliris.TreeBorrows
