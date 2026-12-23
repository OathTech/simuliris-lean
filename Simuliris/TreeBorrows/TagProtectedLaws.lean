/-
Copyright (c) Iris developers and Simuliris developers
Released under the BSD 3-Clause license as described in LICENSE.
Port of simuliris/theories/tree_borrows/tag_protected_laws.v at 669e5f6.
-/
module

public import Simuliris.BaseLogic.GenSimProg
public import Simuliris.Simulation.Slsls
public import Simuliris.TreeBorrows.Defs
public import Simuliris.TreeBorrows.ClassInstances
public import Simuliris.TreeBorrows.LogicalState
public import Simuliris.TreeBorrows.TreesEqual.TreesEqualBase
public import Simuliris.TreeBorrows.TreesEqual.RandomLemmas

import Simuliris.Simulation.Lifting
import Simuliris.TreeBorrows.TkmapView
import Simuliris.TreeBorrows.StepsProgress
import Simuliris.TreeBorrows.StepsInv
import Simuliris.TreeBorrows.TreeAccessLaws
import Simuliris.TreeBorrows.InvAccessors

/-! Preserving logical protectors across accesses, deallocation, child creation and call return. -/

@[expose] public section

namespace Simuliris.TreeBorrows

open BorLang Stdpp GMap

@[rocq_alias simuliris.tree_borrows.tag_protected_laws.item_protected_for_noinit]
def ItemProtectedForNoinit (P : Prop) (noChildrenPredOn : Tag → Loc → Prop) (c : CallId)
    (it : Item) (blk : Block) (off : Int) (ps : LogicalProtector) :=
  ProtectorIsForCall c it.iprot ∧ ProtectorMatchesStrength ps it.iprot ∧
  (ps = .ensuringAccess .weaklyNoChildren → noChildrenPredOn it.itag (blk, off)) ∧
  (P → (itemLookup it off).initialized = .init) ∧
  (itemLookup it off).perm ≠ .disabled ∧ (itemLookup it off).perm ≠ .cell

@[rocq_alias simuliris.tree_borrows.tag_protected_laws.tag_protected_for_noinit]
def TagProtectedForNoinit (P : Prop) (Q : Tag → Loc → Prop) (c : CallId)
    (trs : Trees) (l : Loc) (t : Tag) (ps : LogicalProtector) :=
  match ps with
  | .ensuringAccess _ =>
    ∃ it, TreesLookup trs l.1 t it ∧ ItemProtectedForNoinit P Q c it l.1 l.2 ps
  | .deallocable =>
    ∀ it, TreesLookup trs l.1 t it → ItemProtectedForNoinit P Q c it l.1 l.2 ps

@[rocq_alias simuliris.tree_borrows.tag_protected_laws.into_tag_protected_for_noinit]
theorem into_tag_protected_for_noinit (P : Prop) (Q : Tag → Loc → Prop) (c : CallId)
    (trs : Trees) (l : Loc) (t : Tag) (ps : LogicalProtector)
    (h : TagProtectedFor Q c trs l t ps) : TagProtectedForNoinit P Q c trs l t ps := by
  cases ps
  · intro it hl
    obtain ⟨hp, hs, hw, hi, hd, hc⟩ := h it hl
    exact ⟨hp, hs, hw, fun _ => hi, hd, hc⟩
  · obtain ⟨it, hl, hp, hs, hw, hi, hd, hc⟩ := h
    exact ⟨it, hl, hp, hs, hw, fun _ => hi, hd, hc⟩

-- The two directions of the lookup below have the same in-range argument.
private theorem protected_access_in_range {tgAcc tgPrs : Tag} {l : Loc} {C : CallIdSet}
    {trs : Trees} {acc : AccessKind} {off : Int} {sz : Nat} {b : Bool} {it it' : Item}
    (hactive : ProtectorIsActive it'.iprot C)
    (hi : ¬ (l.1 = l.1 ∧ tgPrs = tgAcc ∧ off ≤ l.2 ∧ l.2 < off + sz) →
      (itemLookup it l.2).initialized = .init)
    (hd : (itemLookup it l.2).perm ≠ .disabled) (hc : (itemLookup it l.2).perm ≠ .cell)
    (ha : maybeNonChildrenOnly b (applyAccessPerm acc) (treesRelDec trs l.1 tgAcc tgPrs)
      (decide (ProtectorIsActive it'.iprot C)) (itemLookup it l.2) = some (itemLookup it' l.2)) :
    (itemLookup it' l.2).initialized = .init ∧ (itemLookup it' l.2).perm ≠ .disabled ∧
      (itemLookup it' l.2).perm ≠ .cell := by
  rcases maybe_non_children_only_effect_or_nop_strong b (applyAccessPerm acc)
      (treesRelDec trs l.1 tgAcc tgPrs) with he|he
  case inr =>
    obtain ⟨heq, _, d, hwhy⟩ := he (decide (ProtectorIsActive it'.iprot C)) (itemLookup it l.2)
    rw [heq] at ha
    rw [← Option.some.inj ha]
    refine ⟨hi ?_, hd, hc⟩
    rintro ⟨_, rfl, _⟩
    rw [trees_rel_dec_refl] at hwhy
    contradiction
  rw [(he _ _).1] at ha
  obtain ⟨_, hinit, hvalid⟩ := applyAccessPerm_eq_some_iff.mp ha
  have hi' : mostInit (itemLookup it l.2).initialized (requiresInit (treesRelDec trs l.1 tgAcc tgPrs))
      = .init := by
    by_cases heq : tgAcc = tgPrs
    · subst tgPrs
      rw [trees_rel_dec_refl, RandomLemmas.most_init_comm]
      rfl
    rw [hi (fun h => heq h.2.1.symm)]
    rfl
  have hnew := hinit.trans hi'
  exact ⟨hnew, hvalid hnew (decide_eq_true hactive), fun heq => hc ((applyAccessPerm_cell_iff ha).mpr heq)⟩

@[rocq_alias simuliris.tree_borrows.tag_protected_laws.tag_protected_preserved_by_access_strong]
theorem tag_protected_preserved_by_access_strong (tgAcc tgPrs : Tag) (l : Loc)
    (C : CallIdSet) (c : CallId) (trs trs' : Trees) (acc : AccessKind) (blk : Block)
    (off : Int) (sz : Nat) (b : Bool) (P : Tag → Loc → Prop)
    (ae : AccessEnsuring)
    (hw : WfTrees trs)
    (ha : applyWithinTrees (memoryAccessMaybeNonchildrenOnly b acc C tgAcc (off, sz))
      blk trs = some trs') (hcall : CallIsActive c C)
    (hold : TagProtectedForNoinit (¬ (blk = l.1 ∧ tgPrs = tgAcc ∧ off ≤ l.2 ∧ l.2 < off + sz))
      P c trs l tgPrs (.ensuringAccess ae)) :
    TagProtectedFor P c trs' l tgPrs (.ensuringAccess ae) := by
  obtain ⟨it, hl, hp, hs, hwk, hi, hd, hc⟩ := hold
  by_cases hin : l.1 = blk ∧ off ≤ l.2 ∧ l.2 < off + sz
  · obtain ⟨rfl, hin⟩ := hin
    obtain ⟨it', hl', _, hprot, hac⟩ :=
      apply_trees_access_lookup_general _ _ _ _ _ _ _ _ _ _ _ _ ha hw hin hl
    refine ⟨it', hl', ?_⟩
    unfold ItemProtectedFor
    rw [← hprot, trees_lookup_correct_tag hl', ← trees_lookup_correct_tag hl]
    refine ⟨hp, hs, hwk, ?_⟩
    have hactive : ProtectorIsActive it'.iprot C := ⟨c, hprot ▸ hp, hcall⟩
    exact protected_access_in_range hactive hi hd hc hac
  · obtain ⟨it', hl', _, hprot, hac⟩ :=
      apply_trees_access_lookup_outside _ _ _ _ _ _ _ _ _ _ _ _ _ ha hw hin hl
    refine ⟨it', hl', ?_⟩
    unfold ItemProtectedFor
    rw [← hprot, trees_lookup_correct_tag hl', ← trees_lookup_correct_tag hl, ← hac]
    exact ⟨hp, hs, hwk, hi (fun h => hin ⟨h.1.symm, h.2.2⟩), hd, hc⟩

@[rocq_alias simuliris.tree_borrows.tag_protected_laws.tag_protected_preserved_by_access_weak]
theorem tag_protected_preserved_by_access_weak (tgAcc tgPrs : Tag) (l : Loc)
    (C : CallIdSet) (c : CallId) (trs trs' : Trees) (acc : AccessKind) (blk : Block)
    (off : Int) (sz : Nat) (b : Bool) (P : Tag → Loc → Prop)
    (hw : WfTrees trs)
    (ha : applyWithinTrees (memoryAccessMaybeNonchildrenOnly b acc C tgAcc (off, sz))
      blk trs = some trs') (hcall : CallIsActive c C)
    (hold : TagProtectedForNoinit (¬ (blk = l.1 ∧ tgPrs = tgAcc ∧ off ≤ l.2 ∧ l.2 < off + sz))
      P c trs l tgPrs .deallocable) :
    TagProtectedFor P c trs' l tgPrs .deallocable := by
  by_cases hin : l.1 = blk ∧ off ≤ l.2 ∧ l.2 < off + sz
  · obtain ⟨rfl, hin⟩ := hin
    intro it' hl'
    obtain ⟨it, hl, _, hprot, hac⟩ :=
      apply_trees_access_lookup_general_rev _ _ _ _ _ _ _ _ _ _ _ _ ha hw hin hl'
    obtain ⟨hp, hs, _, hi, hd, hc⟩ := hold it hl
    unfold ItemProtectedFor
    rw [← hprot]
    refine ⟨hp, hs, (fun h => by cases h), ?_⟩
    have hactive : ProtectorIsActive it'.iprot C := ⟨c, hprot ▸ hp, hcall⟩
    exact protected_access_in_range hactive hi hd hc hac
  · intro it' hl'
    obtain ⟨it, hl, _, hprot, hac⟩ :=
      apply_trees_access_lookup_outside_rev _ _ _ _ _ _ _ _ _ _ _ _ _ ha hw hin hl'
    obtain ⟨hp, hs, _, hi, hd, hc⟩ := hold it hl
    unfold ItemProtectedFor
    rw [← hprot, ← hac]
    exact ⟨hp, hs, (fun h => by cases h), hi (fun h => hin ⟨h.1.symm, h.2.2⟩), hd, hc⟩

@[rocq_alias simuliris.tree_borrows.tag_protected_laws.tag_protected_preserved_by_access_init]
theorem tag_protected_preserved_by_access_init (tgAcc tgPrs : Tag) (l : Loc)
    (C : CallIdSet) (c : CallId) (trs trs' : Trees) (acc : AccessKind) (blk : Block)
    (off : Int) (sz : Nat) (b : Bool) (ps : LogicalProtector) (P : Tag → Loc → Prop)
    (hw : WfTrees trs)
    (ha : applyWithinTrees (memoryAccessMaybeNonchildrenOnly b acc C tgAcc (off, sz))
      blk trs = some trs') (hcall : CallIsActive c C)
    (hold : TagProtectedForNoinit (¬ (blk = l.1 ∧ tgPrs = tgAcc ∧ off ≤ l.2 ∧ l.2 < off + sz))
      P c trs l tgPrs ps) :
    TagProtectedFor P c trs' l tgPrs ps := by
  cases ps
  · exact tag_protected_preserved_by_access_weak _ _ _ _ _ _ _ _ _ _ _ _ _ hw ha hcall hold
  · exact tag_protected_preserved_by_access_strong _ _ _ _ _ _ _ _ _ _ _ _ _ _ hw ha hcall hold

@[rocq_alias simuliris.tree_borrows.tag_protected_laws.tag_protected_preserved_by_access]
theorem tag_protected_preserved_by_access (tgAcc tgPrs : Tag) (l : Loc)
    (C : CallIdSet) (c : CallId) (trs trs' : Trees) (acc : AccessKind) (blk : Block)
    (off : Int) (sz : Nat) (b : Bool) (ps : LogicalProtector) (P : Tag → Loc → Prop)
    (hw : WfTrees trs)
    (ha : applyWithinTrees (memoryAccessMaybeNonchildrenOnly b acc C tgAcc (off, sz))
      blk trs = some trs') (hcall : CallIsActive c C)
    (hold : TagProtectedFor P c trs l tgPrs ps) :
    TagProtectedFor P c trs' l tgPrs ps := by
  apply tag_protected_preserved_by_access_init _ _ _ _ _ _ _ _ _ _ _ _ _ _ hw ha hcall
  exact into_tag_protected_for_noinit _ _ _ _ _ _ _ hold

theorem CallSetInterp.after_access {P : Tag → Loc → Prop} {Mc : CallMap} {σ : State}
    {ts : Trees} {h : Mem} {k : AccessKind} {blk : Block} {off : Int} {sz : Nat} {t : Tag}
    (hc : CallSetInterp P Mc σ) (hw : StateWf σ)
    (ha : applyWithinTrees (memoryAccess k σ.scs t (off, sz)) blk σ.strs = some ts) :
    CallSetInterp P Mc ⟨h, ts, σ.scs, σ.snp, σ.snc⟩ := by
  refine ⟨?_, hc.2⟩
  intro c M hm
  obtain ⟨hin, hp⟩ := hc.1 _ _ hm
  refine ⟨hin, ?_⟩
  intro tg L hl
  obtain ⟨hv, hp'⟩ := hp _ _ hl
  refine ⟨hv, ?_⟩
  intro x ps hx
  exact tag_protected_preserved_by_access t tg x σ.scs c _ _ k _ _ _ false ps P
    hw.treeUnq ha hin (hp' x ps hx)

@[rocq_alias simuliris.tree_borrows.tag_protected_laws.tag_protected_preserved_by_delete]
theorem tag_protected_preserved_by_delete (tgAcc tgPrs : Tag) (l : Loc) (C : CallIdSet)
    (c : CallId) (trs trs' : Trees) (blk : Block) (off : Int) (sz : Nat)
    (ps : LogicalProtector) (P : Tag → Loc → Prop) (hw : WfTrees trs)
    (ha : applyWithinTrees (memoryDeallocate C tgAcc (off, sz)) blk trs = some trs')
    (hcall : CallIsActive c C)
    (hprotect : ∀ it, ps = .ensuringAccess .weaklyNoChildren → l.1 = blk →
      TreesLookup trs blk tgPrs it → P tgPrs l → ProtectorIsForCall c it.iprot →
      ((itemLookup it l.2).initialized = .init → (itemLookup it l.2).perm ≠ .disabled) → False)
    (hold : TagProtectedFor P c trs l tgPrs ps) :
    TagProtectedFor P c (trs'.erase blk) l tgPrs ps := by
  unfold memoryDeallocate at ha
  dsimp only at ha
  rw [apply_within_trees_bind] at ha
  obtain ⟨post, hread, ha⟩ := Option.bind_eq_some_iff.mp ha
  have hh := tag_protected_preserved_by_access _ _ _ _ _ _ _ _ _ _ _ false _ _ hw hread hcall hold
  by_cases hb : l.1 = blk
  · subst blk
    cases ps with
    | deallocable =>
      rintro it ⟨tr, htr, _⟩
      simp at htr
    | ensuringAccess ae =>
      exfalso
      obtain ⟨it, ⟨tr, htr, hlu⟩, hp, hs, _, hi, _, hnc⟩ := hh
      cases ae with
      | weaklyNoChildren =>
        obtain ⟨it', ⟨tr', htr', hlu'⟩, hp', _, hw', _, hd', _⟩ := hold
        rw [tree_lookup_correct_tag hlu'] at hw'
        exact hprotect it' rfl rfl ⟨tr', htr', hlu'⟩ (hw' rfl) hp' (fun _ => hd')
      | strongly =>
        rw [applyWithinTrees, htr, Option.bind_some] at ha
        obtain ⟨ok, hcheck, ha⟩ := Option.bind_eq_some_iff.mp ha
        have he := Option.isSome_of_eq_some hcheck
        rw [join_success_condition, everyNode_map, everyNode_eqv_universal] at he
        rw [← tree_lookup_correct_tag hlu] at hlu
        specialize he it (tree_lookup_to_exists_node _ _ _ hlu)
        dsimp only [Function.comp_apply] at he
        have hbad := is_Some_if_neg _ _ he
        have hstr : ProtectorIsStrong it.iprot := by
          generalize it.iprot = prot at hs ⊢
          cases prot <;> exact hs
        have hact : ProtectorIsActive it.iprot C := ⟨c, hp, hcall⟩
        rw [decide_eq_true hstr, decide_eq_true hact, Bool.true_and] at hbad
        apply of_decide_eq_false hbad
        unfold itemLookup at hi hnc
        cases hl : it.iperm[l.2]? with
        | none => rw [hl] at hi; contradiction
        | some lp =>
          rw [hl, Option.getD_some] at hi hnc
          refine ⟨l.2, lp, hl, ?_⟩
          change (protectorEndAction lp).isSome
          rw [protectorEndAction, hi]
          cases hv : lp.perm <;> first | rfl | exact (hnc hv).elim
  · cases ps
    · rintro it ⟨tr, htr, hlu⟩
      apply hh it
      rw [lookup_erase_ne hb] at htr
      unfold applyWithinTrees at ha
      obtain ⟨tr₁, _, ha⟩ := Option.bind_eq_some_iff.mp ha
      obtain ⟨tr₂, _, ha⟩ := Option.bind_eq_some_iff.mp ha
      cases ha
      rw [lookup_insert_ne hb] at htr
      exact ⟨tr, htr, hlu⟩
    · obtain ⟨it, ⟨tr, htr, hlu⟩, hp⟩ := hh
      refine ⟨it, ⟨tr, ?_, hlu⟩, hp⟩
      rw [lookup_erase_ne hb]
      unfold applyWithinTrees at ha
      obtain ⟨tr₁, _, ha⟩ := Option.bind_eq_some_iff.mp ha
      obtain ⟨tr₂, _, ha⟩ := Option.bind_eq_some_iff.mp ha
      cases ha
      rw [lookup_insert_ne hb, htr]

@[rocq_alias simuliris.tree_borrows.tag_protected_laws.tag_protected_preserved_by_create_strong]
theorem tag_protected_preserved_by_create_strong (tgPar tgCld : Tag)
    (pk : PointerKind) (im : InteriorMut) (rk : RetagKind) (C : CallIdSet) (cc c : CallId)
    (trs trs' : Trees) (blk : Block) (l : Loc) (tgPrs : Tag) (P : Tag → Loc → Prop)
    (ae : AccessEnsuring) (_hw : WfTrees trs) (hn : tgCld ≠ tgPrs)
    (ha : applyWithinTrees (createChild C tgPar tgCld pk im rk cc) blk trs = some trs')
    (hold : TagProtectedFor P c trs l tgPrs (.ensuringAccess ae)) :
    TagProtectedFor P c trs' l tgPrs (.ensuringAccess ae) := by
  unfold applyWithinTrees at ha
  obtain ⟨tr, htr, ha⟩ := Option.bind_eq_some_iff.mp ha
  obtain ⟨tr', hnew, ha⟩ := Option.bind_eq_some_iff.mp ha
  cases ha
  obtain ⟨it, ⟨tt, htt, hit⟩, hp⟩ := hold
  refine ⟨it, ?_, hp⟩
  by_cases hb : l.1 = blk
  case neg => exact ⟨tt, by rw [lookup_insert_ne hb, htt], hit⟩
  subst blk
  have he := Option.some.inj (htt.symm.trans htr)
  subst tt
  refine ⟨tr', Std.ExtTreeMap.getElem?_insert_self, insertion_preserves_tags hit.1 hnew, ?_⟩
  exact create_child_preserves_determined _ _ _ _ _ _ _ _ _ _ _ hn.symm hit.2 hnew

@[rocq_alias simuliris.tree_borrows.tag_protected_laws.tag_protected_preserved_by_create_weak]
theorem tag_protected_preserved_by_create_weak (tgPar tgCld : Tag)
    (pk : PointerKind) (im : InteriorMut) (rk : RetagKind) (C : CallIdSet) (cc c : CallId)
    (trs trs' : Trees) (blk : Block) (l : Loc) (tgPrs : Tag) (P : Tag → Loc → Prop)
    (_hw : WfTrees trs) (hn : tgCld ≠ tgPrs)
    (ha : applyWithinTrees (createChild C tgPar tgCld pk im rk cc) blk trs = some trs')
    (hold : TagProtectedFor P c trs l tgPrs .deallocable) :
    TagProtectedFor P c trs' l tgPrs .deallocable := by
  unfold applyWithinTrees at ha
  obtain ⟨tr, htr, ha⟩ := Option.bind_eq_some_iff.mp ha
  obtain ⟨tr', hnew, ha⟩ := Option.bind_eq_some_iff.mp ha
  cases ha
  rintro it ⟨tt, htt, hit⟩
  apply hold it
  by_cases hb : l.1 = blk
  case neg =>
    rw [lookup_insert_ne hb] at htt
    exact ⟨tt, htt, hit⟩
  subst blk
  rw [Std.ExtTreeMap.getElem?_insert_self] at htt
  cases htt
  refine ⟨tr, htr, insertion_minimal_tags hn hit.1 hnew, ?_⟩
  unfold createChild at hnew
  obtain ⟨ii, hii, hnew⟩ := Option.bind_eq_some_iff.mp hnew
  cases hnew
  apply (insert_true_preserves_every tr ii (IsTag tgPar) (fun i => IsTag tgPrs i → i = it) ?_).mpr hit.2
  intro he
  exact (hn ((new_item_has_tag _ _ _ _ _ _ hii).symm.trans he)).elim

@[rocq_alias simuliris.tree_borrows.tag_protected_laws.tag_protected_preserved_by_create]
theorem tag_protected_preserved_by_create (ps : LogicalProtector) (tgPar tgCld : Tag)
    (pk : PointerKind) (im : InteriorMut) (rk : RetagKind) (C : CallIdSet) (cc c : CallId)
    (trs trs' : Trees) (blk : Block) (l : Loc) (tgPrs : Tag) (P : Tag → Loc → Prop)
    (hw : WfTrees trs) (hn : tgCld ≠ tgPrs)
    (ha : applyWithinTrees (createChild C tgPar tgCld pk im rk cc) blk trs = some trs')
    (hold : TagProtectedFor P c trs l tgPrs ps) :
    TagProtectedFor P c trs' l tgPrs ps := by
  cases ps
  · exact tag_protected_preserved_by_create_weak _ _ _ _ _ _ _ _ _ _ _ _ _ _ hw hn ha hold
  · exact tag_protected_preserved_by_create_strong _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hw hn ha hold

@[rocq_alias simuliris.tree_borrows.tag_protected_laws.tag_protected_for_tree]
def TagProtectedForTree (P : Tag → Loc → Prop) (c : CallId) (tr : Tree Item) (l : Loc)
    (t : Tag) (ps : LogicalProtector) :=
  match ps with
  | .deallocable => ∀ it, TreeLookup tr t it → ItemProtectedFor P c it l.1 l.2 ps
  | .ensuringAccess _ => ∃ it, TreeLookup tr t it ∧ ItemProtectedFor P c it l.1 l.2 ps

@[rocq_alias simuliris.tree_borrows.tag_protected_laws.tag_protected_for_tree_spec]
theorem tag_protected_for_tree_spec (trs : Trees) (tr : Tree Item) (c : CallId) (l : Loc)
    (t : Tag) (ps : LogicalProtector) (P : Tag → Loc → Prop) (h : trs[l.1]? = some tr) :
    TagProtectedForTree P c tr l t ps ↔ TagProtectedFor P c trs l t ps := by
  cases ps <;> constructor
  · rintro hh it ⟨tr', htr, hit⟩
    have he := Option.some.inj (h.symm.trans htr)
    subst tr'
    exact hh it hit
  · intro hh it hit
    exact hh it ⟨tr, h, hit⟩
  · rintro ⟨it, hl, hp⟩
    exact ⟨it, ⟨tr, h, hl⟩, hp⟩
  · rintro ⟨it, ⟨tr', hl, hit⟩, hp⟩
    have he := Option.some.inj (h.symm.trans hl)
    subst tr'
    exact ⟨it, hit, hp⟩

@[rocq_alias simuliris.tree_borrows.tag_protected_laws.tag_protected_preserved_by_access_tree]
theorem tag_protected_preserved_by_access_tree (tgAcc tgPrs : Tag) (l : Loc)
    (C : CallIdSet) (c : CallId) (tr tr' : Tree Item) (acc : AccessKind) (off : Int) (sz : Nat)
    (b : Bool) (ps : LogicalProtector) (P : Tag → Loc → Prop)
    (hw : WfTree tr) (ha : memoryAccessMaybeNonchildrenOnly b acc C tgAcc (off, sz) tr = some tr')
    (hcall : CallIsActive c C) (hold : TagProtectedForTree P c tr l tgPrs ps) :
    TagProtectedForTree P c tr' l tgPrs ps := by
  have hw' := wf_tree_wf_singleton_any l.1 _ hw
  have hl : ((∅ : Trees).insert l.1 tr)[l.1]? = some tr := Std.ExtTreeMap.getElem?_insert_self
  have hl' : ((∅ : Trees).insert l.1 tr')[l.1]? = some tr' := Std.ExtTreeMap.getElem?_insert_self
  apply (tag_protected_for_tree_spec _ _ _ _ _ _ _ hl').mpr
  apply tag_protected_preserved_by_access tgAcc _ _ _ _ _ _ acc l.1 off sz b _ _ hw' _ hcall
  · exact (tag_protected_for_tree_spec _ _ _ _ _ _ _ hl).mp hold
  · rw [applyWithinTrees, hl, Option.bind_some, ha, Option.bind_some, insert_insert_same]

@[rocq_alias simuliris.tree_borrows.tag_protected_laws.tree_access_many_preserve_tag_protected_for_2]
theorem tree_access_many_preserve_tag_protected_for_2 (C : CallIdSet) (tg : Tag)
    (L : GMap Int AccessKind) (tr tr' : Tree Item) (c : CallId) (l : Loc) (tgPrs : Tag) (ps : LogicalProtector)
    (P : Tag → Loc → Prop) (hw : WfTree tr) (hact : CallIsActive c C) :
    let fn := fun (L : GMap Int AccessKind) tr =>
      mapFold (fun l acc (t : Option (Tree Item)) =>
        t.bind (memoryAccessNonchildrenOnly acc C tg (l, 1))) (some tr) L
    fn L tr = some tr' →
    TagProtectedForTree P c tr l tgPrs ps → TagProtectedForTree P c tr' l tgPrs ps := by
  dsimp only
  map_fold_weak_ind L as z acc L _ _ ih in tr'
  · intro h; cases h; exact id
  · intro h
    obtain ⟨mid, ht, h⟩ := Option.bind_eq_some_iff.mp h
    have hm := ih _ ht
    have hw' := preserve_tag_count_wf (tree_access_many_helper_2 C tg L) hw ht
    intro hp
    exact tag_protected_preserved_by_access_tree tg _ _ _ _ _ _ _ _ _ true _ _ hw' h hact (hm hp)

@[rocq_alias simuliris.tree_borrows.tag_protected_laws.tree_access_many_preserve_tag_protected_for_1]
theorem tree_access_many_preserve_tag_protected_for_1 (C : CallIdSet)
    (E : List (Tag × GMap Int AccessKind)) (tr tr' : Tree Item) (c : CallId) (l : Loc) (tgPrs : Tag) (ps : LogicalProtector)
    (P : Tag → Loc → Prop) (hw : WfTree tr) (hact : CallIsActive c C) :
    let fn := fun (E : List (Tag × GMap Int AccessKind)) tr =>
      E.foldr (fun (tg, L) (t : Option (Tree Item)) => t.bind fun t₁ =>
        mapFold (fun l acc (t₂ : Option (Tree Item)) =>
          t₂.bind (memoryAccessNonchildrenOnly acc C tg (l, 1))) (some t₁) L) (some tr)
    fn E tr = some tr' →
    TagProtectedForTree P c tr l tgPrs ps → TagProtectedForTree P c tr' l tgPrs ps := by
  dsimp only
  induction E generalizing tr' with
  | nil => intro h; cases h; exact id
  | cons kv E ih =>
    obtain ⟨tg, L⟩ := kv
    rw [List.foldr_cons]
    intro h
    obtain ⟨mid, ht, h⟩ := Option.bind_eq_some_iff.mp h
    have hm := ih _ ht
    have hw' := preserve_tag_count_wf (tree_access_many_helper_1 C E) hw ht
    intro hp
    exact tree_access_many_preserve_tag_protected_for_2 C tg L _ _ _ _ _ _ _ hw' hact h (hm hp)

@[rocq_alias simuliris.tree_borrows.tag_protected_laws.tree_access_many_preserve_tag_protected_for]
theorem tree_access_many_preserve_tag_protected_for (C : CallIdSet) (cid : CallId)
    (tr tr' : Tree Item) (c : CallId) (l : Loc) (tgPrs : Tag) (ps : LogicalProtector)
    (P : Tag → Loc → Prop) (hw : WfTree tr) (hact : CallIsActive c C)
    (h : treeAccessAllProtectedInitialized C cid tr = some tr')
    (hold : TagProtectedForTree P c tr l tgPrs ps) :
    TagProtectedForTree P c tr' l tgPrs ps := by
  dsimp only [treeAccessAllProtectedInitialized, setFold] at h
  exact tree_access_many_preserve_tag_protected_for_1 C
    (FoldCode.enumerate FoldCode.code (treeGetAllProtectedTagsInitializedLocs cid tr).toList)
    _ _ _ _ _ _ _ hw hact h hold

@[rocq_alias simuliris.tree_borrows.tag_protected_laws.trees_access_many_preserve_tag_protected_for]
theorem trees_access_many_preserve_tag_protected_for (C : CallIdSet) (cid : CallId)
    (trs trs' : Trees) (c : CallId) (l : Loc) (tgPrs : Tag) (ps : LogicalProtector)
    (P : Tag → Loc → Prop) (hw : WfTrees trs) (hact : CallIsActive c C)
    (h : treesAccessAllProtectedInitialized C cid trs = some trs')
    (hold : TagProtectedFor P c trs l tgPrs ps) :
    TagProtectedFor P c trs' l tgPrs ps := by
  obtain ⟨blk, off⟩ := l
  cases ps
  · rintro it ⟨tr', htr', hit⟩
    obtain ⟨hf, hb⟩ := trees_access_all_protected_initialized_pointwise_1 h blk
    obtain ⟨tr, htr⟩ : ∃ tr, trs[blk]? = some tr := by
      cases he : trs[blk]? with
      | some tr => exact ⟨tr, rfl⟩
      | none =>
        change trs'[blk]? = some tr' at htr'
        rw [hb he] at htr'
        contradiction
    obtain ⟨t, ht, hr⟩ := hf tr htr
    have he := Option.some.inj (htr'.symm.trans ht)
    subst t
    have hp := (tag_protected_for_tree_spec _ _ _ _ _ _ _ htr).mpr hold
    have hp' := tree_access_many_preserve_tag_protected_for _ _ _ _ _ _ _ _ _
      (hw.1 _ _ htr) hact hr hp
    exact hp' it hit
  · obtain ⟨tr, htr⟩ : ∃ tr, trs[blk]? = some tr := by
      obtain ⟨_, ⟨tr, ht, _⟩, _⟩ := hold
      exact ⟨tr, ht⟩
    obtain ⟨tr', htr', hr⟩ := (trees_access_all_protected_initialized_pointwise_1 h blk).1 _ htr
    apply (tag_protected_for_tree_spec _ _ _ _ _ _ _ htr').mp
    apply tree_access_many_preserve_tag_protected_for _ _ _ _ _ _ _ _ _ (hw.1 _ _ htr) hact hr
    exact (tag_protected_for_tree_spec _ _ _ _ _ _ _ htr).mpr hold

@[rocq_alias simuliris.tree_borrows.tag_protected_laws.call_set_interp_remove]
theorem callSetInterp_remove (c : CallId) (M : CallMap) (σ σ' : State) (P : Tag → Loc → Prop)
    (_hc : σ.snc = σ'.snc) (ht : σ.snp = σ'.snp) (hs : σ.scs \ {c} = σ'.scs)
    (_hh : σ.shp = σ'.shp) (hw : StateWf σ)
    (ha : treesAccessAllProtectedInitialized σ.scs c σ.strs = some σ'.strs)
    (hi : CallSetInterp P M σ) : CallSetInterp P (M.erase c) σ' := by
  obtain ⟨hi, hinj⟩ := hi
  constructor
  case right =>
    intro c₁ M₁ c₂ M₂ t h₁ h₂
    exact hinj _ _ _ _ t (lookup_erase_some.mp h₁).2 (lookup_erase_some.mp h₂).2
  intro c' M' h
  by_cases he : c' = c
  · subst c'; simp at h
  rw [lookup_erase_ne he] at h
  obtain ⟨hin, hp⟩ := hi _ _ h
  constructor
  · rw [← hs, Iris.Std.LawfulSet.mem_diff, Iris.Std.LawfulSet.mem_singleton]
    exact ⟨hin, he⟩
  intro t S hS
  obtain ⟨hv, hl⟩ := hp _ _ hS
  refine ⟨ht ▸ hv, ?_⟩
  intro l ps hls
  exact trees_access_many_preserve_tag_protected_for _ _ _ _ _ _ _ _ _ hw.treeUnq hin ha (hl _ _ hls)

@[rocq_alias simuliris.tree_borrows.tag_protected_laws.tag_protected_for_mono]
theorem tag_protected_for_mono (P1 P2 : Tag → Loc → Prop) (c : CallId) (trs : Trees)
    (l : Loc) (tg : Tag) (ps : LogicalProtector)
    (hweak : ∀ (l : Loc) it, TreesLookup trs l.1 tg it → ProtectorIsForCall c it.iprot →
      ((itemLookup it l.2).initialized = .init → (itemLookup it l.2).perm ≠ .disabled) →
      P1 it.itag l → P2 it.itag l)
    (h : TagProtectedFor P1 c trs l tg ps) : TagProtectedFor P2 c trs l tg ps := by
  rcases ps with _|(_|_)
  · intro it hit
    obtain ⟨hp, hs, _, hr⟩ := h it hit
    exact ⟨hp, hs, (fun h => by cases h), hr⟩
  · obtain ⟨it, hl, hp, hs, _, hr⟩ := h
    exact ⟨it, hl, hp, hs, (fun h => by cases h), hr⟩
  · obtain ⟨it, hl, hp, hs, hP, hi, hd, hc⟩ := h
    exact ⟨it, hl, hp, hs, (fun he => hweak l it hl hp (fun _ => hd) (hP he)), hi, hd, hc⟩

@[rocq_alias simuliris.tree_borrows.tag_protected_laws.call_set_interp_mono]
theorem callSetInterp_mono (M : CallMap) (σ : State) (P1 P2 : Tag → Loc → Prop)
    (hweak : ∀ tg c (l : Loc) it, CallIsActive c σ.scs → TreesLookup σ.strs l.1 tg it →
      ProtectorIsForCall c it.iprot →
      ((itemLookup it l.2).initialized = .init → (itemLookup it l.2).perm ≠ .disabled) →
      P1 it.itag l → P2 it.itag l)
    (h : CallSetInterp P1 M σ) : CallSetInterp P2 M σ := by
  refine ⟨?_, h.2⟩
  intro c S hS
  obtain ⟨hc, ht⟩ := h.1 _ _ hS
  refine ⟨hc, ?_⟩
  intro t L hL
  obtain ⟨hv, hl⟩ := ht _ _ hL
  refine ⟨hv, ?_⟩
  intro l ps hp
  exact tag_protected_for_mono _ _ _ _ _ _ _ (fun l' it => hweak t c l' it hc) (hl _ _ hp)

end Simuliris.TreeBorrows
