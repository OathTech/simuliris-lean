/-
Copyright (c) Iris developers and Simuliris developers
Released under the BSD 3-Clause license as described in LICENSE.
Port of simuliris/theories/tree_borrows/loc_controlled_laws.v at 669e5f6.
-/
module

public import Simuliris.BaseLogic.GenSimProg
public import Simuliris.Simulation.Slsls
public import Simuliris.TreeBorrows.Defs
public import Simuliris.TreeBorrows.ClassInstances
public import Simuliris.TreeBorrows.LogicalState
public import Simuliris.TreeBorrows.TreesEqual.TreesEqualBase

import Simuliris.Simulation.Lifting
import Simuliris.TreeBorrows.TkmapView
import Simuliris.TreeBorrows.StepsProgress
import Simuliris.TreeBorrows.StepsInv
import Simuliris.TreeBorrows.TreeAccessLaws
import Simuliris.TreeBorrows.InvAccessors
import Simuliris.TreeBorrows.TreesEqual.RandomLemmas

/-! Preservation, invalidation and access consequences of location control. -/

@[expose] public section

namespace Simuliris.TreeBorrows

open BorLang Stdpp GMap

-- The same two cases occur for both public and unique ownership.
private theorem outside_access_rel {b : Bool} {kind : AccessKind} {cids : CallIdSet} {accTg : Tag}
    {off1 : Int} {sz : Nat} {blk k : Block} {σ σ' : State} {tr tr' : Tree Item}
    (ha : applyWithinTrees (memoryAccessMaybeNonchildrenOnly b kind cids accTg (off1, sz))
      blk σ.strs = some σ'.strs)
    (htr : σ.strs[k]? = some tr) (htr' : σ'.strs[k]? = some tr') (t t' : Tag) :
    relDec tr' t t' = relDec tr t t' := by
  unfold applyWithinTrees at ha
  obtain ⟨x, hx, ha⟩ := Option.bind_eq_some_iff.mp ha
  obtain ⟨y, hy, ha⟩ := Option.bind_eq_some_iff.mp ha
  rw [← Option.some.inj ha] at htr'
  by_cases hb : k = blk
  · subst blk
    rw [Std.ExtTreeMap.getElem?_insert_self] at htr'
    cases htr'
    have he := Option.some.inj (hx.symm.trans htr)
    subst x
    exact (access_same_rel_dec hy _ _).symm
  · rw [lookup_insert_ne hb, htr] at htr'
    cases htr'
    rfl

@[rocq_alias simuliris.tree_borrows.loc_controlled_laws.loc_controlled_access_outside]
theorem loc_controlled_access_outside (l : Loc) (tk : TagKind) (sc : Scalar) (cids : CallIdSet)
    (σ σ' : State) (kind : AccessKind) (blk : Block) (off1 : Int) (sz : Nat) (accTg luTg : Tag)
    (b : Bool)
    (ha : applyWithinTrees (memoryAccessMaybeNonchildrenOnly b kind cids accTg (off1, sz))
      blk σ.strs = some σ'.strs)
    (hh : σ.shp[l]? = σ'.shp[l]?) (hs : σ.scs = σ'.scs) (hw : StateWf σ)
    (hout : ¬ (l.1 = blk ∧ off1 ≤ l.2 ∧ l.2 < off1 + sz))
    (hlc : LocControlled l luTg tk sc σ) : LocControlled l luTg tk sc σ' := by
  intro hpre
  cases tk with
  | pub =>
    obtain ⟨it, hl, hperm⟩ := hpre
    obtain ⟨old, hlo, _, hp, he⟩ :=
      apply_trees_access_lookup_outside_rev _ _ _ _ _ _ _ _ _ _ _ _ _ ha hw.treeUnq hout hl
    obtain ⟨⟨it₀, tr₀, hl₀, ht₀, hi, hsame, hothers⟩, hsc⟩ :=
      hlc ⟨old, hlo, by rw [he]; exact hperm⟩
    refine ⟨?_, hh ▸ hsc⟩
    obtain ⟨tr, htr, hit⟩ := hlo
    have ht := Option.some.inj (ht₀.symm.trans htr)
    subst tr₀
    have hi₀ := RandomLemmas.tree_lookup_unique _ _ _ _ hl₀ hit
    subst it₀
    obtain ⟨tr', htr', hit'⟩ := hl
    refine ⟨it, tr', hit', htr', he ▸ hi, he ▸ hsame, ?_⟩
    intro other t hl'
    have hother : TreesLookup σ'.strs l.1 t other := ⟨tr', htr', hl'⟩
    obtain ⟨other₀, ⟨x, hx, hlo⟩, _, _, heq⟩ :=
      apply_trees_access_lookup_outside_rev _ _ _ _ _ _ _ _ _ _ _ _ _ ha hw.treeUnq hout hother
    have ht' := Option.some.inj (hx.symm.trans htr)
    subst x
    specialize hothers other₀ t hlo
    have hr := outside_access_rel ha htr htr' luTg t
    rw [rel_dec_flip2 tr t luTg] at hothers
    rw [rel_dec_flip2 tr' t luTg, hr, ← heq]
    exact hothers
  | unq tkk =>
    obtain ⟨it, hl, hperm⟩ := hpre
    obtain ⟨old, hlo, _, hp, he⟩ :=
      apply_trees_access_lookup_outside_rev _ _ _ _ _ _ _ _ _ _ _ _ _ ha hw.treeUnq hout hl
    obtain ⟨⟨it₀, tr₀, hl₀, ht₀, hi, hsame, hothers⟩, hsc⟩ :=
      hlc ⟨old, hlo, by rw [he]; exact hperm⟩
    refine ⟨?_, hh ▸ hsc⟩
    obtain ⟨tr, htr, hit⟩ := hlo
    have ht := Option.some.inj (ht₀.symm.trans htr)
    subst tr₀
    have hi₀ := RandomLemmas.tree_lookup_unique _ _ _ _ hl₀ hit
    subst it₀
    obtain ⟨tr', htr', hit'⟩ := hl
    refine ⟨it, tr', hit', htr', he ▸ hi, ?_, ?_⟩
    · intro hfrz
      specialize hsame (by rw [he, hs, hp]; exact hfrz)
      rw [← he]
      exact hsame
    intro other t hl'
    have hother : TreesLookup σ'.strs l.1 t other := ⟨tr', htr', hl'⟩
    obtain ⟨other₀, ⟨x, hx, hlo⟩, _, _, heq⟩ :=
      apply_trees_access_lookup_outside_rev _ _ _ _ _ _ _ _ _ _ _ _ _ ha hw.treeUnq hout hother
    have ht' := Option.some.inj (hx.symm.trans htr)
    subst x
    specialize hothers other₀ t hlo
    have hr := outside_access_rel ha htr htr' luTg t
    rw [rel_dec_flip2 tr t luTg] at hothers
    rw [rel_dec_flip2 tr' t luTg, hr, ← heq]
    rw [← he, ← hp, ← hs]
    exact hothers
  | local_ =>
    obtain ⟨⟨old, tr, hit, htr, hi, hsame, hnp, hothers⟩, hsc⟩ := hlc trivial
    obtain ⟨it, ⟨tr', htr', hit'⟩, _, hp, he⟩ :=
      apply_trees_access_lookup_outside _ _ _ _ _ _ _ _ _ _ _ _ _ ha hw.treeUnq hout ⟨tr, htr, hit⟩
    refine ⟨⟨it, tr', hit', htr', he ▸ hi, he ▸ hsame, hp ▸ hnp, ?_⟩, hh ▸ hsc⟩
    intro other t hl
    have hw' : WfTree tr' := by
      by_cases hb : l.1 = blk
      · subst blk
        rw [applyWithinTrees, htr, Option.bind_some] at ha
        obtain ⟨y, hy, ha⟩ := Option.bind_eq_some_iff.mp ha
        rw [← Option.some.inj ha, Std.ExtTreeMap.getElem?_insert_self] at htr'
        cases htr'
        exact memory_access_wf (hw.treeUnq.1 _ _ htr) hy
      · unfold applyWithinTrees at ha
        obtain ⟨x, hx, ha⟩ := Option.bind_eq_some_iff.mp ha
        obtain ⟨y, hy, ha⟩ := Option.bind_eq_some_iff.mp ha
        rw [← Option.some.inj ha, lookup_insert_ne hb] at htr'
        exact hw.treeUnq.1 _ _ htr'
    have hu := wf_tree_tree_unique hw' _ hl.1
    have hu₀ : TreeUnique t tr := by
      by_cases hb : l.1 = blk
      · subst blk
        rw [applyWithinTrees, htr, Option.bind_some] at ha
        obtain ⟨y, hy, ha⟩ := Option.bind_eq_some_iff.mp ha
        rw [← Option.some.inj ha, Std.ExtTreeMap.getElem?_insert_self] at htr'
        cases htr'
        unfold TreeUnique
        rw [tree_apply_access_same_count hy]
        exact hu
      · unfold applyWithinTrees at ha
        obtain ⟨x, hx, ha⟩ := Option.bind_eq_some_iff.mp ha
        obtain ⟨y, hy, ha⟩ := Option.bind_eq_some_iff.mp ha
        rw [← Option.some.inj ha, lookup_insert_ne hb, htr] at htr'
        cases htr'
        exact hu
    have he₀ := unique_exists hu₀
    obtain ⟨it₀, hd⟩ := unique_lookup _ _ hu₀
    exact hothers it₀ t ⟨he₀, hd⟩

-- Both option binds, including the check on the result of a protected access.
private theorem loc_access_parts {acc : AccessKind} {rel : RelPos} {ip : Bool} {p q : LazyPermission}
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

@[rocq_alias simuliris.tree_borrows.loc_controlled_laws.loc_controlled_write_becomes_active]
theorem loc_controlled_write_becomes_active (l : Loc) (sc : Scalar) (σ σ' : State)
    (blk : Block) (off1 : Int) (sz : Nat) (tg : Tag) (vls : Value) (scold : Scalar)
    (tkkold : TkActivationKind)
    (ha : applyWithinTrees (memoryAccess .write σ.scs tg (off1, sz)) blk σ.strs = some σ'.strs)
    (hh : writeMem (blk, off1) vls σ.shp = σ'.shp) (hs : σ.scs = σ'.scs)
    (hw : StateWf σ) (hb : l.1 = blk) (hsz : vls.length = sz)
    (hc : TreesContain tg σ.strs blk) (hsc : (listToHeaplet vls off1)[l.2]? = some sc)
    (hold : LocControlled l tg (.unq tkkold) scold σ) :
    LocControlled l tg (.unq .act) sc σ' := by
  have hheap : σ'.shp[l]? = some sc := by
    rw [← hh]
    rcases writeMem_lookup_case (blk, off1) vls σ.shp l with ⟨i, _, he, hi⟩|⟨hne, _⟩
    · rw [he, hi]
      rw [he] at hsc
      dsimp only [shiftLoc] at hsc
      rwa [list_to_heaplet_nth] at hsc
    · have hbounds := list_to_heaplet_lookup_Some _ _ _ _ hsc
      change Block × Int at l
      exfalso
      apply hne (l.2 - off1).toNat (by omega)
      exact Prod.ext hb (show l.2 = off1 + ↑(l.2 - off1).toNat by omega)
  have hw₀ := hw.treeUnq
  have _hw₁ := apply_within_trees_wf ha (memory_access_tag_count false _ _ _ _) hw₀
  subst blk
  have ha' := ha
  unfold applyWithinTrees at ha'
  obtain ⟨tr, htr, ha'⟩ := Option.bind_eq_some_iff.mp ha'
  obtain ⟨tr', hac, ha'⟩ := Option.bind_eq_some_iff.mp ha'
  have htr' : σ'.strs[l.1]? = some tr' := by
    rw [← Option.some.inj ha', Std.ExtTreeMap.getElem?_insert_self]
  rw [TreesContain, TreesAtBlock, htr] at hc
  have hu := wf_tree_tree_unique (hw₀.1 _ _ htr) _ hc
  obtain ⟨old, hd⟩ := unique_lookup _ _ hu
  have hlu : TreeLookup tr tg old := ⟨hc, hd⟩
  have hin : off1 ≤ l.2 ∧ l.2 < off1 + sz := hsz ▸ list_to_heaplet_lookup_Some _ _ _ _ hsc
  obtain ⟨it, ⟨tr₀, htr₀, hit⟩, _, _, hself⟩ :=
    apply_trees_access_lookup_general false _ _ _ _ _ _ _ _ _ _ _ ha hw₀ hin ⟨tr, htr, hlu⟩
  intro _
  have he := Option.some.inj (htr₀.symm.trans htr')
  subst tr₀
  refine ⟨⟨it, tr', hit, htr', ?_⟩, hheap⟩
  obtain ⟨ha₂, hi, hpre, _⟩ :
      ((itemLookup it l.2).perm = .active ∨ (itemLookup old l.2).perm = .cell) ∧
      (itemLookup it l.2).initialized = .init ∧ BorStatePre l tg (.unq tkkold) σ ∧
      ((itemLookup old l.2).initialized = .init → (itemLookup old l.2).perm = .frozen →
        ProtectorIsActive old.iprot σ.scs) := by
    rw [trees_rel_dec_refl] at hself
    obtain ⟨hx, hi, _⟩ := loc_access_parts hself
    rw [RandomLemmas.most_init_comm] at hi
    refine ⟨?_, hi, ⟨old, ⟨tr, htr, hlu⟩, ?_⟩, ?_⟩
    · generalize (itemLookup old l.2).perm = p at hx ⊢
      generalize decide (ProtectorIsActive it.iprot σ.scs) = b at hx
      rcases p with _|(_|_)|_|_|_|_ <;> cases b <;>
        first | exact .inl (Option.some.inj hx.symm) | exact .inr rfl | cases hx
    · intro _ he
      rw [he] at hx
      cases hx
    · intro _ he
      rw [he] at hx
      cases hx
  obtain ⟨⟨old', tr₁, hlu', ht₁, _, hsame, hothers⟩, _⟩ := hold hpre
  have ht := Option.some.inj (ht₁.symm.trans htr)
  subst tr₁
  refine ⟨hi, ?_⟩
  rcases ha₂ with hactive|hcell
  case inr =>
    have heq := RandomLemmas.tree_lookup_unique _ _ _ _ hlu' hlu
    subst old'
    rw [hcell] at hsame
    exact (hsame (fun hf => by contradiction)).elim
  constructor
  · intro _
    rw [hactive]
  intro other t hl
  obtain ⟨other₀, ⟨tr₁, ht₁, hlo⟩, _, _, hperm⟩ :=
    apply_trees_access_lookup_general_rev _ _ _ _ _ _ _ _ _ _ _ false ha hw₀ hin ⟨tr', htr', hl⟩
  have heq := Option.some.inj (ht₁.symm.trans htr)
  subst tr₁
  specialize hothers _ _ hlo
  rw [treesRelDec, htr] at hperm
  dsimp only [maybeNonChildrenOnly, Bool.false_eq_true, ite_false] at hperm
  rw [← access_same_rel_dec hac, rel_dec_flip2 tr t tg]
  rw [rel_dec_flip2 tr t tg] at hothers
  obtain ⟨hx, hi', _⟩ := loc_access_parts hperm
  rw [← hs]
  rcases hr : relDec tr tg t with (d|_)|((_|_)|_)
  all_goals rw [hr] at hx hi' hothers
  · cases d
    · change (itemLookup other₀ l.2).perm = .disabled at hothers
      rw [hothers] at hx
      exact Option.some.inj hx.symm
    · trivial
  · rcases hothers with hlazy|ho
    · left
      rw [hi', hlazy]
      rfl
    right
    generalize (itemLookup other₀ l.2).perm = p at hx
    generalize (itemLookup other l.2).perm = q at hx ⊢
    generalize decide (ProtectorIsActive other.iprot σ.scs) = b at hx
    cases p <;> cases b <;> cases hx <;> trivial
  · intro heq
    rw [heq] at hx
    generalize (itemLookup other₀ l.2).perm = p at hx
    generalize decide (ProtectorIsActive other.iprot σ.scs) = b at hx
    rcases p with _|(_|_)|_|_|_|_ <;> cases b <;> cases hx
  · intro heq
    rw [heq] at hx
    generalize (itemLookup other₀ l.2).perm = p at hx
    generalize decide (ProtectorIsActive other.iprot σ.scs) = b at hx
    rcases p with _|(_|_)|_|_|_|_ <;> cases b <;> cases hx
  · trivial

-- Rocq infers A : Type. Keep its elimination into data as well as propositions.
@[rocq_alias simuliris.tree_borrows.loc_controlled_laws.loc_controlled_write_invalidates_others]
noncomputable opaque loc_controlled_write_invalidates_others (l : Loc) (sc : Scalar) (σ σ' : State)
    (blk : Block) (off1 : Int) (sz : Nat) (tgAcc tgLu : Tag) (tk : TagKind) (A : Sort _)
    (ha : applyWithinTrees (memoryAccess .write σ.scs tgAcc (off1, sz)) blk σ.strs = some σ'.strs)
    (hs : σ.scs = σ'.scs) (hw : StateWf σ) (hb : l.1 = blk)
    (hin : off1 ≤ l.2 ∧ l.2 < off1 + sz) (hne : tgAcc ≠ tgLu) (hc : TreesContain tgAcc σ.strs blk)
    (hlc : LocControlled l tgLu tk sc σ) (hpre : BorStatePre l tgLu tk σ') : A := by
  subst blk
  apply False.elim
  have ha' := ha
  unfold applyWithinTrees at ha'
  obtain ⟨tr, htr, ha'⟩ := Option.bind_eq_some_iff.mp ha'
  obtain ⟨tr', hac, ha'⟩ := Option.bind_eq_some_iff.mp ha'
  have htr' : σ'.strs[l.1]? = some tr' := by
    rw [← Option.some.inj ha', Std.ExtTreeMap.getElem?_insert_self]
  cases tk with
  | pub =>
    obtain ⟨it, ⟨tr₁, ht₁, hit⟩, hnd⟩ := hpre
    have he := Option.some.inj (ht₁.symm.trans htr')
    subst tr₁
    obtain ⟨old, ⟨tr₀, ht₀, hlo⟩, _, hp, hperm⟩ :=
      apply_trees_access_lookup_general_rev _ _ _ _ _ _ _ _ _ _ _ false ha hw.treeUnq hin
        ⟨tr', htr', hit⟩
    have he₀ := Option.some.inj (ht₀.symm.trans htr)
    subst tr₀
    have hold : (itemLookup old l.2).initialized = .init → (itemLookup old l.2).perm ≠ .disabled := by
      intro hi hd
      obtain ⟨hx, hi', _⟩ := loc_access_parts hperm
      apply hnd (by rw [hi', hi]; rfl)
      rw [hd] at hx
      cases hr : treesRelDec σ.strs l.1 tgAcc tgLu <;> rw [hr] at hx <;>
        first | exact Option.some.inj hx.symm | cases hx
    obtain ⟨⟨old', tr₂, hlo', ht₂, hi, hf, _⟩, _⟩ := hlc ⟨old, ⟨tr, htr, hlo⟩, hold⟩
    have het := Option.some.inj (ht₂.symm.trans htr)
    subst tr₂
    have heit := RandomLemmas.tree_lookup_unique _ _ _ _ hlo' hlo
    subst old'
    obtain ⟨hx, hi', _⟩ := loc_access_parts hperm
    rw [hf] at hx
    apply hnd (by rw [hi', hi]; rfl)
    cases hr : treesRelDec σ.strs l.1 tgAcc tgLu <;> rw [hr] at hx <;>
        first | exact Option.some.inj hx.symm | cases hx
  | unq tkk =>
    obtain ⟨it, ⟨tr₁, ht₁, hit⟩, hnd⟩ := hpre
    have he := Option.some.inj (ht₁.symm.trans htr')
    subst tr₁
    obtain ⟨old, ⟨tr₀, ht₀, hlo⟩, _, hp, hperm⟩ :=
      apply_trees_access_lookup_general_rev _ _ _ _ _ _ _ _ _ _ _ false ha hw.treeUnq hin
        ⟨tr', htr', hit⟩
    have he₀ := Option.some.inj (ht₀.symm.trans htr)
    subst tr₀
    have hold : (itemLookup old l.2).initialized = .init → (itemLookup old l.2).perm ≠ .disabled := by
      intro hi hd
      obtain ⟨hx, hi', _⟩ := loc_access_parts hperm
      apply hnd (by rw [hi', hi]; rfl)
      rw [hd] at hx
      cases hr : treesRelDec σ.strs l.1 tgAcc tgLu <;> rw [hr] at hx <;>
        first | exact Option.some.inj hx.symm | cases hx
    obtain ⟨⟨old', tr₂, hlo', ht₂, hi, hsame, hothers⟩, _⟩ := hlc ⟨old, ⟨tr, htr, hlo⟩, hold⟩
    have het := Option.some.inj (ht₂.symm.trans htr)
    subst tr₂
    have heit := RandomLemmas.tree_lookup_unique _ _ _ _ hlo' hlo
    subst old'
    rw [TreesContain, TreesAtBlock, htr] at hc
    have hwtr := hw.treeUnq.1 _ _ htr
    have hu := wf_tree_tree_unique hwtr tgAcc hc
    obtain ⟨itacc, hd⟩ := unique_lookup _ _ hu
    have hlu : TreeLookup tr tgAcc itacc := ⟨hc, hd⟩
    specialize hsame (by
      intro hf
      obtain ⟨hx, hi', _⟩ := loc_access_parts hperm
      rw [hf] at hx
      exfalso
      apply hnd (by rw [hi', hi]; rfl)
      cases hr : treesRelDec σ.strs l.1 tgAcc tgLu <;> rw [hr] at hx <;>
        first | exact Option.some.inj hx.symm | cases hx)
    cases hr : relDec tr tgAcc tgLu with
    | foreign f =>
      obtain ⟨itacc', ⟨tr₁, ht₁, _⟩, _, _, hpermacc⟩ :=
        apply_trees_access_lookup_general false _ _ _ _ _ _ _ _ _ _ _ ha hw.treeUnq hin ⟨tr, htr, hlu⟩
      have heq := Option.some.inj (ht₁.symm.trans htr')
      subst tr₁
      rw [trees_rel_dec_refl] at hpermacc
      specialize hothers _ _ hlu
      obtain ⟨hx, hi', _⟩ := loc_access_parts hperm
      obtain ⟨_hy, _, _⟩ := loc_access_parts hpermacc
      rw [← hp, hs, treesRelDec, htr] at hx
      dsimp only at hx
      rw [hr] at hx hothers
      specialize hnd (by rw [hi', hi]; rfl)
      generalize (itemLookup old l.2).perm = p at hx hsame
      generalize decide (ProtectorIsActive old.iprot σ'.scs) = b at hx
      cases f <;> rcases p with _|(_|_)|_|_|_|_ <;> cases b <;>
        first | contradiction | exact hnd (Option.some.inj hx.symm)
    | child ch =>
      cases ch with
      | strict d =>
        have hh := hr
        unfold relDec at hh
        split at hh
        case isFalse => contradiction
        rename_i hpc
        split at hh
        · cases hh
        have hcont := lookup_implies_contains hlo
        have hsp : StrictParentChildIn tgLu tgAcc tr := by
          rcases hpc with he | hsp
          · subst tgLu
            rw [rel_dec_refl] at hr
            cases hr
          exact hsp
        obtain ⟨tsw, h1, h2⟩ := immediate_sandwich _ _ _ hwtr (hwtr _ hcont) hsp
        have he := contains_child (.inr (Immediate_is_StrictParentChild _ _ _ h1)) hcont
        obtain ⟨isw, hsw⟩ := unique_implies_lookup (hwtr _ he)
        obtain ⟨_, ⟨tr₁, ht₁, _⟩, _, _, hperm'⟩ :=
          apply_trees_access_lookup_general false _ _ _ _ _ _ _ _ _ _ _ ha hw.treeUnq hin ⟨tr, htr, hsw⟩
        have heq := Option.some.inj (ht₁.symm.trans htr')
        subst tr₁
        specialize hothers _ _ hsw
        rw [treesRelDec, htr] at hperm'
        dsimp only [maybeNonChildrenOnly, Bool.false_eq_true, ite_false] at hperm'
        rw [relDec, ite_eq_left h2] at hperm'
        have hp' : ParentChildIn tgLu tsw tr := .inr (Immediate_is_StrictParentChild _ _ _ h1)
        have hn := immediate_parent_not_child _ _ _ (hwtr _ hcont) (hwtr _ he) h1
        rw [relDec, ite_eq_left hp', ite_eq_right hn, ite_eq_left h1] at hothers
        change (itemLookup isw l.2).perm = .disabled at hothers
        obtain ⟨hx, _, _⟩ := loc_access_parts hperm'
        rw [hothers] at hx
        cases hx
      | this => exact hne (rel_this_antisym hc hlo.1 hr)
  | local_ =>
    obtain ⟨⟨_, tr₀, _, ht₀, _, _, _, hothers⟩, _⟩ := hlc trivial
    have he₀ := Option.some.inj (ht₀.symm.trans htr)
    subst tr₀
    rw [TreesContain, TreesAtBlock, htr] at hc
    have hwtr := hw.treeUnq.1 _ _ htr
    have hu := wf_tree_tree_unique hwtr tgAcc hc
    obtain ⟨itacc, hd⟩ := unique_lookup _ _ hu
    have hlu : TreeLookup tr tgAcc itacc := ⟨hc, hd⟩
    exact hne (hothers _ _ hlu).symm

@[rocq_alias simuliris.tree_borrows.loc_controlled_laws.pointer_kind_to_tag_unprotected]
def pointerKindToTagUnprotected (pk : PointerKind) (im : InteriorMut) : Option TagKind :=
  match im with
  | .interiorMut => none
  | .tyFrz => match pk with
    | .shrRef => some .pub
    | .box | .mutRef => some (.unq .res)

@[rocq_alias simuliris.tree_borrows.loc_controlled_laws.pointer_kind_to_tag_protected]
def pointerKindToTagProtected (pk : PointerKind) (im : InteriorMut) : Option TagKind :=
  match pk with
  | .box | .mutRef => some (.unq .res)
  | .shrRef => match im with
    | .interiorMut => none
    | .tyFrz => some .pub

@[rocq_alias simuliris.tree_borrows.loc_controlled_laws.pointer_kind_to_tag_maybe_protected]
def pointerKindToTagMaybeProtected (pk : PointerKind) (im : InteriorMut) (rk : RetagKind) :
    Option TagKind :=
  match rk with
  | .default => pointerKindToTagUnprotected pk im
  | .fnEntry => pointerKindToTagProtected pk im

@[rocq_alias simuliris.tree_borrows.loc_controlled_laws.pointer_kind_to_tag_maybe_protected_spec]
theorem pointer_kind_to_tag_maybe_protected_spec (pk : PointerKind) (im : InteriorMut)
    (rk : RetagKind) (tk : TagKind) (h : pointerKindToTagMaybeProtected pk im rk = some tk) :
    (pk = .shrRef ∧ im = .tyFrz ∧ tk = .pub) ∨
    ((pk = .box ∨ pk = .mutRef) ∧ tk = .unq .res ∧ retagPerm pk im rk = some (.reserved .activable)) := by
  cases pk <;> cases im <;> cases rk <;> cases h <;> simp [retagPerm]

@[rocq_alias simuliris.tree_borrows.loc_controlled_laws.if_both_sides_same]
theorem if_both_sides_same {T : Sort _} (b : Bool) (t : T) : (if b then t else t) = t := by
  cases b <;> rfl

-- Permission cases shared by both reborrow results.
private theorem read_foreign_not_active {fr : ForeignRelPos} {p q : Permission} {b : Bool}
    (hx : applyAccessPermInner .read (.foreign fr) b p = some q) : q ≠ .active := by
  intro he
  subst q
  rcases p with _|(_|_)|_|_|_|_ <;> cases b <;> cases hx

private theorem read_child_not_disabled {ch : ChildRelPos} {p q : Permission} {b : Bool}
    (hx : applyAccessPermInner .read (.child ch) b p = some q) : q ≠ .disabled := by
  intro he
  subst q
  cases p <;> cases hx

@[rocq_alias simuliris.tree_borrows.loc_controlled_laws.loc_controlled_read_after_reborrow_creates]
theorem loc_controlled_read_after_reborrow_creates (cids : CallIdSet) (l : Loc) (sc : Scalar)
    (cld par : Tag) (tk : TagKind) (σ σ' : State) (pk : PointerKind) (im : InteriorMut)
    (rk : RetagKind) (trs₁ : Trees) (cc : CallId) (blk : Block) (off1 : Int) (sz : Nat)
    (hcreate : applyWithinTrees (createChild cids par cld pk im rk cc) blk σ.strs = some trs₁)
    (ha : applyWithinTrees (memoryAccess .read cids cld (off1, sz)) blk trs₁ = some σ'.strs)
    (_hw : StateWf σ) (hw₁ : WfTrees trs₁) (hb : l.1 = blk) (hc : TreesContain par σ.strs blk)
    (hn : ¬ TreesContain cld σ.strs blk) (hh : σ'.shp[l]? = some sc)
    (hin : off1 ≤ l.2 ∧ l.2 < off1 + sz) (_hs : cc ∈ σ'.scs)
    (htk : pointerKindToTagMaybeProtected pk im rk = some tk) :
    LocControlled l cld tk sc σ' := by
  intro _
  refine ⟨?_, hh⟩
  subst blk
  unfold applyWithinTrees at hcreate
  obtain ⟨tr, htr, hcreate⟩ := Option.bind_eq_some_iff.mp hcreate
  obtain ⟨tr₁, hnew, hcreate⟩ := Option.bind_eq_some_iff.mp hcreate
  have ht₁ : trs₁[l.1]? = some tr₁ := by
    rw [← Option.some.inj hcreate, Std.ExtTreeMap.getElem?_insert_self]
  rw [TreesContain, TreesAtBlock, htr] at hc hn
  obtain ⟨it, hit, hlu⟩ := create_child_determined _ _ _ _ _ _ _ hc hn _ _ hnew
  obtain ⟨it', ⟨tr', htr', hlu'⟩, _, hp, hself⟩ :=
    apply_trees_access_lookup_general false _ _ _ _ _ _ _ _ _ _ _ ha hw₁ hin ⟨tr₁, ht₁, hlu⟩
  unfold createNewItem at hit
  obtain ⟨pp, hpp, hit⟩ := Option.bind_eq_some_iff.mp hit
  cases hit
  rw [trees_rel_dec_refl, ← hp] at hself
  dsimp only [itemLookup, maybeNonChildrenOnly, Bool.false_eq_true, ite_false,
    Std.ExtTreeMap.getElem?_empty, Option.getD_none] at hself
  have hnd : pp ≠ .disabled := by
    intro he
    subst pp
    cases hself
  have heq : itemLookup it' l.2 = ⟨.init, pp⟩ := by
    apply Option.some.inj
    unfold itemLookup
    rw [← hself]
    change applyAccessPerm .read (.child .this)
      (decide (ProtectorIsActive (retagKindToProt cc rk (pointerKindToStrength pk)) cids))
      ⟨.lazy, pp⟩ = some ⟨.init, pp⟩
    cases pp <;> first | contradiction | (simp only [applyAccessPerm, applyAccessPermInner,
      requiresInit, mostInit, Option.bind_some, if_both_sides_same])
  rcases pointer_kind_to_tag_maybe_protected_spec _ _ _ _ htk with
    ⟨rfl, rfl, rfl⟩ | ⟨_, rfl, hrp⟩
  · refine ⟨it', tr', hlu', htr', ?_⟩
    cases hpp
    unfold BorStateOwnOn
    rw [heq]
    refine ⟨rfl, rfl, ?_⟩
    intro other t hl
    obtain ⟨other₀, hlo, _, _, hperm⟩ :=
      apply_trees_access_lookup_general_rev _ _ _ _ _ _ _ _ _ _ _ false ha hw₁ hin ⟨tr', htr', hl⟩
    rw [treesRelDec, ht₁] at hperm
    dsimp only [maybeNonChildrenOnly, Bool.false_eq_true, ite_false] at hperm
    have hr : memoryAccess .read cids cld (off1, sz) tr₁ = some tr' := by
      rw [applyWithinTrees, ht₁, Option.bind_some] at ha
      obtain ⟨y, hy, ha⟩ := Option.bind_eq_some_iff.mp ha
      rw [← Option.some.inj ha, Std.ExtTreeMap.getElem?_insert_self] at htr'
      cases htr'
      exact hy
    rw [memory_access_same_rel_dec false hr, rel_dec_flip2] at hperm
    obtain ⟨hx, _, _⟩ := loc_access_parts hperm
    rcases he : relDec tr' t cld with (d|_)|(d|_)
    all_goals rw [he] at hx
    · exact read_child_not_disabled hx
    · exact read_foreign_not_active hx
    · exact read_foreign_not_active hx
    · trivial
  · refine ⟨it', tr', hlu', htr', ?_⟩
    rw [hrp] at hpp
    cases hpp
    dsimp only [BorStateOwnOn, BorStatePostUnq]
    rw [heq]
    refine ⟨rfl, fun _ => rfl, ?_⟩
    intro other t hl
    obtain ⟨other₀, hlo, _, _, hperm⟩ :=
      apply_trees_access_lookup_general_rev _ _ _ _ _ _ _ _ _ _ _ false ha hw₁ hin ⟨tr', htr', hl⟩
    rw [treesRelDec, ht₁] at hperm
    dsimp only [maybeNonChildrenOnly, Bool.false_eq_true, ite_false] at hperm
    have hr : memoryAccess .read cids cld (off1, sz) tr₁ = some tr' := by
      rw [applyWithinTrees, ht₁, Option.bind_some] at ha
      obtain ⟨y, hy, ha⟩ := Option.bind_eq_some_iff.mp ha
      rw [← Option.some.inj ha, Std.ExtTreeMap.getElem?_insert_self] at htr'
      cases htr'
      exact hy
    rw [← memory_access_same_rel_dec false hr]
    rw [rel_dec_flip2] at hperm
    obtain ⟨hx, _, _⟩ := loc_access_parts hperm
    cases he : relDec tr₁ t cld with
    | child ch =>
      unfold relDec at he
      split at he
      case isFalse => contradiction
      rename_i hpc
      split at he
      · cases he
        trivial
      rename_i hnpc
      obtain ⟨tr₂, ht₂, hl₂⟩ := hlo
      have he₂ := Option.some.inj (ht₂.symm.trans ht₁)
      subst tr₂
      have hne : cld ≠ t := fun h => hnpc (.inl h.symm)
      have ht := insertion_minimal_tags hne hl₂.1 hnew
      exact (insertion_order_nonparent _ _ _ ht hn _ _ _ _ _ _ _ hc hnew hpc).elim
    | foreign f =>
      rw [he] at hx
      cases f
      · exact read_child_not_disabled hx
      · have hna := read_foreign_not_active hx
        right
        cases hq : (itemLookup other l.2).perm <;>
          first | exact (hna hq).elim | trivial | exact .inl rfl

@[rocq_alias simuliris.tree_borrows.loc_controlled_laws.create_child_tree_lookup]
theorem create_child_tree_lookup (C : CallIdSet) (par cld : Tag) (pk : PointerKind)
    (im : InteriorMut) (rk : RetagKind) (cc : CallId) (tr tr' : Tree Item) (tg : Tag) (it : Item)
    (hne : tg ≠ cld)
    (h : createChild C par cld pk im rk cc tr = some tr') :
    TreeLookup tr tg it ↔ TreeLookup tr' tg it := by
  unfold createChild at h
  obtain ⟨it', hit, h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  have ht := new_item_has_tag _ _ _ _ _ _ hit
  have hn : ¬ IsTag tg it' := fun he => hne (he.symm.trans ht)
  have he := insert_true_preserves_every tr it' (IsTag par) (fun i => IsTag tg i → i = it)
    (fun h => (hn h).elim)
  constructor
  · rintro ⟨hc, hd⟩
    exact ⟨insert_preserves_exists _ _ _ _ hc, he.mp hd⟩
  · rintro ⟨hc, hd⟩
    exact ⟨insert_false_infer_exists _ _ _ _ hn hc, he.mpr hd⟩

@[rocq_alias simuliris.tree_borrows.loc_controlled_laws.create_child_tree_lookup_new]
theorem create_child_tree_lookup_new (C : CallIdSet) (par cld : Tag) (pk : PointerKind)
    (im : InteriorMut) (rk : RetagKind) (cc : CallId) (tr tr' : Tree Item) (it : Item)
    (hc : TreeContains par tr) (hn : ¬ TreeContains cld tr)
    (h : createChild C par cld pk im rk cc tr = some tr') (hl : TreeLookup tr' cld it) :
    some it = createNewItem cld pk im rk cc := by
  unfold createChild at h
  obtain ⟨it', hit, h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  rw [hit]
  apply congrArg some
  apply RandomLemmas.tree_lookup_unique _ _ _ _ hl
  have ht := new_item_has_tag _ _ _ _ _ _ hit
  exact ⟨insert_true_produces_exists _ _ _ _ ht hc, inserted_determined _ _ _ _ ht hn⟩

@[rocq_alias simuliris.tree_borrows.loc_controlled_laws.create_child_tree_lookup_general]
theorem create_child_tree_lookup_general (C : CallIdSet) (par cld : Tag) (pk : PointerKind)
    (im : InteriorMut) (rk : RetagKind) (cc : CallId) (tr tr' : Tree Item) (tg : Tag) (it : Item)
    (hc : TreeContains par tr) (hn : ¬ TreeContains cld tr)
    (h : createChild C par cld pk im rk cc tr = some tr') (hl : TreeLookup tr' tg it) :
    tg ≠ cld ∧ TreeLookup tr tg it ∨ tg = cld ∧ some it = createNewItem cld pk im rk cc := by
  by_cases he : tg = cld
  · subst tg
    exact .inr ⟨rfl, create_child_tree_lookup_new _ _ _ _ _ _ _ _ _ _ hc hn h hl⟩
  · exact .inl ⟨he, (create_child_tree_lookup _ _ _ _ _ _ _ _ _ _ _ he h).mpr hl⟩

@[rocq_alias simuliris.tree_borrows.loc_controlled_laws.create_child_rel_dec]
theorem create_child_rel_dec (tg1 tg2 : Tag) (C : CallIdSet) (par cld : Tag) (pk : PointerKind)
    (im : InteriorMut) (rk : RetagKind) (cc : CallId) (tr tr' : Tree Item)
    (hn1 : tg1 ≠ cld) (hn2 : tg2 ≠ cld)
    (h : createChild C par cld pk im rk cc tr = some tr') :
    relDec tr tg1 tg2 = relDec tr' tg1 tg2 := by
  unfold createChild at h
  obtain ⟨it, hit, h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  have ht : it.itag = cld := new_item_has_tag _ _ _ _ _ _ hit
  subst cld
  unfold relDec
  have h₁ := insert_eqv_rel _ _ it tr (IsTag par) hn2.symm hn1.symm
  have h₂ := insert_eqv_rel _ _ it tr (IsTag par) hn1.symm hn2.symm
  by_cases h : ParentChildIn tg2 tg1 tr
  · rw [ite_eq_left h, ite_eq_left (h₁.mp h)]
    by_cases k : ParentChildIn tg1 tg2 tr
    · rw [ite_eq_left k, ite_eq_left (h₂.mp k)]
    rw [ite_eq_right k, ite_eq_right (mt h₂.mpr k)]
    have hi := insert_eqv_imm_rel _ _ it tr (IsTag par) hn2.symm hn1.symm
    by_cases h' : ImmediateParentChildIn tg2 tg1 tr
    · rw [ite_eq_left h', ite_eq_left (hi.mp h')]
    · rw [ite_eq_right h', ite_eq_right (mt hi.mpr h')]
  · rw [ite_eq_right h, ite_eq_right (mt h₁.mpr h)]
    by_cases k : ParentChildIn tg1 tg2 tr
    · rw [ite_eq_left k, ite_eq_left (h₂.mp k)]
      have hi := insert_eqv_imm_rel _ _ it tr (IsTag par) hn1.symm hn2.symm
      by_cases h' : ImmediateParentChildIn tg1 tg2 tr
      · rw [ite_eq_left h', ite_eq_left (hi.mp h')]
      · rw [ite_eq_right h', ite_eq_right (mt hi.mpr h')]
    · rw [ite_eq_right k, ite_eq_right (mt h₂.mpr k)]

@[rocq_alias simuliris.tree_borrows.loc_controlled_laws.create_child_rel_dec_new]
theorem create_child_rel_dec_new (tg1 tg2 : Tag) (C : CallIdSet) (par cld : Tag) (pk : PointerKind)
    (im : InteriorMut) (rk : RetagKind) (cc : CallId) (tr tr' : Tree Item) (rr : RelPos)
    (_hw : WfTree tr) (hw' : WfTree tr') (hc : TreeContains par tr) (hn : ¬ TreeContains cld tr)
    (hc2 : TreeContains tg2 tr')
    (h : createChild C par cld pk im rk cc tr = some tr') (hr : relDec tr' tg1 tg2 = rr) (hne2 : tg2 ≠ cld) :
    (tg1 ≠ cld ∧ relDec tr tg1 tg2 = rr) ∨
    (tg1 = cld ∧ tg2 = par ∧ rr = .child (.strict .immediate)) ∨
    (tg1 = cld ∧ tg2 ≠ par ∧ rr = .child (.strict .furtherAway) ∧
      ∃ i, relDec tr par tg2 = .child (.strict i)) ∨
    (tg1 = cld ∧ tg2 ≠ par ∧ rr = .foreign .cousin ∧ ∃ f, relDec tr par tg2 = .foreign f) := by
  have hcc := h
  unfold createChild at h
  obtain ⟨it, hit, h⟩ := Option.bind_eq_some_iff.mp h
  have ht : it.itag = cld := new_item_has_tag _ _ _ _ _ _ hit
  have hnepc : par ≠ cld := fun he => hn (he ▸ hc)
  by_cases he : tg1 = cld
  case neg =>
    exact .inl ⟨he, (create_child_rel_dec _ _ _ _ _ _ _ _ _ _ _ he hne2 hcc).trans hr⟩
  subst tg1
  cases h
  subst cld
  subst rr
  right
  have hpar : TreeContains par (insertChildAt tr it (IsTag par)) := insert_preserves_exists _ _ _ _ hc
  by_cases he2 : tg2 = par
  · subst tg2
    refine .inl ⟨rfl, rfl, ?_⟩
    have h1 := insert_produces_ParentChild par it.itag it tr rfl hnepc.symm
    have h2 : ¬ ParentChildIn it.itag par (insertChildAt tr it (IsTag par)) := by
      rintro (h|h)
      · exact hnepc h.symm
      exact strict_parent_self_impossible hpar (ParentChild_StrictParentChild h1 h)
    rw [relDec, ite_eq_left h1, ite_eq_right h2,
      ite_eq_left (insert_produces_ImmediateParentChild _ _ _ hnepc.symm)]
  right
  have h3 := insert_produces_StrictParentChild par it tr hnepc.symm
  have hrel := insert_eqv_strict_rel tg2 par it tr (IsTag par) hne2.symm hnepc.symm
  by_cases hpc : ParentChildIn tg2 it.itag (insertChildAt tr it (IsTag par))
  · have hsp := hpc.resolve_left hne2
    have hcld : TreeContains it.itag (insertChildAt tr it (IsTag par)) :=
      insert_true_produces_exists _ _ _ _ rfl hc
    have hnpc : ¬ ParentChildIn it.itag tg2 (insertChildAt tr it (IsTag par)) := by
      rintro (h|h)
      · exact hne2 h.symm
      exact strict_parent_self_impossible hcld (StrictParentChild_transitive _ _ _ _ h hsp)
    have hpm := insert_produces_minimal_ParentChild _ _ _ _ hne2.symm hnepc.symm he2 hn hsp
    have hnim := immediate_not_transitive_strong_2 _ _ _ _ hw' (hw' _ hc2) (hw' _ hpar)
      (hw' _ hcld) (hrel.mp hpm) h3
    refine .inl ⟨rfl, he2, ?_, ?_⟩
    · rw [relDec, ite_eq_left hpc, ite_eq_right hnpc, ite_eq_right hnim]
    · have hn' : ¬ ParentChildIn par tg2 tr := by
        rintro (h|h)
        · exact he2 h.symm
        exact strict_parent_self_impossible hc (StrictParentChild_transitive _ _ _ _ h hpm)
      rw [relDec, ite_eq_left (show ParentChildIn tg2 par tr from .inr hpm), ite_eq_right hn']
      exact ⟨_, rfl⟩
  · refine .inr ⟨rfl, he2, ?_, ?_⟩
    · have hnpc : ¬ ParentChildIn it.itag tg2 (insertChildAt tr it (IsTag par)) := by
        rintro (h|h)
        · exact hne2 h.symm
        exact inserted_not_strict_parent par it tr hc hn _ h
      rw [relDec, ite_eq_right hpc, ite_eq_right hnpc]
    · have hnpc : ¬ ParentChildIn tg2 par tr := by
        rintro (h|h)
        · exact he2 h
        exact hpc (.inr (StrictParentChild_transitive _ _ _ _ (hrel.mp h) h3))
      rw [relDec, ite_eq_right hnpc]
      exact ⟨_, rfl⟩

@[rocq_alias simuliris.tree_borrows.loc_controlled_laws.loc_controlled_create_child_preserved]
theorem loc_controlled_create_child_preserved (l : Loc) (sc : Scalar) (σ σ' : State)
    (blk : Block) (C : CallIdSet) (par cld : Tag) (pk : PointerKind) (im : InteriorMut)
    (rk : RetagKind) (cc : CallId) (tg : Tag) (tk : TagKind)
    (ha : applyWithinTrees (createChild C par cld pk im rk cc) blk σ.strs = some σ'.strs)
    (hh : σ.shp = σ'.shp) (hs : σ.scs = σ'.scs) (hw : StateWf σ) (hw' : StateWf σ')
    (hb : l.1 = blk)
    (hc : TreesContain par σ.strs blk) (hn : ¬ TreesContain cld σ.strs blk)
    (hne : tg ≠ cld) (hpar : par = tg → tk = .pub)
    (hlc : LocControlled l tg tk sc σ) : LocControlled l tg tk sc σ' := by
  subst blk
  have ha' := ha
  unfold applyWithinTrees at ha'
  obtain ⟨tr, htr, ha'⟩ := Option.bind_eq_some_iff.mp ha'
  obtain ⟨tr', hac, ha'⟩ := Option.bind_eq_some_iff.mp ha'
  have htr' : σ'.strs[l.1]? = some tr' := by
    rw [← Option.some.inj ha', Std.ExtTreeMap.getElem?_insert_self]
  rw [TreesContain, TreesAtBlock, htr] at hc hn
  intro hpre
  cases tk with
  | pub =>
    obtain ⟨it, ⟨tr₁, ht₁, hit⟩, hperm⟩ := hpre
    have he := Option.some.inj (ht₁.symm.trans htr')
    subst tr₁
    have hitold := (create_child_tree_lookup _ _ _ _ _ _ _ _ _ _ _ hne hac).mpr hit
    obtain ⟨⟨it₀, tr₀, hlo, ht₀, hi, hp, hothers⟩, hsc⟩ :=
      hlc ⟨it, ⟨tr, htr, hitold⟩, hperm⟩
    have ht := Option.some.inj (ht₀.symm.trans htr)
    subst tr₀
    have heit := RandomLemmas.tree_lookup_unique _ _ _ _ hlo hitold
    subst it₀
    refine ⟨⟨it, tr', hit, htr', hi, hp, ?_⟩, hh ▸ hsc⟩
    intro other t hl
    generalize hr : relDec tr' t tg = rr
    rcases create_child_rel_dec_new _ _ _ _ _ _ _ _ _ _ _ _ (hw.treeUnq.1 _ _ htr)
        (hw'.treeUnq.1 _ _ htr') hc hn (lookup_implies_contains hit) hac hr hne with
      ⟨hne', hrr⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, _, rfl, _⟩ | ⟨rfl, _, rfl, _⟩
    · rw [← hrr]
      exact hothers _ _ ((create_child_tree_lookup _ _ _ _ _ _ _ _ _ _ _ hne' hac).mpr hl)
    all_goals
      have hx := (create_child_tree_lookup_new _ _ _ _ _ _ _ _ _ _ hc hn hac hl).symm
      unfold createNewItem at hx
      obtain ⟨pp, hpp, hx⟩ := Option.bind_eq_some_iff.mp hx
      cases hx
      change (itemLookup _ l.2).perm ≠ .active
      change pp ≠ .active
      intro heq
      subst pp
      cases pk <;> cases im <;> cases rk <;> cases hpp
  | unq tkk =>
    obtain ⟨it, ⟨tr₁, ht₁, hit⟩, hperm⟩ := hpre
    have he := Option.some.inj (ht₁.symm.trans htr')
    subst tr₁
    have hitold := (create_child_tree_lookup _ _ _ _ _ _ _ _ _ _ _ hne hac).mpr hit
    obtain ⟨⟨it₀, tr₀, hlo, ht₀, hi, hp, hothers⟩, hsc⟩ :=
      hlc ⟨it, ⟨tr, htr, hitold⟩, hperm⟩
    have ht := Option.some.inj (ht₀.symm.trans htr)
    subst tr₀
    have heit := RandomLemmas.tree_lookup_unique _ _ _ _ hlo hitold
    subst it₀
    refine ⟨⟨it, tr', hit, htr', hi, ?_, ?_⟩, hh ▸ hsc⟩
    · rw [← hs]
      exact hp
    intro other t hl
    generalize hr : relDec tr' t tg = rr
    rcases create_child_rel_dec_new _ _ _ _ _ _ _ _ _ _ _ _ (hw.treeUnq.1 _ _ htr)
        (hw'.treeUnq.1 _ _ htr') hc hn (lookup_implies_contains hit) hac hr hne with
      ⟨hne', hrr⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, _, rfl, _⟩ | ⟨rfl, _, rfl, _⟩
    · rw [← hrr, ← hs]
      exact hothers _ _ ((create_child_tree_lookup _ _ _ _ _ _ _ _ _ _ _ hne' hac).mpr hl)
    · cases hpar rfl
    · trivial
    · left
      have hx := (create_child_tree_lookup_new _ _ _ _ _ _ _ _ _ _ hc hn hac hl).symm
      unfold createNewItem at hx
      obtain ⟨pp, hpp, hx⟩ := Option.bind_eq_some_iff.mp hx
      cases hx
      rfl
  | local_ =>
    obtain ⟨⟨_, tr₀, _, ht₀, _, _, _, hothers⟩, _⟩ := hlc trivial
    have ht := Option.some.inj (ht₀.symm.trans htr)
    subst tr₀
    obtain ⟨it, hit⟩ := unique_implies_lookup (hw.treeUnq.1 _ _ htr _ hc)
    cases hpar (hothers it par hit).symm

@[rocq_alias simuliris.tree_borrows.loc_controlled_laws.loc_controlled_create_child_preserved_outside]
theorem loc_controlled_create_child_preserved_outside (l : Loc) (sc : Scalar) (σ σ' : State)
    (blk : Block) (C : CallIdSet) (par cld : Tag) (pk : PointerKind) (im : InteriorMut)
    (rk : RetagKind) (cc : CallId) (tg : Tag) (tk : TagKind)
    (ha : applyWithinTrees (createChild C par cld pk im rk cc) blk σ.strs = some σ'.strs)
    (hh : σ.shp = σ'.shp) (hs : σ.scs = σ'.scs) (_hw : StateWf σ) (_hw' : StateWf σ')
    (hb : l.1 ≠ blk)
    (hlc : LocControlled l tg tk sc σ) : LocControlled l tg tk sc σ' := by
  unfold applyWithinTrees at ha
  obtain ⟨x, hx, ha⟩ := Option.bind_eq_some_iff.mp ha
  obtain ⟨y, hy, ha⟩ := Option.bind_eq_some_iff.mp ha
  intro hpre
  cases tk with
  | pub =>
    obtain ⟨it, ⟨tr, htr, hit⟩, hperm⟩ := hpre
    rw [← Option.some.inj ha, lookup_insert_ne hb] at htr
    obtain ⟨⟨it', tr', hit', htr', hi, hown⟩, hsc⟩ := hlc ⟨it, ⟨tr, htr, hit⟩, hperm⟩
    have ht := Option.some.inj (htr.symm.trans htr')
    subst tr'
    have he := RandomLemmas.tree_lookup_unique _ _ _ _ hit hit'
    subst it'
    refine ⟨⟨it, tr, hit, ?_, hi, ?_⟩, hh ▸ hsc⟩
    · rw [← Option.some.inj ha, lookup_insert_ne hb, htr]
    · exact hown
  | unq tkk =>
    obtain ⟨it, ⟨tr, htr, hit⟩, hperm⟩ := hpre
    rw [← Option.some.inj ha, lookup_insert_ne hb] at htr
    obtain ⟨⟨it', tr', hit', htr', hi, hown⟩, hsc⟩ := hlc ⟨it, ⟨tr, htr, hit⟩, hperm⟩
    have ht := Option.some.inj (htr.symm.trans htr')
    subst tr'
    have he := RandomLemmas.tree_lookup_unique _ _ _ _ hit hit'
    subst it'
    refine ⟨⟨it, tr, hit, ?_, hi, ?_⟩, hh ▸ hsc⟩
    · rw [← Option.some.inj ha, lookup_insert_ne hb, htr]
    · change BorStatePostUnq l tg σ' it tr tkk
      unfold BorStatePostUnq
      rw [← hs]
      exact hown
  | local_ =>
    obtain ⟨⟨it, tr, hit, htr, hi, hown⟩, hsc⟩ := hlc trivial
    refine ⟨⟨it, tr, hit, ?_, hi, hown⟩, hh ▸ hsc⟩
    rw [← Option.some.inj ha, lookup_insert_ne hb, htr]

@[rocq_alias simuliris.tree_borrows.loc_controlled_laws.loc_controlled_create_child_preserved_everywhere]
theorem loc_controlled_create_child_preserved_everywhere (l : Loc) (sc : Scalar) (σ σ' : State)
    (blk : Block) (C : CallIdSet) (par cld : Tag) (pk : PointerKind) (im : InteriorMut)
    (rk : RetagKind) (cc : CallId) (tg : Tag) (tk : TagKind)
    (ha : applyWithinTrees (createChild C par cld pk im rk cc) blk σ.strs = some σ'.strs)
    (hh : σ.shp = σ'.shp) (hs : σ.scs = σ'.scs) (hw : StateWf σ) (hw' : StateWf σ')
    (hc : TreesContain par σ.strs blk) (hn : ¬ TreesContain cld σ.strs blk)
    (hne : tg ≠ cld) (hpar : par = tg → tk = .pub)
    (hlc : LocControlled l tg tk sc σ) : LocControlled l tg tk sc σ' := by
  by_cases hb : l.1 = blk
  · exact loc_controlled_create_child_preserved _ _ _ _ _ _ _ _ _ _ _ _ _ _
      ha hh hs hw hw' hb hc hn hne hpar hlc
  · exact loc_controlled_create_child_preserved_outside _ _ _ _ _ _ _ _ _ _ _ _ _ _
      ha hh hs hw hw' hb hlc

private theorem lookup_lazy_perm_wf {σ : State} {blk : Block} {tr : Tree Item} {tg : Tag} {it : Item}
    (l : Int) (hw : StateWf σ) (htr : σ.strs[blk]? = some tr) (hit : TreeLookup tr tg it) :
    LazyPermWf (itemLookup it l) := by
  have hc := hw.treeCompat _ _ htr
  unfold TreeItemsCompatNexts at hc
  rw [every_node_iff_every_lookup (wf_tree_tree_item_determined (hw.treeUnq.1 _ _ htr))] at hc
  exact item_wf_lookup _ (hc _ _ hit)

-- An active foreign node is initialized, so the protected Disabled
-- result of a read could not have passed validation.
private theorem read_nondisabled {p q : LazyPermission} {rel : RelPos} {ip : Bool}
    (hw : LazyPermWf p) (ha : applyAccessPerm .read rel ip p = some q) (hd : p.perm ≠ .disabled) :
    q.perm ≠ .disabled := by
  obtain ⟨hx, hi, hv⟩ := loc_access_parts ha
  intro he
  rw [he] at hx
  cases rel with
  | child => exact read_child_not_disabled hx rfl
  | foreign =>
    cases hp : p.perm with
    | active =>
      rw [hw hp] at hi
      rw [hp] at hx
      cases ip
      · cases hx
      · exact hv hi rfl he
    | disabled => exact hd hp
    | reserved a => rw [hp] at hx; cases a <;> cases hx
    | _ => rw [hp] at hx; cases hx

private abbrev UnqKindAt (tkk : TkActivationKind) (p : Permission) : Prop :=
  match p with
  | .active => tkk = .act
  | .reserved _ => tkk = .res
  | _ => False

private abbrev UnqCousinAt (tkk : TkActivationKind) (P : Prop) (lp : LazyPermission) :=
  lp.initialized = .lazy ∨ match lp.perm with
    | .active => False
    | .cell | .disabled | .reservedIM => True
    | _ => tkk = .res ∨ ¬P

private abbrev UnqReadPosition (tkk : TkActivationKind) (b : Bool) (rel : RelPos) : Prop :=
  match rel with
  | .foreign (.parent _) => tkk = .res ∨ b = true
  | .foreign .cousin => tkk = .res
  | .child _ => True

private theorem unq_read_self {p q : LazyPermission} {b : Bool} {rel : RelPos}
    {active : Prop} [Decidable active] {tkk : TkActivationKind}
    (hw : LazyPermWf p) (ha : maybeNonChildrenOnly b (applyAccessPerm .read) rel
      (decide active) p = some q)
    (hsame : UnqKindAt tkk p.perm) (hf : q.perm = .frozen → active) :
    UnqKindAt tkk q.perm ∧ UnqReadPosition tkk b rel := by
  rcases maybe_non_children_only_effect_or_nop_strong b (applyAccessPerm .read) rel with he|he
  case inr =>
    obtain ⟨heq, hb, d, hr⟩ := he (decide active) p
    rw [heq] at ha
    cases ha
    subst rel
    exact ⟨hsame, .inr hb⟩
  rw [(he _ _).1] at ha
  obtain ⟨hx, hi, hv⟩ := loc_access_parts ha
  have hhi : p.perm = .active → q.initialized = .init := by
    intro hp
    rw [hi, hw hp]
    rfl
  cases rel with
  | child ch =>
    refine ⟨?_, trivial⟩
    cases hp : p.perm <;> rw [hp] at hsame hx <;>
      first | contradiction | rw [← Option.some.inj hx]; exact hsame
  | foreign f =>
    cases hp : p.perm with
    | active =>
      rw [hp] at hx
      cases hb : decide active with
      | false =>
        rw [hb] at hx
        exact (of_decide_eq_false hb (hf (Option.some.inj hx.symm))).elim
      | true =>
        rw [hb] at hx
        exact (hv (hhi hp) hb (Option.some.inj hx.symm)).elim
    | reserved a =>
      rw [hp] at hsame hx
      change tkk = .res at hsame
      cases a <;> cases f <;> rw [← Option.some.inj hx] <;>
        first | exact ⟨hsame, .inl hsame⟩ | exact ⟨hsame, hsame⟩
    | _ => rw [hp] at hsame; contradiction

private theorem unq_cousin_mono {tkk : TkActivationKind} {P Q : Prop} {p : LazyPermission}
    (h : UnqCousinAt tkk P p) (hqp : Q → P) : UnqCousinAt tkk Q p := by
  rcases h with h|h
  · exact .inl h
  right
  cases hp : p.perm <;> rw [hp] at h <;>
    first | exact h | exact Or.imp_right (mt hqp) h

private theorem unq_cousin_foreign_read {tkk : TkActivationKind} {P Q : Prop}
    {p q : LazyPermission} {f : ForeignRelPos} {ip : Bool}
    (ha : applyAccessPerm .read (.foreign f) ip p = some q)
    (h : UnqCousinAt tkk P p) (hqp : Q → P) : UnqCousinAt tkk Q q := by
  obtain ⟨hx, hi, _⟩ := loc_access_parts ha
  rcases h with h|h
  · left
    rw [hi, h]
    rfl
  right
  rcases hp : p.perm with _|(_|_)|_|_|_|_
  all_goals rw [hp] at h hx
  all_goals first | contradiction | rw [← Option.some.inj hx]; first | exact h | exact Or.imp_right (mt hqp) h

@[rocq_alias simuliris.tree_borrows.loc_controlled_laws.loc_controlled_read_preserved]
theorem loc_controlled_read_preserved (l : Loc) (sc : Scalar) (σ σ' : State)
    (blk : Block) (off1 : Int) (sz : Nat) (tgAcc tgLu : Tag) (tk : TagKind) (b : Bool)
    (ha : applyWithinTrees (memoryAccessMaybeNonchildrenOnly b .read σ.scs tgAcc (off1, sz))
      blk σ.strs = some σ'.strs)
    (hh : σ.shp = σ'.shp) (hs : σ.scs = σ'.scs) (hw : StateWf σ)
    (hb : l.1 = blk) (hin : off1 ≤ l.2 ∧ l.2 < off1 + sz)
    (hc : TreesContain tgAcc σ.strs blk)
    (hlc : LocControlled l tgLu tk sc σ) : LocControlled l tgLu tk sc σ' := by
  subst blk
  have ha' := ha
  unfold applyWithinTrees at ha'
  obtain ⟨tr, htr, ha'⟩ := Option.bind_eq_some_iff.mp ha'
  obtain ⟨tr', hac, ha'⟩ := Option.bind_eq_some_iff.mp ha'
  have htr' : σ'.strs[l.1]? = some tr' := by
    rw [← Option.some.inj ha', Std.ExtTreeMap.getElem?_insert_self]
  intro hpre
  cases tk with
  | pub =>
    obtain ⟨it, hl, hnd⟩ := hpre
    obtain ⟨old, hlo, _, hp, hself⟩ :=
      apply_trees_access_lookup_general_rev _ _ _ _ _ _ _ _ _ _ _ _ ha hw.treeUnq hin hl
    have hpre₀ : (itemLookup old l.2).initialized = .init → (itemLookup old l.2).perm ≠ .disabled :=
      fun hi hd => hnd (apply_access_perm_initialized _ _ _ _ _ _ hself hi)
        (apply_access_perm_access_remains_disabled _ _ _ _ _ _ hself hd)
    obtain ⟨⟨it₀, tr₀, hl₀, ht₀, hi, hsame, hothers⟩, hsc⟩ := hlc ⟨old, hlo, hpre₀⟩
    obtain ⟨tr₁, ht₁, hitold⟩ := hlo
    have het := Option.some.inj (ht₁.symm.trans htr)
    subst tr₁
    have ht := Option.some.inj (ht₀.symm.trans htr)
    subst tr₀
    have hi₀ := RandomLemmas.tree_lookup_unique _ _ _ _ hl₀ hitold
    subst it₀
    obtain ⟨tr₂, ht₂, hit⟩ := hl
    have ht' := Option.some.inj (ht₂.symm.trans htr')
    subst tr₂
    refine ⟨⟨it, tr', hit, htr', apply_access_perm_initialized _ _ _ _ _ _ hself hi, ?_⟩, hh ▸ hsc⟩
    refine ⟨apply_access_perm_read_frozen _ _ _ _ _ hself hsame, ?_⟩
    intro other t hl'
    obtain ⟨other₀, ⟨x, hx, hlo⟩, _, _, hperm⟩ :=
      apply_trees_access_lookup_general_rev _ _ _ _ _ _ _ _ _ _ _ _ ha hw.treeUnq hin ⟨tr', htr', hl'⟩
    have he := Option.some.inj (hx.symm.trans htr)
    subst x
    specialize hothers other₀ t hlo
    rw [← access_same_rel_dec hac]
    rw [treesRelDec, htr] at hperm
    rcases maybe_non_children_only_effect_or_nop b (applyAccessPerm .read) (relDec tr tgAcc t)
      with he|he <;> rw [he] at hperm
    case inr =>
      rw [← Option.some.inj hperm]
      exact hothers
    have hw₀ := lookup_lazy_perm_wf l.2 hw htr hlo
    obtain ⟨hx, _, _⟩ := loc_access_parts hperm
    have hna : (itemLookup other₀ l.2).perm ≠ .active → (itemLookup other l.2).perm ≠ .active := by
      intro hn
      cases hr : relDec tr tgAcc t <;> rw [hr] at hx
      · exact read_foreign_not_active hx
      · cases hp : (itemLookup other₀ l.2).perm <;> rw [hp] at hx hn <;>
          first | cases hx | rw [← Option.some.inj hx]; exact hn
    rcases hr : relDec tr t tgLu with (d|_)|(d|_)
    all_goals rw [hr] at hothers
    · exact read_nondisabled hw₀ hperm hothers
    · exact hna hothers
    · exact hna hothers
    · trivial
  | unq tkk =>
    obtain ⟨it, hl, hnd⟩ := hpre
    obtain ⟨old, hlo, _, hp, hself⟩ :=
      apply_trees_access_lookup_general_rev _ _ _ _ _ _ _ _ _ _ _ _ ha hw.treeUnq hin hl
    have hpre₀ : (itemLookup old l.2).initialized = .init → (itemLookup old l.2).perm ≠ .disabled :=
      fun hi hd => hnd (apply_access_perm_initialized _ _ _ _ _ _ hself hi)
        (apply_access_perm_access_remains_disabled _ _ _ _ _ _ hself hd)
    obtain ⟨⟨it₀, tr₀, hl₀, ht₀, hi, hsame, hothers⟩, hsc⟩ := hlc ⟨old, hlo, hpre₀⟩
    obtain ⟨tr₁, ht₁, hitold⟩ := hlo
    have het := Option.some.inj (ht₁.symm.trans htr)
    subst tr₁
    have ht := Option.some.inj (ht₀.symm.trans htr)
    subst tr₀
    have hi₀ := RandomLemmas.tree_lookup_unique _ _ _ _ hl₀ hitold
    subst it₀
    obtain ⟨tr₂, ht₂, hit⟩ := hl
    have ht' := Option.some.inj (ht₂.symm.trans htr')
    subst tr₂
    refine ⟨⟨it, tr', hit, htr', apply_access_perm_initialized _ _ _ _ _ _ hself hi, ?_⟩, hh ▸ hsc⟩
    have hP : ((itemLookup it l.2).perm = .frozen → ProtectorIsActive it.iprot σ'.scs) →
        ((itemLookup old l.2).perm = .frozen → ProtectorIsActive old.iprot σ.scs) := by
      intro hf hfrz
      rw [hp, hs]
      exact hf (apply_access_perm_read_frozen _ _ _ _ _ hself hfrz)
    have hw₀ := lookup_lazy_perm_wf l.2 hw htr hitold
    have hfpar : ((itemLookup it l.2).perm = .frozen → ProtectorIsActive it.iprot σ'.scs) →
        UnqKindAt tkk (itemLookup it l.2).perm ∧
        UnqReadPosition tkk b (treesRelDec σ.strs l.1 tgAcc tgLu) := by
      intro hf
      specialize hsame (hP hf)
      rw [← hs] at hf
      exact unq_read_self hw₀ hself hsame hf
    refine ⟨fun hf => (hfpar hf).1, ?_⟩
    intro other t hl'
    obtain ⟨other₀, ⟨x, hx, hlo⟩, _, _, hperm⟩ :=
      apply_trees_access_lookup_general_rev _ _ _ _ _ _ _ _ _ _ _ _ ha hw.treeUnq hin ⟨tr', htr', hl'⟩
    have he := Option.some.inj (hx.symm.trans htr)
    subst x
    specialize hothers other₀ t hlo
    have hwo := lookup_lazy_perm_wf l.2 hw htr hlo
    have hre : ∀ x y, relDec tr' x y = relDec tr x y := fun x y => (access_same_rel_dec hac x y).symm
    rw [hre]
    rcases maybe_non_children_only_effect_or_nop_strong b (applyAccessPerm .read)
      (treesRelDec σ.strs l.1 tgAcc t) with he|he
    case inr =>
      rw [(he _ _).1] at hperm
      rw [← Option.some.inj hperm]
      rcases hr : relDec tr t tgLu with (d|_)|ch <;> rw [hr] at hothers
      · exact hothers
      · exact unq_cousin_mono hothers hP
      · rcases ch with (_|_)|_ <;> exact hothers
    rw [(he _ _).1] at hperm
    rw [treesRelDec, htr] at hperm hfpar
    dsimp only at hperm hfpar
    rw [TreesContain, TreesAtBlock, htr] at hc
    have hwtr := hw.treeUnq.1 _ _ htr
    have hu := wf_tree_tree_unique hwtr _ (lookup_implies_contains hlo)
    have huold := wf_tree_tree_unique hwtr _ (lookup_implies_contains hitold)
    have _htrans := rel_dec_concat_foreign _ tgAcc t tgLu hwtr (hwtr _ hc) hu huold
    rcases hr : relDec tr t tgLu with (d|_)|((_|_)|_)
    all_goals rw [hr] at hothers
    · exact read_nondisabled hwo hperm hothers
    · cases hra : relDec tr tgAcc t with
      | foreign f =>
        rw [hra] at hperm
        exact unq_cousin_foreign_read hperm hothers hP
      | child ch =>
        right
        have hcou := child_of_this_is_foreign_for_cousin hu huold (hwtr _ hc) hr
          (by rw [hra]; trivial)
        rw [hcou] at hfpar
        obtain ⟨hx, _, _⟩ := loc_access_parts hperm
        rw [hra] at hx
        have hres : tkk = .res ∨ ¬ ((itemLookup it l.2).perm = .frozen →
            ProtectorIsActive it.iprot σ'.scs) := by
          cases tkk
          · exact .inl rfl
          · exact .inr (fun hf => by cases (hfpar hf).2)
        cases hq : (itemLookup other₀ l.2).perm with
        | active =>
          rcases hothers with hla|ho
          · rw [hwo hq] at hla
            contradiction
          · rw [hq] at ho
            exact False.elim ho
        | disabled => rw [hq] at hx; cases hx
        | _ =>
          rw [hq] at hx
          rw [← Option.some.inj hx]
          first | exact hres | trivial
    · change (itemLookup other₀ l.2).perm = .disabled at hothers
      obtain ⟨hx, _, _⟩ := loc_access_parts hperm
      rw [hothers] at hx
      cases hr' : relDec tr tgAcc t <;> rw [hr'] at hx <;>
        first | exact Option.some.inj hx.symm | cases hx
    · trivial
    · trivial
  | local_ =>
    obtain ⟨⟨old, tr₀, hit, ht₀, hi, hsame, hnp, hothers⟩, hsc⟩ := hlc trivial
    have ht := Option.some.inj (ht₀.symm.trans htr)
    subst tr₀
    obtain ⟨it, ⟨tr₁, ht₁, hit'⟩, _, hp, hself⟩ :=
      apply_trees_access_lookup_general _ _ _ _ _ _ _ _ _ _ _ _ ha hw.treeUnq hin ⟨tr, htr, hit⟩
    have ht' := Option.some.inj (ht₁.symm.trans htr')
    subst tr₁
    have heq : tgLu = tgAcc := by
      obtain ⟨_, tr₂, ht₂, hl⟩ := trees_contain_trees_lookup_1 _ _ _ hw.treeUnq hc
      have he := Option.some.inj (ht₂.symm.trans htr)
      subst tr₂
      exact hothers _ _ hl
    subst tgAcc
    refine ⟨⟨it, tr', hit', htr', apply_access_perm_initialized _ _ _ _ _ _ hself hi,
      ?_, hp ▸ hnp, ?_⟩, hh ▸ hsc⟩
    · rw [trees_rel_dec_refl] at hself
      rcases maybe_non_children_only_effect_or_nop_strong b (applyAccessPerm .read)
        (.child .this) with he|he
      case inr =>
        obtain ⟨_, _, _, h⟩ := he false (itemLookup old l.2)
        contradiction
      rw [(he _ _).1] at hself
      obtain ⟨hx, _, _⟩ := loc_access_parts hself
      rw [hsame] at hx
      exact Option.some.inj hx.symm
    intro other t hl
    have hw' := memory_access_wf (hw.treeUnq.1 _ _ htr) hac
    have hu := wf_tree_tree_unique hw' _ hl.1
    have hu₀ : TreeUnique t tr := by
      unfold TreeUnique
      rw [tree_apply_access_same_count hac]
      exact hu
    have he₀ := unique_exists hu₀
    obtain ⟨it₀, hd⟩ := unique_lookup _ _ hu₀
    exact hothers it₀ t ⟨he₀, hd⟩

@[rocq_alias simuliris.tree_borrows.loc_controlled_laws.loc_controlled_read_preserved_everywhere]
theorem loc_controlled_read_preserved_everywhere (l : Loc) (sc : Scalar) (σ σ' : State)
    (blk : Block) (off1 : Int) (sz : Nat) (tgAcc tgLu : Tag) (tk : TagKind) (b : Bool)
    (ha : applyWithinTrees (memoryAccessMaybeNonchildrenOnly b .read σ.scs tgAcc (off1, sz))
      blk σ.strs = some σ'.strs)
    (hh : σ.shp = σ'.shp) (hs : σ.scs = σ'.scs) (hw : StateWf σ)
    (hc : TreesContain tgAcc σ.strs blk)
    (hlc : LocControlled l tgLu tk sc σ) : LocControlled l tgLu tk sc σ' := by
  by_cases hin : l.1 = blk ∧ off1 ≤ l.2 ∧ l.2 < off1 + sz
  · exact loc_controlled_read_preserved _ _ _ _ _ _ _ _ _ _ _ ha hh hs hw hin.1 hin.2 hc hlc
  · exact loc_controlled_access_outside _ _ _ _ _ _ _ _ _ _ _ _ _ ha (by rw [hh]) hs hw hin hlc

private theorem write_foreign_results {p q : LazyPermission} {f : ForeignRelPos} {ip : Bool}
    (ha : applyAccessPerm .write (.foreign f) ip p = some q) :
    q.perm = .cell ∨ q.perm = .reservedIM ∨ q.perm = .disabled := by
  obtain ⟨hx, _, _⟩ := loc_access_parts ha
  cases he : p.perm <;> rw [he] at hx <;> cases ip <;>
    first | exact .inl (Option.some.inj hx.symm)
          | exact .inr (.inl (Option.some.inj hx.symm))
          | exact .inr (.inr (Option.some.inj hx.symm))

-- Common position analysis when the writer is a parent of the
-- controlled node (the public and unique branches, lines 995–1097).
private theorem nonchildren_parent_other {tr tr' : Tree Item} {tgAcc tgLu t : Tag}
    {itacc itacc' old other₀ other : Item} {d : Immediacy} {z : Int} {ip : Bool}
    (hw : WfTree tr) (hw' : WfTree tr') (hpm : ParentsMoreActive tr')
    (hitacc : TreeLookup tr tgAcc itacc) (hitacc' : TreeLookup tr' tgAcc itacc')
    (hitold : TreeLookup tr tgLu old) (hlo : TreeLookup tr t other₀) (hl : TreeLookup tr' t other)
    (hactive : (itemLookup itacc' z).perm = .active)
    (hre : ∀ x y, relDec tr' x y = relDec tr x y)
    (hr : relDec tr tgAcc tgLu = .foreign (.parent d))
    (ha : maybeNonChildrenOnly true (applyAccessPerm .write) (relDec tr tgAcc t) ip
      (itemLookup other₀ z) = some (itemLookup other z)) :
    itemLookup other₀ z = itemLookup other z ∨
    (relDec tr t tgLu = .foreign .cousin ∧
      ((itemLookup other z).perm = .cell ∨ (itemLookup other z).perm = .reservedIM ∨
        (itemLookup other z).perm = .disabled)) ∨
    (∃ i, relDec tr t tgLu = .foreign (.parent i) ∧ (itemLookup other z).perm ≠ .disabled) := by
  rcases maybe_non_children_only_effect_or_nop_strong true (applyAccessPerm .write)
    (relDec tr tgAcc t) with he|he
  case inr =>
    rw [(he _ _).1] at ha
    exact .inl (Option.some.inj ha)
  obtain ⟨heq, hn⟩ := he ip (itemLookup other₀ z)
  rw [heq] at ha
  rcases hn with hn|hn
  · exact (hn rfl).elim
  right
  rcases hr' : relDec tr tgAcc t with (i|_)|(i|_)
  · exact (hn _ hr').elim
  · have hco := rel_dec_concat_cousin tr t tgAcc tgLu hw (hw _ hlo.1) (hw _ hitacc.1)
      (hw _ hitold.1) d (by rw [rel_dec_flip2, hr']; rfl) hr
    rw [hr'] at ha
    exact .inl ⟨hco, write_foreign_results ha⟩
  · have ht : relDec tr t tgAcc = .foreign (.parent i) := rel_dec_flip _ _ _ _ hr'
    obtain ⟨d', hd⟩ := rel_dec_concat_parent _ _ _ _ hw (hw _ hlo.1) (hw _ hitacc.1)
      (hw _ hitold.1) _ _ ht hr
    refine .inr ⟨_, hd, ?_⟩
    intro hd'
    apply parents_not_disabled_child_not_active _ _ _ _ _ _ hw' hpm hl hitacc' _ hd' hactive
    rw [← hre, relDec] at ht
    split at ht
    · contradiction
    split at ht
    · assumption
    · cases ht
  · have he' := rel_this_antisym hitacc.1 hlo.1 hr'
    subst t
    have heit := RandomLemmas.tree_lookup_unique _ _ _ _ hitacc' hl
    subst other
    exact .inr ⟨_, hr, fun hd => by rw [hactive] at hd; contradiction⟩

@[rocq_alias simuliris.tree_borrows.loc_controlled_laws.loc_controlled_write_nonchildren_only_on_active_preserved]
theorem loc_controlled_write_nonchildren_only_on_active_preserved (l : Loc) (sc : Scalar)
    (σ σ' : State) (blk : Block) (off1 : Int) (sz : Nat) (tgAcc : Tag) (itAcc : Item)
    (tgLu : Tag) (tk : TagKind)
    (ha : applyWithinTrees (memoryAccessNonchildrenOnly .write σ.scs tgAcc (off1, sz))
      blk σ.strs = some σ'.strs)
    (hh : σ.shp = σ'.shp) (hs : σ.scs = σ'.scs) (hw : StateWf σ)
    (hb : l.1 = blk) (hin : off1 ≤ l.2 ∧ l.2 < off1 + sz)
    (hc : TreesLookup σ.strs blk tgAcc itAcc) (hactive : (itemLookup itAcc l.2).perm = .active)
    (hlc : LocControlled l tgLu tk sc σ) : LocControlled l tgLu tk sc σ' := by
  subst blk
  obtain ⟨itAcc', hl', _, _, hacc⟩ :=
    apply_trees_access_lookup_general true _ _ _ _ _ _ _ _ _ _ _ ha hw.treeUnq hin hc
  rw [trees_rel_dec_refl] at hacc
  have heq : itemLookup itAcc' l.2 = ⟨.init, .active⟩ := by
    apply Option.some.inj
    rw [← hacc]
    change applyAccessPerm .write (.child .this) _ (itemLookup itAcc l.2) = some _
    simp only [applyAccessPerm, applyAccessPermInner, hactive, requiresInit, Option.bind_some]
    rw [RandomLemmas.most_init_comm]
    simp only [mostInit, Option.bind_some, if_both_sides_same]
  have ha'active : (itemLookup itAcc' l.2).perm = .active := by rw [heq]
  have ha' := ha
  unfold applyWithinTrees at ha'
  obtain ⟨tr, htr, ha'⟩ := Option.bind_eq_some_iff.mp ha'
  obtain ⟨tr', hac, ha'⟩ := Option.bind_eq_some_iff.mp ha'
  have htr' : σ'.strs[l.1]? = some tr' := by
    rw [← Option.some.inj ha', Std.ExtTreeMap.getElem?_insert_self]
  obtain ⟨tr₀, ht₀, hitacc⟩ := hc
  have he := Option.some.inj (ht₀.symm.trans htr)
  subst tr₀
  obtain ⟨tr₂, ht₂, hitacc'⟩ := hl'
  have he' := Option.some.inj (ht₂.symm.trans htr')
  subst tr₂
  have hwtr := hw.treeUnq.1 _ _ htr
  have hw' := memory_access_wf hwtr hac
  have hpm := memory_access_compat_parents_more_active hwtr hitacc.1 (hw.treeMoreActive _ _ htr) hac
  have hwacc := lookup_lazy_perm_wf l.2 hw htr hitacc
  have hia : itemLookup itAcc l.2 = ⟨.init, .active⟩ := by
    have hi := hwacc hactive
    generalize itemLookup itAcc l.2 = lp at hi hactive ⊢
    cases lp
    simp only at hi hactive
    subst_vars
    rfl
  have hre : ∀ x y, relDec tr' x y = relDec tr x y := fun x y => (access_same_rel_dec hac x y).symm
  intro hpre
  cases tk with
  | pub =>
    obtain ⟨it, hl, hnd⟩ := hpre
    obtain ⟨old, hlo, _, hp, hself⟩ :=
      apply_trees_access_lookup_general_rev _ _ _ _ _ _ _ _ _ _ _ true ha hw.treeUnq hin hl
    have hpre₀ : (itemLookup old l.2).initialized = .init → (itemLookup old l.2).perm ≠ .disabled :=
      fun hi hd => hnd (apply_access_perm_initialized _ _ _ _ _ _ hself hi)
        (apply_access_perm_access_remains_disabled _ _ _ _ _ _ hself hd)
    obtain ⟨⟨it₀, tr₀, hl₀, ht₀, hi, hsame, hothers⟩, hsc⟩ := hlc ⟨old, hlo, hpre₀⟩
    obtain ⟨tr₁, ht₁, hitold⟩ := hlo
    have het := Option.some.inj (ht₁.symm.trans htr)
    subst tr₁
    have ht := Option.some.inj (ht₀.symm.trans htr)
    subst tr₀
    have hi₀ := RandomLemmas.tree_lookup_unique _ _ _ _ hl₀ hitold
    subst it₀
    obtain ⟨tr₂, ht₂, hit⟩ := hl
    have ht' := Option.some.inj (ht₂.symm.trans htr')
    subst tr₂
    refine ⟨⟨it, tr', hit, htr', apply_access_perm_initialized _ _ _ _ _ _ hself hi, ?_⟩, hh ▸ hsc⟩
    have hoa := hothers _ _ hitacc
    rw [treesRelDec, htr] at hself
    dsimp only at hself
    rcases hr : relDec tr tgAcc tgLu with (d|_)|(d|_)
    · rw [hr] at hself
      have heq' := Option.some.inj hself
      rw [← heq']
      refine ⟨hsame, ?_⟩
      intro other t hl'
      obtain ⟨other₀, ⟨x, hx, hlo⟩, _, _, hperm⟩ :=
        apply_trees_access_lookup_general_rev _ _ _ _ _ _ _ _ _ _ _ true ha hw.treeUnq hin ⟨tr', htr', hl'⟩
      have he := Option.some.inj (hx.symm.trans htr)
      subst x
      specialize hothers other₀ t hlo
      rw [hre]
      rw [treesRelDec, htr] at hperm
      dsimp only at hperm
      rcases nonchildren_parent_other hwtr hw' hpm hitacc hitacc' hitold hlo hl' ha'active hre hr hperm
        with heq|⟨hco, hcases⟩|⟨_, hpar, hnd⟩
      · rw [← heq]
        exact hothers
      · rw [hco]
        change (itemLookup other l.2).perm ≠ .active
        rcases hcases with h|h|h <;> rw [h] <;> decide
      · rw [hpar]; exact hnd
    · rw [hr] at hoa
      exact (hoa hactive).elim
    · rw [hr] at hoa
      exact (hoa hactive).elim
    · have htag := rel_this_antisym hitacc.1 hitold.1 hr
      subst tgLu
      have hi' := RandomLemmas.tree_lookup_unique _ _ _ _ hitacc hitold
      subst old
      rw [hactive] at hsame
      contradiction
  | unq tkk =>
    obtain ⟨it, hl, hnd⟩ := hpre
    obtain ⟨old, hlo, _, hp, hself⟩ :=
      apply_trees_access_lookup_general_rev _ _ _ _ _ _ _ _ _ _ _ true ha hw.treeUnq hin hl
    have hpre₀ : (itemLookup old l.2).initialized = .init → (itemLookup old l.2).perm ≠ .disabled :=
      fun hi hd => hnd (apply_access_perm_initialized _ _ _ _ _ _ hself hi)
        (apply_access_perm_access_remains_disabled _ _ _ _ _ _ hself hd)
    obtain ⟨⟨it₀, tr₀, hl₀, ht₀, hi, hsame, hothers⟩, hsc⟩ := hlc ⟨old, hlo, hpre₀⟩
    obtain ⟨tr₁, ht₁, hitold⟩ := hlo
    have het := Option.some.inj (ht₁.symm.trans htr)
    subst tr₁
    have ht := Option.some.inj (ht₀.symm.trans htr)
    subst tr₀
    have hi₀ := RandomLemmas.tree_lookup_unique _ _ _ _ hl₀ hitold
    subst it₀
    obtain ⟨tr₂, ht₂, hit⟩ := hl
    have ht' := Option.some.inj (ht₂.symm.trans htr')
    subst tr₂
    refine ⟨⟨it, tr', hit, htr', apply_access_perm_initialized _ _ _ _ _ _ hself hi, ?_⟩, hh ▸ hsc⟩
    have hoa := hothers _ _ hitacc
    rw [treesRelDec, htr] at hself
    dsimp only at hself
    rcases hr : relDec tr tgAcc tgLu with (d|_)|(d|_)
    · rw [hr] at hself
      have heq' := Option.some.inj hself
      unfold BorStatePostUnq
      rw [← heq', ← hp, ← hs]
      refine ⟨hsame, ?_⟩
      intro other t hl'
      obtain ⟨other₀, ⟨x, hx, hlo⟩, _, _, hperm⟩ :=
        apply_trees_access_lookup_general_rev _ _ _ _ _ _ _ _ _ _ _ true ha hw.treeUnq hin ⟨tr', htr', hl'⟩
      have he := Option.some.inj (hx.symm.trans htr)
      subst x
      specialize hothers other₀ t hlo
      rw [hre]
      rw [treesRelDec, htr] at hperm
      dsimp only at hperm
      rcases nonchildren_parent_other hwtr hw' hpm hitacc hitacc' hitold hlo hl' ha'active hre hr hperm
        with heq|⟨hco, hcases⟩|⟨_, hpar, hnd⟩
      · rw [← heq]
        exact hothers
      · rw [hco]
        right
        rcases hcases with h|h|h <;> rw [h] <;> trivial
      · rw [hpar]; exact hnd
    · rw [hr, hia] at hoa
      rcases hoa with ho|ho <;> contradiction
    · unfold relDec at hr
      split at hr
      case isFalse => contradiction
      rename_i hpc
      split at hr
      · cases hr
      rename_i hnpc
      rcases hpc with heq'|hsp
      · exact (hnpc (.inl heq'.symm)).elim
      obtain ⟨tsw, hi₁, hi₂⟩ := immediate_sandwich _ _ _ hwtr (hwtr _ hitold.1) hsp
      have hsp' := Immediate_is_StrictParentChild _ _ _ hi₁
      have hcsw := contains_child (.inr hsp') hitold.1
      obtain ⟨isw, hsw⟩ := unique_implies_lookup (hwtr _ hcsw)
      specialize hothers _ _ hsw
      have hn : ¬ ParentChildIn tsw tgLu tr := by
        rintro (heq'|hsp'')
        · subst tsw; exact not_strict_parent_of_self hitold.1 hsp'
        · exact not_strict_parent_of_self hsw.1 (StrictParentChild_transitive _ _ _ _ hsp'' hsp')
      rw [relDec, ite_eq_left (show ParentChildIn tgLu tsw tr from .inr hsp'), ite_eq_right hn,
        ite_eq_left hi₁] at hothers
      exact (parents_not_disabled_child_not_active _ _ _ _ _ _ hwtr (hw.treeMoreActive _ _ htr)
        hsw hitacc hi₂ hothers hactive).elim
    · have htag := rel_this_antisym hitacc.1 hitold.1 hr
      subst tgLu
      have hio := RandomLemmas.tree_lookup_unique _ _ _ _ hitacc hitold
      have hin' := RandomLemmas.tree_lookup_unique _ _ _ _ hitacc' hit
      subst old it
      unfold BorStatePostUnq
      rw [heq, ← hp, ← hs]
      rw [hia] at hsame
      refine ⟨hsame, ?_⟩
      have heact : tkk = .act := hsame (fun h => by contradiction)
      subst tkk
      intro other t hl'
      obtain ⟨other₀, ⟨x, hx, hlo⟩, _, _, hperm⟩ :=
        apply_trees_access_lookup_general_rev _ _ _ _ _ _ _ _ _ _ _ true ha hw.treeUnq hin ⟨tr', htr', hl'⟩
      have he := Option.some.inj (hx.symm.trans htr)
      subst x
      specialize hothers other₀ t hlo
      rw [hre]
      rw [treesRelDec, htr] at hperm
      dsimp only at hperm
      rcases hr' : relDec tr t tgAcc with (d'|_)|(d'|_)
      all_goals rw [rel_dec_flip _ _ _ _ hr'] at hperm
      · change applyAccessPerm .write (.child (.strict d')) _ _ = some _ at hperm
        obtain ⟨hx, _, _⟩ := loc_access_parts hperm
        intro hd
        rw [hd] at hx
        generalize (itemLookup other₀ l.2).perm = p at hx
        generalize decide (ProtectorIsActive other.iprot σ.scs) = ip at hx
        rcases p with _|(_|_)|_|_|_|_ <;> cases ip <;> cases hx
      · right
        rcases write_foreign_results (f := .cousin) hperm with h|h|h <;> rw [h] <;> trivial
      · rw [← Option.some.inj hperm]
        rw [hr'] at hothers
        cases d' <;> exact hothers
      · trivial
  | local_ =>
    obtain ⟨⟨old, tr₀, hit, ht₀, hi, hsame, hnp, hothers⟩, hsc⟩ := hlc trivial
    have ht := Option.some.inj (ht₀.symm.trans htr)
    subst tr₀
    obtain ⟨it, ⟨tr₁, ht₁, hit'⟩, _, hp, hself⟩ :=
      apply_trees_access_lookup_general true _ _ _ _ _ _ _ _ _ _ _ ha hw.treeUnq hin ⟨tr, htr, hit⟩
    have ht' := Option.some.inj (ht₁.symm.trans htr')
    subst tr₁
    have heq' := hothers _ _ hitacc
    subst tgLu
    refine ⟨⟨it, tr', hit', htr', apply_access_perm_initialized _ _ _ _ _ _ hself hi,
      ?_, hp ▸ hnp, ?_⟩, hh ▸ hsc⟩
    · rw [trees_rel_dec_refl] at hself
      rcases maybe_non_children_only_effect_or_nop_strong true (applyAccessPerm .write)
        (.child .this) with he|he
      case inr =>
        obtain ⟨_, _, _, h⟩ := he false (itemLookup old l.2)
        contradiction
      rw [(he _ _).1] at hself
      obtain ⟨hx, _, _⟩ := loc_access_parts hself
      rw [hsame] at hx
      exact Option.some.inj hx.symm
    intro other t hl
    have hw' := memory_access_wf (hw.treeUnq.1 _ _ htr) hac
    have hu := wf_tree_tree_unique hw' _ hl.1
    have hu₀ : TreeUnique t tr := by
      unfold TreeUnique
      rw [tree_apply_access_same_count hac]
      exact hu
    have he₀ := unique_exists hu₀
    obtain ⟨it₀, hd⟩ := unique_lookup _ _ hu₀
    exact hothers it₀ t ⟨he₀, hd⟩

-- Shared argument for the protected unique cases below. The first
-- proof knows that the tag is active, the second that this is a write.
private theorem protected_unique_exclusion {σ σ' : State} {Mtag : TagMap} {Mcall : CallMap}
    {off1 : Int} {sz : Nat} {tgAcc tgLu : Tag} {l : Loc} {acc : AccessKind}
    {P : Tag → Loc → Prop} {tkk : TkActivationKind} {cc : CallId} {ae : AccessEnsuring}
    {tr : Tree Item} {itacc : Item} {sc : Scalar}
    (ha : applyWithinTrees (memoryAccess acc σ.scs tgAcc (off1, sz)) l.1 σ.strs = some σ'.strs)
    (hw : StateWf σ) (hin : off1 ≤ l.2 ∧ l.2 < off1 + sz)
    (htr : σ.strs[l.1]? = some tr) (hitacc : TreeLookup tr tgAcc itacc)
    (hcs : CallSetInterp P Mcall σ) (hpub : Mtag[tgAcc]? = some (.pub, ()))
    (htk : Mtag[tgLu]? = some (.unq tkk, ())) (hlc : LocControlled l tgLu (.unq tkk) sc σ)
    (hcc : CallSetIn' Mcall cc tgLu l (.ensuringAccess ae)) (hmode : tkk = .act ∨ acc = .write) :
    False := by
  obtain ⟨_, hm, _, ht, hl⟩ := hcc
  obtain ⟨hccact, hcs'⟩ := hcs.1 _ _ hm
  obtain ⟨_, hcs'⟩ := hcs' _ _ ht
  obtain ⟨it, ⟨tr₀, ht₀, hit⟩, hprot, _, _, _, hnd, _⟩ := hcs' _ _ hl
  have he₀ := Option.some.inj (ht₀.symm.trans htr)
  subst tr₀
  obtain ⟨⟨it', tr₁, hit', ht₁, hi, hsame, hothers⟩, _⟩ :=
    hlc ⟨it, ⟨tr, htr, hit⟩, fun _ => hnd⟩
  have he₁ := Option.some.inj (ht₁.symm.trans htr)
  subst tr₁
  have hei := RandomLemmas.tree_lookup_unique _ _ _ _ hit' hit
  subst it'
  specialize hsame (fun _ => ⟨cc, hprot, hccact⟩)
  have hactive : tkk = .act → (itemLookup it l.2).perm = .active := by
    intro he
    subst tkk
    cases hp : (itemLookup it l.2).perm <;> rw [hp] at hsame <;> first | rfl | contradiction
  rcases hr : relDec tr tgAcc tgLu with f|(d|_)
  · obtain ⟨itnew, _, _, hp, hperm⟩ :=
      apply_trees_access_lookup_general false _ _ _ _ _ _ _ _ _ _ _ ha hw.treeUnq hin ⟨tr, htr, hit⟩
    have hpa : ProtectorIsActive itnew.iprot σ.scs := ⟨cc, hp ▸ hprot, hccact⟩
    rw [treesRelDec, htr, decide_eq_true hpa] at hperm
    dsimp only [maybeNonChildrenOnly, Bool.false_eq_true, ite_false] at hperm
    rw [hr] at hperm
    obtain ⟨hx, hi', hv⟩ := loc_access_parts hperm
    apply hv (by rw [hi', hi]; rfl) rfl
    rcases hmode with he|rfl
    · rw [hactive he] at hx
      cases acc <;> exact Option.some.inj hx.symm
    · cases hq : (itemLookup it l.2).perm <;> rw [hq] at hx hsame <;>
        first | exact Option.some.inj hx.symm | contradiction
  · have hsp : StrictParentChildIn tgLu tgAcc tr := by
      unfold relDec at hr
      split at hr
      case isFalse => contradiction
      rename_i hpc
      rcases hpc with he|hsp
      · rw [ite_eq_left (show ParentChildIn tgAcc tgLu tr from .inl he.symm)] at hr
        cases hr
      exact hsp
    have hwtr := hw.treeUnq.1 _ _ htr
    have hcont := lookup_implies_contains hit
    obtain ⟨tsw, h1, h2⟩ := immediate_sandwich _ _ _ hwtr (hwtr _ hcont) hsp
    have he := contains_child (.inr (Immediate_is_StrictParentChild _ _ _ h1)) hcont
    obtain ⟨isw, hsw⟩ := unique_implies_lookup (hwtr _ he)
    obtain ⟨_, _, _, _, hperm⟩ := apply_trees_access_lookup_general false _ _ _ _ _ _ _ _ _ _ _
      ha hw.treeUnq hin ⟨tr, htr, hsw⟩
    specialize hothers _ _ hsw
    rw [treesRelDec, htr] at hperm
    dsimp only [maybeNonChildrenOnly, Bool.false_eq_true, ite_false] at hperm
    rw [relDec, ite_eq_left h2] at hperm
    have hpc : ParentChildIn tgLu tsw tr := .inr (Immediate_is_StrictParentChild _ _ _ h1)
    have hn := immediate_parent_not_child _ _ _ (hwtr _ hcont) (hwtr _ he) h1
    rw [relDec, ite_eq_left hpc, ite_eq_right hn, ite_eq_left h1] at hothers
    change (itemLookup isw l.2).perm = .disabled at hothers
    obtain ⟨hx, _, _⟩ := loc_access_parts hperm
    rw [hothers] at hx
    cases acc <;> cases hx
  · have ht := rel_this_antisym (lookup_implies_contains hitacc) (lookup_implies_contains hit) hr
    subst tgLu
    rw [hpub] at htk
    cases htk

@[rocq_alias simuliris.tree_borrows.loc_controlled_laws.protected_priv_loc_does_not_survive_access]
theorem protected_priv_loc_does_not_survive_access (σ σ' : State) (Mtag : TagMap)
    (Mhl : TaggedHeap) (Mcall : CallMap) (off1 : Int) (sz : Nat) (blk : Block) (tgAcc tgLu : Tag)
    (l : Loc) (acc : AccessKind) (P : Tag → Loc → Prop)
    (ha : applyWithinTrees (memoryAccess acc σ.scs tgAcc (off1, sz)) blk σ.strs = some σ'.strs)
    (_hh : σ.shp = σ'.shp) (_hs : σ.scs = σ'.scs) (hw : StateWf σ)
    (hb : l.1 = blk) (hin : off1 ≤ l.2 ∧ l.2 < off1 + sz)
    (hc : TreesContain tgAcc σ.strs blk) (hcs : CallSetInterp P Mcall σ)
    (hpub : Mtag[tgAcc]? = some (.pub, ()))
    (hpl : PrivLoc Mtag Mhl Mcall tgLu l)
    (hlc : ∀ (tg : Tag) tk sc, Mtag[tg]? = some (tk, ()) →
      heapletLookup Mhl (tg, l) = some sc → LocControlled l tg tk sc σ) : False := by
  obtain ⟨tk, htk, hhl, hpriv⟩ := hpl
  obtain ⟨sc, hsc⟩ := Option.isSome_iff_exists.mp hhl
  obtain ⟨itacc, tr, htr, hitacc⟩ := trees_contain_trees_lookup_1 _ _ _ hw.treeUnq hc
  specialize hlc _ _ _ htk hsc
  subst blk
  rcases hpriv with rfl|⟨cc, ae, rfl, hcc⟩
  · obtain ⟨⟨_, tr₀, _, ht₀, _, _, _, huniq⟩, _⟩ := hlc trivial
    have he := Option.some.inj (ht₀.symm.trans htr)
    subst tr₀
    have ht := huniq _ _ hitacc
    subst tgLu
    rw [hpub] at htk
    cases htk
  · exact protected_unique_exclusion ha hw hin htr hitacc hcs hpub htk hlc hcc (.inl rfl)

@[rocq_alias simuliris.tree_borrows.loc_controlled_laws.protected_active_loc_does_not_survive_write_access]
theorem protected_active_loc_does_not_survive_write_access (σ σ' : State) (Mtag : TagMap)
    (Mhl : TaggedHeap) (Mcall : CallMap) (off1 : Int) (sz : Nat) (blk : Block) (tgAcc tgLu : Tag)
    (l : Loc) (P : Tag → Loc → Prop)
    (ha : applyWithinTrees (memoryAccess .write σ.scs tgAcc (off1, sz)) blk σ.strs = some σ'.strs)
    (_hh : σ.shp = σ'.shp) (_hs : σ.scs = σ'.scs) (hw : StateWf σ)
    (hb : l.1 = blk) (hin : off1 ≤ l.2 ∧ l.2 < off1 + sz)
    (hc : TreesContain tgAcc σ.strs blk) (hcs : CallSetInterp P Mcall σ)
    (hpub : Mtag[tgAcc]? = some (.pub, ()))
    (hpl : ∃ tk, Mtag[tgLu]? = some (tk, ()) ∧ (heapletLookup Mhl (tgLu, l)).isSome ∧
      ∃ c ae ak, tk = .unq ak ∧ CallSetIn' Mcall c tgLu l (.ensuringAccess ae))
    (hlc : ∀ (tg : Tag) tk sc, Mtag[tg]? = some (tk, ()) →
      heapletLookup Mhl (tg, l) = some sc → LocControlled l tg tk sc σ) : False := by
  obtain ⟨tk, htk, hhl, hpriv⟩ := hpl
  obtain ⟨sc, hsc⟩ := Option.isSome_iff_exists.mp hhl
  obtain ⟨itacc, tr, htr, hitacc⟩ := trees_contain_trees_lookup_1 _ _ _ hw.treeUnq hc
  specialize hlc _ _ _ htk hsc
  subst blk
  obtain ⟨cc, ae, ak, rfl, hcc⟩ := hpriv
  exact protected_unique_exclusion ha hw hin htr hitacc hcs hpub htk hlc hcc (.inr rfl)

@[rocq_alias simuliris.tree_borrows.loc_controlled_laws.loc_controlled_write_invalidates_pub]
theorem loc_controlled_write_invalidates_pub (l : Loc) (cids : CallIdSet) (σ σ' : State)
    (blk : Block) (off1 : Int) (sz : Nat) (tg : Tag) (scold : Scalar) (A : Prop)
    (ha : applyWithinTrees (memoryAccess .write cids tg (off1, sz)) blk σ.strs = some σ'.strs)
    (hw : StateWf σ) (hb : l.1 = blk) (hc : TreesContain tg σ.strs blk)
    (hin : off1 ≤ l.2 ∧ l.2 < off1 + sz) (hold : LocControlled l tg .pub scold σ) : A := by
  have hw₀ := hw.treeUnq
  have _hw₁ := apply_within_trees_wf ha (memory_access_tag_count false _ _ _ _) hw₀
  subst blk
  have ha' := ha
  unfold applyWithinTrees at ha'
  obtain ⟨tr, htr, ha'⟩ := Option.bind_eq_some_iff.mp ha'
  obtain ⟨tr', hac, ha'⟩ := Option.bind_eq_some_iff.mp ha'
  have _htr' : σ'.strs[l.1]? = some tr' := by
    rw [← Option.some.inj ha', Std.ExtTreeMap.getElem?_insert_self]
  rw [TreesContain, TreesAtBlock, htr] at hc
  have hu := wf_tree_tree_unique (hw₀.1 _ _ htr) _ hc
  obtain ⟨old, hd⟩ := unique_lookup _ _ hu
  have hlu : TreeLookup tr tg old := ⟨hc, hd⟩
  obtain ⟨_, _, _, _, hself⟩ :=
    apply_trees_access_lookup_general false _ _ _ _ _ _ _ _ _ _ _ ha hw₀ hin ⟨tr, htr, hlu⟩
  rw [trees_rel_dec_refl] at hself
  obtain ⟨hx, _, _⟩ := loc_access_parts hself
  have hnd : (itemLookup old l.2).perm ≠ .disabled := by
    intro he
    rw [he] at hx
    cases hx
  obtain ⟨⟨it, tr₁, hit, ht₁, _, hf, _⟩, _⟩ := hold ⟨old, ⟨tr, htr, hlu⟩, fun _ => hnd⟩
  have het := Option.some.inj (ht₁.symm.trans htr)
  subst tr₁
  have he := RandomLemmas.tree_lookup_unique _ _ _ _ hit hlu
  subst it
  rw [hf] at hx
  cases hx

@[rocq_alias simuliris.tree_borrows.loc_controlled_laws.loc_controlled_write_invalidates_pub']
theorem loc_controlled_write_invalidates_pub' (l : Loc) (cids : CallIdSet) (σ σ' : State)
    (blk : Block) (off1 : Int) (sz : Nat) (tg : Tag) (scold : Scalar)
    (ha : applyWithinTrees (memoryAccess .write cids tg (off1, sz)) blk σ.strs = some σ'.strs)
    (hw : StateWf σ) (hb : l.1 = blk) (hc : TreesContain tg σ.strs blk)
    (hin : off1 ≤ l.2 ∧ l.2 < off1 + sz) (hold : LocControlled l tg .pub scold σ) :
    LocControlled l tg .pub scold σ' :=
  loc_controlled_write_invalidates_pub _ _ _ _ _ _ _ _ _ _ ha hw hb hc hin hold

@[rocq_alias simuliris.tree_borrows.loc_controlled_laws.loc_controlled_add_protected]
theorem loc_controlled_add_protected (l : Loc) (tg : Tag) (tk : TagKind) (sc : Scalar) (σ σ' : State)
    (hh : σ.shp = σ'.shp) (ht : σ.strs = σ'.strs) (_hw : StateWf σ)
    (hs : ∀ blk t it c, TreesLookup σ.strs blk t it → ProtectorIsForCall c it.iprot →
      (CallIsActive c σ.scs ↔ CallIsActive c σ'.scs))
    (hlc : LocControlled l tg tk sc σ) : LocControlled l tg tk sc σ' := by
  intro hpre
  have hpa : ∀ blk t it, TreesLookup σ.strs blk t it →
      (ProtectorIsActive it.iprot σ.scs ↔ ProtectorIsActive it.iprot σ'.scs) := by
    intro blk t it hl
    constructor
    · rintro ⟨c, hp, hc⟩
      exact ⟨c, hp, (hs _ _ _ _ hl hp).mp hc⟩
    · rintro ⟨c, hp, hc⟩
      exact ⟨c, hp, (hs _ _ _ _ hl hp).mpr hc⟩
  rw [← hh]
  cases tk with
  | pub =>
    unfold LocControlled BorStatePre BorStateOwn at hlc
    rw [ht] at hlc
    exact hlc hpre
  | unq tkk =>
    obtain ⟨ip, hl, hp⟩ := hpre
    rw [← ht] at hl
    obtain ⟨⟨it, tr, hit, htr, hi, hsame, hothers⟩, hsc⟩ := hlc ⟨ip, hl, hp⟩
    refine ⟨⟨it, tr, hit, ht ▸ htr, hi, ?_, ?_⟩, hsc⟩
    · intro hf
      exact hsame (fun h => (hpa _ _ _ ⟨tr, htr, hit⟩).mpr (hf h))
    · intro other t ho
      specialize hothers other t ho
      rcases hr : relDec tr t tg with (d|_)|ch <;> rw [hr] at hothers
      · exact hothers
      · exact unq_cousin_mono hothers (fun hf h => (hpa _ _ _ ⟨tr, htr, hit⟩).mpr (hf h))
      · rcases ch with (_|_)|_ <;> exact hothers
  | local_ =>
    unfold LocControlled BorStatePre BorStateOwn at hlc
    rw [ht] at hlc
    exact hlc hpre

@[rocq_alias simuliris.tree_borrows.loc_controlled_laws.loc_controlled_ext]
theorem loc_controlled_ext (l : Loc) (tg : Tag) (tk : TagKind) (sc : Scalar) (σ σ' : State)
    (hh : σ.shp = σ'.shp) (ht : σ.strs = σ'.strs) (hs : σ.scs = σ'.scs) (_hw : StateWf σ)
    (hlc : LocControlled l tg tk sc σ) : LocControlled l tg tk sc σ' := by
  cases σ
  cases σ'
  dsimp only at hh ht hs
  subst_vars
  exact hlc

@[rocq_alias simuliris.tree_borrows.loc_controlled_laws.apply_within_trees_tag_count_preserves_exists]
theorem apply_within_trees_tag_count_preserves_exists (tg : Tag) (blk1 blk2 : Block) (trs trs' : Trees)
    (fn : Tree Item → Option (Tree Item)) (ha : applyWithinTrees fn blk1 trs = some trs')
    (hp : PreserveTreeTagCount fn) (hc : TreesContain tg trs blk2) : TreesContain tg trs' blk2 := by
  unfold applyWithinTrees at ha
  obtain ⟨tr, htr, ha⟩ := Option.bind_eq_some_iff.mp ha
  obtain ⟨tr', hacc, ha⟩ := Option.bind_eq_some_iff.mp ha
  cases ha
  unfold TreesContain TreesAtBlock at hc ⊢
  cases ht : trs[blk2]? with
  | none => rw [ht] at hc; contradiction
  | some t =>
    rw [ht] at hc
    by_cases hb : blk2 = blk1
    · subst blk2
      have he := Option.some.inj (ht.symm.trans htr)
      subst t
      rw [Std.ExtTreeMap.getElem?_insert_self]
      apply count_gt0_exists.mp
      rw [← hp _ _ _ hacc]
      exact count_gt0_exists.mpr hc
    · rw [lookup_insert_ne hb, ht]
      exact hc

private theorem access_cell_back {p q : LazyPermission} {acc : AccessKind} {rel : RelPos} {ip : Bool}
    (hx : applyAccessPermInner acc rel ip p.perm = some q.perm) (hc : q.perm = .cell) :
    p.perm = .cell := by
  rw [hc] at hx
  generalize p.perm = v at hx ⊢
  rcases v with _|(_|_)|_|_|_|_ <;>
    first | rfl | cases acc <;> cases rel <;> cases ip <;> cases hx

@[rocq_alias simuliris.tree_borrows.loc_controlled_laws.memory_access_nonchildren_only_on_protected_preserve]
theorem memory_access_nonchildren_only_on_protected_preserve (σ σ' : State) (acc : AccessKind)
    (blk : Block) (off1 : Int) (tgAcc : Tag) (itAcc : Item) (tgLu : Tag) (itLu : Item)
    (ha : applyWithinTrees (memoryAccessNonchildrenOnly acc σ.scs tgAcc (off1, 1)) blk σ.strs =
      some σ'.strs)
    (_hs : σ.scs = σ'.scs) (hw : StateWf σ) (hacc : TreesLookup σ.strs blk tgAcc itAcc)
    (hpacc : ProtectorIsActive itAcc.iprot σ.scs) (hlu : TreesLookup σ.strs blk tgLu itLu)
    (hp : ProtectorIsActive itLu.iprot σ.scs) :
    ∃ itLu', TreesLookup σ'.strs blk tgLu itLu' ∧ ProtectorIsActive itLu'.iprot σ.scs ∧
      ∀ off, (itemLookup itLu off).initialized = .init →
        (itemLookup itAcc off1).initialized = .init → (itemLookup itAcc off1).perm ≠ .cell →
        (itemLookup itLu' off).initialized = .init ∧
        ((itemLookup itLu off).perm = .active → (itemLookup itLu' off).perm = .active) ∧
        ((itemLookup itLu' off).perm = .cell → (itemLookup itLu off).perm = .cell) := by
  obtain ⟨it, hl, _, hprot, hperm⟩ :=
    apply_trees_access_lookup_inout true _ _ _ _ _ _ _ _ _ _ ha hw.treeUnq hlu
  refine ⟨it, hl, hprot ▸ hp, ?_⟩
  obtain ⟨tr, htr, hlu⟩ := hlu
  obtain ⟨tr', htr', hacc⟩ := hacc
  have he := Option.some.inj (htr.symm.trans htr')
  subst tr'
  rw [treesRelDec, htr] at hperm
  intro off hi hiacc hnc
  obtain ⟨hout, hin⟩ := hperm off
  by_cases hb : off1 ≤ off ∧ off < off1 + (1 : Nat)
  case neg =>
    rw [← hin hb]
    exact ⟨hi, id, id⟩
  have heq : off1 = off := by omega
  subst off
  specialize hout hb
  change maybeNonChildrenOnly true (applyAccessPerm acc) (relDec tr tgAcc tgLu) _ _ = some _ at hout
  rcases hr : relDec tr tgAcc tgLu with (d|_)|ch <;> rw [hr] at hout
  · rw [← Option.some.inj hout]
    exact ⟨hi, id, id⟩
  · obtain ⟨hx, hi', _⟩ := loc_access_parts (rel := .foreign .cousin) (acc := acc) hout
    refine ⟨by rw [hi', hi]; rfl, ?_, access_cell_back hx⟩
    intro hact
    exact (hw.treeNoActiveCousins _ _ htr _ _ _ _ _ hacc hlu hr
      (.inr ⟨.inl ⟨hpacc, hnc⟩, hiacc⟩) hact).elim
  · change applyAccessPerm acc (.child ch) _ _ = some _ at hout
    dsimp only [applyAccessPerm] at hout
    rw [RandomLemmas.most_init_comm] at hout
    obtain ⟨x, hx, hout⟩ := Option.bind_eq_some_iff.mp hout
    obtain ⟨y, hy, hout⟩ := Option.bind_eq_some_iff.mp hout
    rw [← Option.some.inj hout]
    refine ⟨rfl, ?_, ?_⟩
    · intro hact
      rw [hact] at hx
      have he : x = .active := by cases acc <;> exact Option.some.inj hx.symm
      subst x
      simp only [requiresInit, mostInit, if_both_sides_same] at hy
      exact (Option.some.inj hy).symm
    · intro hcell
      change y = .cell at hcell
      subst y
      have he : x = .cell := by
        generalize decide (ProtectorIsActive it.iprot σ.scs) = b at hy
        cases x <;> cases b <;> first | rfl | cases hy
      subst x
      exact access_cell_back (q := ⟨.init, .cell⟩) hx rfl

@[rocq_alias simuliris.tree_borrows.loc_controlled_laws.apply_within_trees_foldr]
theorem apply_within_trees_foldr {X : Type _} (fn : X → Tree Item → Option (Tree Item))
    (lst : List X) (blk : Block) (trs : Trees) (hb : blk ∈ dom trs) :
    applyWithinTrees (fun tr => lst.foldr (fun x y => y.bind (fn x)) (some tr)) blk trs =
      lst.foldr (fun x (ts : Option Trees) => ts.bind (applyWithinTrees (fn x) blk)) (some trs) := by
  induction lst generalizing trs with
  | nil =>
    obtain ⟨tr, htr⟩ := Option.isSome_iff_exists.mp (mem_dom.mp hb)
    simp only [List.foldr_nil, applyWithinTrees, htr, Option.bind_some, insert_id htr]
  | cons x xs ih =>
    rw [List.foldr_cons, ← ih _ hb, ← apply_within_trees_bind]
    rfl

@[rocq_alias simuliris.tree_borrows.loc_controlled_laws.apply_within_trees_ext]
theorem apply_within_trees_ext (fn1 fn2 : Tree Item → Option (Tree Item)) (blk : Block) (trs : Trees)
    (h : ∀ t, fn1 t = fn2 t) :
    applyWithinTrees fn1 blk trs = applyWithinTrees fn2 blk trs := by
  unfold applyWithinTrees
  cases trs[blk]? with
  | none => rfl
  | some tr => rw [Option.bind_some, Option.bind_some, h]

@[rocq_alias simuliris.tree_borrows.loc_controlled_laws.apply_within_trees_map_fold]
theorem apply_within_trees_map_fold {K X : Type _} [Ord K] [Std.TransOrd K] [Std.LawfulEqOrd K]
    [DecidableEq K] [FoldCode K] (fn : K → X → Tree Item → Option (Tree Item))
    (mp : GMap K X) (blk : Block) (trs : Trees) (hb : blk ∈ dom trs) :
    applyWithinTrees (fun tr => mapFold (fun k v (y : Option (Tree Item)) =>
        y.bind (fn k v)) (some tr) mp) blk trs =
      mapFold (fun k v (ts : Option Trees) => ts.bind (applyWithinTrees (fn k v) blk))
        (some trs) mp := by
  apply map_fold_ind_strong (fun x m => applyWithinTrees
    (fun tr => mapFold (fun k v (y : Option (Tree Item)) => y.bind (fn k v)) (some tr) m)
    blk trs = x) (fun k v (ts : Option Trees) => ts.bind (applyWithinTrees (fn k v) blk)) (some trs)
  · obtain ⟨tr, htr⟩ := Option.isSome_iff_exists.mp (mem_dom.mp hb)
    simp [applyWithinTrees, htr, mapFold, FoldCode.enumerate, Std.ExtTreeMap.toList_eq_nil_iff.mpr rfl, insert_id htr]
  · intro k v m _ hf ih
    rw [← ih, ← apply_within_trees_bind]
    apply apply_within_trees_ext
    intro t
    rw [hf]

@[rocq_alias simuliris.tree_borrows.loc_controlled_laws.preserve_tree_tag_count_trees_contain]
theorem preserve_tree_tag_count_trees_contain (trs : Trees) (blk1 blk2 : Block) (tg : Tag)
    (fn : Tree Item → Option (Tree Item)) (trs' : Trees) (hp : PreserveTreeTagCount fn)
    (ha : applyWithinTrees fn blk1 trs = some trs') (hc : TreesContain tg trs blk2) :
    TreesContain tg trs' blk2 := by
  unfold applyWithinTrees at ha
  obtain ⟨tr, htr, ha⟩ := Option.bind_eq_some_iff.mp ha
  obtain ⟨tr', hacc, ha⟩ := Option.bind_eq_some_iff.mp ha
  cases ha
  unfold TreesContain TreesAtBlock at hc ⊢
  by_cases he : blk2 = blk1
  · subst blk2
    rw [Std.ExtTreeMap.getElem?_insert_self]
    rw [htr] at hc
    exact preserve_tag_count_contains hp hc hacc
  · rw [lookup_insert_ne he]
    exact hc

namespace LocControlledLaws

@[rocq_alias simuliris.tree_borrows.loc_controlled_laws.PS]
def PS (σ : State) (S : GSet (Tag × GMap Int AccessKind)) (blk : Block) :=
  StateWf σ ∧ ∀ tg x, (tg, x) ∈ S → ∃ it, TreesLookup σ.strs blk tg it ∧
    ProtectorIsActive it.iprot σ.scs ∧ ∀ (z : Int) v, x[z]? = some v →
      (itemLookup it z).initialized = .init ∧ (itemLookup it z).perm ≠ .cell ∧
      (v = .write → (itemLookup it z).perm = .active)

@[rocq_alias simuliris.tree_borrows.loc_controlled_laws.set_strs]
def setStrs (σ : State) (t : Trees) : State := ⟨σ.shp, t, σ.scs, σ.snp, σ.snc⟩

end LocControlledLaws

open LocControlledLaws

@[rocq_alias simuliris.tree_borrows.loc_controlled_laws.tree_access_many_state_wf_helper_3]
theorem tree_access_many_state_wf_helper_3 (σ : State) (trs' : Trees) (blk : Block) (tg : Tag)
    (L : GMap Int AccessKind) (S : GSet (Tag × GMap Int AccessKind)) (off : Int) (v : AccessKind)
    (hps : PS σ S blk) (hm : (tg, L) ∈ S) (hl : L[off]? = some v)
    (ha : applyWithinTrees (memoryAccessNonchildrenOnly v σ.scs tg (off, 1)) blk σ.strs = some trs') :
    PS (setStrs σ trs') S blk ∧ dom σ.strs = dom trs' := by
  obtain ⟨hw, hp⟩ := hps
  obtain ⟨it, hit, hitp, hito⟩ := hp _ _ hm
  obtain ⟨hi, hnc, _⟩ := hito _ _ hl
  refine ⟨⟨?_, ?_⟩, apply_within_trees_same_dom ha⟩
  · refine access_step_wf_inner ?_ ha hw
    obtain ⟨tr, htr, hit⟩ := hit
    rw [TreesContain, TreesAtBlock, htr]
    exact hit.1
  intro t x hx
  obtain ⟨ita, hita, hpa, hr⟩ := hp _ _ hx
  obtain ⟨it', hit', hprot, hr'⟩ := memory_access_nonchildren_only_on_protected_preserve
    σ (setStrs σ trs') _ _ _ _ _ _ _ ha rfl hw hit hitp hita hpa
  refine ⟨it', hit', hprot, ?_⟩
  intro z v' hv
  obtain ⟨hi', hn', hh⟩ := hr _ _ hv
  obtain ⟨hi'', hh', hc'⟩ := hr' _ hi' hi hnc
  exact ⟨hi'', mt hc' hn', fun he => hh' (hh he)⟩

@[rocq_alias simuliris.tree_borrows.loc_controlled_laws.tree_access_many_state_wf_helper_2]
theorem tree_access_many_state_wf_helper_2 (σ : State) (trs' : Trees) (blk : Block) (tg : Tag)
    (L L' : GMap Int AccessKind) (S : GSet (Tag × GMap Int AccessKind))
    (hps : PS σ S blk) (hm : (tg, L') ∈ S) (hsub : L ⊆ L')
    (h : mapFold (fun z v (ts : Option Trees) =>
      ts.bind (applyWithinTrees (memoryAccessNonchildrenOnly v σ.scs tg (z, 1)) blk)) (some σ.strs) L = some trs') :
    PS (setStrs σ trs') S blk ∧ dom σ.strs = dom trs' := by
  revert h
  map_fold_weak_ind L as z acc L hn _ ih in trs' hps hm hsub
  · intro h
    cases h
    exact ⟨hps, rfl⟩
  · intro h
    obtain ⟨mid, ht, h⟩ := Option.bind_eq_some_iff.mp h
    have hsub₀ : L ⊆ L' := by
      intro k v hk
      apply hsub k v
      rw [← partialMap_insert]
      exact Iris.Std.LawfulPartialMap.subset_insert (m := L) (i := z) (x := acc) hn k v hk
    obtain ⟨hps₀, hd⟩ := ih _ hps hm hsub₀ ht
    rw [hd]
    exact tree_access_many_state_wf_helper_3 (setStrs σ mid) _ _ _ _ _ _ _ hps₀ hm
      (hsub z acc Std.ExtTreeMap.getElem?_insert_self) h

@[rocq_alias simuliris.tree_borrows.loc_controlled_laws.tree_access_many_state_wf_helper_1]
theorem tree_access_many_state_wf_helper_1 (σ : State) (trs' : Trees) (blk : Block)
    (S : GSet (Tag × GMap Int AccessKind)) (E : List (Tag × GMap Int AccessKind))
    (hps : PS σ S blk) (hsub : E ⊆ FoldCode.enumerate FoldCode.code S.toList)
    (h : E.foldr (fun (tg, L) (ts : Option Trees) => ts.bind fun ts₁ =>
      mapFold (fun z v (ts₂ : Option Trees) =>
        ts₂.bind (applyWithinTrees (memoryAccessNonchildrenOnly v σ.scs tg (z, 1)) blk))
        (some ts₁) L) (some σ.strs) = some trs') :
    PS (setStrs σ trs') S blk ∧ dom σ.strs = dom trs' := by
  induction E generalizing trs' with
  | nil =>
    cases h
    exact ⟨hps, rfl⟩
  | cons kv E ih =>
    obtain ⟨tg, L⟩ := kv
    rw [List.foldr_cons] at h
    obtain ⟨mid, ht, h⟩ := Option.bind_eq_some_iff.mp h
    have htail : E ⊆ FoldCode.enumerate FoldCode.code S.toList :=
      fun _ h => hsub (.tail _ h)
    have hm : (tg, L) ∈ S :=
      Std.ExtTreeSet.mem_toList.mp ((FoldCode.perm _ _).mem_iff.mp (hsub (.head _)))
    obtain ⟨hps₀, hd⟩ := ih _ htail ht
    rw [hd]
    exact tree_access_many_state_wf_helper_2 (setStrs σ mid) _ _ _ _ _ _ hps₀ hm
      (fun _ _ h => h) h

@[rocq_alias simuliris.tree_borrows.loc_controlled_laws.tree_access_many_loc_controlled_helper_3]
theorem tree_access_many_loc_controlled_helper_3 (σ : State) (trs' : Trees) (blk : Block) (tg : Tag)
    (L : GMap Int AccessKind) (S : GSet (Tag × GMap Int AccessKind)) (off : Int) (v : AccessKind)
    (l : Loc) (tgLu : Tag) (tk : TagKind) (sc : Scalar) (hps : PS σ S blk) (hm : (tg, L) ∈ S)
    (hl : L[off]? = some v) (hlc : LocControlled l tgLu tk sc σ)
    (ha : applyWithinTrees (memoryAccessNonchildrenOnly v σ.scs tg (off, 1)) blk σ.strs = some trs') :
    LocControlled l tgLu tk sc (setStrs σ trs') := by
  obtain ⟨hw, hp⟩ := hps
  obtain ⟨it, hit, _, hito⟩ := hp _ _ hm
  obtain ⟨_, _, hact⟩ := hito _ _ hl
  by_cases he : l = (blk, off)
  case neg =>
    apply loc_controlled_access_outside _ _ _ _ σ (setStrs σ trs') _ _ _ _ _ _ true ha rfl rfl hw _ hlc
    rintro ⟨hb, hi⟩
    apply he
    exact Prod.ext hb ((show ∀ i : Int, off ≤ i ∧ i < off + (1 : Nat) → i = off from by omega) l.2 hi)
  subst l
  have hin : off ≤ off ∧ off < off + (1 : Nat) := by omega
  cases v
  · exact loc_controlled_read_preserved _ _ _ _ _ _ _ _ _ _ true ha rfl rfl hw rfl hin
      (trees_contain_trees_lookup_2 _ _ _ _ hit) hlc
  · exact loc_controlled_write_nonchildren_only_on_active_preserved _ _ _ _ _ _ _ _ _ _ _
      ha rfl rfl hw rfl hin hit (hact rfl) hlc

@[rocq_alias simuliris.tree_borrows.loc_controlled_laws.tree_access_many_loc_controlled_helper_2]
theorem tree_access_many_loc_controlled_helper_2 (σ : State) (trs' : Trees) (blk : Block) (tg : Tag)
    (S : GSet (Tag × GMap Int AccessKind)) (L : GMap Int AccessKind) (l : Loc)
    (tgLu : Tag) (tk : TagKind) (sc : Scalar) (hps : PS σ S blk) (hm : (tg, L) ∈ S)
    (hlc : LocControlled l tgLu tk sc σ)
    (h : mapFold (fun z v (ts : Option Trees) =>
      ts.bind (applyWithinTrees (memoryAccessNonchildrenOnly v σ.scs tg (z, 1)) blk)) (some σ.strs) L = some trs') :
    LocControlled l tgLu tk sc (setStrs σ trs') := by
  obtain ⟨L', he⟩ : ∃ L', L = L' := ⟨L, rfl⟩
  have hsub : L ⊆ L' := by rw [he]
  rw [he] at hm
  clear he
  revert h
  map_fold_weak_ind L as z acc L hn _ ih in trs' hps hlc hm hsub
  · intro h
    cases h
    exact hlc
  · intro h
    obtain ⟨mid, ht, h⟩ := Option.bind_eq_some_iff.mp h
    have hsub₀ : L ⊆ L' := by
      intro k v hk
      apply hsub k v
      rw [← partialMap_insert]
      exact Iris.Std.LawfulPartialMap.subset_insert (m := L) (i := z) (x := acc) hn k v hk
    have hm₀ := ih _ hps hlc hm hsub₀ ht
    have hp := tree_access_many_state_wf_helper_2 _ _ _ _ _ _ _ hps hm hsub₀ ht
    exact tree_access_many_loc_controlled_helper_3 (setStrs σ mid) _ _ _ _ _ _ _ _ _ _ _ hp.1 hm
      (hsub z acc Std.ExtTreeMap.getElem?_insert_self) hm₀ h

@[rocq_alias simuliris.tree_borrows.loc_controlled_laws.tree_access_many_loc_controlled_helper_1]
theorem tree_access_many_loc_controlled_helper_1 (σ : State) (trs' : Trees) (blk : Block)
    (S : GSet (Tag × GMap Int AccessKind)) (l : Loc) (tgLu : Tag) (tk : TagKind) (sc : Scalar)
    (hps : PS σ S blk) (hlc : LocControlled l tgLu tk sc σ)
    (h : (FoldCode.enumerate FoldCode.code S.toList).foldr (fun (tg, L) (ts : Option Trees) => ts.bind fun ts₁ =>
      mapFold (fun z v (ts₂ : Option Trees) =>
        ts₂.bind (applyWithinTrees (memoryAccessNonchildrenOnly v σ.scs tg (z, 1)) blk))
        (some ts₁) L) (some σ.strs) = some trs') :
    LocControlled l tgLu tk sc (setStrs σ trs') := by
  generalize he : FoldCode.enumerate FoldCode.code S.toList = E at h
  have hsub : E ⊆ FoldCode.enumerate FoldCode.code S.toList := by rw [he]; exact fun _ h => h
  clear he
  induction E generalizing trs' with
  | nil =>
    cases h
    exact hlc
  | cons kv E ih =>
    obtain ⟨tg, L⟩ := kv
    rw [List.foldr_cons] at h
    obtain ⟨mid, ht, h⟩ := Option.bind_eq_some_iff.mp h
    have htail : E ⊆ FoldCode.enumerate FoldCode.code S.toList :=
      fun _ h => hsub (.tail _ h)
    have hm : (tg, L) ∈ S :=
      Std.ExtTreeSet.mem_toList.mp ((FoldCode.perm _ _).mem_iff.mp (hsub (.head _)))
    have hl₀ := ih _ ht htail
    have hp := tree_access_many_state_wf_helper_1 _ _ _ _ _ hps htail ht
    exact tree_access_many_loc_controlled_helper_2 (setStrs σ mid) _ _ _ _ _ _ _ _ _ hp.1 hm hl₀ h

@[rocq_alias simuliris.tree_borrows.loc_controlled_laws.big_ext]
protected theorem big_ext (σ : State) (blk : Block) (X : Trees) (E : List (Tag × GMap Int AccessKind))
    (hb : blk ∈ dom X) :
    E.foldr (fun (tg, L) (ts : Option Trees) => ts.bind fun ts₁ =>
      mapFold (fun z v (ts₂ : Option Trees) =>
        ts₂.bind (applyWithinTrees (memoryAccessNonchildrenOnly v σ.scs tg (z, 1)) blk))
        (some ts₁) L) (some X) =
    E.foldr (fun tgL (ts : Option Trees) => ts.bind fun ts₁ =>
      applyWithinTrees (fun tr => mapFold (fun z v (t : Option (Tree Item)) =>
        t.bind (memoryAccessNonchildrenOnly v σ.scs tgL.1 (z, 1))) (some tr) tgL.2)
        blk ts₁) (some X) := by
  induction E generalizing X with
  | nil => rfl
  | cons kv E ih =>
    obtain ⟨tg, L⟩ := kv
    rw [List.foldr_cons, List.foldr_cons, ih _ hb]
    generalize he : E.foldr (fun tgL (ts : Option Trees) => ts.bind fun ts₁ =>
      applyWithinTrees (fun tr => mapFold (fun z v (t : Option (Tree Item)) =>
        t.bind (memoryAccessNonchildrenOnly v σ.scs tgL.1 (z, 1))) (some tr) tgL.2)
        blk ts₁) (some X) = r
    cases r with
    | none => rfl
    | some mid =>
      dsimp only [Option.bind_some]
      symm
      apply apply_within_trees_map_fold (fun z v => memoryAccessNonchildrenOnly v σ.scs tg (z, 1))
      clear ih
      induction E generalizing X mid with
      | nil => cases he; exact hb
      | cons kv E ih =>
        rw [List.foldr_cons] at he
        obtain ⟨x, hx, he⟩ := Option.bind_eq_some_iff.mp he
        rw [← apply_within_trees_same_dom he]
        exact ih _ hb _ hx

@[rocq_alias simuliris.tree_borrows.loc_controlled_laws.loc_controlled_trees_access_all_protected_initialized_1]
theorem loc_controlled_trees_access_all_protected_initialized_1 (l : Loc) (c : CallId) (sc : Scalar)
    (σ : State) (trs' : Trees) (tgLu : Tag) (tk : TagKind) (hact : c ∈ σ.scs)
    (ha : treesAccessAllProtectedInitialized σ.scs c σ.strs = some trs') (hw : StateWf σ)
    (hlc : LocControlled l tgLu tk sc σ) :
    StateWf (setStrs σ trs') ∧ LocControlled l tgLu tk sc (setStrs σ trs') := by
  have hd := (trees_access_all_protected_initialized_same_dom ha).symm
  dsimp only [treesAccessAllProtectedInitialized, setFold] at ha
  generalize he : FoldCode.enumerate FoldCode.code (dom σ.strs).toList = E at ha
  have hsub : E ⊆ FoldCode.enumerate FoldCode.code (dom σ.strs).toList := by
    rw [he]
    exact fun _ h => h
  have hnodup : E.Nodup := by
    rw [← he]
    exact (FoldCode.perm _ _).symm.nodup (Iris.Std.FiniteSet.toList_nodup (m := dom σ.strs))
  clear he
  induction E generalizing trs' with
  | nil => cases ha; exact ⟨hw, hlc⟩
  | cons blk E ih =>
    obtain ⟨_, hnd⟩ := List.nodup_cons.mp hnodup
    rw [List.foldr_cons] at ha
    obtain ⟨mid, hm, ha⟩ := Option.bind_eq_some_iff.mp ha
    let σ₂ := setStrs σ mid
    have hd' := apply_within_trees_same_dom ha
    have htail : E ⊆ FoldCode.enumerate FoldCode.code (dom σ.strs).toList :=
      fun _ h => hsub (.tail _ h)
    obtain ⟨hw₂, hlc₂⟩ := ih mid (hd'.trans hd) hm htail hnd
    have hb : blk ∈ dom mid := by
      rw [hd', hd]
      exact Std.ExtTreeSet.mem_toList.mp ((FoldCode.perm _ _).mem_iff.mp (hsub (.head _)))
    obtain ⟨tr, htr⟩ := Option.isSome_iff_exists.mp (mem_dom.mp hb)
    rw [applyWithinTrees, htr, Option.bind_some] at ha
    obtain ⟨tr', ht', ha⟩ := Option.bind_eq_some_iff.mp ha
    cases ha
    have hps : PS σ₂ (treeGetAllProtectedTagsInitializedLocs c tr) blk := by
      refine ⟨hw₂, ?_⟩
      intro tg L hL
      have he := (tree_all_protected_initialized_exists_node _ _ _ _).mp hL
      obtain ⟨it, hit, htg, hp, hr⟩ := (existsNode_eqv_existential _ _).mp he
      refine ⟨it, ⟨tr, htr, ?_⟩, ⟨c, hp, hact⟩, ?_⟩
      · subst tg
        exact exists_node_to_tree_lookup _ _ (hw₂.treeUnq.1 _ _ htr) hit
      · intro z v hv
        obtain ⟨hi, hn, hac⟩ := (hr _ _).mp hv
        exact ⟨hi, hn, hac.mp⟩
    have hfold :
        (FoldCode.enumerate FoldCode.code (treeGetAllProtectedTagsInitializedLocs c tr).toList).foldr (fun (tg, L) (ts : Option Trees) => ts.bind fun ts₁ =>
      mapFold (fun z v (ts₂ : Option Trees) =>
        ts₂.bind (applyWithinTrees (memoryAccessNonchildrenOnly v σ₂.scs tg (z, 1)) blk))
        (some ts₁) L) (some σ₂.strs) = some (mid.insert blk tr') := by
      erw [TreeBorrows.big_ext σ₂ blk _ _ hb]
      rw [← apply_within_trees_foldr (fun tgL : Tag × GMap Int AccessKind =>
        fun t => mapFold (fun z v (y : Option (Tree Item)) =>
          y.bind (memoryAccessNonchildrenOnly v σ₂.scs tgL.1 (z, 1))) (some t) tgL.2) _ _ _ hb]
      rw [applyWithinTrees, htr, Option.bind_some]
      dsimp only [treeAccessAllProtectedInitialized, setFold] at ht'
      have he :
          (fun (tgL : Tag × GMap Int AccessKind) (y : Option (Tree Item)) => y.bind fun tr =>
            mapFold (fun z v (t : Option (Tree Item)) =>
              t.bind (memoryAccessNonchildrenOnly v σ₂.scs tgL.1 (z, 1))) (some tr) tgL.2) =
          (fun (tg, L) (y : Option (Tree Item)) => y.bind fun tr =>
            mapFold (fun z v (t : Option (Tree Item)) =>
              t.bind (memoryAccessNonchildrenOnly v σ.scs tg (z, 1))) (some tr) L) := by
        funext x y
        cases x
        rfl
      rw [he, ht']
      rfl
    have hl₃ := tree_access_many_loc_controlled_helper_1 _ _ _ _ _ _ _ _ hps hlc₂ hfold
    obtain ⟨hp₃, _⟩ := tree_access_many_state_wf_helper_1 _ _ _ _ _ hps (fun _ h => h) hfold
    exact ⟨hp₃.1, hl₃⟩

@[rocq_alias simuliris.tree_borrows.loc_controlled_laws.loc_controlled_trees_access_all_protected_initialized]
theorem loc_controlled_trees_access_all_protected_initialized (l : Loc) (c : CallId) (sc : Scalar)
    (σ σ' : State) (tgLu : Tag) (tk : TagKind) (hact : c ∈ σ.scs)
    (ha : treesAccessAllProtectedInitialized σ.scs c σ.strs = some σ'.strs)
    (hh : σ.shp = σ'.shp) (hs : σ.scs \ {c} = σ'.scs) (hnc : σ.snc = σ'.snc)
    (hnp : σ.snp = σ'.snp) (hw : StateWf σ)
    (hlc : LocControlled l tgLu tk sc σ) : LocControlled l tgLu tk sc σ' := by
  obtain ⟨_, hl₂⟩ :=
    loc_controlled_trees_access_all_protected_initialized_1 _ _ _ _ _ _ _ hact ha hw hlc
  obtain ⟨shp, trs, scs, snp, snc⟩ := σ'
  dsimp only at hh hs hnc hnp
  subst_vars
  intro hpre
  have hpre₂ : BorStatePre l tgLu tk (setStrs σ trs) := by cases tk <;> exact hpre
  obtain ⟨hpost, hheap⟩ := hl₂ hpre₂
  refine ⟨?_, hheap⟩
  cases tk with
  | pub => exact hpost
  | local_ => exact hpost
  | unq tkk =>
    obtain ⟨it, tr, hit, htr, hi, hown, hothers⟩ := hpost
    refine ⟨it, tr, hit, htr, hi, ?_, ?_⟩
    · intro hf
      apply hown
      intro hperm
      obtain ⟨cc, hp, hc⟩ := hf hperm
      exact ⟨cc, hp, (Iris.Std.LawfulSet.mem_diff.mp hc).1⟩
    · intro other t hl
      specialize hothers _ _ hl
      rcases hr : relDec tr t tgLu with (d|_)|ch <;> rw [hr] at hothers
      · exact hothers
      · apply unq_cousin_mono hothers
        intro hf hperm
        obtain ⟨cc, hp, hc⟩ := hf hperm
        exact ⟨cc, hp, (Iris.Std.LawfulSet.mem_diff.mp hc).1⟩
      · rcases ch with (_|_)|_ <;> exact hothers

@[rocq_alias simuliris.tree_borrows.loc_controlled_laws.loc_controlled_alloc_creates_local]
theorem loc_controlled_alloc_creates_local (l : Loc) (σ σ' : State) (blk : Block) (nt : Tag)
    (sz : Nat) (hh : initMem (freshBlock σ.shp, 0) sz σ.shp = σ'.shp)
    (ht : extendTrees nt blk 0 sz σ.strs = σ'.strs)
    (_hs : σ.scs = σ'.scs) (_hw : StateWf σ) (hb : blk = freshBlock σ.shp) (hl : l.1 = blk)
    (hin : 0 ≤ l.2 ∧ l.2 < sz) : LocControlled l nt .local_ .poison σ' := by
  intro _
  subst blk
  obtain ⟨blk, off⟩ := l
  change blk = freshBlock σ.shp at hl
  subst blk
  have hheap : σ'.shp[(freshBlock σ.shp, off)]? = some .poison := by
    rw [← hh]
    exact initMem_lookup_fresh_poison _ _ _ _ hin
  have hp := init_perms_lookup .active 0 sz off
  have hperms : itemLookup (initialItem nt 0 sz) off = ⟨.init, .active⟩ := by
    dsimp only [itemLookup, initialItem]
    split at hp
    · rename_i p he
      rw [he, Option.getD_some, hp.1]
    · exact (hp ⟨hin.1, by rw [Int.zero_add]; exact hin.2⟩).elim
  refine ⟨⟨_, _, tree_lookup_init_tree nt 0 sz, ?_, ?_, ?_, rfl, ?_⟩, hheap⟩
  · rw [← ht, extendTrees, Std.ExtTreeMap.getElem?_insert_self]
  · exact congrArg LazyPermission.initialized hperms
  · exact congrArg LazyPermission.perm hperms
  · rintro _ t ⟨h, _⟩
    rcases h with h|h|h
    · exact h
    · contradiction
    · contradiction

-- An active item either has an explicit, well-formed entry or would
-- have had Active as its default. The latter is forbidden by ItemWf.
private theorem cousin_cannot_be_active {σ : State} {blk : Block} {tr : Tree Item}
    {tg : Tag} {it : Item} {off : Int} {tkk : TkActivationKind} {P : Prop}
    (hw : StateWf σ) (htr : σ.strs[blk]? = some tr) (hit : TreeLookup tr tg it)
    (h : UnqCousinAt tkk P (itemLookup it off)) : (itemLookup it off).perm ≠ .active := by
  intro ha
  rcases h with hlazy|ho
  case inr => rw [ha] at ho; exact ho
  have hwit := (everyNode_eqv_universal _ _).mp (hw.treeCompat _ _ htr) _
    (tree_lookup_to_exists_node _ _ _ hit)
  unfold itemLookup at ha hlazy
  cases he : it.iperm[off]? with
  | some lp =>
    rw [he, Option.getD_some] at ha hlazy
    have hi := hwit.permsValid _ _ he ha
    rw [hi] at hlazy
    contradiction
  | none =>
    rw [he, Option.getD_none] at ha
    exact hwit.defaultPermValid ha

private theorem own_read_child (ch : ChildRelPos) (p : LazyPermission) (ip : Bool)
    (hn : p.perm ≠ .disabled) : (applyAccessPerm .read (.child ch) ip p).isSome := by
  obtain ⟨ini, perm⟩ := p
  change perm ≠ .disabled at hn
  cases perm <;> try contradiction
  all_goals
    simp only [applyAccessPerm, applyAccessPermInner, requiresInit, Option.bind_some]
    rw [RandomLemmas.most_init_comm]
    simp only [mostInit, if_both_sides_same, Option.bind_some, Option.isSome_some]

private theorem own_read_foreign {σ : State} {blk : Block} {tr : Tree Item} {it : Item}
    (off : Int) (f : ForeignRelPos) (hw : StateWf σ) (htr : σ.strs[blk]? = some tr)
    (hit : TreeLookup tr it.itag it) (hna : (itemLookup it off).perm ≠ .active) :
    (applyAccessPerm .read (.foreign f) (decide (ProtectorIsActive it.iprot σ.scs))
      (itemLookup it off)).isSome := by
  generalize he : itemLookup it off = lp at hna ⊢
  obtain ⟨ini, p⟩ := lp
  change p ≠ .active at hna
  rcases p with _|(_|_)|_|_|_|_
  all_goals first | contradiction | cases ini <;> cases hb : decide (ProtectorIsActive it.iprot σ.scs) <;> try rfl
  have hwtr := hw.treeUnq.1 _ _ htr
  have hu := hwtr _ hit.1
  have hd := (every_child_ParentChildIn _ _ _ hwtr hu).mp (hw.treeNotDisabled _ _ htr it.itag off)
    it hit.2 it.itag hu (.inl rfl)
  have hs := (everyNode_eqv_universal _ _).mp hd it (tree_lookup_to_exists_node _ _ _ hit) rfl
  specialize hs (by rw [he]) (of_decide_eq_true hb)
  rw [he] at hs
  rcases hs with hn|hn
  · exact (hn rfl).elim
  · contradiction

@[rocq_alias simuliris.tree_borrows.loc_controlled_laws.bor_state_own_enables_read]
theorem bor_state_own_enables_read (b : Bool) (range : Range') (σ : State) (blk : Block)
    (tk : TagKind) (tg : Tag) (hw : StateWf σ)
    (hhl : ∀ l, Range'Contains range l → BorStateOwn (blk, l) tg tk σ) (hnn : range.2 ≠ 0) :
    TreesContain tg σ.strs blk ∧ ∃ trs', applyWithinTrees
      (memoryAccessMaybeNonchildrenOnly b .read σ.scs tg range) blk σ.strs = some trs' := by
  have he : ∃ tr, σ.strs[blk]? = some tr ∧ TreeContains tg tr := by
    have hb : Range'Contains range range.1 := by
      exact (show ∀ (x : Int) (n : Nat), n ≠ 0 → x ≤ x ∧ x < x + n from by omega) _ _ hnn
    obtain ⟨_, tr, hl, ht, _⟩ := hhl _ hb
    exact ⟨tr, ht, hl.1⟩
  obtain ⟨tr, htr, hc⟩ := he
  refine ⟨by rw [TreesContain, TreesAtBlock, htr]; exact hc, ?_⟩
  rw [← Option.isSome_iff_exists, applyWithinTrees, htr, Option.bind_some]
  apply is_Some_ignore_bind.mpr
  apply (apply_access_success_condition _ _ _ _
    (maybeNonChildrenOnly b (applyAccessPerm .read))).mp
  rw [everyNode_eqv_universal]
  intro it he
  have hwtr := hw.treeUnq.1 _ _ htr
  have hit := exists_node_to_tree_lookup _ _ hwtr he
  dsimp only [itemApplyAccess, permissionsApplyRange']
  apply is_Some_ignore_bind.mpr
  apply (mem_apply_range'_success_condition _ _ _).mp
  intro off hin
  obtain ⟨ittg, tr', hitg, htr', _, htk⟩ := hhl _ hin
  have het := Option.some.inj (htr.symm.trans htr')
  subst tr'
  change (maybeNonChildrenOnly b (applyAccessPerm .read) (relDec tr tg it.itag)
    (decide (ProtectorIsActive it.iprot σ.scs)) (itemLookup it off)).isSome
  rcases maybe_non_children_only_effect_or_nop b (applyAccessPerm .read) (relDec tr tg it.itag)
    with heq|heq <;> rw [heq]
  case inr => rfl
  rw [rel_dec_flip2]
  have hlocal : tg = it.itag → relDec tr it.itag tg = .child .this := by
    intro he
    subst tg
    exact rel_dec_refl _ _
  rcases hr : relDec tr it.itag tg with (d|_)|(d|_)
  · apply own_read_child
    cases tk with
    | pub | unq =>
      have ho := htk.2 it _ hit
      rw [hr] at ho
      exact ho
    | local_ =>
      have hf := hlocal (htk.2.2 it _ hit)
      rw [hf] at hr
      contradiction
  · apply own_read_foreign off .cousin hw htr hit
    cases tk with
    | pub =>
      have ho := htk.2 it _ hit
      rw [hr] at ho
      exact ho
    | unq =>
      have ho := htk.2 it _ hit
      rw [hr] at ho
      exact cousin_cannot_be_active hw htr hit ho
    | local_ =>
      have hf := hlocal (htk.2.2 it _ hit)
      rw [hf] at hr
      contradiction
  · apply own_read_foreign off (.parent d) hw htr hit
    cases tk with
    | pub =>
      have ho := htk.2 it _ hit
      rw [hr] at ho
      exact ho
    | unq =>
      have hothers := htk.2
      unfold relDec at hr
      split at hr
      case isFalse => contradiction
      rename_i hpc
      split at hr
      · cases hr
      rename_i hnpc
      rcases hpc with heq'|hsp
      · exact (hnpc (.inl heq'.symm)).elim
      obtain ⟨tsw, h1, h2⟩ := immediate_sandwich _ _ _ hwtr (hwtr _ hitg.1) hsp
      have he₀ := contains_child (.inr (Immediate_is_StrictParentChild _ _ _ h1)) hitg.1
      obtain ⟨isw, hsw⟩ := unique_implies_lookup (hwtr _ he₀)
      specialize hothers _ _ hsw
      have hpc' : ParentChildIn tg tsw tr := .inr (Immediate_is_StrictParentChild _ _ _ h1)
      have hn := immediate_parent_not_child _ _ _ (hwtr _ hitg.1) (hwtr _ he₀) h1
      rw [relDec, ite_eq_left hpc', ite_eq_right hn, ite_eq_left h1] at hothers
      intro hact
      have hma := (every_child_ParentChildIn _ _ _ hwtr (hwtr _ hsw.1)).mp
        (hw.treeMoreActive _ _ htr tsw) isw hsw.2 _ (hwtr _ hit.1) h2
      have hp := (everyNode_eqv_universal _ _).mp hma it (tree_lookup_to_exists_node _ _ _ hit)
        rfl off hact
      change (itemLookup isw off).perm = .disabled at hothers
      rw [hothers] at hp
      rcases hp with h|h <;> contradiction
    | local_ =>
      have hf := hlocal (htk.2.2 it _ hit)
      rw [hf] at hr
      cases hr
  · unfold relDec at hr
    split at hr
    case isFalse => contradiction
    rename_i hpc
    split at hr
    case isFalse => cases hr
    rename_i hpc'
    have ht := mutual_parent_child_implies_equal hit.1 hitg.1 hpc' hpc
    subst tg
    have heit := RandomLemmas.tree_lookup_unique _ _ _ _ hit hitg
    subst ittg
    apply own_read_child
    cases tk with
    | pub | local_ =>
      have hsame := htk.1
      dsimp only at hsame
      rw [hsame]
      decide
    | unq =>
      have hsame := htk.1
      dsimp only at hsame
      intro hd
      rw [hd] at hsame
      exact hsame (fun hf => by contradiction)

@[rocq_alias simuliris.tree_borrows.loc_controlled_laws.asymmetric_read_prot_pre_from_bor_state_own]
theorem asymmetric_read_prot_pre_from_bor_state_own (σ : State) (blk : Block)
    (tr : Tree Item) (tg : Tag) (range : Range') (it : Item) (tk : TagKind) (hw : StateWf σ)
    (htr : σ.strs[blk]? = some tr) (hit : TreeLookup tr tg it)
    (hhl : ∀ off, Range'Contains range off → BorStateOwnOn (blk, off) tg tk σ it tr) :
    TreeEqualAsymmetricReadPreProtected tr range it tg (match tk with | .pub => false | _ => true) := by
  intro off hoff
  obtain ⟨hi, hown⟩ := hhl off hoff
  dsimp only at hi hown ⊢
  refine ⟨hi, ?_⟩
  have hinit : ∀ t other d, TreeLookup tr t other → relDec tr t tg = .foreign (.parent d) →
      (itemLookup other off).initialized = .init := by
    intro t other d hl hr
    have hpmi := hw.treeMoreInit _ _ htr t
    unfold relDec at hr
    split at hr
    · contradiction
    split at hr
    case isFalse => cases hr
    rename_i hpc
    have hwtr := hw.treeUnq.1 _ _ htr
    have he := (every_child_ParentChildIn _ _ _ hwtr (hwtr _ hl.1)).mp hpmi
      other hl.2 _ (hwtr _ hit.1) hpc
    exact (everyNode_eqv_universal _ _).mp he it (tree_lookup_to_exists_node _ _ _ hit)
      (tree_lookup_correct_tag hit) off hi
  cases tk with
  | pub =>
    obtain ⟨hf, hothers⟩ := hown
    rw [hf]
    refine ⟨by decide, by decide, ?_⟩
    intro t other hl
    specialize hothers _ _ hl
    dsimp only
    specialize hinit t other
    rcases hr : relDec tr t tg with (d|_)|(d|_)
    all_goals rw [hr] at hothers
    · exact ⟨⟨hinit _ hl hr, hothers⟩, rfl, fun _ he => by cases he⟩
    · exact ⟨hothers, rfl, fun _ he => by cases he⟩
    · exact ⟨trivial, rfl, fun _ _ => hothers⟩
    · exact ⟨trivial, rfl, fun _ he => by cases he⟩
  | unq tkk =>
    obtain ⟨hnd, hothers⟩ := hown
    refine ⟨?_, ?_, ?_⟩
    · intro hd
      rw [hd] at hnd
      exact hnd (fun hf => by contradiction)
    · intro hc
      rw [hc] at hnd
      exact hnd (fun hf => by contradiction)
    intro t other hl
    specialize hothers _ _ hl
    dsimp only
    specialize hinit t other
    rcases hr : relDec tr t tg with (d|_)|((_|_)|_)
    all_goals rw [hr] at hothers
    · exact ⟨⟨hinit _ hl hr, hothers⟩, fun he => by cases he⟩
    · exact ⟨cousin_cannot_be_active hw htr hl hothers, fun he => by cases he⟩
    · exact ⟨trivial, fun _ => hothers⟩
    · exact ⟨trivial, fun he => by cases he⟩
    · exact ⟨trivial, fun he => by cases he⟩
  | local_ =>
    obtain ⟨ha, _, hothers⟩ := hown
    rw [ha]
    refine ⟨by decide, by decide, ?_⟩
    intro t other hl
    specialize hothers _ _ hl
    subst t
    dsimp only
    rw [rel_dec_refl]
    exact ⟨trivial, fun he => by cases he⟩

@[rocq_alias simuliris.tree_borrows.loc_controlled_laws.source_only_read_pre_from_bor_state_own]
theorem source_only_read_pre_from_bor_state_own (σ : State) (blk : Block)
    (tr : Tree Item) (tg : Tag) (range : Range') (it : Item) (tk : TagKind) (hw : StateWf σ)
    (htr : σ.strs[blk]? = some tr) (hit : TreeLookup tr tg it)
    (hhl : ∀ off, Range'Contains range off → BorStateOwnOn (blk, off) tg tk σ it tr) :
    TreeEqualAsymmetricReadPreSource tr range it tg := by
  have hp := asymmetric_read_prot_pre_from_bor_state_own _ _ _ _ _ _ _ hw htr hit hhl
  intro off hoff
  obtain ⟨hi, hd, _, ho⟩ := hp off hoff
  refine ⟨hi, hd, ?_⟩
  intro t other hl
  obtain ⟨hr, _⟩ := ho t other hl
  have hwit := (everyNode_eqv_universal _ _).mp (hw.treeCompat _ _ htr) _
    (tree_lookup_to_exists_node _ _ _ hl)
  dsimp only at hr ⊢
  rcases he : relDec tr t tg with (d|_)|(d|_) <;> rw [he] at hr
  · exact hr
  · exact item_wf_item_lookup_active _ _ _ _ hwit
  · exact item_wf_item_lookup_active _ _ _ _ hwit
  · trivial

private theorem reservedIM_unprotected {σ : State} {blk : Block} {tr : Tree Item} {tg : Tag}
    {it : Item} {off : Int} (hw : StateWf σ) (htr : σ.strs[blk]? = some tr) (hit : TreeLookup tr tg it)
    (him : (itemLookup it off).perm = .reservedIM) : ¬ ProtectorIsActive it.iprot σ.scs := by
  rintro ⟨c, hc, _⟩
  have hh := hw.treeCompat _ _ htr
  unfold TreeItemsCompatNexts at hh
  rw [every_node_iff_every_lookup (fun x hx => unique_lookup _ _ (hw.treeUnq.1 _ _ htr x hx))] at hh
  apply (hh _ _ hit).permsReservedIMProtected _ off him
  unfold ProtectorIsForCall at hc
  cases he : it.iprot with
  | none => rw [he] at hc; contradiction
  | some => rfl

private theorem write_foreign_succeeds {p : LazyPermission} {f : ForeignRelPos} {active : Prop}
    [Decidable active] (hn : p.initialized = .init → p.perm ≠ .cell → active → False) :
    (applyAccessPerm .write (.foreign f) (decide active) p).isSome := by
  rcases p with ⟨_|_, _|_|_|_|_|_⟩ <;> cases hb : decide active <;> try rfl
  all_goals exact (hn rfl (by intro h; cases h) (of_decide_eq_true hb)).elim

@[rocq_alias simuliris.tree_borrows.loc_controlled_laws.bor_state_own_unq_act_enables_write]
theorem bor_state_own_unq_act_enables_write (b : Bool) (range : Range') (σ : State) (blk : Block)
    (tg : Tag) (itAcc : Item) (hw : StateWf σ)
    (hhl : ∀ l, Range'Contains range l → BorStateOwn (blk, l) tg (.unq .act) σ)
    (hlu : TreesLookup σ.strs blk tg itAcc) (hprot : ProtectorIsActive itAcc.iprot σ.scs) :
    ∃ trs', applyWithinTrees (memoryAccessMaybeNonchildrenOnly b .write σ.scs tg range)
      blk σ.strs = some trs' := by
  obtain ⟨tr, htr, hitacc⟩ := hlu
  rw [← Option.isSome_iff_exists, applyWithinTrees, htr, Option.bind_some]
  apply is_Some_ignore_bind.mpr
  apply (apply_access_success_condition _ _ _ _
    (maybeNonChildrenOnly b (applyAccessPerm .write))).mp
  rw [everyNode_eqv_universal]
  intro it he
  have hwtr := hw.treeUnq.1 _ _ htr
  have hit := exists_node_to_tree_lookup _ _ hwtr he
  dsimp only [itemApplyAccess, permissionsApplyRange']
  apply is_Some_ignore_bind.mpr
  apply (mem_apply_range'_success_condition _ _ _).mp
  intro off hin
  obtain ⟨ittg, tr', hitg, htr', hi, htk⟩ := hhl _ hin
  have het := Option.some.inj (htr.symm.trans htr')
  subst tr'
  have heit := RandomLemmas.tree_lookup_unique _ _ _ _ hitacc hitg
  subst ittg
  change (maybeNonChildrenOnly b (applyAccessPerm .write) (relDec tr tg it.itag)
    (decide (ProtectorIsActive it.iprot σ.scs)) (itemLookup it off)).isSome
  rcases maybe_non_children_only_effect_or_nop b (applyAccessPerm .write) (relDec tr tg it.itag)
    with heq|heq <;> rw [heq]
  case inr => rfl
  rw [rel_dec_flip2]
  have _hlocal : tg = it.itag → relDec tr it.itag tg = .child .this := by
    intro he
    subst tg
    exact rel_dec_refl _ _

  obtain ⟨hsame, hothers⟩ := htk
  dsimp only at hsame hothers
  have ha : (itemLookup itAcc off).perm = .active := by
    specialize hsame (fun _ => hprot)
    cases hp : (itemLookup itAcc off).perm <;> rw [hp] at hsame <;> first | rfl | contradiction
  rcases hr : relDec tr it.itag tg with (d|_)|(d|_)
  · have hp : (itemLookup it off).perm = .active ∨ (itemLookup it off).perm = .cell := by
      have hma := hw.treeMoreActive _ _ htr it.itag
      unfold relDec at hr
      split at hr
      · contradiction
      split at hr
      case isFalse => cases hr
      rename_i hpc
      have hm := (every_child_ParentChildIn _ _ _ hwtr (hwtr _ hit.1)).mp hma
        it hit.2 _ (hwtr _ hitacc.1) hpc
      exact (everyNode_eqv_universal _ _).mp hm _ (tree_lookup_to_exists_node _ _ _ hitacc)
        (tree_lookup_correct_tag hitacc) off ha
    generalize itemLookup it off = p at hp ⊢
    obtain ⟨ini, perm⟩ := p
    change perm = .active ∨ perm = .cell at hp
    rcases hp with rfl|rfl <;> cases ini <;> cases decide (ProtectorIsActive it.iprot σ.scs) <;> rfl
  · specialize hothers _ _ hit
    rw [hr] at hothers
    rcases hothers with hlazy|ho
    · apply write_foreign_succeeds (f := .cousin)
      intro hi'
      rw [hi'] at hlazy
      contradiction
    cases hp : (itemLookup it off).perm with
    | cell =>
      apply write_foreign_succeeds (f := .cousin)
      exact fun _ hn _ => hn hp
    | reserved _ | frozen =>
      rw [hp] at ho
      rcases ho with heq|hn
      · contradiction
      · exact (hn (fun _ => hprot)).elim
    | reservedIM =>
      have hn := reservedIM_unprotected hw htr hit hp
      rw [decide_eq_false hn]
      dsimp only [applyAccessPerm]
      rw [hp]
      cases (itemLookup it off).initialized <;> rfl
    | active =>
      rw [hp] at ho
      exact False.elim ho
    | disabled =>
      dsimp only [applyAccessPerm]
      rw [hp, RandomLemmas.most_init_comm]
      cases hi' : (itemLookup it off).initialized
      · have hn : ¬ ProtectorIsActive it.iprot σ.scs := by
          intro hp'
          have hu := hwtr _ hit.1
          have hd := (every_child_ParentChildIn _ _ _ hwtr hu).mp
            (hw.treeNotDisabled _ _ htr it.itag off) it hit.2 _ hu (.inl rfl)
          have hs := (everyNode_eqv_universal _ _).mp hd it (tree_lookup_to_exists_node _ _ _ hit)
            rfl hi' hp'
          rw [hp] at hs
          rcases hs with hn|hn
          · exact hn rfl
          · contradiction
        rw [decide_eq_false hn]
        rfl
      · rfl
  · apply write_foreign_succeeds (f := .parent d)
    have hn : (itemLookup it off).initialized = .init → (itemLookup it off).perm ≠ .cell →
        ProtectorIsActive it.iprot σ.scs → False := by
      have _ho := hothers _ _ hit
      unfold relDec at hr
      split at hr
      case isFalse => contradiction
      rename_i hpc
      split at hr
      · cases hr
      rename_i hnpc
      rcases hpc with heq'|hsp
      · exact (hnpc (.inl heq'.symm)).elim
      obtain ⟨tsw, h1, h2⟩ := immediate_sandwich _ _ _ hwtr (hwtr _ hitg.1) hsp
      have he₀ := contains_child (.inr (Immediate_is_StrictParentChild _ _ _ h1)) hitg.1
      obtain ⟨isw, hsw⟩ := unique_implies_lookup (hwtr _ he₀)
      specialize hothers _ _ hsw
      have hpc' : ParentChildIn tg tsw tr := .inr (Immediate_is_StrictParentChild _ _ _ h1)
      have hn := immediate_parent_not_child _ _ _ (hwtr _ hitg.1) (hwtr _ he₀) h1
      rw [relDec, ite_eq_left hpc', ite_eq_right hn, ite_eq_left h1] at hothers
      intro hi' hnc hp
      have hd := (every_child_ParentChildIn _ _ _ hwtr (hwtr _ hsw.1)).mp
        (hw.treeNotDisabled _ _ htr tsw off) isw hsw.2 _ (hwtr _ hit.1) h2
      have hs := (everyNode_eqv_universal _ _).mp hd it (tree_lookup_to_exists_node _ _ _ hit)
        rfl hi' hp
      exact hs.elim (fun h => h hothers) hnc
    exact hn
  · unfold relDec at hr
    split at hr
    case isFalse => contradiction
    rename_i hpc
    split at hr
    case isFalse => cases hr
    rename_i hpc'
    have ht := mutual_parent_child_implies_equal hit.1 hitg.1 hpc' hpc
    subst tg
    have heq' := RandomLemmas.tree_lookup_unique _ _ _ _ hit hitacc
    subst itAcc
    have ha' : (itemLookup it off).perm = .active := by
      specialize hsame (fun _ => hprot)
      cases hp : (itemLookup it off).perm <;> rw [hp] at hsame <;> first | rfl | contradiction
    simp only [relPosInv, applyAccessPerm, applyAccessPermInner, ha', requiresInit, Option.bind_some]
    rw [RandomLemmas.most_init_comm]
    simp only [mostInit, if_both_sides_same, Option.bind_some, Option.isSome_some]

@[rocq_alias simuliris.tree_borrows.loc_controlled_laws.asymmetric_write_prot_pre_from_bor_state_own_unq]
theorem asymmetric_write_prot_pre_from_bor_state_own_unq (σ : State) (blk : Block)
    (tr : Tree Item) (tg : Tag) (range : Range') (it : Item) (hw : StateWf σ)
    (htr : σ.strs[blk]? = some tr) (hit : TreeLookup tr tg it)
    (hp : ProtectorIsActive it.iprot σ.scs)
    (hhl : ∀ off, Range'Contains range off → BorStateOwnOn (blk, off) tg (.unq .act) σ it tr) :
    TreeEqualAsymmetricWritePreProtected σ.scs tr range it tg := by
  intro off hoff
  obtain ⟨hi, hown, hothers⟩ := hhl off hoff
  dsimp only at hi hown hothers ⊢
  refine ⟨hi, ?_⟩
  specialize hown (fun _ => hp)
  have ha : (itemLookup it off).perm = .active := by
    cases hq : (itemLookup it off).perm <;> rw [hq] at hown <;> first | rfl | contradiction
  refine ⟨ha, ?_⟩
  intro t other hl
  specialize hothers _ _ hl
  rcases hr : relDec tr t tg with (d|_)|((_|_)|_)
  all_goals rw [hr] at hothers
  · have hmi := hw.treeMoreInit _ _ htr t
    have hma := hw.treeMoreActive _ _ htr t
    unfold relDec at hr
    split at hr
    · contradiction
    split at hr
    case isFalse => cases hr
    rename_i hpc
    have hwtr := hw.treeUnq.1 _ _ htr
    have hmi' := (every_child_ParentChildIn _ _ _ hwtr (hwtr _ hl.1)).mp hmi
      other hl.2 _ (hwtr _ hit.1) hpc
    have hma' := (every_child_ParentChildIn _ _ _ hwtr (hwtr _ hl.1)).mp hma
      other hl.2 _ (hwtr _ hit.1) hpc
    have he := tree_lookup_to_exists_node _ _ _ hit
    exact ⟨(everyNode_eqv_universal _ _).mp hmi' it he (tree_lookup_correct_tag hit) off hi,
      (everyNode_eqv_universal _ _).mp hma' it he (tree_lookup_correct_tag hit) off ha⟩
  · cases hq : (itemLookup other off).perm with
    | cell | disabled => trivial
    | reservedIM => exact reservedIM_unprotected hw htr hl hq
    | active =>
      rcases hothers with h|h
      · exact h
      rw [hq] at h
      exact False.elim h
    | reserved _ | frozen =>
      rcases hothers with h|h
      · exact h
      rw [hq] at h
      rcases h with he|hn
      · contradiction
      · exact (hn (fun _ => hp)).elim
  · exact hothers
  · trivial
  · trivial

@[rocq_alias simuliris.tree_borrows.loc_controlled_laws.bor_state_own_on_not_reservedim]
theorem bor_state_own_on_not_reservedim (σ : State) (blk : Block) (tr : Tree Item) (tg : Tag)
    (it : Item) (tk : TagKind) (l : Int) (sc : Scalar) (_hw : StateWf σ)
    (htr : σ.strs[blk]? = some tr) (hit : TreeLookup tr tg it)
    (him : (itemLookup it l).perm = .reservedIM)
    (hlc : LocControlled (blk, l) tg tk sc σ) : False := by
  have hpre : BorStatePre (blk, l) tg tk σ := by
    cases tk with
    | pub | unq =>
      refine ⟨it, ⟨tr, htr, hit⟩, ?_⟩
      dsimp only
      rw [him]
      intro _
      decide
    | local_ => trivial
  obtain ⟨⟨it₁, tr₁, hit₁, ht₁, _, hown⟩, _⟩ := hlc hpre
  have he := Option.some.inj (ht₁.symm.trans htr)
  subst tr₁
  have he' := RandomLemmas.tree_lookup_unique _ _ _ _ hit₁ hit
  subst it₁
  cases tk with
  | pub | local_ =>
    have hp := hown.1
    dsimp only at hp
    rw [him] at hp
    contradiction
  | unq =>
    have hp := hown.1
    dsimp only at hp
    rw [him] at hp
    exact hp (fun h => by contradiction)

@[rocq_alias simuliris.tree_borrows.loc_controlled_laws.bor_state_own_no_active_child]
theorem bor_state_own_no_active_child (σ : State) (blk : Block) (tr : Tree Item) (sc : Scalar)
    (tg : Tag) (tk : TagKind) (l : Int) (hw : StateWf σ)
    (htr : σ.strs[blk]? = some tr) (hc : TreeContains tg tr)
    (hlc : LocControlled (blk, l) tg tk sc σ) (ha : ActiveChild σ.scs tr tg l) : False := by
  obtain ⟨ita, d, hita, hr, haa, _⟩ := ha
  have hwtr := hw.treeUnq.1 _ _ htr
  obtain ⟨it, hitg⟩ := unique_implies_lookup (hwtr _ hc)
  have hpre : BorStatePre (blk, l) tg tk σ := by
    have hma := hw.treeMoreActive _ _ htr tg
    unfold relDec at hr
    split at hr
    case isFalse => contradiction
    rename_i hpc
    have hp := (every_child_ParentChildIn _ _ _ hwtr (hwtr _ hitg.1)).mp hma
      it hitg.2 _ (hwtr _ hita.1) hpc
    have hm := (everyNode_eqv_universal _ _).mp hp ita (tree_lookup_to_exists_node _ _ _ hita)
      rfl l (by rw [haa])
    cases tk with
    | pub | unq =>
      refine ⟨it, ⟨tr, htr, hitg⟩, ?_⟩
      dsimp only
      rcases hm with h|h <;> rw [h] <;> intro _ <;> decide
    | local_ => trivial
  obtain ⟨⟨it₁, tr₁, hit₁, ht₁, _, hown⟩, _⟩ := hlc hpre
  have he := Option.some.inj (ht₁.symm.trans htr)
  subst tr₁
  have he' := RandomLemmas.tree_lookup_unique _ _ _ _ hit₁ hitg
  subst it₁
  cases tk with
  | pub =>
    have ho := hown.2 _ _ hita
    dsimp only at ho
    rw [hr, haa] at ho
    exact ho rfl
  | unq =>
    have hothers := hown.2
    unfold relDec at hr
    split at hr
    case isFalse => contradiction
    rename_i hpc
    split at hr
    · cases hr
    rename_i hnpc
    rcases hpc with heq'|hsp
    · exact (hnpc (.inl heq'.symm)).elim
    obtain ⟨tsw, h1, h2⟩ := immediate_sandwich _ _ _ hwtr (hwtr _ hitg.1) hsp
    have he₀ := contains_child (.inr (Immediate_is_StrictParentChild _ _ _ h1)) hitg.1
    obtain ⟨isw, hsw⟩ := unique_implies_lookup (hwtr _ he₀)
    specialize hothers _ _ hsw
    have hpc' : ParentChildIn tg tsw tr := .inr (Immediate_is_StrictParentChild _ _ _ h1)
    have hn := immediate_parent_not_child _ _ _ (hwtr _ hitg.1) (hwtr _ he₀) h1
    rw [relDec, ite_eq_left hpc', ite_eq_right hn, ite_eq_left h1] at hothers
    have hma := hw.treeMoreActive _ _ htr tsw
    have hm := (every_child_ParentChildIn _ _ _ hwtr (hwtr _ hsw.1)).mp hma
      isw hsw.2 _ (hwtr _ hita.1) h2
    have hp := (everyNode_eqv_universal _ _).mp hm ita (tree_lookup_to_exists_node _ _ _ hita)
      rfl l (by rw [haa])
    change (itemLookup isw l).perm = .disabled at hothers
    rw [hothers] at hp
    rcases hp with h|h <;> contradiction
  | local_ =>
    have ht := hown.2.2 _ _ hita
    subst tg
    rw [rel_dec_refl] at hr
    cases hr

end Simuliris.TreeBorrows
