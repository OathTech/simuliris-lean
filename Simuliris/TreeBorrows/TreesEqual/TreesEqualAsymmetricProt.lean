/-
Copyright (c) Iris developers and Simuliris developers
Released under the BSD 3-Clause license as described in LICENSE.
Port of simuliris/theories/tree_borrows/trees_equal/trees_equal_asymmetric_prot.v at 669e5f6.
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

/-! Protected accesses on one side of the tree relation. -/

@[expose] public section

namespace Simuliris.TreeBorrows

open Stdpp GMap
variable (C : CallIdSet)

private theorem asymmetric_sandwich {tr : Tree Item} {acc tg : Tag} {it : Item} {i : Immediacy}
    (hu : ∀ t, TreeContains t tr → TreeUnique t tr) (hl : TreeLookup tr acc it)
    (hr : relDec tr acc tg = .foreign (.parent i)) :
    ∃ w, TreeContains w tr ∧ relDec tr w acc = .child (.strict .immediate) ∧
      ParentChildIn w tg tr := by
  unfold relDec at hr
  split at hr
  · cases hr
  next hnot =>
    split at hr
    next hpar =>
      rcases hpar with he|hsp
      · exact False.elim (hnot (.inl he.symm))
      obtain ⟨w, him, hpc⟩ := immediate_sandwich tr acc tg hu (hu _ hl.1) hsp
      have hac : ParentChildIn acc w tr := .inr (Immediate_is_StrictParentChild _ _ _ him)
      have hw := contains_child hac hl.1
      have hn := immediate_parent_not_child _ _ _ (hu _ hl.1) (hu _ hw) him
      exact ⟨w, hw, by rw [relDec, ite_eq_left hac, ite_eq_right hn, ite_eq_left him], hpc⟩
    · cases hr

private theorem asymmetric_self {tr : Tree Item} {acc tg : Tag} {it i : Item}
    (hl : TreeLookup tr acc it) (hi : TreeLookup tr tg i)
    (hr : relDec tr acc tg = .child .this) : it = i := by
  have he : tg = acc := by
    unfold relDec at hr
    split at hr
    · split at hr
      · exact mutual_parent_child_implies_equal hl.1 hi.1 ‹_› ‹_›
      · cases hr
    · cases hr
  subst tg
  exact tree_determined_unify hl.1 hl.2 hi.2

private theorem asymmetric_disabled {tr tr' : Tree Item} {acc tg w : Tag} {r : Range'}
    {z : Loc'} {k : AccessKind} {iw : Item}
    (ha : treeApplyAccess (applyAccessPerm k) C acc r tr = some tr')
    (hz : Range'Contains r z) (hw : TreeLookup tr w iw)
    (hr : relDec tr w acc = .child (.strict .immediate)) (hp : ParentChildIn w tg tr)
    (hd : (itemLookup iw z).perm = .disabled)
    (dis : ∀ tr₀ prot p, LazyPermission.perm p = .disabled → IsDisabled C tr₀ w z p prot) :
    DisabledInPractice C tr tg w z ∧ DisabledInPractice C tr' tg w z := by
  obtain ⟨iw', hs, hw'⟩ := apply_access_spec_per_node hw.1 hw.2 ha
  obtain ⟨pos, hpos⟩ : ∃ pos, relDec tr tg w = .child pos := by
    rw [relDec, ite_eq_left hp]
    exact ⟨_, rfl⟩
  refine ⟨.parent _ _ hpos hw (dis _ _ _ hd),
    .parent _ _ ((access_same_rel_dec ha tg w).symm.trans hpos) hw' (dis _ _ _ ?_)⟩
  dsimp only [itemApplyAccess, permissionsApplyRange'] at hs
  obtain ⟨ps, hps, hs⟩ := Option.bind_eq_some_iff.mp hs.symm
  cases hs
  have spec := mem_apply_range'_spec _ _ z _ _ hps
  rw [ite_eq_left hz] at spec
  obtain ⟨p, hv, he⟩ := spec
  change applyAccessPerm k (relDec tr acc iw.itag) (decide (ProtectorIsActive iw.iprot C))
      (itemLookup iw z) = some p at he
  rw [tree_lookup_correct_tag hw, rel_dec_flip2, hr] at he
  dsimp only [applyAccessPerm] at he
  rw [RandomLemmas.most_init_comm] at he
  dsimp only [itemLookup]
  rw [hv, Option.getD_some]
  rcases hpp : itemLookup iw z with ⟨ini, perm⟩
  rw [hpp] at he hd
  dsimp only at hd
  subst perm
  cases k <;> cases ini <;> cases hpro : decide (ProtectorIsActive iw.iprot C) <;>
    rw [hpro] at he <;> cases he <;> rfl

private theorem asymmetric_frozen {tr tr' : Tree Item} {acc tg : Tag} {r : Range'}
    {z : Loc'} {it : Item} {i : Immediacy}
    (ha : treeApplyAccess (applyAccessPerm .read) C acc r tr = some tr')
    (hz : Range'Contains r z) (hl : TreeLookup tr acc it)
    (hr : relDec tr acc tg = .foreign (.parent i))
    (hini : (itemLookup it z).initialized = .init) (hf : (itemLookup it z).perm = .frozen)
    (d : Direction) :
    FrozenInPractice (match d with | .forwards => tr | _ => tr') tg acc z := by
  obtain ⟨it', hs, hl'⟩ := apply_access_spec_per_node hl.1 hl.2 ha
  dsimp only [itemApplyAccess, permissionsApplyRange'] at hs
  obtain ⟨ps, hps, hs⟩ := Option.bind_eq_some_iff.mp hs.symm
  cases hs
  have spec := mem_apply_range'_spec _ _ z _ _ hps
  rw [ite_eq_left hz] at spec
  obtain ⟨p, hv, he⟩ := spec
  change applyAccessPerm .read (relDec tr acc it.itag) (decide (ProtectorIsActive it.iprot C))
      (itemLookup it z) = some p at he
  rw [tree_lookup_correct_tag hl, rel_dec_refl] at he
  dsimp only [applyAccessPerm] at he
  rw [RandomLemmas.most_init_comm] at he
  have hpos : relDec tr tg acc = .child (.strict i) := by rw [rel_dec_flip2, hr]; rfl
  cases d
  · exact ⟨_, _, hpos, hl, hf, hini⟩
  · refine ⟨_, _, (access_same_rel_dec ha tg acc).symm.trans hpos, hl', ?_, ?_⟩
    all_goals
      rcases hpp : itemLookup it z with ⟨ini, perm⟩
      rw [hpp] at he hini hf
      dsimp only at hini hf
      subst perm ini
      cases hpro : decide (ProtectorIsActive it.iprot C) <;>
        rw [hpro] at he <;> cases he <;> dsimp only [itemLookup] <;> rw [hv] <;> rfl

@[rocq_alias simuliris.tree_borrows.trees_equal.trees_equal_asymmetric_prot.tree_equal_asymmetric_read_protected]
theorem tree_equal_asymmetric_read_protected {d : Direction} {tr tr' : Tree Item}
    {acc : Tag} {r : Range'} {it : Item} (mode : Bool)
    (hu : ∀ tg, TreeContains tg tr → TreeUnique tg tr)
    (hl : TreeLookup tr acc it) (hp : ProtectorIsActive it.iprot C)
    (hpre : TreeEqualAsymmetricReadPreProtected tr r it acc mode)
    (ha : memoryAccess .read C acc r tr = some tr') : TreeEqual C d tr tr' := by
  change treeApplyAccess (applyAccessPerm .read) C acc r tr = some tr' at ha
  refine ⟨fun _ => access_preserves_tags ha, access_same_rel_dec ha, ?_⟩
  intro tg e
  obtain ⟨i, hi⟩ := unique_implies_lookup (hu _ e)
  have hu' := (tree_apply_access_preserve_unique ha).mp (hu _ e)
  obtain ⟨i', hs, hi'⟩ := apply_access_spec_per_node hi.1 hi.2 ha
  refine ⟨_, _, hi, hi', ?_⟩
  intro z
  refine ⟨(item_apply_access_preserves_metadata _ _ hs.symm).2.1, ?_⟩
  dsimp only [itemApplyAccess, permissionsApplyRange'] at hs
  obtain ⟨ps, hps, hs⟩ := Option.bind_eq_some_iff.mp hs.symm
  cases hs
  have spec := mem_apply_range'_spec _ _ z _ _ hps
  have htg := tree_determined_specifies_tag _ _ _ hi.1 hi.2
  have hacc := tree_determined_specifies_tag _ _ _ hl.1 hl.2
  subst tg acc
  split at spec
  case isFalse =>
    dsimp only [itemLookup]
    rw [spec]
    exact .refl _
  next hz =>
    obtain ⟨hini, hnd, hnc, hall⟩ := hpre z hz
    obtain ⟨p, hv, he⟩ := spec
    have ho := hall _ _ hi
    dsimp only at ho
    change applyAccessPerm .read (relDec tr it.itag i.itag) (decide (ProtectorIsActive i.iprot C))
        (itemLookup i z) = some p at he
    change PermEqUpToC C tr tr' i.itag z i.iprot d (itemLookup i z)
        (ps[z]?.getD ⟨.lazy, i.initp⟩)
    rw [hv, Option.getD_some]
    dsimp only [applyAccessPerm] at he
    obtain ⟨tmp, hinner, hval⟩ := Option.bind_eq_some_iff.mp he
    obtain ⟨validated, hcheck, hres⟩ := Option.bind_eq_some_iff.mp hval
    rw [← Option.some.inj hres]
    rw [rel_dec_flip2] at ho
    rcases hr : relDec tr it.itag i.itag with (j|_)|(j|_) <;>
      rw [hr] at hinner hcheck ho <;> dsimp only [relPosInv] at ho
    · cases mode
      case true =>
        obtain ⟨w, hw, hwa, hwt⟩ := asymmetric_sandwich hu hl hr
        obtain ⟨iw, hw'⟩ := unique_implies_lookup (hu _ hw)
        have hd := (hall w iw hw').2 hwa
        obtain ⟨hd₁, hd₂⟩ := asymmetric_disabled C ha hz hw' hwa hwt hd (by
          rintro tr₀ prot ⟨(_|_), perm⟩ heq <;> dsimp only at heq <;> subst perm
          · exact .init _
          · exact .pseudo _ _ (.disabled _))
        rw [RandomLemmas.most_init_comm] at hcheck ⊢
        refine .disabledParent w _ _ hd₁ hd₂ rfl ?_
        rcases hpp : itemLookup i z with ⟨(_|_), _|(_|_)|_|_|_|_⟩ <;>
          rw [hpp] at hinner hcheck <;> cases hpro : decide (ProtectorIsActive i.iprot C) <;>
          rw [hpro] at hinner hcheck <;> cases hinner <;> cases hcheck <;>
          first | rfl | constructor <;> intro h <;> cases h
      case false =>
        rw [RandomLemmas.most_init_comm] at hcheck ⊢
        have hf := ho.2.1
        have hn := ho.2.2 j rfl
        rcases hpp : itemLookup i z with ⟨ini, _|confl|_|_|_|_⟩ <;> rw [hpp] at hinner hcheck hn
        case active => exact False.elim (hn rfl)
        case reserved =>
          have hfr := asymmetric_frozen C ha hz hl hr hini hf d
          cases ini <;> cases confl <;> cases hpro : decide (ProtectorIsActive i.iprot C) <;>
            rw [hpro] at hinner hcheck <;> cases hinner <;> cases hcheck <;> exact .frozenParent _ _ _ _ hfr
        all_goals
          cases ini <;> cases hpro : decide (ProtectorIsActive i.iprot C) <;>
            rw [hpro] at hinner hcheck <;> cases hinner <;> cases hcheck <;> exact .refl _
    · rw [RandomLemmas.most_init_comm] at hcheck ⊢
      have hn := ho.1
      rcases hpp : itemLookup i z with ⟨(_|_), _|(_|_)|_|_|_|_⟩ <;> rw [hpp] at hinner hcheck hn
      all_goals try exact False.elim (hn rfl)
      all_goals
        cases hpro : decide (ProtectorIsActive i.iprot C) <;>
          rw [hpro] at hinner hcheck <;> cases hinner <;> cases hcheck
      all_goals try exact .refl _
      all_goals
        exact .pseudo _ _ _ (of_decide_eq_true hpro)
          (.cousinInit _ _ (by rw [rel_dec_flip2, hr]; rfl) hl hp hnd hini hnc) .conflicted
    · obtain ⟨hinit, _⟩ := ho.1
      rcases hpp : itemLookup i z with ⟨ini, perm⟩
      rw [hpp] at hinner hcheck hinit
      dsimp only at hinit
      subst ini
      cases perm <;> cases hpro : decide (ProtectorIsActive i.iprot C) <;>
        rw [hpro] at hinner hcheck <;> cases hinner <;> cases hcheck <;> exact .refl _
    · have heq := asymmetric_self hl hi hr
      subst i
      rw [decide_eq_true hp] at hinner hcheck
      rcases hpp : itemLookup it z with ⟨ini, perm⟩
      rw [hpp] at hinner hcheck hini
      dsimp only at hini
      subst ini
      cases perm <;> cases hinner <;> cases hcheck <;> exact .refl _

@[rocq_alias simuliris.tree_borrows.trees_equal.trees_equal_asymmetric_prot.disabled_is_disabled]
theorem disabled_is_disabled (tr : Tree Item) (tg : Tag) (z : Loc') (prot : Option Protector)
    (p : LazyPermission) (hd : p.perm = .disabled) : IsDisabled C tr tg z p prot := by
  rcases p with ⟨(_|_), perm⟩ <;> dsimp only at hd <;> subst perm
  · exact .init _
  · exact .pseudo _ _ (.disabled _)

@[rocq_alias simuliris.tree_borrows.trees_equal.trees_equal_asymmetric_prot.tree_equal_asymmetric_write_protected]
theorem tree_equal_asymmetric_write_protected {d : Direction} {tr tr' : Tree Item}
    {acc : Tag} {r : Range'} {it : Item}
    (hu : ∀ tg, TreeContains tg tr → TreeUnique tg tr)
    (hl : TreeLookup tr acc it) (hp : ProtectorIsActive it.iprot C)
    (hpre : TreeEqualAsymmetricWritePreProtected C tr r it acc)
    (ha : memoryAccess .write C acc r tr = some tr') : TreeEqual C d tr tr' := by
  change treeApplyAccess (applyAccessPerm .write) C acc r tr = some tr' at ha
  refine ⟨fun _ => access_preserves_tags ha, access_same_rel_dec ha, ?_⟩
  intro tg e
  obtain ⟨i, hi⟩ := unique_implies_lookup (hu _ e)
  have hu' := (tree_apply_access_preserve_unique ha).mp (hu _ e)
  obtain ⟨i', hs, hi'⟩ := apply_access_spec_per_node hi.1 hi.2 ha
  refine ⟨_, _, hi, hi', ?_⟩
  intro z
  refine ⟨(item_apply_access_preserves_metadata _ _ hs.symm).2.1, ?_⟩
  dsimp only [itemApplyAccess, permissionsApplyRange'] at hs
  obtain ⟨ps, hps, hs⟩ := Option.bind_eq_some_iff.mp hs.symm
  cases hs
  have spec := mem_apply_range'_spec _ _ z _ _ hps
  have htg := tree_determined_specifies_tag _ _ _ hi.1 hi.2
  have hacc := tree_determined_specifies_tag _ _ _ hl.1 hl.2
  subst tg acc
  split at spec
  case isFalse =>
    dsimp only [itemLookup]
    rw [spec]
    exact .refl _
  next hz =>
    obtain ⟨hini, hact, hall⟩ := hpre z hz
    obtain ⟨p, hv, he⟩ := spec
    have ho := hall _ _ hi
    dsimp only at ho
    change applyAccessPerm .write (relDec tr it.itag i.itag) (decide (ProtectorIsActive i.iprot C))
        (itemLookup i z) = some p at he
    change PermEqUpToC C tr tr' i.itag z i.iprot d (itemLookup i z)
        (ps[z]?.getD ⟨.lazy, i.initp⟩)
    rw [hv, Option.getD_some]
    dsimp only [applyAccessPerm] at he
    obtain ⟨tmp, hinner, hval⟩ := Option.bind_eq_some_iff.mp he
    obtain ⟨validated, hcheck, hres⟩ := Option.bind_eq_some_iff.mp hval
    rw [← Option.some.inj hres]
    rw [rel_dec_flip2] at ho
    rcases hr : relDec tr it.itag i.itag with (j|_)|(j|_) <;>
      rw [hr] at hinner hcheck ho <;> dsimp only [relPosInv] at ho
    · obtain ⟨w, hw, hwa, hwt⟩ := asymmetric_sandwich hu hl hr
      obtain ⟨iw, hw'⟩ := unique_implies_lookup (hu _ hw)
      have hd := hall w iw hw'
      dsimp only at hd
      rw [hwa] at hd
      obtain ⟨hd₁, hd₂⟩ := asymmetric_disabled C ha hz hw' hwa hwt hd
        (fun tr₀ => disabled_is_disabled C tr₀ w z)
      rw [RandomLemmas.most_init_comm] at hcheck ⊢
      refine .disabledParent w _ _ hd₁ hd₂ rfl ?_
      rcases hpp : itemLookup i z with ⟨(_|_), _|(_|_)|_|_|_|_⟩ <;>
        rw [hpp] at hinner hcheck <;> cases hpro : decide (ProtectorIsActive i.iprot C) <;>
        rw [hpro] at hinner hcheck <;> cases hinner <;> cases hcheck <;>
        first | rfl | constructor <;> intro h <;> cases h
    · rw [RandomLemmas.most_init_comm] at hcheck ⊢
      have hpos := rel_dec_flip _ _ _ _ hr
      have hactive : itemLookup it z = ⟨.init, .active⟩ := by
        rw [← hini, ← hact]
      rcases hpp : itemLookup i z with ⟨(_|_), _|(_|_)|_|_|_|_⟩ <;> rw [hpp] at hinner hcheck ho <;>
        dsimp only at ho
      all_goals try contradiction
      all_goals
        cases hpro : decide (ProtectorIsActive i.iprot C) <;>
          rw [hpro] at hinner hcheck <;> cases hinner <;> cases hcheck
      all_goals try exact .refl _
      all_goals try exact False.elim (ho (of_decide_eq_true hpro))
      all_goals
        exact .pseudoDisabled _ _
          (.cousinActive _ _ _ _ hpos hl hp hactive (by decide) (by decide)) (.disabled _)
    · obtain ⟨hinit, hperm⟩ := ho
      rcases hpp : itemLookup i z with ⟨ini, perm⟩
      rw [hpp] at hinner hcheck hinit hperm
      dsimp only at hinit hperm
      subst ini
      rcases hperm with rfl|rfl <;> cases hpro : decide (ProtectorIsActive i.iprot C) <;>
        rw [hpro] at hinner hcheck <;> cases hinner <;> cases hcheck <;> exact .refl _
    · have heq := asymmetric_self hl hi hr
      subst i
      rw [decide_eq_true hp] at hinner hcheck
      rcases hpp : itemLookup it z with ⟨ini, perm⟩
      rw [hpp] at hinner hcheck hini hact
      dsimp only at hini hact
      subst ini perm
      cases hinner
      cases hcheck
      exact .refl _

end Simuliris.TreeBorrows
