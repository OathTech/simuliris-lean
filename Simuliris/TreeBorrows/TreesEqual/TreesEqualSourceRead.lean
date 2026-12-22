/-
Copyright (c) Iris developers and Simuliris developers
Released under the BSD 3-Clause license as described in LICENSE.
Port of simuliris/theories/tree_borrows/trees_equal/trees_equal_source_read.v at 669e5f6.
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

/-! A successful read in the source alone gives the backwards tree relation. -/

@[expose] public section

namespace Simuliris.TreeBorrows

open Stdpp GMap
variable (C : CallIdSet)

private theorem source_read_self {tr : Tree Item} {acc tg : Tag} {it i : Item}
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

@[rocq_alias simuliris.tree_borrows.trees_equal.trees_equal_source_read.tree_equal_asymmetric_read_source]
theorem tree_equal_asymmetric_read_source {tr tr' : Tree Item}
    {acc : Tag} {r : Range'} {it : Item}
    (hu : ∀ tg, TreeContains tg tr → TreeUnique tg tr)
    (hl : TreeLookup tr acc it)
    (hpre : TreeEqualAsymmetricReadPreSource tr r it acc)
    (ha : memoryAccess .read C acc r tr = some tr') : TreeEqual C .backwards tr tr' := by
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
    obtain ⟨hini, hnd, hall⟩ := hpre z hz
    obtain ⟨p, hv, he⟩ := spec
    have ho := hall _ _ hi
    dsimp only at ho
    change applyAccessPerm .read (relDec tr it.itag i.itag) (decide (ProtectorIsActive i.iprot C))
        (itemLookup i z) = some p at he
    change PermEqUpToC C tr tr' i.itag z i.iprot .backwards (itemLookup i z)
        (ps[z]?.getD ⟨.lazy, i.initp⟩)
    rw [hv, Option.getD_some]
    dsimp only [applyAccessPerm] at he
    obtain ⟨tmp, hinner, hval⟩ := Option.bind_eq_some_iff.mp he
    obtain ⟨validated, hcheck, hres⟩ := Option.bind_eq_some_iff.mp hval
    rw [← Option.some.inj hres]
    rw [rel_dec_flip2] at ho
    rcases hr : relDec tr it.itag i.itag with (j|_)|(j|_) <;>
      rw [hr] at hinner hcheck ho <;> dsimp only [relPosInv] at ho
    case parent =>
      rw [RandomLemmas.most_init_comm] at hcheck ⊢
      rcases hpp : itemLookup i z with ⟨(_|_), _|(_|_)|_|_|_|_⟩ <;>
        rw [hpp] at hinner hcheck ho
      all_goals try exact False.elim (PermInit.noConfusion (ho rfl))
      all_goals
        cases hpro : decide (ProtectorIsActive i.iprot C) <;>
          rw [hpro] at hinner hcheck <;> cases hinner <;> cases hcheck
      all_goals try exact .refl _
      all_goals
        first
        | exact .directional _ _ _ (.active _ (of_decide_eq_false hpro))
        | exact .directional _ _ _ (.resConfl _ (of_decide_eq_true hpro))
    case cousin =>
      rw [RandomLemmas.most_init_comm] at hcheck ⊢
      rcases hpp : itemLookup i z with ⟨(_|_), _|(_|_)|_|_|_|_⟩ <;>
        rw [hpp] at hinner hcheck ho
      all_goals try exact False.elim (PermInit.noConfusion (ho rfl))
      all_goals
        cases hpro : decide (ProtectorIsActive i.iprot C) <;>
          rw [hpro] at hinner hcheck <;> cases hinner <;> cases hcheck
      all_goals try exact .refl _
      all_goals try exact .directional _ _ _ (.active _ (of_decide_eq_false hpro))
      -- As at lines 108–110, distinguish the protector itself in the
      -- remaining Reserved cases after splitting its Boolean test.
      all_goals
        by_cases hp : ProtectorIsActive i.iprot C
        · exact .directional _ _ _ (.resConfl _ hp)
        · exact .pseudoPostProt _ _ _ hp
    · obtain ⟨hinit, _⟩ := ho
      rcases hpp : itemLookup i z with ⟨ini, perm⟩
      rw [hpp] at hinner hcheck hinit
      dsimp only at hinit
      subst ini
      cases perm <;> cases hpro : decide (ProtectorIsActive i.iprot C) <;>
        rw [hpro] at hinner hcheck <;> cases hinner <;> cases hcheck <;> exact .refl _
    · have heq := source_read_self hl hi hr
      subst i
      rcases hpp : itemLookup it z with ⟨ini, perm⟩
      rw [hpp] at hinner hcheck hini
      dsimp only at hini
      subst ini
      cases perm <;> cases hpro : decide (ProtectorIsActive it.iprot C) <;>
        rw [hpro] at hinner hcheck <;> cases hinner <;> cases hcheck <;> exact .refl _

end Simuliris.TreeBorrows
