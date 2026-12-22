/-
Copyright (c) Iris developers and Simuliris developers
Released under the BSD 3-Clause license as described in LICENSE.
Port of simuliris/theories/tree_borrows/trees_equal/disabled_in_practice.v at 669e5f6.
-/
module

public import Iris.ProofMode
public import Simuliris.BaseLogic.GenSimProg
public import Simuliris.Simulation.Slsls
public import Simuliris.Simulation.GenLogRel
public import Simuliris.TreeBorrows.Defs
public import Simuliris.TreeBorrows.StepsWf

import Iris.BI.Lib.Fractional
import Iris.Instances.Lib.GhostMap
import Simuliris.Simulation.Lifting
import Simuliris.TreeBorrows.TkmapView
import Simuliris.TreeBorrows.StepsProgress

/-! Disabled permissions, ancestor witnesses and active children. -/

@[expose] public section

namespace Simuliris.TreeBorrows

variable (C : CallIdSet)

@[rocq_alias simuliris.tree_borrows.trees_equal.disabled_in_practice.pseudo_disabled]
inductive PseudoDisabled (tr : Tree Item) (tg : Tag) (l : Int) :
    Permission → Option Protector → Prop where
  | disabled (prot) : PseudoDisabled tr tg l .disabled prot
  | cousinActive (tgCous : Tag) (itCous : Item) (lp : Permission) (prot)
      (hrel : relDec tr tg tgCous = .foreign .cousin)
      (hl : TreeLookup tr tgCous itCous)
      (hp : ProtectorIsActive itCous.iprot C)
      (ha : itemLookup itCous l = ⟨.init, .active⟩)
      (him : lp ≠ .reservedIM) (hcell : lp ≠ .cell) :
      PseudoDisabled tr tg l lp prot

attribute [rocq_alias simuliris.tree_borrows.trees_equal.disabled_in_practice.pseudo_disabled_disabled] PseudoDisabled.disabled
attribute [rocq_alias simuliris.tree_borrows.trees_equal.disabled_in_practice.pseudo_disabled_cousin_active] PseudoDisabled.cousinActive

@[rocq_alias simuliris.tree_borrows.trees_equal.disabled_in_practice.is_disabled]
inductive IsDisabled (tr : Tree Item) (tg : Tag) (l : Int) :
    LazyPermission → Option Protector → Prop where
  | init (prot) : IsDisabled tr tg l ⟨.init, .disabled⟩ prot
  | pseudo (lp prot) (h : PseudoDisabled C tr tg l lp prot) :
      IsDisabled tr tg l ⟨.lazy, lp⟩ prot

attribute [rocq_alias simuliris.tree_borrows.trees_equal.disabled_in_practice.disabled_init] IsDisabled.init
attribute [rocq_alias simuliris.tree_borrows.trees_equal.disabled_in_practice.disabled_pseudo] IsDisabled.pseudo

@[rocq_alias simuliris.tree_borrows.trees_equal.disabled_in_practice.disabled_in_practice]
inductive DisabledInPractice (tr : Tree Item) (tg witness : Tag) (l : Int) : Prop where
  | parent (itWitness : Item) (inclusive : ChildRelPos)
      (hr : relDec tr tg witness = .child inclusive)
      (hl : TreeLookup tr witness itWitness)
      (hd : IsDisabled C tr witness l (itemLookup itWitness l) itWitness.iprot) :
      DisabledInPractice tr tg witness l

attribute [rocq_alias simuliris.tree_borrows.trees_equal.disabled_in_practice.disabled_parent] DisabledInPractice.parent

@[rocq_alias simuliris.tree_borrows.trees_equal.disabled_in_practice.disabled_tag_at]
def DisabledTagAt (tr : Tree Item) (tg : Tag) (l : Int) : Prop :=
  ∃ witness, DisabledInPractice C tr tg witness l

@[rocq_alias simuliris.tree_borrows.trees_equal.disabled_in_practice.disabled_tag]
def DisabledTag (trs : Trees) (nxtp : Int) (tg : Tag) (l : Loc) : Prop :=
  (tg : Int) < nxtp ∧ match trs[l.1]? with
    | some tr => DisabledTagAt C tr tg l.2 ∨ ¬TreeContains tg tr
    | none => True

@[rocq_alias simuliris.tree_borrows.trees_equal.disabled_in_practice.active_child]
def ActiveChild (tr : Tree Item) (tg : Tag) (l : Int) : Prop :=
  ∃ it ii, TreeLookup tr it.itag it ∧ relDec tr it.itag tg = .child (.strict ii) ∧
    itemLookup it l = ⟨.init, .active⟩ ∧ ProtectorIsActive it.iprot C

end Simuliris.TreeBorrows
