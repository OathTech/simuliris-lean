/-
Copyright (c) Iris developers and Simuliris developers
Released under the BSD 3-Clause license as described in LICENSE.
Port of simuliris/theories/tree_borrows/defs.v at 669e5f6.
-/
module

public import Simuliris.TreeBorrows.Tactics
public import Simuliris.TreeBorrows.Notation
public import Simuliris.TreeBorrows.Lang
public import Simuliris.TreeBorrows.BorSemantics
public import Simuliris.TreeBorrows.BorLemmas

/-! Well-formedness of tags, per-offset permissions and allocation trees. -/

@[expose] public section

namespace Simuliris.TreeBorrows

open BorLang GMap

@[rocq_alias simuliris.tree_borrows.defs.wf_mem_tag]
def WfMemTag (h : Mem) (nxtp : Tag) :=
  ∀ (l l' : Loc) pid, h[l]? = some (.ptr l' pid) → pid < nxtp

@[rocq_alias simuliris.tree_borrows.defs.lazy_perm_wf]
def LazyPermWf (lp : LazyPermission) := lp.perm = .active → lp.initialized = .init

@[rocq_alias simuliris.tree_borrows.defs.item_wf]
structure ItemWf (it : Item) (nxtp : Tag) (nxtc : CallId) : Prop where
  tagValid : ∀ tg, IsTag tg it → tg < nxtp
  cidValid : ∀ cid, ProtectorIsForCall cid it.iprot → cid < nxtc
  defaultPermValid : it.initp ≠ .active
  permsReservedIMProtected : it.iprot.isSome → ∀ off : Int,
    (it.iperm[off]?.getD ⟨.lazy, it.initp⟩).perm = .reservedIM → False
  permsValid : GMap.Forall (fun _ => LazyPermWf) it.iperm
  permReachable : it.initp ≠ .disabled → GMap.Forall (fun _ v => Reach it.initp v.perm) it.iperm

attribute [rocq_alias simuliris.tree_borrows.defs.Build_item_wf] ItemWf.mk
attribute [rocq_alias simuliris.tree_borrows.defs.item_tag_valid] ItemWf.tagValid
attribute [rocq_alias simuliris.tree_borrows.defs.item_cid_valid] ItemWf.cidValid
attribute [rocq_alias simuliris.tree_borrows.defs.item_default_perm_valid] ItemWf.defaultPermValid
attribute [rocq_alias simuliris.tree_borrows.defs.item_perms_reserved_im_protected] ItemWf.permsReservedIMProtected
attribute [rocq_alias simuliris.tree_borrows.defs.item_perms_valid] ItemWf.permsValid
attribute [rocq_alias simuliris.tree_borrows.defs.item_perm_reachable] ItemWf.permReachable

@[rocq_alias simuliris.tree_borrows.defs.item_all_more_init]
def ItemAllMoreInit (itp itc : Item) := ∀ l, (itemLookup itc l).initialized = .init →
  (itemLookup itp l).initialized = .init

@[rocq_alias simuliris.tree_borrows.defs.parents_more_init]
def ParentsMoreInit (tr : Tree Item) := ∀ tg, EveryChild tg ItemAllMoreInit tr

@[rocq_alias simuliris.tree_borrows.defs.item_all_more_active]
def ItemAllMoreActive (itp itc : Item) := ∀ l, (itemLookup itc l).perm = .active →
  (itemLookup itp l).perm = .active ∨ (itemLookup itp l).perm = .cell

@[rocq_alias simuliris.tree_borrows.defs.parents_more_active]
def ParentsMoreActive (tr : Tree Item) := ∀ tg, EveryChild tg ItemAllMoreActive tr

@[rocq_alias simuliris.tree_borrows.defs.item_protected_all_parents_not_disabled]
def ItemProtectedAllParentsNotDisabled (C : CallIdSet) (l : Int) (itp itc : Item) :=
  (itemLookup itc l).initialized = .init → ProtectorIsActive itc.iprot C →
    (itemLookup itp l).perm ≠ .disabled ∨ (itemLookup itc l).perm = .cell

@[rocq_alias simuliris.tree_borrows.defs.protected_parents_not_disabled]
def ProtectedParentsNotDisabled (C : CallIdSet) (tr : Tree Item) :=
  ∀ tg l, EveryChild tg (ItemProtectedAllParentsNotDisabled C l) tr

@[rocq_alias simuliris.tree_borrows.defs.active_or_prot_init]
def ActiveOrProtInit (C : CallIdSet) (it : Item) (off : Int) :=
  (itemLookup it off).perm = .active ∨
    ((ProtectorIsActive it.iprot C ∧ (itemLookup it off).perm ≠ .cell) ∨
      let p := (itemLookup it off).perm
      p = .frozen ∨ p = .reserved .activable ∨ p = .reserved .conflicted) ∧
    (itemLookup it off).initialized = .init

@[rocq_alias simuliris.tree_borrows.defs.no_active_cousins]
def NoActiveCousins (C : CallIdSet) (tr : Tree Item) :=
  ∀ tg1 it1 tg2 it2 off, TreeLookup tr tg1 it1 → TreeLookup tr tg2 it2 →
    relDec tr tg1 tg2 = .foreign .cousin → ActiveOrProtInit C it1 off →
    (itemLookup it2 off).perm = .active → False

@[rocq_alias simuliris.tree_borrows.defs.tree_items_unique]
def TreeItemsUnique (tr : Tree Item) := ∀ tg, TreeContains tg tr → TreeUnique tg tr

@[rocq_alias simuliris.tree_borrows.defs.tree_items_compat_nexts]
def TreeItemsCompatNexts (tr : Tree Item) (nxtp : Tag) (nxtc : CallId) :=
  EveryNode (fun it => ItemWf it nxtp nxtc) tr

@[rocq_alias simuliris.tree_borrows.defs.wf_tree]
def WfTree (tr : Tree Item) := TreeItemsUnique tr

@[rocq_alias simuliris.tree_borrows.defs.each_tree_wf]
def EachTreeWf (trs : Trees) := ∀ (blk : Block) (tr : Tree Item), trs[blk]? = some tr → WfTree tr

@[rocq_alias simuliris.tree_borrows.defs.each_tree_parents_more_init]
def EachTreeParentsMoreInit (trs : Trees) := ∀ (blk : Block) (tr : Tree Item), trs[blk]? = some tr → ParentsMoreInit tr

@[rocq_alias simuliris.tree_borrows.defs.each_tree_parents_more_active]
def EachTreeParentsMoreActive (trs : Trees) := ∀ (blk : Block) (tr : Tree Item), trs[blk]? = some tr → ParentsMoreActive tr

@[rocq_alias simuliris.tree_borrows.defs.each_tree_protected_parents_not_disabled]
def EachTreeProtectedParentsNotDisabled (C : CallIdSet) (trs : Trees) :=
  ∀ (blk : Block) (tr : Tree Item), trs[blk]? = some tr → ProtectedParentsNotDisabled C tr

@[rocq_alias simuliris.tree_borrows.defs.each_tree_no_active_cousins]
def EachTreeNoActiveCousins (C : CallIdSet) (trs : Trees) :=
  ∀ (blk : Block) (tr : Tree Item), trs[blk]? = some tr → NoActiveCousins C tr

@[rocq_alias simuliris.tree_borrows.defs.tags_unique_per_location]
def TagsUniquePerLocation (trs : Trees) := ∀ (blk1 blk2 : Block) tr1 tr2 tg, trs[blk1]? = some tr1 →
  trs[blk2]? = some tr2 → TreeContains tg tr1 → TreeContains tg tr2 → blk1 = blk2

@[rocq_alias simuliris.tree_borrows.defs.wf_trees]
def WfTrees (trs : Trees) := EachTreeWf trs ∧ TagsUniquePerLocation trs

@[rocq_alias simuliris.tree_borrows.defs.trees_compat_nexts]
def TreesCompatNexts (trs : Trees) (nxtp : Tag) (nxtc : CallId) :=
  ∀ (blk : Block) (tr : Tree Item), trs[blk]? = some tr → TreeItemsCompatNexts tr nxtp nxtc

@[rocq_alias simuliris.tree_borrows.defs.wf_non_empty]
def WfNonEmpty (trs : Trees) := ∀ (blk : Block) (tr : Tree Item), trs[blk]? = some tr → tr ≠ .empty

@[rocq_alias simuliris.tree_borrows.defs.wf_cid_incl]
def WfCidIncl (cids : CallIdSet) (nxtc : CallId) := ∀ c : CallId, c ∈ cids → c < nxtc

@[rocq_alias simuliris.tree_borrows.defs.wf_scalar]
def WfScalar (t : Int) (sc : Scalar) := ∀ t' l, sc = .ptr l t' → (t' : Int) < t

@[rocq_alias simuliris.tree_borrows.defs.same_blocks]
def SameBlocks (hp : Mem) (trs : Trees) :=
  dom trs = Iris.Std.FiniteSet.map Prod.fst (dom hp)

@[rocq_alias simuliris.tree_borrows.defs.root_invariant]
def RootInvariant (blk : Block) (it : Item) (shp : Mem) :=
  it.iprot = none ∧ it.initp = .disabled ∧
  ∀ off : Int, match it.iperm[off]? with
    | some ⟨.init, .active⟩ => shp[(blk, off)]?.isSome = true
    | some ⟨.lazy, .disabled⟩ | none => shp[(blk, off)]? = none
    | _ => False

@[rocq_alias simuliris.tree_borrows.defs.tree_root_compatible]
def TreeRootCompatible (tr : Tree Item) (blk : Block) (shp : Mem) :=
  match tr with
  | .empty => False
  | .branch it sib _ => RootInvariant blk it shp ∧ sib = Tree.empty

@[rocq_alias simuliris.tree_borrows.defs.tree_roots_compatible]
def TreeRootsCompatible (trs : Trees) (shp : Mem) :=
  ∀ (blk : Block) (tr : Tree Item), trs[blk]? = some tr → TreeRootCompatible tr blk shp

@[rocq_alias simuliris.tree_borrows.defs.state_wf]
structure StateWf (s : State) : Prop where
  dom : SameBlocks s.shp s.strs
  treeUnq : WfTrees s.strs
  treeMoreInit : EachTreeParentsMoreInit s.strs
  treeMoreActive : EachTreeParentsMoreActive s.strs
  treeNotDisabled : EachTreeProtectedParentsNotDisabled s.scs s.strs
  treeNoActiveCousins : EachTreeNoActiveCousins s.scs s.strs
  treeCompat : TreesCompatNexts s.strs s.snp s.snc
  rootsActive : TreeRootsCompatible s.strs s.shp
  cidAgree : WfCidIncl s.scs s.snc

attribute [rocq_alias simuliris.tree_borrows.defs.Build_state_wf] StateWf.mk
attribute [rocq_alias simuliris.tree_borrows.defs.state_wf_dom] StateWf.dom
attribute [rocq_alias simuliris.tree_borrows.defs.state_wf_tree_unq] StateWf.treeUnq
attribute [rocq_alias simuliris.tree_borrows.defs.state_wf_tree_more_init] StateWf.treeMoreInit
attribute [rocq_alias simuliris.tree_borrows.defs.state_wf_tree_more_active] StateWf.treeMoreActive
attribute [rocq_alias simuliris.tree_borrows.defs.state_wf_tree_not_disabled] StateWf.treeNotDisabled
attribute [rocq_alias simuliris.tree_borrows.defs.state_wf_tree_no_active_cousins] StateWf.treeNoActiveCousins
attribute [rocq_alias simuliris.tree_borrows.defs.state_wf_tree_compat] StateWf.treeCompat
attribute [rocq_alias simuliris.tree_borrows.defs.state_wf_roots_active] StateWf.rootsActive
attribute [rocq_alias simuliris.tree_borrows.defs.state_wf_cid_agree] StateWf.cidAgree

@[rocq_alias simuliris.tree_borrows.defs.init_state]
def initState : State := ⟨∅, ∅, {0}, 0, 1⟩

@[rocq_alias simuliris.tree_borrows.defs.tk_activation_kind]
inductive TkActivationKind where
  | res
  | act

attribute [rocq_alias simuliris.tree_borrows.defs.tk_res] TkActivationKind.res
attribute [rocq_alias simuliris.tree_borrows.defs.tk_act] TkActivationKind.act

deriving instance DecidableEq for TkActivationKind
attribute [rocq_alias simuliris.tree_borrows.defs.tk_activation_kind_eq_dec] instDecidableEqTkActivationKind

@[rocq_alias simuliris.tree_borrows.defs.tag_kind]
inductive TagKind where
  | pub
  | unq (activation : TkActivationKind)
  | local_

attribute [rocq_alias simuliris.tree_borrows.defs.tk_pub] TagKind.pub
attribute [rocq_alias simuliris.tree_borrows.defs.tk_unq] TagKind.unq
attribute [rocq_alias simuliris.tree_borrows.defs.tk_local] TagKind.local_

deriving instance DecidableEq for TagKind
attribute [rocq_alias simuliris.tree_borrows.defs.tk_kind_eq_dec] instDecidableEqTagKind

@[rocq_alias simuliris.tree_borrows.defs.state_upd_mem]
def stateUpdMem (f : Mem → Mem) (σ : State) : State := { σ with shp := f σ.shp }

@[rocq_alias simuliris.tree_borrows.defs.state_upd_trees]
def stateUpdTrees (f : Trees → Trees) (σ : State) : State := { σ with strs := f σ.strs }

@[rocq_alias simuliris.tree_borrows.defs.state_upd_calls]
def stateUpdCalls (f : CallIdSet → CallIdSet) (σ : State) : State := { σ with scs := f σ.scs }

end Simuliris.TreeBorrows
