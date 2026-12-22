/-
Copyright (c) Iris developers and Simuliris developers
Released under the BSD 3-Clause license as described in LICENSE.
Port of simuliris/theories/stacked_borrows/defs.v at 669e5f6.
-/
module

public import Simuliris.StackedBorrows.Tactics
public import Simuliris.StackedBorrows.Notation
public import Simuliris.StackedBorrows.Lang
public import Simuliris.StackedBorrows.BorSemantics

/- Original Stacked Borrows development
https://gitlab.mpi-sws.org/FP/stacked-borrows -/


/-! Well-formedness of stacks, heap domains and call identifiers. -/

@[expose] public section

namespace Simuliris.StackedBorrows
open BorLang GMap

@[rocq_alias simuliris.stacked_borrows.defs.wf_mem_tag]
def WfMemTag (h : Mem) (nxtp : PtrId) :=
  ∀ (l : Loc) l' pid, h[l]? = some (.ptr l' (.tagged pid)) → pid < nxtp

@[rocq_alias simuliris.stacked_borrows.defs.stack_item_included]
def StackItemIncluded (stk : Stack) (nxtp : PtrId) (nxtc : CallId) :=
  ∀ si ∈ stk, (match si.tg with
                | .tagged t => t < nxtp
                | .untagged => True) ∧
              (match si.protector with
                | some c => c < nxtc
                | none => True)

@[rocq_alias simuliris.stacked_borrows.defs.is_tagged]
def IsTagged (it : Item) :=
  match it.tg with
  | .tagged _ => True
  | .untagged => False

@[rocq_alias simuliris.stacked_borrows.defs.is_tagged_dec]
instance isTaggedDec (it : Item) : Decidable (IsTagged it) := by
  unfold IsTagged
  cases it.tg <;> infer_instance

@[rocq_alias simuliris.stacked_borrows.defs.stack_item_tagged_NoDup]
def StackItemTaggedNoDup (stk : Stack) :=
  ((stk.filter (fun it => decide (IsTagged it))).map Item.tg).Nodup

@[rocq_alias simuliris.stacked_borrows.defs.wf_stack]
def WfStack (stk : Stack) (nxtp : PtrId) (nxtc : CallId) :=
  StackItemIncluded stk nxtp nxtc ∧ StackItemTaggedNoDup stk

@[rocq_alias simuliris.stacked_borrows.defs.wf_stacks]
def WfStacks (α : Stacks) (nxtp : PtrId) (nxtc : CallId) :=
  ∀ (l : Loc) (stk : Stack), α[l]? = some stk → WfStack stk nxtp nxtc

@[rocq_alias simuliris.stacked_borrows.defs.wf_non_empty]
def WfNonEmpty (α : Stacks) := ∀ (l : Loc) (stk : Stack), α[l]? = some stk → stk ≠ []

@[rocq_alias simuliris.stacked_borrows.defs.wf_no_dup]
def WfNoDup (α : Stacks) := ∀ (l : Loc) (stk : Stack), α[l]? = some stk → List.Nodup stk

@[rocq_alias simuliris.stacked_borrows.defs.wf_cid_incl]
def WfCidIncl (cids : CallIdSet) (nxtc : CallId) :=
  ∀ c : CallId, c ∈ cids → c < nxtc

@[rocq_alias simuliris.stacked_borrows.defs.wf_scalar]
def WfScalar (t : PtrId) (sc : Scalar) := ∀ t' l, sc = .ptr l t' → t' <t t

@[rocq_alias simuliris.stacked_borrows.defs.state_wf]
structure StateWf (s : State) : Prop where
  dom : GMap.dom s.shp = GMap.dom s.sst
  stackItem : WfStacks s.sst s.snp s.snc
  nonEmpty : WfNonEmpty s.sst
  cidAgree : WfCidIncl s.scs s.snc

attribute [rocq_alias simuliris.stacked_borrows.defs.Build_state_wf] StateWf.mk
attribute [rocq_alias simuliris.stacked_borrows.defs.state_wf_dom] StateWf.dom
attribute [rocq_alias simuliris.stacked_borrows.defs.state_wf_stack_item] StateWf.stackItem
attribute [rocq_alias simuliris.stacked_borrows.defs.state_wf_non_empty] StateWf.nonEmpty
attribute [rocq_alias simuliris.stacked_borrows.defs.state_wf_cid_agree] StateWf.cidAgree

@[rocq_alias simuliris.stacked_borrows.defs.active_SRO]
def activeSRO : Stack → GSet PtrId
  | [] => ∅
  | it :: stk =>
    match it.perm with
    | .sharedReadOnly =>
      match it.tg with
      | .tagged t => {t} ∪ activeSRO stk
      | .untagged => activeSRO stk
    | _ => ∅

@[rocq_alias simuliris.stacked_borrows.defs.init_state]
def initState : State := ⟨∅, ∅, {0}, 0, 1⟩

@[rocq_alias simuliris.stacked_borrows.defs.tag_kind]
inductive TagKind where
  | pub
  | unq
  | local_

attribute [rocq_alias simuliris.stacked_borrows.defs.tk_pub] TagKind.pub
attribute [rocq_alias simuliris.stacked_borrows.defs.tk_unq] TagKind.unq
attribute [rocq_alias simuliris.stacked_borrows.defs.tk_local] TagKind.local_

@[rocq_alias simuliris.stacked_borrows.defs.state_upd_mem]
def stateUpdMem (f : Mem → Mem) (σ : State) : State := { σ with shp := f σ.shp }

@[rocq_alias simuliris.stacked_borrows.defs.state_upd_stacks]
def stateUpdStacks (f : Stacks → Stacks) (σ : State) : State := { σ with sst := f σ.sst }

@[rocq_alias simuliris.stacked_borrows.defs.state_upd_calls]
def stateUpdCalls (f : CallIdSet → CallIdSet) (σ : State) : State := { σ with scs := f σ.scs }

end Simuliris.StackedBorrows
