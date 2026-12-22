/-
Copyright (c) Iris developers and Simuliris developers
Released under the BSD 3-Clause license as described in LICENSE.
Port of simuliris/theories/stacked_borrows/bor_semantics.v at 669e5f6.
-/
module

public import Simuliris.StackedBorrows.LangBase
public import Simuliris.StackedBorrows.Notation

/- Original Stacked Borrows development
https://gitlab.mpi-sws.org/FP/stacked-borrows -/


/-! The stack head has index zero and is the top of the borrow stack. -/

@[expose] public section

namespace Simuliris.StackedBorrows
open Stdpp

@[rocq_alias simuliris.stacked_borrows.bor_semantics.access_kind]
inductive AccessKind where
  | read
  | write

attribute [rocq_alias simuliris.stacked_borrows.bor_semantics.AccessRead] AccessKind.read
attribute [rocq_alias simuliris.stacked_borrows.bor_semantics.AccessWrite] AccessKind.write

@[rocq_alias simuliris.stacked_borrows.bor_semantics.grants]
def grants : Permission → AccessKind → Bool
  | .disabled, _ => false
  | .sharedReadOnly, .write => false
  | _, _ => true

@[rocq_alias simuliris.stacked_borrows.bor_semantics.matched_grant]
def matchedGrant (access : AccessKind) (bor : Tag) (it : Item) : Prop :=
  grants it.perm access ∧ it.tg = bor

@[rocq_alias simuliris.stacked_borrows.bor_semantics.matched_grant_dec]
instance matchedGrantDec (access : AccessKind) (bor : Tag) (it : Item) :
    Decidable (matchedGrant access bor it) := by
  unfold matchedGrant
  infer_instance

@[rocq_alias simuliris.stacked_borrows.bor_semantics.find_granting]
def findGranting (stk : Stack) (access : AccessKind) (bor : Tag) : Option (Nat × Permission) :=
  (listFind (matchedGrant access bor) stk).map fun nit => (nit.1, nit.2.perm)

@[rocq_alias simuliris.stacked_borrows.bor_semantics.is_active]
def isActive (cids : CallIdSet) (c : CallId) : Bool := decide (c ∈ cids)

@[rocq_alias simuliris.stacked_borrows.bor_semantics.is_active_protector]
def isActiveProtector (cids : CallIdSet) (it : Item) : Prop :=
  match it.protector with
  | some c => isActive cids c ∧ it.perm ≠ .disabled
  | none => False

@[instance, rocq_alias simuliris.stacked_borrows.bor_semantics.is_active_protector_dec]
opaque isActiveProtectorDec (cids : CallIdSet) (it : Item) :
    Decidable (isActiveProtector cids it) := by
  unfold isActiveProtector
  split <;> infer_instance

@[rocq_alias simuliris.stacked_borrows.bor_semantics.find_top_active_protector]
def findTopActiveProtector (cids : CallIdSet) (stk : Stack) :=
  listFind (isActiveProtector cids) stk

@[rocq_alias simuliris.stacked_borrows.bor_semantics.dealloc1]
def dealloc1 (stk : Stack) (bor : Tag) (cids : CallIdSet) : Option Unit := do
  let _ ← findGranting stk .write bor
  match findTopActiveProtector cids stk with
  | some _ => none
  | none => some ()

@[rocq_alias simuliris.stacked_borrows.bor_semantics.find_first_write_incompatible]
def findFirstWriteIncompatible (stk : Stack) : Permission → Option Nat
  | .unique => some stk.length
  | .sharedReadWrite =>
    match listFind (fun it : Item => it.perm ≠ .sharedReadWrite) stk.reverse with
    | some (idx, _) => some (stk.length - idx)
    | none => some 0
  | .sharedReadOnly | .disabled => none

@[rocq_alias simuliris.stacked_borrows.bor_semantics.check_protector]
def checkProtector (cids : CallIdSet) (it : Item) : Bool :=
  match it.protector with
  | none => true
  | some c => if isActive cids c then false else true

@[rocq_alias simuliris.stacked_borrows.bor_semantics.remove_check]
def removeCheck (cids : CallIdSet) : Stack → Nat → Option Stack
  | [], _ + 1 => none
  | stk, 0 => some stk
  | it :: stk, idx + 1 => if checkProtector cids it then removeCheck cids stk idx else none

@[rocq_alias simuliris.stacked_borrows.bor_semantics.replace_check']
def replaceCheck' (cids : CallIdSet) (acc : Stack) : Stack → Option Stack
  | [] => some acc
  | it :: stk =>
    if it.perm = .unique then
      if checkProtector cids it then
        let new := Item.mk .disabled it.tg it.protector
        replaceCheck' cids (acc ++ [new]) stk
      else none
    else replaceCheck' cids (acc ++ [it]) stk

@[rocq_alias simuliris.stacked_borrows.bor_semantics.replace_check]
def replaceCheck (cids : CallIdSet) (stk : Stack) := replaceCheck' cids [] stk

@[rocq_alias simuliris.stacked_borrows.bor_semantics.access1]
def access1 (stk : Stack) (access : AccessKind) (tg : Tag) (cids : CallIdSet) :
    Option (Nat × Stack) := do
  let idxP ← findGranting stk access tg
  match access with
  | .write =>
    let idx ← findFirstWriteIncompatible (stk.take idxP.1) idxP.2
    let stk' ← removeCheck cids (stk.take idxP.1) idx
    return (idxP.1, stk' ++ stk.drop idxP.1)
  | .read =>
    let stk' ← replaceCheck cids (stk.take idxP.1)
    return (idxP.1, stk' ++ stk.drop idxP.1)

@[rocq_alias simuliris.stacked_borrows.bor_semantics.init_stack]
def initStack (t : Tag) : Stack := [⟨.unique, t, none⟩]

@[rocq_alias simuliris.stacked_borrows.bor_semantics.init_stacks]
def initStacks (α : Stacks) (l : Loc) : Nat → Tag → Stacks
  | 0, _ => α
  | n + 1, tg => (initStacks α (l +ₗ 1) n tg).insert l (initStack tg)

@[rocq_alias simuliris.stacked_borrows.bor_semantics.for_each]
def forEach (α : Stacks) (l : Loc) : Nat → Bool → (Stack → Option Stack) → Option Stacks
  | 0, _, _ => some α
  | n + 1, dealloc, f => do
    let l' := l +ₗ n
    let stk ← α[l']?
    let stk' ← f stk
    if dealloc then forEach (α.erase l') l n dealloc f
    else forEach (α.insert l' stk') l n dealloc f

@[rocq_alias simuliris.stacked_borrows.bor_semantics.memory_read]
def memoryRead (α : Stacks) (cids : CallIdSet) (l : Loc) (tg : Tag) (n : Nat) : Option Stacks :=
  forEach α l n false fun stk => do
    let nstk' ← access1 stk .read tg cids
    return nstk'.2

@[rocq_alias simuliris.stacked_borrows.bor_semantics.memory_written]
def memoryWritten (α : Stacks) (cids : CallIdSet) (l : Loc) (tg : Tag) (n : Nat) : Option Stacks :=
  forEach α l n false fun stk => do
    let nstk' ← access1 stk .write tg cids
    return nstk'.2

@[rocq_alias simuliris.stacked_borrows.bor_semantics.memory_deallocated]
def memoryDeallocated (α : Stacks) (cids : CallIdSet) (l : Loc) (tg : Tag) (n : Nat) :
    Option Stacks :=
  forEach α l n true fun stk => do
    dealloc1 stk tg cids
    return []

@[rocq_alias simuliris.stacked_borrows.bor_semantics.unsafe_action]
def unsafeAction {A : Type _} (f : A → Loc → Nat → Bool → Option A) (a : A) (l : Loc)
    (last frozenSize unsafeSize : Nat) : Option (A × Nat × Nat) := do
  let a' ← f a (l +ₗ last) frozenSize true
  let curOff := last + frozenSize
  let a'' ← f a' (l +ₗ curOff) unsafeSize false
  return (a'', curOff + unsafeSize, 0)

section Visit
variable {A : Type _}

mutual

/-- Traverse a non-frozen product left to right. The last offset and distance
    delimit the frozen interval pending the next UnsafeCell. -/
def visitFreezeSensitive' (l : Loc) (f : A → Loc → Nat → Bool → Option A)
    (a : A) (last curDist : Nat) : Ty → Option (A × Nat × Nat)
  | .fixedSize n => some (a, last, curDist + n)
  | .reference .. => some (a, last, curDist.succ)
  | .unsafeCell t => unsafeAction f a l last curDist (tsize t)
  | .union ts =>
    if isFreeze (.union ts) then some (a, last, curDist + tsize (.union ts))
    else unsafeAction f a l last curDist (tsize (.union ts))
  | .product ts =>
    if isFreeze (.product ts) then some (a, last, curDist + tsize (.product ts))
    else visitLR l f a last curDist ts
  | .sum ts =>
    if isFreeze (.sum ts) then some (a, last, curDist + tsize (.sum ts))
    else unsafeAction f a l last curDist (tsize (.sum ts))

def visitLR (l : Loc) (f : A → Loc → Nat → Bool → Option A)
    (a : A) (last curDist : Nat) : List Ty → Option (A × Nat × Nat)
  | [] => some (a, last, curDist)
  | t :: ts => do
    let alc ← visitFreezeSensitive' l f a last curDist t
    visitLR l f alc.1 alc.2.1 alc.2.2 ts

end

attribute [rocq_alias simuliris.stacked_borrows.bor_semantics.visit_freeze_sensitive'] visitFreezeSensitive'

end Visit

@[rocq_alias simuliris.stacked_borrows.bor_semantics.visit_freeze_sensitive]
def visitFreezeSensitive {A : Type _} (l : Loc) (t : Ty) (f : A → Loc → Nat → Bool → Option A)
    (a : A) : Option A :=
  match visitFreezeSensitive' l f a 0 0 t with
  | some (a', last', curDist') => f a' (l +ₗ last') curDist' true
  | none => none

@[rocq_alias simuliris.stacked_borrows.bor_semantics.item_insert_dedup]
def itemInsertDedup (stk : Stack) (new : Item) : Nat → Stack
  | 0 =>
    match stk with
    | [] => [new]
    | it :: _ => if new = it then stk else new :: stk
  | idx + 1 =>
    match stk[idx]?, stk[idx + 1]? with
    | none, none => stk.take (idx + 1) ++ [new] ++ stk.drop (idx + 1)
    | some left, some right =>
      if new = left then stk
      else if new = right then stk
      else stk.take (idx + 1) ++ [new] ++ stk.drop (idx + 1)
    | some it, none | none, some it =>
      if new = it then stk
      else stk.take (idx + 1) ++ [new] ++ stk.drop (idx + 1)

@[rocq_alias simuliris.stacked_borrows.bor_semantics.grant]
def grant (stk : Stack) (derivedFrom : Tag) (new : Item) (cids : CallIdSet) : Option Stack := do
  let access := if grants new.perm .write then AccessKind.write else AccessKind.read
  let idxP ← findGranting stk access derivedFrom
  match new.perm with
  | .sharedReadWrite =>
    let newIdx ← findFirstWriteIncompatible (stk.take idxP.1) idxP.2
    return itemInsertDedup stk new newIdx
  | _ =>
    let nstk' ← access1 stk access derivedFrom cids
    return itemInsertDedup nstk'.2 new 0

@[rocq_alias simuliris.stacked_borrows.bor_semantics.reborrowN]
def reborrowN (α : Stacks) (cids : CallIdSet) (l : Loc) (n : Nat)
    (oldTag newTag : Tag) (pm : Permission) (prot : Option CallId) :=
  let it := Item.mk pm newTag prot
  forEach α l n false fun stk => grant stk oldTag it cids

@[rocq_alias simuliris.stacked_borrows.bor_semantics.reborrow]
def reborrow (α : Stacks) (cids : CallIdSet) (l : Loc) (oldTag : Tag) (t : Ty)
    (kind : RefKind) (newTag : Tag) (protector : Option CallId) :=
  match kind with
  | .sharedRef | .rawRef false =>
    visitFreezeSensitive l t (fun α' l' sz frozen =>
      let perm := if frozen then Permission.sharedReadOnly else Permission.sharedReadWrite
      reborrowN α' cids l' sz oldTag newTag perm protector) α
  | .uniqueRef false =>
    reborrowN α cids l (tsize t) oldTag newTag .unique protector
  | .uniqueRef true | .rawRef true =>
    reborrowN α cids l (tsize t) oldTag newTag .sharedReadWrite protector

@[rocq_alias simuliris.stacked_borrows.bor_semantics.retag_ref]
def retagRef (α : Stacks) (cids : CallIdSet) (nxtp : PtrId) (l : Loc) (oldTag : Tag) (t : Ty)
    (kind : RefKind) (protector : Option CallId) : Option ((Tag × Stacks) × PtrId) :=
  match tsize t with
  | 0 => some ((oldTag, α), nxtp)
  | _ + 1 => do
    let newTag := match kind with
      | .rawRef _ => Tag.untagged
      | _ => Tag.tagged nxtp
    let α' ← reborrow α cids l oldTag t kind newTag protector
    return ((newTag, α'), nxtp.succ)

@[rocq_alias simuliris.stacked_borrows.bor_semantics.adding_protector]
def addingProtector (kind : RetagKind) (c : CallId) : Option CallId :=
  match kind with
  | .fnEntry => some c
  | _ => none

@[rocq_alias simuliris.stacked_borrows.bor_semantics.retag]
def retag (α : Stacks) (nxtp : PtrId) (cids : CallIdSet) (ct : CallId)
    (l : Loc) (otag : Tag) (kind : RetagKind) (pk : PointerKind) (tr : Ty) :
    Option ((Tag × Stacks) × PtrId) :=
  let qualify : Option (RefKind × Option CallId) :=
    match pk, kind with
    | .refPtr .mutable, _ => some (.uniqueRef (isTwoPhase kind), addingProtector kind ct)
    | .refPtr .immutable, _ => some (.sharedRef, addingProtector kind ct)
    | .rawPtr m, .rawRt => some (.rawRef (decide (m = .mutable)), none)
    | .boxPtr, _ => some (.uniqueRef false, none)
    | .rawPtr _, _ => none
  match qualify with
  | some (rkind, protector) => retagRef α cids nxtp l otag tr rkind protector
  | none => some ((otag, α), nxtp)

@[rocq_alias simuliris.stacked_borrows.bor_semantics.tag_included]
def tagIncluded (tg : Tag) (nxtp : PtrId) : Prop :=
  match tg with
  | .tagged t => t < nxtp
  | .untagged => True

scoped infix:55 " <t " => tagIncluded

@[rocq_alias simuliris.stacked_borrows.bor_semantics.tag_values_included]
def tagValuesIncluded (v : Value) (nxtp : PtrId) :=
  ∀ l tg, Scalar.ptr l tg ∈ v → tg <t nxtp

scoped infix:55 " <<t " => tagValuesIncluded

@[instance, rocq_alias simuliris.stacked_borrows.bor_semantics.tag_included_dec]
opaque tagIncludedDec (tg : Tag) (nxtp : PtrId) : Decidable (tg <t nxtp) := by
  cases tg <;> unfold tagIncluded <;> infer_instance

@[instance, rocq_alias simuliris.stacked_borrows.bor_semantics.tag_values_included_dec]
opaque tagValuesIncludedDec (v : Value) (nxtp : PtrId) : Decidable (v <<t nxtp) := by
  cases v with
  | nil => exact isTrue fun _ _ h => (List.not_mem_nil h).elim
  | cons sc v =>
    have ih := tagValuesIncludedDec v nxtp
    cases sc with
    | poison | «int» | fnPtr | callId =>
      cases ih with
      | isTrue h =>
        apply isTrue
        intro l tg hm
        rcases List.mem_cons.mp hm with he | hin
        · contradiction
        · exact h l tg hin
      | isFalse h => exact isFalse fun he => h fun l tg hin => he l tg (List.mem_cons_of_mem _ hin)
    | ptr l tg =>
      by_cases hd : tg <t nxtp
      · cases ih with
        | isTrue h =>
          apply isTrue
          intro l' tg' hm
          rcases List.mem_cons.mp hm with he | hin
          · cases he
            exact hd
          · exact h _ _ hin
        | isFalse h => exact isFalse fun he => h fun l tg hin => he l tg (List.mem_cons_of_mem _ hin)
      · cases ih <;> exact isFalse fun he => hd (he l tg List.mem_cons_self)

@[rocq_alias simuliris.stacked_borrows.bor_semantics.bor_step]
inductive BorStep (α : Stacks) (cids : CallIdSet) (nxtp : PtrId) (nxtc : CallId) :
    Event → Stacks → CallIdSet → PtrId → CallId → Prop where
  | alloc x t :
    BorStep α cids nxtp nxtc (.alloc x (.tagged nxtp) t)
      (initStacks α x (tsize t) (.tagged nxtp)) cids nxtp.succ nxtc
  | copy α' l tg t vl (acc : memoryRead α cids l tg (tsize t) = some α') :
    BorStep α cids nxtp nxtc (.copy l tg t vl) α' cids nxtp nxtc
  | copyFail l tg t (acc : memoryRead α cids l tg (tsize t) = none) :
    BorStep α cids nxtp nxtc (.failedCopy l tg t) α cids nxtp nxtc
  | write α' l tg t vl (acc : memoryWritten α cids l tg (tsize t) = some α') :
    BorStep α cids nxtp nxtc (.write l tg t vl) α' cids nxtp nxtc
  | dealloc α' l tg t (acc : memoryDeallocated α cids l tg (tsize t) = some α') :
    BorStep α cids nxtp nxtc (.dealloc l tg t) α' cids nxtp nxtc
  | initCall :
    BorStep α cids nxtp nxtc (.initCall nxtc) α ({nxtc} ∪ cids) nxtp nxtc.succ
  | endCall c (el : c ∈ cids) :
    BorStep α cids nxtp nxtc (.endCall c) α (cids \ {c}) nxtp nxtc
  | retag α' nxtp' l otag ntag t kind pk c (el : c ∈ cids)
      (ret : retag α nxtp cids c l otag kind pk t = some ((ntag, α'), nxtp')) :
    BorStep α cids nxtp nxtc (.retag l otag ntag pk t kind c) α' cids nxtp' nxtc

attribute [rocq_alias simuliris.stacked_borrows.bor_semantics.AllocIS] BorStep.alloc
attribute [rocq_alias simuliris.stacked_borrows.bor_semantics.CopyIS] BorStep.copy
attribute [rocq_alias simuliris.stacked_borrows.bor_semantics.CopyFailIS] BorStep.copyFail
attribute [rocq_alias simuliris.stacked_borrows.bor_semantics.WriteIS] BorStep.write
attribute [rocq_alias simuliris.stacked_borrows.bor_semantics.DeallocIS] BorStep.dealloc
attribute [rocq_alias simuliris.stacked_borrows.bor_semantics.InitCallIS] BorStep.initCall
attribute [rocq_alias simuliris.stacked_borrows.bor_semantics.EndCallIS] BorStep.endCall
attribute [rocq_alias simuliris.stacked_borrows.bor_semantics.RetagIS] BorStep.retag

end Simuliris.StackedBorrows
