/-
Copyright (c) Iris developers and Simuliris developers
Released under the BSD 3-Clause license as described in LICENSE.
Port of simuliris/theories/stacked_borrows/lang_base.v at 669e5f6.
-/
module

public import Simuliris.Std.Binders
public import Simuliris.StackedBorrows.Type
public import Simuliris.StackedBorrows.Locations

/- Original Stacked Borrows development
https://gitlab.mpi-sws.org/FP/stacked-borrows -/


/-! Call identifiers, borrow stacks, expressions, results and events. -/

@[expose] public section

namespace Simuliris.StackedBorrows

@[rocq_alias simuliris.stacked_borrows.lang_base.call_id]
abbrev CallId := Nat

@[rocq_alias simuliris.stacked_borrows.lang_base.call_id_set]
abbrev CallIdSet := GSet CallId

@[rocq_alias simuliris.stacked_borrows.lang_base.ptr_id]
abbrev PtrId := Nat

@[rocq_alias simuliris.stacked_borrows.lang_base.tag]
inductive Tag where
  | tagged (t : PtrId)
  | untagged

attribute [rocq_alias simuliris.stacked_borrows.lang_base.Tagged] Tag.tagged
attribute [rocq_alias simuliris.stacked_borrows.lang_base.Untagged] Tag.untagged

deriving instance DecidableEq for Tag
attribute [rocq_alias simuliris.stacked_borrows.lang_base.tag_eq_dec] instDecidableEqTag

@[instance, rocq_alias simuliris.stacked_borrows.lang_base.tag_countable]
opaque tagCountable : Pos.Countable Tag :=
  .ofPartialInverse (B := PtrId ⊕ Unit)
    (fun | .tagged t => .inl t | .untagged => .inr ())
    (fun | .inl t => some (.tagged t) | .inr _ => some .untagged)
    (fun tg => by cases tg <;> rfl)

@[rocq_alias simuliris.stacked_borrows.lang_base.permission]
inductive Permission where
  | unique
  | sharedReadWrite
  | sharedReadOnly
  | disabled

attribute [rocq_alias simuliris.stacked_borrows.lang_base.Unique] Permission.unique
attribute [rocq_alias simuliris.stacked_borrows.lang_base.SharedReadWrite] Permission.sharedReadWrite
attribute [rocq_alias simuliris.stacked_borrows.lang_base.SharedReadOnly] Permission.sharedReadOnly
attribute [rocq_alias simuliris.stacked_borrows.lang_base.Disabled] Permission.disabled

deriving instance DecidableEq for Permission
attribute [rocq_alias simuliris.stacked_borrows.lang_base.permission_eq_dec] instDecidableEqPermission

@[instance, rocq_alias simuliris.stacked_borrows.lang_base.permission_countable]
opaque permissionCountable : Pos.Countable Permission :=
  .ofPartialInverse (B := Nat)
    (fun | .unique => 0 | .sharedReadWrite => 1 | .sharedReadOnly => 2 | .disabled => 3)
    (fun
      | 0 => some .unique
      | 1 => some .sharedReadWrite
      | 2 => some .sharedReadOnly
      | _ => some .disabled)
    (fun p => by cases p <;> rfl)

@[rocq_alias simuliris.stacked_borrows.lang_base.item]
structure Item where
  perm : Permission
  tg : Tag
  protector : Option CallId

attribute [rocq_alias simuliris.stacked_borrows.lang_base.mkItem] Item.mk
attribute [rocq_alias simuliris.stacked_borrows.lang_base.perm] Item.perm
attribute [rocq_alias simuliris.stacked_borrows.lang_base.tg] Item.tg
attribute [rocq_alias simuliris.stacked_borrows.lang_base.protector] Item.protector

deriving instance DecidableEq for Item
attribute [rocq_alias simuliris.stacked_borrows.lang_base.item_eq_dec] instDecidableEqItem

@[rocq_alias simuliris.stacked_borrows.lang_base.stack]
abbrev Stack := List Item

@[rocq_alias simuliris.stacked_borrows.lang_base.stacks]
abbrev Stacks := GMap Loc Stack

@[rocq_alias simuliris.stacked_borrows.lang_base.retag_kind]
inductive RetagKind where
  | fnEntry
  | twoPhase
  | rawRt
  | default

attribute [rocq_alias simuliris.stacked_borrows.lang_base.FnEntry] RetagKind.fnEntry
attribute [rocq_alias simuliris.stacked_borrows.lang_base.TwoPhase] RetagKind.twoPhase
attribute [rocq_alias simuliris.stacked_borrows.lang_base.RawRt] RetagKind.rawRt
attribute [rocq_alias simuliris.stacked_borrows.lang_base.Default] RetagKind.default

@[rocq_alias simuliris.stacked_borrows.lang_base.is_two_phase]
def isTwoPhase : RetagKind → Bool
  | .twoPhase => true
  | _ => false

@[rocq_alias simuliris.stacked_borrows.lang_base.bin_op]
inductive BinOp where
  | add
  | sub
  | eq
  | lt
  | le
  | offset

attribute [rocq_alias simuliris.stacked_borrows.lang_base.AddOp] BinOp.add
attribute [rocq_alias simuliris.stacked_borrows.lang_base.SubOp] BinOp.sub
attribute [rocq_alias simuliris.stacked_borrows.lang_base.EqOp] BinOp.eq
attribute [rocq_alias simuliris.stacked_borrows.lang_base.LtOp] BinOp.lt
attribute [rocq_alias simuliris.stacked_borrows.lang_base.LeOp] BinOp.le
attribute [rocq_alias simuliris.stacked_borrows.lang_base.OffsetOp] BinOp.offset

@[rocq_alias simuliris.stacked_borrows.lang_base.fname]
abbrev FName := Ident

@[rocq_alias simuliris.stacked_borrows.lang_base.scalar]
inductive Scalar where
  | poison
  | int (n : Int)
  | ptr (l : Loc) (tg : Tag)
  | fnPtr (fn : FName)
  | callId (c : CallId)

attribute [rocq_alias simuliris.stacked_borrows.lang_base.ScPoison] Scalar.poison
attribute [rocq_alias simuliris.stacked_borrows.lang_base.ScInt] Scalar.int
attribute [rocq_alias simuliris.stacked_borrows.lang_base.ScPtr] Scalar.ptr
attribute [rocq_alias simuliris.stacked_borrows.lang_base.ScFnPtr] Scalar.fnPtr
attribute [rocq_alias simuliris.stacked_borrows.lang_base.ScCallId] Scalar.callId

@[rocq_alias simuliris.stacked_borrows.lang_base.value]
abbrev Value := List Scalar

@[rocq_alias simuliris.stacked_borrows.lang_base.expr]
inductive Expr where
  | val (v : Value)
  | var (x : Ident)
  | call (e₁ e₂ : Expr)
  | initCall
  | endCall (e : Expr)
  | proj (e₁ e₂ : Expr)
  | conc (e₁ e₂ : Expr)
  | binOp (op : BinOp) (e₁ e₂ : Expr)
  | place (l : Loc) (tg : Tag) (t : Ty)
  | deref (e : Expr) (t : Ty)
  | ref (e : Expr)
  | copy (e : Expr)
  | write (e₁ e₂ : Expr)
  | alloc (t : Ty)
  | free (e : Expr)
  | retag (e₁ e₂ : Expr) (pk : PointerKind) (t : Ty) (kind : RetagKind)
  | let_ (x : Binder) (e₁ e₂ : Expr)
  | case_ (e : Expr) (el : List Expr)
  | fork (e : Expr)
  | while_ (e₁ e₂ : Expr)

attribute [rocq_alias simuliris.stacked_borrows.lang_base.Val] Expr.val
attribute [rocq_alias simuliris.stacked_borrows.lang_base.Var] Expr.var
attribute [rocq_alias simuliris.stacked_borrows.lang_base.Call] Expr.call
attribute [rocq_alias simuliris.stacked_borrows.lang_base.InitCall] Expr.initCall
attribute [rocq_alias simuliris.stacked_borrows.lang_base.EndCall] Expr.endCall
attribute [rocq_alias simuliris.stacked_borrows.lang_base.Proj] Expr.proj
attribute [rocq_alias simuliris.stacked_borrows.lang_base.Conc] Expr.conc
attribute [rocq_alias simuliris.stacked_borrows.lang_base.BinOp] Expr.binOp
attribute [rocq_alias simuliris.stacked_borrows.lang_base.Place] Expr.place
attribute [rocq_alias simuliris.stacked_borrows.lang_base.Deref] Expr.deref
attribute [rocq_alias simuliris.stacked_borrows.lang_base.Ref] Expr.ref
attribute [rocq_alias simuliris.stacked_borrows.lang_base.Copy] Expr.copy
attribute [rocq_alias simuliris.stacked_borrows.lang_base.Write] Expr.write
attribute [rocq_alias simuliris.stacked_borrows.lang_base.Alloc] Expr.alloc
attribute [rocq_alias simuliris.stacked_borrows.lang_base.Free] Expr.free
attribute [rocq_alias simuliris.stacked_borrows.lang_base.Retag] Expr.retag
attribute [rocq_alias simuliris.stacked_borrows.lang_base.Let] Expr.let_
attribute [rocq_alias simuliris.stacked_borrows.lang_base.Case] Expr.case_
attribute [rocq_alias simuliris.stacked_borrows.lang_base.Fork] Expr.fork
attribute [rocq_alias simuliris.stacked_borrows.lang_base.While] Expr.while_

mutual

def isClosed (xs : List Ident) : Expr → Bool
  | .val _ | .place .. | .alloc _ | .initCall => true
  | .var x => decide (x ∈ xs)
  | .binOp _ a b | .write a b | .while_ a b | .conc a b | .proj a b | .call a b
  | .retag a b _ _ _ => isClosed xs a && isClosed xs b
  | .let_ x a b => isClosed xs a && isClosed (binderList x ++ xs) b
  | .case_ e el => isClosed xs e && isClosedList xs el
  | .fork e | .copy e | .deref e _ | .ref e | .free e | .endCall e => isClosed xs e

def isClosedList (xs : List Ident) : List Expr → Bool
  | [] => true
  | e :: es => isClosed xs e && isClosedList xs es

end

attribute [rocq_alias simuliris.stacked_borrows.lang_base.is_closed] isClosed

theorem isClosedList_eq_all (xs : List Ident) (el : List Expr) :
    isClosedList xs el = el.all (isClosed xs) := by
  induction el with
  | nil => rfl
  | cons e el ih => rw [isClosedList, List.all_cons, ih]

@[rocq_alias simuliris.stacked_borrows.lang_base.Closed]
class Closed (xs : List Ident) (e : Expr) : Prop where
  closed : isClosed xs e

attribute [rocq_alias simuliris.stacked_borrows.lang_base.closed] Closed.closed

@[rocq_alias simuliris.stacked_borrows.lang_base.closed_proof_irrel]
instance closed_proof_irrel (xs : List Ident) (e : Expr) : Subsingleton (Closed xs e) :=
  ⟨fun _ _ => rfl⟩

@[instance, rocq_alias simuliris.stacked_borrows.lang_base.closed_decision]
opaque closed_decision (xs : List Ident) (e : Expr) : Decidable (Closed xs e) :=
  decidable_of_iff (isClosed xs e = true) ⟨Closed.mk, fun h => h.closed⟩

@[rocq_alias simuliris.stacked_borrows.lang_base.result]
inductive Result where
  | val (v : Value)
  | place (l : Loc) (tg : Tag) (t : Ty)

attribute [rocq_alias simuliris.stacked_borrows.lang_base.ValR] Result.val
attribute [rocq_alias simuliris.stacked_borrows.lang_base.PlaceR] Result.place

@[rocq_alias simuliris.stacked_borrows.lang_base.of_result]
def ofResult : Result → Expr
  | .val v => .val v
  | .place l tg t => .place l tg t

@[rocq_alias simuliris.stacked_borrows.lang_base.to_result]
def toResult : Expr → Option Result
  | .val v => some (.val v)
  | .place l tg t => some (.place l tg t)
  | _ => none

@[rocq_alias simuliris.stacked_borrows.lang_base.to_value]
def toValue : Expr → Option Value
  | .val v => some v
  | _ => none

@[rocq_alias simuliris.stacked_borrows.lang_base.of_value]
def ofValue (v : Value) : Expr := .val v

@[rocq_alias simuliris.stacked_borrows.lang_base.to_fname]
def toFName (e : Expr) : Option FName :=
  match toValue e with
  | some [.fnPtr fn] => some fn
  | _ => none

@[rocq_alias simuliris.stacked_borrows.lang_base.of_fname]
def ofFName (fn : FName) : Expr := .val [.fnPtr fn]

@[rocq_alias simuliris.stacked_borrows.lang_base.of_call]
def ofCall (f : FName) (r : Result) : Expr := .call (ofFName f) (ofResult r)

@[rocq_alias simuliris.stacked_borrows.lang_base.to_call]
def toCall : Expr → Option (FName × Result)
  | .call e₁ e₂ =>
    match toFName e₁ with
    | some fn => (toResult e₂).map (Prod.mk fn)
    | none => none
  | _ => none

@[rocq_alias simuliris.stacked_borrows.lang_base.is_Some_to_value_result]
theorem isSome_toValue_result (e : Expr) (h : (toValue e).isSome) : (toResult e).isSome := by
  cases e <;> simp [toValue, toResult] at *

@[rocq_alias simuliris.stacked_borrows.lang_base.Val_to_value]
theorem val_toValue (e : Expr) (v : Value) (h : toValue e = some v) : Expr.val v = e := by
  cases e <;> cases h
  rfl

@[rocq_alias simuliris.stacked_borrows.lang_base.list_Forall_to_value]
theorem list_forall_toValue (es : List Expr) :
    (∀ e ∈ es, (toValue e).isSome) ↔ ∃ vs : List Value, es = vs.map Expr.val := by
  induction es with
  | nil => exact ⟨fun _ => ⟨[], rfl⟩, fun _ _ h => (List.not_mem_nil h).elim⟩
  | cons e es ih =>
    constructor
    · intro h
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (h e List.mem_cons_self)
      obtain ⟨vs, he⟩ := ih.mp (fun a ha => h _ (List.mem_cons_of_mem _ ha))
      exact ⟨v :: vs, by rw [List.map_cons, val_toValue _ _ hv, he]⟩
    · rintro ⟨_|⟨v, vs⟩, he⟩
      · contradiction
      rw [List.map_cons] at he
      obtain ⟨rfl, he'⟩ := List.cons.inj he
      intro a ha
      rcases List.mem_cons.mp ha with rfl | hm
      · rfl
      · exact ih.mpr ⟨vs, he'⟩ a hm

@[rocq_alias simuliris.stacked_borrows.lang_base.mem]
abbrev Mem := GMap Loc Scalar

@[rocq_alias simuliris.stacked_borrows.lang_base.event]
inductive Event where
  | alloc (l : Loc) (lbor : Tag) (t : Ty)
  | dealloc (l : Loc) (lbor : Tag) (t : Ty)
  | copy (l : Loc) (lbor : Tag) (t : Ty) (v : Value)
  | failedCopy (l : Loc) (lbor : Tag) (t : Ty)
  | write (l : Loc) (lbor : Tag) (t : Ty) (v : Value)
  | initCall (c : CallId)
  | endCall (c : CallId)
  | retag (l : Loc) (otag ntag : Tag) (pk : PointerKind) (t : Ty) (kind : RetagKind) (c : CallId)
  | silent

attribute [rocq_alias simuliris.stacked_borrows.lang_base.AllocEvt] Event.alloc
attribute [rocq_alias simuliris.stacked_borrows.lang_base.DeallocEvt] Event.dealloc
attribute [rocq_alias simuliris.stacked_borrows.lang_base.CopyEvt] Event.copy
attribute [rocq_alias simuliris.stacked_borrows.lang_base.FailedCopyEvt] Event.failedCopy
attribute [rocq_alias simuliris.stacked_borrows.lang_base.WriteEvt] Event.write
attribute [rocq_alias simuliris.stacked_borrows.lang_base.InitCallEvt] Event.initCall
attribute [rocq_alias simuliris.stacked_borrows.lang_base.EndCallEvt] Event.endCall
attribute [rocq_alias simuliris.stacked_borrows.lang_base.RetagEvt] Event.retag
attribute [rocq_alias simuliris.stacked_borrows.lang_base.SilentEvt] Event.silent

end Simuliris.StackedBorrows
