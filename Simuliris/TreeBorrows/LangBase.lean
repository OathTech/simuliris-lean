/-
Copyright (c) Iris developers and Simuliris developers
Released under the BSD 3-Clause license as described in LICENSE.
Port of simuliris/theories/tree_borrows/lang_base.v at 669e5f6.
-/
module

public import Simuliris.Std.Binders
public import Simuliris.TreeBorrows.Locations
public import Simuliris.TreeBorrows.Tree

/- Original Stacked Borrows development
https://gitlab.mpi-sws.org/FP/stacked-borrows -/


/-! Per-location permissions, borrow trees, expressions, results and events. -/

@[expose] public section

namespace Simuliris.TreeBorrows

@[rocq_alias simuliris.tree_borrows.lang_base.call_id]
abbrev CallId := Nat

@[rocq_alias simuliris.tree_borrows.lang_base.call_id_set]
abbrev CallIdSet := GSet CallId

@[rocq_alias simuliris.tree_borrows.lang_base.tag]
abbrev Tag := Nat

@[rocq_alias simuliris.tree_borrows.lang_base.interior_mut]
inductive InteriorMut where
  | interiorMut
  | tyFrz

attribute [rocq_alias simuliris.tree_borrows.lang_base.InteriorMut] InteriorMut.interiorMut
attribute [rocq_alias simuliris.tree_borrows.lang_base.TyFrz] InteriorMut.tyFrz

deriving instance DecidableEq for InteriorMut
attribute [rocq_alias simuliris.tree_borrows.lang_base.interior_mut_eq_dec] instDecidableEqInteriorMut

@[instance, rocq_alias simuliris.tree_borrows.lang_base.interior_mut_countable]
opaque interiorMutCountable : Pos.Countable InteriorMut :=
  .ofPartialInverse (B := Bool) (fun | .interiorMut => true | .tyFrz => false)
    (fun v => some (if v then .interiorMut else .tyFrz)) (fun x => by cases x <;> rfl)

@[rocq_alias simuliris.tree_borrows.lang_base.res_conflicted]
inductive ResConflicted where
  | conflicted
  | activable

attribute [rocq_alias simuliris.tree_borrows.lang_base.ResConflicted] ResConflicted.conflicted
attribute [rocq_alias simuliris.tree_borrows.lang_base.ResActivable] ResConflicted.activable

deriving instance DecidableEq for ResConflicted
attribute [rocq_alias simuliris.tree_borrows.lang_base.res_conflicted_eq_dec] instDecidableEqResConflicted

@[instance, rocq_alias simuliris.tree_borrows.lang_base.res_conflicted_countable]
opaque resConflictedCountable : Pos.Countable ResConflicted :=
  .ofPartialInverse (B := Bool) (fun | .conflicted => true | .activable => false)
    (fun v => some (if v then .conflicted else .activable)) (fun x => by cases x <;> rfl)

@[rocq_alias simuliris.tree_borrows.lang_base.permission]
inductive Permission where
  | cell
  | reserved (confl : ResConflicted)
  | reservedIM
  | active
  | frozen
  | disabled

attribute [rocq_alias simuliris.tree_borrows.lang_base.Cell] Permission.cell
attribute [rocq_alias simuliris.tree_borrows.lang_base.Reserved] Permission.reserved
attribute [rocq_alias simuliris.tree_borrows.lang_base.ReservedIM] Permission.reservedIM
attribute [rocq_alias simuliris.tree_borrows.lang_base.Active] Permission.active
attribute [rocq_alias simuliris.tree_borrows.lang_base.Frozen] Permission.frozen
attribute [rocq_alias simuliris.tree_borrows.lang_base.Disabled] Permission.disabled

deriving instance DecidableEq for Permission
attribute [rocq_alias simuliris.tree_borrows.lang_base.permission_eq_dec] instDecidableEqPermission

@[instance, rocq_alias simuliris.tree_borrows.lang_base.permission_countable]
opaque permissionCountable : Pos.Countable Permission :=
  .ofPartialInverse (B := Nat ⊕ ResConflicted)
    (fun
      | .cell => .inl 4
      | .reserved c => .inr c
      | .reservedIM => .inl 3
      | .active => .inl 0
      | .frozen => .inl 1
      | .disabled => .inl 2)
    (fun s => some (match s with
      | .inl 4 => .cell
      | .inr c => .reserved c
      | .inl 3 => .reservedIM
      | .inl 0 => .active
      | .inl 1 => .frozen
      | .inl _ => .disabled))
    (fun p => by cases p <;> rfl)

@[rocq_alias simuliris.tree_borrows.lang_base.prot_strong]
inductive ProtStrong where
  | strong
  | weak

attribute [rocq_alias simuliris.tree_borrows.lang_base.ProtStrong] ProtStrong.strong
attribute [rocq_alias simuliris.tree_borrows.lang_base.ProtWeak] ProtStrong.weak

deriving instance DecidableEq for ProtStrong
attribute [rocq_alias simuliris.tree_borrows.lang_base.prot_strong_eq_dec] instDecidableEqProtStrong

@[instance, rocq_alias simuliris.tree_borrows.lang_base.prot_strong_countable]
opaque protStrongCountable : Pos.Countable ProtStrong :=
  .ofLeftInverse (B := Bool) (fun | .strong => true | .weak => false)
    (fun v => if v then .strong else .weak) (fun x => by cases x <;> rfl)

@[rocq_alias simuliris.tree_borrows.lang_base.protector]
structure Protector where
  strong : ProtStrong
  call : CallId

attribute [rocq_alias simuliris.tree_borrows.lang_base.mkProtector] Protector.mk
attribute [rocq_alias simuliris.tree_borrows.lang_base.strong] Protector.strong
attribute [rocq_alias simuliris.tree_borrows.lang_base.call] Protector.call

deriving instance DecidableEq for Protector
attribute [rocq_alias simuliris.tree_borrows.lang_base.protector_eq_dec] instDecidableEqProtector

@[instance, rocq_alias simuliris.tree_borrows.lang_base.protector_countable]
opaque protectorCountable : Pos.Countable Protector :=
  .ofLeftInverse (B := ProtStrong × CallId) (fun p => (p.strong, p.call))
    (fun p => ⟨p.1, p.2⟩) (fun _ => rfl)

@[rocq_alias simuliris.tree_borrows.lang_base.perm_init]
inductive PermInit where
  | init
  | lazy

attribute [rocq_alias simuliris.tree_borrows.lang_base.PermInit] PermInit.init
attribute [rocq_alias simuliris.tree_borrows.lang_base.PermLazy] PermInit.lazy

deriving instance DecidableEq for PermInit
attribute [rocq_alias simuliris.tree_borrows.lang_base.perm_init_eq_dec] instDecidableEqPermInit

@[rocq_alias simuliris.tree_borrows.lang_base.most_init]
def mostInit : PermInit → PermInit → PermInit
  | .init, _ => .init
  | .lazy, p' => p'

@[rocq_alias simuliris.tree_borrows.lang_base.lazy_permission]
structure LazyPermission where
  initialized : PermInit
  perm : Permission

attribute [rocq_alias simuliris.tree_borrows.lang_base.mkPerm] LazyPermission.mk
attribute [rocq_alias simuliris.tree_borrows.lang_base.initialized] LazyPermission.initialized
attribute [rocq_alias simuliris.tree_borrows.lang_base.perm] LazyPermission.perm

deriving instance DecidableEq for LazyPermission
attribute [rocq_alias simuliris.tree_borrows.lang_base.lazy_perm_eq_dec] instDecidableEqLazyPermission

@[rocq_alias simuliris.tree_borrows.lang_base.permissions]
abbrev Permissions := GMap Int LazyPermission

@[rocq_alias simuliris.tree_borrows.lang_base.item]
structure Item where
  itag : Tag
  iprot : Option Protector
  initp : Permission
  iperm : Permissions

attribute [rocq_alias simuliris.tree_borrows.lang_base.mkItem] Item.mk
attribute [rocq_alias simuliris.tree_borrows.lang_base.itag] Item.itag
attribute [rocq_alias simuliris.tree_borrows.lang_base.iprot] Item.iprot
attribute [rocq_alias simuliris.tree_borrows.lang_base.initp] Item.initp
attribute [rocq_alias simuliris.tree_borrows.lang_base.iperm] Item.iperm

deriving instance DecidableEq for Item
attribute [rocq_alias simuliris.tree_borrows.lang_base.item_eq_dec] instDecidableEqItem

@[rocq_alias simuliris.tree_borrows.lang_base.item_lookup]
def itemLookup (it : Item) (l : Int) : LazyPermission :=
  it.iperm[l]?.getD ⟨.lazy, it.initp⟩

@[rocq_alias simuliris.tree_borrows.lang_base.trees]
abbrev Trees := GMap Block (Tree Item)

@[rocq_alias simuliris.tree_borrows.lang_base.retag_kind]
inductive RetagKind where
  | fnEntry
  | default

attribute [rocq_alias simuliris.tree_borrows.lang_base.FnEntry] RetagKind.fnEntry
attribute [rocq_alias simuliris.tree_borrows.lang_base.Default] RetagKind.default

@[rocq_alias simuliris.tree_borrows.lang_base.bin_op]
inductive BinOp where
  | add
  | sub
  | eq
  | lt
  | le
  | offset

attribute [rocq_alias simuliris.tree_borrows.lang_base.AddOp] BinOp.add
attribute [rocq_alias simuliris.tree_borrows.lang_base.SubOp] BinOp.sub
attribute [rocq_alias simuliris.tree_borrows.lang_base.EqOp] BinOp.eq
attribute [rocq_alias simuliris.tree_borrows.lang_base.LtOp] BinOp.lt
attribute [rocq_alias simuliris.tree_borrows.lang_base.LeOp] BinOp.le
attribute [rocq_alias simuliris.tree_borrows.lang_base.OffsetOp] BinOp.offset

@[rocq_alias simuliris.tree_borrows.lang_base.fname]
abbrev FName := Ident

@[rocq_alias simuliris.tree_borrows.lang_base.scalar]
inductive Scalar where
  | poison
  | int (n : Int)
  | ptr (l : Loc) (tg : Tag)
  | fnPtr (fn : FName)
  | callId (c : CallId)

attribute [rocq_alias simuliris.tree_borrows.lang_base.ScPoison] Scalar.poison
attribute [rocq_alias simuliris.tree_borrows.lang_base.ScInt] Scalar.int
attribute [rocq_alias simuliris.tree_borrows.lang_base.ScPtr] Scalar.ptr
attribute [rocq_alias simuliris.tree_borrows.lang_base.ScFnPtr] Scalar.fnPtr
attribute [rocq_alias simuliris.tree_borrows.lang_base.ScCallId] Scalar.callId

@[rocq_alias simuliris.tree_borrows.lang_base.value]
abbrev Value := List Scalar

@[rocq_alias simuliris.tree_borrows.lang_base.access_kind]
inductive AccessKind where
  | read
  | write

attribute [rocq_alias simuliris.tree_borrows.lang_base.AccessRead] AccessKind.read
attribute [rocq_alias simuliris.tree_borrows.lang_base.AccessWrite] AccessKind.write

@[rocq_alias simuliris.tree_borrows.lang_base.access_visibility]
inductive AccessVisibility where
  | visibleAll
  | onlyNonChildren

attribute [rocq_alias simuliris.tree_borrows.lang_base.VisibleAll] AccessVisibility.visibleAll
attribute [rocq_alias simuliris.tree_borrows.lang_base.OnlyNonChildren] AccessVisibility.onlyNonChildren

@[rocq_alias simuliris.tree_borrows.lang_base.immediaity]
inductive Immediacy where
  | immediate
  | furtherAway

attribute [rocq_alias simuliris.tree_borrows.lang_base.Immediate] Immediacy.immediate
attribute [rocq_alias simuliris.tree_borrows.lang_base.FurtherAway] Immediacy.furtherAway

@[rocq_alias simuliris.tree_borrows.lang_base.foreign_rel_pos]
inductive ForeignRelPos where
  | parent (direct : Immediacy)
  | cousin

attribute [rocq_alias simuliris.tree_borrows.lang_base.Parent] ForeignRelPos.parent
attribute [rocq_alias simuliris.tree_borrows.lang_base.Cousin] ForeignRelPos.cousin

@[rocq_alias simuliris.tree_borrows.lang_base.child_rel_pos]
inductive ChildRelPos where
  | strict (direct : Immediacy)
  | this

attribute [rocq_alias simuliris.tree_borrows.lang_base.Strict] ChildRelPos.strict
attribute [rocq_alias simuliris.tree_borrows.lang_base.This] ChildRelPos.this

@[rocq_alias simuliris.tree_borrows.lang_base.rel_pos]
inductive RelPos where
  | foreign (pos : ForeignRelPos)
  | child (pos : ChildRelPos)

attribute [rocq_alias simuliris.tree_borrows.lang_base.Foreign] RelPos.foreign
attribute [rocq_alias simuliris.tree_borrows.lang_base.Child] RelPos.child

@[instance, rocq_alias simuliris.tree_borrows.lang_base.access_kind_eq_dec]
opaque instDecidableEqAccessKind : DecidableEq AccessKind := by
  intro x y
  cases x <;> cases y <;> simp <;> infer_instance

@[instance, rocq_alias simuliris.tree_borrows.lang_base.access_visibility_eq_dec]
opaque instDecidableEqAccessVisibility : DecidableEq AccessVisibility := by
  intro x y
  cases x <;> cases y <;> simp <;> infer_instance

@[instance, rocq_alias simuliris.tree_borrows.lang_base.immediaity_eq_dec]
opaque instDecidableEqImmediacy : DecidableEq Immediacy := by
  intro x y
  cases x <;> cases y <;> simp <;> infer_instance

@[instance, rocq_alias simuliris.tree_borrows.lang_base.foreign_rel_pos_eq_dec]
opaque instDecidableEqForeignRelPos : DecidableEq ForeignRelPos := by
  intro x y
  cases x <;> cases y <;> simp <;> infer_instance

@[instance, rocq_alias simuliris.tree_borrows.lang_base.child_rel_pos_eq_dec]
opaque instDecidableEqChildRelPos : DecidableEq ChildRelPos := by
  intro x y
  cases x <;> cases y <;> simp <;> infer_instance

@[instance, rocq_alias simuliris.tree_borrows.lang_base.rel_pos_eq_dec]
opaque instDecidableEqRelPos : DecidableEq RelPos := by
  intro x y
  cases x <;> cases y <;> simp <;> infer_instance

@[instance, rocq_alias simuliris.tree_borrows.lang_base.access_kind_countable]
opaque accessKindCountable : Pos.Countable AccessKind :=
  .ofPartialInverse (B := Bool) (fun | .read => true | .write => false)
    (fun v => some (if v then .read else .write)) (fun x => by cases x <;> rfl)

@[rocq_alias simuliris.tree_borrows.lang_base.pointer_kind]
inductive PointerKind where
  | box
  | mutRef
  | shrRef

attribute [rocq_alias simuliris.tree_borrows.lang_base.Box] PointerKind.box
attribute [rocq_alias simuliris.tree_borrows.lang_base.MutRef] PointerKind.mutRef
attribute [rocq_alias simuliris.tree_borrows.lang_base.ShrRef] PointerKind.shrRef

deriving instance DecidableEq for PointerKind
attribute [rocq_alias simuliris.tree_borrows.lang_base.pointer_kind_eq_dec] instDecidableEqPointerKind

@[instance, rocq_alias simuliris.tree_borrows.lang_base.pointer_kind_countable]
opaque pointerKindCountable : Pos.Countable PointerKind :=
  .ofPartialInverse (B := Unit ⊕ Unit ⊕ Unit)
    (fun | .box => .inl () | .mutRef => .inr (.inl ()) | .shrRef => .inr (.inr ()))
    (fun
      | .inl _ => some .box
      | .inr (.inl _) => some .mutRef
      | .inr (.inr _) => some .shrRef)
    (fun pk => by cases pk <;> rfl)

@[rocq_alias simuliris.tree_borrows.lang_base.expr]
inductive Expr where
  | val (v : Value)
  | var (x : Ident)
  | call (e₁ e₂ : Expr)
  | initCall
  | endCall (e : Expr)
  | proj (e₁ e₂ : Expr)
  | conc (e₁ e₂ : Expr)
  | binOp (op : BinOp) (e₁ e₂ : Expr)
  | place (l : Loc) (tg : Tag) (sz : Nat)
  | deref (e : Expr) (sz : Nat)
  | ref (e : Expr)
  | copy (e : Expr)
  | write (e₁ e₂ : Expr)
  | alloc (sz : Nat)
  | free (e : Expr)
  | retag (e₁ e₂ : Expr) (pk : PointerKind) (im : InteriorMut) (sz : Nat) (kind : RetagKind)
  | let_ (x : Binder) (e₁ e₂ : Expr)
  | case_ (e : Expr) (el : List Expr)
  | fork (e : Expr)
  | while_ (e₁ e₂ : Expr)

attribute [rocq_alias simuliris.tree_borrows.lang_base.Val] Expr.val
attribute [rocq_alias simuliris.tree_borrows.lang_base.Var] Expr.var
attribute [rocq_alias simuliris.tree_borrows.lang_base.Call] Expr.call
attribute [rocq_alias simuliris.tree_borrows.lang_base.InitCall] Expr.initCall
attribute [rocq_alias simuliris.tree_borrows.lang_base.EndCall] Expr.endCall
attribute [rocq_alias simuliris.tree_borrows.lang_base.Proj] Expr.proj
attribute [rocq_alias simuliris.tree_borrows.lang_base.Conc] Expr.conc
attribute [rocq_alias simuliris.tree_borrows.lang_base.BinOp] Expr.binOp
attribute [rocq_alias simuliris.tree_borrows.lang_base.Place] Expr.place
attribute [rocq_alias simuliris.tree_borrows.lang_base.Deref] Expr.deref
attribute [rocq_alias simuliris.tree_borrows.lang_base.Ref] Expr.ref
attribute [rocq_alias simuliris.tree_borrows.lang_base.Copy] Expr.copy
attribute [rocq_alias simuliris.tree_borrows.lang_base.Write] Expr.write
attribute [rocq_alias simuliris.tree_borrows.lang_base.Alloc] Expr.alloc
attribute [rocq_alias simuliris.tree_borrows.lang_base.Free] Expr.free
attribute [rocq_alias simuliris.tree_borrows.lang_base.Retag] Expr.retag
attribute [rocq_alias simuliris.tree_borrows.lang_base.Let] Expr.let_
attribute [rocq_alias simuliris.tree_borrows.lang_base.Case] Expr.case_
attribute [rocq_alias simuliris.tree_borrows.lang_base.Fork] Expr.fork
attribute [rocq_alias simuliris.tree_borrows.lang_base.While] Expr.while_

mutual

def isClosed (xs : List Ident) : Expr → Bool
  | .val _ | .place .. | .alloc _ | .initCall => true
  | .var x => decide (x ∈ xs)
  | .binOp _ a b | .write a b | .while_ a b | .conc a b | .proj a b | .call a b
  | .retag a b _ _ _ _ => isClosed xs a && isClosed xs b
  | .let_ x a b => isClosed xs a && isClosed (binderList x ++ xs) b
  | .case_ e el => isClosed xs e && isClosedList xs el
  | .fork e | .copy e | .deref e _ | .ref e | .free e | .endCall e => isClosed xs e

def isClosedList (xs : List Ident) : List Expr → Bool
  | [] => true
  | e :: es => isClosed xs e && isClosedList xs es

end

attribute [rocq_alias simuliris.tree_borrows.lang_base.is_closed] isClosed

theorem isClosedList_eq_all (xs : List Ident) (el : List Expr) :
    isClosedList xs el = el.all (isClosed xs) := by
  induction el with
  | nil => rfl
  | cons e el ih => rw [isClosedList, List.all_cons, ih]

@[rocq_alias simuliris.tree_borrows.lang_base.Closed]
class Closed (xs : List Ident) (e : Expr) : Prop where
  closed : isClosed xs e

attribute [rocq_alias simuliris.tree_borrows.lang_base.closed] Closed.closed

@[rocq_alias simuliris.tree_borrows.lang_base.closed_proof_irrel]
instance closed_proof_irrel (xs : List Ident) (e : Expr) : Subsingleton (Closed xs e) :=
  ⟨fun _ _ => rfl⟩

@[instance, rocq_alias simuliris.tree_borrows.lang_base.closed_decision]
opaque closed_decision (xs : List Ident) (e : Expr) : Decidable (Closed xs e) :=
  decidable_of_iff (isClosed xs e = true) ⟨Closed.mk, fun h => h.closed⟩

@[rocq_alias simuliris.tree_borrows.lang_base.result]
inductive Result where
  | val (v : Value)
  | place (l : Loc) (tg : Tag) (sz : Nat)

attribute [rocq_alias simuliris.tree_borrows.lang_base.ValR] Result.val
attribute [rocq_alias simuliris.tree_borrows.lang_base.PlaceR] Result.place

@[rocq_alias simuliris.tree_borrows.lang_base.of_result]
def ofResult : Result → Expr
  | .val v => .val v
  | .place l tg t => .place l tg t

@[rocq_alias simuliris.tree_borrows.lang_base.to_result]
def toResult : Expr → Option Result
  | .val v => some (.val v)
  | .place l tg t => some (.place l tg t)
  | _ => none

@[rocq_alias simuliris.tree_borrows.lang_base.to_value]
def toValue : Expr → Option Value
  | .val v => some v
  | _ => none

@[rocq_alias simuliris.tree_borrows.lang_base.of_value]
def ofValue (v : Value) : Expr := .val v

@[rocq_alias simuliris.tree_borrows.lang_base.to_fname]
def toFName (e : Expr) : Option FName :=
  match toValue e with
  | some [.fnPtr fn] => some fn
  | _ => none

@[rocq_alias simuliris.tree_borrows.lang_base.of_fname]
def ofFName (fn : FName) : Expr := .val [.fnPtr fn]

@[rocq_alias simuliris.tree_borrows.lang_base.of_call]
def ofCall (f : FName) (r : Result) : Expr := .call (ofFName f) (ofResult r)

@[rocq_alias simuliris.tree_borrows.lang_base.to_call]
def toCall : Expr → Option (FName × Result)
  | .call e₁ e₂ =>
    match toFName e₁ with
    | some fn => (toResult e₂).map (Prod.mk fn)
    | none => none
  | _ => none

@[rocq_alias simuliris.tree_borrows.lang_base.is_Some_to_value_result]
theorem isSome_toValue_result (e : Expr) (h : (toValue e).isSome) : (toResult e).isSome := by
  cases e <;> simp [toValue, toResult] at *

@[rocq_alias simuliris.tree_borrows.lang_base.Val_to_value]
theorem val_toValue (e : Expr) (v : Value) (h : toValue e = some v) : Expr.val v = e := by
  cases e <;> cases h
  rfl

@[rocq_alias simuliris.tree_borrows.lang_base.list_Forall_to_value]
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

@[rocq_alias simuliris.tree_borrows.lang_base.mem]
abbrev Mem := GMap Loc Scalar

@[rocq_alias simuliris.tree_borrows.lang_base.event]
inductive Event where
  | alloc (alloc : Block) (lbor : Tag) (range : Range')
  | dealloc (alloc : Block) (lbor : Tag) (range : Range')
  | copy (alloc : Block) (lbor : Tag) (range : Range') (v : Value)
  | write (alloc : Block) (lbor : Tag) (range : Range') (v : Value)
  | initCall (c : CallId)
  | endCall (c : CallId)
  | retag (alloc : Block) (range : Range') (otag ntag : Tag) (pk : PointerKind)
      (im : InteriorMut) (c : CallId) (rk : RetagKind)
  | silent

attribute [rocq_alias simuliris.tree_borrows.lang_base.AllocEvt] Event.alloc
attribute [rocq_alias simuliris.tree_borrows.lang_base.DeallocEvt] Event.dealloc
attribute [rocq_alias simuliris.tree_borrows.lang_base.CopyEvt] Event.copy
attribute [rocq_alias simuliris.tree_borrows.lang_base.WriteEvt] Event.write
attribute [rocq_alias simuliris.tree_borrows.lang_base.InitCallEvt] Event.initCall
attribute [rocq_alias simuliris.tree_borrows.lang_base.EndCallEvt] Event.endCall
attribute [rocq_alias simuliris.tree_borrows.lang_base.RetagEvt] Event.retag
attribute [rocq_alias simuliris.tree_borrows.lang_base.SilentEvt] Event.silent

end Simuliris.TreeBorrows
