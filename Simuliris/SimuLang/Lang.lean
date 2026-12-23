/-
Copyright (c) Iris developers and Simuliris developers
Released under the BSD 3-Clause license as described in LICENSE.
Port of simuliris/theories/simulang/lang.v at 669e5f6.
-/
module

public import Simuliris.Std.Binders
public import Simuliris.Std.GenTree
public import Iris.Std.BitOp
public import Iris.Algebra.OFE
public import Iris.Algebra.StepIndexFinite
public import Simuliris.Simulation.Language
public import Simuliris.SimuLang.Locations

/-! SimuLang evaluates arguments right to left. Allocation records dynamic
blocks permanently, including after partial or complete deallocation. -/

@[expose] public section

namespace Simuliris.SimuLang
open GMap
namespace SimpLang

@[rocq_alias simuliris.simulang.lang.simp_lang.fname]
abbrev FName := Ident

/-- Poison is a unit-like value excluded from safe comparisons with itself. -/
@[rocq_alias simuliris.simulang.lang.simp_lang.base_lit]
inductive BaseLit where
  | int (n : Int)
  | bool (b : Bool)
  | unit
  | poison
  | loc (l : Loc)
  | fn (fn : FName)

attribute [rocq_alias simuliris.simulang.lang.simp_lang.LitInt] BaseLit.int
attribute [rocq_alias simuliris.simulang.lang.simp_lang.LitBool] BaseLit.bool
attribute [rocq_alias simuliris.simulang.lang.simp_lang.LitUnit] BaseLit.unit
attribute [rocq_alias simuliris.simulang.lang.simp_lang.LitPoison] BaseLit.poison
attribute [rocq_alias simuliris.simulang.lang.simp_lang.LitLoc] BaseLit.loc
attribute [rocq_alias simuliris.simulang.lang.simp_lang.LitFn] BaseLit.fn

@[rocq_alias simuliris.simulang.lang.simp_lang.un_op]
inductive UnOp where
  | neg
  | minus

attribute [rocq_alias simuliris.simulang.lang.simp_lang.NegOp] UnOp.neg
attribute [rocq_alias simuliris.simulang.lang.simp_lang.MinusUnOp] UnOp.minus

@[rocq_alias simuliris.simulang.lang.simp_lang.bin_op]
inductive BinOp where
  | plus
  | minus
  | mult
  | quot
  | rem
  | and
  | or
  | xor
  | shiftL
  | shiftR
  | le
  | lt
  | eq
  | offset

attribute [rocq_alias simuliris.simulang.lang.simp_lang.PlusOp] BinOp.plus
attribute [rocq_alias simuliris.simulang.lang.simp_lang.MinusOp] BinOp.minus
attribute [rocq_alias simuliris.simulang.lang.simp_lang.MultOp] BinOp.mult
attribute [rocq_alias simuliris.simulang.lang.simp_lang.QuotOp] BinOp.quot
attribute [rocq_alias simuliris.simulang.lang.simp_lang.RemOp] BinOp.rem
attribute [rocq_alias simuliris.simulang.lang.simp_lang.AndOp] BinOp.and
attribute [rocq_alias simuliris.simulang.lang.simp_lang.OrOp] BinOp.or
attribute [rocq_alias simuliris.simulang.lang.simp_lang.XorOp] BinOp.xor
attribute [rocq_alias simuliris.simulang.lang.simp_lang.ShiftLOp] BinOp.shiftL
attribute [rocq_alias simuliris.simulang.lang.simp_lang.ShiftROp] BinOp.shiftR
attribute [rocq_alias simuliris.simulang.lang.simp_lang.LeOp] BinOp.le
attribute [rocq_alias simuliris.simulang.lang.simp_lang.LtOp] BinOp.lt
attribute [rocq_alias simuliris.simulang.lang.simp_lang.EqOp] BinOp.eq
attribute [rocq_alias simuliris.simulang.lang.simp_lang.OffsetOp] BinOp.offset

@[rocq_alias simuliris.simulang.lang.simp_lang.order]
inductive Order where
  | sc
  | na1
  | na2

attribute [rocq_alias simuliris.simulang.lang.simp_lang.ScOrd] Order.sc
attribute [rocq_alias simuliris.simulang.lang.simp_lang.Na1Ord] Order.na1
attribute [rocq_alias simuliris.simulang.lang.simp_lang.Na2Ord] Order.na2

@[rocq_alias simuliris.simulang.lang.simp_lang.val]
inductive Val where
  | lit (l : BaseLit)
  | pair (v₁ v₂ : Val)
  | injL (v : Val)
  | injR (v : Val)

attribute [rocq_alias simuliris.simulang.lang.simp_lang.LitV] Val.lit
attribute [rocq_alias simuliris.simulang.lang.simp_lang.PairV] Val.pair
attribute [rocq_alias simuliris.simulang.lang.simp_lang.InjLV] Val.injL
attribute [rocq_alias simuliris.simulang.lang.simp_lang.InjRV] Val.injR

@[rocq_alias simuliris.simulang.lang.simp_lang.expr]
inductive Expr where
  | val (v : Val)
  | var (x : Ident)
  | globalVar (x : Ident)
  | let_ (x : Binder) (e₁ e₂ : Expr)
  | call (e₁ e₂ : Expr)
  | unOp (op : UnOp) (e : Expr)
  | binOp (op : BinOp) (e₁ e₂ : Expr)
  | ite (e₀ e₁ e₂ : Expr)
  | while_ (e₀ e₁ : Expr)
  | pair (e₁ e₂ : Expr)
  | fst (e : Expr)
  | snd (e : Expr)
  | injL (e : Expr)
  | injR (e : Expr)
  | match_ (e₀ : Expr) (x₁ : Binder) (e₁ : Expr) (x₂ : Binder) (e₂ : Expr)
  | fork (e : Expr)
  | allocN (e₁ e₂ : Expr)
  | freeN (e₁ e₂ : Expr)
  | load (o : Order) (e : Expr)
  | store (o : Order) (e₁ e₂ : Expr)

attribute [rocq_alias simuliris.simulang.lang.simp_lang.Val] Expr.val
attribute [rocq_alias simuliris.simulang.lang.simp_lang.Var] Expr.var
attribute [rocq_alias simuliris.simulang.lang.simp_lang.GlobalVar] Expr.globalVar
attribute [rocq_alias simuliris.simulang.lang.simp_lang.Let] Expr.let_
attribute [rocq_alias simuliris.simulang.lang.simp_lang.Call] Expr.call
attribute [rocq_alias simuliris.simulang.lang.simp_lang.UnOp] Expr.unOp
attribute [rocq_alias simuliris.simulang.lang.simp_lang.BinOp] Expr.binOp
attribute [rocq_alias simuliris.simulang.lang.simp_lang.If] Expr.ite
attribute [rocq_alias simuliris.simulang.lang.simp_lang.While] Expr.while_
attribute [rocq_alias simuliris.simulang.lang.simp_lang.Pair] Expr.pair
attribute [rocq_alias simuliris.simulang.lang.simp_lang.Fst] Expr.fst
attribute [rocq_alias simuliris.simulang.lang.simp_lang.Snd] Expr.snd
attribute [rocq_alias simuliris.simulang.lang.simp_lang.InjL] Expr.injL
attribute [rocq_alias simuliris.simulang.lang.simp_lang.InjR] Expr.injR
attribute [rocq_alias simuliris.simulang.lang.simp_lang.Match] Expr.match_
attribute [rocq_alias simuliris.simulang.lang.simp_lang.Fork] Expr.fork
attribute [rocq_alias simuliris.simulang.lang.simp_lang.AllocN] Expr.allocN
attribute [rocq_alias simuliris.simulang.lang.simp_lang.FreeN] Expr.freeN
attribute [rocq_alias simuliris.simulang.lang.simp_lang.Load] Expr.load
attribute [rocq_alias simuliris.simulang.lang.simp_lang.Store] Expr.store

@[rocq_alias simuliris.simulang.lang.simp_lang.of_val]
abbrev ofVal := Expr.val

@[rocq_alias simuliris.simulang.lang.simp_lang.to_val]
def toVal : Expr → Option Val
  | .val v => some v
  | _ => none

@[rocq_alias simuliris.simulang.lang.simp_lang.to_fname]
def toFName (e : Expr) : Option FName :=
  match toVal e with
  | some (.lit (.fn fn)) => some fn
  | _ => none

@[rocq_alias simuliris.simulang.lang.simp_lang.of_fname]
def ofFName (fn : FName) : Expr := .val (.lit (.fn fn))

@[rocq_alias simuliris.simulang.lang.simp_lang.of_call]
def ofCall (f : FName) (v : Val) : Expr := .call (ofFName f) (ofVal v)

@[rocq_alias simuliris.simulang.lang.simp_lang.to_call]
def toCall : Expr → Option (FName × Val)
  | .call e₁ e₂ =>
    match toFName e₁ with
    | some fn => (toVal e₂).map (Prod.mk fn)
    | none => none
  | _ => none

/-- Literals other than poison have unboxed representations. -/
@[rocq_alias simuliris.simulang.lang.simp_lang.lit_is_unboxed]
def LitIsUnboxed : BaseLit → Prop
  | .poison => False
  | .int _ | .bool _ | .loc _ | .fn _ | .unit => True

@[rocq_alias simuliris.simulang.lang.simp_lang.val_is_unboxed]
def ValIsUnboxed : Val → Prop
  | .lit l | .injL (.lit l) | .injR (.lit l) => LitIsUnboxed l
  | _ => False

@[rocq_alias simuliris.simulang.lang.simp_lang.lit_is_unboxed_dec]
instance litIsUnboxedDec (l : BaseLit) : Decidable (LitIsUnboxed l) := by
  cases l <;> unfold LitIsUnboxed <;> infer_instance

@[rocq_alias simuliris.simulang.lang.simp_lang.val_is_unboxed_dec]
instance valIsUnboxedDec (v : Val) : Decidable (ValIsUnboxed v) := by
  cases v with
  | lit | pair => unfold ValIsUnboxed; infer_instance
  | injL v | injR v => cases v <;> unfold ValIsUnboxed <;> infer_instance

@[rocq_alias simuliris.simulang.lang.simp_lang.vals_compare_safe]
abbrev ValsCompareSafe (vₗ v₁ : Val) := ValIsUnboxed vₗ ∨ ValIsUnboxed v₁

@[rocq_alias simuliris.simulang.lang.simp_lang.lock_state]
inductive LockState where
  | write
  | read (n : Nat)

attribute [rocq_alias simuliris.simulang.lang.simp_lang.WSt] LockState.write
attribute [rocq_alias simuliris.simulang.lang.simp_lang.RSt] LockState.read

@[rocq_alias simuliris.simulang.lang.simp_lang.state]
structure State where
  heap : GMap Loc (LockState × Val)
  usedDynBlocks : GSet DynBlock
  globals : GSet Ident

attribute [rocq_alias simuliris.simulang.lang.simp_lang.State] State.mk
attribute [rocq_alias simuliris.simulang.lang.simp_lang.heap] State.heap
attribute [rocq_alias simuliris.simulang.lang.simp_lang.used_dyn_blocks] State.usedDynBlocks
attribute [rocq_alias simuliris.simulang.lang.simp_lang.globals] State.globals

@[rocq_alias simuliris.simulang.lang.simp_lang.state_init]
def stateInit (gs : GMap Ident Val) : State where
  heap := kmap globalLoc (gs.map fun _ v => (LockState.read 0, v))
  usedDynBlocks := ∅
  globals := dom gs

@[rocq_alias simuliris.simulang.lang.simp_lang.heap_wf]
def HeapWf (σ : State) : Prop :=
  ∀ b i v, σ.heap[Loc.mk (.dyn b) i]? = some v → b ∈ σ.usedDynBlocks

@[rocq_alias simuliris.simulang.lang.simp_lang.state_init_wf]
theorem stateInit_wf (gs : GMap Ident Val) : HeapWf (stateInit gs) := by
  intro b i v h
  obtain ⟨_, he, _⟩ := (lookup_kmap_some globalLoc_inj).mp h
  simp [globalLoc] at he

@[simp, rocq_alias simuliris.simulang.lang.simp_lang.to_of_val]
theorem to_of_val (v : Val) : toVal (ofVal v) = some v := by cases v <;> rfl

@[rocq_alias simuliris.simulang.lang.simp_lang.of_to_val]
theorem of_to_val (e : Expr) (v : Val) (h : toVal e = some v) : ofVal v = e := by
  cases e <;> simp [toVal] at h
  subst v
  rfl

@[rocq_alias simuliris.simulang.lang.simp_lang.of_val_inj]
theorem ofVal_inj : Function.Injective ofVal := by
  intro x y h
  exact Expr.val.inj h

@[simp, rocq_alias simuliris.simulang.lang.simp_lang.to_of_call]
theorem to_of_call (f : FName) (v : Val) : toCall (ofCall f v) = some (f, v) := rfl

@[rocq_alias simuliris.simulang.lang.simp_lang.of_to_call]
theorem of_to_call (e : Expr) (f : FName) (v : Val) (h : toCall e = some (f, v)) :
    ofCall f v = e := by
  cases e <;> simp only [toCall, reduceCtorEq] at h
  rename_i e₁ e₂
  cases e₁ <;> simp only [toFName, toVal, reduceCtorEq] at h
  rename_i w
  cases w <;> try contradiction
  rename_i l
  cases l <;> simp only [reduceCtorEq] at h
  cases e₂ <;> simp only [Option.map_none, Option.map_some, reduceCtorEq] at h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
  rfl

deriving instance DecidableEq for LockState
attribute [rocq_alias simuliris.simulang.lang.simp_lang.lock_state_eq_dec] instDecidableEqLockState

deriving instance DecidableEq for BaseLit
attribute [rocq_alias simuliris.simulang.lang.simp_lang.base_lit_eq_dec] instDecidableEqBaseLit

deriving instance DecidableEq for UnOp
attribute [rocq_alias simuliris.simulang.lang.simp_lang.un_op_eq_dec] instDecidableEqUnOp

deriving instance DecidableEq for BinOp
attribute [rocq_alias simuliris.simulang.lang.simp_lang.bin_op_eq_dec] instDecidableEqBinOp

deriving instance DecidableEq for Order
attribute [rocq_alias simuliris.simulang.lang.simp_lang.order_eq_dec] instDecidableEqOrder

deriving instance DecidableEq for Val
attribute [rocq_alias simuliris.simulang.lang.simp_lang.val_eq_dec] instDecidableEqVal

deriving instance DecidableEq for Expr
attribute [rocq_alias simuliris.simulang.lang.simp_lang.expr_eq_dec] instDecidableEqExpr

@[instance, rocq_alias simuliris.simulang.lang.simp_lang.lock_state_countable]
opaque lockStateCountable : Pos.Countable LockState :=
  .ofLeftInverse (B := Unit ⊕ Nat)
    (fun st => match st with | .read n => .inr n | .write => .inl ())
    (Sum.elim (fun _ => .write) LockState.read)
    (fun st => by cases st <;> rfl)

@[instance, rocq_alias simuliris.simulang.lang.simp_lang.base_lit_countable]
opaque baseLitCountable : Pos.Countable BaseLit :=
  .ofLeftInverse (B := (Int ⊕ Bool) ⊕ (Bool ⊕ (FName ⊕ Loc)))
    (fun l => match l with
      | .int n => .inl (.inl n)
      | .bool b => .inl (.inr b)
      | .unit => .inr (.inl false)
      | .poison => .inr (.inl true)
      | .loc l => .inr (.inr (.inr l))
      | .fn fn => .inr (.inr (.inl fn)))
    (fun l => match l with
      | .inl (.inl n) => .int n
      | .inl (.inr b) => .bool b
      | .inr (.inl false) => .unit
      | .inr (.inl true) => .poison
      | .inr (.inr (.inr l)) => .loc l
      | .inr (.inr (.inl fn)) => .fn fn)
    (fun l => by cases l <;> rfl)

@[instance, rocq_alias simuliris.simulang.lang.simp_lang.un_op_countable]
opaque unOpCountable : Pos.Countable UnOp :=
  .ofLeftInverse (B := Nat)
    (fun op => match op with
      | .neg => 0
      | .minus => 1)
    (fun n => match n with
      | 0 => .neg
      | _ => .minus)
    (fun op => by cases op <;> rfl)

@[instance, rocq_alias simuliris.simulang.lang.simp_lang.bin_op_countable]
opaque binOpCountable : Pos.Countable BinOp :=
  .ofLeftInverse (B := Nat)
    (fun op => match op with
      | .plus => 0
      | .minus => 1
      | .mult => 2
      | .quot => 3
      | .rem => 4
      | .and => 5
      | .or => 6
      | .xor => 7
      | .shiftL => 8
      | .shiftR => 9
      | .le => 10
      | .lt => 11
      | .eq => 12
      | .offset => 13)
    (fun n => match n with
      | 0 => .plus
      | 1 => .minus
      | 2 => .mult
      | 3 => .quot
      | 4 => .rem
      | 5 => .and
      | 6 => .or
      | 7 => .xor
      | 8 => .shiftL
      | 9 => .shiftR
      | 10 => .le
      | 11 => .lt
      | 12 => .eq
      | _ => .offset)
    (fun op => by cases op <;> rfl)

@[instance, rocq_alias simuliris.simulang.lang.simp_lang.order_countable]
opaque orderCountable : Pos.Countable Order :=
  .ofLeftInverse (B := Nat)
    (fun op => match op with
      | .sc => 0
      | .na1 => 1
      | .na2 => 2)
    (fun n => match n with
      | 0 => .sc
      | 1 => .na1
      | _ => .na2)
    (fun op => by cases op <;> rfl)

open Stdpp (GenTree)

def Val.encodeTree : Val → GenTree BaseLit
  | .lit l => .leaf l
  | .pair v₁ v₂ => .node 1 [Val.encodeTree v₁, Val.encodeTree v₂]
  | .injL v => .node 2 [Val.encodeTree v]
  | .injR v => .node 3 [Val.encodeTree v]

def Val.decodeTree : GenTree BaseLit → Val
  | .leaf l => .lit l
  | .node 1 [v₁, v₂] => .pair (Val.decodeTree v₁) (Val.decodeTree v₂)
  | .node 2 [v] => .injL (Val.decodeTree v)
  | .node 3 [v] => .injR (Val.decodeTree v)
  | _ => .lit .unit

@[instance, rocq_alias simuliris.simulang.lang.simp_lang.val_countable]
opaque valCountable : Pos.Countable Val :=
  .ofLeftInverse Val.encodeTree Val.decodeTree fun v => by
    induction v <;> simp_all [Val.encodeTree, Val.decodeTree]

instance : Inhabited LockState := ⟨.read 0⟩

@[rocq_alias simuliris.simulang.lang.simp_lang.state_inhabited]
instance stateInhabited : Inhabited State := ⟨⟨∅, ∅, ∅⟩⟩

@[rocq_alias simuliris.simulang.lang.simp_lang.val_inhabited]
instance valInhabited : Inhabited Val := ⟨.lit .unit⟩

@[rocq_alias simuliris.simulang.lang.simp_lang.expr_inhabited]
instance exprInhabited : Inhabited Expr := ⟨.val default⟩

section
open Iris
local stepindex Nat

@[rocq_alias simuliris.simulang.lang.simp_lang.stateO]
instance stateO : OFE State := OFE.ofDiscrete _
instance : OFE.Discrete State := ⟨fun h => h⟩

@[rocq_alias simuliris.simulang.lang.simp_lang.locO]
instance locO : OFE Loc := OFE.ofDiscrete _
instance : OFE.Discrete Loc := ⟨fun h => h⟩

@[rocq_alias simuliris.simulang.lang.simp_lang.valO]
instance valO : OFE Val := OFE.ofDiscrete _
instance : OFE.Discrete Val := ⟨fun h => h⟩

@[rocq_alias simuliris.simulang.lang.simp_lang.exprO]
instance exprO : OFE Expr := OFE.ofDiscrete _
instance : OFE.Discrete Expr := ⟨fun h => h⟩

end

/-! Evaluation contexts exclude the condition of a loop. A loop unrolls first. -/

@[rocq_alias simuliris.simulang.lang.simp_lang.ectx_item]
inductive EctxItem where
  | let_ (x : Binder) (e₂ : Expr)
  | callL (v₂ : Val)
  | callR (e₁ : Expr)
  | unOp (op : UnOp)
  | binOpL (op : BinOp) (v₂ : Val)
  | binOpR (op : BinOp) (e₁ : Expr)
  | ite (e₁ e₂ : Expr)
  | pairL (v₂ : Val)
  | pairR (e₁ : Expr)
  | fst
  | snd
  | injL
  | injR
  | match_ (x₁ : Binder) (e₁ : Expr) (x₂ : Binder) (e₂ : Expr)
  | allocNL (v₂ : Val)
  | allocNR (e₁ : Expr)
  | freeNL (v₂ : Val)
  | freeNR (e₁ : Expr)
  | load (o : Order)
  | storeL (o : Order) (v₂ : Val)
  | storeR (o : Order) (e₁ : Expr)

attribute [rocq_alias simuliris.simulang.lang.simp_lang.LetEctx] EctxItem.let_
attribute [rocq_alias simuliris.simulang.lang.simp_lang.CallLEctx] EctxItem.callL
attribute [rocq_alias simuliris.simulang.lang.simp_lang.CallREctx] EctxItem.callR
attribute [rocq_alias simuliris.simulang.lang.simp_lang.UnOpEctx] EctxItem.unOp
attribute [rocq_alias simuliris.simulang.lang.simp_lang.BinOpLEctx] EctxItem.binOpL
attribute [rocq_alias simuliris.simulang.lang.simp_lang.BinOpREctx] EctxItem.binOpR
attribute [rocq_alias simuliris.simulang.lang.simp_lang.IfEctx] EctxItem.ite
attribute [rocq_alias simuliris.simulang.lang.simp_lang.PairLEctx] EctxItem.pairL
attribute [rocq_alias simuliris.simulang.lang.simp_lang.PairREctx] EctxItem.pairR
attribute [rocq_alias simuliris.simulang.lang.simp_lang.FstEctx] EctxItem.fst
attribute [rocq_alias simuliris.simulang.lang.simp_lang.SndEctx] EctxItem.snd
attribute [rocq_alias simuliris.simulang.lang.simp_lang.InjLEctx] EctxItem.injL
attribute [rocq_alias simuliris.simulang.lang.simp_lang.InjREctx] EctxItem.injR
attribute [rocq_alias simuliris.simulang.lang.simp_lang.MatchEctx] EctxItem.match_
attribute [rocq_alias simuliris.simulang.lang.simp_lang.AllocNLEctx] EctxItem.allocNL
attribute [rocq_alias simuliris.simulang.lang.simp_lang.AllocNREctx] EctxItem.allocNR
attribute [rocq_alias simuliris.simulang.lang.simp_lang.FreeNLEctx] EctxItem.freeNL
attribute [rocq_alias simuliris.simulang.lang.simp_lang.FreeNREctx] EctxItem.freeNR
attribute [rocq_alias simuliris.simulang.lang.simp_lang.LoadEctx] EctxItem.load
attribute [rocq_alias simuliris.simulang.lang.simp_lang.StoreLEctx] EctxItem.storeL
attribute [rocq_alias simuliris.simulang.lang.simp_lang.StoreREctx] EctxItem.storeR

@[rocq_alias simuliris.simulang.lang.simp_lang.fill_item]
def fillItem (Ki : EctxItem) (e : Expr) : Expr :=
  match Ki with
  | .let_ x e₂ => .let_ x e e₂
  | .callL v₂ => .call e (.val v₂)
  | .callR e₁ => .call e₁ e
  | .unOp op => .unOp op e
  | .binOpL op v₂ => .binOp op e (.val v₂)
  | .binOpR op e₁ => .binOp op e₁ e
  | .ite e₁ e₂ => .ite e e₁ e₂
  | .pairL v₂ => .pair e (.val v₂)
  | .pairR e₁ => .pair e₁ e
  | .fst => .fst e
  | .snd => .snd e
  | .injL => .injL e
  | .injR => .injR e
  | .match_ x₁ e₁ x₂ e₂ => .match_ e x₁ e₁ x₂ e₂
  | .allocNL v₂ => .allocN e (.val v₂)
  | .allocNR e₁ => .allocN e₁ e
  | .freeNL v₂ => .freeN e (.val v₂)
  | .freeNR e₁ => .freeN e₁ e
  | .load o => .load o e
  | .storeL o v₂ => .store o e (.val v₂)
  | .storeR o e₁ => .store o e₁ e

/-! General program contexts also enter branches, loops and forked expressions. -/

@[rocq_alias simuliris.simulang.lang.simp_lang.ctx_item]
inductive CtxItem where
  | letL (x : Binder) (e₂ : Expr)
  | letR (x : Binder) (e₁ : Expr)
  | callL (e₂ : Expr)
  | callR (e₁ : Expr)
  | unOp (op : UnOp)
  | binOpL (op : BinOp) (e₂ : Expr)
  | binOpR (op : BinOp) (e₁ : Expr)
  | ifL (e₁ e₂ : Expr)
  | ifM (e₀ e₂ : Expr)
  | ifR (e₀ e₁ : Expr)
  | whileL (e₁ : Expr)
  | whileR (e₀ : Expr)
  | pairL (v₂ : Expr)
  | pairR (e₁ : Expr)
  | fst
  | snd
  | injL
  | injR
  | matchL (x₁ : Binder) (e₁ : Expr) (x₂ : Binder) (e₂ : Expr)
  | matchM (e₀ : Expr) (x₁ : Binder) (x₂ : Binder) (e₂ : Expr)
  | matchR (e₀ : Expr) (x₁ : Binder) (e₁ : Expr) (x₂ : Binder)
  | fork
  | allocNL (v₂ : Expr)
  | allocNR (e₁ : Expr)
  | freeNL (v₂ : Expr)
  | freeNR (e₁ : Expr)
  | load (o : Order)
  | storeL (o : Order) (v₂ : Expr)
  | storeR (o : Order) (e₁ : Expr)

attribute [rocq_alias simuliris.simulang.lang.simp_lang.LetLCtx] CtxItem.letL
attribute [rocq_alias simuliris.simulang.lang.simp_lang.LetRCtx] CtxItem.letR
attribute [rocq_alias simuliris.simulang.lang.simp_lang.CallLCtx] CtxItem.callL
attribute [rocq_alias simuliris.simulang.lang.simp_lang.CallRCtx] CtxItem.callR
attribute [rocq_alias simuliris.simulang.lang.simp_lang.UnOpCtx] CtxItem.unOp
attribute [rocq_alias simuliris.simulang.lang.simp_lang.BinOpLCtx] CtxItem.binOpL
attribute [rocq_alias simuliris.simulang.lang.simp_lang.BinOpRCtx] CtxItem.binOpR
attribute [rocq_alias simuliris.simulang.lang.simp_lang.IfLCtx] CtxItem.ifL
attribute [rocq_alias simuliris.simulang.lang.simp_lang.IfMCtx] CtxItem.ifM
attribute [rocq_alias simuliris.simulang.lang.simp_lang.IfRCtx] CtxItem.ifR
attribute [rocq_alias simuliris.simulang.lang.simp_lang.WhileLCtx] CtxItem.whileL
attribute [rocq_alias simuliris.simulang.lang.simp_lang.WhileRCtx] CtxItem.whileR
attribute [rocq_alias simuliris.simulang.lang.simp_lang.PairLCtx] CtxItem.pairL
attribute [rocq_alias simuliris.simulang.lang.simp_lang.PairRCtx] CtxItem.pairR
attribute [rocq_alias simuliris.simulang.lang.simp_lang.FstCtx] CtxItem.fst
attribute [rocq_alias simuliris.simulang.lang.simp_lang.SndCtx] CtxItem.snd
attribute [rocq_alias simuliris.simulang.lang.simp_lang.InjLCtx] CtxItem.injL
attribute [rocq_alias simuliris.simulang.lang.simp_lang.InjRCtx] CtxItem.injR
attribute [rocq_alias simuliris.simulang.lang.simp_lang.MatchLCtx] CtxItem.matchL
attribute [rocq_alias simuliris.simulang.lang.simp_lang.MatchMCtx] CtxItem.matchM
attribute [rocq_alias simuliris.simulang.lang.simp_lang.MatchRCtx] CtxItem.matchR
attribute [rocq_alias simuliris.simulang.lang.simp_lang.ForkCtx] CtxItem.fork
attribute [rocq_alias simuliris.simulang.lang.simp_lang.AllocNLCtx] CtxItem.allocNL
attribute [rocq_alias simuliris.simulang.lang.simp_lang.AllocNRCtx] CtxItem.allocNR
attribute [rocq_alias simuliris.simulang.lang.simp_lang.FreeNLCtx] CtxItem.freeNL
attribute [rocq_alias simuliris.simulang.lang.simp_lang.FreeNRCtx] CtxItem.freeNR
attribute [rocq_alias simuliris.simulang.lang.simp_lang.LoadCtx] CtxItem.load
attribute [rocq_alias simuliris.simulang.lang.simp_lang.StoreLCtx] CtxItem.storeL
attribute [rocq_alias simuliris.simulang.lang.simp_lang.StoreRCtx] CtxItem.storeR

@[rocq_alias simuliris.simulang.lang.simp_lang.fill_ctx_item]
def fillCtxItem (Ci : CtxItem) (e : Expr) : Expr :=
  match Ci with
  | .letL x e₂ => .let_ x e e₂
  | .letR x e₁ => .let_ x e₁ e
  | .callL e₂ => .call e e₂
  | .callR e₁ => .call e₁ e
  | .unOp op => .unOp op e
  | .binOpL op e₂ => .binOp op e e₂
  | .binOpR op e₁ => .binOp op e₁ e
  | .ifL e₁ e₂ => .ite e e₁ e₂
  | .ifM e₀ e₂ => .ite e₀ e e₂
  | .ifR e₀ e₁ => .ite e₀ e₁ e
  | .whileL e₁ => .while_ e e₁
  | .whileR e₀ => .while_ e₀ e
  | .pairL e₂ => .pair e e₂
  | .pairR e₁ => .pair e₁ e
  | .fst => .fst e
  | .snd => .snd e
  | .injL => .injL e
  | .injR => .injR e
  | .matchL x₁ e₁ x₂ e₂ => .match_ e x₁ e₁ x₂ e₂
  | .matchM e₀ x₁ x₂ e₂ => .match_ e₀ x₁ e x₂ e₂
  | .matchR e₀ x₁ e₁ x₂ => .match_ e₀ x₁ e₁ x₂ e
  | .fork => .fork e
  | .allocNL e₂ => .allocN e e₂
  | .allocNR e₁ => .allocN e₁ e
  | .freeNL e₂ => .freeN e e₂
  | .freeNR e₁ => .freeN e₁ e
  | .load o => .load o e
  | .storeL o e₂ => .store o e e₂
  | .storeR o e₁ => .store o e₁ e

@[rocq_alias simuliris.simulang.lang.simp_lang.ctx]
abbrev Ctx := List CtxItem

@[rocq_alias simuliris.simulang.lang.simp_lang.fill_ctx]
def fillCtx (C : Ctx) (e : Expr) : Expr := C.foldl (flip fillCtxItem) e

@[rocq_alias simuliris.simulang.lang.simp_lang.fill_ctx_app]
theorem fillCtx_append (C₁ C₂ : Ctx) (e : Expr) :
    fillCtx (C₁ ++ C₂) e = fillCtx C₂ (fillCtx C₁ e) := List.foldl_append

/-! Head symbols and subexpressions. -/

@[rocq_alias simuliris.simulang.lang.simp_lang.expr_head]
inductive ExprHead where
  | val (v : Val)
  | var (x : Ident)
  | globalVar (x : Ident)
  | let_ (x : Binder)
  | call
  | unOp (op : UnOp)
  | binOp (op : BinOp)
  | ite
  | while_
  | pair
  | fst
  | snd
  | injL
  | injR
  | match_ (x₁ : Binder) (x₂ : Binder)
  | fork
  | allocN
  | freeN
  | load (o : Order)
  | store (o : Order)

attribute [rocq_alias simuliris.simulang.lang.simp_lang.ValHead] ExprHead.val
attribute [rocq_alias simuliris.simulang.lang.simp_lang.VarHead] ExprHead.var
attribute [rocq_alias simuliris.simulang.lang.simp_lang.GlobalVarHead] ExprHead.globalVar
attribute [rocq_alias simuliris.simulang.lang.simp_lang.LetHead] ExprHead.let_
attribute [rocq_alias simuliris.simulang.lang.simp_lang.CallHead] ExprHead.call
attribute [rocq_alias simuliris.simulang.lang.simp_lang.UnOpHead] ExprHead.unOp
attribute [rocq_alias simuliris.simulang.lang.simp_lang.BinOpHead] ExprHead.binOp
attribute [rocq_alias simuliris.simulang.lang.simp_lang.IfHead] ExprHead.ite
attribute [rocq_alias simuliris.simulang.lang.simp_lang.WhileHead] ExprHead.while_
attribute [rocq_alias simuliris.simulang.lang.simp_lang.PairHead] ExprHead.pair
attribute [rocq_alias simuliris.simulang.lang.simp_lang.FstHead] ExprHead.fst
attribute [rocq_alias simuliris.simulang.lang.simp_lang.SndHead] ExprHead.snd
attribute [rocq_alias simuliris.simulang.lang.simp_lang.InjLHead] ExprHead.injL
attribute [rocq_alias simuliris.simulang.lang.simp_lang.InjRHead] ExprHead.injR
attribute [rocq_alias simuliris.simulang.lang.simp_lang.MatchHead] ExprHead.match_
attribute [rocq_alias simuliris.simulang.lang.simp_lang.ForkHead] ExprHead.fork
attribute [rocq_alias simuliris.simulang.lang.simp_lang.AllocNHead] ExprHead.allocN
attribute [rocq_alias simuliris.simulang.lang.simp_lang.FreeNHead] ExprHead.freeN
attribute [rocq_alias simuliris.simulang.lang.simp_lang.LoadHead] ExprHead.load
attribute [rocq_alias simuliris.simulang.lang.simp_lang.StoreHead] ExprHead.store

@[rocq_alias simuliris.simulang.lang.simp_lang.expr_split_head]
def exprSplitHead : Expr → ExprHead × List Expr
  | .val v => (.val v, [])
  | .var x => (.var x, [])
  | .globalVar x => (.globalVar x, [])
  | .let_ x e₁ e₂ => (.let_ x, [e₁, e₂])
  | .call e₁ e₂ => (.call, [e₁, e₂])
  | .unOp op e => (.unOp op, [e])
  | .binOp op e₁ e₂ => (.binOp op, [e₁, e₂])
  | .ite e₀ e₁ e₂ => (.ite, [e₀, e₁, e₂])
  | .while_ e₀ e₁ => (.while_, [e₀, e₁])
  | .pair e₁ e₂ => (.pair, [e₁, e₂])
  | .fst e => (.fst, [e])
  | .snd e => (.snd, [e])
  | .injL e => (.injL, [e])
  | .injR e => (.injR, [e])
  | .match_ e₀ x₁ e₁ x₂ e₂ => (.match_ x₁ x₂, [e₀, e₁, e₂])
  | .fork e => (.fork, [e])
  | .allocN e₁ e₂ => (.allocN, [e₁, e₂])
  | .freeN e₁ e₂ => (.freeN, [e₁, e₂])
  | .load o e => (.load o, [e])
  | .store o e₁ e₂ => (.store o, [e₁, e₂])

@[rocq_alias simuliris.simulang.lang.simp_lang.expr_split_head_inj]
theorem exprSplitHead_inj : Function.Injective exprSplitHead := by
  intro e e' h
  cases e <;> cases e' <;> first | rfl | contradiction | simp [exprSplitHead] at h ⊢ <;> grind

@[rocq_alias simuliris.simulang.lang.simp_lang.ectxi_split_head]
def ectxiSplitHead : EctxItem → ExprHead × List Expr
  | .let_ x e => (.let_ x, [e])
  | .callL v => (.call, [.val v])
  | .callR e => (.call, [e])
  | .unOp op => (.unOp op, [])
  | .binOpL op v => (.binOp op, [.val v])
  | .binOpR op e => (.binOp op, [e])
  | .ite e₁ e₂ => (.ite, [e₁, e₂])
  | .pairL v => (.pair, [.val v])
  | .pairR e => (.pair, [e])
  | .fst => (.fst, [])
  | .snd => (.snd, [])
  | .injL => (.injL, [])
  | .injR => (.injR, [])
  | .load o => (.load o, [])
  | .match_ x₁ e₁ x₂ e₂ => (.match_ x₁ x₂, [e₁, e₂])
  | .allocNL v => (.allocN, [.val v])
  | .allocNR e => (.allocN, [e])
  | .freeNL v => (.freeN, [.val v])
  | .freeNR e => (.freeN, [e])
  | .storeL o v => (.store o, [.val v])
  | .storeR o e => (.store o, [e])

@[rocq_alias simuliris.simulang.lang.simp_lang.ctxi_split_head]
def ctxiSplitHead : CtxItem → ExprHead × List Expr
  | .letL x e₂ => (.let_ x, [e₂])
  | .letR x e₁ => (.let_ x, [e₁])
  | .callL e₂ => (.call, [e₂])
  | .callR e₁ => (.call, [e₁])
  | .unOp op => (.unOp op, [])
  | .binOpL op e₂ => (.binOp op, [e₂])
  | .binOpR op e₁ => (.binOp op, [e₁])
  | .ifL e₁ e₂ => (.ite, [e₁, e₂])
  | .ifM e₀ e₂ => (.ite, [e₀, e₂])
  | .ifR e₀ e₁ => (.ite, [e₀, e₁])
  | .whileL e₁ => (.while_, [e₁])
  | .whileR e₀ => (.while_, [e₀])
  | .pairL v₂ => (.pair, [v₂])
  | .pairR e₁ => (.pair, [e₁])
  | .fst => (.fst, [])
  | .snd => (.snd, [])
  | .injL => (.injL, [])
  | .injR => (.injR, [])
  | .matchL x₁ e₁ x₂ e₂ => (.match_ x₁ x₂, [e₁, e₂])
  | .matchM e₀ x₁ x₂ e₂ => (.match_ x₁ x₂, [e₀, e₂])
  | .matchR e₀ x₁ e₁ x₂ => (.match_ x₁ x₂, [e₀, e₁])
  | .fork => (.fork, [])
  | .allocNL v₂ => (.allocN, [v₂])
  | .allocNR e₁ => (.allocN, [e₁])
  | .freeNL v₂ => (.freeN, [v₂])
  | .freeNR e₁ => (.freeN, [e₁])
  | .load o => (.load o, [])
  | .storeL o v₂ => (.store o, [v₂])
  | .storeR o e₁ => (.store o, [e₁])

/-! Substitution and function calls. -/

@[rocq_alias simuliris.simulang.lang.simp_lang.subst]
def subst (x : Ident) (v : Val) (e : Expr) : Expr :=
  match e with
  | .val _ | .globalVar _ => e
  | .var y => if x = y then .val v else .var y
  | .let_ y e₁ e₂ =>
    .let_ y (subst x v e₁) (if Binder.named x ≠ y then subst x v e₂ else e₂)
  | .call e₁ e₂ => .call (subst x v e₁) (subst x v e₂)
  | .unOp op e => .unOp op (subst x v e)
  | .binOp op e₁ e₂ => .binOp op (subst x v e₁) (subst x v e₂)
  | .ite e₀ e₁ e₂ => .ite (subst x v e₀) (subst x v e₁) (subst x v e₂)
  | .while_ e₀ e₁ => .while_ (subst x v e₀) (subst x v e₁)
  | .pair e₁ e₂ => .pair (subst x v e₁) (subst x v e₂)
  | .fst e => .fst (subst x v e)
  | .snd e => .snd (subst x v e)
  | .injL e => .injL (subst x v e)
  | .injR e => .injR (subst x v e)
  | .match_ e₀ x₁ e₁ x₂ e₂ =>
    .match_ (subst x v e₀) x₁ (if Binder.named x ≠ x₁ then subst x v e₁ else e₁)
      x₂ (if Binder.named x ≠ x₂ then subst x v e₂ else e₂)
  | .fork e => .fork (subst x v e)
  | .allocN e₁ e₂ => .allocN (subst x v e₁) (subst x v e₂)
  | .freeN e₁ e₂ => .freeN (subst x v e₁) (subst x v e₂)
  | .load o e => .load o (subst x v e)
  | .store o e₁ e₂ => .store o (subst x v e₁) (subst x v e₂)

@[rocq_alias simuliris.simulang.lang.simp_lang.subst']
def subst' (mx : Binder) (v : Val) : Expr → Expr :=
  match mx with
  | .named x => subst x v
  | .anon => id

@[rocq_alias simuliris.simulang.lang.simp_lang.func]
abbrev Func := Ident × Expr

@[rocq_alias simuliris.simulang.lang.simp_lang.apply_func]
def applyFunc (fn : Func) (v : Val) := subst fn.1 v fn.2

/-! The stepping relation. Division and remainder truncate towards zero.
The zero divisor case is stuck. -/

@[rocq_alias simuliris.simulang.lang.simp_lang.un_op_eval]
def unOpEval : UnOp → Val → Option Val
  | .neg, .lit (.bool b) => some (.lit (.bool (!b)))
  | .neg, .lit (.int n) => some (.lit (.int (~~~n)))
  | .minus, .lit (.int n) => some (.lit (.int (-n)))
  | _, _ => none

@[rocq_alias simuliris.simulang.lang.simp_lang.bin_op_eval_int]
def binOpEvalInt (op : BinOp) (n₁ n₂ : Int) : Option BaseLit :=
  match op with
  | .plus => some (.int (n₁ + n₂))
  | .minus => some (.int (n₁ - n₂))
  | .mult => some (.int (n₁ * n₂))
  | .quot => if n₂ = 0 then none else some (.int (n₁.tdiv n₂))
  | .rem => if n₂ = 0 then none else some (.int (n₁.tmod n₂))
  | .and => some (.int (n₁ &&& n₂))
  | .or => some (.int (n₁ ||| n₂))
  | .xor => some (.int (n₁ ^^^ n₂))
  | .shiftL => some (.int (n₁ <<< n₂))
  | .shiftR => some (.int (n₁ >>> n₂))
  | .le => some (.bool (decide (n₁ ≤ n₂)))
  | .lt => some (.bool (decide (n₁ < n₂)))
  | .eq => some (.bool (decide (n₁ = n₂)))
  | .offset => none

@[rocq_alias simuliris.simulang.lang.simp_lang.bin_op_eval_bool]
def binOpEvalBool (op : BinOp) (b₁ b₂ : Bool) : Option BaseLit :=
  match op with
  | .plus | .minus | .mult | .quot | .rem => none
  | .and => some (.bool (b₁ && b₂))
  | .or => some (.bool (b₁ || b₂))
  | .xor => some (.bool (b₁ ^^ b₂))
  | .shiftL | .shiftR => none
  | .le | .lt => none
  | .eq => some (.bool (decide (b₁ = b₂)))
  | .offset => none

@[rocq_alias simuliris.simulang.lang.simp_lang.bin_op_eval_loc]
def binOpEvalLoc (op : BinOp) (l₁ : Loc) (v₂ : BaseLit) : Option BaseLit :=
  match op, v₂ with
  | .offset, .int off => some (.loc (l₁ +ₗ off))
  | _, _ => none

@[rocq_alias simuliris.simulang.lang.simp_lang.bin_op_eval]
def binOpEval (op : BinOp) (v₁ v₂ : Val) : Option Val :=
  if op = .eq then
    if ValsCompareSafe v₁ v₂ then some (.lit (.bool (decide (v₁ = v₂)))) else none
  else
    match v₁, v₂ with
    | .lit (.int n₁), .lit (.int n₂) => Val.lit <$> binOpEvalInt op n₁ n₂
    | .lit (.bool b₁), .lit (.bool b₂) => Val.lit <$> binOpEvalBool op b₁ b₂
    | .lit (.loc l₁), .lit v₂ => Val.lit <$> binOpEvalLoc op l₁ v₂
    | _, _ => none

abbrev Heap := GMap Loc (LockState × Val)

@[rocq_alias simuliris.simulang.lang.simp_lang.state_upd_heap]
def stateUpdHeap (f : Heap → Heap) (σ : State) := { σ with heap := f σ.heap }

@[rocq_alias simuliris.simulang.lang.simp_lang.state_upd_used_dyn_blocks]
def stateUpdUsedDynBlocks (f : GSet DynBlock → GSet DynBlock) (σ : State) :=
  { σ with usedDynBlocks := f σ.usedDynBlocks }

@[rocq_alias simuliris.simulang.lang.simp_lang.heap_array]
def heapArray (l : Loc) : List Val → Heap
  | [] => ∅
  | v :: vs => (∅ : Heap).insert l (.read 0, v) ∪ₘ heapArray (l +ₗ 1) vs

@[rocq_alias simuliris.simulang.lang.simp_lang.heap_array_singleton]
theorem heapArray_singleton (l : Loc) (v : Val) :
    heapArray l [v] = (∅ : Heap).insert l (.read 0, v) := by
  simp [heapArray]

@[rocq_alias simuliris.simulang.lang.simp_lang.heap_array_lookup]
theorem heapArray_lookup (l : Loc) (vs : List Val) (ow : LockState × Val) (k : Loc) :
    (heapArray l vs)[k]? = some ow ↔
      ∃ (j : Int) (w : Val), 0 ≤ j ∧ k = l +ₗ j ∧ ow = (.read 0, w) ∧ vs[j.toNat]? = some w := by
  induction vs generalizing l k with
  | nil => simp [heapArray]
  | cons v vs ih =>
    rw [heapArray, singleton_union, lookup_insert_some, ih]
    constructor
    · rintro (⟨rfl, rfl⟩ | ⟨_, j, w, hj, rfl, rfl, hw⟩)
      · exact ⟨0, v, Int.le_refl _, (locAdd_zero _).symm, rfl, rfl⟩
      · refine ⟨1 + j, w, by omega, locAdd_assoc .., rfl, ?_⟩
        rw [show (1 + j).toNat = j.toNat + 1 by omega]
        exact hw
    · rintro ⟨j, w, hj, rfl, rfl, hw⟩
      by_cases hz : j = 0
      · subst j
        change some v = some w at hw
        rw [Option.some.inj hw]
        exact .inl ⟨locAdd_zero _, rfl⟩
      · right
        constructor
        · intro he
          have := locAdd_inj l (he.trans (locAdd_zero l).symm)
          exact hz this
        · rw [show j.toNat = (j - 1).toNat + 1 by omega] at hw
          refine ⟨j - 1, w, by omega, ?_, rfl, hw⟩
          rw [locAdd_assoc, show 1 + (j - 1) = j by omega]

open scoped Iris.Std.PartialMap

@[rocq_alias simuliris.simulang.lang.simp_lang.heap_array_map_disjoint]
theorem heapArray_map_disjoint (h : Heap) (l : Loc) (vs : List Val)
    (hd : ∀ i : Int, 0 ≤ i → i < vs.length → h[l +ₗ i]? = none) :
    heapArray l vs ##ₘ h := by
  apply (disjoint_spec _ _).mpr
  intro l' v₁ v₂ h₁ h₂
  obtain ⟨j, w, hj, rfl, _, hw⟩ := (heapArray_lookup ..).mp h₁
  have := List.getElem?_eq_some_iff.mp hw
  rw [hd j hj (by obtain ⟨_, _⟩ := this; omega)] at h₂
  contradiction

/-- The old heap is on the right so a singleton allocation is an insertion. -/
@[rocq_alias simuliris.simulang.lang.simp_lang.state_init_heap]
def stateInitHeap (l : Loc) (n : Int) (v : Val) (σ : State) :=
  stateUpdHeap (fun h => heapArray l (List.replicate n.toNat v) ∪ₘ h) σ

@[rocq_alias simuliris.simulang.lang.simp_lang.state_init_heap_empty]
theorem stateInitHeap_empty (l : Loc) (v : Val) (σ : State) : stateInitHeap l 0 v σ = σ := by
  cases σ
  simp [stateInitHeap, stateUpdHeap, heapArray]

@[rocq_alias simuliris.simulang.lang.simp_lang.state_init_heap_singleton]
theorem stateInitHeap_singleton (l : Loc) (v : Val) (σ : State) :
    stateInitHeap l 1 v σ = stateUpdHeap (·.insert l (.read 0, v)) σ := by
  cases σ
  simp [stateInitHeap, stateUpdHeap, heapArray, singleton_union]

@[rocq_alias simuliris.simulang.lang.simp_lang.free_mem]
def freeMem (l : Loc) (n : Nat) (σ : Heap) : Heap :=
  match n with
  | 0 => σ
  | n + 1 => (freeMem (l +ₗ 1) n σ).erase l

@[rocq_alias simuliris.simulang.lang.simp_lang.lookup_free_mem_1]
theorem lookup_freeMem_1 (l l' : Loc) (n : Nat) (σ : Heap) (hb : l.block ≠ l'.block) :
    (freeMem l n σ)[l']? = σ[l']? := by
  induction n generalizing l with
  | zero => rfl
  | succ n ih =>
    rw [freeMem, lookup_erase_ne (fun he => hb (congrArg Loc.block he.symm))]
    exact ih _ hb

@[rocq_alias simuliris.simulang.lang.simp_lang.lookup_free_mem_2]
theorem lookup_freeMem_2 (l l' : Loc) (n : Nat) (σ : Heap) (hb : l.block = l'.block)
    (hi : l.idx ≤ l'.idx ∧ l'.idx < l.idx + n) : (freeMem l n σ)[l']? = none := by
  induction n generalizing l with
  | zero => omega
  | succ n ih =>
    rw [freeMem]
    by_cases he : l.idx = l'.idx
    · have hl : l = l' := by cases l; cases l'; simp_all
      subst l
      simp
    · rw [lookup_erase_ne (fun h => he (congrArg Loc.idx h.symm))]
      exact ih _ hb (by simp only [locAdd]; omega)

@[rocq_alias simuliris.simulang.lang.simp_lang.lookup_free_mem_3]
theorem lookup_freeMem_3 (l l' : Loc) (n : Nat) (σ : Heap) (hb : l.block = l'.block)
    (hi : l'.idx < l.idx) : (freeMem l n σ)[l']? = σ[l']? := by
  induction n generalizing l with
  | zero => rfl
  | succ n ih =>
    have hne : l' ≠ l := by intro he; subst l'; omega
    rw [freeMem, lookup_erase_ne hne]
    exact ih _ hb (by simp only [locAdd]; omega)

@[rocq_alias simuliris.simulang.lang.simp_lang.lookup_free_mem_4]
theorem lookup_freeMem_4 (l l' : Loc) (n : Nat) (σ : Heap) (hb : l.block = l'.block)
    (hi : l'.idx ≥ l.idx + n) : (freeMem l n σ)[l']? = σ[l']? := by
  induction n generalizing l with
  | zero => rfl
  | succ n ih =>
    have hne : l' ≠ l := by intro he; subst l'; omega
    rw [freeMem, lookup_erase_ne hne]
    exact ih _ hb (by simp only [locAdd]; omega)

@[rocq_alias simuliris.simulang.lang.simp_lang.lookup_free_mem_Some]
theorem lookup_freeMem_some (l l' : Loc) (n : Nat) (σ : Heap) (v : LockState × Val) :
    (freeMem l n σ)[l']? = some v ↔
      σ[l']? = some v ∧ (l.block ≠ l'.block ∨ ¬ (l.idx ≤ l'.idx ∧ l'.idx < l.idx + n)) := by
  by_cases hb : l.block = l'.block
  · by_cases hlo : l'.idx < l.idx
    · rw [lookup_freeMem_3 _ _ _ _ hb hlo]
      simp [show ¬ l.idx ≤ l'.idx by omega]
    by_cases hhi : l.idx + n ≤ l'.idx
    · rw [lookup_freeMem_4 _ _ _ _ hb hhi]
      simp [show ¬ l'.idx < l.idx + n by omega]
    rw [lookup_freeMem_2 _ _ _ _ hb (by omega)]
    simp [hb, show l.idx ≤ l'.idx by omega, show l'.idx < l.idx + n by omega]
  · rw [lookup_freeMem_1 _ _ _ _ hb]
    simp [hb]

@[rocq_alias simuliris.simulang.lang.simp_lang.delete_free_mem]
theorem delete_freeMem (σ : Heap) (l : Loc) (n : Nat) (o : Int) (ho : o > 0) :
    (freeMem (l +ₗ o) n σ).erase l = freeMem (l +ₗ o) n (σ.erase l) := by
  induction n generalizing o with
  | zero => rfl
  | succ n ih =>
    rw [freeMem, erase_erase, locAdd_assoc, ih _ (by omega), freeMem, locAdd_assoc]

@[rocq_alias simuliris.simulang.lang.simp_lang.heap_wf_init_mem]
theorem heapWf_initMem (b : DynBlock) (n : Nat) (σ : State) (v : Val) (hwf : HeapWf σ) :
    HeapWf ⟨heapArray (dynLoc b) (List.replicate n v) ∪ₘ σ.heap,
      {b} ∪ σ.usedDynBlocks, σ.globals⟩ := by
  intro b' i' v' h
  dsimp at h ⊢
  rw [lookup_union] at h
  cases he : (heapArray (dynLoc b) (List.replicate n v))[Loc.mk (.dyn b') i']? with
  | some ow =>
    obtain ⟨_, _, _, hl, _⟩ := (heapArray_lookup ..).mp he
    have : b' = b := Block.dyn.inj (congrArg Loc.block hl)
    simp [this]
  | none =>
    rw [he] at h
    exact Iris.Std.LawfulSet.mem_union.mpr (.inr (hwf _ _ _ h))

@[rocq_alias simuliris.simulang.lang.simp_lang.heap_wf_free_mem]
theorem heapWf_freeMem (l : Loc) (n : Nat) (σ : State) (hwf : HeapWf σ) :
    HeapWf (stateUpdHeap (freeMem l n) σ) := by
  intro b i v h
  exact hwf _ _ v ((lookup_freeMem_some l _ n σ.heap v).mp h).1

@[rocq_alias simuliris.simulang.lang.simp_lang.heap_wf_insert]
theorem heapWf_insert (σ : State) (l : Loc) (p : LockState × Val)
    (hwf : HeapWf σ) (hl : σ.heap[l]?.isSome) :
    HeapWf (stateUpdHeap (·.insert l p) σ) := by
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hl
  intro b i v h
  rcases (lookup_insert_some (m := σ.heap) (k := l) (v := p)).mp h with ⟨rfl, _⟩ | ⟨_, hv⟩
  · exact hwf _ _ _ hw
  · exact hwf _ _ _ hv

@[rocq_alias simuliris.simulang.lang.simp_lang.ectx]
abbrev Ectx := List EctxItem

@[rocq_alias simuliris.simulang.lang.simp_lang.empty_ectx]
def emptyEctx : Ectx := []

@[rocq_alias simuliris.simulang.lang.simp_lang.ectx_compose]
def ectxCompose (K₁ K₂ : Ectx) : Ectx := K₂ ++ K₁

@[rocq_alias simuliris.simulang.lang.simp_lang.fill]
def fill (K : Ectx) (e : Expr) : Expr := K.foldl (flip fillItem) e

@[rocq_alias simuliris.simulang.lang.simp_lang.fill_app]
theorem fill_append (K₁ K₂ : Ectx) (e : Expr) :
    fill (K₁ ++ K₂) e = fill K₂ (fill K₁ e) := List.foldl_append

@[rocq_alias simuliris.simulang.lang.simp_lang.prog]
abbrev Prog := GMap FName Func

scoped infixr:55 " ;; " => Expr.let_ Binder.anon

@[rocq_alias simuliris.simulang.lang.simp_lang.base_step]
inductive BaseStep (P : Prog) : Expr → State → Expr → State → List Expr → Prop where
  | globalVar (n : Ident) (σ : State) :
      n ∈ σ.globals →
      BaseStep P (.globalVar n) σ (.val (.lit (.loc (globalLoc n)))) σ []
  | pair (v₁ v₂ : Val) (σ : State) :
      BaseStep P (.pair (.val v₁) (.val v₂)) σ (.val (.pair v₁ v₂)) σ []
  | injL (v : Val) (σ : State) :
      BaseStep P (.injL (.val v)) σ (.val (.injL v)) σ []
  | injR (v : Val) (σ : State) :
      BaseStep P (.injR (.val v)) σ (.val (.injR v)) σ []
  | let_ (x : Binder) (v₁ : Val) (e₂ e' : Expr) (σ : State) :
      e' = subst' x v₁ e₂ →
      BaseStep P (.let_ x (.val v₁) e₂) σ e' σ []
  | unOp (op : UnOp) (v v' : Val) (σ : State) :
      unOpEval op v = some v' →
      BaseStep P (.unOp op (.val v)) σ (.val v') σ []
  | binOp (op : BinOp) (v₁ v₂ v' : Val) (σ : State) :
      binOpEval op v₁ v₂ = some v' →
      BaseStep P (.binOp op (.val v₁) (.val v₂)) σ (.val v') σ []
  | ifTrue (e₁ e₂ : Expr) (σ : State) :
      BaseStep P (.ite (.val (.lit (.bool true))) e₁ e₂) σ e₁ σ []
  | ifFalse (e₁ e₂ : Expr) (σ : State) :
      BaseStep P (.ite (.val (.lit (.bool false))) e₁ e₂) σ e₂ σ []
  | while_ (e₀ e₁ : Expr) (σ : State) :
      BaseStep P (.while_ e₀ e₁) σ (.ite e₀ (e₁ ;; .while_ e₀ e₁) (.val (.lit .unit))) σ []
  | fst (v₁ v₂ : Val) (σ : State) :
      BaseStep P (.fst (.val (.pair v₁ v₂))) σ (.val v₁) σ []
  | snd (v₁ v₂ : Val) (σ : State) :
      BaseStep P (.snd (.val (.pair v₁ v₂))) σ (.val v₂) σ []
  | matchL (v : Val) (x₁ : Binder) (e₁ : Expr) (x₂ : Binder) (e₂ e' : Expr) (σ : State) :
      e' = subst' x₁ v e₁ →
      BaseStep P (.match_ (.val (.injL v)) x₁ e₁ x₂ e₂) σ e' σ []
  | matchR (v : Val) (x₁ : Binder) (e₁ : Expr) (x₂ : Binder) (e₂ e' : Expr) (σ : State) :
      e' = subst' x₂ v e₂ →
      BaseStep P (.match_ (.val (.injR v)) x₁ e₁ x₂ e₂) σ e' σ []
  | fork (e : Expr) (σ : State) :
      BaseStep P (.fork e) σ (.val (.lit .unit)) σ [e]
  | allocN (n : Int) (v : Val) (σ : State) (b : DynBlock) :
      0 < n →
      b ∉ σ.usedDynBlocks →
      (∀ i, σ.heap[dynLoc b +ₗ i]? = none) →
      BaseStep P (.allocN (.val (.lit (.int n))) (.val v)) σ
        (.val (.lit (.loc (dynLoc b))))
        (stateUpdUsedDynBlocks ({b} ∪ ·) (stateInitHeap (dynLoc b) n v σ)) []
  | freeN (l : Loc) (σ : State) (n : Int) :
      0 < n →
      blockIsDyn l.block →
      (∀ m : Int, σ.heap[l +ₗ m]?.isSome ↔ 0 ≤ m ∧ m < n) →
      BaseStep P (.freeN (.val (.lit (.int n))) (.val (.lit (.loc l)))) σ
        (.val (.lit .unit)) (stateUpdHeap (freeMem l n.toNat) σ) []
  | loadSc (l : Loc) (v : Val) (σ : State) (n : Nat) :
      σ.heap[l]? = some (.read n, v) →
      BaseStep P (.load .sc (.val (.lit (.loc l)))) σ (ofVal v) σ []
  | storeSc (l : Loc) (v v' : Val) (σ : State) :
      σ.heap[l]? = some (.read 0, v) →
      BaseStep P (.store .sc (.val (.lit (.loc l))) (.val v')) σ
        (.val (.lit .unit)) (stateUpdHeap (·.insert l (.read 0, v')) σ) []
  | loadNa1 (l : Loc) (v : Val) (σ : State) (n : Nat) :
      σ.heap[l]? = some (.read n, v) →
      BaseStep P (.load .na1 (.val (.lit (.loc l)))) σ
        (.load .na2 (.val (.lit (.loc l)))) (stateUpdHeap (·.insert l (.read (n + 1), v)) σ) []
  | loadNa2 (l : Loc) (v : Val) (σ : State) (n : Nat) :
      σ.heap[l]? = some (.read (n + 1), v) →
      BaseStep P (.load .na2 (.val (.lit (.loc l)))) σ
        (ofVal v) (stateUpdHeap (·.insert l (.read n, v)) σ) []
  | storeNa1 (l : Loc) (v v' : Val) (σ : State) :
      σ.heap[l]? = some (.read 0, v) →
      BaseStep P (.store .na1 (.val (.lit (.loc l))) (.val v')) σ
        (.store .na2 (.val (.lit (.loc l))) (.val v')) (stateUpdHeap (·.insert l (.write, v)) σ) []
  | storeNa2 (l : Loc) (v v' : Val) (σ : State) :
      σ.heap[l]? = some (.write, v) →
      BaseStep P (.store .na2 (.val (.lit (.loc l))) (.val v')) σ
        (.val (.lit .unit)) (stateUpdHeap (·.insert l (.read 0, v')) σ) []
  | call (f : FName) (v : Val) (fn : Func) (σ : State) :
      P[f]? = some fn →
      BaseStep P (.call (.val (.lit (.fn f))) (.val v)) σ (applyFunc fn v) σ []

attribute [rocq_alias simuliris.simulang.lang.simp_lang.GlobalVarS] BaseStep.globalVar
attribute [rocq_alias simuliris.simulang.lang.simp_lang.PairS] BaseStep.pair
attribute [rocq_alias simuliris.simulang.lang.simp_lang.InjLS] BaseStep.injL
attribute [rocq_alias simuliris.simulang.lang.simp_lang.InjRS] BaseStep.injR
attribute [rocq_alias simuliris.simulang.lang.simp_lang.LetS] BaseStep.let_
attribute [rocq_alias simuliris.simulang.lang.simp_lang.UnOpS] BaseStep.unOp
attribute [rocq_alias simuliris.simulang.lang.simp_lang.BinOpS] BaseStep.binOp
attribute [rocq_alias simuliris.simulang.lang.simp_lang.IfTrueS] BaseStep.ifTrue
attribute [rocq_alias simuliris.simulang.lang.simp_lang.IfFalseS] BaseStep.ifFalse
attribute [rocq_alias simuliris.simulang.lang.simp_lang.WhileS] BaseStep.while_
attribute [rocq_alias simuliris.simulang.lang.simp_lang.FstS] BaseStep.fst
attribute [rocq_alias simuliris.simulang.lang.simp_lang.SndS] BaseStep.snd
attribute [rocq_alias simuliris.simulang.lang.simp_lang.MatchLS] BaseStep.matchL
attribute [rocq_alias simuliris.simulang.lang.simp_lang.MatchRS] BaseStep.matchR
attribute [rocq_alias simuliris.simulang.lang.simp_lang.ForkS] BaseStep.fork
attribute [rocq_alias simuliris.simulang.lang.simp_lang.AllocNS] BaseStep.allocN
attribute [rocq_alias simuliris.simulang.lang.simp_lang.FreeNS] BaseStep.freeN
attribute [rocq_alias simuliris.simulang.lang.simp_lang.LoadScS] BaseStep.loadSc
attribute [rocq_alias simuliris.simulang.lang.simp_lang.StoreScS] BaseStep.storeSc
attribute [rocq_alias simuliris.simulang.lang.simp_lang.LoadNa1S] BaseStep.loadNa1
attribute [rocq_alias simuliris.simulang.lang.simp_lang.LoadNa2S] BaseStep.loadNa2
attribute [rocq_alias simuliris.simulang.lang.simp_lang.StoreNa1S] BaseStep.storeNa1
attribute [rocq_alias simuliris.simulang.lang.simp_lang.StoreNa2S] BaseStep.storeNa2
attribute [rocq_alias simuliris.simulang.lang.simp_lang.CallS] BaseStep.call

@[rocq_alias simuliris.simulang.lang.simp_lang.of_class]
def ofClass : MixinExprClass Val → Expr
  | .exprVal v => ofVal v
  | .exprCall f v => ofCall f v

@[rocq_alias simuliris.simulang.lang.simp_lang.to_class]
def toClass (e : Expr) : Option (MixinExprClass Val) :=
  match toVal e with
  | some v => some (.exprVal v)
  | none => (toCall e).map fun (fn, v) => .exprCall fn v

@[simp, rocq_alias simuliris.simulang.lang.simp_lang.to_of_class]
theorem to_of_class (m : MixinExprClass Val) : toClass (ofClass m) = some m := by
  cases m <;> rfl

@[rocq_alias simuliris.simulang.lang.simp_lang.of_to_class]
theorem of_to_class (e : Expr) (m : MixinExprClass Val) (h : toClass e = some m) :
    ofClass m = e := by
  cases m with
  | exprVal v =>
    cases e <;> simp [toClass, toVal, toCall] at h
    subst v
    rfl
  | exprCall f v =>
    cases e <;> simp only [toClass, toVal, toCall, Option.map_none, reduceCtorEq,
      Option.some.injEq] at h
    rename_i e₁ e₂
    cases e₁ <;> simp only [toFName, toVal, Option.map_none, reduceCtorEq] at h
    rename_i v₁
    cases v₁ <;> try contradiction
    rename_i l
    cases l <;> try contradiction
    cases e₂ <;> simp at h
    obtain ⟨rfl, rfl⟩ := h
    rfl

@[rocq_alias simuliris.simulang.lang.simp_lang.to_class_val]
theorem to_class_val (e : Expr) (v : Val) (h : toClass e = some (.exprVal v)) :
    toVal e = some v := by
  cases e <;> simp [toClass, toVal, toCall] at h ⊢
  exact h

@[rocq_alias simuliris.simulang.lang.simp_lang.to_class_call]
theorem to_class_call (e : Expr) (f : FName) (v : Val)
    (h : toClass e = some (.exprCall f v)) : toCall e = some (f, v) := by
  cases e <;> simp only [toClass, toVal, toCall, Option.map_none, reduceCtorEq,
    Option.some.injEq] at h
  rename_i e₁ e₂
  unfold toCall
  cases hfn : toFName e₁ <;> cases e₂ <;> simp_all [toVal]

@[rocq_alias simuliris.simulang.lang.simp_lang.to_val_class]
theorem to_val_class (e : Expr) (v : Val) (h : toVal e = some v) :
    toClass e = some (.exprVal v) := by
  cases e <;> simp_all [toClass, toVal]

@[rocq_alias simuliris.simulang.lang.simp_lang.to_call_class]
theorem to_call_class (e : Expr) (f : FName) (v : Val) (h : toCall e = some (f, v)) :
    toClass e = some (.exprCall f v) := by
  cases e <;> simp only [toCall, reduceCtorEq] at h
  rename_i e₁ e₂
  simp only [toClass, toVal, toCall]
  cases hfn : toFName e₁ <;> cases e₂ <;> simp_all [toVal]

@[rocq_alias simuliris.simulang.lang.simp_lang.fill_item_inj]
theorem fillItem_inj (Ki : EctxItem) : Function.Injective (fillItem Ki) := by
  cases Ki <;> intro e e' h <;> simpa [fillItem] using h

@[rocq_alias simuliris.simulang.lang.simp_lang.fill_inj]
theorem fill_inj (K : Ectx) : Function.Injective (fill K) := by
  induction K with
  | nil => exact fun _ _ h => h
  | cons Ki K ih => exact fun _ _ h => fillItem_inj Ki (ih h)

@[rocq_alias simuliris.simulang.lang.simp_lang.fill_item_val]
theorem fillItem_val (Ki : EctxItem) (e : Expr)
    (h : (toVal (fillItem Ki e)).isSome) : (toVal e).isSome := by
  cases Ki <;> simp [fillItem, toVal] at h

@[rocq_alias simuliris.simulang.lang.simp_lang.fill_item_val_none]
theorem fillItem_val_none (Ki : EctxItem) (e : Expr) (h : toVal e = none) :
    toVal (fillItem Ki e) = none := by
  cases he : toVal (fillItem Ki e) with
  | some v => exact False.elim (Option.not_isSome_iff_eq_none.mpr h
      (fillItem_val Ki e (Option.isSome_of_eq_some he)))
  | none => rfl

@[rocq_alias simuliris.simulang.lang.simp_lang.fill_val]
theorem fill_val (K : Ectx) (e : Expr) (h : (toVal (fill K e)).isSome) :
    (toVal e).isSome := by
  induction K generalizing e with
  | nil => exact h
  | cons Ki K ih => exact fillItem_val Ki e (ih _ h)

@[rocq_alias simuliris.simulang.lang.simp_lang.fill_val_none]
theorem fill_val_none (K : Ectx) (e : Expr) (h : toVal e = none) :
    toVal (fill K e) = none := by
  cases he : toVal (fill K e) with
  | some v => exact False.elim (Option.not_isSome_iff_eq_none.mpr h
      (fill_val K e (Option.isSome_of_eq_some he)))
  | none => rfl

@[rocq_alias simuliris.simulang.lang.simp_lang.val_base_stuck]
theorem val_base_stuck (P : Prog) (e₁ σ₁ e₂ σ₂ efs) (hs : BaseStep P e₁ σ₁ e₂ σ₂ efs) :
    toVal e₁ = none := by
  cases hs <;> rfl

/-- The operands evaluated by an immediate context must satisfy `P`. -/
def StrictOperands (P : Expr → Prop) : Expr → Prop
  | .call a b | .binOp _ a b | .pair a b | .allocN a b | .freeN a b | .store _ a b => P a ∧ P b
  | .let_ _ a _ | .unOp _ a | .ite a .. | .fst a | .snd a | .injL a | .injR a
  | .match_ a .. | .load _ a => P a
  | _ => True

theorem StrictOperands.fillItem {P : Expr → Prop} (ki : EctxItem) (e : Expr)
    (h : StrictOperands P (fillItem ki e)) : P e := by
  cases ki <;> first | exact h | exact h.1 | exact h.2

@[rocq_alias simuliris.simulang.lang.simp_lang.base_ctx_step_val]
theorem base_ctx_step_val (P : Prog) (Ki : EctxItem) (e σ₁ e₂ σ₂ efs)
    (hs : BaseStep P (fillItem Ki e) σ₁ e₂ σ₂ efs) : (toVal e).isSome := by
  suffices h : StrictOperands (fun a => (toVal a).isSome) (fillItem Ki e) from
    h.fillItem Ki e
  generalize fillItem Ki e = redex at hs ⊢
  cases hs <;> first | exact ⟨rfl, rfl⟩ | rfl | exact True.intro

@[rocq_alias simuliris.simulang.lang.simp_lang.base_step_fill_val]
theorem base_step_fill_val (P : Prog) (Ki : EctxItem) (K : Ectx) (e σ₁ e₂ σ₂ efs)
    (hs : BaseStep P (fill K (fillItem Ki e)) σ₁ e₂ σ₂ efs) : (toVal e).isSome := by
  induction K generalizing e Ki with
  | nil => exact base_ctx_step_val P Ki _ _ _ _ _ hs
  | cons Ki' K ih => exact fillItem_val Ki e (ih Ki' (fillItem Ki e) hs)

@[rocq_alias simuliris.simulang.lang.simp_lang.head_ectx_step_no_val]
theorem head_ectx_step_no_val (P : Prog) (K : Ectx) (e σ₁ e₂ σ₂ efs)
    (hn : toVal e = none) (hs : BaseStep P (fill K e) σ₁ e₂ σ₂ efs) : K = emptyEctx := by
  cases K with
  | nil => rfl
  | cons Ki K =>
    exact False.elim (Option.not_isSome_iff_eq_none.mpr hn (base_step_fill_val P Ki K e _ _ _ _ hs))

@[rocq_alias simuliris.simulang.lang.simp_lang.fill_item_no_val_inj]
theorem fillItem_no_val_inj (Ki₁ Ki₂ : EctxItem) (e₁ e₂ : Expr)
    (h₁ : toVal e₁ = none) (h₂ : toVal e₂ = none)
    (he : fillItem Ki₁ e₁ = fillItem Ki₂ e₂) : Ki₁ = Ki₂ := by
  cases Ki₂ <;> cases Ki₁ <;> first
    | rfl
    | contradiction
    | simp only [fillItem] at he
      injection he
      subst_vars
      first
      | rfl
      | contradiction
      | congr 1; apply Expr.val.inj; assumption

@[rocq_alias simuliris.simulang.lang.simp_lang.alloc_fresh]
theorem alloc_fresh (P : Prog) (v : Val) (n : Int) (σ : State) :
    let l := dynLoc (Stdpp.fresh σ.usedDynBlocks)
    0 < n → HeapWf σ →
      BaseStep P (.allocN (.val (.lit (.int n))) (.val v)) σ (.val (.lit (.loc l)))
        (stateUpdUsedDynBlocks ({Stdpp.fresh σ.usedDynBlocks} ∪ ·) (stateInitHeap l n v σ)) [] := by
  intro l hn hwf
  apply BaseStep.allocN _ _ _ _ hn
  · exact Stdpp.is_fresh _
  · intro i
    apply Option.not_isSome_iff_eq_none.mp
    intro h
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp h
    exact Stdpp.is_fresh _ (hwf _ (0 + i) w hw)

@[rocq_alias simuliris.simulang.lang.simp_lang.fill_eq]
theorem fill_eq (P : Prog) (σ₁ σ₂ e₁ e₁' e₂ K K' efs)
    (hn : toVal e₁ = none) (hs : BaseStep P e₁' σ₁ e₂ σ₂ efs) (he : fill K e₁ = fill K' e₁') :
    ∃ K'', K' = ectxCompose K K'' := by
  induction K using FromMathlib.List.reverseRec generalizing K' with
  | nil => exact ⟨K', (List.append_nil _).symm⟩
  | append_singleton K Ki ih =>
    cases K' using FromMathlib.List.reverseCases with
    | nil =>
      rw [fill_append] at he
      change fillItem Ki (fill K e₁) = e₁' at he
      rw [← he] at hs
      have hv := base_ctx_step_val P Ki _ _ _ _ _ hs
      exact False.elim (Option.not_isSome_iff_eq_none.mpr hn (fill_val K e₁ hv))
    | append_singleton K' Ki' =>
      rw [fill_append, fill_append] at he
      have hk := fillItem_no_val_inj Ki Ki' _ _ (fill_val_none K e₁ hn)
        (fill_val_none K' e₁' (val_base_stuck P _ _ _ _ _ hs)) he
      subst Ki'
      obtain ⟨K'', rfl⟩ := ih K' (fillItem_inj Ki he)
      exact ⟨K'', List.append_assoc ..⟩

/-! Parallel substitution. Each branch drops only its own binder. -/

@[rocq_alias simuliris.simulang.lang.simp_lang.subst_map]
def substMap (xs : GMap Ident Val) (e : Expr) : Expr :=
  match e with
  | .var y => if let some v := xs[y]? then .val v else .var y
  | .val v => .val v
  | .globalVar n => .globalVar n
  | .let_ x₁ e₁ e₂ => .let_ x₁ (substMap xs e₁) (substMap (binderDelete x₁ xs) e₂)
  | .call e₁ e₂ => .call (substMap xs e₁) (substMap xs e₂)
  | .unOp op e => .unOp op (substMap xs e)
  | .binOp op e₁ e₂ => .binOp op (substMap xs e₁) (substMap xs e₂)
  | .ite e₀ e₁ e₂ => .ite (substMap xs e₀) (substMap xs e₁) (substMap xs e₂)
  | .while_ e₀ e₁ => .while_ (substMap xs e₀) (substMap xs e₁)
  | .pair e₁ e₂ => .pair (substMap xs e₁) (substMap xs e₂)
  | .fst e => .fst (substMap xs e)
  | .snd e => .snd (substMap xs e)
  | .injL e => .injL (substMap xs e)
  | .injR e => .injR (substMap xs e)
  | .match_ e₀ x₁ e₁ x₂ e₂ =>
    .match_ (substMap xs e₀) x₁ (substMap (binderDelete x₁ xs) e₁)
      x₂ (substMap (binderDelete x₂ xs) e₂)
  | .fork e => .fork (substMap xs e)
  | .allocN e₁ e₂ => .allocN (substMap xs e₁) (substMap xs e₂)
  | .freeN e₁ e₂ => .freeN (substMap xs e₁) (substMap xs e₂)
  | .load o e => .load o (substMap xs e)
  | .store o e₁ e₂ => .store o (substMap xs e₁) (substMap xs e₂)

@[rocq_alias simuliris.simulang.lang.simp_lang.subst_map_empty]
theorem substMap_empty (e : Expr) : substMap ∅ e = e := by
  induction e <;> simp_all [substMap]

@[rocq_alias simuliris.simulang.lang.simp_lang.subst_map_subst]
theorem substMap_subst (map : GMap Ident Val) (x : Ident) (v : Val) (e : Expr) :
    substMap map (subst x v e) = substMap (map.insert x v) e := by
  induction e generalizing x v map <;> simp only [subst, substMap] <;> try rfl
  case var y =>
    by_cases h : x = y
    · subst x
      simp [substMap]
    · simp [h, lookup_insert_ne (Ne.symm h), substMap]
  all_goals
    simp_all only [Expr.let_.injEq, Expr.match_.injEq, true_and]
    try rfl
  all_goals
    try constructor
    all_goals
      split
      · rename_i h
        rw [binderDelete_insert _ _ _ _ (Ne.symm h)]
        apply_assumption
      · rename_i h
        simp at h
        subst_vars
        simp [binderDelete]

@[rocq_alias simuliris.simulang.lang.simp_lang.subst_subst_map]
theorem subst_substMap (x : Ident) (v : Val) (map : GMap Ident Val) (e : Expr) :
    subst x v (substMap (map.erase x) e) = substMap (map.insert x v) e := by
  induction e generalizing x v map <;> simp only [substMap, subst] <;> try rfl
  case var y =>
    by_cases h : x = y
    · subst x
      simp [subst]
    · rw [lookup_erase_ne (Ne.symm h), lookup_insert_ne (Ne.symm h)]
      cases map[y]? with
      | some w => cases w <;> rfl
      | none => simp [subst, h]
  all_goals
    simp_all only [Expr.let_.injEq, Expr.match_.injEq, true_and]
    try rfl
  all_goals
    try constructor
    all_goals
      split
      · rename_i h
        rw [binderDelete_insert _ _ _ _ (Ne.symm h), binderDelete_erase]
        apply_assumption
      · rename_i h
        simp at h
        subst_vars
        simp [binderDelete]

@[rocq_alias simuliris.simulang.lang.simp_lang.subst_map_singleton]
theorem substMap_singleton (x : Ident) (v : Val) (e : Expr) :
    substMap ((∅ : GMap Ident Val).insert x v) e = subst x v e := by
  rw [← substMap_subst, substMap_empty]

@[rocq_alias simuliris.simulang.lang.simp_lang.subst'_subst_map]
theorem subst'_substMap (b : Binder) (v : Val) (map : GMap Ident Val) (e : Expr) :
    subst' b v (substMap (binderDelete b map) e) = substMap (binderInsert b v map) e := by
  cases b with
  | anon => rfl
  | named x => exact subst_substMap x v map e

@[rocq_alias simuliris.simulang.lang.simp_lang.subst_map_subst_map]
theorem substMap_substMap (xs ys : GMap Ident Val) (e : Expr) :
    substMap xs (substMap ys e) = substMap (ys ∪ₘ xs) e := by
  induction ys using GMap.inductionOn generalizing e with
  | empty => rw [union_empty_left, substMap_empty]
  | insert x v ys _ ih =>
    rw [insert_union, ← substMap_subst (ys ∪ₘ xs), ← ih, substMap_subst]

/-! Free variables. -/

@[rocq_alias simuliris.simulang.lang.simp_lang.binder_to_ctx]
def freeVars.binderToCtx : Binder → GSet Ident
  | .named s => {s}
  | .anon => ∅

open freeVars
open Iris.Std (LawfulSet)

@[rocq_alias simuliris.simulang.lang.simp_lang.free_vars]
def freeVars : Expr → GSet Ident
  | .val _ | .globalVar _ => ∅
  | .var x => {x}
  | .let_ x e₁ e₂ => freeVars e₁ ∪ (freeVars e₂ \ binderToCtx x)
  | .match_ e₀ x₁ e₁ x₂ e₂ =>
    freeVars e₀ ∪ (freeVars e₁ \ binderToCtx x₁) ∪ (freeVars e₂ \ binderToCtx x₂)
  | .unOp _ e | .fst e | .snd e | .injL e | .injR e | .fork e | .load _ e => freeVars e
  | .call e₁ e₂ | .while_ e₁ e₂ | .binOp _ e₁ e₂ | .pair e₁ e₂
  | .allocN e₁ e₂ | .freeN e₁ e₂ | .store _ e₁ e₂ => freeVars e₁ ∪ freeVars e₂
  | .ite e₀ e₁ e₂ => freeVars e₀ ∪ freeVars e₁ ∪ freeVars e₂

@[rocq_alias simuliris.simulang.lang.simp_lang.binder_delete_eq]
protected theorem binderDelete_eq (x : Ident) (y : Binder) (xs₁ xs₂ : GMap Ident Val)
    (h : match y with
      | .named s => s ≠ x → xs₁[x]? = xs₂[x]?
      | .anon => xs₁[x]? = xs₂[x]?) :
    (binderDelete y xs₁)[x]? = (binderDelete y xs₂)[x]? := by
  cases y with
  | anon => exact h
  | named s =>
    by_cases he : s = x
    · subst s
      simp [binderDelete]
    · simp only [binderDelete, lookup_erase_ne (Ne.symm he)]
      exact h he

@[rocq_alias simuliris.simulang.lang.simp_lang.subst_map_free_vars]
theorem substMap_freeVars (xs₁ xs₂ : GMap Ident Val) (e : Expr)
    (he : ∀ x : Ident, x ∈ freeVars e → xs₁[x]? = xs₂[x]?) :
    substMap xs₁ e = substMap xs₂ e := by
  induction e generalizing xs₁ xs₂ <;> simp only [substMap, freeVars] at * <;> try rfl
  case var x => rw [he x (LawfulSet.mem_singleton.mpr rfl)]
  all_goals congr 1 <;> apply_assumption <;> intro z hz
  all_goals
    first
    | apply SimpLang.binderDelete_eq
      split <;> (try intro hne) <;> apply he <;>
        simp only [LawfulSet.mem_union, LawfulSet.mem_diff, binderToCtx,
          LawfulSet.mem_singleton, LawfulSet.mem_empty] <;> grind only
    | apply he
      first | exact hz | simp only [LawfulSet.mem_union]; grind only

@[rocq_alias simuliris.simulang.lang.simp_lang.subst_free_vars]
theorem subst_freeVars (x : Ident) (v : Val) (e : Expr) (h : x ∉ freeVars e) :
    subst x v e = e := by
  rw [← substMap_empty (subst x v e), substMap_subst]
  apply Eq.trans _ (substMap_empty e)
  apply substMap_freeVars
  intro y hy
  exact lookup_insert_ne (fun he => h (he ▸ hy))

@[rocq_alias simuliris.simulang.lang.simp_lang.free_vars_subst]
theorem freeVars_subst (x : Ident) (v : Val) (e : Expr) :
    freeVars (subst x v e) = freeVars e \ {x} := by
  induction e <;> simp only [subst, freeVars, *]
  all_goals
    repeat' split
    all_goals
      try simp only [ne_eq, Decidable.not_not] at *
      subst_vars
      apply LawfulSet.ext
      intro y
      simp only [freeVars, LawfulSet.mem_union, LawfulSet.mem_diff,
        LawfulSet.mem_singleton, LawfulSet.mem_empty, binderToCtx, *]
      grind only

@[rocq_alias simuliris.simulang.lang.simp_lang.free_vars_subst_map]
theorem freeVars_substMap (xs : GMap Ident Val) (e : Expr) :
    freeVars (substMap xs e) = freeVars e \ dom xs := by
  induction xs using GMap.inductionOn with
  | empty =>
    rw [substMap_empty]
    apply LawfulSet.ext
    intro x
    simp [LawfulSet.mem_diff]
  | insert x v xs hx ih =>
    rw [← subst_substMap, erase_eq_self hx, freeVars_subst, ih]
    apply LawfulSet.ext
    intro y
    by_cases he : y = x
    · subst y
      simp [LawfulSet.mem_diff]
    · simp [LawfulSet.mem_diff, Ne.symm he, lookup_insert_ne he]

@[rocq_alias simuliris.simulang.lang.simp_lang.simp_lang_mixin]
theorem simpLangMixin :
    LanguageMixin ofClass toClass emptyEctx ectxCompose fill substMap freeVars applyFunc BaseStep where
  to_of_class := to_of_class
  of_to_class := of_to_class
  val_base_step P v σ₁ e₂ σ₂ efs hs := by
    have := val_base_stuck P _ _ _ _ _ hs
    contradiction
  call_base_step P f v σ₁ e₂ σ₂ efs := by
    constructor
    · intro hs
      cases hs with
      | call _ _ fn _ hf => exact ⟨fn, hf, rfl, rfl, rfl⟩
    · rintro ⟨fn, hf, rfl, rfl, rfl⟩
      exact .call f v fn _ hf
  subst_map_empty := substMap_empty
  subst_map_subst_map := substMap_substMap
  subst_map_free_vars := substMap_freeVars
  free_vars_subst_map := freeVars_substMap
  fill_empty _ := rfl
  fill_comp K₁ K₂ e := (fill_append K₂ K₁ e).symm
  fill_inj := fill_inj
  fill_class K e h := by
    obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp h
    cases c with
    | exprVal v =>
      right
      have hv := to_class_val _ _ hc
      obtain ⟨v', hv'⟩ := Option.isSome_iff_exists.mp
        (fill_val K e (Option.isSome_of_eq_some hv))
      exact ⟨v', to_val_class _ _ hv'⟩
    | exprCall f v =>
      cases hv : toVal e with
      | some v' => exact .inr ⟨v', to_val_class _ _ hv⟩
      | none =>
        left
        have hcall := to_class_call _ _ _ hc
        have hnone : K ≠ emptyEctx → toCall (fill K e) = none := by
          clear hc hcall h
          cases K with
          | nil => exact fun hne => False.elim (hne rfl)
          | cons Ki K =>
            intro hne
            clear hne
            induction K generalizing Ki e with
            | nil =>
              change toCall (fillItem Ki e) = none
              cases Ki <;> try rfl
              · simp only [fillItem, toCall, toFName, hv]
              · simp only [fillItem, toCall, hv]
                split <;> rfl
            | cons Ki' K ih => exact ih _ (fillItem_val_none Ki e hv) Ki'
        apply Classical.byContradiction
        intro hne
        rw [hnone hne] at hcall
        contradiction
  step_by_val P K K' e₁' eᵣ σ₁ e₂ σ₂ efs he hn hs := by
    cases hc : toClass e₁' with
    | some c =>
      cases c with
      | exprVal v => rw [hc] at hn; exact False.elim hn
      | exprCall f v =>
        refine fill_eq P _ _ _ _ _ _ _ _ ?_ hs he
        rw [← of_to_class _ _ hc]
        rfl
    | none =>
      refine fill_eq P _ _ _ _ _ _ _ _ ?_ hs he
      cases hv : toVal e₁' with
      | none => rfl
      | some v => rw [to_val_class _ _ hv] at hc; contradiction
  base_ctx_step_val P K e σ₁ e₂ σ₂ efs hs := by
    cases hv : toVal e with
    | some v => exact .inr ⟨v, to_val_class _ _ hv⟩
    | none => exact .inl (head_ectx_step_no_val P K e _ _ _ _ hv hs)

end SimpLang

open SimpLang in
@[rocq_alias simuliris.simulang.lang.simp_lang]
-- Keep projections transparent to proof mode and rewriting in concrete clients.
abbrev simpLang : Language where
  expr := Expr
  val := Val
  func := Func
  ectx := Ectx
  state := State
  ofClass := ofClass
  toClass := toClass
  emptyEctx := emptyEctx
  compEctx := ectxCompose
  fill := fill
  substMap := substMap
  freeVars := freeVars
  applyFunc := applyFunc
  baseStep := BaseStep
  languageMixin := simpLangMixin

end Simuliris.SimuLang
