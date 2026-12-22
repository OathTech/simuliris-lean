/-
Copyright (c) Iris developers and Simuliris developers
Released under the BSD 3-Clause license as described in LICENSE.
Port of simuliris/theories/stacked_borrows/expr_semantics.v at 669e5f6.
-/
module

public import Simuliris.StackedBorrows.LangBase
public import Simuliris.StackedBorrows.Notation
public import Simuliris.StackedBorrows.Type
public import Simuliris.StackedBorrows.Locations

/- Original Stacked Borrows development
https://gitlab.mpi-sws.org/FP/stacked-borrows -/


/-! Substitution, evaluation and general contexts, and the expression side of a step. -/

@[expose] public section

namespace Simuliris.StackedBorrows
open GMap Stdpp

mutual

def subst (x : Ident) (es : Expr) : Expr → Expr
  | .var y => if y = x then es else .var y
  | .val v => .val v
  | .call a b => .call (subst x es a) (subst x es b)
  | .initCall => .initCall
  | .endCall e => .endCall (subst x es e)
  | .place l tg t => .place l tg t
  | .binOp op a b => .binOp op (subst x es a) (subst x es b)
  | .proj a b => .proj (subst x es a) (subst x es b)
  | .conc a b => .conc (subst x es a) (subst x es b)
  | .copy e => .copy (subst x es e)
  | .write a b => .write (subst x es a) (subst x es b)
  | .alloc t => .alloc t
  | .free e => .free (subst x es e)
  | .deref e t => .deref (subst x es e) t
  | .ref e => .ref (subst x es e)
  | .retag a b pk t k => .retag (subst x es a) (subst x es b) pk t k
  | .let_ y a b =>
    .let_ y (subst x es a) (if Binder.named x ≠ y then subst x es b else b)
  | .case_ e el => .case_ (subst x es e) (substList x es el)
  | .fork e => .fork (subst x es e)
  | .while_ a b => .while_ (subst x es a) (subst x es b)

def substList (x : Ident) (es : Expr) : List Expr → List Expr
  | [] => []
  | e :: el => subst x es e :: substList x es el

end

attribute [rocq_alias simuliris.stacked_borrows.expr_semantics.subst] subst

theorem substList_eq_map (x : Ident) (es : Expr) (el : List Expr) :
    substList x es el = el.map (subst x es) := by
  induction el with
  | nil => rfl
  | cons _ _ ih => rw [substList, List.map_cons, ih]

@[rocq_alias simuliris.stacked_borrows.expr_semantics.subst']
def subst' (mx : Binder) (es : Expr) : Expr → Expr :=
  match mx with
  | .named x => subst x es
  | .anon => id

@[rocq_alias simuliris.stacked_borrows.expr_semantics.subst_l]
def substL : List Binder → List Expr → Expr → Option Expr
  | [], [], e => some e
  | x :: xs, es :: esl, e => substL xs esl (subst' x es e)
  | _, _, _ => none

@[rocq_alias simuliris.stacked_borrows.expr_semantics.subst_l_is_Some]
theorem substL_isSome (xl : List Binder) (el : List Expr) (e : Expr)
    (h : xl.length = el.length) : (substL xl el e).isSome := by
  induction xl generalizing el e with
  | nil => cases el <;> simp_all [substL]
  | cons x xl ih =>
    cases el with
    | nil => simp at h
    | cons e₁ el => exact ih el _ (Nat.succ.inj h)

@[rocq_alias simuliris.stacked_borrows.expr_semantics.subst_l_is_Some_length]
theorem substL_isSome_length (xl : List Binder) (el : List Expr) (e e' : Expr)
    (h : substL xl el e = some e') : xl.length = el.length := by
  induction xl generalizing e e' el with
  | nil => cases el <;> simp_all [substL]
  | cons x xl ih =>
    cases el with
    | nil => contradiction
    | cons e₁ el => exact congrArg Nat.succ (ih el (subst' x e₁ e) e' h)

@[rocq_alias simuliris.stacked_borrows.expr_semantics.subst_l_nil_is_Some]
theorem substL_nil_isSome (el : List Expr) (e e' : Expr)
    (h : substL [] el e = some e') : e' = e := by
  have hn : el = [] := List.length_eq_zero_iff.mp (substL_isSome_length _ _ _ _ h).symm
  subst el
  exact Option.some.inj h.symm

@[rocq_alias simuliris.stacked_borrows.expr_semantics.subst_result]
theorem subst_result (x : Ident) (e : Expr) (r : Result) :
    subst x e (ofResult r) = ofResult r := by
  cases r <;> rfl

@[rocq_alias simuliris.stacked_borrows.expr_semantics.subst'_result]
theorem subst'_result (x : Binder) (e : Expr) (r : Result) :
    subst' x e (ofResult r) = ofResult r := by
  cases r <;> cases x <;> rfl

@[rocq_alias simuliris.stacked_borrows.expr_semantics.func]
abbrev Func := Ident × Expr

@[rocq_alias simuliris.stacked_borrows.expr_semantics.apply_func]
def applyFunc (fn : Func) (r : Result) := subst fn.1 r fn.2

@[rocq_alias simuliris.stacked_borrows.expr_semantics.ectx_item]
inductive EctxItem where
  | callL (r₂ : Result)
  | callR (e₁ : Expr)
  | endCall
  | binOpR (op : BinOp) (e₁ : Expr)
  | binOpL (op : BinOp) (r₂ : Result)
  | projR (e₁ : Expr)
  | projL (r₂ : Result)
  | concR (e₁ : Expr)
  | concL (r₂ : Result)
  | copy
  | writeR (e₁ : Expr)
  | writeL (r₂ : Result)
  | free
  | deref (t : Ty)
  | ref
  | retagR (e₁ : Expr) (pkind : PointerKind) (t : Ty) (kind : RetagKind)
  | retagL (r₂ : Result) (pkind : PointerKind) (t : Ty) (kind : RetagKind)
  | let_ (x : Binder) (e₂ : Expr)
  | case_ (el : List Expr)

attribute [rocq_alias simuliris.stacked_borrows.expr_semantics.CallLEctx] EctxItem.callL
attribute [rocq_alias simuliris.stacked_borrows.expr_semantics.CallREctx] EctxItem.callR
attribute [rocq_alias simuliris.stacked_borrows.expr_semantics.EndCallEctx] EctxItem.endCall
attribute [rocq_alias simuliris.stacked_borrows.expr_semantics.BinOpREctx] EctxItem.binOpR
attribute [rocq_alias simuliris.stacked_borrows.expr_semantics.BinOpLEctx] EctxItem.binOpL
attribute [rocq_alias simuliris.stacked_borrows.expr_semantics.ProjREctx] EctxItem.projR
attribute [rocq_alias simuliris.stacked_borrows.expr_semantics.ProjLEctx] EctxItem.projL
attribute [rocq_alias simuliris.stacked_borrows.expr_semantics.ConcREctx] EctxItem.concR
attribute [rocq_alias simuliris.stacked_borrows.expr_semantics.ConcLEctx] EctxItem.concL
attribute [rocq_alias simuliris.stacked_borrows.expr_semantics.CopyEctx] EctxItem.copy
attribute [rocq_alias simuliris.stacked_borrows.expr_semantics.WriteREctx] EctxItem.writeR
attribute [rocq_alias simuliris.stacked_borrows.expr_semantics.WriteLEctx] EctxItem.writeL
attribute [rocq_alias simuliris.stacked_borrows.expr_semantics.FreeEctx] EctxItem.free
attribute [rocq_alias simuliris.stacked_borrows.expr_semantics.DerefEctx] EctxItem.deref
attribute [rocq_alias simuliris.stacked_borrows.expr_semantics.RefEctx] EctxItem.ref
attribute [rocq_alias simuliris.stacked_borrows.expr_semantics.RetagREctx] EctxItem.retagR
attribute [rocq_alias simuliris.stacked_borrows.expr_semantics.RetagLEctx] EctxItem.retagL
attribute [rocq_alias simuliris.stacked_borrows.expr_semantics.LetEctx] EctxItem.let_
attribute [rocq_alias simuliris.stacked_borrows.expr_semantics.CaseEctx] EctxItem.case_

@[rocq_alias simuliris.stacked_borrows.expr_semantics.fill_item]
def fillItem : EctxItem → Expr → Expr
  | .callL r₂, e => .call e (ofResult r₂)
  | .callR e₁, e => .call e₁ e
  | .endCall, e => .endCall e
  | .binOpR op e₁, e => .binOp op e₁ e
  | .binOpL op r₂, e => .binOp op e (ofResult r₂)
  | .projR e₁, e => .proj e₁ e
  | .projL r₂, e => .proj e (ofResult r₂)
  | .concR e₁, e => .conc e₁ e
  | .concL r₂, e => .conc e (ofResult r₂)
  | .copy, e => .copy e
  | .writeR e₁, e => .write e₁ e
  | .writeL r₂, e => .write e (ofResult r₂)
  | .free, e => .free e
  | .deref t, e => .deref e t
  | .ref, e => .ref e
  | .retagL r₂ pk t kind, e => .retag e (ofResult r₂) pk t kind
  | .retagR e₁ pk t kind, e => .retag e₁ e pk t kind
  | .let_ x e₂, e => .let_ x e e₂
  | .case_ el, e => .case_ e el

@[rocq_alias simuliris.stacked_borrows.expr_semantics.ectx]
abbrev Ectx := List EctxItem

@[rocq_alias simuliris.stacked_borrows.expr_semantics.empty_ectx]
def emptyEctx : Ectx := []

@[rocq_alias simuliris.stacked_borrows.expr_semantics.ectx_compose]
def ectxCompose (k₁ k₂ : Ectx) : Ectx := k₂ ++ k₁

@[rocq_alias simuliris.stacked_borrows.expr_semantics.fill]
def fill (k : Ectx) (e : Expr) : Expr := k.foldl (flip fillItem) e

@[rocq_alias simuliris.stacked_borrows.expr_semantics.fill_app]
theorem fill_app (k₁ k₂ : Ectx) (e : Expr) : fill (k₁ ++ k₂) e = fill k₂ (fill k₁ e) :=
  List.foldl_append

@[rocq_alias simuliris.stacked_borrows.expr_semantics.ctx_item]
inductive CtxItem where
  | letL (x : Binder) (e₂ : Expr)
  | letR (x : Binder) (e₁ : Expr)
  | callL (e₂ : Expr)
  | callR (e₁ : Expr)
  | endCall
  | binOpL (op : BinOp) (e₂ : Expr)
  | binOpR (op : BinOp) (e₁ : Expr)
  | projL (e₂ : Expr)
  | projR (e₁ : Expr)
  | concL (e₂ : Expr)
  | concR (e₁ : Expr)
  | copy
  | writeL (e₂ : Expr)
  | writeR (e₁ : Expr)
  | free
  | deref (t : Ty)
  | ref
  | retagL (e₂ : Expr) (pkind : PointerKind) (t : Ty) (kind : RetagKind)
  | retagR (e₁ : Expr) (pkind : PointerKind) (t : Ty) (kind : RetagKind)
  | caseL (el : List Expr)
  | caseR (e : Expr) (el₁ el₂ : List Expr)
  | whileL (e₁ : Expr)
  | whileR (e₀ : Expr)
  | fork

attribute [rocq_alias simuliris.stacked_borrows.expr_semantics.LetLCtx] CtxItem.letL
attribute [rocq_alias simuliris.stacked_borrows.expr_semantics.LetRCtx] CtxItem.letR
attribute [rocq_alias simuliris.stacked_borrows.expr_semantics.CallLCtx] CtxItem.callL
attribute [rocq_alias simuliris.stacked_borrows.expr_semantics.CallRCtx] CtxItem.callR
attribute [rocq_alias simuliris.stacked_borrows.expr_semantics.EndCallCtx] CtxItem.endCall
attribute [rocq_alias simuliris.stacked_borrows.expr_semantics.BinOpLCtx] CtxItem.binOpL
attribute [rocq_alias simuliris.stacked_borrows.expr_semantics.BinOpRCtx] CtxItem.binOpR
attribute [rocq_alias simuliris.stacked_borrows.expr_semantics.ProjLCtx] CtxItem.projL
attribute [rocq_alias simuliris.stacked_borrows.expr_semantics.ProjRCtx] CtxItem.projR
attribute [rocq_alias simuliris.stacked_borrows.expr_semantics.ConcLCtx] CtxItem.concL
attribute [rocq_alias simuliris.stacked_borrows.expr_semantics.ConcRCtx] CtxItem.concR
attribute [rocq_alias simuliris.stacked_borrows.expr_semantics.CopyCtx] CtxItem.copy
attribute [rocq_alias simuliris.stacked_borrows.expr_semantics.WriteLCtx] CtxItem.writeL
attribute [rocq_alias simuliris.stacked_borrows.expr_semantics.WriteRCtx] CtxItem.writeR
attribute [rocq_alias simuliris.stacked_borrows.expr_semantics.FreeCtx] CtxItem.free
attribute [rocq_alias simuliris.stacked_borrows.expr_semantics.DerefCtx] CtxItem.deref
attribute [rocq_alias simuliris.stacked_borrows.expr_semantics.RefCtx] CtxItem.ref
attribute [rocq_alias simuliris.stacked_borrows.expr_semantics.RetagLCtx] CtxItem.retagL
attribute [rocq_alias simuliris.stacked_borrows.expr_semantics.RetagRCtx] CtxItem.retagR
attribute [rocq_alias simuliris.stacked_borrows.expr_semantics.CaseLCtx] CtxItem.caseL
attribute [rocq_alias simuliris.stacked_borrows.expr_semantics.CaseRCtx] CtxItem.caseR
attribute [rocq_alias simuliris.stacked_borrows.expr_semantics.WhileLCtx] CtxItem.whileL
attribute [rocq_alias simuliris.stacked_borrows.expr_semantics.WhileRCtx] CtxItem.whileR
attribute [rocq_alias simuliris.stacked_borrows.expr_semantics.ForkCtx] CtxItem.fork

@[rocq_alias simuliris.stacked_borrows.expr_semantics.fill_ctx_item]
def fillCtxItem : CtxItem → Expr → Expr
  | .letL x e₂, e => .let_ x e e₂
  | .letR x e₁, e => .let_ x e₁ e
  | .callL e₂, e => .call e e₂
  | .callR e₁, e => .call e₁ e
  | .endCall, e => .endCall e
  | .binOpL op e₂, e => .binOp op e e₂
  | .binOpR op e₁, e => .binOp op e₁ e
  | .projL e₂, e => .proj e e₂
  | .projR e₁, e => .proj e₁ e
  | .concL e₂, e => .conc e e₂
  | .concR e₁, e => .conc e₁ e
  | .copy, e => .copy e
  | .writeL e₂, e => .write e e₂
  | .writeR e₁, e => .write e₁ e
  | .free, e => .free e
  | .deref t, e => .deref e t
  | .ref, e => .ref e
  | .retagL e₂ pk t k, e => .retag e e₂ pk t k
  | .retagR e₁ pk t k, e => .retag e₁ e pk t k
  | .caseL el, e => .case_ e el
  | .caseR e₀ el₁ el₂, e => .case_ e₀ (el₁ ++ e :: el₂)
  | .whileL e₁, e => .while_ e e₁
  | .whileR e₀, e => .while_ e₀ e
  | .fork, e => .fork e

@[rocq_alias simuliris.stacked_borrows.expr_semantics.ctx]
abbrev Ctx := List CtxItem

@[rocq_alias simuliris.stacked_borrows.expr_semantics.fill_ctx]
def fillCtx (c : Ctx) (e : Expr) : Expr := c.foldl (flip fillCtxItem) e

@[rocq_alias simuliris.stacked_borrows.expr_semantics.fill_ctx_app]
theorem fillCtx_app (c₁ c₂ : Ctx) (e : Expr) :
    fillCtx (c₁ ++ c₂) e = fillCtx c₂ (fillCtx c₁ e) := List.foldl_append

@[rocq_alias simuliris.stacked_borrows.expr_semantics.expr_head]
inductive ExprHead where
  | val (v : Value)
  | var (x : Ident)
  | let_ (x : Binder)
  | call
  | initCall
  | endCall
  | proj
  | conc
  | binOp (op : BinOp)
  | place (l : Loc) (tg : Tag) (t : Ty)
  | deref (t : Ty)
  | ref
  | copy
  | write
  | alloc (t : Ty)
  | free
  | retag (pk : PointerKind) (t : Ty) (kind : RetagKind)
  | case_
  | fork
  | while_

attribute [rocq_alias simuliris.stacked_borrows.expr_semantics.ValHead] ExprHead.val
attribute [rocq_alias simuliris.stacked_borrows.expr_semantics.VarHead] ExprHead.var
attribute [rocq_alias simuliris.stacked_borrows.expr_semantics.LetHead] ExprHead.let_
attribute [rocq_alias simuliris.stacked_borrows.expr_semantics.CallHead] ExprHead.call
attribute [rocq_alias simuliris.stacked_borrows.expr_semantics.InitCallHead] ExprHead.initCall
attribute [rocq_alias simuliris.stacked_borrows.expr_semantics.EndCallHead] ExprHead.endCall
attribute [rocq_alias simuliris.stacked_borrows.expr_semantics.ProjHead] ExprHead.proj
attribute [rocq_alias simuliris.stacked_borrows.expr_semantics.ConcHead] ExprHead.conc
attribute [rocq_alias simuliris.stacked_borrows.expr_semantics.BinOpHead] ExprHead.binOp
attribute [rocq_alias simuliris.stacked_borrows.expr_semantics.PlaceHead] ExprHead.place
attribute [rocq_alias simuliris.stacked_borrows.expr_semantics.DerefHead] ExprHead.deref
attribute [rocq_alias simuliris.stacked_borrows.expr_semantics.RefHead] ExprHead.ref
attribute [rocq_alias simuliris.stacked_borrows.expr_semantics.CopyHead] ExprHead.copy
attribute [rocq_alias simuliris.stacked_borrows.expr_semantics.WriteHead] ExprHead.write
attribute [rocq_alias simuliris.stacked_borrows.expr_semantics.AllocHead] ExprHead.alloc
attribute [rocq_alias simuliris.stacked_borrows.expr_semantics.FreeHead] ExprHead.free
attribute [rocq_alias simuliris.stacked_borrows.expr_semantics.RetagHead] ExprHead.retag
attribute [rocq_alias simuliris.stacked_borrows.expr_semantics.CaseHead] ExprHead.case_
attribute [rocq_alias simuliris.stacked_borrows.expr_semantics.ForkHead] ExprHead.fork
attribute [rocq_alias simuliris.stacked_borrows.expr_semantics.WhileHead] ExprHead.while_

@[rocq_alias simuliris.stacked_borrows.expr_semantics.expr_split_head]
def exprSplitHead : Expr → ExprHead × List Expr
  | .val v => (.val v, [])
  | .var x => (.var x, [])
  | .let_ x e₁ e₂ => (.let_ x, [e₁, e₂])
  | .call e₁ e₂ => (.call, [e₁, e₂])
  | .binOp op e₁ e₂ => (.binOp op, [e₁, e₂])
  | .initCall => (.initCall, [])
  | .endCall e => (.endCall, [e])
  | .proj e₁ e₂ => (.proj, [e₁, e₂])
  | .conc e₁ e₂ => (.conc, [e₁, e₂])
  | .place l tg t => (.place l tg t, [])
  | .deref e t => (.deref t, [e])
  | .ref e => (.ref, [e])
  | .copy e => (.copy, [e])
  | .write e₁ e₂ => (.write, [e₁, e₂])
  | .fork e => (.fork, [e])
  | .alloc t => (.alloc t, [])
  | .free e => (.free, [e])
  | .retag e₁ e₂ pk t k => (.retag pk t k, [e₁, e₂])
  | .case_ e el => (.case_, e :: el)
  | .while_ e₀ e₁ => (.while_, [e₀, e₁])

@[rocq_alias simuliris.stacked_borrows.expr_semantics.expr_split_head_inj]
theorem exprSplitHead_inj : Function.Injective exprSplitHead := by
  intro e₁ e₂ he
  cases e₁ <;> cases e₂ <;> cases he <;> rfl

@[rocq_alias simuliris.stacked_borrows.expr_semantics.ectxi_split_head]
def ectxiSplitHead : EctxItem → ExprHead × List Expr
  | .let_ x e => (.let_ x, [e])
  | .callL r => (.call, [ofResult r])
  | .callR e => (.call, [e])
  | .endCall => (.endCall, [])
  | .binOpL op r => (.binOp op, [ofResult r])
  | .binOpR op e => (.binOp op, [e])
  | .projR e => (.proj, [e])
  | .projL r => (.proj, [ofResult r])
  | .concR e => (.conc, [e])
  | .concL r => (.conc, [ofResult r])
  | .copy => (.copy, [])
  | .writeL r => (.write, [ofResult r])
  | .writeR e => (.write, [e])
  | .free => (.free, [])
  | .deref t => (.deref t, [])
  | .ref => (.ref, [])
  | .retagR e₁ pk t k => (.retag pk t k, [e₁])
  | .retagL r₂ pk t k => (.retag pk t k, [ofResult r₂])
  | .case_ el => (.case_, el)

@[rocq_alias simuliris.stacked_borrows.expr_semantics.ctxi_split_head]
def ctxiSplitHead : CtxItem → ExprHead × List Expr
  | .letL x e₂ => (.let_ x, [e₂])
  | .letR x e₁ => (.let_ x, [e₁])
  | .callL e₂ => (.call, [e₂])
  | .callR e₁ => (.call, [e₁])
  | .endCall => (.endCall, [])
  | .binOpL op e₂ => (.binOp op, [e₂])
  | .binOpR op e₁ => (.binOp op, [e₁])
  | .projL e₂ => (.proj, [e₂])
  | .projR e₁ => (.proj, [e₁])
  | .concL e₂ => (.conc, [e₂])
  | .concR e₁ => (.conc, [e₁])
  | .copy => (.copy, [])
  | .writeL e₂ => (.write, [e₂])
  | .writeR e₁ => (.write, [e₁])
  | .free => (.free, [])
  | .deref t => (.deref t, [])
  | .ref => (.ref, [])
  | .retagR e₁ pk t k => (.retag pk t k, [e₁])
  | .retagL e₂ pk t k => (.retag pk t k, [e₂])
  | .caseL el => (.case_, el)
  | .caseR e el₁ el₂ => (.case_, e :: el₁ ++ el₂)
  | .whileL e₁ => (.while_, [e₁])
  | .whileR e₀ => (.while_, [e₀])
  | .fork => (.fork, [])

@[rocq_alias simuliris.stacked_borrows.expr_semantics.prog]
abbrev Prog := GMap FName Func

@[rocq_alias simuliris.stacked_borrows.expr_semantics.sc_of_bool]
def scOfBool (b : Bool) : Scalar := .int (if b then 1 else 0)

scoped instance : Coe Bool Scalar := ⟨scOfBool⟩
scoped instance : Coe Int Scalar := ⟨Scalar.int⟩
scoped instance : Coe FName Scalar := ⟨Scalar.fnPtr⟩

@[rocq_alias simuliris.stacked_borrows.expr_semantics.init_mem]
def initMem (l : Loc) : Nat → Mem → Mem
  | 0, h => h
  | n + 1, h => (initMem (l +ₗ 1) n h).insert l .poison

@[rocq_alias simuliris.stacked_borrows.expr_semantics.free_mem]
def freeMem (l : Loc) : Nat → Mem → Mem
  | 0, h => h
  | n + 1, h => (freeMem (l +ₗ 1) n h).erase l

/-- Poison has no reflexivity rule. A pointer with an absent address
    may compare equal to a different pointer. -/
@[rocq_alias simuliris.stacked_borrows.expr_semantics.scalar_eq]
inductive ScalarEq (h : Mem) : Scalar → Scalar → Prop where
  | intRefl z : ScalarEq h (.int z) (.int z)
  | locRefl l tg₁ tg₂ : ScalarEq h (.ptr l tg₁) (.ptr l tg₂)
  | locUnallocL l₁ l₂ tg₁ tg₂ : h[l₁]? = none → ScalarEq h (.ptr l₁ tg₁) (.ptr l₂ tg₂)
  | locUnallocR l₁ l₂ tg₁ tg₂ : h[l₂]? = none → ScalarEq h (.ptr l₁ tg₁) (.ptr l₂ tg₂)

attribute [rocq_alias simuliris.stacked_borrows.expr_semantics.IntRefl] ScalarEq.intRefl
attribute [rocq_alias simuliris.stacked_borrows.expr_semantics.LocRefl] ScalarEq.locRefl
attribute [rocq_alias simuliris.stacked_borrows.expr_semantics.LocUnallocL] ScalarEq.locUnallocL
attribute [rocq_alias simuliris.stacked_borrows.expr_semantics.LocUnallocR] ScalarEq.locUnallocR

@[rocq_alias simuliris.stacked_borrows.expr_semantics.scalar_neq]
inductive ScalarNeq : Scalar → Scalar → Prop where
  | intNeq z₁ z₂ : z₁ ≠ z₂ → ScalarNeq (.int z₁) (.int z₂)
  | locNeq l₁ l₂ tg₁ tg₂ : l₁ ≠ l₂ → ScalarNeq (.ptr l₁ tg₁) (.ptr l₂ tg₂)
  | locNeqNullR l tg : ScalarNeq (.ptr l tg) (.int 0)
  | locNeqNullL l tg : ScalarNeq (.int 0) (.ptr l tg)

attribute [rocq_alias simuliris.stacked_borrows.expr_semantics.IntNeq] ScalarNeq.intNeq
attribute [rocq_alias simuliris.stacked_borrows.expr_semantics.LocNeq] ScalarNeq.locNeq
attribute [rocq_alias simuliris.stacked_borrows.expr_semantics.LocNeqNullR] ScalarNeq.locNeqNullR
attribute [rocq_alias simuliris.stacked_borrows.expr_semantics.LocNeqNullL] ScalarNeq.locNeqNullL

@[rocq_alias simuliris.stacked_borrows.expr_semantics.bin_op_eval]
inductive BinOpEval (h : Mem) : BinOp → Scalar → Scalar → Scalar → Prop where
  | plus z₁ z₂ : BinOpEval h .add (.int z₁) (.int z₂) (.int (z₁ + z₂))
  | minus z₁ z₂ : BinOpEval h .sub (.int z₁) (.int z₂) (.int (z₁ - z₂))
  | le z₁ z₂ : BinOpEval h .le (.int z₁) (.int z₂) (scOfBool (decide (z₁ ≤ z₂)))
  | lt z₁ z₂ : BinOpEval h .lt (.int z₁) (.int z₂) (scOfBool (decide (z₁ < z₂)))
  | eqTrue l₁ l₂ : ScalarEq h l₁ l₂ → BinOpEval h .eq l₁ l₂ (scOfBool true)
  | eqFalse l₁ l₂ : ScalarNeq l₁ l₂ → BinOpEval h .eq l₁ l₂ (scOfBool false)
  | offset l z tg : BinOpEval h .offset (.ptr l tg) (.int z) (.ptr (l +ₗ z) tg)

attribute [rocq_alias simuliris.stacked_borrows.expr_semantics.BinOpPlus] BinOpEval.plus
attribute [rocq_alias simuliris.stacked_borrows.expr_semantics.BinOpMinus] BinOpEval.minus
attribute [rocq_alias simuliris.stacked_borrows.expr_semantics.BinOpLe] BinOpEval.le
attribute [rocq_alias simuliris.stacked_borrows.expr_semantics.BinOpLt] BinOpEval.lt
attribute [rocq_alias simuliris.stacked_borrows.expr_semantics.BinOpEqTrue] BinOpEval.eqTrue
attribute [rocq_alias simuliris.stacked_borrows.expr_semantics.BinOpEqFalse] BinOpEval.eqFalse
attribute [rocq_alias simuliris.stacked_borrows.expr_semantics.BinOpOffset] BinOpEval.offset

@[instance, rocq_alias simuliris.stacked_borrows.expr_semantics.scalar_eq_dec]
opaque scalarEqDec (h : Mem) (a b : Scalar) : Decidable (ScalarEq h a b) := by
  cases a <;> cases b <;> try (apply isFalse; intro hc; cases hc; done)
  · rename_i n₁ n₂
    by_cases he : n₁ = n₂
    · subst n₂
      exact isTrue (.intRefl _)
    · exact isFalse (by intro h; cases h; exact he rfl)
  · rename_i l₁ tg₁ l₂ tg₂
    by_cases he : l₁ = l₂
    · subst l₂
      exact isTrue (.locRefl ..)
    cases h₁ : h[l₁]? with
    | none => exact isTrue (.locUnallocL _ _ _ _ h₁)
    | some s =>
      cases h₂ : h[l₂]? with
      | none => exact isTrue (.locUnallocR _ _ _ _ h₂)
      | some s' =>
        apply isFalse
        intro hc
        cases hc with
        | locRefl => exact he rfl
        | locUnallocL _ _ _ _ hu => rw [hu] at h₁; contradiction
        | locUnallocR _ _ _ _ hu => rw [hu] at h₂; contradiction

@[instance, rocq_alias simuliris.stacked_borrows.expr_semantics.scalar_neq_dec]
opaque scalarNeqDec (a b : Scalar) : Decidable (ScalarNeq a b) := by
  cases a <;> cases b <;> try (apply isFalse; intro hc; cases hc; done)
  · rename_i n₁ n₂
    by_cases he : n₁ = n₂
    · exact isFalse (by intro h; cases h; contradiction)
    · exact isTrue (.intNeq _ _ he)
  · rename_i n l tg
    by_cases he : n = 0
    · subst n
      exact isTrue (.locNeqNullL ..)
    · exact isFalse (by intro h; cases h; exact he rfl)
  · rename_i l tg n
    by_cases he : n = 0
    · subst n
      exact isTrue (.locNeqNullR ..)
    · exact isFalse (by intro h; cases h; exact he rfl)
  · rename_i l₁ tg₁ l₂ tg₂
    by_cases he : l₁ = l₂
    · exact isFalse (by intro h; cases h; contradiction)
    · exact isTrue (.locNeq _ _ _ _ he)

@[rocq_alias simuliris.stacked_borrows.expr_semantics.field_access]
def fieldAccess (t : Ty) : List Nat → Option (Nat × Ty)
  | [] => some (0, t)
  | i :: path =>
    match t with
    | .fixedSize sz => if (i : Int) ≤ sz then some (i, .fixedSize (sz - i)) else none
    | .reference .. => match i with | 0 => some (0, t) | _ => none
    | .unsafeCell u => fieldAccess u path
    | .union ts => do fieldAccess (← ts[i]?) path
    | .product ts => do
      let u ← ts[i]?
      let off ← fieldAccess u path
      let sz := (ts.take i).foldl (fun sz u => sz + tsize u) 0
      return (off.1 + sz, off.2)
    | .sum ts => do
      let u ← ts[i]?
      let off ← fieldAccess u path
      return (off.1 + 1, off.2)

@[rocq_alias simuliris.stacked_borrows.expr_semantics.write_mem]
def writeMem (l : Loc) : Value → Mem → Mem
  | [], h => h
  | s :: v, h => writeMem (l +ₗ 1) v (h.insert l s)

@[rocq_alias simuliris.stacked_borrows.expr_semantics.read_mem]
def readMem (l : Loc) (n : Nat) (h : Mem) : Option Value := go l n (some [])
where
  go (l' : Loc) : Nat → Option Value → Option Value
    | 0, oacc => oacc
    | n' + 1, oacc => do
      let acc ← oacc
      let v ← h[l']?
      go (l' +ₗ 1) n' (some (acc ++ [v]))

open Iris.Std (LawfulFiniteSet LawfulSet mem_toList toList_nodup mem_union mem_singleton)

@[rocq_alias simuliris.stacked_borrows.expr_semantics.fresh_block]
def freshBlock (h : Mem) : Block :=
  let loclst := LawfulFiniteSet.toList (dom h)
  let blockset : GSet Block := loclst.foldr (fun l bs => {l.1} ∪ bs) ∅
  fresh blockset

@[rocq_alias simuliris.stacked_borrows.expr_semantics.is_fresh_block]
theorem is_fresh_block (h : Mem) (i : Int) : (freshBlock h, i) ∉ dom h := by
  have help : ∀ (l : Loc) (ls : List Loc) (x : GSet Block),
      l ∈ ls → l.1 ∈ ls.foldr (fun l bs => {l.1} ∪ bs) x := by
    intro l ls x hin
    induction hin with
    | head => exact mem_union.mpr (.inl (mem_singleton.mpr rfl))
    | tail _ _ ih => exact mem_union.mpr (.inr ih)
  intro hmem
  exact is_fresh _ (help _ _ ∅ (mem_toList.mpr hmem))

@[rocq_alias simuliris.stacked_borrows.expr_semantics.fresh_block_equiv]
theorem fresh_block_equiv (h₁ h₂ : Mem) (he : ∀ l, l ∈ dom h₁ ↔ l ∈ dom h₂) :
    freshBlock h₁ = freshBlock h₂ := by
  have hp : (LawfulFiniteSet.toList (dom h₁)).Perm (LawfulFiniteSet.toList (dom h₂)) := by
    apply (List.perm_ext_iff_of_nodup toList_nodup toList_nodup).mpr
    intro l
    rw [mem_toList, mem_toList, he]
  apply congrArg (fresh (S := GSet Block))
  apply hp.foldr_eq'
  intro x _ y _ bs
  apply LawfulSet.ext
  intro b
  simp only [mem_union, or_left_comm]

@[rocq_alias simuliris.stacked_borrows.expr_semantics.pure_expr_step]
inductive PureExprStep (P : Prog) (h : Mem) : Expr → Expr → List Expr → Prop where
  | binOp op (l₁ l₂ l' : Scalar) : BinOpEval h op l₁ l₂ l' →
    PureExprStep P h (.binOp op sb(#[l₁]) sb(#[l₂])) sb(#[l']) []
  | proj (i : Int) (v : Value) (s : Scalar) (defined : 0 ≤ i ∧ v[i.toNat]? = some s) :
    PureExprStep P h (.proj (.val v) sb(#[i])) sb(#[s]) []
  | conc v₁ v₂ : PureExprStep P h (.conc (.val v₁) (.val v₂)) (.val (v₁ ++ v₂)) []
  | ref l tg t : PureExprStep P h (.ref (.place l tg t)) sb(#[.ptr l tg]) []
  | deref l tg t : PureExprStep P h (.deref sb(#[.ptr l tg]) t) (.place l tg t) []
  | let_ x e₁ e₂ e' : (toResult e₁).isSome → subst' x e₁ e₂ = e' →
    PureExprStep P h sb(let: ~x := ~e₁ in ~e₂) e' []
  | case_ (i : Int) (el : List Expr) e : 0 ≤ i → el[i.toNat]? = some e →
    PureExprStep P h sb(case: #[i] of ~el) e []
  | call fn e₂ f arg : P[f]? = some fn → toResult e₂ = some arg →
    PureExprStep P h (.call sb(#[.fnPtr f]) e₂) (applyFunc fn arg) []
  | while_ e₁ e₂ :
    PureExprStep P h (.while_ e₁ e₂) sb(if: ~e₁ then (~e₂ ;; while: ~e₁ do ~e₂ od) else #[☠]) []
  | fork e : PureExprStep P h (.fork e) sb(#[☠]) [e]

attribute [rocq_alias simuliris.stacked_borrows.expr_semantics.BinOpPS] PureExprStep.binOp
attribute [rocq_alias simuliris.stacked_borrows.expr_semantics.ProjPS] PureExprStep.proj
attribute [rocq_alias simuliris.stacked_borrows.expr_semantics.ConcPS] PureExprStep.conc
attribute [rocq_alias simuliris.stacked_borrows.expr_semantics.RefPS] PureExprStep.ref
attribute [rocq_alias simuliris.stacked_borrows.expr_semantics.DerefPS] PureExprStep.deref
attribute [rocq_alias simuliris.stacked_borrows.expr_semantics.LetPS] PureExprStep.let_
attribute [rocq_alias simuliris.stacked_borrows.expr_semantics.CasePS] PureExprStep.case_
attribute [rocq_alias simuliris.stacked_borrows.expr_semantics.CallPS] PureExprStep.call
attribute [rocq_alias simuliris.stacked_borrows.expr_semantics.WhilePS] PureExprStep.while_
attribute [rocq_alias simuliris.stacked_borrows.expr_semantics.ForkPS] PureExprStep.fork

@[rocq_alias simuliris.stacked_borrows.expr_semantics.mem_expr_step]
inductive MemExprStep (h : Mem) : Expr → Event → Mem → Expr → List Expr → Prop where
  | initCall (c : CallId) :
    MemExprStep h .initCall (.initCall c) h (.val [.callId c]) []
  | endCall (c : CallId) e : toValue e = some [.callId c] →
    MemExprStep h (.endCall e) (.endCall c) h sb(#[☠]) []
  | copy l tg t (v : Value) (read : readMem l (tsize t) h = some v) :
    MemExprStep h (.copy (.place l tg t)) (.copy l tg t v) h (.val v) []
  | failedCopy l tg t :
    MemExprStep h (.copy (.place l tg t)) (.failedCopy l tg t) h
      (.val (List.replicate (tsize t) .poison)) []
  | write l tg t (v : Value) (len : v.length = tsize t)
      (defined : ∀ i : Nat, i < v.length → l +ₗ i ∈ dom h) :
    MemExprStep h (.write (.place l tg t) (.val v)) (.write l tg t v)
      (writeMem l v h) sb(#[☠]) []
  | alloc tg t :
    MemExprStep h (.alloc t) (.alloc (freshBlock h, 0) tg t)
      (initMem (freshBlock h, 0) (tsize t) h) (.place (freshBlock h, 0) tg t) []
  | dealloc t l tg :
    (∀ m : Int, h[l +ₗ m]?.isSome ↔ 0 ≤ m ∧ m < (tsize t : Int)) →
    MemExprStep h (.free (.place l tg t)) (.dealloc l tg t) (freeMem l (tsize t) h) sb(#[☠]) []
  | retag l otag ntag pk t k c :
    MemExprStep h (.retag sb(#[.ptr l otag]) sb(#[.callId c]) pk t k)
      (.retag l otag ntag pk t k c) h sb(#[.ptr l ntag]) []

attribute [rocq_alias simuliris.stacked_borrows.expr_semantics.InitCallBS] MemExprStep.initCall
attribute [rocq_alias simuliris.stacked_borrows.expr_semantics.EndCallBS] MemExprStep.endCall
attribute [rocq_alias simuliris.stacked_borrows.expr_semantics.CopyBS] MemExprStep.copy
attribute [rocq_alias simuliris.stacked_borrows.expr_semantics.FailedCopyBS] MemExprStep.failedCopy
attribute [rocq_alias simuliris.stacked_borrows.expr_semantics.WriteBS] MemExprStep.write
attribute [rocq_alias simuliris.stacked_borrows.expr_semantics.AllocBS] MemExprStep.alloc
attribute [rocq_alias simuliris.stacked_borrows.expr_semantics.DeallocBS] MemExprStep.dealloc
attribute [rocq_alias simuliris.stacked_borrows.expr_semantics.RetagBS] MemExprStep.retag

end Simuliris.StackedBorrows
