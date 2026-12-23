/-
Copyright (c) Iris developers and Simuliris developers
Released under the BSD 3-Clause license as described in LICENSE.
Port of simuliris/theories/tree_borrows/lang.v at 669e5f6.
-/
module

public import Simuliris.Simulation.Language
public import Simuliris.Std.GenTree
public import Iris.Algebra.OFE
public import Simuliris.TreeBorrows.ExprSemantics
public import Simuliris.TreeBorrows.BorSemantics
public import Simuliris.TreeBorrows.ParallelSubst

/- Original Stacked Borrows development
https://gitlab.mpi-sws.org/FP/stacked-borrows -/

/-! The Tree Borrows language links a memory step and a borrow step by the same event. -/

@[expose] public section

namespace Simuliris.TreeBorrows

namespace BorLang
open Stdpp

@[rocq_alias simuliris.tree_borrows.lang.bor_lang.state]
structure State where
  shp : Mem
  strs : Trees
  scs : CallIdSet
  snp : Nat
  snc : CallId

attribute [rocq_alias simuliris.tree_borrows.lang.bor_lang.mkState] State.mk
attribute [rocq_alias simuliris.tree_borrows.lang.bor_lang.shp] State.shp
attribute [rocq_alias simuliris.tree_borrows.lang.bor_lang.strs] State.strs
attribute [rocq_alias simuliris.tree_borrows.lang.bor_lang.scs] State.scs
attribute [rocq_alias simuliris.tree_borrows.lang.bor_lang.snp] State.snp
attribute [rocq_alias simuliris.tree_borrows.lang.bor_lang.snc] State.snc

@[rocq_alias simuliris.tree_borrows.lang.bor_lang.config]
structure Config where
  cfn : Prog
  cst : State

attribute [rocq_alias simuliris.tree_borrows.lang.bor_lang.mkConfig] Config.mk
attribute [rocq_alias simuliris.tree_borrows.lang.bor_lang.cfn] Config.cfn
attribute [rocq_alias simuliris.tree_borrows.lang.bor_lang.cst] Config.cst

@[rocq_alias simuliris.tree_borrows.lang.bor_lang.is_closed_subst]
theorem isClosed_subst (xs : List Ident) (e : Expr) (x : Ident) (es : Expr)
    (he : isClosed xs e) (hx : x ∉ xs) : subst x es e = e := by
  induction e using Expr.rec (motive_2 := fun el =>
      ∀ ys, isClosedList ys el → x ∉ ys → substList x es el = el) generalizing xs
  case nil => rfl
  case cons u el ih ih' ys h hn =>
    rw [isClosedList, Bool.and_eq_true] at h
    rw [substList, ih ys h.1 hn, ih' ys h.2 hn]
  all_goals simp only [isClosed, Bool.and_eq_true, decide_eq_true_eq, subst] at he ⊢ <;> try rfl
  case var y =>
    rw [ite_eq_right (fun h : y = x => hx (h ▸ he))]
  case let_ b a e ih₁ ih₂ =>
    rw [ih₁ xs he.1 hx]
    split
    · rename_i hn
      rw [ih₂ _ he.2]
      cases b <;> simp_all [binderList]
    · rfl
  all_goals
    congr 1 <;> apply_assumption <;> first | assumption | exact he.1 | exact he.2

@[rocq_alias simuliris.tree_borrows.lang.bor_lang.is_closed_nil_subst]
theorem isClosed_nil_subst (e : Expr) (x : Ident) (es : Expr) (h : isClosed [] e) :
    subst x es e = e := isClosed_subst [] e x es h (by simp)

@[rocq_alias simuliris.tree_borrows.lang.bor_lang.is_closed_of_result]
theorem isClosed_ofResult (xs : List Ident) (v : Result) : isClosed xs (ofResult v) := by
  cases v <;> rfl

@[rocq_alias simuliris.tree_borrows.lang.bor_lang.to_of_result]
theorem to_of_result (v : Result) : toResult (ofResult v) = some v := by cases v <;> rfl

@[rocq_alias simuliris.tree_borrows.lang.bor_lang.of_to_result]
theorem of_to_result (e : Expr) (v : Result) (h : toResult e = some v) : ofResult v = e := by
  cases e <;> cases h <;> rfl

@[rocq_alias simuliris.tree_borrows.lang.bor_lang.of_result_inj]
theorem ofResult_inj : Function.Injective ofResult := by
  intro a b he
  apply Option.some.inj
  rw [← to_of_result, ← to_of_result b, he]

@[rocq_alias simuliris.tree_borrows.lang.bor_lang.is_closed_to_result]
theorem isClosed_toResult (xs : List Ident) (e : Expr) (v : Result) (h : toResult e = some v) :
    isClosed xs e := by
  rw [← of_to_result e v h]
  exact isClosed_ofResult xs v

@[rocq_alias simuliris.tree_borrows.lang.bor_lang.list_Forall_to_of_result]
theorem list_forall_to_of_result (vl : List Result) :
    ∀ e ∈ vl.map ofResult, (toResult e).isSome := by
  intro e he
  obtain ⟨v, _, rfl⟩ := List.mem_map.mp he
  rw [to_of_result]
  rfl

@[rocq_alias simuliris.tree_borrows.lang.bor_lang.of_result_list_expr]
theorem ofResult_list_expr (vl : List Value) :
    (vl.map Result.val).map ofResult = vl.map Expr.val := by
  induction vl with
  | nil => rfl
  | cons _ _ ih => rw [List.map_cons, List.map_cons, List.map_cons, ih]; rfl

deriving instance DecidableEq for BinOp
attribute [rocq_alias simuliris.tree_borrows.lang.bor_lang.bin_op_eq_dec] instDecidableEqBinOp

@[instance, rocq_alias simuliris.tree_borrows.lang.bor_lang.bin_op_countable]
opaque binOpCountable : Pos.Countable BinOp :=
  .ofLeftInverse (B := Nat)
    (fun | .add => 0 | .sub => 1 | .le => 2 | .lt => 3 | .eq => 4 | .offset => 5)
    (fun | 0 => .add | 1 => .sub | 2 => .le | 3 => .lt | 4 => .eq | _ => .offset)
    (fun op => by cases op <;> rfl)

deriving instance DecidableEq for Scalar
attribute [rocq_alias simuliris.tree_borrows.lang.bor_lang.scalar_eq_dec] instDecidableEqScalar

@[instance, rocq_alias simuliris.tree_borrows.lang.bor_lang.scalar_countable]
opaque scalarCountable : Pos.Countable Scalar :=
  .ofPartialInverse (B := ((Unit ⊕ (Loc × Tag)) ⊕ (Int ⊕ FName)) ⊕ CallId)
    (fun
      | .poison => .inl (.inl (.inl ()))
      | .ptr l tg => .inl (.inl (.inr (l, tg)))
      | .int n => .inl (.inr (.inl n))
      | .fnPtr n => .inl (.inr (.inr n))
      | .callId c => .inr c)
    (fun
      | .inl (.inl (.inl ())) => some .poison
      | .inl (.inl (.inr (l, tg))) => some (.ptr l tg)
      | .inl (.inr (.inl n)) => some (.int n)
      | .inl (.inr (.inr n)) => some (.fnPtr n)
      | .inr c => some (.callId c))
    (fun s => by cases s <;> rfl)

deriving instance DecidableEq for RetagKind
attribute [rocq_alias simuliris.tree_borrows.lang.bor_lang.retag_kind_eq_dec] instDecidableEqRetagKind

@[instance, rocq_alias simuliris.tree_borrows.lang.bor_lang.retag_kind_countable]
opaque retagKindCountable : Pos.Countable RetagKind :=
  .ofLeftInverse (B := Bool) (fun | .fnEntry => true | .default => false)
    (fun b => if b then .fnEntry else .default) (fun k => by cases k <;> rfl)

mutual

def exprBEq : Expr → Expr → Bool
  | .val v, .val v' => decide (v = v')
  | .var x, .var x' => decide (x = x')
  | .case_ e el, .case_ e' el' => exprBEq e e' && exprListBEq el el'
  | .call a b, .call a' b' => exprBEq a a' && exprBEq b b'
  | .binOp op a b, .binOp op' a' b' =>
    decide (op = op') && exprBEq a a' && exprBEq b b'
  | .place l tg t, .place l' tg' t' =>
    decide (l = l') && decide (tg = tg') && decide (t = t')
  | .deref e t, .deref e' t' => decide (t = t') && exprBEq e e'
  | .retag a b pk im t k, .retag a' b' pk' im' t' k' =>
    decide (pk = pk') && decide (im = im') && decide (t = t') && decide (k = k') &&
      exprBEq a a' && exprBEq b b'
  | .copy e, .copy e' | .ref e, .ref e' => exprBEq e e'
  | .let_ x a b, .let_ x' a' b' => decide (x = x') && exprBEq a a' && exprBEq b b'
  | .proj a b, .proj a' b' | .conc a b, .conc a' b' | .write a b, .write a' b' =>
    exprBEq a a' && exprBEq b b'
  | .fork e, .fork e' => exprBEq e e'
  | .alloc t, .alloc t' => decide (t = t')
  | .free e, .free e' | .endCall e, .endCall e' => exprBEq e e'
  | .initCall, .initCall => true
  | .while_ a b, .while_ a' b' => exprBEq a a' && exprBEq b b'
  | _, _ => false

def exprListBEq : List Expr → List Expr → Bool
  | [], [] => true
  | e :: es, e' :: es' => exprBEq e e' && exprListBEq es es'
  | _, _ => false

end

attribute [rocq_alias simuliris.tree_borrows.lang.bor_lang.expr_beq] exprBEq

mutual

@[rocq_alias simuliris.tree_borrows.lang.bor_lang.expr_beq_correct]
theorem expr_beq_correct (a b : Expr) : exprBEq a b ↔ a = b := by
  cases a <;> cases b <;>
    try exact iff_of_false Bool.false_ne_true (by intro h; contradiction)
  all_goals
    simp [exprBEq, expr_beq_correct, exprListBEq_correct, and_assoc, and_left_comm, and_comm]

theorem exprListBEq_correct (as bs : List Expr) : exprListBEq as bs ↔ as = bs := by
  cases as <;> cases bs <;> simp [exprListBEq]
  rw [expr_beq_correct, exprListBEq_correct]

end

@[rocq_alias simuliris.tree_borrows.lang.bor_lang.enc_expr_leaf]
inductive EncExprLeaf where
  | string (str : Ident)
  | value (v : Value)
  | operator (op : BinOp)
  | loc (l : Loc)
  | tag (tg : Tag)
  | pointer (ptr : Nat)
  | retagKind (rtk : RetagKind)
  | interiorMut (im : InteriorMut)
  | pointerKind (pk : PointerKind)
  | binder (bind : Binder)

attribute [rocq_alias simuliris.tree_borrows.lang.bor_lang.EncString] EncExprLeaf.string
attribute [rocq_alias simuliris.tree_borrows.lang.bor_lang.EncValue] EncExprLeaf.value
attribute [rocq_alias simuliris.tree_borrows.lang.bor_lang.EncOperator] EncExprLeaf.operator
attribute [rocq_alias simuliris.tree_borrows.lang.bor_lang.EncLoc] EncExprLeaf.loc
attribute [rocq_alias simuliris.tree_borrows.lang.bor_lang.EncTag] EncExprLeaf.tag
attribute [rocq_alias simuliris.tree_borrows.lang.bor_lang.EncPointer] EncExprLeaf.pointer
attribute [rocq_alias simuliris.tree_borrows.lang.bor_lang.EncRetagKind] EncExprLeaf.retagKind
attribute [rocq_alias simuliris.tree_borrows.lang.bor_lang.EncInteriorMut] EncExprLeaf.interiorMut
attribute [rocq_alias simuliris.tree_borrows.lang.bor_lang.EncPointerKind] EncExprLeaf.pointerKind
attribute [rocq_alias simuliris.tree_borrows.lang.bor_lang.EncBinder] EncExprLeaf.binder

@[instance, rocq_alias simuliris.tree_borrows.lang.bor_lang.enc_expr_leaf_dec_eq]
opaque instDecidableEqEncExprLeaf : DecidableEq EncExprLeaf := by
  intro x y
  cases x <;> cases y <;> simp <;> infer_instance

@[instance, rocq_alias simuliris.tree_borrows.lang.bor_lang.enc_expr_leaf_countable]
opaque encExprLeafCountable : Pos.Countable EncExprLeaf :=
  .ofLeftInverse (B := ((Ident ⊕ Value) ⊕ (BinOp ⊕ Loc)) ⊕
      ((Tag ⊕ Nat) ⊕ ((RetagKind ⊕ InteriorMut) ⊕ (Binder ⊕ PointerKind))))
    (fun
      | .string str => .inl (.inl (.inl str))
      | .value v => .inl (.inl (.inr v))
      | .operator op => .inl (.inr (.inl op))
      | .loc l => .inl (.inr (.inr l))
      | .tag tg => .inr (.inl (.inl tg))
      | .pointer ptr => .inr (.inl (.inr ptr))
      | .retagKind rtk => .inr (.inr (.inl (.inl rtk)))
      | .interiorMut im => .inr (.inr (.inl (.inr im)))
      | .binder bind => .inr (.inr (.inr (.inl bind)))
      | .pointerKind pk => .inr (.inr (.inr (.inr pk))))
    (fun
      | .inl (.inl (.inl str)) => .string str
      | .inl (.inl (.inr v)) => .value v
      | .inl (.inr (.inl op)) => .operator op
      | .inl (.inr (.inr l)) => .loc l
      | .inr (.inl (.inl tg)) => .tag tg
      | .inr (.inl (.inr ptr)) => .pointer ptr
      | .inr (.inr (.inl (.inl rtk))) => .retagKind rtk
      | .inr (.inr (.inl (.inr im))) => .interiorMut im
      | .inr (.inr (.inr (.inl bind))) => .binder bind
      | .inr (.inr (.inr (.inr pk))) => .pointerKind pk)
    (fun e => by cases e <;> rfl)

@[rocq_alias simuliris.tree_borrows.lang.bor_lang.expr_dec_eq]
instance exprDecEq : DecidableEq Expr :=
  fun a b => decidable_of_iff (exprBEq a b = true) (expr_beq_correct a b)

def exprToTree : Expr → GenTree EncExprLeaf
  | .var x => .node 0 [.leaf (.string x)]
  | .val v => .node 1 [.leaf (.value v)]
  | .call a b => .node 2 [exprToTree a, exprToTree b]
  | .initCall => .node 3 []
  | .endCall e => .node 4 [exprToTree e]
  | .binOp op a b => .node 5 [.leaf (.operator op), exprToTree a, exprToTree b]
  | .proj a b => .node 6 [exprToTree a, exprToTree b]
  | .conc a b => .node 7 [exprToTree a, exprToTree b]
  | .place l tg t => .node 8 [.leaf (.loc l),
      .leaf (.tag tg),
      .leaf (.pointer t)]
  | .copy e => .node 9 [exprToTree e]
  | .write a b => .node 10 [exprToTree a, exprToTree b]
  | .free e => .node 11 [exprToTree e]
  | .alloc t => .node 12 [.leaf (.pointer t)]
  | .deref e t => .node 13 [.leaf (.pointer t), exprToTree e]
  | .ref e => .node 14 [exprToTree e]
  | .retag a b pk im t k => .node 15 [.leaf (.pointerKind pk),
      .leaf (.interiorMut im), .leaf (.pointer t),
      .leaf (.retagKind k), exprToTree a, exprToTree b]
  | .let_ x a b => .node 16 [.leaf (.binder x), exprToTree a, exprToTree b]
  | .case_ e el => .node 17 (exprToTree e :: el.map exprToTree)
  | .fork e => .node 23 [exprToTree e]
  | .while_ a b => .node 24 [exprToTree a, exprToTree b]

def exprOfTree : GenTree EncExprLeaf → Expr
  | .node 0 [.leaf (.string x)] => .var x
  | .node 1 [.leaf (.value v)] => .val v
  | .node 2 [a, b] => .call (exprOfTree a) (exprOfTree b)
  | .node 3 [] => .initCall
  | .node 4 [e] => .endCall (exprOfTree e)
  | .node 5 [.leaf (.operator op), a, b] => .binOp op (exprOfTree a) (exprOfTree b)
  | .node 6 [a, b] => .proj (exprOfTree a) (exprOfTree b)
  | .node 7 [a, b] => .conc (exprOfTree a) (exprOfTree b)
  | .node 8 [.leaf (.loc l),
      .leaf (.tag tg),
      .leaf (.pointer t)] => .place l tg t
  | .node 9 [e] => .copy (exprOfTree e)
  | .node 10 [a, b] => .write (exprOfTree a) (exprOfTree b)
  | .node 11 [e] => .free (exprOfTree e)
  | .node 12 [.leaf (.pointer t)] => .alloc t
  | .node 13 [.leaf (.pointer t), e] => .deref (exprOfTree e) t
  | .node 14 [e] => .ref (exprOfTree e)
  | .node 15 [.leaf (.pointerKind pk),
      .leaf (.interiorMut im), .leaf (.pointer t),
      .leaf (.retagKind k), a, b] => .retag (exprOfTree a) (exprOfTree b) pk im t k
  | .node 16 [.leaf (.binder x), a, b] => .let_ x (exprOfTree a) (exprOfTree b)
  | .node 17 (e :: el) => .case_ (exprOfTree e) (el.map exprOfTree)
  | .node 23 [e] => .fork (exprOfTree e)
  | .node 24 [a, b] => .while_ (exprOfTree a) (exprOfTree b)
  | _ => tb(#[☠])

mutual

theorem exprOfTree_toTree (e : Expr) : exprOfTree (exprToTree e) = e := by
  cases e <;> rw [exprToTree, exprOfTree]
  all_goals
    repeat' rw [exprOfTree_toTree]
  rw [exprListOfTree_toTree]

theorem exprListOfTree_toTree (el : List Expr) :
    (el.map exprToTree).map exprOfTree = el := by
  cases el with
  | nil => rfl
  | cons a el => rw [List.map_cons, List.map_cons, exprOfTree_toTree, exprListOfTree_toTree]

end

@[instance, rocq_alias simuliris.tree_borrows.lang.bor_lang.expr_countable]
opaque exprCountable : Pos.Countable Expr :=
  .ofLeftInverse exprToTree exprOfTree exprOfTree_toTree

@[rocq_alias simuliris.tree_borrows.lang.bor_lang.result_dec_eq]
instance resultDecEq : DecidableEq Result :=
  fun a b => decidable_of_iff (ofResult a = ofResult b) ⟨fun h => ofResult_inj h, congrArg ofResult⟩

@[instance, rocq_alias simuliris.tree_borrows.lang.bor_lang.result_countable]
opaque resultCountable : Pos.Countable Result :=
  .ofPartialInverse (B := Value ⊕ ((Loc × Tag) × Nat))
    (fun
      | .val v => .inl v
      | .place l tg t => .inr ((l, tg), t))
    (fun
      | .inl v => some (.val v)
      | .inr ((l, tg), t) => some (.place l tg t))
    (fun r => by cases r <;> rfl)

@[rocq_alias simuliris.tree_borrows.lang.bor_lang.scalar_inhabited]
instance scalarInhabited : Inhabited Scalar := ⟨.poison⟩

@[rocq_alias simuliris.tree_borrows.lang.bor_lang.expr_inhabited]
instance exprInhabited : Inhabited Expr := ⟨tb(#[☠])⟩

@[rocq_alias simuliris.tree_borrows.lang.bor_lang.result_inhabited]
instance resultInhabited : Inhabited Result := ⟨.val [.poison]⟩

@[instance, rocq_alias simuliris.tree_borrows.lang.bor_lang.state_Inhabited]
opaque stateInhabited : Inhabited State := ⟨⟨∅, ∅, ∅, 0, 0⟩⟩

section
open Iris
variable {SI : Type _} [SIdx SI]
local stepindex SI

@[rocq_alias simuliris.tree_borrows.lang.bor_lang.locO]
scoped instance locO : OFE Loc := OFE.ofDiscrete _
scoped instance : OFE.Discrete Loc := ⟨fun h => h⟩

@[rocq_alias simuliris.tree_borrows.lang.bor_lang.scalarO]
instance scalarO : OFE Scalar := OFE.ofDiscrete _
instance : OFE.Discrete Scalar := ⟨fun h => h⟩

@[rocq_alias simuliris.tree_borrows.lang.bor_lang.resultO]
instance resultO : OFE Result := OFE.ofDiscrete _
instance : OFE.Discrete Result := ⟨fun h => h⟩

@[rocq_alias simuliris.tree_borrows.lang.bor_lang.exprO]
instance exprO : OFE Expr := OFE.ofDiscrete _
instance : OFE.Discrete Expr := ⟨fun h => h⟩

@[rocq_alias simuliris.tree_borrows.lang.bor_lang.stateO]
instance stateO : OFE State := OFE.ofDiscrete _
instance : OFE.Discrete State := ⟨fun h => h⟩

end

@[rocq_alias simuliris.tree_borrows.lang.bor_lang.fill_item_inj]
theorem fillItem_inj (ki : EctxItem) : Function.Injective (fillItem ki) := by
  cases ki <;> intro e e' h <;> simpa [fillItem] using h

@[rocq_alias simuliris.tree_borrows.lang.bor_lang.fill_inj]
theorem fill_inj (k : Ectx) : Function.Injective (fill k) := by
  induction k with
  | nil => exact fun _ _ h => h
  | cons ki k ih => exact fun _ _ h => fillItem_inj ki (ih h)

@[rocq_alias simuliris.tree_borrows.lang.bor_lang.fill_item_result]
theorem fillItem_result (ki : EctxItem) (e : Expr)
    (h : (toResult (fillItem ki e)).isSome) : (toResult e).isSome := by
  cases ki <;> simp [fillItem, toResult] at h

@[rocq_alias simuliris.tree_borrows.lang.bor_lang.fill_item_no_result]
theorem fillItem_no_result (ki : EctxItem) (e : Expr) (_h : toResult e = none) :
    toResult (fillItem ki e) = none := by
  cases ki <;> rfl

@[rocq_alias simuliris.tree_borrows.lang.bor_lang.list_expr_result_eq_inv]
theorem list_expr_result_eq_inv (rl₁ rl₂ : List Result) (e₁ e₂ : Expr) (el₁ el₂ : List Expr)
    (h₁ : toResult e₁ = none) (h₂ : toResult e₂ = none)
    (h : rl₁.map ofResult ++ e₁ :: el₁ = rl₂.map ofResult ++ e₂ :: el₂) :
    rl₁ = rl₂ ∧ el₁ = el₂ := by
  induction rl₁ generalizing rl₂ with
  | nil =>
    cases rl₂ with
    | nil => exact ⟨rfl, (List.cons.inj h).2⟩
    | cons r rs =>
      rw [(List.cons.inj h).1, to_of_result] at h₁
      contradiction
  | cons r rs ih =>
    cases rl₂ with
    | nil =>
      rw [← (List.cons.inj h).1, to_of_result] at h₂
      contradiction
    | cons s ss =>
      obtain ⟨he, ht⟩ := List.cons.inj h
      obtain ⟨hs, hl⟩ := ih ss ht
      exact ⟨by rw [ofResult_inj he, hs], hl⟩

@[rocq_alias simuliris.tree_borrows.lang.bor_lang.fill_item_no_result_inj]
theorem fillItem_no_result_inj (ki₁ ki₂ : EctxItem) (e₁ e₂ : Expr)
    (h₁ : toResult e₁ = none) (h₂ : toResult e₂ = none)
    (he : fillItem ki₁ e₁ = fillItem ki₂ e₂) : ki₁ = ki₂ := by
  cases ki₁ <;> cases ki₂ <;> first
    | rfl
    | contradiction
    | simp only [fillItem] at he
      injection he
      subst_vars
      first
      | rfl
      | rw [to_of_result] at h₁; contradiction
      | rw [to_of_result] at h₂; contradiction
      | congr 1; apply ofResult_inj; assumption

@[rocq_alias simuliris.tree_borrows.lang.bor_lang.fill_result]
theorem fill_result (k : Ectx) (e : Expr) (h : (toResult (fill k e)).isSome) :
    (toResult e).isSome ∧ k = [] := by
  induction k generalizing e with
  | nil => exact ⟨h, rfl⟩
  | cons ki k ih =>
    obtain ⟨hr, rfl⟩ := ih (fillItem ki e) h
    refine ⟨fillItem_result ki e hr, ?_⟩
    cases ki <;> contradiction

@[rocq_alias simuliris.tree_borrows.lang.bor_lang.fill_no_result]
theorem fill_no_result (k : Ectx) (e : Expr) (h : toResult e = none) :
    toResult (fill k e) = none := by
  cases he : toResult (fill k e) with
  | some r =>
    have hv := (fill_result k e (Option.isSome_of_eq_some he)).1
    rw [h] at hv
    contradiction
  | none => rfl

@[rocq_alias simuliris.tree_borrows.lang.bor_lang.base_step]
inductive BaseStep (P : Prog) : Expr → State → Expr → State → List Expr → Prop where
  | headPure σ e e' efs (exprStep : PureExprStep P σ.shp e e' efs) :
    BaseStep P e σ e' σ efs
  | headImpure σ e e' ev h' α' cids' nxtp' nxtc' efs
      (exprStep : MemExprStep σ.shp e ev h' e' efs)
      (instrStep : BorStep σ.strs σ.scs σ.snp σ.snc ev α' cids' nxtp' nxtc') :
    BaseStep P e σ e' ⟨h', α', cids', nxtp', nxtc'⟩ efs

attribute [rocq_alias simuliris.tree_borrows.lang.bor_lang.HeadPureS] BaseStep.headPure
attribute [rocq_alias simuliris.tree_borrows.lang.bor_lang.HeadImpureS] BaseStep.headImpure

@[rocq_alias simuliris.tree_borrows.lang.bor_lang.result_base_stuck]
theorem result_base_stuck (P : Prog) (e₁ σ₁ e₂ σ₂ efs)
    (hs : BaseStep P e₁ σ₁ e₂ σ₂ efs) : toResult e₁ = none := by
  cases hs with
  | headPure _ _ _ _ h => cases h <;> rfl
  | headImpure _ _ _ _ _ _ _ _ _ _ h _ => cases h <;> rfl

/-- The operands evaluated by an immediate context must satisfy `P`. -/
def StrictOperands (P : Expr → Prop) : Expr → Prop
  | .call a b | .proj a b | .conc a b | .binOp _ a b | .write a b | .retag a b .. => P a ∧ P b
  | .endCall a | .deref a _ | .ref a | .copy a | .free a | .let_ _ a _ | .case_ a _ => P a
  | _ => True

theorem StrictOperands.fillItem {P : Expr → Prop} (ki : EctxItem) (e : Expr)
    (h : StrictOperands P (fillItem ki e)) : P e := by
  cases ki <;> first | exact h | exact h.1 | exact h.2

@[rocq_alias simuliris.tree_borrows.lang.bor_lang.base_ctx_step_result]
theorem base_ctx_step_result (P : Prog) (ki : EctxItem) (e σ₁ e₂ σ₂ efs)
    (hs : BaseStep P (fillItem ki e) σ₁ e₂ σ₂ efs) : (toResult e).isSome := by
  suffices h : StrictOperands (fun a => (toResult a).isSome) (fillItem ki e) from
    h.fillItem ki e
  generalize fillItem ki e = redex at hs ⊢
  cases hs
  case' headPure => cases ‹PureExprStep ..›
  case' headImpure => cases ‹MemExprStep ..›
  case call he => exact ⟨rfl, Option.isSome_of_eq_some he⟩
  case let_ he _ => exact he
  case endCall he _ => exact isSome_toValue_result _ (Option.isSome_of_eq_some he)
  all_goals first | exact ⟨rfl, rfl⟩ | rfl | exact True.intro

@[rocq_alias simuliris.tree_borrows.lang.bor_lang.base_step_fill_result]
theorem base_step_fill_result (P : Prog) (ki : EctxItem) (k : Ectx) (e σ₁ e₂ σ₂ efs)
    (hs : BaseStep P (fill k (fillItem ki e)) σ₁ e₂ σ₂ efs) : (toResult e).isSome := by
  induction k generalizing e ki with
  | nil => exact base_ctx_step_result P ki _ _ _ _ _ hs
  | cons ki' k ih => exact fillItem_result ki e (ih ki' (fillItem ki e) hs)

@[rocq_alias simuliris.tree_borrows.lang.bor_lang.head_ectx_step_no_result]
theorem head_ectx_step_no_result (P : Prog) (k : Ectx) (e σ₁ e₂ σ₂ efs)
    (hn : toResult e = none) (hs : BaseStep P (fill k e) σ₁ e₂ σ₂ efs) : k = emptyEctx := by
  cases k with
  | nil => rfl
  | cons ki k =>
    have hv := base_step_fill_result P ki k e _ _ _ _ hs
    rw [hn] at hv
    contradiction

@[rocq_alias simuliris.tree_borrows.lang.bor_lang.of_class]
def ofClass : MixinExprClass Result → Expr
  | .exprVal r => ofResult r
  | .exprCall f r => ofCall f r

@[rocq_alias simuliris.tree_borrows.lang.bor_lang.to_class]
def toClass (e : Expr) : Option (MixinExprClass Result) :=
  match toResult e with
  | some r => some (.exprVal r)
  | none => (toCall e).map fun (fn, r) => .exprCall fn r

@[rocq_alias simuliris.tree_borrows.lang.bor_lang.to_of_class]
theorem to_of_class (m : MixinExprClass Result) : toClass (ofClass m) = some m := by
  cases m with
  | exprVal v => simp [ofClass, toClass, to_of_result]
  | exprCall f v =>
    change ((toResult (ofResult v)).map (Prod.mk f)).map
      (fun p => MixinExprClass.exprCall p.1 p.2) = _
    rw [to_of_result]
    rfl

@[rocq_alias simuliris.tree_borrows.lang.bor_lang.of_to_class]
theorem of_to_class (e : Expr) (m : MixinExprClass Result) (h : toClass e = some m) :
    ofClass m = e := by
  cases m with
  | exprVal v =>
    cases e <;> simp [toClass, toResult, toCall] at h <;> subst v <;> rfl
  | exprCall f v =>
    cases e <;> simp only [toClass, toResult, toCall, Option.map_none, reduceCtorEq,
      Option.some.injEq] at h
    rename_i e₁ e₂
    cases e₁ <;> simp only [toFName, toValue, Option.map_none, reduceCtorEq] at h
    rename_i vl
    cases vl with
    | nil => contradiction
    | cons s vs =>
      cases s <;> cases vs <;> try contradiction
      cases e₂ <;> cases h <;> rfl

@[rocq_alias simuliris.tree_borrows.lang.bor_lang.to_class_result]
theorem to_class_result (e : Expr) (r : Result) (h : toClass e = some (.exprVal r)) :
    toResult e = some r := by
  cases e <;> simp [toClass, toResult, toCall] at h ⊢ <;> exact h

@[rocq_alias simuliris.tree_borrows.lang.bor_lang.to_class_call]
theorem to_class_call (e : Expr) (f : FName) (r : Result)
    (h : toClass e = some (.exprCall f r)) : toCall e = some (f, r) := by
  cases e <;> simp only [toClass, toResult, toCall, Option.map_none, reduceCtorEq,
    Option.some.injEq] at h
  rename_i a b
  unfold toCall
  cases hfn : toFName a <;> cases b <;> simp_all [toResult]

@[rocq_alias simuliris.tree_borrows.lang.bor_lang.to_result_class]
theorem to_result_class (e : Expr) (r : Result) (h : toResult e = some r) :
    toClass e = some (.exprVal r) := by
  cases e <;> cases h <;> rfl

@[rocq_alias simuliris.tree_borrows.lang.bor_lang.to_call_class]
theorem to_call_class (e : Expr) (f : FName) (r : Result) (h : toCall e = some (f, r)) :
    toClass e = some (.exprCall f r) := by
  cases e <;> try contradiction
  rename_i a b
  rw [toClass, show toResult (.call a b) = none from rfl]
  unfold toCall at h ⊢
  cases hfn : toFName a <;> cases hb : toResult b <;> simp_all

@[rocq_alias simuliris.tree_borrows.lang.bor_lang.fill_eq]
theorem fill_eq (P : Prog) (σ₁ σ₂ e₁ e₁' e₂ k k' efs)
    (hn : toResult e₁ = none) (hs : BaseStep P e₁' σ₁ e₂ σ₂ efs)
    (he : fill k e₁ = fill k' e₁') : ∃ k'', k' = ectxCompose k k'' := by
  induction k using FromMathlib.List.reverseRec generalizing k' with
  | nil => exact ⟨k', (List.append_nil _).symm⟩
  | append_singleton k ki ih =>
    cases k' using FromMathlib.List.reverseCases with
    | nil =>
      rw [fill_app] at he
      change fillItem ki (fill k e₁) = e₁' at he
      rw [← he] at hs
      have hv := base_ctx_step_result P ki _ _ _ _ _ hs
      exact False.elim (Option.not_isSome_iff_eq_none.mpr hn (fill_result k e₁ hv).1)
    | append_singleton k' ki' =>
      rw [fill_app, fill_app] at he
      have hk := fillItem_no_result_inj ki ki' _ _ (fill_no_result k e₁ hn)
        (fill_no_result k' e₁' (result_base_stuck P _ _ _ _ _ hs)) he
      subst ki'
      obtain ⟨k'', rfl⟩ := ih k' (fillItem_inj ki he)
      exact ⟨k'', List.append_assoc ..⟩

@[rocq_alias simuliris.tree_borrows.lang.bor_lang.bor_lang_mixin]
theorem borLangMixin :
    LanguageMixin ofClass toClass emptyEctx ectxCompose fill substMap freeVars applyFunc BaseStep where
  to_of_class := to_of_class
  of_to_class := of_to_class
  val_base_step P v σ₁ e₂ σ₂ efs hs := by
    have h := result_base_stuck P _ _ _ _ _ hs
    change toResult (ofResult v) = none at h
    rw [to_of_result] at h
    contradiction
  call_base_step P f v σ₁ e₂ σ₂ efs := by
    constructor
    · intro hs
      cases hs with
      | headPure _ _ _ _ h =>
        cases h with
        | call fn _ _ arg hf ha =>
          rw [to_of_result] at ha
          cases ha
          exact ⟨fn, hf, rfl, rfl, rfl⟩
      | headImpure _ _ _ _ _ _ _ _ _ _ h _ => cases h
    · rintro ⟨fn, hf, rfl, rfl, rfl⟩
      exact .headPure _ _ _ _ (.call fn _ f v hf (to_of_result v))
  subst_map_empty := substMap_empty
  subst_map_subst_map := substMap_substMap
  subst_map_free_vars := substMap_freeVars
  free_vars_subst_map := freeVars_substMap
  fill_empty _ := rfl
  fill_comp k₁ k₂ e := (fill_app k₂ k₁ e).symm
  fill_inj := fill_inj
  fill_class k e h := by
    obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp h
    cases c with
    | exprVal v =>
      right
      have hv := to_class_result _ _ hc
      obtain ⟨v', hv'⟩ := Option.isSome_iff_exists.mp
        (fill_result k e (Option.isSome_of_eq_some hv)).1
      exact ⟨v', to_result_class _ _ hv'⟩
    | exprCall f v =>
      cases hv : toResult e with
      | some r => exact .inr ⟨r, to_result_class _ _ hv⟩
      | none =>
        left
        have hcall := to_class_call _ _ _ hc
        have hnone : k ≠ emptyEctx → toCall (fill k e) = none := by
          clear hc hcall h
          cases k with
          | nil => exact fun hne => (hne rfl).elim
          | cons ki k =>
            intro hne
            clear hne
            induction k generalizing ki e with
            | nil =>
              change toCall (fillItem ki e) = none
              cases ki <;> try rfl
              · cases e <;> first | contradiction | rfl
              · simp only [fillItem, toCall, hv]
                split <;> rfl
            | cons ki' k ih => exact ih _ (fillItem_no_result ki e hv) ki'
        cases k with
        | nil => rfl
        | cons ki k => rw [hnone (by intro he; contradiction)] at hcall; contradiction
  step_by_val P k k' e₁' eᵣ σ₁ e₂ σ₂ efs he hn hs := by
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
      cases hv : toResult e₁' with
      | none => rfl
      | some v => rw [to_result_class _ _ hv] at hc; contradiction
  base_ctx_step_val P k e σ₁ e₂ σ₂ efs hs := by
    cases hv : toResult e with
    | some v => exact .inr ⟨v, to_result_class _ _ hv⟩
    | none => exact .inl (head_ectx_step_no_result P k e _ _ _ _ hv hs)

end BorLang

open BorLang in
@[rocq_alias simuliris.tree_borrows.lang.bor_lang]
abbrev borLang : Language where
  expr := Expr
  val := Result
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
  languageMixin := borLangMixin

end Simuliris.TreeBorrows
