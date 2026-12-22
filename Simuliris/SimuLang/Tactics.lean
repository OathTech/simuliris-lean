/-
Copyright (c) Iris developers and Simuliris developers
Released under the BSD 3-Clause license as described in LICENSE.
Port of simuliris/theories/simulang/tactics.v at 669e5f6.

The context search adapts the Qq approach in Iris/HeapLang/Tactic.lean at dd3afcc7.
Copyright (c) The Iris-Lean Contributors. Original authors Fernando Leal and Klaus Kraßnitzer.
Released under Apache 2.0 as described in LICENSE.iris-lean.
-/
module

public import Simuliris.SimuLang.Lang
public import Simuliris.SimuLang.Notation
public import Simuliris.Std.ListToMap
public meta import Qq
public meta import Lean.Elab.Tactic

/-! Evaluation contexts, head-step automation and reflective substitution. -/

@[expose] public section

namespace Simuliris.SimuLang
open SimpLang GMap
open Iris.Std (LawfulSet)

section Reshape
open Lean Meta Elab Tactic Qq

/-- The alternatives are ordered as in the Ltac match. When the right
argument is a value, trying the left first still permits backtracking to
the right. No evaluation context goes under a loop or a fork. -/
private meta def reshapeItems (e : Q(SimpLang.Expr)) :
    MetaM (List (Q(EctxItem) × Q(SimpLang.Expr))) := do
  match e with
  | ~q(.let_ $x $a $b) => return [(q(.let_ $x $b), a)]
  | ~q(.call $a (.val $v)) => return [(q(.callL $v), a), (q(.callR $a), q(.val $v))]
  | ~q(.call $a $b) => return [(q(.callR $a), b)]
  | ~q(.unOp $op $a) => return [(q(.unOp $op), a)]
  | ~q(.binOp $op $a (.val $v)) =>
    return [(q(.binOpL $op $v), a), (q(.binOpR $op $a), q(.val $v))]
  | ~q(.binOp $op $a $b) => return [(q(.binOpR $op $a), b)]
  | ~q(.ite $a $b $c) => return [(q(.ite $b $c), a)]
  | ~q(.pair $a (.val $v)) => return [(q(.pairL $v), a), (q(.pairR $a), q(.val $v))]
  | ~q(.pair $a $b) => return [(q(.pairR $a), b)]
  | ~q(.fst $a) => return [(q(.fst), a)]
  | ~q(.snd $a) => return [(q(.snd), a)]
  | ~q(.injL $a) => return [(q(.injL), a)]
  | ~q(.injR $a) => return [(q(.injR), a)]
  | ~q(.match_ $a $x $b $y $c) => return [(q(.match_ $x $b $y $c), a)]
  | ~q(.allocN $a (.val $v)) => return [(q(.allocNL $v), a), (q(.allocNR $a), q(.val $v))]
  | ~q(.allocN $a $b) => return [(q(.allocNR $a), b)]
  | ~q(.freeN $a (.val $v)) => return [(q(.freeNL $v), a), (q(.freeNR $a), q(.val $v))]
  | ~q(.freeN $a $b) => return [(q(.freeNR $a), b)]
  | ~q(.load $o $a) => return [(q(.load $o), a)]
  | ~q(.store $o $a (.val $v)) =>
    return [(q(.storeL $o $v), a), (q(.storeR $o $a), q(.val $v))]
  | ~q(.store $o $a $b) => return [(q(.storeR $o $a), b)]
  | _ => return []

/-- Try the given tactic at the whole expression and then at each
permitted hole, restoring the previous state on each failed attempt. -/
@[rocq_alias simuliris.simulang.tactics.reshape_expr]
meta partial def reshapeExpr {m : Type → Type} {σ α : Type} [Monad m]
    [MonadBacktrack σ m] [MonadExcept Exception m] [MonadLiftT MetaM m]
    (e : Q(SimpLang.Expr)) (tac : Q(List EctxItem) → Q(SimpLang.Expr) → m α) :
    m (Option α) :=
  go q([]) e
where
  go (K : Q(List EctxItem)) (a : Q(SimpLang.Expr)) : m (Option α) := do
    if let some r ← observing? (tac K a) then return some r
    for (ki, b) in ← reshapeItems a do
      if let some r ← go q($ki :: $K) b then return some r
    return none

elab "reshape_expr " e:term " with " k:ident t:ident " => " tac:tacticSeq : tactic =>
  withMainContext do
    let e ← elabTerm e (some q(SimpLang.Expr))
    let result ← reshapeExpr (m := TacticM) e fun K a => do
      let g ← getMainGoal
      let (_, g) ← (← g.define k.getId q(List EctxItem) K).intro1P
      let (_, g) ← (← g.define t.getId q(SimpLang.Expr) a).intro1P
      replaceMainGoal [g]
      withoutRecover <| evalTactic tac
    unless result.isSome do throwError "reshape_expr: no decomposition succeeded"

end Reshape

section Inversion
open Lean Meta Elab Tactic

/-- Invert one known redex. Leave arbitrary expression variables alone. -/
private meta def invertRedex (g : MVarId) : MetaM (Option (List MVarId)) := g.withContext do
  for h in (← getLCtx) do
    if h.isImplementationDetail then continue
    let ty ← instantiateMVars h.type
    if let some (_, lhs, rhs) := ty.eq? then
      if lhs.isAppOfArity ``SimpLang.toVal 1 && rhs.isAppOfArity ``Option.some 2 then
        let pr := mkApp3 (mkConst ``SimpLang.of_to_val) lhs.appArg! rhs.appArg! h.toExpr
        let r ← g.replace h.fvarId pr
        return some [r.mvarId]
    let ty ← whnf ty
    if ty.isAppOfArity ``BaseStep 6 && !ty.getAppArgs[1]!.consumeMData.isFVar then
      return some ((← g.cases h.fvarId).toList.map (·.mvarId))
  return none

@[rocq_alias simuliris.simulang.tactics.inv_base_step]
meta partial def invBaseStep : TacticM Unit := do
  let rec loop (g : MVarId) : TacticM (List MVarId) := do
    let gs ← run g do
      evalTactic (← `(tactic| (simp_all (config := { failIfUnchanged := false }) only [Option.some.injEq,
        Prod.mk.injEq, LockState.read.injEq, Nat.add_right_cancel_iff,
        _root_.Std.ExtTreeMap.getElem?_insert_self, _root_.Std.ExtTreeMap.getElem?_erase_self,
        _root_.Std.ExtTreeMap.getElem?_empty, SimpLang.to_of_val]) <;> subst_vars))
    let mut out := []
    for g in gs do
      if let some next ← invertRedex g then
        for g' in next do out := out ++ (← loop g')
      else out := out ++ [g]
    return out
  replaceMainGoal (← loop (← getMainGoal))

elab "inv_base_step" : tactic => invBaseStep

end Inversion

/-- The base-step hints first supply the three witnesses of reducibility,
then use fresh allocation or the matching constructor. -/
macro "solve_base_step" : tactic =>
  `(tactic| (
    try (apply Exists.intro; apply Exists.intro; apply Exists.intro)
    first | apply alloc_fresh | constructor
    all_goals first | assumption | rfl | simp_all))

namespace W

/-- Syntax with unknown fragments, optional bounds on their free variables,
and delayed simultaneous substitutions. -/
@[rocq_alias simuliris.simulang.tactics.W.expr]
inductive Expr where
  | expr (e : SimpLang.Expr)
  | closedExpr (f : List Ident) (e : SimpLang.Expr) (hfree : SimpLang.freeVars e ⊆ LawfulSet.ofList f)
  | substMap (xs : List (Ident × Val)) (e : Expr)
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

attribute [rocq_alias simuliris.simulang.tactics.W.Expr] Expr.expr
attribute [rocq_alias simuliris.simulang.tactics.W.ClosedExpr] Expr.closedExpr
attribute [rocq_alias simuliris.simulang.tactics.W.SubstMap] Expr.substMap
attribute [rocq_alias simuliris.simulang.tactics.W.Val] Expr.val
attribute [rocq_alias simuliris.simulang.tactics.W.Var] Expr.var
attribute [rocq_alias simuliris.simulang.tactics.W.GlobalVar] Expr.globalVar
attribute [rocq_alias simuliris.simulang.tactics.W.Let] Expr.let_
attribute [rocq_alias simuliris.simulang.tactics.W.Call] Expr.call
attribute [rocq_alias simuliris.simulang.tactics.W.UnOp] Expr.unOp
attribute [rocq_alias simuliris.simulang.tactics.W.BinOp] Expr.binOp
attribute [rocq_alias simuliris.simulang.tactics.W.If] Expr.ite
attribute [rocq_alias simuliris.simulang.tactics.W.While] Expr.while_
attribute [rocq_alias simuliris.simulang.tactics.W.Pair] Expr.pair
attribute [rocq_alias simuliris.simulang.tactics.W.Fst] Expr.fst
attribute [rocq_alias simuliris.simulang.tactics.W.Snd] Expr.snd
attribute [rocq_alias simuliris.simulang.tactics.W.InjL] Expr.injL
attribute [rocq_alias simuliris.simulang.tactics.W.InjR] Expr.injR
attribute [rocq_alias simuliris.simulang.tactics.W.Match] Expr.match_
attribute [rocq_alias simuliris.simulang.tactics.W.Fork] Expr.fork
attribute [rocq_alias simuliris.simulang.tactics.W.AllocN] Expr.allocN
attribute [rocq_alias simuliris.simulang.tactics.W.FreeN] Expr.freeN
attribute [rocq_alias simuliris.simulang.tactics.W.Load] Expr.load
attribute [rocq_alias simuliris.simulang.tactics.W.Store] Expr.store

@[rocq_alias simuliris.simulang.tactics.W.to_expr]
def toExpr : Expr → SimpLang.Expr
  | .expr e => e
  | .closedExpr _ e _ => e
  | .substMap xs e => SimpLang.substMap (listToMap xs) (toExpr e)
  | .val v => .val v
  | .var x => .var x
  | .globalVar x => .globalVar x
  | .let_ y a b => .let_ y (toExpr a) (toExpr b)
  | .call a b => .call (toExpr a) (toExpr b)
  | .unOp op a => .unOp op (toExpr a)
  | .binOp op a b => .binOp op (toExpr a) (toExpr b)
  | .ite a b c => .ite (toExpr a) (toExpr b) (toExpr c)
  | .while_ a b => .while_ (toExpr a) (toExpr b)
  | .pair a b => .pair (toExpr a) (toExpr b)
  | .fst a => .fst (toExpr a)
  | .snd a => .snd (toExpr a)
  | .injL a => .injL (toExpr a)
  | .injR a => .injR (toExpr a)
  | .match_ a x₁ b x₂ c => .match_ (toExpr a) x₁ (toExpr b) x₂ (toExpr c)
  | .fork a => .fork (toExpr a)
  | .allocN a b => .allocN (toExpr a) (toExpr b)
  | .freeN a b => .freeN (toExpr a) (toExpr b)
  | .load o a => .load o (toExpr a)
  | .store o a b => .store o (toExpr a) (toExpr b)

section Reification
open Lean Meta Qq

private meta def reifyClosed (e : Q(SimpLang.Expr)) (h : LocalDecl) (ty : Q(Prop)) :
    MetaM (Option Q(W.Expr)) := do
  match ty with
  | ~q(SimpLang.freeVars $a ⊆ LawfulSet.ofList $f) =>
    unless ← isDefEq e a do return none
    let hf : Q(SimpLang.freeVars $e ⊆ LawfulSet.ofList $f) ← pure h.toExpr
    return some q(W.Expr.closedExpr $f $e $hf)
  | _ => return none

/-- Reify a SimuLang expression, using a local free-variable bound
for a fragment whose syntax is unknown. -/
@[rocq_alias simuliris.simulang.tactics.W.of_expr]
meta partial def ofExpr (e : Q(SimpLang.Expr)) : MetaM Q(W.Expr) := do
  match e with
  | ~q(SimpLang.substMap (listToMap $xs) $a) => return q(.substMap $xs $(← ofExpr a))
  | ~q(SimpLang.substMap $xs $a) => return q(.substMap (Std.ExtTreeMap.toList $xs) $(← ofExpr a))
  | ~q(.val $v) => return q(.val $v)
  | ~q(.var $x) => return q(.var $x)
  | ~q(.globalVar $x) => return q(.globalVar $x)
  | ~q(.let_ $y $a $b) => return q(.let_ $y $(← ofExpr a) $(← ofExpr b))
  | ~q(.call $a $b) => return q(.call $(← ofExpr a) $(← ofExpr b))
  | ~q(.unOp $op $a) => return q(.unOp $op $(← ofExpr a))
  | ~q(.binOp $op $a $b) => return q(.binOp $op $(← ofExpr a) $(← ofExpr b))
  | ~q(.ite $a $b $c) => return q(.ite $(← ofExpr a) $(← ofExpr b) $(← ofExpr c))
  | ~q(.while_ $a $b) => return q(.while_ $(← ofExpr a) $(← ofExpr b))
  | ~q(.pair $a $b) => return q(.pair $(← ofExpr a) $(← ofExpr b))
  | ~q(.fst $a) => return q(.fst $(← ofExpr a))
  | ~q(.snd $a) => return q(.snd $(← ofExpr a))
  | ~q(.injL $a) => return q(.injL $(← ofExpr a))
  | ~q(.injR $a) => return q(.injR $(← ofExpr a))
  | ~q(.match_ $a $x₁ $b $x₂ $c) => return q(.match_ $(← ofExpr a) $x₁ $(← ofExpr b) $x₂ $(← ofExpr c))
  | ~q(.fork $a) => return q(.fork $(← ofExpr a))
  | ~q(.allocN $a $b) => return q(.allocN $(← ofExpr a) $(← ofExpr b))
  | ~q(.freeN $a $b) => return q(.freeN $(← ofExpr a) $(← ofExpr b))
  | ~q(.load $o $a) => return q(.load $o $(← ofExpr a))
  | ~q(.store $o $a $b) => return q(.store $o $(← ofExpr a) $(← ofExpr b))
  | _ =>
    for h in ← getLCtx do
      if h.isImplementationDetail then continue
      if let some r ← reifyClosed e h h.type then return r
    return q(.expr $e)

end Reification

@[rocq_alias simuliris.simulang.tactics.W.subst]
def subst (x : Ident) (v : Val) : Expr → Expr
  | .expr e => .substMap [(x, v)] (.expr e)
  | .closedExpr f e h =>
    if x ∈ f then .substMap [(x, v)] (.closedExpr f e h) else .closedExpr f e h
  | .substMap xs e =>
    if x ∈ xs.map Prod.fst then .substMap xs e else .substMap xs (subst x v e)
  | .val w => .val w
  | .var y => if x = y then .val v else .var y
  | .globalVar y => .globalVar y
  | .let_ y a b => .let_ y (subst x v a) (if Binder.named x ≠ y then subst x v b else b)
  | .call a b => .call (subst x v a) (subst x v b)
  | .unOp op a => .unOp op (subst x v a)
  | .binOp op a b => .binOp op (subst x v a) (subst x v b)
  | .ite a b c => .ite (subst x v a) (subst x v b) (subst x v c)
  | .while_ a b => .while_ (subst x v a) (subst x v b)
  | .pair a b => .pair (subst x v a) (subst x v b)
  | .fst a => .fst (subst x v a)
  | .snd a => .snd (subst x v a)
  | .injL a => .injL (subst x v a)
  | .injR a => .injR (subst x v a)
  | .match_ a x₁ b x₂ c => .match_ (subst x v a) x₁
      (if Binder.named x ≠ x₁ then subst x v b else b) x₂
      (if Binder.named x ≠ x₂ then subst x v c else c)
  | .fork a => .fork (subst x v a)
  | .allocN a b => .allocN (subst x v a) (subst x v b)
  | .freeN a b => .freeN (subst x v a) (subst x v b)
  | .load o a => .load o (subst x v a)
  | .store o a b => .store o (subst x v a) (subst x v b)

@[rocq_alias simuliris.simulang.tactics.W.to_expr_subst]
theorem toExpr_subst (x : Ident) (v : Val) (e : Expr) :
    toExpr (subst x v e) = SimpLang.subst x v (toExpr e) := by
  induction e
  case expr =>
    simp only [subst, toExpr, listToMap_cons, listToMap_nil]
    rw [← substMap_subst, SimpLang.substMap_empty]
  case closedExpr f e h =>
    rw [subst]
    split
    · simp only [toExpr, listToMap_cons, listToMap_nil]
      rw [← substMap_subst, SimpLang.substMap_empty]
    · rename_i hn
      rw [toExpr, SimpLang.subst_freeVars _ _ _ (fun he => hn (LawfulSet.mem_ofList.mpr (h x he)))]
  case substMap xs e ih =>
    rw [subst]
    split
    · rename_i hm
      rw [toExpr, SimpLang.subst_freeVars]
      rw [SimpLang.freeVars_substMap, dom_listToMap]
      exact fun h => (LawfulSet.mem_diff.mp h).2 (LawfulSet.mem_ofList.mp hm)
    · rename_i hn
      have hnone : (listToMap xs)[x]? = none := by
        apply Option.not_isSome_iff_eq_none.mp
        rw [← mem_dom, dom_listToMap, ← LawfulSet.mem_ofList]
        exact hn
      rw [toExpr, ih, toExpr, substMap_subst, ← subst_substMap, erase_eq_self hnone]
  all_goals simp_all only [subst, toExpr, SimpLang.subst]
  all_goals split <;> simp_all [toExpr]
  all_goals split <;> simp_all

@[rocq_alias simuliris.simulang.tactics.W.tac_to_expr_subst]
theorem tac_toExpr_subst (x : Ident) (v : Val) (e : SimpLang.Expr)
    (P : SimpLang.Expr → Prop) (e' e'' : Expr)
    (he : e = toExpr e') (hs : subst x v e' = e'') (hp : P (toExpr e'')) :
    P (SimpLang.subst x v e) := by
  rw [he, ← toExpr_subst, hs]
  exact hp

@[rocq_alias simuliris.simulang.tactics.W.add_substmap]
def addSubstMap (xs : List (Ident × Val)) (e : Expr) : Expr :=
  match xs with
  | [] => e
  | _ => .substMap xs e

@[rocq_alias simuliris.simulang.tactics.W.to_expr_add_substmap]
theorem toExpr_addSubstMap (xs : List (Ident × Val)) (e : Expr) :
    toExpr (addSubstMap xs e) = SimpLang.substMap (listToMap xs) (toExpr e) := by
  cases xs with
  | nil => rw [addSubstMap, listToMap_nil, SimpLang.substMap_empty]
  | cons => rfl

/-- Collapse consecutive simultaneous substitutions, with inner bindings first. -/
@[rocq_alias simuliris.simulang.tactics.W.combine_subst_map]
def combineSubstMap (xs : List (Ident × Val)) : Expr → Expr
  | .substMap ys e => combineSubstMap (ys ++ xs) e
  | .expr e => addSubstMap xs (.expr e)
  | .closedExpr f e h => addSubstMap xs (.closedExpr f e h)
  | .val v => addSubstMap xs (.val v)
  | .var x => addSubstMap xs (.var x)
  | .globalVar x => addSubstMap xs (.globalVar x)
  | .let_ y a b => addSubstMap xs (.let_ y (combineSubstMap [] a) (combineSubstMap [] b))
  | .call a b => addSubstMap xs (.call (combineSubstMap [] a) (combineSubstMap [] b))
  | .unOp op a => addSubstMap xs (.unOp op (combineSubstMap [] a))
  | .binOp op a b => addSubstMap xs (.binOp op (combineSubstMap [] a) (combineSubstMap [] b))
  | .ite a b c => addSubstMap xs (.ite (combineSubstMap [] a) (combineSubstMap [] b) (combineSubstMap [] c))
  | .while_ a b => addSubstMap xs (.while_ (combineSubstMap [] a) (combineSubstMap [] b))
  | .pair a b => addSubstMap xs (.pair (combineSubstMap [] a) (combineSubstMap [] b))
  | .fst a => addSubstMap xs (.fst (combineSubstMap [] a))
  | .snd a => addSubstMap xs (.snd (combineSubstMap [] a))
  | .injL a => addSubstMap xs (.injL (combineSubstMap [] a))
  | .injR a => addSubstMap xs (.injR (combineSubstMap [] a))
  | .match_ a x₁ b x₂ c => addSubstMap xs
      (.match_ (combineSubstMap [] a) x₁ (combineSubstMap [] b) x₂ (combineSubstMap [] c))
  | .fork a => addSubstMap xs (.fork (combineSubstMap [] a))
  | .allocN a b => addSubstMap xs (.allocN (combineSubstMap [] a) (combineSubstMap [] b))
  | .freeN a b => addSubstMap xs (.freeN (combineSubstMap [] a) (combineSubstMap [] b))
  | .load o a => addSubstMap xs (.load o (combineSubstMap [] a))
  | .store o a b => addSubstMap xs (.store o (combineSubstMap [] a) (combineSubstMap [] b))

@[rocq_alias simuliris.simulang.tactics.W.to_expr_combine_subst_map]
theorem toExpr_combineSubstMap (xs : List (Ident × Val)) (e : Expr) :
    toExpr (combineSubstMap xs e) = SimpLang.substMap (listToMap xs) (toExpr e) := by
  induction e generalizing xs <;>
    simp_all only [combineSubstMap, toExpr_addSubstMap, toExpr, listToMap_nil,
      listToMap_append, SimpLang.substMap_substMap, SimpLang.substMap_empty]

@[rocq_alias simuliris.simulang.tactics.W.to_expr_combine_subst_map_empty]
theorem toExpr_combineSubstMap_empty (e : Expr) : toExpr (combineSubstMap [] e) = toExpr e := by
  rw [toExpr_combineSubstMap, listToMap_nil, SimpLang.substMap_empty]

@[rocq_alias simuliris.simulang.tactics.W.tac_to_expr_combine_subst_map]
theorem tac_toExpr_combineSubstMap (e : Expr) (P : SimpLang.Expr → Prop) (e' : Expr)
    (he : combineSubstMap [] e = e') (hp : P (toExpr e')) : P (toExpr e) := by
  rw [← he, toExpr_combineSubstMap_empty] at hp
  exact hp

/-- A hint for the logical relation tactic. Unknown fragments contribute
no names, so the result alone cannot certify that a term is closed. -/
@[rocq_alias simuliris.simulang.tactics.W.free_vars]
def freeVars : Expr → List Ident
  | .expr _ => []
  | .closedExpr f _ _ => f
  | .substMap xs e => (freeVars e).filter fun v => decide (v ∉ xs.map Prod.fst)
  | .val _ => []
  | .var x => [x]
  | .globalVar _ => []
  | .let_ x a b => freeVars a ++ (freeVars b).filter fun v => decide (v ∉ binderList x)
  | .match_ a x b y c =>
    freeVars a ++ ((freeVars b).filter fun v => decide (v ∉ binderList x)) ++
      ((freeVars c).filter fun v => decide (v ∉ binderList y))
  | .unOp _ a | .fst a | .snd a | .injL a | .injR a | .fork a | .load _ a => freeVars a
  | .call a b | .while_ a b | .binOp _ a b | .pair a b | .allocN a b | .freeN a b
  | .store _ a b => freeVars a ++ freeVars b
  | .ite a b c => freeVars a ++ freeVars b ++ freeVars c

@[rocq_alias simuliris.simulang.tactics.W.is_closed]
def isClosed (free : List Ident) : Expr → Bool
  | .expr _ => false
  | .closedExpr f _ _ => decide (List.Subperm f free)
  | .substMap xs e => isClosed (xs.map Prod.fst ++ free) e
  | .val _ => true
  | .var x => decide (x ∈ free)
  | .globalVar _ => true
  | .let_ x a b => isClosed free a && isClosed (binderList x ++ free) b
  | .match_ a x b y c =>
    isClosed free a && isClosed (binderList x ++ free) b && isClosed (binderList y ++ free) c
  | .unOp _ a | .fst a | .snd a | .injL a | .injR a | .fork a | .load _ a => isClosed free a
  | .call a b | .while_ a b | .binOp _ a b | .pair a b | .allocN a b | .freeN a b
  | .store _ a b => isClosed free a && isClosed free b
  | .ite a b c => isClosed free a && isClosed free b && isClosed free c

@[rocq_alias simuliris.simulang.tactics.W.to_expr_is_closed]
theorem toExpr_isClosed (xs : List Ident) (e : Expr) (h : isClosed xs e) :
    SimpLang.freeVars (toExpr e) ⊆ LawfulSet.ofList xs := by
  have hbind {x : Binder} {e : Expr} {xs : List Ident}
      (hs : SimpLang.freeVars (toExpr e) ⊆ LawfulSet.ofList (binderList x ++ xs)) :
      SimpLang.freeVars (toExpr e) \ SimpLang.freeVars.binderToCtx x ⊆ LawfulSet.ofList xs := by
    intro y hy
    obtain ⟨he, hn⟩ := LawfulSet.mem_diff.mp hy
    have hmem := List.mem_append.mp (LawfulSet.mem_ofList.mpr (hs _ he))
    apply LawfulSet.mem_ofList.mp
    exact hmem.resolve_left (by
      cases x with
      | anon => simp [binderList]
      | named x =>
        rw [SimpLang.freeVars.binderToCtx, LawfulSet.mem_singleton] at hn
        simpa [binderList] using hn)
  have hunion {A B C : GSet Ident} (ha : A ⊆ C) (hb : B ⊆ C) : A ∪ B ⊆ C :=
    fun y hy => (LawfulSet.mem_union.mp hy).elim (ha y) (hb y)
  induction e generalizing xs <;>
    simp only [isClosed, Bool.and_eq_true, decide_eq_true_eq] at h <;>
    simp only [toExpr, SimpLang.freeVars]
  case expr => contradiction
  case closedExpr f e hf =>
    exact fun y hy => LawfulSet.mem_ofList.mp (h.subset (LawfulSet.mem_ofList.mpr (hf y hy)))
  case substMap ys e ih =>
    rw [SimpLang.freeVars_substMap, dom_listToMap]
    intro y hy
    obtain ⟨hy, hn⟩ := LawfulSet.mem_diff.mp hy
    exact LawfulSet.mem_ofList.mp ((List.mem_append.mp (LawfulSet.mem_ofList.mpr
      (ih _ h y hy))).resolve_left (mt LawfulSet.mem_ofList.mp hn))
  case val | globalVar => exact LawfulSet.empty_subset
  case var x =>
    intro y hy
    rw [LawfulSet.mem_singleton] at hy
    subst y
    exact LawfulSet.mem_ofList.mp h
  case let_ x a b ha hb => exact hunion (ha _ h.1) (hbind (hb _ h.2))
  case match_ a x b y c ha hb hc =>
    exact hunion (hunion (ha _ h.1.1) (hbind (hb _ h.1.2))) (hbind (hc _ h.2))
  case ite a b c ha hb hc => exact hunion (hunion (ha _ h.1.1) (hb _ h.1.2)) (hc _ h.2)
  all_goals first
    | exact hunion (by apply_assumption; exact h.1) (by apply_assumption; exact h.2)
    | apply_assumption; exact h

@[rocq_alias simuliris.simulang.tactics.W.to_expr_is_closed_empty]
theorem toExpr_isClosed_empty (e : Expr) (h : isClosed [] e) : SimpLang.freeVars (toExpr e) = ∅ := by
  apply LawfulSet.ext
  intro x
  exact ⟨fun hx => by simpa only [LawfulSet.ofList_nil] using toExpr_isClosed [] e h x hx,
    fun hx => (LawfulSet.mem_empty hx).elim⟩

end W

theorem applyFunc_mk (x : Ident) (e : Expr) (v : Val) :
    SimpLang.applyFunc (x, e) v = SimpLang.subst x v e := rfl

-- Reduce only a known binder. With a variable binder the head must
-- stay visible for subst'_substMap in the let and match rules.
theorem subst'_named (x : Ident) (v : Val) :
    SimpLang.subst' (.named x) v = SimpLang.subst x v := rfl

theorem subst'_anon (v : Val) : SimpLang.subst' .anon v = id := rfl

theorem singleton_toList (x : Ident) (v : Val) :
    ((∅ : GMap Ident Val).insert x v).toList = [(x, v)] := rfl

section Tactics
open Lean Meta Elab Tactic Qq

/-- The reified expression may mention a list representation of a symbolic
map. Its interpretation is the original map by the round-trip lemma. -/
private meta def reificationEq (e : Q(SimpLang.Expr)) (w : Q(W.Expr)) :
    TacticM Q($e = W.toExpr $w) := do
  let m ← mkFreshExprSyntheticOpaqueMVar q($e = W.toExpr $w)
  let gs ← run m.mvarId! do
    evalTactic (← `(tactic| first | rfl | simp only [W.toExpr, listToMap_toList]))
  unless gs.isEmpty do throwError "could not justify the reification of {e}"
  instantiateMVars m

/-- Simplify a substitution via the two checked transformations of W. -/
private meta def simplifySubstAt (g : MVarId) (goal redex : Lean.Expr) : TacticM MVarId := do
  let #[x, v, raw] := redex.getAppArgs | throwError "expected a substitution"
  let e : Q(SimpLang.Expr) ← pure raw
  let w ← W.ofExpr e
  let he ← reificationEq e w
  let motive := mkLambda `arg .default q(SimpLang.Expr) (← kabstract goal redex)
  let sub := mkApp3 (mkConst ``W.subst) x v w
  let combined := mkApp2 (mkConst ``W.combineSubstMap) q(([] : List (Simuliris.Ident × Val))) sub
  let base := mkApp (mkConst ``W.toExpr) combined
  let next ← mkFreshExprSyntheticOpaqueMVar (mkApp motive base).headBeta
  let proof := mkApp5 (mkConst ``W.tac_toExpr_combineSubstMap)
    sub motive combined (← mkEqRefl combined) next
  let result := mkAppN (mkConst ``W.tac_toExpr_subst) #[x, v, e, motive, w, sub, he,
    ← mkEqRefl sub, proof]
  check result
  unless ← isDefEq (← inferType result) goal do throwError "substitution does not match the goal"
  g.assign result
  return next.mvarId!

@[rocq_alias simuliris.simulang.tactics.simpl_subst]
meta def simplSubst : TacticM Unit := withMainContext do
  let pre ← run (← getMainGoal) do
    evalTactic (← `(tactic| simp (config := { failIfUnchanged := false }) only
      [applyFunc_mk, subst'_named, subst'_anon, id_eq]))
  let [g] := pre | replaceMainGoal pre
  let mut g := g
  repeat
    let goal ← instantiateMVars (← g.getType)
    let some redex := goal.find? (fun r => r.isAppOfArity ``SimpLang.subst 3 &&
      !r.hasLooseBVars && !r.appArg!.consumeMData.isAppOfArity ``SimpLang.subst 3) | break
    let g' ← simplifySubstAt g goal redex
    let gs ← run g' do
      evalTactic (← `(tactic| simp (config := { decide := true }) only
        [W.toExpr, W.subst, W.combineSubstMap, W.addSubstMap.eq_1, W.addSubstMap.eq_2,
          singleton_toList, listToMap_nil, W.toExpr_addSubstMap, SimpLang.substMap_empty,
          listToMap_toList, List.append_nil, List.nil_append, List.cons_append, List.cons_ne_nil,
          Std.ExtTreeMap.map_fst_toList_eq_keys, Std.ExtTreeMap.mem_keys,
          Std.ExtTreeMap.mem_insert, Std.ExtTreeMap.not_mem_empty, ite_true, ite_false, ite_self,
          List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, not_false_eq_true,
          not_true_eq_false, ne_eq, eq_self, or_false, or_true]))
    let [next] := gs | return ← replaceMainGoal gs
    g := next
  let final ← run g do
    evalTactic (← `(tactic| simp (config := { failIfUnchanged := false }) only [listToMap_cons, listToMap_nil]))
  replaceMainGoal final

elab "simpl_subst" : tactic => simplSubst

@[rocq_alias simuliris.simulang.tactics.solve_is_closed]
meta def solveIsClosed : TacticM Unit := withMainContext do
  let g ← getMainGoal
  let some (_, lhs, _) := (← instantiateMVars (← g.getType)).eq?
    | throwError "solve_is_closed expects an empty free-variable set"
  unless lhs.isAppOf ``SimpLang.freeVars || lhs.isAppOf ``Language.freeVars do
    throwError "solve_is_closed expects the free variables of a SimuLang expression"
  let e : Q(SimpLang.Expr) ← pure lhs.appArg!
  let w ← W.ofExpr e
  let he ← reificationEq e w
  let m ← mkFreshExprSyntheticOpaqueMVar q(W.isClosed [] $w = true)
  let gs ← run m.mvarId! do
    withoutRecover <| evalTactic (← `(tactic| first
      | rfl
      | simp (config := { decide := true }) only [W.isClosed, binderList, singleton_toList,
          List.map_nil, List.map_cons, List.append_nil, List.nil_append, List.cons_append,
          Bool.and_eq_true, decide_eq_true_eq, List.Subperm.refl, List.mem_cons,
          List.not_mem_nil, eq_self, or_true, true_or, or_false, true_and, and_true]))
  unless gs.isEmpty do throwError "could not establish closure of {e}"
  let h : Q(W.isClosed [] $w = true) ← instantiateMVars m
  let pr := q(Eq.trans (congrArg SimpLang.freeVars $he) (W.toExpr_isClosed_empty $w $h))
  check pr
  unless ← isDefEq (← inferType pr) (← g.getType) do
    throwError "closure proof does not match the goal"
  closeMainGoal `solve_is_closed pr

elab "solve_is_closed" : tactic => solveIsClosed

end Tactics
end Simuliris.SimuLang
