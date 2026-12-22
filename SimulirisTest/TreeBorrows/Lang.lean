module

import Simuliris.TreeBorrows.Lang

namespace Simuliris.TreeBorrows.Test
open BorLang

example : (inferInstance : DecidableEq EncExprLeaf) = instDecidableEqEncExprLeaf := rfl
example : (inferInstance : DecidableEq Result) = resultDecEq := rfl

theorem callPlace (P : Prog) (k : Ectx) (f : Ident) (l : Loc) (tg : Tag) (t : Nat)
    (e' : Expr) (σ σ' : State) (efs : List Expr)
    (h : PrimStep (Λ := borLang) P (fill k (ofCall f (.place l tg t))) σ e' σ' efs) :
    ∃ fn, P[f]? = some fn ∧ e' = fill k (applyFunc fn (.place l tg t)) ∧ σ' = σ ∧ efs = [] :=
  prim_step_call_inv (Λ := borLang) P k f (.place l tg t) e' σ σ' efs h

theorem forkInContext (P : Prog) (σ : State) (k : Ectx) (e : Expr) :
    PrimStep (Λ := borLang) P (fill k (.fork e)) σ (fill k tb(#[☠])) σ [e] :=
  fill_prim_step (Λ := borLang) P k _ _ _ _ _
    (base_prim_step (Λ := borLang) P _ _ _ _ _ (BaseStep.headPure σ _ _ _ (.fork e)))

theorem emptyCopy (P : Prog) (σ : State) (blk : Block) (z : Int) (tg : Tag) :
    PrimStep (Λ := borLang) P (.copy (.place (blk, z) tg 0)) σ (.val []) σ [] :=
  base_prim_step (Λ := borLang) P _ _ _ _ _
    (BaseStep.headImpure σ _ _ _ _ _ _ _ _ _
      (.copy blk z tg 0 [] rfl) (.zeroCopy blk (z, 0) tg [] rfl))

theorem readOne (P : Prog) (σ : State) (blk : Block) (z : Int) (tg : Tag)
    (v : Value) (trs : Trees) (hr : readMem (blk, z) 1 σ.shp = some v)
    (ht : TreesContain tg σ.strs blk)
    (ha : applyWithinTrees (memoryAccess .read σ.scs tg (z, 1)) blk σ.strs = some trs) :
    PrimStep (Λ := borLang) P (.copy (.place (blk, z) tg 1)) σ
      (.val v) { σ with strs := trs } [] :=
  base_prim_step (Λ := borLang) P _ _ _ _ _
    (BaseStep.headImpure σ _ _ _ _ _ _ _ _ _
      (.copy blk z tg 1 v hr) (.copy trs blk (z, 1) tg v ht ha (Nat.succ_ne_zero 0)))

example (a b : Expr) (pk : PointerKind) (im : InteriorMut) (n : Nat) (rk : RetagKind) :
    exprOfTree (exprToTree (.retag a b pk im n rk)) = .retag a b pk im n rk :=
  exprOfTree_toTree _

example (v : Result) : toVal (Λ := borLang) (ofResult v) = some v := by
  cases v <;> rfl

example (e : Expr) : exprOfTree (exprToTree (.case_ e [e, .fork e])) = .case_ e [e, .fork e] :=
  exprOfTree_toTree _

#print axioms isClosed_subst
#print axioms ofResult_inj
#print axioms expr_beq_correct
#print axioms exprCountable
#print axioms resultDecEq
#print axioms resultCountable
#print axioms list_expr_result_eq_inv
#print axioms base_ctx_step_result
#print axioms head_ectx_step_no_result
#print axioms fill_eq
#print axioms borLangMixin
#print axioms callPlace
#print axioms forkInContext
#print axioms emptyCopy
#print axioms readOne

end Simuliris.TreeBorrows.Test
