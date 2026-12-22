module

import Simuliris.StackedBorrows.Lang

namespace Simuliris.StackedBorrows.Test
open BorLang

example : (inferInstance : DecidableEq Result) = resultDecEq := rfl

theorem callPlace (P : Prog) (k : Ectx) (f : Ident) (l : Loc) (tg : Tag) (t : Ty)
    (e' : Expr) (σ σ' : State) (efs : List Expr)
    (h : PrimStep (Λ := borLang) P (fill k (ofCall f (.place l tg t))) σ e' σ' efs) :
    ∃ fn, P[f]? = some fn ∧ e' = fill k (applyFunc fn (.place l tg t)) ∧ σ' = σ ∧ efs = [] :=
  prim_step_call_inv (Λ := borLang) P k f (.place l tg t) e' σ σ' efs h

theorem forkInContext (P : Prog) (σ : State) (k : Ectx) (e : Expr) :
    PrimStep (Λ := borLang) P (fill k (.fork e)) σ (fill k sb(#[☠])) σ [e] :=
  fill_prim_step (Λ := borLang) P k _ _ _ _ _
    (base_prim_step (Λ := borLang) P _ _ _ _ _ (BaseStep.headPure σ _ _ _ (.fork e)))

theorem deniedCopy (P : Prog) (σ : State) (l : Loc) (tg : Tag) (t : Ty)
    (h : memoryRead σ.sst σ.scs l tg (tsize t) = none) :
    PrimStep (Λ := borLang) P (.copy (.place l tg t)) σ
      (.val (List.replicate (tsize t) .poison)) σ [] :=
  base_prim_step (Λ := borLang) P _ _ _ _ _
    (BaseStep.headImpure σ _ _ _ _ _ _ _ _ _ (.failedCopy l tg t) (.copyFail l tg t h))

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
#print axioms deniedCopy

end Simuliris.StackedBorrows.Test
