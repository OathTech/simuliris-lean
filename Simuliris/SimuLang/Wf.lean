/-
Copyright (c) Iris developers and Simuliris developers
Released under the BSD 3-Clause license as described in LICENSE.
Port of simuliris/theories/simulang/wf.v at 669e5f6.
-/
module

public import Simuliris.SimuLang.Lang

/-! Literal locations are disallowed in well-formed values. Clients set the
head condition for expressions and both kinds of contexts. -/

@[expose] public section

namespace Simuliris.SimuLang
open SimpLang

@[rocq_alias simuliris.simulang.wf.val_wf]
def ValWf : Val → Prop
  | .lit (.loc _) => False
  | .lit _ => True
  | .pair v₁ v₂ => ValWf v₁ ∧ ValWf v₂
  | .injL v | .injR v => ValWf v

section ExprWf
variable (exprHeadWf : ExprHead → Prop)

/-- The head predicate itself must impose any desired restriction on values.
The structural logical relation only supplies this predicate at the head. -/
@[rocq_alias simuliris.simulang.wf.gen_expr_wf]
def GenExprWf (e : Expr) : Prop :=
  exprHeadWf (exprSplitHead e).1 ∧
  match e with
  | .val _ | .var _ | .globalVar _ => True
  | .let_ _ e₁ e₂ | .call e₁ e₂ | .binOp _ e₁ e₂ | .while_ e₁ e₂ | .pair e₁ e₂
  | .allocN e₁ e₂ | .freeN e₁ e₂ | .store _ e₁ e₂ =>
    GenExprWf e₁ ∧ GenExprWf e₂
  | .unOp _ e | .fst e | .snd e | .injL e | .injR e | .fork e | .load _ e => GenExprWf e
  | .ite e₀ e₁ e₂ | .match_ e₀ _ e₁ _ e₂ =>
    GenExprWf e₀ ∧ GenExprWf e₁ ∧ GenExprWf e₂

@[rocq_alias simuliris.simulang.wf.gen_ectxi_wf]
def GenEctxiWf (Ki : EctxItem) : Prop :=
  let head := ectxiSplitHead Ki
  exprHeadWf head.1 ∧ ∀ e ∈ head.2, GenExprWf exprHeadWf e

@[rocq_alias simuliris.simulang.wf.gen_ectx_wf]
def GenEctxWf (C : Ectx) : Prop := ∀ Ci ∈ C, GenEctxiWf exprHeadWf Ci

@[rocq_alias simuliris.simulang.wf.gen_ectx_wf_cons]
theorem genEctxWf_cons (C : Ectx) (Ci : EctxItem) :
    GenEctxWf exprHeadWf (Ci :: C) ↔ GenEctxiWf exprHeadWf Ci ∧ GenEctxWf exprHeadWf C :=
  List.forall_mem_cons

@[rocq_alias simuliris.simulang.wf.gen_ectx_wf_app]
theorem genEctxWf_append (C₁ C₂ : Ectx) :
    GenEctxWf exprHeadWf (C₁ ++ C₂) ↔ GenEctxWf exprHeadWf C₁ ∧ GenEctxWf exprHeadWf C₂ :=
  List.forall_mem_append

@[rocq_alias simuliris.simulang.wf.gen_ectx_wf_snoc]
theorem genEctxWf_snoc (C : Ectx) (Ci : EctxItem) :
    GenEctxWf exprHeadWf (C ++ [Ci]) ↔ GenEctxWf exprHeadWf C ∧ GenEctxiWf exprHeadWf Ci := by
  rw [genEctxWf_append]
  simp [GenEctxWf]

@[rocq_alias simuliris.simulang.wf.gen_ctxi_wf]
def GenCtxiWf (Ci : CtxItem) : Prop :=
  let head := ctxiSplitHead Ci
  exprHeadWf head.1 ∧ ∀ e ∈ head.2, GenExprWf exprHeadWf e

@[rocq_alias simuliris.simulang.wf.gen_ctx_wf]
def GenCtxWf (C : Ctx) : Prop := ∀ Ci ∈ C, GenCtxiWf exprHeadWf Ci

@[rocq_alias simuliris.simulang.wf.gen_ctx_wf_cons]
theorem genCtxWf_cons (C : Ctx) (Ci : CtxItem) :
    GenCtxWf exprHeadWf (Ci :: C) ↔ GenCtxiWf exprHeadWf Ci ∧ GenCtxWf exprHeadWf C :=
  List.forall_mem_cons

@[rocq_alias simuliris.simulang.wf.gen_ctx_wf_app]
theorem genCtxWf_append (C₁ C₂ : Ctx) :
    GenCtxWf exprHeadWf (C₁ ++ C₂) ↔ GenCtxWf exprHeadWf C₁ ∧ GenCtxWf exprHeadWf C₂ :=
  List.forall_mem_append

@[rocq_alias simuliris.simulang.wf.gen_ctx_wf_snoc]
theorem genCtxWf_snoc (C : Ctx) (Ci : CtxItem) :
    GenCtxWf exprHeadWf (C ++ [Ci]) ↔ GenCtxWf exprHeadWf C ∧ GenCtxiWf exprHeadWf Ci := by
  rw [genCtxWf_append]
  simp [GenCtxWf]

@[rocq_alias simuliris.simulang.wf.expr_gen_egen_ctx_wf_fill]
theorem expr_genEctxWf_fill (e : Expr) (Ks : Ectx) :
    GenExprWf exprHeadWf (fill Ks e) ↔ GenExprWf exprHeadWf e ∧ GenEctxWf exprHeadWf Ks := by
  induction Ks generalizing e with
  | nil => simp [fill, GenEctxWf]
  | cons K Ks ih =>
    change GenExprWf exprHeadWf (fill Ks (fillItem K e)) ↔ _
    rw [ih, genEctxWf_cons]
    cases K <;> simp [GenEctxiWf, ectxiSplitHead, fillItem, GenExprWf, exprSplitHead] <;> grind only

@[rocq_alias simuliris.simulang.wf.expr_gen_ctx_wf_fill]
theorem expr_genCtxWf_fill (e : Expr) (Cs : Ctx) :
    GenExprWf exprHeadWf (fillCtx Cs e) ↔ GenExprWf exprHeadWf e ∧ GenCtxWf exprHeadWf Cs := by
  induction Cs generalizing e with
  | nil => simp [fillCtx, GenCtxWf]
  | cons C Cs ih =>
    change GenExprWf exprHeadWf (fillCtx Cs (fillCtxItem C e)) ↔ _
    rw [ih, genCtxWf_cons]
    cases C <;> simp [GenCtxiWf, ctxiSplitHead, fillCtxItem, GenExprWf, exprSplitHead] <;> grind only

end ExprWf
end Simuliris.SimuLang
