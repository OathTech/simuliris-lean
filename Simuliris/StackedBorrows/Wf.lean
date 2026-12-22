/-
Copyright (c) Iris developers and Simuliris developers
Released under the BSD 3-Clause license as described in LICENSE.
Port of simuliris/theories/stacked_borrows/wf.v at 669e5f6.
-/
module

public import Simuliris.StackedBorrows.Lang

/-! Well-formed values, expressions and contexts. -/

@[expose] public section

namespace Simuliris.StackedBorrows

@[rocq_alias simuliris.stacked_borrows.wf.scalar_wf]
def ScalarWf : Scalar → Prop
  | .poison | .int _ | .fnPtr _ => True
  | .ptr .. | .callId _ => False

@[rocq_alias simuliris.stacked_borrows.wf.value_wf]
def ValueWf (v : Value) : Prop := ∀ sc ∈ v, ScalarWf sc

section ExprWf
variable (exprHeadWf : ExprHead → Prop)

/-- The head predicate imposes the desired restrictions on values, places
and administrative call expressions. -/
@[rocq_alias simuliris.stacked_borrows.wf.gen_expr_wf]
def GenExprWf (e : Expr) : Prop :=
  exprHeadWf (exprSplitHead e).1 ∧
  match e with
  | .val _ | .var _ => True
  | .let_ _ a b | .call a b | .binOp _ a b | .proj a b | .conc a b | .write a b
  | .retag a b _ _ _ | .while_ a b => GenExprWf a ∧ GenExprWf b
  | .copy a | .free a | .deref a _ | .ref a | .fork a | .endCall a => GenExprWf a
  | .alloc _ | .initCall | .place .. => True
  | .case_ a es => GenExprWf a ∧ ∀ p ∈ es.map GenExprWf, p

@[rocq_alias simuliris.stacked_borrows.wf.gen_ectxi_wf]
def GenEctxiWf (Ki : EctxItem) : Prop :=
  let head := ectxiSplitHead Ki
  exprHeadWf head.1 ∧ ∀ e ∈ head.2, GenExprWf exprHeadWf e

@[rocq_alias simuliris.stacked_borrows.wf.gen_ectx_wf]
def GenEctxWf (C : Ectx) : Prop := ∀ Ci ∈ C, GenEctxiWf exprHeadWf Ci

@[rocq_alias simuliris.stacked_borrows.wf.gen_ectx_wf_cons]
theorem genEctxWf_cons (C : Ectx) (Ci : EctxItem) :
    GenEctxWf exprHeadWf (Ci :: C) ↔ GenEctxiWf exprHeadWf Ci ∧ GenEctxWf exprHeadWf C :=
  List.forall_mem_cons

@[rocq_alias simuliris.stacked_borrows.wf.gen_ectx_wf_app]
theorem genEctxWf_append (C₁ C₂ : Ectx) :
    GenEctxWf exprHeadWf (C₁ ++ C₂) ↔ GenEctxWf exprHeadWf C₁ ∧ GenEctxWf exprHeadWf C₂ :=
  List.forall_mem_append

@[rocq_alias simuliris.stacked_borrows.wf.gen_ectx_wf_snoc]
theorem genEctxWf_snoc (C : Ectx) (Ci : EctxItem) :
    GenEctxWf exprHeadWf (C ++ [Ci]) ↔ GenEctxWf exprHeadWf C ∧ GenEctxiWf exprHeadWf Ci := by
  rw [genEctxWf_append]
  simp [GenEctxWf]

@[rocq_alias simuliris.stacked_borrows.wf.gen_ctxi_wf]
def GenCtxiWf (Ci : CtxItem) : Prop :=
  let head := ctxiSplitHead Ci
  exprHeadWf head.1 ∧ ∀ e ∈ head.2, GenExprWf exprHeadWf e

@[rocq_alias simuliris.stacked_borrows.wf.gen_ctx_wf]
def GenCtxWf (C : Ctx) : Prop := ∀ Ci ∈ C, GenCtxiWf exprHeadWf Ci

@[rocq_alias simuliris.stacked_borrows.wf.gen_ctx_wf_cons]
theorem genCtxWf_cons (C : Ctx) (Ci : CtxItem) :
    GenCtxWf exprHeadWf (Ci :: C) ↔ GenCtxiWf exprHeadWf Ci ∧ GenCtxWf exprHeadWf C :=
  List.forall_mem_cons

@[rocq_alias simuliris.stacked_borrows.wf.gen_ctx_wf_app]
theorem genCtxWf_append (C₁ C₂ : Ctx) :
    GenCtxWf exprHeadWf (C₁ ++ C₂) ↔ GenCtxWf exprHeadWf C₁ ∧ GenCtxWf exprHeadWf C₂ :=
  List.forall_mem_append

@[rocq_alias simuliris.stacked_borrows.wf.gen_ctx_wf_snoc]
theorem genCtxWf_snoc (C : Ctx) (Ci : CtxItem) :
    GenCtxWf exprHeadWf (C ++ [Ci]) ↔ GenCtxWf exprHeadWf C ∧ GenCtxiWf exprHeadWf Ci := by
  rw [genCtxWf_append]
  simp [GenCtxWf]

@[rocq_alias simuliris.stacked_borrows.wf.expr_gen_egen_ctx_wf_fill]
theorem expr_genEctxWf_fill (e : Expr) (Ks : Ectx) :
    GenExprWf exprHeadWf (fill Ks e) ↔ GenExprWf exprHeadWf e ∧ GenEctxWf exprHeadWf Ks := by
  induction Ks generalizing e with
  | nil => simp [fill, GenEctxWf]
  | cons K Ks ih =>
    change GenExprWf exprHeadWf (fill Ks (fillItem K e)) ↔ _
    rw [ih, genEctxWf_cons]
    cases K <;> simp [GenEctxiWf, ectxiSplitHead, fillItem, GenExprWf, exprSplitHead] <;> grind only

@[rocq_alias simuliris.stacked_borrows.wf.expr_gen_ctx_wf_fill]
theorem expr_genCtxWf_fill (e : Expr) (Cs : Ctx) :
    GenExprWf exprHeadWf (fillCtx Cs e) ↔ GenExprWf exprHeadWf e ∧ GenCtxWf exprHeadWf Cs := by
  induction Cs generalizing e with
  | nil => simp [fillCtx, GenCtxWf]
  | cons C Cs ih =>
    change GenExprWf exprHeadWf (fillCtx Cs (fillCtxItem C e)) ↔ _
    rw [ih, genCtxWf_cons]
    cases C <;> simp only [GenCtxiWf, ctxiSplitHead, fillCtxItem, GenExprWf, exprSplitHead,
      List.forall_mem_map, List.forall_mem_append, List.forall_mem_cons, List.not_mem_nil,
      false_implies, implies_true] <;> grind only

end ExprWf
end Simuliris.StackedBorrows
