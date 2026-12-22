module

import Simuliris.StackedBorrows.Refl

namespace Simuliris.StackedBorrows.Test
open BorLang Iris Iris.BI
local stepindex Nat
local bi (IProp GF)
variable {GF : BundledGFunctors} [SBorGS GF]

/-- There is no assumption that either address is allocated or that equality is deterministic. -/
theorem comparePointers (l k : Loc) (π : ThreadId) :
    ⊢ sim (Λ := borLang) rrel π
      (.binOp .eq (.val [.ptr l .untagged]) (.val [.ptr k .untagged]))
      (.binOp .eq (.val [.ptr l .untagged]) (.val [.ptr k .untagged])) := by
  iapply logRel_closed_1 _ _ π ?_
  · simp [freeVars]
  iapply logRel_binop
  all_goals
    have hr (p : Loc) : valueRel [.ptr p .untagged] [.ptr p .untagged] ⊢
        logRel (.val [.ptr p .untagged]) (.val [.ptr p .untagged]) :=
      logRel_result (.val [.ptr p .untagged]) (.val [.ptr p .untagged])
    iapply hr
    iapply valueRel_ptr
    itrivial

theorem liftMiddleArm (scrutinee a b t s : Expr)
    (hw : CtxWf [.caseR scrutinee [a] [b]]) :
    ⊢ logRel t s -∗ logRel (.case_ scrutinee [a, t, b]) (.case_ scrutinee [a, s, b]) :=
  logRel_ctx [.caseR scrutinee [a] [b]] t s hw

#print axioms logRel_func
#print axioms scalarWf_sound
#print axioms valueWf_sound
#print axioms logRel_call
#print axioms logRel_let
#print axioms sim_eq_op
#print axioms logRel_binop
#print axioms logRel_proj
#print axioms logRel_retag
#print axioms logRel_case
#print axioms logRel_while
#print axioms logRel_fork
#print axioms sb_logRelStructural
#print axioms logRel_refl
#print axioms logRel_ctx
#print axioms logRel_ectx
#print axioms logRel_closed_1
#print axioms comparePointers
#print axioms liftMiddleArm

end Simuliris.StackedBorrows.Test
