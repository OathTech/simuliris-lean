module

import Simuliris.TreeBorrows.Refl

namespace Simuliris.TreeBorrows.Test
open BorLang Iris Iris.BI
local stepindex Nat
local bi (IProp GF)
variable {GF : BundledGFunctors} [SBorGS GF]

/-- Compare two public pointers without assumptions on allocation or determinism. -/
theorem comparePointers (l k : Loc) (t : Tag) (π : ThreadId) :
    ⊢ t $$ᵏ .pub -∗ sim (Λ := borLang) rrel π
      (.binOp .eq (.val [.ptr l t]) (.val [.ptr k t]))
      (.binOp .eq (.val [.ptr l t]) (.val [.ptr k t])) := by
  iintro #Ht
  iapply logRel_closed_1 _ _ π ?_
  · simp [freeVars]
  iapply logRel_binop
  all_goals
    have hr (p : Loc) : valueRel [.ptr p t] [.ptr p t] ⊢
        logRel (.val [.ptr p t]) (.val [.ptr p t]) :=
      logRel_result (.val [.ptr p t]) (.val [.ptr p t])
    iapply hr
    iapply valueRel_ptr
    iexact Ht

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

end Simuliris.TreeBorrows.Test
