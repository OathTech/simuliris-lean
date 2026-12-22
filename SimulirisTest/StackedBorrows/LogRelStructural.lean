module

import Simuliris.StackedBorrows.LogRelStructural

namespace Simuliris.StackedBorrows.Test
open BorLang Iris Iris.BI
local stepindex Nat
local bi (IProp GF)
variable {GF : BundledGFunctors} [SBorGS GF]

local notation "simE" => simExpr (Λ := borLang)

theorem middleArm (P : ExprHead → Prop) (scrutinee a b t s : Expr)
    (hs : LogRelStructural (GF := GF) P)
    (hw : GenCtxWf P [.caseR scrutinee [a] [b]]) :
    ⊢ logRel t s -∗ logRel (.case_ scrutinee [a, t, b]) (.case_ scrutinee [a, s, b]) :=
  LogRelStructural.logRel_ctx P [.caseR scrutinee [a] [b]] t s hs hw

#print axioms LogRelStructural.logRel_refl
#print axioms LogRelStructural.logRel_ectx
#print axioms LogRelStructural.logRel_ctx
#print axioms LogRelStructural.sim_refl
#print axioms middleArm

end Simuliris.StackedBorrows.Test
