module

import Simuliris.SimuLang.PureRefl

namespace Simuliris.SimuLang.Test
open SimpLang Iris Iris.BI
variable {GF : BundledGFunctors} [SHeapGS GF] [SHeapInv GF]
local stepindex Nat
local bi (IProp GF)

example (l : Loc) : ¬ pureExprHeadWf (.val sv(#l)) := id
example (o : Order) : ¬ pureExprHeadWf (.load o) := id
example : ¬ pureExprHeadWf .call := id

private theorem globalPair (R : Loc → Loc → IProp GF) [∀ t s, Persistent (R t s)]
    (T : ThreadId → IProp GF) (hf : LocRelFuncLaw R) (hi : LocRelInjLaw R)
    (ho : LocRelOffsetLaw R) (hg : SHeapInvContainsGlobalbij R) (x : Ident) :
    ⊢ genLogRel (Λ := simpLang) (genValRel R) T (.pair (.globalVar x) sl(#()))
      (.pair (.globalVar x) sl(#())) := by
  apply genLogRel_refl R T pureExprHeadWf _ (pure_logRel_structural R T hf hi ho hg)
  simp [GenExprWf, exprSplitHead, pureExprHeadWf, ValWf]

#print axioms pure_logRel_structural
#print axioms globalPair

end Simuliris.SimuLang.Test
