module

import Simuliris.SimuLang.Hoare

namespace Simuliris.SimuLang.Test
open SimpLang Iris Iris.BI
variable {GF : BundledGFunctors} [SHeapGS GF] [SHeapInv GF]
local stepindex Nat
local bi (IProp GF)

-- The base case of simple_inv/examples/derived.v, parametrized by the invariant.
private theorem tripleBase (P : IProp GF) (t s : Expr) (π : ThreadId)
    (Φ : Expr → Expr → IProp GF) (h : ⊢ P -∗ Φ t s) :
    ⊢ {{{ P }}} t ⪯[π] s {{{ Φ }}} := by
  unfold hoareSim
  imodintro
  iintro HP
  iapply simExpr_base
  iapply h $$ HP

private theorem targetBase (P Q : IProp GF) (t : Expr) :
    ⊢ [{{ P ∗ Q }}] t [{{ fun _ => P ∗ Q }}]t := by
  unfold hoareTgt
  imodintro
  iintro H
  iapply targetRed_base
  imodintro
  iexact H

private theorem sourceBase (P Q : IProp GF) (s : Expr) (π : ThreadId) :
    ⊢ [{{ P ∗ Q }}] s @ π [{{ fun _ => P ∗ Q }}]s := by
  unfold hoareSrc
  imodintro
  iintro H
  iapply sourceRed_base
  imodintro
  iexact H

#print axioms tripleBase
#print axioms targetBase
#print axioms sourceBase

end Simuliris.SimuLang.Test
