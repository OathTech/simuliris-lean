module

import Simuliris.SimuLang.SimpleInv.Examples.Derived

namespace Simuliris.SimuLang.SimpleInv.Examples.Test
open SimpLang Iris Iris.BI
variable {GF : BundledGFunctors} [SimpleGS GF]
local stepindex Nat
local bi (IProp GF)

-- The target frame rule still accepts the thread ID before its postcondition.
example (P R : IProp GF) (e : Expr) (π : ThreadId) (Ψ : Expr → IProp GF)
    (h : ⊢ [{{ P }}] e [{{ Ψ }}]t) :
    ⊢ [{{ P ∗ R }}] e [{{ fun u => iprop(Ψ u ∗ R) }}]t :=
  Derived.target_frame P R e π Ψ h

-- The order parameter is still present even though this triple fixes SC.
example (l : Loc) (v w : Val) (π : ThreadId) :
    ⊢ [{{ l ↦t w }}] (.store .sc sl(#l) (.val v))
      [{{ fun u => iprop(⌜u = sl(#())⌝ ∗ l ↦t v) }}]t :=
  Derived.target_store l v w iprop(True) .na1 π (.inr rfl)

example (t s : Loc) (o : Order) (π : ThreadId) (R : IProp GF) :
    ⊢ {{{ t ↔h s ∗ R }}} (.load o sl(#t)) ⪯[π] (.load o sl(#s))
      {{{ liftPost (Λ := simpLang) (fun u v => iprop(val_rel u v ∗ R)) }}} :=
  Derived.sim_frame _ _ _ π val_rel R (Derived.sim_load_public t s o π)

#print axioms Derived.safe_div_int_nonzero
#print axioms Derived.sim_bind'
#print axioms Derived.sim_bind
#print axioms Derived.target_frame
#print axioms Derived.sim_frame'
#print axioms Derived.sim_frame
#print axioms Derived.sim_paco
#print axioms Derived.source_load
#print axioms Derived.target_store
#print axioms Derived.sim_while_simple
#print axioms Derived.sim_fork
#print axioms Derived.sim_insert_bijN
#print axioms Derived.sim_free_public
end Simuliris.SimuLang.SimpleInv.Examples.Test
