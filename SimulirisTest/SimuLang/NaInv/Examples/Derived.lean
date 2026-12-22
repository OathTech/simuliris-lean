module

import Simuliris.SimuLang.NaInv.Examples.Derived

namespace Simuliris.SimuLang.NaInv.Examples.Test
open SimpLang Iris Iris.BI

variable {GF : BundledGFunctors} [NaGS GF]
local stepindex Nat
local bi (IProp GF)

-- The target frame rule still accepts the thread ID before its postcondition.
example (P R : IProp GF) (e : Expr) (π : ThreadId) (Ψ : Expr → IProp GF)
    (h : ⊢ [{{ P }}] e [{{ Ψ }}]t) :
    ⊢ [{{ P ∗ R }}] e [{{ fun u => iprop(Ψ u ∗ R) }}]t :=
  Derived.target_frame P R e π Ψ h

-- Frame a nonempty resource through a load outside the borrowed collection.
example (t s : Loc) (π : ThreadId) (C : GMap Loc (Loc × NaLocsState))
    (h : C[s]? = none) (R : IProp GF) :
    ⊢ {{{ (t ↔h s ∗ naLocs π C) ∗ R }}}
      (.load .na1 sl(#t)) ⪯[π] (.load .na1 sl(#s))
      {{{ fun u v => iprop(liftPost (Λ := simpLang)
        (fun a b => iprop(val_rel a b ∗ naLocs π C)) u v ∗ R) }}} := by
  exact Derived.sim_frame _ _ _ _ _ R (Derived.sim_load_na_public t s C π h)

example (l : Loc) (π : ThreadId) (v : Val) :
    ⊢ [{{ l ↦s∗ [v, v] ∗ † l …s 2 }}] (.freeN sl(#2) sl(#l)) @ π
      [{{ fun u => iprop(⌜u = sl(#())⌝) }}]s :=
  Derived.source_free [v, v] 2 l π rfl

-- The upstream Abort leaves no declaration in this namespace.
open Lean in
run_meta do
  if (← getEnv).contains `Simuliris.SimuLang.NaInv.Examples.Derived.target_store_sc then
    throwError "unexpected target_store_sc rule for the non-atomic invariant"

#print axioms Derived.sim_bind
#print axioms Derived.target_frame
#print axioms Derived.sim_paco
#print axioms Derived.source_focus
#print axioms Derived.target_focus
#print axioms Derived.source_store_sc
#print axioms Derived.target_free
#print axioms Derived.sim_while_simple
#print axioms Derived.sim_insert_bijN
#print axioms Derived.sim_call
#print axioms Derived.sim_fork
#print axioms Derived.sim_load_na_public
#print axioms Derived.sim_store_sc_public
#print axioms Derived.sim_free_public
#print axioms Derived.sim_exploit_load
#print axioms Derived.sim_exploit_store
#print axioms Derived.sim_exploit_release
end Simuliris.SimuLang.NaInv.Examples.Test
