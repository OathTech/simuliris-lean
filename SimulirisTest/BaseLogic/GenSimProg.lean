module

import Simuliris.BaseLogic.GenSimProg
import Simuliris.SimuLang.Lang

namespace Simuliris.Test
open Iris Iris.BI SimuLang.SimpLang
local stepindex Nat

-- gen_progR is local in the source but occurs in the public signature.
example : Simuliris.GenProgR Ident Func = Agree (GMap Ident (DiscreteO Func)) := by
  fail_if_success have := GenProgR Ident Func
  rfl

example : @hasFun = @hasFunDef := by
  fail_if_success rfl
  funext F _ _ _ _ _ name C GF hG
  exact @hasFun_eq F _ _ _ _ _ name C GF hG

section
variable {GF : BundledGFunctors}
local bi (IProp GF)

-- The unnamed membership selects the target even if the tables have the same type.
example [gs : GenSimProgGS Nat Bool Bool GF] :
    (inferInstance : GenProgGpreS GF Nat Bool) = gs.genProgInGTarget.genProgPreNameG := rfl
example [gs : GenSimProgGS Nat Bool Bool GF] :
    (inferInstance : GenProgGSNamed Nat Bool GF gs.genProgNameSource) = gs.genProgInGSource := rfl

example [gs : GenSimProgGS Ident Nat Bool GF] :
    (inferInstance : GenProgGpreS GF Ident Nat) = gs.genProgInGTarget.genProgPreNameG := rfl
example [gs : GenSimProgGS Ident Nat Bool GF] :
    (inferInstance : GenProgGpreS GF Ident Bool) = gs.genProgInGSource.genProgPreNameG := rfl

example (name : GName) [gs : GenProgGSNamed Ident Func GF name] (p : GMap Ident Func) :
    ⊢ hasProg (hG := gs) p -∗ hasProg (hG := gs) p -∗ ⌜p = p⌝ :=
  @hasProg_agree Ident Func name GF _ _ _ _ _ gs p p

-- Lookups from primitive_laws.v:560,573 use different names at the same type.
private theorem twoLookups (gs : GenSimProgGS Ident Func Func GF)
    (Pₜ Pₛ : GMap Ident Func) (f : Ident) (Kₜ Kₛ : Func) :
    ⊢ hasProg (hG := gs.genProgInGTarget) Pₜ -∗ hasProg (hG := gs.genProgInGSource) Pₛ -∗
      hasFun (hG := gs.genProgInGTarget) f Kₜ -∗ hasFun (hG := gs.genProgInGSource) f Kₛ -∗
      ⌜Pₜ[f]? = some Kₜ ∧ Pₛ[f]? = some Kₛ⌝ := by
  iintro Ht Hs Hft Hfs
  ihave %ht := hasProg_hasFun_agree (hG := gs.genProgInGTarget) Pₜ f Kₜ $$ Ht Hft
  ihave %hs := hasProg_hasFun_agree (hG := gs.genProgInGSource) Pₛ f Kₛ $$ Hs Hfs
  ipureintro
  exact ⟨ht, hs⟩

example [GenProgGpreS GF Ident Nat] [GenProgGpreS GF Ident Bool]
    (Pₜ : GMap Ident Nat) (Pₛ : GMap Ident Bool) :
    ⊢ |==> ∃ gs : GenSimProgGS Ident Nat Bool GF,
      hasProg (hG := gs.genProgInGTarget) Pₜ ∗ hasProg (hG := gs.genProgInGSource) Pₛ :=
  genSimProg_init Pₜ Pₛ

end

section
private abbrev progGF := GFunctors.bundle (genProgSig Ident Func)
local bi (IProp progGF)

-- A single signature suffices to allocate both tables and distribute their tokens.
private theorem allFuns (Pₜ Pₛ : GMap Ident Func) :
    ⊢ |==> ∃ gs : GenSimProgGS Ident Func Func progGF,
      ([∗map] f ↦ K ∈ Pₜ, hasFun (hG := gs.genProgInGTarget) f K) ∗
      ([∗map] f ↦ K ∈ Pₛ, hasFun (hG := gs.genProgInGSource) f K) := by
  imod genSimProg_init Pₜ Pₛ with ⟨%gs, Ht, Hs⟩
  iexists gs
  imodintro
  isplitl [Ht]
  · iapply hasProg_all_funs (hG := gs.genProgInGTarget) Pₜ $$ Ht
  · iapply hasProg_all_funs (hG := gs.genProgInGSource) Pₛ $$ Hs

end

#print axioms hasProg_agree
#print axioms hasFun_agree
#print axioms hasProg_hasFun_agree
#print axioms hasProg_all_funs
#print axioms genProg_init_names
#print axioms genSimProg_init
#print axioms twoLookups
#print axioms allFuns

end Simuliris.Test
