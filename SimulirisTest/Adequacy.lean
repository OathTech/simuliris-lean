module

public import Simuliris.Simulation.Adequacy
public import Simuliris.SimuLang.Behavior

namespace Simuliris.SimuLang.Test
open SimpLang Iris Iris.BI
variable {GF : BundledGFunctors}
local bi (IProp GF)

-- The application boundary of gen_adequacy.v:36–48. The resource setup
-- is still a premise. It can choose different parameters for each gs.
public theorem withGlobals (pₜ pₛ : Simuliris.Prog simpLang)
    (hinit : isat (M := IResUR GF) iprop(∀ (gs : GMap Ident Val),
      ⌜GMap.Forall (fun _ v => ValWf v) gs⌝ -∗
      |==> ∃ (simG : SimulirisGS (IProp GF) simpLang),
        simG.stateInterp pₜ (stateInit gs) pₛ (stateInit gs)
          [Simuliris.ofCall (Λ := simpLang) (Ident.ofString "main") sv(#())] ∗
        progsAre pₜ pₛ ∗ simG.extRel 0 sv(#()) sv(#()) ∗
        (∀ vₜ vₛ, simG.extRel 0 vₜ vₛ -∗ ⌜ObsVal vₜ vₛ⌝) ∗ progRel pₜ pₛ)) :
    SimuLang.ProgRef pₜ pₛ := by
  apply slsls_adequacy (PROP := IProp GF) (Λ := simpLang) (sat := isat)
    InitState (Ident.ofString "main") sv(#()) ObsVal
  refine sat_mono _ _ ?_ hinit
  iintro Hinit %σₜ %σₛ %hi
  obtain ⟨gs, hwf, rfl, rfl⟩ := hi
  imod Hinit $$ %gs %hwf with ⟨%simG, Hstate, Hprogs, Hunit, Hobs, Hloc⟩
  imodintro
  iexists simG
  iframe Hloc Hstate Hprogs Hunit
  iintro %vₛ %vₜ Hext
  iapply Hobs $$ Hext

#print axioms msim_length
#print axioms msim_add_val
#print axioms msim_proj_val
#print axioms msim_step
#print axioms msim_not_stuck
#print axioms msim_simPool
#print axioms msim_steps
#print axioms msim_safety
#print axioms msim_fair_divergence
#print axioms msim_finish_source
#print axioms msim_return
#print axioms slsls_adequacy
#print axioms withGlobals

end Simuliris.SimuLang.Test
