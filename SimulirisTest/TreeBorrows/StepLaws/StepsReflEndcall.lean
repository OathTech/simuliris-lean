module

import Simuliris.TreeBorrows.StepLaws.StepsReflEndcall
import Simuliris.TreeBorrows.StepLaws.StepsRefl

namespace Simuliris.TreeBorrows.Test
open BorLang Iris Iris.BI
local stepindex Nat
local bi (IProp GF)
variable {GF : BundledGFunctors} [SBorGS GF]

local notation "simE" => simExpr (Λ := borLang)
local notation "simV" => sim (Λ := borLang)

-- Bind the call ID returned by InitCall to EndCall, once for each form of ownership.

theorem endOwnCall (π : ThreadId) (Φ : Expr → Expr → IProp GF) :
    ⊢ simE Φ π (.val [.poison]) (.val [.poison]) -∗
      simE Φ π (.endCall .initCall) (.endCall .initCall) := by
  have h := simExpr_bind (Λ := borLang) [.endCall] [.endCall] .initCall .initCall Φ π
  change simE (fun t s => simE Φ π (.endCall t) (.endCall s)) π .initCall .initCall ⊢
    simE Φ π (.endCall .initCall) (.endCall .initCall) at h
  iintro Hret
  iapply h
  iapply sim_init_call
  iintro %c Hc
  iapply simExpr_base (Λ := borLang)
  iapply sim_endcall_own $$ Hc Hret

theorem endPublicCall (π : ThreadId) (Φ : Expr → Expr → IProp GF) :
    ⊢ simE Φ π (.val [.poison]) (.val [.poison]) -∗
      simE Φ π (.endCall .initCall) (.endCall .initCall) := by
  have h := simExpr_bind (Λ := borLang) [.endCall] [.endCall] .initCall .initCall Φ π
  change simE (fun t s => simE Φ π (.endCall t) (.endCall s)) π .initCall .initCall ⊢
    simE Φ π (.endCall .initCall) (.endCall .initCall) at h
  iintro Hret
  iapply h
  iapply sim_init_call
  iintro %c Hc
  iapply simExpr_base (Λ := borLang)
  iapply sim_cid_make_public $$ Hc
  iintro Hrel
  iapply sim_endcall $$ Hrel Hret

#print axioms sim_endcall_own
#print axioms sim_endcall
#print axioms endOwnCall
#print axioms endPublicCall

end Simuliris.TreeBorrows.Test
