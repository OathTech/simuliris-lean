module

import Simuliris.StackedBorrows.StepsRefl

namespace Simuliris.StackedBorrows.Test
open BorLang Iris Iris.BI
local stepindex Nat
local bi (IProp GF)
variable {GF : BundledGFunctors} [SBorGS GF]

local notation "simE" => simExpr (Λ := borLang)

-- Bind the two calls, using the public path from refl.v:121–135.
theorem callThroughPublic (π : ThreadId) (Φ : Expr → Expr → IProp GF) :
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
  iintro Hsc
  iapply sim_endcall $$ Hsc Hret

-- The fresh token suffices on the owned path.
theorem callThroughOwnership (π : ThreadId) (Φ : Expr → Expr → IProp GF) :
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

-- Compose allocation with a public copy (refl.v:331,444).
theorem copyNewPlace (T : Ty) (π : ThreadId) :
    ⊢ sim (Λ := borLang) rrel π (.copy (.alloc T)) (.copy (.alloc T)) := by
  let Φ := liftPost (Λ := borLang) (rrel (GF := GF))
  have h := simExpr_bind (Λ := borLang) [.copy] [.copy] (.alloc T) (.alloc T) Φ π
  change simE (fun t s => simE Φ π (.copy t) (.copy s)) π (.alloc T) (.alloc T) ⊢
    simE Φ π (.copy (.alloc T)) (.copy (.alloc T)) at h
  change ⊢ simE Φ π (.copy (.alloc T)) (.copy (.alloc T))
  iapply h
  iapply sim_alloc_public
  iintro %t %l - Hr
  iapply simExpr_base (Λ := borLang)
  simp only [← ofResult_place]
  iapply sim_copy_public $$ Hr
  iintro %vt %vs Hv
  ihave H := sim_value_result vt vs rrel π $$ [Hv]
  · rw [(rrel_valueRel ..).to_eq]
    iexact Hv
  dsimp only [sim, simStutter, simDef, Φ, ofResult_val]
  iexact H

#print axioms sim_result
#print axioms sim_alloc_public
#print axioms sim_free_public
#print axioms sim_copy_public_controlled_update
#print axioms sim_copy_public
#print axioms sim_write_public
#print axioms borInterp_retag_public
#print axioms sim_retag_public
#print axioms borInterp_init_call
#print axioms sim_init_call
#print axioms sim_cid_make_public
#print axioms borInterp_end_call_own
#print axioms sim_endcall_own
#print axioms borInterp_end_call
#print axioms sim_endcall
#print axioms sim_call
#print axioms sim_while_while
#print axioms sim_fork
#print axioms callThroughPublic
#print axioms callThroughOwnership
#print axioms copyNewPlace

end Simuliris.StackedBorrows.Test
