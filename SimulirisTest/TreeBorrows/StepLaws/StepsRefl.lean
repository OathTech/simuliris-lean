module

import Simuliris.TreeBorrows.StepLaws.StepsRefl

namespace Simuliris.TreeBorrows.Test
open BorLang Iris Iris.BI
local stepindex Nat
local bi (IProp GF)
variable {GF : BundledGFunctors} [SBorGS GF]

local notation "simE" => simExpr (Λ := borLang)
local notation "simV" => sim (Λ := borLang)

-- The simulation parts of refl.v:117–125,439–444.
theorem publicInitCall (π : ThreadId) : ⊢ simV rrel π .initCall .initCall := by
  change ⊢ simE (liftPost (Λ := borLang) rrel) π .initCall .initCall
  iapply sim_init_call
  iintro %c Hc
  iapply sim_cid_make_public $$ Hc
  iintro Hsc
  iapply simExpr_base (Λ := borLang)
  unfold liftPost
  iexists Result.val [.callId c], Result.val [.callId c]
  isplit
  · exact pure_intro rfl
  isplit
  · exact pure_intro rfl
  rw [(rrel_valueRel ..).to_eq, (valueRel_singleton ..).to_eq]
  iexact Hsc

theorem publicAllocation (n : Nat) (π : ThreadId) : ⊢ simV rrel π (.alloc n) (.alloc n) := by
  change ⊢ simE (liftPost (Λ := borLang) rrel) π (.alloc n) (.alloc n)
  iapply sim_alloc_public
  iintro %t %l - Hr
  iapply simExpr_base (Λ := borLang)
  unfold liftPost
  iexists Result.place l t n, Result.place l t n
  iframe Hr
  isplit <;> exact pure_intro rfl

#print axioms sim_alloc_public
#print axioms borInterp_init_call
#print axioms sim_init_call
#print axioms sim_cid_make_public
#print axioms sim_call
#print axioms sim_while_while
#print axioms sim_fork
#print axioms publicInitCall
#print axioms publicAllocation

end Simuliris.TreeBorrows.Test
