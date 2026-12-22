module

import Simuliris.StackedBorrows.StepsOpt
import Simuliris.StackedBorrows.StepsRefl

namespace Simuliris.StackedBorrows.Test
open BorLang Iris Iris.BI
local stepindex Nat
local bi (IProp GF)
variable {GF : BundledGFunctors} [SBorGS GF]

local notation "simE" => simExpr (Λ := borLang)

-- Exercise the deferred-read handoff in examples/opt1.v:172–183.
theorem deferredPair (l : Loc) (t : PtrId) (tk : TagKind) (T : Ty) (vₜ vₛ : Value)
    (π : ThreadId) (hlt : vₜ.length = tsize T) (hls : vₛ.length = tsize T) :
    ⊢ t $$ᵏ tk -∗ l ↦t∗[tk]{t} vₜ -∗ l ↦s∗[tk]{t} vₛ -∗ valueRel vₜ vₛ -∗
      sim (Λ := borLang) rrel π (.copy (.place l (.tagged t) T)) (.copy (.place l (.tagged t) T)) := by
  iintro Htag Ht Hs Hv
  dsimp only [sim, simStutter, simDef]
  iapply targetRed_simExpr (Λ := borLang)
  iapply target_copy_deferred vₜ _ _ _ tk _ hlt $$ Htag Ht
  iintro %vt Hdef - Htag
  iapply targetRed_base (Λ := borLang)
  imodintro
  iapply sourceRed_simExpr (Λ := borLang)
  iapply source_copy_resolve_deferred vₛ vₜ vt _ _ _ _ tk _ hls $$ Htag Hs Hdef Hv
  iintro %vs Hv' - -
  iapply sourceRed_base (Λ := borLang)
  imodintro
  ihave H := sim_value_result vt vs rrel π $$ [Hv']
  · rw [(rrel_valueRel ..).to_eq]
    iexact Hv'
  dsimp only [sim, simStutter, simDef]
  iexact H

#print axioms borInterp_retag_default
#print axioms sim_retag_default
#print axioms seqLocSet_elem
#print axioms borInterp_retag_fnentry
#print axioms sim_retag_fnentry
#print axioms sim_protected_unprotectN
#print axioms sim_protected_unprotect
#print axioms sim_remove_empty_calls
#print axioms locControlled_write_unprotected
#print axioms sim_write_unique_unprotected
#print axioms target_write_local
#print axioms source_write_local
#print axioms target_write_protected
#print axioms source_write_protected
#print axioms target_copy_local
#print axioms source_copy_local
#print axioms target_copy_protected
#print axioms source_copy_protected
#print axioms source_copy_any
#print axioms target_copy_deferred
#print axioms source_copy_resolve_deferred
#print axioms sim_alloc_local
#print axioms borInterp_free_local
#print axioms sim_free_local
#print axioms targetRed_call
#print axioms sourceRed_call
#print axioms deferredPair

end Simuliris.StackedBorrows.Test
