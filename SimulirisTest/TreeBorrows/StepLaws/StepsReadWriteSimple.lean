module

import Simuliris.TreeBorrows.EarlyProofmode
import Simuliris.TreeBorrows.StepLaws.StepsReadWriteSimple

namespace Simuliris.TreeBorrows.Test
open BorLang Iris Iris.BI
local stepindex Nat
local bi (IProp GF)
variable {GF : BundledGFunctors} [SBorGS GF]

local notation "simE" => simExpr (Λ := borLang)
local notation "simV" => sim (Λ := borLang)
open scoped SimProof

-- The two continuations in refl.v:322–351 after source result discrimination.
theorem copyResult (l : Loc) (t : Tag) (n : Nat) (π : ThreadId) :
    ⊢ t $$ᵏ .pub -∗ simV rrel π (.copy (.place l t n)) (.copy (.place l t n)) := by
  iintro Ht
  to_sim
  simp only [← ofResult_place]
  iapply sim_copy_public $$ [Ht]
  · iapply rrel_place $$ Ht
  iintro %v %w Hv
  sim_val
  imodintro
  rw [(rrel_valueRel ..).to_eq]
  iexact Hv

theorem writeResult (l : Loc) (t : Tag) (n : Nat) (v w : Value) (π : ThreadId) :
    ⊢ t $$ᵏ .pub -∗ valueRel v w -∗
      simV rrel π (.write (.place l t n) (.val v)) (.write (.place l t n) (.val w)) := by
  iintro Ht Hv
  to_sim
  iapply sim_write_public $$ [Ht] Hv
  · iapply rrel_place $$ Ht
  sim_val
  imodintro
  rw [(rrel_valueRel ..).to_eq]
  iapply valueRel_poison

#print axioms target_copy_zero
#print axioms source_copy_zero
#print axioms target_write_zero
#print axioms source_write_zero
#print axioms sim_copy_public
#print axioms sim_write_public
#print axioms copyResult
#print axioms writeResult

end Simuliris.TreeBorrows.Test
