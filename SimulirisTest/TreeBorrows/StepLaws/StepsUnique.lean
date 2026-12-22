module

import Simuliris.TreeBorrows.StepLaws.StepsUnique

namespace Simuliris.TreeBorrows.Test
open BorLang Iris Iris.BI
local stepindex Nat
local bi (IProp GF)
variable {GF : BundledGFunctors} [SBorGS GF]

local notation "simE" => simExpr (Λ := borLang)
local notation "simV" => sim (Λ := borLang)

-- The protected branch of mutable_reorder_write_up_activated.v:93
-- does not assume a relation between the two new values.
theorem writeDifferent (π : ThreadId) (l : Loc) (t : Tag) (a b : Scalar)
    (Φ : Expr → Expr → IProp GF) (c : CallId) (M : CallSet)
    (hp : CallSetIn M t l (.ensuringAccess .strongly)) :
    ⊢ t $$ᵏ (.unq .res) -∗ l ↦t∗[.unq .res]{t} [a] -∗ l ↦s∗[.unq .res]{t} [b] -∗ c @@ M -∗
      (t $$ᵏ (.unq .act) -∗ l ↦t∗[.unq .act]{t} [.int 7] -∗ l ↦s∗[.unq .act]{t} [.int 9] -∗
        c @@ M -∗ simE Φ π (.val [.poison]) (.val [.poison])) -∗
      simE Φ π (.write (.place l t 1) (.val [.int 7])) (.write (.place l t 1) (.val [.int 9])) := by
  apply sim_write_activate_protected π l t 1 .res [a] [b] [.int 7] [.int 9] Φ c M rfl rfl rfl
  intro i hi
  have h : i = 0 := by omega
  subst i
  rw [shiftLoc_zero_nat]
  exact ⟨_, hp⟩

-- Recover the simulation witness as in shared_delete_read_escaped.v:117.
theorem copyWitness (vrₜ vrₛ vrdₜ vrdₛ : Value) (l : Loc) (t : Tag) :
    ⊢ valueRel vrdₜ vrdₛ -∗ ⌜vrₛ = vrdₛ ∧ vrₜ = vrdₜ⌝ -∗
      willReadInSimulation vrdₛ vrₜ l t ∗ valueRel vrₜ vrₛ := by
  iintro #Hv #Hr
  isplit
  · iapply sim_into_read_for_simulation vrₜ vrₛ vrdₜ vrdₛ l t $$ Hv Hr
  · iapply sim_read_result_value_rel vrₜ vrₛ vrdₜ vrdₛ $$ Hv Hr

#print axioms sim_copy
#print axioms sim_into_read_for_simulation
#print axioms sim_read_result_value_rel
#print axioms sim_write_activate_general
#print axioms sim_write_activate_unprotected
#print axioms sim_write_activate_protected
#print axioms writeDifferent
#print axioms copyWitness

end Simuliris.TreeBorrows.Test
