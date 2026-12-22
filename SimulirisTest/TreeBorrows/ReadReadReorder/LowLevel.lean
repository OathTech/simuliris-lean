module

import Simuliris.TreeBorrows.ReadReadReorder.LowLevel

namespace Simuliris.TreeBorrows.Test
open ReadReadReorder

-- An uninitialized active permission is the excluded case in the persistence proof.
example : ¬ PersistentIf (fun _ => True)
    (applyAccessPerm .read (.child .this) true)
    (applyAccessPerm .read (.foreign .cousin) true) := by
  intro h
  obtain ⟨_, h'⟩ := h ⟨.lazy, .active⟩ ⟨.init, .active⟩ ⟨.lazy, .disabled⟩ trivial rfl rfl
  cases h'

-- Distinct tags in one allocation, with overlapping ranges.
example (cs : CallIdSet) (a : Block) (m₀ m₁ m₂ : Trees)
    (h₁ : applyWithinTrees (memoryAccess .read cs 1 (0, 3)) a m₀ = some m₁)
    (h₂ : applyWithinTrees (memoryAccess .read cs 2 (1, 4)) a m₁ = some m₂) :
    ∃ m', applyWithinTrees (memoryAccess .read cs 2 (1, 4)) a m₀ = some m' ∧
      applyWithinTrees (memoryAccess .read cs 1 (0, 3)) a m' = some m₂ :=
  apply_read_within_trees_commutes _ _ _ h₁ h₂

#print axioms apply_access_perm_read_persistent
#print axioms read_failure_preserved
#print axioms copyEvt_commutes
#print axioms bor_steps_copyEvt_commutes

end Simuliris.TreeBorrows.Test
