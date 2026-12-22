module

import Simuliris.TreeBorrows.StepLaws.StepsSourceOnly
import Simuliris.TreeBorrows.StepLaws.StepsUnique

namespace Simuliris.TreeBorrows.Test
open BorLang Iris Iris.BI
local stepindex Nat
local bi (IProp GF)
variable {GF : BundledGFunctors} [SBorGS GF]

local notation "simE" => simExpr (Λ := borLang)
local notation "simV" => sim (Λ := borLang)

-- Supply the earlier read evidence exactly where the second load is deleted.
theorem delayedSourceCopy (vₛ vrdₜ vrdₛ vrₛ vrₜ : Value) (sz : Nat) (lhl lrd : Loc)
    (t : Tag) (π : ThreadId) (Ψ : Expr → IProp GF) (tk : TagKind) (hne : sz ≠ 0)
    (hr : readRange lrd.2 sz (listToHeaplet vₛ lhl.2) = some vrdₛ) (hb : lhl.1 = lrd.1) :
    ⊢ valueRel vrdₜ vrdₛ -∗ ⌜vrₛ = vrdₛ ∧ vrₜ = vrdₜ⌝ -∗ t $$ᵏ tk -∗ lhl ↦s∗[tk]{t} vₛ -∗
      (∀ vres, lhl ↦s∗[tk]{t} vₛ -∗ t $$ᵏ tk -∗ valueRel vrₜ vres -∗
        sourceRed (Λ := borLang) (.val vres) π Ψ) -∗
      sourceRed (Λ := borLang) (.copy (.place lrd t sz)) π Ψ := by
  iintro Hv He Htag Hs Hsim
  ihave Hread := sim_into_read_for_simulation vrₜ vrₛ vrdₜ vrdₛ lrd t $$ Hv He
  iapply source_copy_in_simulation vₛ vrdₛ vrₜ sz lhl lrd t π Ψ tk hne hr hb $$ Hread Htag Hs Hsim

#print axioms source_copy_any
#print axioms source_copy_in_simulation
#print axioms delayedSourceCopy

end Simuliris.TreeBorrows.Test
