/-
Copyright (c) Iris developers and Simuliris developers
Released under the BSD 3-Clause license as described in LICENSE.
Port of simuliris/theories/stacked_borrows/examples/pure.v at 669e5f6.
-/
module

public import Simuliris.StackedBorrows.Proofmode

/-! Pure-step proof mode example. -/

@[expose] public section

namespace Simuliris.StackedBorrows.Examples
open BorLang Iris Iris.BI
open scoped SimProof

local stepindex Nat
local bi (IProp GF)

variable {GF : BundledGFunctors} [SBorGS GF]

@[rocq_alias simuliris.stacked_borrows.examples.pure.val_rel]
def valRel (r₁ r₂ : Result) : IProp GF := iprop(⌜r₁ = r₂⌝)

@[rocq_alias simuliris.stacked_borrows.examples.pure.test1]
theorem test1 (π : ThreadId) :
    ⊢ sim (Λ := borLang) valRel π sb(let: x := #[.int 5] + #[.int 5] in x) sb(#[.int 10]) := by
  sim_pures
  sim_val
  imodintro
  exact pure_intro rfl

end Simuliris.StackedBorrows.Examples
