module

import Simuliris.TreeBorrows.StepLaws.StepsLocal

namespace Simuliris.TreeBorrows.Test
open BorLang Iris Iris.BI
local stepindex Nat
local bi (IProp GF)
variable {GF : BundledGFunctors} [SBorGS GF]

local notation "simE" => simExpr (Λ := borLang)
local notation "simV" => sim (Λ := borLang)

-- Pass both local arrays from examples/lib.v:48 straight to the free
-- continuation used by the borrowing examples. Size zero stays quantified.
theorem allocateAndFree (sz : Nat) (π : ThreadId) (Φ : Expr → Expr → IProp GF) :
    ⊢ (∀ t : Tag, t $$ᵏ .local_ -∗ simE Φ π (.val [.poison]) (.val [.poison])) -∗
      simE Φ π (.free (.alloc sz)) (.free (.alloc sz)) := by
  have h := simExpr_bind (Λ := borLang) [.free] [.free] (.alloc sz) (.alloc sz) Φ π
  change simE (fun t s => simE Φ π (.free t) (.free s)) π (.alloc sz) (.alloc sz) ⊢
    simE Φ π (.free (.alloc sz)) (.free (.alloc sz)) at h
  iintro Hret
  iapply h
  iapply sim_alloc_local
  iintro %t %l Htag Ht Hs
  iapply simExpr_base (Λ := borLang)
  iapply sim_free_local l t sz (List.replicate sz .poison) (List.replicate sz .poison) Φ π
    List.length_replicate List.length_replicate $$ Htag Ht Hs
  iintro Htag
  iapply Hret $$ %t Htag

#print axioms target_copy_local
#print axioms source_copy_local
#print axioms target_write_local
#print axioms source_write_local
#print axioms sim_alloc_local
#print axioms sim_free_local
#print axioms allocateAndFree

end Simuliris.TreeBorrows.Test
