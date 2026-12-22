module

import Simuliris.TreeBorrows.StepLaws.StepsReflDelete
import Simuliris.TreeBorrows.StepLaws.StepsRefl

namespace Simuliris.TreeBorrows.Test
open BorLang Iris Iris.BI
local stepindex Nat
local bi (IProp GF)
variable {GF : BundledGFunctors} [SBorGS GF]

local notation "simE" => simExpr (Λ := borLang)
local notation "simV" => sim (Λ := borLang)

-- Bind the public allocation to a free, consuming the related places
-- as at refl.v:455. No size or freshness hypothesis is passed in.
theorem freeNewPlace (n : Nat) (π : ThreadId) (Φ : Expr → Expr → IProp GF) :
    ⊢ simE Φ π (.val [.poison]) (.val [.poison]) -∗
      simE Φ π (.free (.alloc n)) (.free (.alloc n)) := by
  have h := simExpr_bind (Λ := borLang) [.free] [.free] (.alloc n) (.alloc n) Φ π
  change simE (fun t s => simE Φ π (.free t) (.free s)) π (.alloc n) (.alloc n) ⊢
    simE Φ π (.free (.alloc n)) (.free (.alloc n)) at h
  iintro Hret
  iapply h
  iapply sim_alloc_public
  iintro %t %l - Hr
  iapply simExpr_base (Λ := borLang)
  iapply sim_free_public $$ Hr Hret

#print axioms sim_free_public
#print axioms freeNewPlace

end Simuliris.TreeBorrows.Test
