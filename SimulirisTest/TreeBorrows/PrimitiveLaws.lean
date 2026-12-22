module

import Simuliris.TreeBorrows.PrimitiveLaws

namespace Simuliris.TreeBorrows.Test
open BorLang Iris Iris.BI
local stepindex Nat
local bi (IProp GF)
variable {GF : BundledGFunctors} [SBorGS GF]

local notation "simE" => simExpr (Λ := borLang)
local notation "simV" => sim (Λ := borLang)

-- This client needs only the primitive export module.
theorem noSourceWrite (l : Loc) (t : Tag) (v : Value) (π : ThreadId) (Ψ : Expr → IProp GF) :
    ⊢ (⌜v = []⌝ -∗ sourceRed (Λ := borLang) (.val [.poison]) π Ψ) -∗
      sourceRed (Λ := borLang) (.write (.place l t 0) (.val v)) π Ψ :=
  source_write_zero l t v π Ψ

#print axioms noSourceWrite
#print axioms sim_alloc_public
#print axioms target_copy_protected

end Simuliris.TreeBorrows.Test
