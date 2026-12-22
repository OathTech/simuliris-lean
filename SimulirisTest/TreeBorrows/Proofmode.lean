module

import Simuliris.TreeBorrows.Proofmode

namespace Simuliris.TreeBorrows.Test
open BorLang Iris Iris.BI
local stepindex Nat
local bi (IProp GF)
variable {GF : BundledGFunctors} [SBorGS GF]

local notation "simE" => simExpr (Λ := borLang)
local notation "simV" => sim (Λ := borLang)

open scoped SimProof

theorem emptyWrite (l : Loc) (t : Tag) (π : ThreadId) :
    ⊢ simV rrel π (.write (.place l t 0) (.val [])) tb(#[☠]) := by
  target_apply (.write _ _) using target_write_zero as
  sim_val
  imodintro
  rw [(rrel_valueRel ..).to_eq]
  iapply valueRel_poison

#print axioms emptyWrite
#print axioms tac_sim_bind

end Simuliris.TreeBorrows.Test
