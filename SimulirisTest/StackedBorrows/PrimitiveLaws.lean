module

import Simuliris.StackedBorrows.PrimitiveLaws

namespace Simuliris.StackedBorrows.Test
open BorLang Iris Iris.BI BigSepL2
local stepindex Nat
local bi (IProp GF)
variable {GF : BundledGFunctors} [SBorGS GF]

local notation "simE" => simExpr (Λ := borLang)

-- Import only the re-export module, using both ownership and public rules.
theorem freeNewPlace (T : Ty) (π : ThreadId) :
    ⊢ sim (Λ := borLang) rrel π (.free (.alloc T)) (.free (.alloc T)) := by
  let Φ := liftPost (Λ := borLang) (rrel (GF := GF))
  have h := simExpr_bind (Λ := borLang) [.free] [.free] (.alloc T) (.alloc T) Φ π
  change simE (fun t s => simE Φ π (.free t) (.free s)) π (.alloc T) (.alloc T) ⊢
    simE Φ π (.free (.alloc T)) (.free (.alloc T)) at h
  change ⊢ simE Φ π (.free (.alloc T)) (.free (.alloc T))
  iapply h
  iapply sim_alloc_local
  iintro %t %l Htag Ht Hs
  iapply simExpr_base (Λ := borLang)
  iapply sim_free_local _ _ T _ _ _ _ (List.length_replicate ..) (List.length_replicate ..) $$ Htag Ht Hs
  iintro -
  ihave H := sim_value_result [.poison] [.poison] rrel π $$ []
  · rw [(rrel_valueRel ..).to_eq, valueRel, bigSepL2_singleton.to_eq]
    exact pure_intro trivial
  dsimp only [sim, simStutter, simDef, Φ]
  iexact H

#print axioms freeNewPlace

end Simuliris.StackedBorrows.Test
