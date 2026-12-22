module

import Simuliris.SimuLang.GenAdequacy

namespace Simuliris.SimuLang.Test
open SimpLang Iris Iris.BI
variable {GF : BundledGFunctors} (R : Loc → Loc → IProp GF)
local stepindex Nat
local bi (IProp GF)

-- Observing nested values forgets addresses, retaining the injection
-- and pair structure as well as the accompanying integer.
private theorem observePair (t s : Loc) (n : Int) :
    R t s ⊢ ⌜ObsVal (.pair (.injL sv(#t)) sv(#n)) (.pair (.injL sv(#s)) sv(#n))⌝ := by
  refine .trans ?_ (genValRel_obs R _ _)
  rw [genValRel.eq_def]
  dsimp only
  iintro H
  isplitl
  · rw [genValRel.eq_def]
    dsimp only
    rw [genValRel.eq_def]
    iexact H
  · apply pure_intro
    rfl

#print axioms genValRel_obs
#print axioms simpLang_adequacy
#print axioms observePair

end Simuliris.SimuLang.Test
