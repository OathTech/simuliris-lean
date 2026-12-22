module

import Simuliris.SimuLang.GenValRel

namespace Simuliris.SimuLang.Test
open SimpLang Iris Iris.BI
variable {GF : BundledGFunctors} (R : Loc → Loc → IProp GF)
local bi (IProp GF)

-- Check the tactic exports on mixed concrete and abstract components.
example (v : Val) (l : Loc) (n : Int) :
    ⊢ genValRel R v sv((#l, #n)) -∗
       ∃ t : Loc, ⌜v = sv((#t, #n))⌝ ∗ R t l := by
  iintro H
  icases genValRel_pair_source $$ H with ⟨%_, %_, %rfl, Hl, Hn⟩
  val_discr_source Hn
  val_discr_source Hl
  rename_i t _
  iexists t
  iframe Hl
  ipureintro
  rfl

example (v : Val) (l : Loc) :
    ⊢ genValRel R sv(SOMEV #l) v -∗
       ∃ s : Loc, ⌜v = sv(SOMEV #s)⌝ ∗ R l s := by
  iintro H
  icases genValRel_injR_target $$ H with ⟨%_, %rfl, Hl⟩
  val_discr_target Hl
  rename_i s _
  iexists s
  iframe Hl
  ipureintro
  rfl

#print axioms genValRel_pers
#print axioms genValRel_pair_source
#print axioms genValRel_loc_target
#print axioms genValRel_func
#print axioms genValRel_inj

end Simuliris.SimuLang.Test
