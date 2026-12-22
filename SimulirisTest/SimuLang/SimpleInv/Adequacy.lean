module

import Simuliris.SimuLang.SimpleInv.Adequacy

namespace Simuliris.SimuLang.SimpleInv.Test
open SimpLang Iris Iris.BI

-- The client chooses only the resource signature. Every admissible
-- heap and bijection obtained during initialization must work.
private theorem openTerm (x : Ident) : CtxRef (.var x) (.var x) := by
  apply logRel_adequacy (GFunctors.bundle simpleSig)
  intro g
  apply logRel_refl
  exact ⟨trivial, trivial⟩

#print axioms progRel_adequacy
#print axioms logRel_adequacy
#print axioms openTerm

end Simuliris.SimuLang.SimpleInv.Test
