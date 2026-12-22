module

import Simuliris.TreeBorrows.Examples.Protected.MutableReorderReadUp
import Simuliris.TreeBorrows.Examples.Protected.MutableReorderReadDown

namespace Simuliris.TreeBorrows.Examples.Test
open BorLang

example : protMutableReorderReadUpUnopt = protMutableReorderReadDownOpt := rfl
example : protMutableReorderReadUpOpt = protMutableReorderReadDownUnopt := rfl

theorem protMutableReorderReadUp_both :
    CtxRef protMutableReorderReadUpOpt protMutableReorderReadUpUnopt ∧
    CtxRef protMutableReorderReadUpUnopt protMutableReorderReadUpOpt :=
  ⟨protMutableReorderReadUp_ctx, protMutableReorderReadDown_ctx⟩

#print axioms protMutableReorderReadUp
#print axioms protMutableReorderReadUp_ctx
#print axioms protMutableReorderReadUp_both

end Simuliris.TreeBorrows.Examples.Test
