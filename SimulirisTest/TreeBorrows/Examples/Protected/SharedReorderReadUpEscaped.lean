module

import Simuliris.TreeBorrows.Examples.Protected.SharedReorderReadUpEscaped
import Simuliris.TreeBorrows.Examples.Protected.SharedReorderReadDownEscaped

namespace Simuliris.TreeBorrows.Examples.Test
open BorLang

example : protSharedReorderReadUpEscapedUnopt = protSharedReorderReadDownEscapedOpt := rfl
example : protSharedReorderReadUpEscapedOpt = protSharedReorderReadDownEscapedUnopt := rfl

theorem protSharedReorderReadUpEscaped_both :
    CtxRef protSharedReorderReadUpEscapedOpt protSharedReorderReadUpEscapedUnopt ∧
    CtxRef protSharedReorderReadUpEscapedUnopt protSharedReorderReadUpEscapedOpt :=
  ⟨protSharedReorderReadUpEscaped_ctx, protSharedReorderReadDownEscaped_ctx⟩

#print axioms protSharedReorderReadUpEscaped
#print axioms protSharedReorderReadUpEscaped_ctx
#print axioms protSharedReorderReadUpEscaped_both

end Simuliris.TreeBorrows.Examples.Test
