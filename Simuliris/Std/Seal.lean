/-
Copyright (c) std++ developers and contributors
Released under the BSD 3-Clause license as described in third_party/stdpp/LICENSE.
Adapted from stdpp/base.v:59 at 4bfcd9aa.
-/
module

@[expose] public section

namespace Simuliris.Stdpp

/-- Package the body with its equality, then make each package opaque.
Projection exposes the equality but prevents reduction through the body. -/
structure Seal {A : Type _} (f : A) where
  «unseal» : A
  seal_eq : «unseal» = f

end Simuliris.Stdpp
