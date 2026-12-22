/-
Copyright (c) std++ developers and contributors
Released under the BSD 3-Clause license as described in LICENSE.stdpp.
Adapted from stdpp/list_misc.v at 4bfcd9aa.
-/
module

public import Simuliris.Std.List

@[expose] public section

namespace Simuliris.Stdpp

/-- First satisfying entry together with its zero-based index. -/
def listFind {A : Type _} (P : A → Prop) [DecidablePred P] : List A → Option (Nat × A)
  | [] => none
  | x :: xs => if P x then some (0, x) else (listFind P xs).map (Prod.map Nat.succ id)

end Simuliris.Stdpp
