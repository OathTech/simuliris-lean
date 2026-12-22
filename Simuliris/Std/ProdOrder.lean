/-
Copyright (c) Iris developers and Simuliris developers
Released under the BSD 3-Clause license as described in LICENSE.
-/
module

public import Simuliris.Std.Countable

/-! Order countable pairs by their positive codes for finite sets of pairs. -/

@[expose] public section

namespace Simuliris
variable {A B : Type} [Pos.Countable A] [Pos.Countable B]

scoped instance : Ord (A × B) := Pos.Countable.ord (A × B)
scoped instance : Std.TransOrd (A × B) := Pos.Countable.transOrd (A × B)
scoped instance : Std.LawfulEqOrd (A × B) := Pos.Countable.lawfulEqOrd (A × B)

end Simuliris
