/-
Copyright (c) std++ developers and contributors
Released under the BSD 3-Clause license as described in third_party/stdpp/LICENSE.
-/
module

public import Simuliris.Std.Infinite

/-! Integer fresh offsets, stdpp/infinite.v:121–123. -/

@[expose] public section

namespace Simuliris.Stdpp

instance : Infinite Int :=
  letI : InfiniteType Int := .ofPartialInverse Int.ofNat (fun z => some z.toNat) fun _ => rfl
  maxInfinite (fun x y => max (x + 1) y) 0 (· < ·) (fun _ => by omega)
    (fun _ _ => by omega) (fun _ _ _ _ => by omega) (fun _ _ _ => by omega)

end Simuliris.Stdpp
