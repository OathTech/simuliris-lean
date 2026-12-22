/-
Copyright (c) Iris developers and contributors
Released under the BSD 3-Clause license as described in third_party/iris/LICENSE.
Adapted from iris/base_logic/lib/iprop.v:43–128 and own.v at 308f469e.
-/
module

public import Iris.Instances.IProp

/-! Finite resource signatures and their inclusions into Iris-Lean's
natural-number indexed bundles. A witness chooses a slot for each entry.
No injectivity of the choice is required. -/

@[expose] public section

namespace Simuliris
open Iris Iris.COFE
local stepindex Nat

namespace GFunctors

/-- Slots past the end of a closed signature carry the unit algebra. -/
def bundle (fs : List GFunctor) : BundledGFunctors :=
  fun i => fs[i]?.getD ⟨constOF Unit⟩

end GFunctors

class SubG (fs : List GFunctor) (GF : BundledGFunctors) where
  inSubG (i : Fin fs.length) : {j : GType // fs[i.val] = GF j}

namespace SubG

instance refl (fs : List GFunctor) : SubG fs (GFunctors.bundle fs) where
  inSubG i := ⟨i.val, by simp only [GFunctors.bundle, List.getElem?_eq_getElem i.isLt]; rfl⟩

variable {xs ys fs : List GFunctor} {GF : BundledGFunctors}

@[instance_reducible] def left (h : SubG (xs ++ ys) GF) : SubG xs GF where
  inSubG i :=
    let j := h.inSubG ⟨i.val, by simp; omega⟩
    ⟨j.val, by simpa only [List.getElem_append_left i.isLt] using j.property⟩

@[instance_reducible] def right (h : SubG (xs ++ ys) GF) : SubG ys GF where
  inSubG i :=
    let j := h.inSubG ⟨xs.length + i.val, by simp⟩
    ⟨j.val, by simpa only [List.getElem_append_right (Nat.le_add_right ..),
      Nat.add_sub_cancel_left] using j.property⟩

@[instance_reducible] def elem [h : SubG fs GF] (i : Nat) {F : OFunctorPre} [RFunctorContractive F] [RFunctorAffine F]
    (hi : i < fs.length := by decide) (he : fs[i] = ⟨F⟩ := by rfl) : ElemG GF F where
  τ := (h.inSubG ⟨i, hi⟩).val
  transp := (h.inSubG ⟨i, hi⟩).property.symm.trans he

end SubG
end Simuliris
