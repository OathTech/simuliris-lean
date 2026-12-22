/-
Copyright (c) Iris developers and Simuliris developers
Released under the BSD 3-Clause license as described in LICENSE.
-/
module

public import Iris.BI.BigOp.BigSepList
public import Simuliris.Std.List

/-! Split and reassemble two separating lists around a common index,
keeping the indices in the suffix relative to the original lists. -/

@[expose] public section

namespace Simuliris
open Iris Iris.BI BigSepL2
variable {PROP : Type _} [BI PROP] {A B : Type _}
variable {Φ : Nat → A → B → PROP} {xs : List A} {ys : List B} {i : Nat}
local bi PROP

theorem bigSepL2_insert_take_drop (x : A) (y : B) (hx : i < xs.length) (hy : i < ys.length) :
    ([∗list] j ↦ a;b ∈ xs.set i x;ys.set i y, Φ j a b) ⊣⊢
      ([∗list] j ↦ a;b ∈ xs.take i;ys.take i, Φ j a b) ∗ Φ i x y ∗
        ([∗list] j ↦ a;b ∈ xs.drop (i + 1);ys.drop (i + 1), Φ (i + (j + 1)) a b) := by
  rw [List.set_eq_take_cons_drop _ hx, List.set_eq_take_cons_drop _ hy]
  have h₁ := List.length_take_of_le (Nat.le_of_lt hx)
  have h₂ := List.length_take_of_le (Nat.le_of_lt hy)
  rw [(bigSepL2_app_same_length (.inl (h₁.trans h₂.symm))).to_eq, bigSepL2_cons.to_eq,
    h₁, Nat.add_zero]
  exact .rfl

theorem bigSepL2_take_drop_middle {x : A} {y : B}
    (hx : xs[i]? = some x) (hy : ys[i]? = some y) :
    ([∗list] j ↦ a;b ∈ xs;ys, Φ j a b) ⊣⊢
      ([∗list] j ↦ a;b ∈ xs.take i;ys.take i, Φ j a b) ∗ Φ i x y ∗
        ([∗list] j ↦ a;b ∈ xs.drop (i + 1);ys.drop (i + 1), Φ (i + (j + 1)) a b) := by
  have h := bigSepL2_insert_take_drop (Φ := Φ) x y
    (List.getElem?_eq_some_iff.mp hx).choose (List.getElem?_eq_some_iff.mp hy).choose
  rw [Stdpp.list_insert_id hx, Stdpp.list_insert_id hy] at h
  exact h

end Simuliris
