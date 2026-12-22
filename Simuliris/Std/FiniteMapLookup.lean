/-
Copyright (c) Iris developers and Simuliris developers
Released under the BSD 3-Clause license as described in LICENSE.
-/
module

public import Simuliris.Std.FiniteMap

/-! Domain tests for insertion, deletion, difference and left-biased union. -/

@[expose] public section

namespace Simuliris.GMap

variable {K V : Type _} [Ord K] [Std.TransOrd K] [Std.LawfulEqOrd K]

theorem lookup_erase_some {m : GMap K V} {k j : K} {v : V} :
    (m.erase k)[j]? = some v ↔ j ≠ k ∧ m[j]? = some v := by
  by_cases h : j = k
  · simp [h]
  · simp [lookup_erase_ne h, h]

theorem lookup_insert_isSome {m : GMap K V} {k j : K} {v : V} :
    (m.insert k v)[j]?.isSome ↔ j = k ∨ (j ≠ k ∧ m[j]?.isSome) := by
  by_cases h : j = k
  · simp [h]
  · simp [lookup_insert_ne h, h]

theorem lookup_insert_isSome' {m : GMap K V} {k j : K} {v : V} :
    (m.insert k v)[j]?.isSome ↔ j = k ∨ m[j]?.isSome := by
  rw [lookup_insert_isSome]
  by_cases h : j = k <;> simp [h]

theorem insert_insert_ne (m : GMap K V) {i j : K} (x y : V) (h : i ≠ j) :
    (m.insert i x).insert j y = (m.insert j y).insert i x := by
  apply ext
  intro k
  by_cases hi : k = i
  · subst k
    rw [lookup_insert_ne h, Std.ExtTreeMap.getElem?_insert_self, Std.ExtTreeMap.getElem?_insert_self]
  by_cases hj : k = j
  · subst k
    rw [lookup_insert_ne hi, Std.ExtTreeMap.getElem?_insert_self, Std.ExtTreeMap.getElem?_insert_self]
  rw [lookup_insert_ne hj, lookup_insert_ne hi, lookup_insert_ne hi, lookup_insert_ne hj]

abbrev difference (m n : GMap K V) : GMap K V := Iris.Std.PartialMap.difference m n

scoped infixl:65 " ∖ₘ " => Simuliris.GMap.difference

theorem lookup_difference {m n : GMap K V} {k : K} :
    (m ∖ₘ n)[k]? = if n[k]?.isSome then none else m[k]? :=
  Iris.Std.LawfulPartialMap.get?_difference (m₁ := m) (m₂ := n) (k := k)

theorem lookup_difference_isSome {m n : GMap K V} {k : K} :
    (m ∖ₘ n)[k]?.isSome ↔ m[k]?.isSome ∧ ¬n[k]?.isSome := by
  rw [lookup_difference]
  cases n[k]? <;> simp

theorem lookup_union_isSome {m n : GMap K V} {k : K} :
    (m ∪ₘ n)[k]?.isSome ↔ m[k]?.isSome ∨ n[k]?.isSome := by
  rw [lookup_union]
  cases m[k]? <;> simp

end Simuliris.GMap
