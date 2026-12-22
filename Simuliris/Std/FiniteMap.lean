/-
Copyright (c) Iris developers and Simuliris developers
Released under the BSD 3-Clause license as described in LICENSE.
-/
module

public import Iris.Std.HeapInstances
public import Iris.Std.GenSetsInstances

/-! Finite maps and sets for the uses of stdpp in Simuliris. -/

@[expose] public section

namespace Simuliris

/-- Rocq strings can contain arbitrary bytes, including invalid UTF-8. -/
abbrev Ident := List UInt8

def Ident.ofString (s : String) : Ident := s.toUTF8.data.toList

abbrev GMap (K : Type _) [Ord K] (V : Type _) := Std.ExtTreeMap K V
abbrev GSet (K : Type _) [Ord K] := Std.ExtTreeSet K

namespace GMap

variable {K V : Type _} [Ord K] [Std.TransOrd K] [Std.LawfulEqOrd K]

/-- stdpp and Iris map union prefer the left entry on a collision. -/
abbrev union (xs ys : GMap K V) : GMap K V := Iris.Std.PartialMap.union xs ys

scoped infixl:65 " ∪ₘ " => Simuliris.GMap.union

@[simp] theorem lookup_union {xs ys : GMap K V} {k : K} :
    (xs ∪ₘ ys)[k]? = xs[k]?.orElse (fun _ => ys[k]?) :=
  Iris.Std.LawfulPartialMap.get?_union (m₁ := xs) (m₂ := ys) (k := k)

abbrev dom (m : GMap K V) : GSet K := Iris.Std.FiniteMap.dom_set m

@[simp] theorem mem_dom {m : GMap K V} {k : K} :
    k ∈ dom m ↔ m[k]?.isSome :=
  Iris.Std.LawfulFiniteMap.mem_dom_set (m := m) (k := k)

theorem ext {xs ys : GMap K V} (h : ∀ k : K, xs[k]? = ys[k]?) : xs = ys :=
  Std.ExtTreeMap.ext_getElem? h

theorem lookup_insert_ne {m : GMap K V} {k j : K} {v : V} (hne : j ≠ k) :
    (m.insert k v)[j]? = m[j]? := by
  rw [Std.ExtTreeMap.getElem?_insert,
    ite_eq_right (mt Std.LawfulEqOrd.compare_eq_iff_eq.mp (Ne.symm hne))]

abbrev filter (p : K → V → Bool) (m : GMap K V) : GMap K V := Iris.Std.PartialMap.filter p m

theorem lookup_filter {p : K → V → Bool} {m : GMap K V} {k : K} :
    (filter p m)[k]? = m[k]?.filter (p k) := by
  change Iris.Std.get? (filter p m) k = _
  rw [filter, Iris.Std.LawfulPartialMap.get?_filter]
  change m[k]?.bind _ = _
  cases m[k]? <;> simp [Option.filter]

theorem lookup_filter_some {p : K → V → Bool} {m : GMap K V} {k : K} {v : V} :
    (filter p m)[k]? = some v ↔ m[k]? = some v ∧ p k v := by
  rw [lookup_filter, Option.filter_eq_some_iff]

abbrev ofSet (v : V) (s : GSet K) : GMap K V := Iris.Std.FiniteMap.ofSet v s

theorem lookup_ofSet_of_mem [DecidableEq K] {s : GSet K} {k : K} {v : V} (h : k ∈ s) :
    (ofSet v s)[k]? = some v :=
  Iris.Std.LawfulFiniteMap.get?_ofSet_of_mem (M := (Std.ExtTreeMap K ·)) h

end GMap
end Simuliris
