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

end GMap
end Simuliris
