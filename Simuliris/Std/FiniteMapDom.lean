/-
Copyright (c) Iris developers and Simuliris developers
Released under the BSD 3-Clause license as described in LICENSE.
-/
module

public import Simuliris.Std.FiniteMap

/-! Finite-map domain laws for separating conjunctions over sets. -/

@[expose] public section

namespace Simuliris.GMap
open Iris.Std
variable {K V : Type _} [Ord K] [Std.TransOrd K] [Std.LawfulEqOrd K]

@[simp] theorem dom_empty : dom (∅ : GMap K V) = ∅ := by
  apply LawfulSet.ext
  intro k
  simp

theorem dom_insert (m : GMap K V) (k : K) (v : V) :
    dom (m.insert k v) = {k} ∪ dom m := by
  apply LawfulSet.ext
  intro j
  rw [LawfulSet.mem_union, LawfulSet.mem_singleton, mem_dom, mem_dom]
  by_cases h : j = k
  · simp [h]
  · simp [lookup_insert_ne h, h]

theorem dom_insert_lookup (m : GMap K V) (k : K) (v : V) (h : m[k]?.isSome) :
    dom (m.insert k v) = dom m := by
  apply LawfulSet.ext
  intro j
  rw [mem_dom, mem_dom]
  by_cases he : j = k
  · subst j
    simp [h]
  · rw [lookup_insert_ne he]

theorem dom_erase (m : GMap K V) (k : K) :
    dom (m.erase k) = dom m \ {k} := by
  apply LawfulSet.ext
  intro j
  rw [LawfulSet.mem_diff, LawfulSet.mem_singleton, mem_dom, mem_dom]
  by_cases h : j = k
  · simp [h]
  · rw [lookup_erase_ne h]
    simp [h]

end Simuliris.GMap
