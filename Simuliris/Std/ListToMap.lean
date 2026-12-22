/-
Copyright (c) std++ developers and contributors
Released under the BSD 3-Clause license as described in third_party/stdpp/LICENSE.
Adapted from stdpp/fin_maps.v and fin_map_dom.v at 4bfcd9aa.
-/
module

public import Simuliris.Std.FiniteMap

/-! List representations of finite substitutions. Earlier entries have priority. -/

@[expose] public section

namespace Simuliris.GMap
open Iris.Std (LawfulSet)

variable {K V : Type _} [Ord K] [Std.TransOrd K]

abbrev listToMap (xs : List (K × V)) : GMap K V := Iris.Std.PartialMap.ofList xs

@[simp] theorem listToMap_nil : listToMap ([] : List (K × V)) = ∅ := rfl

variable [Std.LawfulEqOrd K]

theorem listToMap_cons (k : K) (v : V) (xs : List (K × V)) :
    listToMap ((k, v) :: xs) = (listToMap xs).insert k v :=
  partialMap_insert _ _ _

@[simp] theorem listToMap_toList [DecidableEq K] (m : GMap K V) :
    listToMap m.toList = m :=
  Iris.Std.LawfulFiniteMap.ofList_toList (m := m)

theorem dom_listToMap (xs : List (K × V)) :
    dom (listToMap xs) = LawfulSet.ofList (xs.map Prod.fst) := by
  induction xs with
  | nil =>
    apply LawfulSet.ext
    intro x
    rw [mem_dom, ← LawfulSet.mem_ofList]
    simp
  | cons a xs ih =>
    obtain ⟨k, v⟩ := a
    apply LawfulSet.ext
    intro x
    rw [listToMap_cons, mem_dom, ← LawfulSet.mem_ofList, List.map_cons, List.mem_cons,
      LawfulSet.mem_ofList (S := GSet K) (xs := xs.map Prod.fst), ← ih, mem_dom]
    by_cases he : x = k
    · subst x
      simp
    · rw [lookup_insert_ne he]
      simp [he]

theorem listToMap_append (xs ys : List (K × V)) :
    listToMap (xs ++ ys) = listToMap xs ∪ₘ listToMap ys := by
  induction xs with
  | nil => rw [List.nil_append, listToMap_nil, union_empty_left]
  | cons a xs ih =>
    obtain ⟨k, v⟩ := a
    rw [List.cons_append, listToMap_cons, listToMap_cons, ih, insert_union]

end Simuliris.GMap
