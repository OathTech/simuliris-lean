/-
Copyright (c) std++ developers and contributors
Released under the BSD 3-Clause license as described in third_party/stdpp/LICENSE.
Adapted from stdpp/fin_maps.v at 4bfcd9aa.
-/
module

public import Simuliris.Std.FiniteMap

@[expose] public section

namespace Simuliris.GMap

open Iris.Std
variable {A : Type _}

abbrev mapSeq (start : Nat) (xs : List A) : GMap Nat A := FiniteMap.map_seq start xs

theorem lookup_mapSeq_zero (xs : List A) (k : Nat) : get? (mapSeq 0 xs) k = xs[k]? := by
  rw [mapSeq, LawfulFiniteMap.get?_map_seq, ite_eq_left (Nat.zero_le _), Nat.sub_zero]

theorem insert_mapSeq_zero (xs : List A) (k : Nat) (v : A) (h : k < xs.length) :
    Iris.Std.insert (mapSeq 0 xs) k v = mapSeq 0 (xs.set k v) := by
  apply ext
  intro j
  change get? (Iris.Std.insert (mapSeq 0 xs) k v) j = get? (mapSeq 0 (xs.set k v)) j
  rw [LawfulPartialMap.get?_insert, lookup_mapSeq_zero, lookup_mapSeq_zero]
  split
  · subst j
    rw [List.getElem?_set_self h]
  · rw [List.getElem?_set_ne (by assumption)]

theorem mapSeq_snoc (xs : List A) (v : A) :
    mapSeq 0 (xs ++ [v]) = Iris.Std.insert (mapSeq 0 xs) xs.length v := by
  apply ext
  intro j
  change get? (mapSeq 0 (xs ++ [v])) j = get? (Iris.Std.insert (mapSeq 0 xs) xs.length v) j
  rw [LawfulPartialMap.get?_insert, lookup_mapSeq_zero, lookup_mapSeq_zero]
  rcases Nat.lt_trichotomy j xs.length with h|h|h
  · rw [List.getElem?_append_left h, ite_eq_right (Nat.ne_of_gt h)]
  · subst j
    simp
  · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega),
      ite_eq_right (Nat.ne_of_lt h)]

end Simuliris.GMap
