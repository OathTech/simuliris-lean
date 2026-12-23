/-
Copyright (c) std++ developers and contributors
Released under the BSD 3-Clause license as described in third_party/stdpp/LICENSE.
Adapted from stdpp/list.v and list_relations.v at 4bfcd9aa.
-/
module

public import Iris.Std.List

@[expose] public section

namespace Simuliris.Stdpp

theorem list_insert_id {A : Type _} {l : List A} {i : Nat} {x : A}
    (h : l[i]? = some x) : l.set i x = l := by
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp h
  exact List.set_getElem_self hi

theorem forall₂_same_length {A B : Type _} (l : List A) (k : List B) :
    List.Forall₂ (fun _ _ => True) l k ↔ l.length = k.length := by
  refine ⟨List.Forall₂.length_eq, ?_⟩
  induction l generalizing k with
  | nil =>
    cases k with
    | nil => exact fun _ => .nil
    | cons => simp
  | cons x xs ih =>
    cases k with
    | nil => simp
    | cons y ys => exact fun h => .cons trivial (ih ys (Nat.succ.inj h))

/-- Appending new threads and stepping another thread preserve this lookup. -/
theorem lookup_set_append_ne {A : Type _} {xs ys : List A} {x y : A} {i j : Nat}
    (h : xs[i]? = some x) (hne : j ≠ i) : (xs.set j y ++ ys)[i]? = some x := by
  have hi := (List.getElem?_eq_some_iff.mp h).choose
  rw [List.getElem?_append_left (by simpa using hi), List.getElem?_set_ne hne, h]

/-- Projecting the indices of entries that pass a test selects exactly their positions. -/
theorem mem_filter_indices {A : Type _} (xs : List A) (p : A → Bool) (i : Nat) :
    i ∈ ((xs.mapIdx Prod.mk).filter fun e => p e.2).map Prod.fst ↔
      ∃ x, xs[i]? = some x ∧ p x := by
  rw [List.mem_map]
  constructor
  · rintro ⟨⟨j, x⟩, h, rfl⟩
    obtain ⟨hm, hp⟩ := List.mem_filter.mp h
    obtain ⟨k, hk, he⟩ := List.mem_mapIdx.mp hm
    cases he
    exact ⟨_, List.getElem?_eq_getElem hk, hp⟩
  · rintro ⟨x, h, hp⟩
    obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp h
    exact ⟨(i, xs[i]), List.mem_filter.mpr ⟨List.mem_mapIdx.mpr ⟨i, hi, rfl⟩, hp⟩, rfl⟩

end Simuliris.Stdpp
