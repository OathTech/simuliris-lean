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

end Simuliris.Stdpp
