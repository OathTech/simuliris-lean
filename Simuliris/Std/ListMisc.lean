/-
Copyright (c) std++ developers and contributors
Released under the BSD 3-Clause license as described in LICENSE.stdpp.
Adapted from stdpp/list_misc.v at 4bfcd9aa.
-/
module

public import Simuliris.Std.List

@[expose] public section

namespace Simuliris.Stdpp

/-- First satisfying entry together with its zero-based index. -/
def listFind {A : Type _} (P : A → Prop) [DecidablePred P] : List A → Option (Nat × A)
  | [] => none
  | x :: xs => if P x then some (0, x) else (listFind P xs).map (Prod.map Nat.succ id)

theorem list_find_elem_of {A : Type _} (P : A → Prop) [DecidablePred P] (l : List A)
    (x : A) (hx : x ∈ l) (px : P x) : (listFind P l).isSome := by
  induction hx with
  | head => simp [listFind, px]
  | tail y _ ih =>
    rw [listFind]
    split
    · rfl
    · rwa [Option.isSome_map]

theorem list_find_None {A : Type _} (P : A → Prop) [DecidablePred P] (l : List A) :
    listFind P l = none ↔ ∀ x ∈ l, ¬ P x := by
  induction l with
  | nil => simp [listFind]
  | cons x xs ih =>
    by_cases hx : P x <;> simp [listFind, hx, ih]

end Simuliris.Stdpp
