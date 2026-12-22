/-
Copyright (c) std++ developers and contributors
Released under the BSD 3-Clause license as described in third_party/stdpp/LICENSE.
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

/-- stdpp/list_misc.v:111–127 puts the earlier lookup before the strict bound. -/
theorem list_find_Some {A : Type _} (P : A → Prop) [DecidablePred P] (l : List A)
    (i : Nat) (x : A) : listFind P l = some (i, x) ↔
    l[i]? = some x ∧ P x ∧ ∀ j y, l[j]? = some y → j < i → ¬ P y := by
  induction l generalizing i with
  | nil => simp [listFind]
  | cons a l ih =>
    rw [listFind]
    split
    next hp =>
      constructor
      · intro h
        cases h
        exact ⟨rfl, hp, fun _ _ _ hj => (Nat.not_lt_zero _ hj).elim⟩
      · rintro ⟨hi, _, hlt⟩
        cases i with
        | zero => cases hi; rfl
        | succ i => exact (hlt 0 a rfl (Nat.zero_lt_succ i) hp).elim
    next hp =>
      constructor
      · intro h
        obtain ⟨⟨k, b⟩, he, hkb⟩ := Option.map_eq_some_iff.mp h
        cases hkb
        obtain ⟨hb, pb, hlt⟩ := (ih k).mp he
        refine ⟨hb, pb, ?_⟩
        rintro (_|j) y hy hj
        · cases hy
          exact hp
        · exact hlt j y hy (Nat.lt_of_succ_lt_succ hj)
      · rintro ⟨hi, px, hlt⟩
        cases i with
        | zero => cases hi; exact (hp px).elim
        | succ i =>
          rw [(ih i).mpr ⟨hi, px, fun j y hy hj => hlt (j+1) y hy (Nat.succ_lt_succ hj)⟩]
          rfl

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
