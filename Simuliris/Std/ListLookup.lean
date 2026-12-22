/-
Copyright (c) std++ developers and contributors
Released under the BSD 3-Clause license as described in third_party/stdpp/LICENSE.
Adapted from stdpp/list_basics.v:53–61,295–303 at 4bfcd9aa.
-/
module

public import Iris.Std.List

@[expose] public section

namespace Simuliris.Stdpp

variable {A : Type _} [Inhabited A]

def listLookupTotal : List A → Nat → A
  | [], _ => default
  | x :: _, 0 => x
  | _ :: xs, i+1 => listLookupTotal xs i

scoped infixl:75 " !!! " => listLookupTotal

theorem list_lookup_total_alt (l : List A) (i : Nat) : l !!! i = l[i]?.getD default := by
  induction l generalizing i with
  | nil => rfl
  | cons x xs ih => cases i with
    | zero => rfl
    | succ i => exact ih i

theorem list_lookup_total_correct (l : List A) (i : Nat) (x : A) (h : l[i]? = some x) :
    l !!! i = x := by
  rw [list_lookup_total_alt, h]
  rfl

theorem list_lookup_lookup_total (l : List A) (i : Nat) (h : l[i]?.isSome) :
    l[i]? = some (l !!! i) := by
  rw [list_lookup_total_alt]
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp h
  rw [hx]
  rfl

end Simuliris.Stdpp
