/-
Copyright (c) std++ developers and contributors
Released under the BSD 3-Clause license as described in LICENSE.stdpp.
Adapted from stdpp/list.v at 4bfcd9aa.
-/
module

@[expose] public section

namespace Simuliris.Stdpp

theorem list_insert_id {A : Type _} {l : List A} {i : Nat} {x : A}
    (h : l[i]? = some x) : l.set i x = l := by
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp h
  exact List.set_getElem_self hi

end Simuliris.Stdpp
