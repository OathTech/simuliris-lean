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

/-- Total lookup uses the type's default value past the end of the list. -/
def listLookupTotal (l : List A) (i : Nat) : A := l[i]?.getD default

scoped infixl:75 " !!! " => listLookupTotal

theorem list_lookup_total_correct (l : List A) (i : Nat) (x : A) (h : l[i]? = some x) :
    l !!! i = x := by
  rw [listLookupTotal, h]
  rfl

theorem list_lookup_total_of_lt {l : List A} {i : Nat} (h : i < l.length) :
    l[i]? = some (l !!! i) := by
  rw [listLookupTotal, List.getElem?_eq_getElem h]
  rfl

end Simuliris.Stdpp
