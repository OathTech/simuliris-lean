/-
Copyright (c) std++ developers and contributors
Released under the BSD 3-Clause license as described in third_party/stdpp/LICENSE.
Adapted from stdpp/countable.v:337–404 at 4bfcd9aa.
-/
module

public import Simuliris.Std.Countable

@[expose] public section

namespace Simuliris.Stdpp

inductive GenTree (T : Type) where
  | leaf (x : T)
  | node (tag : Nat) (ts : List (GenTree T))

namespace GenTree
variable {T : Type}

abbrev Token (T : Type) := (Nat × Nat) ⊕ T

mutual

def toList : GenTree T → List (Token T)
  | .leaf x => [.inr x]
  | .node n ts => childrenToList ts ++ [.inl (ts.length, n)]

def childrenToList : List (GenTree T) → List (Token T)
  | [] => []
  | t :: ts => toList t ++ childrenToList ts

end

theorem childrenToList_eq_flatMap (ts : List (GenTree T)) :
    childrenToList ts = ts.flatMap toList := by
  induction ts with
  | nil => rfl
  | cons _ _ ih => rw [childrenToList, List.flatMap_cons, ih]

def ofList (k : List (GenTree T)) : List (Token T) → Option (GenTree T)
  | [] => k.head?
  | .inr x :: l => ofList (.leaf x :: k) l
  | .inl (len, n) :: l => ofList (.node n (k.take len).reverse :: k.drop len) l

mutual

theorem of_toList (k : List (GenTree T)) (l : List (Token T)) (t : GenTree T) :
    ofList k (toList t ++ l) = ofList (t :: k) l := by
  cases t with
  | leaf => rfl
  | node n ts =>
    rw [toList, List.append_assoc, of_childrenToList, List.singleton_append, ofList]
    have hlen : ts.reverse.length = ts.length := List.length_reverse
    rw [← hlen, List.take_left, List.drop_left, List.reverse_reverse]

theorem of_childrenToList (k : List (GenTree T)) (l : List (Token T)) (ts : List (GenTree T)) :
    ofList k (childrenToList ts ++ l) = ofList (ts.reverse ++ k) l := by
  cases ts with
  | nil => rfl
  | cons t ts =>
    rw [childrenToList, List.append_assoc, of_toList, of_childrenToList,
      List.reverse_cons, List.append_assoc, List.singleton_append]

end

instance [Pos.Countable T] : Pos.Countable (GenTree T) :=
  .ofPartialInverse toList (ofList []) fun t => by
    simpa [ofList] using of_toList [] [] t

end GenTree
end Simuliris.Stdpp
