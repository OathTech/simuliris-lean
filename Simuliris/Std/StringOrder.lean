/-
Copyright (c) std++ developers and contributors
Released under the BSD 3-Clause license as described in third_party/stdpp/LICENSE.
-/
module

public import Simuliris.Std.FoldOrder

/-! The order of `elements` on a stdpp `gset string`, used by both borrow
proof modes. Identifiers are byte lists, including non-UTF-8 strings.
See stdpp/strings.v:36–50,131–135 and mapset.v:35–36. -/

@[expose] public section

namespace Simuliris.Stdpp.Strings
open FoldCode

-- Tactics cannot unfold List.mergeSort through Lean's module boundary.
-- Reduce small sets by insertion and relate that computation to enumerate.
def insert (a : Ident) : List Ident → List Ident
  | [] => [a]
  | x :: xs =>
    if before (stringToPos a) (stringToPos x) then a :: x :: xs else x :: insert a xs

private theorem insert_eq (a : Ident) (l : List Ident) :
    insert a (enumerate stringToPos l) = enumerate stringToPos (a :: l) := by
  let le := fun a b => before (stringToPos a) (stringToPos b)
  have ht : ∀ x y z, le x y → le y z → le x z := fun _ _ _ => before_trans _ _ _
  have hc : ∀ x y, le x y || le y x := fun _ _ => before_total _ _
  obtain ⟨l₁, l₂, he, he', h₁⟩ := List.mergeSort_cons ht hc a l
  have ho := List.pairwise_mergeSort ht hc (a :: l)
  rw [he, List.pairwise_append] at ho
  have h₂ := (List.pairwise_cons.mp ho.2.1).1
  unfold enumerate
  rw [he, he']
  clear he he' ho
  induction l₁ with
  | nil =>
    cases l₂ with
    | nil => rfl
    | cons y ys =>
      have h : before (stringToPos a) (stringToPos y) := h₂ y (.head _)
      simp [insert, h]
  | cons x xs ih =>
    have h : before (stringToPos a) (stringToPos x) = false := by
      simpa only [Bool.not_eq_true'] using h₁ x (.head _)
    simp [insert, h, ih (fun y hy => h₁ y (.tail _ hy))]

def elements (s : GSet Ident) : List Ident := s.toList.foldr insert []

theorem elements_eq (s : GSet Ident) :
    elements s = enumerate stringToPos s.toList := by
  unfold elements
  induction s.toList with
  | nil => simp [enumerate]
  | cons a l ih => rw [List.foldr_cons, ih, insert_eq]

theorem elements_traversal (s : GSet Ident) :
    Traversal ((elements s).map stringToPos) := by
  rw [elements_eq]
  apply enumerate_traversal
  rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
  have hd : s.toList.Nodup := Iris.Std.LawfulFiniteSet.toList_nodup (m := s)
  exact (List.nodup_iff_pairwise_ne.mp hd).imp fun h e => h (stringToPos_inj e)

end Simuliris.Stdpp.Strings
