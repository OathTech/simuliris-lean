/-
Copyright (c) std++ developers and contributors
Released under the BSD 3-Clause license as described in third_party/stdpp/LICENSE.
Adapted from stdpp/list_relations.v at 4bfcd9aa.
-/
module

public import Batteries.Data.List.Perm

/-! Equivalence of stdpp multiset inclusion and Batteries subpermutation,
and the lookup and replacement rules needed for thread pools. -/

@[expose] public section

open List

variable {α : Type _}

namespace Simuliris.Stdpp

/-- The generating rules at stdpp/list_relations.v:56–61. -/
inductive Submseteq : List α → List α → Prop where
  | nil : Submseteq [] []
  | skip (x : α) {l₁ l₂} : Submseteq l₁ l₂ → Submseteq (x :: l₁) (x :: l₂)
  | swap (x y : α) (l) : Submseteq (y :: x :: l) (x :: y :: l)
  | cons (x : α) {l₁ l₂} : Submseteq l₁ l₂ → Submseteq l₁ (x :: l₂)
  | trans {l₁ l₂ l₃} : Submseteq l₁ l₂ → Submseteq l₂ l₃ → Submseteq l₁ l₃

theorem Submseteq.of_perm {l₁ l₂ : List α} (h : l₁ ~ l₂) : Submseteq l₁ l₂ := by
  induction h with
  | nil => exact .nil
  | cons x _ ih => exact .skip x ih
  | swap x y l => exact .swap x y l
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂

theorem Submseteq.of_sublist {l₁ l₂ : List α} (h : l₁ <+ l₂) : Submseteq l₁ l₂ := by
  induction h with
  | slnil => exact .nil
  | cons x _ ih => exact .cons x ih
  | cons_cons x _ ih => exact .skip x ih

theorem submseteq_iff_subperm {l₁ l₂ : List α} : Submseteq l₁ l₂ ↔ l₁ <+~ l₂ := by
  constructor
  · intro h
    induction h with
    | nil => exact .refl _
    | skip x _ ih => exact (subperm_cons x).mpr ih
    | swap x y l => exact (Perm.swap x y l).subperm
    | cons x _ ih => exact ih.cons_right x
    | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  · rintro ⟨_, hp, hs⟩
    exact .trans (.of_perm hp.symm) (.of_sublist hs)

end Simuliris.Stdpp

namespace List.Subperm

variable {xs ys : List α} {i j : Nat} {x : α}

/-- stdpp's `lookup_submseteq`. -/
theorem lookup (h : xs <+~ ys) (hx : xs[i]? = some x) : ∃ j : Nat, ys[j]? = some x :=
  mem_iff_getElem?.mp (h.subset (mem_of_getElem? hx))

private theorem perm_lookup (hi : i < xs.length) (he : xs[i] = x) :
    xs ~ x :: (xs.take i ++ xs.drop (i+1)) := by
  have hp := perm_middle (l₁ := xs.take i) (a := x) (l₂ := xs.drop (i+1))
  rw [← he, ← drop_eq_getElem_cons hi, take_append_drop, he] at hp
  exact hp

/-- stdpp's `submseteq_insert`. Bring the occurrences to the front,
cancel the common head, then put back the new head. -/
theorem set (h : xs <+~ ys) (hx : xs[i]? = some x) (hy : ys[j]? = some x) (y : α) :
    xs.set i y <+~ ys.set j y := by
  obtain ⟨hi, hxi⟩ := getElem?_eq_some_iff.mp hx
  obtain ⟨hj, hyj⟩ := getElem?_eq_some_iff.mp hy
  have px := perm_lookup hi hxi
  have py := perm_lookup hj hyj
  rw [set_eq_take_append_cons_drop, ite_eq_left hi, set_eq_take_append_cons_drop,
    ite_eq_left hj, perm_middle.subperm_right, perm_middle.subperm_left, subperm_cons]
  exact (subperm_cons x).mp (py.subperm_left.mp (px.subperm_right.mp h))

end List.Subperm
