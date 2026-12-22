/-
Copyright (c) std++ developers and contributors
Released under the BSD 3-Clause license as described in third_party/stdpp/LICENSE.
-/
module

public import Iris.Std.Positives

public import Iris.Std.GenSets

/-! The fresh-element laws of stdpp/base.v and infinite.v at 4bfcd9aa. -/

@[expose] public section

namespace InfiniteType

/-- Transfer the injective enumeration through an embedding with a partial inverse. -/
@[instance_reducible] def ofPartialInverse {A B : Type _} [InfiniteType A] (f : A → B) (g : B → Option A)
    (h : ∀ a, g (f a) = some a) : InfiniteType B where
  enum n := f (enum n)
  enum_inj n m he := by
    have he' := congrArg g he
    rw [h, h] at he'
    exact enum_inj n m (Option.some.inj he')

end InfiniteType

namespace Simuliris.Stdpp

open Iris.Std (FiniteSet LawfulFiniteSet)

class Infinite (A : Type _) extends InfiniteType A where
  fresh : List A → A
  is_fresh (xs) : fresh xs ∉ xs
  fresh_perm {xs ys} : xs.Perm ys → fresh xs = fresh ys

variable {A B : Type _}

/-- stdpp's `inj_infinite` uses an explicit partial inverse. -/
@[instance_reducible] def injInfinite [Infinite A] (f : A → B) (g : B → Option A)
    (h : ∀ a, g (f a) = some a) : Infinite B where
  toInfiniteType := .ofPartialInverse f g h
  fresh xs := f (Infinite.fresh (xs.filterMap g))
  is_fresh xs hm := Infinite.is_fresh (xs.filterMap g) (List.mem_filterMap.mpr ⟨_, hm, h _⟩)
  fresh_perm hp := congrArg f (Infinite.fresh_perm (hp.filterMap g))

/-- stdpp's `max_infinite` uses a strictly increasing bound with commuting updates. -/
@[instance_reducible] def maxInfinite [InfiniteType A] (f : A → A → A) (a : A) (lt : A → A → Prop)
    (hirr : ∀ x, ¬ lt x x) (h₁ : ∀ x y, lt x (f x y))
    (h₂ : ∀ x x' y, lt x x' → lt x (f y x'))
    (hc : ∀ x x' y, f x (f x' y) = f x' (f x y)) : Infinite A where
  toInfiniteType := inferInstance
  fresh := List.foldr f a
  is_fresh xs := by
    have h : ∀ (ys : List A) x, x ∈ ys → lt x (ys.foldr f a) := by
      intro ys x hx
      induction hx with
      | head => exact h₁ _ _
      | tail _ _ ih => exact h₂ _ _ _ ih
    exact fun hm => hirr _ (h xs _ hm)
  fresh_perm hp := hp.foldr_eq' (fun x _ y _ z => hc y x z) a

def posBound (x y : Pos) := if x.succ.toNat ≤ y.toNat then y else x.succ

theorem posBound_toNat (x y : Pos) :
    (posBound x y).toNat = max (x.toNat + 1) y.toNat := by
  unfold posBound
  rw [Pos.toNat_succ]
  split
  · omega
  · rw [Pos.toNat_succ]
    omega

instance : Infinite Pos :=
  maxInfinite posBound .xH (fun x y => x.toNat < y.toNat)
    (fun _ => Nat.lt_irrefl _)
    (fun x y => by rw [posBound_toNat]; omega)
    (fun x x' y h => by rw [posBound_toNat]; omega)
    (fun x x' y => by
      apply Pos.Pos_toNat_inj
      simp only [posBound_toNat]
      exact Nat.max_left_comm _ _ _)

instance [Infinite A] [Inhabited B] : Infinite (A × B) :=
  injInfinite (fun a : A => (a, default)) (fun x => some x.1) (fun _ => rfl)

/-- stdpp's `prod_infinite_r` at infinite.v:136–137. Select this explicitly
when the product also admits freshness in its first component. -/
@[instance_reducible] def prodInfiniteR [Inhabited A] [Infinite B] : Infinite (A × B) :=
  injInfinite (fun b : B => (default, b)) (fun x => some x.2) (fun _ => rfl)

def fresh {S : Type _} [LawfulFiniteSet S A] [Infinite A] (s : S) : A :=
  Infinite.fresh (FiniteSet.toList s)

theorem is_fresh {S : Type _} [LawfulFiniteSet S A] [Infinite A] (s : S) : fresh s ∉ s :=
  fun h => Infinite.is_fresh (FiniteSet.toList s) (LawfulFiniteSet.mem_toList.mpr h)

end Simuliris.Stdpp
