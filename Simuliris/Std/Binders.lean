/-
Copyright (c) std++ developers and contributors
Released under the BSD 3-Clause license as described in third_party/stdpp/LICENSE.
Adapted from stdpp/binders.v at 4bfcd9aa.
-/
module

public import Simuliris.Std.FiniteMap
public import Simuliris.Std.Countable

@[expose] public section

namespace Simuliris
open GMap

inductive Binder where
  | anon
  | named (s : Ident)
  deriving DecidableEq, Repr

instance : Coe Ident Binder := ⟨Binder.named⟩
scoped notation "<>" => Binder.anon

instance : Inhabited Binder := ⟨.anon⟩
instance : Pos.Countable Binder :=
  .ofLeftInverse (B := Option Ident) (fun b => match b with | .anon => none | .named x => some x)
    (fun o => o.elim .anon .named) (fun b => by cases b <;> rfl)

def binderList : Binder → List Ident
  | .anon => []
  | .named x => [x]

variable {A : Type _}

def binderDelete (b : Binder) (m : GMap Ident A) : GMap Ident A :=
  match b with
  | .anon => m
  | .named x => m.erase x

def binderInsert (b : Binder) (x : A) (m : GMap Ident A) : GMap Ident A :=
  match b with
  | .anon => m
  | .named s => m.insert s x

@[simp] theorem binderDelete_empty (b : Binder) : binderDelete b (∅ : GMap Ident A) = ∅ := by
  cases b <;> simp [binderDelete]

theorem lookup_binderDelete_none (m : GMap Ident A) (b : Binder) (s : Ident) :
    (binderDelete b m)[s]? = none ↔ b = .named s ∨ m[s]? = none := by
  cases b with
  | anon => simp [binderDelete]
  | named t =>
    by_cases h : s = t
    · subst s
      simp [binderDelete]
    · rw [binderDelete, GMap.lookup_erase_ne h]
      simp [Ne.symm h]

theorem binderDelete_insert (b : Binder) (s : Ident) (x : A) (m : GMap Ident A)
    (h : b ≠ .named s) : binderDelete b (m.insert s x) = (binderDelete b m).insert s x := by
  cases b with
  | anon => rfl
  | named t => exact GMap.erase_insert_ne m s t x (fun he => h (congrArg Binder.named he.symm))

theorem binderInsert_fmap {B : Type _} (f : A → B) (x : A) (b : Binder) (m : GMap Ident A) :
    fmap f (binderInsert b x m) = binderInsert b (f x) (fmap f m) := by
  cases b with
  | anon => rfl
  | named s => exact fmap_insert f m s x

theorem binderDelete_erase (b : Binder) (s : Ident) (m : GMap Ident A) :
    binderDelete b (m.erase s) = (binderDelete b m).erase s := by
  cases b with
  | anon => rfl
  | named t => exact GMap.erase_erase m s t

theorem binderDelete_union (b : Binder) (m n : GMap Ident A) :
    binderDelete b (m ∪ₘ n) = binderDelete b m ∪ₘ binderDelete b n := by
  cases b with
  | anon => rfl
  | named t => exact GMap.erase_union m n t

end Simuliris
