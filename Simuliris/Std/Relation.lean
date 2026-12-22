/-
Copyright (c) std++ developers and contributors
Released under the BSD 3-Clause license as described in third_party/stdpp/LICENSE.
Adapted from stdpp/relations.v:132–163 at 4bfcd9aa.
-/
module

public import Iris.Std.Relation

@[expose] public section

namespace Simuliris.Stdpp

variable {A B : Type _} (R : A → A → Prop)

theorem rtc_congruence (f : A → B) (R' : B → B → Prop) (x y : A)
    (hf : ∀ a b, R a b → R' (f a) (f b)) (h : FromMathlib.Relation.ReflTransGen R x y) :
    FromMathlib.Relation.ReflTransGen R' (f x) (f y) := by
  induction h using FromMathlib.Relation.ReflTransGen.head_induction_on with
  | refl => exact .refl
  | head hs _ ih => exact .head (hf _ _ hs) ih

theorem nsteps_once_inv (x y : A) (h : Relation.Iterate R 1 x y) : R x y := by
  cases h with
  | tail _ h hr => cases h; exact hr

theorem nsteps_congruence (f : A → B) (R' : B → B → Prop) (n : Nat) (x y : A)
    (hf : ∀ a b, R a b → R' (f a) (f b)) (h : Relation.Iterate R n x y) :
    Relation.Iterate R' n (f x) (f y) := by
  induction h using Relation.Iterate.head_induction_on with
  | rfl => exact .rfl _
  | head c hs _ ih => exact .head (hf _ _ hs) ih

end Simuliris.Stdpp
