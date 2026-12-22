/-
Copyright (c) std++ developers and contributors
Released under the BSD 3-Clause license as described in LICENSE.stdpp.
-/
module

public import Iris.Std.Positives

/-! Countable types used as finite map keys. Use the supplied inverse for
decoding, as in stdpp's `inj_countable` and `inj_countable'`. -/

@[expose] public section

namespace Pos.Countable

variable {A B : Type}

@[instance_reducible] def ofPartialInverse [Countable B] (f : A → B) (g : B → Option A)
    (h : ∀ x, g (f x) = some x) : Countable A where
  encode x := encode (f x)
  decode p := (decode p : Option B).bind g
  decode_encode x := by simp [decode_encode, h]

@[instance_reducible] def ofLeftInverse [Countable B] (f : A → B) (g : B → A)
    (h : Function.LeftInverse g f) : Countable A :=
  ofPartialInverse f (some ∘ g) fun x => congrArg some (h x)

/-- Transfer equality and ordering of positive codes to keys. -/
abbrev ord (A : Type) [Countable A] : Ord A := ⟨compareOn encode⟩

theorem transOrd (A : Type) [Countable A] : @Std.TransOrd A (ord A) :=
  inferInstanceAs (Std.TransCmp (compareOn (encode (A := A))))

/-- A positive encoding also works for keys above the universe of `Countable`. -/
theorem lawfulEqOrdOfInjective {A : Type _} {f : A → Pos} (hf : f.Injective) :
    @Std.LawfulEqOrd A ⟨compareOn f⟩ where
  compare_self := Std.ReflCmp.compare_self (cmp := Ord.compare (α := Pos))
  eq_of_compare h := hf (Std.LawfulEqOrd.eq_of_compare (α := Pos) h)

theorem lawfulEqOrd (A : Type) [Countable A] : @Std.LawfulEqOrd A (ord A) :=
  lawfulEqOrdOfInjective (f := encode) encode_inj

end Pos.Countable

namespace Simuliris
open Pos Pos.Countable

scoped instance : Countable UInt8 :=
  .ofLeftInverse UInt8.toNat UInt8.ofNat (fun _ => UInt8.ofNat_toNat)

scoped instance : Countable Unit where
  encode _ := .xH
  decode _ := some ()
  decode_encode _ := rfl

variable {A B : Type}

scoped instance [Countable A] [Countable B] : Countable (A ⊕ B) where
  encode
    | .inl a => .xO (encode a)
    | .inr b => .xI (encode b)
  decode
    | .xO p => (decode p : Option A).map Sum.inl
    | .xI p => (decode p : Option B).map Sum.inr
    | .xH => none
  decode_encode x := by cases x <;> simp [decode_encode]

scoped instance [Countable A] [Countable B] : Countable (A × B) where
  encode x := flatten [encode x.1, encode x.2]
  decode p := do
    let [a, b] ← unflatten p | none
    return (← decode a, ← decode b)
  decode_encode x := by simp [unflatten_flatten, decode_encode]

scoped instance [Countable A] : Countable (Option A) :=
  .ofLeftInverse (B := Unit ⊕ A) (fun x => x.elim (.inl ()) .inr)
    (Sum.elim (fun _ => none) some) (fun x => by cases x <;> rfl)

end Simuliris
