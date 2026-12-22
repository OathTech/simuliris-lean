/-
Copyright (c) std++ developers and contributors
Released under the BSD 3-Clause license as described in third_party/stdpp/LICENSE.
-/
module

public import Simuliris.Std.StringCode

/-! Countable types used for map keys and heap metadata. Use the supplied inverse for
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

namespace Simuliris.Stdpp.FoldCode

-- stdpp/countable.v:176–199, interleaving the two components' bits.
def prodEncodeFst : Pos → Pos
  | .xH => .xH
  | .xO p => .xO (.xO (prodEncodeFst p))
  | .xI p => .xI (.xO (prodEncodeFst p))

def prodEncodeSnd : Pos → Pos
  | .xH => .xO .xH
  | .xO p => .xO (.xO (prodEncodeSnd p))
  | .xI p => .xO (.xI (prodEncodeSnd p))

def prodEncode : Pos → Pos → Pos
  | .xH, .xH => .xI .xH
  | .xO p, .xH => .xO (.xI (prodEncodeFst p))
  | .xI p, .xH => .xI (.xI (prodEncodeFst p))
  | .xH, .xO q => .xI (.xO (prodEncodeSnd q))
  | .xH, .xI q => .xI (.xI (prodEncodeSnd q))
  | .xO p, .xO q => .xO (.xO (prodEncode p q))
  | .xO p, .xI q => .xO (.xI (prodEncode p q))
  | .xI p, .xO q => .xI (.xO (prodEncode p q))
  | .xI p, .xI q => .xI (.xI (prodEncode p q))

-- The two projections in stdpp/countable.v:200–236, evaluated together.
def prodDecode : Pos → Option Pos × Option Pos
  | .xH => (some .xH, none)
  | .xO .xH => (none, some .xH)
  | .xI .xH => (some .xH, some .xH)
  | .xO (.xO p) => ((prodDecode p).1.map .xO, (prodDecode p).2.map .xO)
  | .xI (.xO p) => (some ((prodDecode p).1.elim .xH .xI), (prodDecode p).2.map .xO)
  | .xO (.xI p) => ((prodDecode p).1.map .xO, some ((prodDecode p).2.elim .xH .xI))
  | .xI (.xI p) => (some ((prodDecode p).1.elim .xH .xI), some ((prodDecode p).2.elim .xH .xI))

theorem prodDecode_encode (p q : Pos) :
    prodDecode (prodEncode p q) = (some p, some q) := by
  have fst (r : Pos) : prodDecode (prodEncodeFst r) = (some r, none) := by
    induction r <;> simp [prodEncodeFst, prodDecode, *]
  have snd (r : Pos) : prodDecode (prodEncodeSnd r) = (none, some r) := by
    induction r <;> simp [prodEncodeSnd, prodDecode, *]
  induction p generalizing q <;> cases q <;> simp [prodEncode, prodDecode, *]

end Simuliris.Stdpp.FoldCode

namespace Simuliris
open Pos Pos.Countable Stdpp.FoldCode

-- The positive code itself is observable via metaAt_unseal. Use the
-- stdpp instances only in Simuliris scope, including for nested payloads.
scoped instance : Countable Bool where
  encode b := if b then .xH else .xO .xH
  decode p := some (decide (p = .xH))
  decode_encode b := by cases b <;> rfl

scoped instance : Countable Int where
  encode
    | .ofNat 0 => .xH
    | .ofNat (n + 1) => .xO (Pos.ofNat n)
    | .negSucc n => .xI (Pos.ofNat n)
  decode
    | .xH => some 0
    | .xO p => some (.ofNat p.toNat)
    | .xI p => some (.negSucc (p.toNat - 1))
  decode_encode x := by rcases x with ⟨_ | n⟩ | ⟨n⟩ <;> simp [toNat_ofNat]

scoped instance : Countable UInt8 where
  encode a := Stdpp.Strings.stringToPos [a]
  decode p := (Stdpp.Strings.posToString p).head?
  decode_encode a := by rw [Stdpp.Strings.posToString_stringToPos]; rfl

-- Ident abbreviates List UInt8. The generic list instance is still
-- available explicitly for a Rocq list of individual ASCII characters.
scoped instance : Countable (List UInt8) where
  encode := Stdpp.Strings.stringToPos
  decode p := some (Stdpp.Strings.posToString p)
  decode_encode s := congrArg some (Stdpp.Strings.posToString_stringToPos s)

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
  encode x := prodEncode (encode x.1) (encode x.2)
  decode p := do
    let (a, b) := prodDecode p
    return (← a.bind decode, ← b.bind decode)
  decode_encode x := by simp [prodDecode_encode, decode_encode]

/-- Decode the tag used by stdpp/countable.v:154–161. A one denotes
`none`, and any other positive is the successor of a payload code. -/
def Stdpp.pred? : Pos → Option Pos
  | .xH => none
  | .xI p => some (.xO p)
  | .xO p => some ((Stdpp.pred? p).elim .xH .xI)

theorem Stdpp.pred?_succ (p : Pos) : Stdpp.pred? p.succ = some p := by
  induction p <;> simp [Pos.succ, Stdpp.pred?, *]

scoped instance [Countable A] : Countable (Option A) where
  encode
    | none => .xH
    | some x => (encode x).succ
  decode p := match Stdpp.pred? p with
    | none => some none
    | some q => (decode q : Option A).map some
  decode_encode x := by
    cases x with
    | none => rfl
    | some x => simp [Stdpp.pred?_succ, decode_encode]

end Simuliris
