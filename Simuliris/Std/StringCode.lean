/-
Copyright (c) std++ developers and contributors
Released under the BSD 3-Clause license as described in third_party/stdpp/LICENSE.
Adapted from stdpp/strings.v:36–95,131–135 at 4bfcd9aa.
-/
module

public import Iris.Std.Positives

/-! The stdpp code of a string, shared by heap metadata and finite set
enumeration. A Rocq string is a list of bytes, including invalid UTF-8. -/

@[expose] public section

namespace Simuliris.Stdpp.Strings

def pushBit (b : Bool) (p : Pos) := if b then p.xI else p.xO

-- Push bit 7 first, so bit 0 of the first character is the outermost constructor.
def pushBits (a : UInt8) (p : Pos) : Nat → Pos
  | 0 => p
  | n + 1 => pushBit (a.toBitVec.getLsbD (7 - n)) (pushBits a p n)

def stringToPos : List UInt8 → Pos
  | [] => .xH
  | a :: xs => pushBits a (stringToPos xs) 8

def bits : Pos → List Bool
  | .xH => []
  | .xO p => false :: bits p
  | .xI p => true :: bits p

-- As in pos_to_string, discard a final incomplete byte.
def bytes : List Bool → List UInt8
  | a :: b :: c :: d :: e :: f :: g :: h :: tail =>
      UInt8.ofBitVec (BitVec.ofBoolListLE [a, b, c, d, e, f, g, h]) :: bytes tail
  | _ => []

def posToString (p : Pos) : List UInt8 := bytes (bits p)

private theorem bits_pushBit (b : Bool) (p : Pos) :
    bits (pushBit b p) = b :: bits p := by cases b <;> rfl

theorem posToString_pushBits (a : UInt8) (p : Pos) :
    posToString (pushBits a p 8) = a :: posToString p := by
  simp only [posToString, pushBits, bits_pushBit, bytes, List.cons.injEq, and_true]
  apply UInt8.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [UInt8.toBitVec_ofBitVec, BitVec.getLsbD_ofBoolListLE]
  rcases i with _ | _ | _ | _ | _ | _ | _ | _ | i <;> first | rfl | omega

theorem posToString_stringToPos (s : List UInt8) : posToString (stringToPos s) = s := by
  induction s with
  | nil => rfl
  | cons a s ih => rw [stringToPos, posToString_pushBits, ih]

theorem stringToPos_inj : Function.Injective stringToPos :=
  Function.LeftInverse.injective posToString_stringToPos

end Simuliris.Stdpp.Strings
