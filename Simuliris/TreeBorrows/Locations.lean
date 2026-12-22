/-
Copyright (c) Iris developers and Simuliris developers
Released under the BSD 3-Clause license as described in LICENSE.
Port of simuliris/theories/tree_borrows/locations.v at 669e5f6.
-/
module

public import Simuliris.Std.InfiniteInt
public import Simuliris.Std.ProdOrder
public import Iris.Std.RocqPorting

@[expose] public section

namespace Simuliris.TreeBorrows
open Stdpp

@[rocq_alias simuliris.tree_borrows.locations.block]
abbrev Block := Pos

@[rocq_alias simuliris.tree_borrows.locations.loc']
abbrev Loc' := Int

@[rocq_alias simuliris.tree_borrows.locations.loc]
abbrev Loc := Block × Loc'

@[rocq_alias simuliris.tree_borrows.locations.range']
abbrev Range' := Loc' × Nat

@[rocq_alias simuliris.tree_borrows.locations.range]
abbrev Range := Block × Range'

@[scoped instance, rocq_alias simuliris.tree_borrows.locations.loc_eq_decision]
opaque locEqDecision : DecidableEq Loc := inferInstanceAs (DecidableEq (Block × Int))

@[rocq_alias simuliris.tree_borrows.locations.loc_inhabited]
scoped instance locInhabited : Inhabited Loc := ⟨(.xH, 0)⟩

@[scoped instance, rocq_alias simuliris.tree_borrows.locations.loc_countable]
opaque locCountable : Pos.Countable Loc :=
  .ofLeftInverse (B := Block × Int) id (fun l => (l.1, l.2)) (fun _ => rfl)

@[rocq_alias simuliris.tree_borrows.locations.loc_infinite]
scoped instance locInfinite : Infinite Loc :=
  letI : Inhabited Block := ⟨.xH⟩
  letI : Infinite (Block × Int) := prodInfiniteR
  injInfinite (fun l : Block × Int => (l.1, l.2)) some (fun _ => rfl)

@[rocq_alias simuliris.tree_borrows.locations.shift_loc]
def shiftLoc (l : Loc) (z : Int) : Loc := (l.1, l.2 + z)

scoped infixl:65 " +ₗ " => shiftLoc

@[rocq_alias simuliris.tree_borrows.locations.shift_loc_assoc]
theorem shiftLoc_assoc (l : Loc) (n n' : Int) : l +ₗ n +ₗ n' = l +ₗ (n + n') := by
  simp [shiftLoc, Int.add_assoc]

@[simp, rocq_alias simuliris.tree_borrows.locations.shift_loc_0]
theorem shiftLoc_zero (l : Loc) : l +ₗ 0 = l := by
  cases l
  simp [shiftLoc]

@[rocq_alias simuliris.tree_borrows.locations.shift_loc_assoc_nat]
theorem shiftLoc_assoc_nat (l : Loc) (n n' : Nat) :
    l +ₗ n +ₗ n' = l +ₗ ((n + n' : Nat) : Int) := by
  simp [shiftLoc, Int.add_assoc]

@[rocq_alias simuliris.tree_borrows.locations.shift_loc_0_nat]
theorem shiftLoc_zero_nat (l : Loc) : l +ₗ ((0 : Nat) : Int) = l := by
  cases l
  simp [shiftLoc]

@[rocq_alias simuliris.tree_borrows.locations.shift_loc_inj]
theorem shiftLoc_inj (l : Loc) : Function.Injective (shiftLoc l) := by
  rintro n n' h
  exact Int.add_left_cancel (Prod.mk.inj h).2

@[simp, rocq_alias simuliris.tree_borrows.locations.shift_loc_block]
theorem shiftLoc_block (l : Loc) (n : Int) : (l +ₗ n).1 = l.1 := rfl

end Simuliris.TreeBorrows
