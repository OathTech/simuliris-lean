/-
Copyright (c) Iris developers and Simuliris developers
Released under the BSD 3-Clause license as described in LICENSE.
Port of simuliris/theories/simulang/locations.v at 669e5f6.
-/
module

public import Simuliris.Std.Countable
public import Simuliris.Std.InfiniteInt
public import Simuliris.Std.FiniteMap
public import Simuliris.SimuLang.Base

@[expose] public section

namespace Simuliris.SimuLang
open Stdpp

@[rocq_alias simuliris.simulang.locations.dyn_block]
abbrev DynBlock := Pos

@[rocq_alias simuliris.simulang.locations.block]
inductive Block where
  | dyn (b : DynBlock)
  | global (name : Ident)
  deriving Repr

attribute [rocq_alias simuliris.simulang.locations.DynBlock] Block.dyn
attribute [rocq_alias simuliris.simulang.locations.GlobalBlock] Block.global

@[rocq_alias simuliris.simulang.locations.loc]
structure Loc where
  block : Block
  idx : Int
  deriving Repr

attribute [rocq_alias simuliris.simulang.locations.Loc] Loc.mk
attribute [rocq_alias simuliris.simulang.locations.loc_block] Loc.block
attribute [rocq_alias simuliris.simulang.locations.loc_idx] Loc.idx

@[instance, rocq_alias simuliris.simulang.locations.block_eq_decision]
opaque instDecidableEqBlock : DecidableEq Block := by
  intro x y
  cases x <;> cases y <;> simp <;> infer_instance

@[instance, rocq_alias simuliris.simulang.locations.loc_eq_decision]
opaque instDecidableEqLoc : DecidableEq Loc := by
  intro x y
  cases x
  cases y
  simp
  infer_instance

@[rocq_alias simuliris.simulang.locations.block_inhabited]
instance blockInhabited : Inhabited Block := ⟨.dyn .xH⟩

@[rocq_alias simuliris.simulang.locations.loc_inhabited]
instance locInhabited : Inhabited Loc := ⟨⟨default, 0⟩⟩

@[instance, rocq_alias simuliris.simulang.locations.block_countable]
opaque blockCountable : Pos.Countable Block :=
  .ofLeftInverse (B := DynBlock ⊕ Ident)
    (fun b => match b with | .dyn i => .inl i | .global n => .inr n)
    (Sum.elim Block.dyn Block.global)
    (fun b => by cases b <;> rfl)

@[instance, rocq_alias simuliris.simulang.locations.loc_countable]
opaque locCountable : Pos.Countable Loc :=
  .ofLeftInverse (fun l => (l.block, l.idx)) (fun x => ⟨x.1, x.2⟩) (fun _ => rfl)

@[rocq_alias simuliris.simulang.locations.block_infinite]
instance blockInfinite : Infinite Block :=
  injInfinite Block.dyn (fun b => match b with | .dyn i => some i | .global _ => none)
    (fun _ => rfl)

@[rocq_alias simuliris.simulang.locations.loc_infinite]
instance locInfinite : Infinite Loc :=
  letI : Infinite (Block × Int) := prodInfiniteR
  injInfinite (fun x : Block × Int => Loc.mk x.1 x.2) (fun l => some (l.block, l.idx))
    (fun _ => rfl)

-- Extensional finite trees compare keys by their countability codes.
instance : Ord Block := Pos.Countable.ord Block
instance : Std.TransOrd Block := Pos.Countable.transOrd Block
instance : Std.LawfulEqOrd Block := Pos.Countable.lawfulEqOrd Block
instance : Ord Loc := Pos.Countable.ord Loc
instance : Std.TransOrd Loc := Pos.Countable.transOrd Loc
instance : Std.LawfulEqOrd Loc := Pos.Countable.lawfulEqOrd Loc

@[rocq_alias simuliris.simulang.locations.block_is_dyn]
def blockIsDyn : Block → Bool
  | .dyn _ => true
  | .global _ => false

@[rocq_alias simuliris.simulang.locations.block_is_global]
def blockIsGlobal : Block → Bool
  | .global _ => true
  | .dyn _ => false

@[rocq_alias simuliris.simulang.locations.dyn_loc]
def dynLoc (b : DynBlock) : Loc := ⟨.dyn b, 0⟩

@[rocq_alias simuliris.simulang.locations.global_loc]
def globalLoc (n : Ident) : Loc := ⟨.global n, 0⟩

@[rocq_alias simuliris.simulang.locations.dyn_loc_inj]
theorem dynLoc_inj : Function.Injective dynLoc := by
  intro i j h
  exact Block.dyn.inj (Loc.mk.inj h).1

@[rocq_alias simuliris.simulang.locations.global_loc_inj]
theorem globalLoc_inj : Function.Injective globalLoc := by
  intro i j h
  exact Block.global.inj (Loc.mk.inj h).1

@[rocq_alias simuliris.simulang.locations.loc_add]
def locAdd (l : Loc) (off : Int) : Loc := ⟨l.block, l.idx + off⟩

scoped infixl:65 " +ₗ " => locAdd

@[rocq_alias simuliris.simulang.locations.loc_add_assoc]
theorem locAdd_assoc (l : Loc) (i j : Int) : l +ₗ i +ₗ j = l +ₗ (i + j) := by
  cases l
  simp [locAdd, Int.add_assoc]

@[simp, rocq_alias simuliris.simulang.locations.loc_add_0]
theorem locAdd_zero (l : Loc) : l +ₗ 0 = l := by
  cases l
  simp [locAdd]

@[simp, rocq_alias simuliris.simulang.locations.loc_add_block]
theorem locAdd_block (l : Loc) (n : Int) : (l +ₗ n).block = l.block := rfl

@[rocq_alias simuliris.simulang.locations.loc_add_inj]
theorem locAdd_inj (l : Loc) : Function.Injective (locAdd l) := by
  intro i j h
  exact Int.add_left_cancel (Loc.mk.inj h).2

@[rocq_alias simuliris.simulang.locations.loc_eta]
theorem loc_eta (l : Loc) : Loc.mk l.block l.idx = l := rfl

@[rocq_alias simuliris.simulang.locations.Loc_add]
theorem mk_locAdd (b : Block) (i : Int) : Loc.mk b 0 +ₗ i = Loc.mk b i := by
  simp [locAdd]

end Simuliris.SimuLang
