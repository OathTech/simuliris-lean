/-
Copyright (c) Iris developers and Simuliris developers
Released under the BSD 3-Clause license as described in LICENSE.
Port of simuliris/theories/logic/satisfiable.v at 669e5f6.
-/
module

public import Iris.Instances.UPred
public import Iris.ProofMode

@[expose] public section

namespace Simuliris
open Iris Iris.BI

section Satisfiable
universe u
variable {PROP : Type u} [BI PROP] [BIUpdate PROP]
local bi PROP

/-- External satisfiability of a BI assertion. Affinity is used by the derived rules. -/
@[rocq_alias simuliris.logic.satisfiable.Satisfiable]
class Satisfiable (sat : PROP → Prop) : Prop where
  sat_mono (P Q : PROP) : (P ⊢ Q) → sat P → sat Q
  sat_elim (φ : Prop) : sat iprop(⌜φ⌝) → φ
  sat_bupd (P : PROP) : sat iprop(|==> P) → sat P
  sat_exists {X : Type u} (Φ : X → PROP) : sat iprop(∃ x, Φ x) → ∃ x, sat (Φ x)

attribute [rocq_alias simuliris.logic.satisfiable.Build_Satisfiable] Satisfiable.mk
attribute [rocq_alias simuliris.logic.satisfiable.sat_mono] Satisfiable.sat_mono
attribute [rocq_alias simuliris.logic.satisfiable.sat_elim] Satisfiable.sat_elim
attribute [rocq_alias simuliris.logic.satisfiable.sat_bupd] Satisfiable.sat_bupd
attribute [rocq_alias simuliris.logic.satisfiable.sat_exists] Satisfiable.sat_exists

export Satisfiable (sat_mono sat_elim sat_bupd)

/-- Iris-Lean quantifies over the image of a family. This makes the class field
at the carrier universe sufficient for extracting witnesses in any universe. -/
theorem sat_exists {sat : PROP → Prop} [Satisfiable sat] {X : Sort _} (Φ : X → PROP)
    (h : sat iprop(∃ x, Φ x)) : ∃ x, sat (Φ x) := by
  let Image := {P : PROP // ∃ x, Φ x = P}
  have h' : sat iprop(∃ p : Image, p.val) :=
    sat_mono _ _ (exists_elim fun x => exists_intro (Ψ := @Subtype.val PROP _) (⟨Φ x, x, rfl⟩ : Image)) h
  obtain ⟨⟨p, x, rfl⟩, hp⟩ := Satisfiable.sat_exists (fun p : Image => p.val) h'
  exact ⟨x, hp⟩

section DerivedLemmas
-- The source retains affinity on all derived lemmas via Default Proof Using "Type*".

@[rocq_alias simuliris.logic.satisfiable.sat_if]
theorem sat_if [BIAffine PROP] {sat : PROP → Prop} [Satisfiable sat]
    {P Q : PROP} (h : P ⊢ Q) : sat P → sat Q :=
  sat_mono P Q h

@[rocq_alias simuliris.logic.satisfiable.sat_equiv]
theorem sat_equiv [BIAffine PROP] {sat : PROP → Prop} [Satisfiable sat]
    {P Q : PROP} (h : P = Q) : sat P ↔ sat Q :=
  ⟨sat_mono P Q h.to_bi.mp, sat_mono Q P h.to_bi.mpr⟩

@[rocq_alias simuliris.logic.satisfiable.sat_sep]
theorem sat_sep [BIAffine PROP] {sat : PROP → Prop} [Satisfiable sat]
    (P Q : PROP) (h : sat iprop(P ∗ Q)) : sat P ∧ sat Q :=
  ⟨sat_mono _ _ sep_elim_left h, sat_mono _ _ sep_elim_right h⟩

@[rocq_alias simuliris.logic.satisfiable.sat_and]
theorem sat_and [BIAffine PROP] {sat : PROP → Prop} [Satisfiable sat]
    (P Q : PROP) (h : sat iprop(P ∧ Q)) : sat P ∧ sat Q :=
  ⟨sat_mono _ _ and_elim_l h, sat_mono _ _ and_elim_r h⟩

@[rocq_alias simuliris.logic.satisfiable.sat_or]
theorem sat_or [BIAffine PROP] {sat : PROP → Prop} [Satisfiable sat]
    (P Q : PROP) (h : sat iprop(P ∨ Q)) : sat P ∨ sat Q := by
  obtain ⟨b, hb⟩ := sat_exists (fun b : Bool => if b then P else Q)
    ((sat_equiv or_exists_ite.to_eq).mp h)
  cases b
  · exact .inr hb
  · exact .inl hb

@[rocq_alias simuliris.logic.satisfiable.sat_forall]
theorem sat_forall [BIAffine PROP] {sat : PROP → Prop} [Satisfiable sat]
    {X : Sort _} (Φ : X → PROP) (x : X) : sat iprop(∀ x, Φ x) → sat (Φ x) :=
  sat_mono _ _ (forall_elim x)

@[rocq_alias simuliris.logic.satisfiable.sat_pers]
theorem sat_pers [BIAffine PROP] {sat : PROP → Prop} [Satisfiable sat]
    (P : PROP) : sat iprop(<pers> P) → sat P :=
  sat_mono _ _ persistently_elim

@[rocq_alias simuliris.logic.satisfiable.sat_intuitionistic]
theorem sat_intuitionistic [BIAffine PROP] {sat : PROP → Prop} [Satisfiable sat]
    (P : PROP) : sat iprop(□ P) → sat P :=
  sat_mono _ _ intuitionistically_elim

@[rocq_alias simuliris.logic.satisfiable.sat_impl]
theorem sat_impl [BIAffine PROP] {sat : PROP → Prop} [Satisfiable sat]
    (P Q : PROP) (hp : ⊢ P) (h : sat iprop(P → Q)) : sat Q := by
  refine sat_mono _ _ ?_ h
  iintro H
  iapply imp_elim_right
  isplit
  · iapply hp
  · iexact H

@[rocq_alias simuliris.logic.satisfiable.sat_wand]
theorem sat_wand [BIAffine PROP] {sat : PROP → Prop} [Satisfiable sat]
    (P Q : PROP) (hp : ⊢ P) (h : sat iprop(P -∗ Q)) : sat Q := by
  refine sat_mono _ _ ?_ h
  iintro H
  iapply H
  iapply hp

end DerivedLemmas

section Frame

@[rocq_alias simuliris.logic.satisfiable.sat_frame]
def satFrame {sat : PROP → Prop} (F P : PROP) := sat iprop(F ∗ P)

@[rocq_alias simuliris.logic.satisfiable.sat_frame_satisfiable]
instance satFrame_satisfiable [BIAffine PROP] {sat : PROP → Prop} [Satisfiable sat]
    (F : PROP) : Satisfiable (satFrame (sat := sat) F) where
  sat_mono _ _ h := sat_mono (sat := sat) _ _ (sep_mono_right h)
  sat_elim φ h := sat_elim φ (sat_mono _ _ sep_elim_right (sat := sat) h)
  sat_bupd _ h := sat_bupd (sat := sat) _ (sat_mono _ _ bupd_frame_left (sat := sat) h)
  sat_exists Φ h := sat_exists (sat := sat) (fun x => iprop(F ∗ Φ x))
    (sat_mono _ _ sep_exists_left.mp (sat := sat) h)

@[rocq_alias simuliris.logic.satisfiable.sat_frame_intro]
theorem sat_frame_intro [BIAffine PROP] {sat : PROP → Prop} [Satisfiable sat]
    (P F Q : PROP) (h : P ⊢ F ∗ Q) : sat P → satFrame (sat := sat) F Q :=
  sat_mono _ _ h

end Frame
end Satisfiable

section Iris
open Iris.ORA
local stepindex Nat
variable {M : Type _} [UORA M]

/-- A witness at step zero. In Iris-Lean, a resource and its validity proof
are bundled in the argument to `UPred.holds`. -/
@[rocq_alias simuliris.logic.satisfiable.isat]
def isat (P : UPred M) : Prop := ∃ x : ValidAt M 0, P.holds 0 x

theorem isat_iff (P : UPred M) :
    isat P ↔ ∃ x : M, ∃ hx : ✓{0} x, P.holds_unpacked 0 x hx :=
  ⟨fun ⟨x, h⟩ => ⟨x.val, x.property, h⟩, fun ⟨x, hx, h⟩ => ⟨⟨x, hx⟩, h⟩⟩

@[rocq_alias simuliris.logic.satisfiable.isat_satisfiable]
instance isat_satisfiable : Satisfiable (isat (M := M)) where
  sat_mono _ _ h := fun ⟨x, hp⟩ => ⟨x, h 0 x hp⟩
  sat_elim _ := fun ⟨_, h⟩ => h
  sat_bupd P := by
    rintro ⟨x, h⟩
    obtain ⟨y, hy, hp⟩ := h 0 unit (Nat.le_refl 0) (by rw [unit_right_id]; exact x.property)
    exact ⟨⟨y, validN_op_left hy⟩, hp⟩
  sat_exists Φ := by
    rintro ⟨x, p, ⟨a, rfl⟩, hp⟩
    exact ⟨a, x, hp⟩

@[rocq_alias simuliris.logic.satisfiable.isat_intro]
theorem isat_intro (P : UPred M) (hp : ⊢ P) : isat P :=
  ⟨⟨unit, unit_validN⟩, hp 0 _ (ordN_refl unit)⟩

@[rocq_alias simuliris.logic.satisfiable.isat_later_false]
theorem isat_later_false : isat (M := M) iprop(▷ False) :=
  ⟨⟨unit, unit_validN⟩, UPred.later_zero⟩

end Iris
end Simuliris
