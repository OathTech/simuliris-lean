module

import Simuliris.StackedBorrows.TkmapView

namespace Simuliris.StackedBorrows.Test
open Iris Iris.BI Iris.ORA

local stepindex Nat

section
variable {K : Type} [DecidableEq K] [Pos.Countable K]
local instance : Ord K := Pos.Countable.ord K
local instance : Std.TransOrd K := Pos.Countable.transOrd K
local instance : Std.LawfulEqOrd K := Pos.Countable.lawfulEqOrd K

-- The key and its evidence precede the OFE, as in @tkmap_view_alloc.
private theorem allocateCountableKey {V : Type _} [OFE V]
    (m : GMap K (TagKind × V)) (k : K) (tk : TagKind) (v : V) (hf : m[k]? = none) :
    tkmapViewAuth 1 m ~~> tkmapViewAuth 1 (m.insert k (tk, v)) • tkmapViewFrag k tk v :=
  @tkmapView_alloc K _ _ _ _ V _ m k tk v hf

#print axioms allocateCountableKey
end

/-- Also accept an injective code on keys in any universe. -/
private theorem allocateEncodedKey {K : Type _} [DecidableEq K] (code : K → Pos)
    (hinj : code.Injective) {V : Type _} [OFE V] :
    letI : Ord K := ⟨compareOn code⟩
    letI : Std.TransOrd K := inferInstanceAs (Std.TransCmp (compareOn code))
    letI : Std.LawfulEqOrd K := Pos.Countable.lawfulEqOrdOfInjective hinj
    ∀ (m : GMap K (TagKind × V)) (k : K) (tk : TagKind) (v : V), m[k]? = none →
      tkmapViewAuth 1 m ~~> tkmapViewAuth 1 (m.insert k (tk, v)) • tkmapViewFrag k tk v :=
  @tkmapView_alloc K _ ⟨compareOn code⟩ (inferInstanceAs (Std.TransCmp (compareOn code)))
    (Pos.Countable.lawfulEqOrdOfInjective hinj) V _

#print axioms allocateEncodedKey

example {V : Type _} [OFE V] :
    StackedBorrows.tkmapViewFragUR Nat V = inferInstanceAs (UORA (GMap Nat (TagKindR × Agree V))) := by
  fail_if_success have := tkmapViewFragUR Nat V
  rfl

-- A client can explicitly refer to the local canonical structure by its qualified name.
example {V : Type _} [OFE V] : IsViewRel (StackedBorrows.tkmapViewRelRaw Nat V) := by
  fail_if_success have := tkmapViewRelRaw Nat V
  fail_if_success exact tkmapViewRel
  exact StackedBorrows.tkmapViewRel

example {V : Type _} [OFE V] [OFE.Discrete V] :
    IsViewRelDiscrete (StackedBorrows.tkmapViewRelRaw Nat V) := by
  fail_if_success exact tkmapViewRel_discrete
  exact StackedBorrows.tkmapViewRel_discrete

-- Only the final algebra discreteness instance is registered globally in tkmap_view.v.
example {V : Type _} [OFE V] [OFE.Discrete V] : ORA.Discrete (TkmapView Nat V) := by
  fail_if_success
    have h : IsViewRel (StackedBorrows.tkmapViewRelRaw Nat V) := by infer_instance
  fail_if_success
    have h : IsViewRelDiscrete (StackedBorrows.tkmapViewRelRaw Nat V) := by infer_instance
  infer_instance

example {V : Type _} [OFE V] : UCMRA (TkmapView Nat V) := inferInstance

example (t t' : TagKind) (n : Nat) (v w : Unit)
    (hv : ✓{n} (tkmapViewFrag (4 : Nat) t v • tkmapViewFrag (4 : Nat) t' w)) :
    t = .pub ∧ t' = .pub :=
  toTgkR_op_valid _ _ ((tkmapViewFrag_op_validN ..).mp hv).1

example : TkmapG (GFunctors.bundle (tkmapSig PtrId Unit)) PtrId Unit := inferInstance

variable {GF : BundledGFunctors} [TkmapG GF PtrId Unit]
local bi (IProp GF)

example : tkmapAuth (GF := GF) (K := PtrId) (V := Unit) =
    tkmapAuthDef (GF := GF) (K := PtrId) (V := Unit) := by
  fail_if_success rfl
  exact tkmapAuth_eq

example : tkmapElem (GF := GF) (K := PtrId) (V := Unit) =
    tkmapElemDef (GF := GF) (K := PtrId) (V := Unit) := by
  fail_if_success rfl
  exact tkmapElem_eq

-- logical_state.v:1342, then the insert and lookup at inv_accessors.v:186,246.
theorem allocateLocalTag (nt : PtrId) :
    ⊢ |==> ∃ γ, ∃ m : GMap PtrId (TagKind × Unit),
      tkmapAuth γ 1 m ∗ nt ↪[γ]{.local_} () ∗ ⌜m[nt]? = some (.local_, ())⌝ := by
  imod tkmap_alloc (∅ : GMap PtrId (TagKind × Unit)) with ⟨%γ, Hauth, -⟩
  imod tkmap_insert .local_ nt () (by simp) $$ Hauth with ⟨Hauth, Hnt⟩
  ihave %h := tkmap_lookup $$ Hauth Hnt
  iexists γ, (∅ : GMap PtrId (TagKind × Unit)).insert nt (.local_, ())
  iframe Hauth Hnt %h

example (γ : GName) (k : PtrId) :
    ⊢ k ↪[γ]{.pub} () -∗ k ↪[γ]{.pub} () ∗ k ↪[γ]{.pub} () := by
  fail_if_success
    have h : Persistent (PROP := IProp GF) (k ↪[γ]{.local_} ()) := by infer_instance
  iintro #H
  isplit <;> iexact H

open Lean in
run_meta do
  if (← getEnv).contains `Simuliris.StackedBorrows.tkmapView_make_public then
    throwError "unexpected rule for the aborted change to public ownership"

#print axioms toTgkR_inj
#print axioms tagKindR_incl_eq
#print axioms StackedBorrows.tkmapViewRel
#print axioms tkmapView_cmra_discrete
#print axioms tkmapViewAuth_frac_op_validN
#print axioms tkmapViewFrag_op_valid
#print axioms tkmapView_both_valid
#print axioms tkmapView_alloc_big
#print axioms tkmapView_delete
#print axioms tkmapView_update
#print axioms tkmapElem_valid_2
#print axioms tkmapElem_ne
#print axioms tkmap_alloc_strong
#print axioms tkmapAuth_agree
#print axioms tkmap_delete
#print axioms tkmap_update
#print axioms tkmap_lookup_big
#print axioms tkmap_insert_big
#print axioms allocateLocalTag

end Simuliris.StackedBorrows.Test
