module

import Simuliris.StackedBorrows.TkmapView

namespace Simuliris.StackedBorrows.Test
open Iris Iris.BI Iris.ORA

local stepindex Nat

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
#print axioms tkmapViewRel
#print axioms tkmapViewRel_discrete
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
