module

import Simuliris.TreeBorrows.TkmapView

namespace Simuliris.TreeBorrows.Test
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

example {V : Type _} [OFE V] :
    TreeBorrows.tkmapViewFragUR Nat V = inferInstanceAs (UORA (GMap Nat (TagKindR × Agree V))) := by
  fail_if_success have := tkmapViewFragUR Nat V
  rfl

-- A client can explicitly refer to the local canonical structure by its qualified name.
example {V : Type _} [OFE V] : IsViewRel (TreeBorrows.tkmapViewRelRaw Nat V) := by
  fail_if_success have := tkmapViewRelRaw Nat V
  fail_if_success exact tkmapViewRel
  exact TreeBorrows.tkmapViewRel

example {V : Type _} [OFE V] [OFE.Discrete V] :
    IsViewRelDiscrete (TreeBorrows.tkmapViewRelRaw Nat V) := by
  fail_if_success exact tkmapViewRel_discrete
  exact TreeBorrows.tkmapViewRel_discrete

-- Only the final algebra discreteness instance is registered globally in tkmap_view.v.
example {V : Type _} [OFE V] [OFE.Discrete V] : ORA.Discrete (TkmapView Nat V) := by
  fail_if_success
    have h : IsViewRel (TreeBorrows.tkmapViewRelRaw Nat V) := by infer_instance
  fail_if_success
    have h : IsViewRelDiscrete (TreeBorrows.tkmapViewRelRaw Nat V) := by infer_instance
  infer_instance

example {V : Type _} [OFE V] : UCMRA (TkmapView Nat V) := inferInstance

example (t t' : TagKind) (n : Nat) (v w : Unit)
    (hv : ✓{n} (tkmapViewFrag (4 : Nat) t v • tkmapViewFrag (4 : Nat) t' w)) :
    t = .pub ∧ t' = .pub :=
  toTgkR_op_valid _ _ ((tkmapViewFrag_op_validN ..).mp hv).1

example : TkmapG (GFunctors.bundle (tkmapSig Tag Unit)) Tag Unit := inferInstance

variable {GF : BundledGFunctors} [TkmapG GF Tag Unit]
local bi (IProp GF)

example : tkmapAuth (GF := GF) (K := Tag) (V := Unit) =
    tkmapAuthDef (GF := GF) (K := Tag) (V := Unit) := by
  fail_if_success rfl
  exact tkmapAuth_eq

example : tkmapElem (GF := GF) (K := Tag) (V := Unit) =
    tkmapElemDef (GF := GF) (K := Tag) (V := Unit) := by
  fail_if_success rfl
  exact tkmapElem_eq

-- Empty allocation as in logical_state.v:1519, followed by local insertion and lookup.
theorem allocateLocalTag (nt : Tag) :
    ⊢ |==> ∃ γ, ∃ m : GMap Tag (TagKind × Unit),
      tkmapAuth γ 1 m ∗ nt ↪[γ]{.local_} () ∗ ⌜m[nt]? = some (.local_, ())⌝ := by
  imod tkmap_alloc (∅ : GMap Tag (TagKind × Unit)) with ⟨%γ, Hauth, -⟩
  imod tkmap_insert .local_ nt () (by simp) $$ Hauth with ⟨Hauth, Hnt⟩
  ihave %h := tkmap_lookup $$ Hauth Hnt
  iexists γ, (∅ : GMap Tag (TagKind × Unit)).insert nt (.local_, ())
  iframe Hauth Hnt %h

example (γ : GName) (k : Tag) :
    ⊢ k ↪[γ]{.pub} () -∗ k ↪[γ]{.pub} () ∗ k ↪[γ]{.pub} () := by
  fail_if_success
    have h : Persistent (PROP := IProp GF) (k ↪[γ]{.local_} ()) := by infer_instance
  iintro #H
  isplit <;> iexact H

-- A reservation and activation are both exclusive. Change kind through the
-- strong update, using the same final transition as step_laws/steps_opt.v:50.
theorem activateAndPublish (γ : GName) (m : GMap Tag (TagKind × Unit)) (k : Tag)
    (h : m[k]? = none) :
    ⊢ tkmapAuth γ 1 m ==∗ tkmapAuth γ 1 (m.insert k (.pub, ())) ∗
      k ↪[γ]{.pub} () ∗ k ↪[γ]{.pub} () := by
  iintro Hauth
  imod tkmap_insert_unq_res k () h $$ Hauth with ⟨Hauth, Hres⟩
  imod tkmap_update_strong (.unq .act) () (by decide) $$ Hauth Hres with ⟨Hauth, Hact⟩
  imod tkmap_update_strong .pub () (by decide) $$ Hauth Hact with ⟨Hauth, #Hpub⟩
  rw [GMap.insert_insert_same, GMap.insert_insert_same]
  imodintro
  iframe Hauth
  isplit <;> iexact Hpub

example : toTgkR (.unq .act) ≠ toTgkR (.unq .res) := by
  intro h
  have he := toTgkR_inj 0 (tk := .unq .act) (tk' := .unq .res) (by rw [h])
  contradiction

open Lean in
run_meta do
  if (← getEnv).contains `Simuliris.TreeBorrows.tkmapView_make_public then
    throwError "unexpected rule for the commented-out make-public lemma"

#print axioms toTgkR_inj
#print axioms tagKindR_incl_eq
#print axioms TreeBorrows.tkmapViewRel
#print axioms tkmapView_cmra_discrete
#print axioms tkmapViewAuth_frac_op_validN
#print axioms tkmapViewFrag_op_valid
#print axioms tkmapView_both_valid
#print axioms tkmapView_alloc_big
#print axioms tkmapView_delete
#print axioms tkmapView_update
#print axioms tkmapElem_valid_2
#print axioms tkmapElem_ne_res
#print axioms tkmapElem_ne_act
#print axioms tkmap_update_strong
#print axioms activateAndPublish
#print axioms tkmap_alloc_strong
#print axioms tkmapAuth_agree
#print axioms tkmap_delete
#print axioms tkmap_update
#print axioms tkmap_lookup_big
#print axioms tkmap_insert_big
#print axioms allocateLocalTag

end Simuliris.TreeBorrows.Test
