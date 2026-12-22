/-
Copyright (c) Iris developers and Simuliris developers
Released under the BSD 3-Clause license as described in LICENSE.
Port of simuliris/theories/simulang/gen_val_rel.v at 669e5f6.
-/
module

public import Iris.ProofMode
public import Iris.Instances.IProp
public import Simuliris.Simulation.Slsls
public import Simuliris.Simulation.Lifting
public import Simuliris.SimuLang.Notation

/-! Lift a location relation to structural relatedness of values. -/

@[expose] public section

namespace Simuliris.SimuLang
open Iris Iris.BI SimpLang

section GenValRel
variable {GF : BundledGFunctors} (locRel : Loc → Loc → IProp GF)
local bi (IProp GF)

@[rocq_alias simuliris.simulang.gen_val_rel.loc_rel_func_law]
def LocRelFuncLaw : Prop :=
  ∀ l l₁ l₂, ⊢ locRel l l₁ -∗ locRel l l₂ -∗ ⌜l₁ = l₂⌝

@[rocq_alias simuliris.simulang.gen_val_rel.loc_rel_inj_law]
def LocRelInjLaw : Prop :=
  ∀ l l₁ l₂, ⊢ locRel l₁ l -∗ locRel l₂ l -∗ ⌜l₁ = l₂⌝

@[rocq_alias simuliris.simulang.gen_val_rel.loc_rel_offset_law]
def LocRelOffsetLaw : Prop :=
  ∀ t s o, ⊢ locRel t s -∗ locRel (t +ₗ o) (s +ₗ o)

@[rocq_alias simuliris.simulang.gen_val_rel.gen_val_rel]
def genValRel (vₜ vₛ : Val) : IProp GF :=
  match vₜ, vₛ with
  | .lit (.loc t), .lit (.loc s) => locRel t s
  | .lit t, .lit s => iprop(⌜t = s⌝)
  | .pair t₁ t₂, .pair s₁ s₂ => iprop(genValRel t₁ s₁ ∗ genValRel t₂ s₂)
  | .injL t, .injL s => genValRel t s
  | .injR t, .injR s => genValRel t s
  | _, _ => iprop(False)
termination_by structural vₛ

@[rocq_alias simuliris.simulang.gen_val_rel.gen_val_rel_pers]
instance genValRel_pers (vₜ vₛ : Val) [∀ t s, Persistent (locRel t s)] :
    Persistent (genValRel locRel vₜ vₛ) := by
  induction vₛ generalizing vₜ with
  | lit l =>
    cases vₜ with
    | lit k => cases l <;> cases k <;> unfold genValRel <;> infer_instance
    | _ => unfold genValRel; infer_instance
  | pair s₁ s₂ ih₁ ih₂ =>
    cases vₜ with
    | lit k => cases k <;> unfold genValRel <;> infer_instance
    | _ => unfold genValRel; infer_instance
  | injL s ih | injR s ih =>
    cases vₜ with
    | lit k => cases k <;> unfold genValRel <;> infer_instance
    | _ => unfold genValRel; infer_instance

@[rocq_alias simuliris.simulang.gen_val_rel.gen_val_rel_pair_source]
theorem genValRel_pair_source (vₜ s₁ s₂ : Val) :
    ⊢ genValRel locRel vₜ (.pair s₁ s₂) -∗
      ∃ t₁ t₂, ⌜vₜ = Val.pair t₁ t₂⌝ ∗ genValRel locRel t₁ s₁ ∗ genValRel locRel t₂ s₂ := by
  cases vₜ with
  | pair t₁ t₂ =>
    rw [genValRel.eq_def]
    iintro ⟨H₁, H₂⟩
    iexists t₁, t₂
    iframe
    ipureintro
    rfl
  | lit l => cases l <;> rw [genValRel.eq_def] <;> iintro %h <;> contradiction
  | _ => rw [genValRel.eq_def]; iintro %h; contradiction

@[rocq_alias simuliris.simulang.gen_val_rel.gen_val_rel_injl_source]
theorem genValRel_injL_source (vₜ vₛ : Val) :
    ⊢ genValRel locRel vₜ (.injL vₛ) -∗
      ∃ vₜ', ⌜vₜ = Val.injL vₜ'⌝ ∗ genValRel locRel vₜ' vₛ := by
  cases vₜ with
  | injL vₜ' =>
    rw [genValRel.eq_def]
    iintro H
    iexists vₜ'
    iframe H
    ipureintro
    rfl
  | lit l => cases l <;> rw [genValRel.eq_def] <;> iintro %h <;> contradiction
  | _ => rw [genValRel.eq_def]; iintro %h; contradiction

@[rocq_alias simuliris.simulang.gen_val_rel.gen_val_rel_injr_source]
theorem genValRel_injR_source (vₜ vₛ : Val) :
    ⊢ genValRel locRel vₜ (.injR vₛ) -∗
      ∃ vₜ', ⌜vₜ = Val.injR vₜ'⌝ ∗ genValRel locRel vₜ' vₛ := by
  cases vₜ with
  | injR vₜ' =>
    rw [genValRel.eq_def]
    iintro H
    iexists vₜ'
    iframe H
    ipureintro
    rfl
  | lit l => cases l <;> rw [genValRel.eq_def] <;> iintro %h <;> contradiction
  | _ => rw [genValRel.eq_def]; iintro %h; contradiction

@[rocq_alias simuliris.simulang.gen_val_rel.gen_val_rel_litfn_source]
theorem genValRel_litfn_source (vₜ : Val) (f : FName) :
    ⊢ genValRel locRel vₜ (.lit (.fn f)) -∗ ⌜vₜ = Val.lit (.fn f)⌝ := by
  cases vₜ with
  | lit l =>
    cases l <;> rw [genValRel.eq_def] <;> iintro %h <;> ipureintro <;> cases h
    rfl
  | _ => rw [genValRel.eq_def]; iintro %h; contradiction

@[rocq_alias simuliris.simulang.gen_val_rel.gen_val_rel_litint_source]
theorem genValRel_litint_source (vₜ : Val) (n : Int) :
    ⊢ genValRel locRel vₜ (.lit (.int n)) -∗ ⌜vₜ = Val.lit (.int n)⌝ := by
  cases vₜ with
  | lit l =>
    cases l <;> rw [genValRel.eq_def] <;> iintro %h <;> ipureintro <;> cases h
    rfl
  | _ => rw [genValRel.eq_def]; iintro %h; contradiction

@[rocq_alias simuliris.simulang.gen_val_rel.gen_val_rel_litbool_source]
theorem genValRel_litbool_source (vₜ : Val) (b : Bool) :
    ⊢ genValRel locRel vₜ (.lit (.bool b)) -∗ ⌜vₜ = Val.lit (.bool b)⌝ := by
  cases vₜ with
  | lit l =>
    cases l <;> rw [genValRel.eq_def] <;> iintro %h <;> ipureintro <;> cases h
    rfl
  | _ => rw [genValRel.eq_def]; iintro %h; contradiction

@[rocq_alias simuliris.simulang.gen_val_rel.gen_val_rel_litunit_source]
theorem genValRel_litunit_source (vₜ : Val) :
    ⊢ genValRel locRel vₜ (.lit .unit) -∗ ⌜vₜ = Val.lit .unit⌝ := by
  cases vₜ with
  | lit l =>
    cases l <;> rw [genValRel.eq_def] <;> iintro %h <;> ipureintro <;> cases h
    rfl
  | _ => rw [genValRel.eq_def]; iintro %h; contradiction

@[rocq_alias simuliris.simulang.gen_val_rel.gen_val_rel_litpoison_source]
theorem genValRel_litpoison_source (vₜ : Val) :
    ⊢ genValRel locRel vₜ (.lit .poison) -∗ ⌜vₜ = Val.lit .poison⌝ := by
  cases vₜ with
  | lit l =>
    cases l <;> rw [genValRel.eq_def] <;> iintro %h <;> ipureintro <;> cases h
    rfl
  | _ => rw [genValRel.eq_def]; iintro %h; contradiction

@[rocq_alias simuliris.simulang.gen_val_rel.gen_val_rel_loc_source]
theorem genValRel_loc_source (vₜ : Val) (lₛ : Loc) :
    ⊢ genValRel locRel vₜ (.lit (.loc lₛ)) -∗
      ∃ lₜ, ⌜vₜ = Val.lit (.loc lₜ)⌝ ∗ locRel lₜ lₛ := by
  cases vₜ with
  | lit l =>
    cases l with
    | loc lₜ =>
      rw [genValRel.eq_def]
      iintro H
      iexists lₜ
      iframe H
      ipureintro
      rfl
    | _ => rw [genValRel.eq_def]; iintro %h; cases h
  | _ => rw [genValRel.eq_def]; iintro %h; contradiction

@[rocq_alias simuliris.simulang.gen_val_rel.gen_val_rel_pair_target]
theorem genValRel_pair_target (vₛ t₁ t₂ : Val) :
    ⊢ genValRel locRel (.pair t₁ t₂) vₛ -∗
      ∃ s₁ s₂, ⌜vₛ = Val.pair s₁ s₂⌝ ∗ genValRel locRel t₁ s₁ ∗ genValRel locRel t₂ s₂ := by
  cases vₛ with
  | pair s₁ s₂ =>
    rw [genValRel.eq_def]
    iintro ⟨H₁, H₂⟩
    iexists s₁, s₂
    iframe
    ipureintro
    rfl
  | lit l => cases l <;> rw [genValRel.eq_def] <;> iintro %h <;> contradiction
  | _ => rw [genValRel.eq_def]; iintro %h; contradiction

@[rocq_alias simuliris.simulang.gen_val_rel.gen_val_rel_injl_target]
theorem genValRel_injL_target (vₜ vₛ : Val) :
    ⊢ genValRel locRel (.injL vₜ) vₛ -∗
      ∃ vₛ', ⌜vₛ = Val.injL vₛ'⌝ ∗ genValRel locRel vₜ vₛ' := by
  cases vₛ with
  | injL vₛ' =>
    rw [genValRel.eq_def]
    iintro H
    iexists vₛ'
    iframe H
    ipureintro
    rfl
  | lit l => cases l <;> rw [genValRel.eq_def] <;> iintro %h <;> contradiction
  | _ => rw [genValRel.eq_def]; iintro %h; contradiction

@[rocq_alias simuliris.simulang.gen_val_rel.gen_val_rel_injr_target]
theorem genValRel_injR_target (vₜ vₛ : Val) :
    ⊢ genValRel locRel (.injR vₜ) vₛ -∗
      ∃ vₛ', ⌜vₛ = Val.injR vₛ'⌝ ∗ genValRel locRel vₜ vₛ' := by
  cases vₛ with
  | injR vₛ' =>
    rw [genValRel.eq_def]
    iintro H
    iexists vₛ'
    iframe H
    ipureintro
    rfl
  | lit l => cases l <;> rw [genValRel.eq_def] <;> iintro %h <;> contradiction
  | _ => rw [genValRel.eq_def]; iintro %h; contradiction

@[rocq_alias simuliris.simulang.gen_val_rel.gen_val_rel_litfn_target]
theorem genValRel_litfn_target (vₛ : Val) (f : FName) :
    ⊢ genValRel locRel (.lit (.fn f)) vₛ -∗ ⌜vₛ = Val.lit (.fn f)⌝ := by
  cases vₛ with
  | lit l =>
    cases l <;> rw [genValRel.eq_def] <;> iintro %h <;> ipureintro <;> cases h
    rfl
  | _ => rw [genValRel.eq_def]; iintro %h; contradiction

@[rocq_alias simuliris.simulang.gen_val_rel.gen_val_rel_litint_target]
theorem genValRel_litint_target (vₛ : Val) (n : Int) :
    ⊢ genValRel locRel (.lit (.int n)) vₛ -∗ ⌜vₛ = Val.lit (.int n)⌝ := by
  cases vₛ with
  | lit l =>
    cases l <;> rw [genValRel.eq_def] <;> iintro %h <;> ipureintro <;> cases h
    rfl
  | _ => rw [genValRel.eq_def]; iintro %h; contradiction

@[rocq_alias simuliris.simulang.gen_val_rel.gen_val_rel_litbool_target]
theorem genValRel_litbool_target (vₛ : Val) (b : Bool) :
    ⊢ genValRel locRel (.lit (.bool b)) vₛ -∗ ⌜vₛ = Val.lit (.bool b)⌝ := by
  cases vₛ with
  | lit l =>
    cases l <;> rw [genValRel.eq_def] <;> iintro %h <;> ipureintro <;> cases h
    rfl
  | _ => rw [genValRel.eq_def]; iintro %h; contradiction

@[rocq_alias simuliris.simulang.gen_val_rel.gen_val_rel_litunit_target]
theorem genValRel_litunit_target (vₛ : Val) :
    ⊢ genValRel locRel (.lit .unit) vₛ -∗ ⌜vₛ = Val.lit .unit⌝ := by
  cases vₛ with
  | lit l =>
    cases l <;> rw [genValRel.eq_def] <;> iintro %h <;> ipureintro <;> cases h
    rfl
  | _ => rw [genValRel.eq_def]; iintro %h; contradiction

@[rocq_alias simuliris.simulang.gen_val_rel.gen_val_rel_litpoison_target]
theorem genValRel_litpoison_target (vₛ : Val) :
    ⊢ genValRel locRel (.lit .poison) vₛ -∗ ⌜vₛ = Val.lit .poison⌝ := by
  cases vₛ with
  | lit l =>
    cases l <;> rw [genValRel.eq_def] <;> iintro %h <;> ipureintro <;> cases h
    rfl
  | _ => rw [genValRel.eq_def]; iintro %h; contradiction

@[rocq_alias simuliris.simulang.gen_val_rel.gen_val_rel_loc_target]
theorem genValRel_loc_target (vₛ : Val) (lₜ : Loc) :
    ⊢ genValRel locRel (.lit (.loc lₜ)) vₛ -∗
      ∃ lₛ, ⌜vₛ = Val.lit (.loc lₛ)⌝ ∗ locRel lₜ lₛ := by
  cases vₛ with
  | lit l =>
    cases l with
    | loc lₛ =>
      rw [genValRel.eq_def]
      iintro H
      iexists lₛ
      iframe H
      ipureintro
      rfl
    | _ => rw [genValRel.eq_def]; iintro %h; cases h
  | _ => rw [genValRel.eq_def]; iintro %h; contradiction

end GenValRel

syntax (name := valDiscrSource) "val_discr_source " ident : tactic
attribute [rocq_alias simuliris.simulang.gen_val_rel.val_discr_source] valDiscrSource
macro_rules
  | `(tactic| val_discr_source $h:ident) =>
    `(tactic| first
      | icases genValRel_litint_source $$ $h:ident with %he; rw [he]
      | icases genValRel_litbool_source $$ $h:ident with %he; rw [he]
      | icases genValRel_litfn_source $$ $h:ident with %he; rw [he]
      | icases genValRel_litunit_source $$ $h:ident with %he; rw [he]
      | icases genValRel_litpoison_source $$ $h:ident with %he; rw [he]
      | icases genValRel_loc_source $$ $h:ident with ⟨%_, %he, $h:ident⟩; rw [he])

syntax (name := valDiscrTarget) "val_discr_target " ident : tactic
attribute [rocq_alias simuliris.simulang.gen_val_rel.val_discr_target] valDiscrTarget
macro_rules
  | `(tactic| val_discr_target $h:ident) =>
    `(tactic| first
      | icases genValRel_litint_target $$ $h:ident with %he; rw [he]
      | icases genValRel_litbool_target $$ $h:ident with %he; rw [he]
      | icases genValRel_litfn_target $$ $h:ident with %he; rw [he]
      | icases genValRel_litunit_target $$ $h:ident with %he; rw [he]
      | icases genValRel_litpoison_target $$ $h:ident with %he; rw [he]
      | icases genValRel_loc_target $$ $h:ident with ⟨%_, %he, $h:ident⟩; rw [he])

section GenValRel
variable {GF : BundledGFunctors} (locRel : Loc → Loc → IProp GF)
local bi (IProp GF)

local notation (name := valRel) "valRel" => genValRel locRel
attribute [rocq_alias simuliris.simulang.gen_val_rel.val_rel] «valRel»

@[rocq_alias simuliris.simulang.gen_val_rel.gen_val_rel_func]
theorem genValRel_func (v₁ v₂ v₃ : Val) (hf : LocRelFuncLaw locRel) :
    ⊢ valRel v₁ v₂ -∗ valRel v₁ v₃ -∗ ⌜v₂ = v₃⌝ := by
  induction v₂ generalizing v₁ v₃ with
  | lit l =>
    cases l <;> iintro H₁ H₂ <;> val_discr_source H₁
    all_goals val_discr_target H₂
    all_goals first
      | ipureintro; rfl
      | icases hf _ _ _ $$ H₁ H₂ with %rfl; ipureintro; rfl
  | pair a b ih₁ ih₂ =>
    iintro H₁ H₂
    icases genValRel_pair_source $$ H₁ with ⟨%_, %_, %rfl, Ha, Hb⟩
    icases genValRel_pair_target $$ H₂ with ⟨%_, %_, %rfl, Hc, Hd⟩
    icases ih₁ _ _ $$ Ha Hc with %rfl
    icases ih₂ _ _ $$ Hb Hd with %rfl
    ipureintro
    rfl
  | injL a ih =>
    iintro H₁ H₂
    icases genValRel_injL_source $$ H₁ with ⟨%_, %rfl, H₁⟩
    icases genValRel_injL_target $$ H₂ with ⟨%_, %rfl, H₂⟩
    icases ih _ _ $$ H₁ H₂ with %rfl
    ipureintro
    rfl
  | injR a ih =>
    iintro H₁ H₂
    icases genValRel_injR_source $$ H₁ with ⟨%_, %rfl, H₁⟩
    icases genValRel_injR_target $$ H₂ with ⟨%_, %rfl, H₂⟩
    icases ih _ _ $$ H₁ H₂ with %rfl
    ipureintro
    rfl

@[rocq_alias simuliris.simulang.gen_val_rel.gen_val_rel_inj]
theorem genValRel_inj (v₁ v₂ v₃ : Val) (hi : LocRelInjLaw locRel) :
    ⊢ valRel v₂ v₁ -∗ valRel v₃ v₁ -∗ ⌜v₂ = v₃⌝ := by
  induction v₂ generalizing v₁ v₃ with
  | lit l =>
    cases l <;> iintro H₁ H₂ <;> val_discr_target H₁
    all_goals val_discr_source H₂
    all_goals first
      | ipureintro; rfl
      | icases hi _ _ _ $$ H₁ H₂ with %rfl; ipureintro; rfl
  | pair a b ih₁ ih₂ =>
    iintro H₁ H₂
    icases genValRel_pair_target $$ H₁ with ⟨%_, %_, %rfl, Ha, Hb⟩
    icases genValRel_pair_source $$ H₂ with ⟨%_, %_, %rfl, Hc, Hd⟩
    icases ih₁ _ _ $$ Ha Hc with %rfl
    icases ih₂ _ _ $$ Hb Hd with %rfl
    ipureintro
    rfl
  | injL a ih =>
    iintro H₁ H₂
    icases genValRel_injL_target $$ H₁ with ⟨%_, %rfl, H₁⟩
    icases genValRel_injL_source $$ H₂ with ⟨%_, %rfl, H₂⟩
    icases ih _ _ $$ H₁ H₂ with %rfl
    ipureintro
    rfl
  | injR a ih =>
    iintro H₁ H₂
    icases genValRel_injR_target $$ H₁ with ⟨%_, %rfl, H₁⟩
    icases genValRel_injR_source $$ H₂ with ⟨%_, %rfl, H₂⟩
    icases ih _ _ $$ H₁ H₂ with %rfl
    ipureintro
    rfl

end GenValRel

end Simuliris.SimuLang
