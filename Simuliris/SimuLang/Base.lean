/-
Copyright (c) Iris developers and Simuliris developers
Released under the BSD 3-Clause license as described in LICENSE.
Port of simuliris/theories/simulang/base.v at 669e5f6.
-/
module

public import Iris.ProofMode
public import Iris.BI.BigOp.BigSepList

@[expose] public section

namespace Simuliris.SimuLang
open Iris Iris.BI BigSepL BigSepL2

variable {PROP : Type _} [BI PROP] {A B C : Type _}
local bi PROP

@[rocq_alias simuliris.simulang.base.big_sepL2_exist]
theorem bigSepL2_exist (l₁ : List A) (l₂ : List B) (Φ : Nat → A → B → C → PROP)
    [BIAffine PROP] :
    ⊢ ([∗list] i ↦ x₁;x₂ ∈ l₁;l₂, ∃ x, Φ i x₁ x₂ x) -∗
      ∃ xs : List C, ⌜xs.length = l₁.length⌝ ∗
        [∗list] i ↦ x₁;x₂ ∈ l₁;l₂, ∃ x, ⌜xs[i]? = some x⌝ ∗ Φ i x₁ x₂ x := by
  induction l₁ generalizing l₂ Φ with
  | nil =>
    iintro Hl
    icases bigSepL2_nil_inv_left $$ Hl with %h
    subst l₂
    iexists ([] : List C)
    isplitr
    · ipureintro
      rfl
    · iapply bigSepL2_nil.mpr
      itrivial
  | cons a l₁ ih =>
    iintro Hl
    icases bigSepL2_cons_inv_left $$ Hl with ⟨%b, %bs, %h, ⟨%x, Hx⟩, Hl⟩
    subst l₂
    icases ih bs (fun i => Φ (i+1)) $$ Hl with ⟨%xs, %heq, Hxs⟩
    iexists (x :: xs)
    isplitr
    · ipureintro
      simp [heq]
    iapply bigSepL2_cons
    isplitl [Hx]
    · iexists x
      iframe Hx
      ipureintro
      rfl
    · simp only [List.getElem?_cons_succ]
      iexact Hxs

@[rocq_alias simuliris.simulang.base.big_sepL2_to_sepL_r]
theorem bigSepL2_to_sepL_right (l₁ : List A) (l₂ : List B) (Φ : Nat → A → B → PROP)
    [BIAffine PROP] (hlen : l₁.length = l₂.length) :
    ([∗list] i ↦ x₁;x₂ ∈ l₁;l₂, Φ i x₁ x₂) ⊣⊢
      [∗list] i ↦ x₂ ∈ l₂, ∃ x₁, ⌜l₁[i]? = some x₁⌝ ∗ Φ i x₁ x₂ := by
  induction l₁ generalizing l₂ Φ with
  | nil =>
    cases l₂ with
    | nil => exact .rfl
    | cons => simp at hlen
  | cons a l₁ ih =>
    cases l₂ with
    | nil => simp at hlen
    | cons b l₂ =>
      refine bigSepL2_cons.trans (BIBase.BiEntails.trans ?_ bigSepL_cons.symm)
      refine sep_congr ?_ (ih l₂ (fun i => Φ (i+1)) (Nat.succ.inj hlen))
      constructor
      · iintro H
        iexists a
        iframe H
        ipureintro
        rfl
      · iintro ⟨%x, %h, H⟩
        obtain rfl := Option.some.inj h
        iexact H

end Simuliris.SimuLang
