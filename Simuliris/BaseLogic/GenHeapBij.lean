/-
Copyright (c) Iris developers and Simuliris developers
Released under the BSD 3-Clause license as described in LICENSE.
Port of simuliris/theories/base_logic/gen_heap_bij.v at 669e5f6.
-/
module

public import Iris.Instances.Lib.SetBij
public import Iris.ProofMode
public import Simuliris.BaseLogic.GenSimHeap
public import Iris.Algebra.Lib.SetBij
public import Simuliris.Std.ProdOrder

/-! Bijections between selected parts of two generic named heaps. -/

@[expose] public section

namespace Simuliris
open Iris Iris.BI Iris.Std Iris.Algebra Iris.ORA BigSepS
local stepindex Nat
local bi (IProp GF)

@[rocq_alias simuliris.base_logic.gen_heap_bij.gen_heap_bijGpreS]
class GenHeapBijGpreS (Lₜ Lₛ : Type) (Vₜ Vₛ : outParam Type) (GF : BundledGFunctors)
    [DecidableEq Lₛ] [Pos.Countable Lₛ] [Ord Lₛ] [Std.TransOrd Lₛ] [Std.LawfulEqOrd Lₛ]
    [DecidableEq Lₜ] [Pos.Countable Lₜ] [Ord Lₜ] [Std.TransOrd Lₜ] [Std.LawfulEqOrd Lₜ]
    [outParam (GenSimHeapGS Lₜ Lₛ Vₜ Vₛ GF)] where
  genHeapBijPreBijG : SetBijG GF Lₜ Lₛ (GSet (Lₜ × Lₛ))

attribute [rocq_alias simuliris.base_logic.gen_heap_bij.GenHeapBijGPreS] GenHeapBijGpreS.mk
attribute [rocq_alias simuliris.base_logic.gen_heap_bij.gen_heap_bij_pre_bijG] GenHeapBijGpreS.genHeapBijPreBijG
attribute [reducible, instance] GenHeapBijGpreS.genHeapBijPreBijG

@[rocq_alias simuliris.base_logic.gen_heap_bij.gen_heap_bijGS]
class GenHeapBijGS (Lₜ Lₛ : Type) (Vₜ Vₛ : outParam Type) (GF : BundledGFunctors)
    [DecidableEq Lₛ] [Pos.Countable Lₛ] [Ord Lₛ] [Std.TransOrd Lₛ] [Std.LawfulEqOrd Lₛ]
    [DecidableEq Lₜ] [Pos.Countable Lₜ] [Ord Lₜ] [Std.TransOrd Lₜ] [Std.LawfulEqOrd Lₜ]
    [outParam (GenSimHeapGS Lₜ Lₛ Vₜ Vₛ GF)] where
  genHeapBijBijG : SetBijG GF Lₜ Lₛ (GSet (Lₜ × Lₛ))
  genHeapBijName : GName

attribute [rocq_alias simuliris.base_logic.gen_heap_bij.GenHeapBijGS] GenHeapBijGS.mk
attribute [rocq_alias simuliris.base_logic.gen_heap_bij.gen_heap_bij_bijG] GenHeapBijGS.genHeapBijBijG
attribute [rocq_alias simuliris.base_logic.gen_heap_bij.gen_heap_bij_name] GenHeapBijGS.genHeapBijName
attribute [reducible, instance] GenHeapBijGS.genHeapBijBijG

variable {Lₜ Lₛ Vₜ Vₛ : Type} {GF : BundledGFunctors}
    [DecidableEq Lₛ] [Pos.Countable Lₛ] [Ord Lₛ] [Std.TransOrd Lₛ] [Std.LawfulEqOrd Lₛ]
    [DecidableEq Lₜ] [Pos.Countable Lₜ] [Ord Lₜ] [Std.TransOrd Lₜ] [Std.LawfulEqOrd Lₜ]
    [g : GenSimHeapGS Lₜ Lₛ Vₜ Vₛ GF]

section Definitions
variable [hb : GenHeapBijGS Lₜ Lₛ Vₜ Vₛ GF]

@[rocq_alias simuliris.base_logic.gen_heap_bij.gen_heap_bij_auth]
def genHeapBijAuth (L : GSet (Lₜ × Lₛ)) : IProp GF :=
  set_bij_own_auth hb.genHeapBijName (.own 1) L

@[rocq_alias simuliris.base_logic.gen_heap_bij.gen_heap_bij_elem]
def genHeapBijElem (lₜ : Lₜ) (lₛ : Lₛ) : IProp GF :=
  set_bij_own_elem hb.genHeapBijName lₜ lₛ

local notation:50 l:50 " ↦t " v:50 => pointsto (hG := g.genHeapInGTarget) l (DFrac.own 1) v
local notation:50 l:50 " ↦s " v:50 => pointsto (hG := g.genHeapInGSource) l (DFrac.own 1) v

@[rocq_alias simuliris.base_logic.gen_heap_bij.gen_heap_bij_inv]
def genHeapBijInv (valRel : Vₜ → Vₛ → IProp GF) : IProp GF :=
  iprop(∃ L : GSet (Lₜ × Lₛ), genHeapBijAuth (hb := hb) L ∗
    [∗set] p ∈ L, ∃ t s, p.1 ↦t t ∗ p.2 ↦s s ∗ valRel t s)

end Definitions

namespace GenHeapBij
scoped infix:50 " ↔h " => genHeapBijElem
end GenHeapBij

section Laws
open GenHeapBij
variable [hb : GenHeapBijGS Lₜ Lₛ Vₜ Vₛ GF]

@[rocq_alias simuliris.base_logic.gen_heap_bij.gen_heap_bij_elem_persistent]
instance genHeapBijElem_persistent (lₜ : Lₜ) (lₛ : Lₛ) :
    Persistent (PROP := IProp GF) (lₜ ↔h lₛ) := by
  unfold genHeapBijElem
  infer_instance

@[rocq_alias simuliris.base_logic.gen_heap_bij.gen_heap_bij_agree]
theorem genHeapBij_agree (t₁ t₂ : Lₜ) (s₁ s₂ : Lₛ) :
    ⊢ t₁ ↔h s₁ -∗ t₂ ↔h s₂ -∗ ⌜t₁ = t₂ ↔ s₁ = s₂⌝ := by
  unfold genHeapBijElem
  iintro H₁ H₂
  iapply set_bij_own_elem_agree $$ [$H₁ $H₂]

@[rocq_alias simuliris.base_logic.gen_heap_bij.gen_heap_bij_func]
theorem genHeapBij_func (t : Lₜ) (s₁ s₂ : Lₛ) :
    ⊢ t ↔h s₁ -∗ t ↔h s₂ -∗ ⌜s₁ = s₂⌝ := by
  iintro H₁ H₂
  ihave %he := genHeapBij_agree t t s₁ s₂ $$ H₁ H₂
  ipureintro
  exact he.mp rfl

@[rocq_alias simuliris.base_logic.gen_heap_bij.gen_heap_bij_inj]
theorem genHeapBij_inj (s : Lₛ) (t₁ t₂ : Lₜ) :
    ⊢ t₁ ↔h s -∗ t₂ ↔h s -∗ ⌜t₁ = t₂⌝ := by
  iintro H₁ H₂
  ihave %he := genHeapBij_agree t₁ t₂ s s $$ H₁ H₂
  ipureintro
  exact he.mpr rfl

local notation:50 l:50 " ↦t " v:50 => pointsto (hG := g.genHeapInGTarget) l (DFrac.own 1) v
local notation:50 l:50 " ↦s " v:50 => pointsto (hG := g.genHeapInGSource) l (DFrac.own 1) v

@[rocq_alias simuliris.base_logic.gen_heap_bij.gen_heap_bij_access]
theorem genHeapBij_access (valRel : Vₜ → Vₛ → IProp GF) (lₜ : Lₜ) (lₛ : Lₛ) :
    ⊢ genHeapBijInv (hb := hb) valRel -∗ lₜ ↔h lₛ -∗
      ∃ t s, lₜ ↦t t ∗ lₛ ↦s s ∗ valRel t s ∗
        (∀ t' s', lₜ ↦t t' -∗ lₛ ↦s s' -∗ valRel t' s' -∗ genHeapBijInv (hb := hb) valRel) := by
  unfold genHeapBijInv genHeapBijAuth genHeapBijElem
  iintro ⟨%L, Hauth, Hheap⟩ Hrel
  ihave %hin := set_bij_elem_of lₜ lₛ $$ [$Hauth $Hrel]
  icases (bigSepS_delete hin).mp $$ Hheap with ⟨⟨%t, %s, Ht, Hs, Hv⟩, Hheap⟩
  iexists t, s
  iframe Ht Hs Hv
  iintro %t' %s' Ht Hs Hv
  iexists L
  iframe Hauth
  iapply (bigSepS_delete hin).mpr
  iframe Hheap
  iexists t', s'
  iframe Ht Hs Hv

@[rocq_alias simuliris.base_logic.gen_heap_bij.gen_heap_bij_insert]
theorem genHeapBij_insert (valRel : Vₜ → Vₛ → IProp GF) (lₜ : Lₜ) (lₛ : Lₛ) (t : Vₜ) (s : Vₛ) :
    ⊢ genHeapBijInv (hb := hb) valRel -∗ lₜ ↦t t -∗ lₛ ↦s s -∗ valRel t s ==∗
      genHeapBijInv (hb := hb) valRel ∗ lₜ ↔h lₛ := by
  unfold genHeapBijInv
  iintro ⟨%L, Hauth, Hheap⟩ Ht Hs Hrel
  ihave %hextₜ : ⌜¬ ∃ p ∈ L, lₜ = p.1⌝ $$ [Hheap Ht]
  · iintro %h
    obtain ⟨⟨lt, ls⟩, hin, he⟩ := h
    change lₜ = lt at he
    subst lt
    icases bigSepS_elem_of hin $$ Hheap with ⟨%t', %s', Hcon, -, -⟩
    ihave %hv := pointsto_valid_2 (hG := g.genHeapInGTarget) $$ Ht Hcon
    exact False.elim ((by decide : ¬ (1 : Qp).val < 1) (DFrac.valid_op_own hv.1))
  ihave %hextₛ : ⌜¬ ∃ p ∈ L, lₛ = p.2⌝ $$ [Hheap Hs]
  · iintro %h
    obtain ⟨⟨lt, ls⟩, hin, he⟩ := h
    change lₛ = ls at he
    subst ls
    icases bigSepS_elem_of hin $$ Hheap with ⟨%t', %s', -, Hcon, -⟩
    ihave %hv := pointsto_valid_2 (hG := g.genHeapInGSource) $$ Hs Hcon
    exact False.elim ((by decide : ¬ (1 : Qp).val < 1) (DFrac.valid_op_own hv.1))
  have hft : ∀ s, (lₜ, s) ∉ L := fun s h => hextₜ ⟨_, h, rfl⟩
  have hfs : ∀ t, (t, lₛ) ∉ L := fun t h => hextₛ ⟨_, h, rfl⟩
  have extend : ⊢ genHeapBijAuth (hb := hb) L ==∗
      genHeapBijAuth (hb := hb) ({(lₜ, lₛ)} ∪ L) ∗ lₜ ↔h lₛ :=
    set_bij_own_extend lₜ lₛ hft hfs
  imod extend $$ Hauth with ⟨Hauth, #Helem⟩
  imodintro
  isplitr []
  · iexists ({(lₜ, lₛ)} ∪ L)
    iframe Hauth
    rw [← LawfulSet.insert_union]
    iapply (bigSepS_insert (hft lₛ)).mpr
    iframe Hheap
    iexists t, s
    iframe Ht Hs Hrel
  iexact Helem

end Laws

section Init
variable [pre : GenHeapBijGpreS Lₜ Lₛ Vₜ Vₛ GF]

@[rocq_alias simuliris.base_logic.gen_heap_bij.gen_heap_bij_init_names]
theorem genHeapBij_init_names (valRel : Vₜ → Vₛ → IProp GF) :
    ⊢ |==> ∃ γ : GName,
      let hG : GenHeapBijGS Lₜ Lₛ Vₜ Vₛ GF := ⟨pre.genHeapBijPreBijG, γ⟩
      genHeapBijInv (hb := hG) valRel := by
  istart
  imod set_bij_own_alloc_empty (A := Lₜ) (B := Lₛ) (S := GSet (Lₜ × Lₛ))
    with ⟨%γ, H⟩
  imodintro
  iexists γ
  unfold genHeapBijInv genHeapBijAuth
  iexists (∅ : GSet (Lₜ × Lₛ))
  iframe H
  iapply bigSepS_empty.mpr
  itrivial

@[rocq_alias simuliris.base_logic.gen_heap_bij.gen_heap_bij_init]
theorem genHeapBij_init (valRel : Vₜ → Vₛ → IProp GF) :
    ⊢ |==> ∃ hb : GenHeapBijGS Lₜ Lₛ Vₜ Vₛ GF, genHeapBijInv (hb := hb) valRel := by
  istart
  imod genHeapBij_init_names (pre := pre) valRel with ⟨%γ, H⟩
  imodintro
  iexists (⟨pre.genHeapBijPreBijG, γ⟩ : GenHeapBijGS Lₜ Lₛ Vₜ Vₛ GF)
  iexact H

end Init
end Simuliris
