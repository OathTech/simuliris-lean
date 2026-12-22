/-
Copyright (c) Iris developers and Simuliris developers
Released under the BSD 3-Clause license as described in LICENSE.
Port of simuliris/theories/simulang/na_inv/refl.v at 669e5f6.
-/
module

public import Simuliris.Simulation.Slsls
public import Simuliris.Simulation.Lifting
public import Simuliris.Simulation.GenLogRel
public import Simuliris.SimuLang.Proofmode
public import Simuliris.SimuLang.Tactics
public import Simuliris.SimuLang.LogRelStructural
public import Simuliris.SimuLang.Wf
public import Simuliris.SimuLang.GenRefl
public import Simuliris.SimuLang.PureRefl
public import Simuliris.SimuLang.Behavior
public import Simuliris.SimuLang.NaInv.Inv

/-! Reflexivity for the non-atomic heap bijection. -/

@[expose] public section

namespace Simuliris.SimuLang.NaInv
open SimpLang Iris Iris.BI BigSepL2 BigSepL

section Refl
variable {GF : BundledGFunctors} [NaGS GF]
local stepindex Nat
local bi (IProp GF)

@[rocq_alias simuliris.simulang.na_inv.refl.na_log_rel_structural]
theorem na_logRel_structural :
    LogRelStructural (GF := GF) locRel (fun π => naLocs π ∅) SimulangWf := by
  intro t s
  dsimp only
  intro hw he
  cases s <;> cases t <;> cases he
  all_goals
    try
      exact pure_logRel_structural locRel (fun π => naLocs π ∅) heapbij_loc_func
        heapbij_loc_inj heapbij_loc_shift sim_bij_contains_globalbij _ _ hw rfl
  all_goals
    simp only [exprSplitHead, bigSepL2_cons.to_eq, bigSepL2_nil.to_eq, sep_emp.to_eq]
    first | iintro ⟨IH, IH₁⟩ | iintro IH
  · iapply logRel_call locRel _ _ _ _ _ ?_ $$ IH IH₁
    intro π v w
    exact .rfl
  · iapply logRel_fork locRel _ _ _ ?_ $$ IH
    intro s t π Ψ
    iintro Ht Hsim Hfork
    iapply sim_bij_fork $$ Ht Hsim
    iintro %π' Ht
    sim_finish
    iapply Hfork $$ Ht
  · iapply logRel_allocN locRel _ _ _ _ _ ?_ $$ IH IH₁
    intro n v w π Ψ hn
    iintro Ht' Hv Hcont
    target_alloc lₜ as Ht Hat
    · exact hn
    source_alloc lₛ as Hs Has
    · exact hn
    iapply sim_bij_insertN π lₜ lₛ _ _ _ _ n.toNat Ψ (by omega)
      List.length_replicate List.length_replicate $$ Hat Has Ht Hs [Hv]
    · ihave #Hv := Hv
      have h := bigSepL2_replicate_left (Φ := fun _ => genValRel (GF := GF) locRel)
        (l := List.replicate n.toNat w) (x := v)
      rw [List.length_replicate] at h
      iapply h.mpr
      generalize n.toNat = m
      iinduction m with
      | zero =>
        rw [List.replicate_zero]
        iapply bigSepL_nil.mpr
        itrivial
      | succ m ihm =>
        rw [List.replicate_succ]
        iapply bigSepL_cons.mpr
        iframe Hv ihm
    iintro Hrel
    iapply Hcont $$ %lₜ %lₛ Ht' Hrel
  · iapply logRel_freeN locRel _ _ _ _ _ ?_ $$ IH IH₁
    intro n lₜ lₛ π Ψ hn
    iintro Ht Hv Hcont
    iapply sim_bij_free π lₜ lₛ Ψ n ∅ (by simp) $$ Hv Ht Hcont
  · iapply logRel_load locRel _ _ _ _ ?_ $$ IH
    intro lₜ lₛ π Ψ
    iintro Ht Hv Hcont
    iapply sim_bij_load π lₜ lₛ Ψ ∅ _ (by simp) hw $$ Hv Ht
    iintro %v %w H Ht
    iapply Hcont $$ %v %w Ht H
  · iapply logRel_store locRel _ _ _ _ _ _ ?_ $$ IH IH₁
    intro lₜ lₛ w v π Ψ
    iintro Ht Hl Hv Hcont
    rename_i o _ _ _ _
    cases o with
    | sc => iapply sim_bij_store_sc_empty $$ Hl Ht Hv Hcont
    | na1 => iapply sim_bij_store_na π _ _ _ _ _ ∅ (by simp) $$ Hl Ht Hv Hcont
    | na2 => exact False.elim (hw rfl)

@[rocq_alias simuliris.simulang.na_inv.refl.log_rel_refl]
theorem logRel_refl (e : Expr) (hw : ExprWf e) : ⊢ log_rel e e :=
  genLogRel_refl _ _ _ e na_logRel_structural hw

@[rocq_alias simuliris.simulang.na_inv.refl.log_rel_ctx]
theorem logRel_ctx (C : Ctx) (t s : Expr) (hw : CtxWf C) :
    ⊢ log_rel t s -∗ log_rel (fillCtx C t) (fillCtx C s) :=
  genLogRel_ctx _ _ _ C t s na_logRel_structural hw

@[rocq_alias simuliris.simulang.na_inv.refl.log_rel_func]
theorem logRel_func (x : Ident) (t s : Expr) (h : freeVars t ∪ freeVars s ⊆ {x}) :
    ⊢ log_rel t s -∗ funcRel (Λ := simpLang) (x, t) (x, s) :=
  genLogRel_func locRel (fun π => naLocs π ∅) x t s (fun _ _ _ => .rfl) h

end Refl
end Simuliris.SimuLang.NaInv
