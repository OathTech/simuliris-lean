/-
Copyright (c) Iris developers and Simuliris developers
Released under the BSD 3-Clause license as described in LICENSE.
Port of simuliris/theories/simulang/behavior.v at 669e5f6.
-/
module

public import Simuliris.Logic.Satisfiable
public import Simuliris.Simulation.Behavior
public import Simuliris.SimuLang.Lang
public import Simuliris.SimuLang.Notation
public import Simuliris.SimuLang.Wf
public import Simuliris.SimuLang.GenValRel

/-! Observable behavior and contextual refinement of SimuLang programs. -/

@[expose] public section

namespace Simuliris.SimuLang
open SimpLang

/-- Both states start with the same well-formed globals. Initial values
cannot contain locations. Programs can still store pointers in globals. -/
@[rocq_alias simuliris.simulang.behavior.init_state]
def InitState (σₜ σₛ : State) : Prop :=
  ∃ gs : GMap Ident Val, GMap.Forall (fun _ v => ValWf v) gs ∧
    σₜ = stateInit gs ∧ σₛ = stateInit gs

@[rocq_alias simuliris.simulang.behavior.obs_val]
def ObsVal (vₜ vₛ : Val) : Prop :=
  match vₜ, vₛ with
  | .lit t, .lit s =>
    match t, s with
    | .loc _, .loc _ => True
    | _, _ => t = s
  | .pair t₁ t₂, .pair s₁ s₂ => ObsVal t₁ s₁ ∧ ObsVal t₂ s₂
  | .injL t, .injL s => ObsVal t s
  | .injR t, .injR s => ObsVal t s
  | _, _ => False
termination_by structural vₛ

@[rocq_alias simuliris.simulang.behavior.prog_ref]
def ProgRef := Simuliris.ProgRef (Λ := simpLang) InitState (Ident.ofString "main") sv(#()) ObsVal

@[rocq_alias simuliris.simulang.behavior.obs_val_refl]
instance obsVal_refl : Std.Refl ObsVal where
  refl v := by
    induction v with
    | lit l => cases l <;> simp [ObsVal]
    | pair _ _ ha hb => exact ⟨ha, hb⟩
    | injL _ h | injR _ h => exact h

@[instance, rocq_alias simuliris.simulang.behavior.obs_val_trans]
opaque obsVal_trans : Trans ObsVal ObsVal ObsVal := {
  trans {v₁ v₂ v₃} h₁ h₂ := by
    induction v₃ generalizing v₁ v₂ with
    | lit l =>
      cases v₂ with
      | lit k =>
        cases v₁ with
        | lit j =>
          cases l <;> cases k <;> simp [ObsVal] at h₂ <;> subst_vars <;>
            cases j <;> simp [ObsVal] at h₁ ⊢ <;> assumption
        | _ => cases h₁
      | _ => cases h₂
    | pair a b ha hb =>
      cases v₂ with
      | pair c d =>
        cases v₁ with
        | pair _ _ => exact ⟨ha h₁.1 h₂.1, hb h₁.2 h₂.2⟩
        | _ => cases h₁
      | _ => cases h₂
    | injL a ih =>
      cases v₂ with
      | injL _ =>
        cases v₁ with
        | injL _ => exact ih h₁ h₂
        | _ => cases h₁
      | _ => cases h₂
    | injR a ih =>
      cases v₂ with
      | injR _ =>
        cases v₁ with
        | injR _ => exact ih h₁ h₂
        | _ => cases h₁
      | _ => cases h₂
}

@[rocq_alias simuliris.simulang.behavior.prog_ref_refl]
theorem prog_ref_refl : ∀ p, ProgRef p p := by
  apply Simuliris.prog_ref_refl
  · rintro _ _ ⟨_, _, rfl, rfl⟩
    rfl
  · exact obsVal_refl.refl

@[rocq_alias simuliris.simulang.behavior.prog_ref_trans]
theorem prog_ref_trans : ∀ p₁ p₂ p₃, ProgRef p₁ p₂ → ProgRef p₂ p₃ → ProgRef p₁ p₃ := by
  apply Simuliris.prog_ref_trans
  · rintro _ _ ⟨_, _, rfl, rfl⟩
    rfl
  · exact fun _ _ _ => obsVal_trans.trans

/-- The second phase of a non-atomic operation is administrative. -/
@[rocq_alias simuliris.simulang.behavior.simulang_wf]
def SimulangWf : ExprHead → Prop
  | .val v => ValWf v
  | .load o | .store o => o ≠ .na2
  | _ => True

@[rocq_alias simuliris.simulang.behavior.expr_wf]
abbrev ExprWf := GenExprWf SimulangWf

@[rocq_alias simuliris.simulang.behavior.ectx_wf]
abbrev EctxWf := GenEctxWf SimulangWf

@[rocq_alias simuliris.simulang.behavior.ctx_wf]
abbrev CtxWf := GenCtxWf SimulangWf

@[rocq_alias simuliris.simulang.behavior.ctx_ref]
def CtxRef (eₜ eₛ : Expr) : Prop :=
  ∀ (C : Ctx) (fname x : Ident) (p : SimpLang.Prog),
    GMap.Forall (fun _ fn => ExprWf fn.2 ∧ freeVars fn.2 ⊆ {fn.1}) p →
    CtxWf C →
    freeVars (fillCtx C eₜ) ∪ freeVars (fillCtx C eₛ) ⊆ {x} →
    ProgRef (p.insert fname (x, fillCtx C eₜ)) (p.insert fname (x, fillCtx C eₛ))

@[rocq_alias simuliris.simulang.behavior.ctx_ref_refl]
theorem ctx_ref_refl : ∀ e, CtxRef e e := by
  intro e C fname x p hbodies hctx hfv
  apply prog_ref_refl

end Simuliris.SimuLang
