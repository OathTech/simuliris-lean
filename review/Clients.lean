/-
Released under the BSD 3-Clause license as described in LICENSE.
-/
module

public import Simuliris

/-! Clients of the tactic and instance interfaces, paired with Clients.v. -/

namespace Simuliris

namespace SimuLang.Review
open Iris Iris.BI SimpLang
local stepindex Nat
local bi (IProp GF)
variable {GF : BundledGFunctors} [SHeapGS GF] [SHeapInv GF]
local notation "tred" => targetRed (Λ := simpLang)

open Lean Elab Tactic in
local elab "retry_target_if " lem:pmTerm : tactic =>
  SimProof.targetApplyCore lem SimProof.applyHyp fun retry => do
    evalTactic (← `(tactic| target_if_true))
    retry ()

example (t : Expr) (Ψ : Expr → IProp GF) :
    ⊢ tred t Ψ -∗ tred (.ite sl(#true) t t) Ψ := by
  iintro H
  fail_if_success target_apply H
  retry_target_if H

end SimuLang.Review

namespace StackedBorrows.Review
open BorLang Iris Iris.BI
open scoped SimProof
local stepindex Nat
local bi (IProp GF)
variable {GF : BundledGFunctors} [SBorGS GF]

-- Changing the name of Kₜ alone is sufficient to break the rule application.
theorem renamed {ctxT Kₛ : Ectx} {Δ : IProp GF} {Φ : Expr → Expr → IProp GF}
    {eₜ : Expr} {fₜ : Expr → Expr} {eₛ : Expr} {fₛ : Expr → Expr} {π : ThreadId}
    (ht : fₜ = fun t => fill ctxT t) (hs : fₛ = fun u => fill Kₛ u)
    (h : Δ ⊢ sim (Λ := borLang)
      (fun t u => simExpr (Λ := borLang) Φ π (fₜ (ofResult t)) (fₛ (ofResult u))) π eₜ eₛ) :
    Δ ⊢ simExpr (Λ := borLang) Φ π (fill ctxT eₜ) (fill Kₛ eₛ) :=
  tac_sim_bind_val ht hs h

-- The same rule succeeds by its global name but fails as a local term.
example (π : ThreadId) :
    ⊢ sim (Λ := borLang) rrel π sb(let: x := #[.int 1] in x) sb(let: x := #[.int 1] in x) := by
  fail_if_success sim_bind_base renamed (.val _) (.val _)
  have localBind := @tac_sim_bind_val
  fail_if_success sim_bind_base localBind (.val _) (.val _)
  clear localBind
  sim_bind_base tac_sim_bind_val (.val _) (.val _)
  sim_val
  sim_pures
  sim_val
  imodintro
  rw [(rrel_valueRel ..).to_eq]
  iapply valueRel_int

end StackedBorrows.Review

namespace TreeBorrows.Review
open BorLang Iris Iris.BI
open scoped SimProof
local stepindex Nat
local bi (IProp GF)
variable {GF : BundledGFunctors} [SBorGS GF]

-- The same rule succeeds by its global name but fails as a local term.
example (π : ThreadId) :
    ⊢ sim (Λ := borLang) rrel π tb(let: x := #[.int 1] in x) tb(let: x := #[.int 1] in x) := by
  have localBind := @tac_sim_bind_val
  fail_if_success sim_bind_base localBind (.val _) (.val _)
  clear localBind
  sim_bind_base tac_sim_bind_val (.val _) (.val _)
  sim_val
  sim_pures
  sim_val
  imodintro
  rw [(rrel_valueRel ..).to_eq]
  iapply valueRel_int

end TreeBorrows.Review

section Orders
open Playground
variable {L : Type} [HasEquiv.{_,0} L] {r s : L → L → Prop}
    [lr : Lattice L r] [ls : Lattice L s]
include lr ls

example (x : L) : r x (top (leq := r)) := top_upper_bound (leq := r) x
example (x : L) : s x (top (leq := s)) := top_upper_bound x

example : (inferInstance : Lattice L r) = lr := rfl
example : (inferInstance : Lattice L s) = ls := rfl
example (P : L → Prop) : Lattice.sup (leq := r) P = lr.sup P := rfl
end Orders

section Heaps
open Iris
variable {GF : BundledGFunctors}
    [g₁ : GenSimHeapGS Nat Nat Bool Bool GF] [hb₁ : GenHeapBijGS Nat Nat Bool Bool GF]
    [g₂ : GenSimHeapGS Nat Nat Nat Nat GF] [hb₂ : GenHeapBijGS Nat Nat Nat Nat GF]

example (R : Bool → Bool → IProp GF) : IProp GF := genHeapBijInv (g := g₁) R
example (R : Nat → Nat → IProp GF) : IProp GF := genHeapBijInv (g := g₂) R

example (R : Bool → Bool → IProp GF) :
    genHeapBijInv (Lₜ := Nat) (Lₛ := Nat) R = genHeapBijInv (hb := hb₁) R := rfl
example (R : Nat → Nat → IProp GF) :
    genHeapBijInv (Lₜ := Nat) (Lₛ := Nat) R = genHeapBijInv (hb := hb₂) R := rfl
example : (inferInstance : GenHeapBijGS Nat Nat Bool Bool GF) = hb₁ := rfl
example : (inferInstance : GenHeapBijGS Nat Nat Nat Nat GF) = hb₂ := rfl
example (t s : Nat) :
    genHeapBijElem (g := g₁) t s = genHeapBijElem (hb := hb₁) t s := rfl
example (t s : Nat) :
    genHeapBijElem (Vₜ := Bool) (GF := GF) t s =
      genHeapBijElem (Vₛ := Bool) (GF := GF) t s := rfl
end Heaps

section NamedHeaps
open Iris
variable {GF : BundledGFunctors}
    [g₁ : GenSimHeapGS Nat Nat Nat Nat GF]
    [hb₁ : GenHeapBijGS Nat Nat Nat Nat GF (g := g₁)]
    [pre₁ : GenHeapBijGpreS Nat Nat Nat Nat GF (g := g₁)]
    [g₂ : GenSimHeapGS Nat Nat Nat Nat GF]
    [hb₂ : GenHeapBijGS Nat Nat Nat Nat GF (g := g₂)]
    [pre₂ : GenHeapBijGpreS Nat Nat Nat Nat GF (g := g₂)]

example : (inferInstance : GenHeapBijGS Nat Nat Nat Nat GF (g := g₁)) = hb₁ := rfl
example : (inferInstance : GenHeapBijGS Nat Nat Nat Nat GF (g := g₂)) = hb₂ := rfl
example : (inferInstance : GenHeapBijGpreS Nat Nat Nat Nat GF (g := g₁)) = pre₁ := rfl
example : (inferInstance : GenHeapBijGpreS Nat Nat Nat Nat GF (g := g₂)) = pre₂ := rfl
example (R : Nat → Nat → IProp GF) :
    genHeapBijInv (g := g₁) R = genHeapBijInv (g := g₁) (hb := hb₁) R := rfl
example (R : Nat → Nat → IProp GF) :
    genHeapBijInv (g := g₂) R = genHeapBijInv (g := g₂) (hb := hb₂) R := rfl
end NamedHeaps

section PreUses
open Iris Iris.Algebra
variable {GF : BundledGFunctors}
    [g : GenSimHeapGS Nat Nat Bool Nat GF]
    [pre : GenHeapBijGpreS Nat Nat Bool Nat GF] [h : GenHeapBijGS Nat Nat Bool Nat GF]
example : GenHeapBijGpreS.genHeapBijPreBijG (Lₜ := Nat) (Lₛ := Nat) (GF := GF) =
    pre.genHeapBijPreBijG := rfl
example : GenHeapBijGS.genHeapBijName (Lₜ := Nat) (Lₛ := Nat) (GF := GF) =
    h.genHeapBijName := rfl
end PreUses

end Simuliris
