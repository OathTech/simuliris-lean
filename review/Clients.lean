/-
Released under the BSD 3-Clause license as described in LICENSE.
-/
module

import Simuliris

/-! These examples record the current client differences in DISCUSSION.md.
A successful repair will invalidate the corresponding negative check. -/

namespace Simuliris

#check SimuLang.SimProof.targetApplyCore
#check SimuLang.SimProof.sourceApplyCore
#check SimuLang.SimProof.simApplyCore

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

example (x : L) : r x (@top L r _ lr) := by
  fail_if_success have _ : Lattice L r := inferInstance
  exact @top_upper_bound L r _ lr x

example (x : L) : s x (top (leq := s)) := top_upper_bound x

end Orders

section Heaps
open Iris
variable {GF : BundledGFunctors}
    [g₁ : GenSimHeapGS Nat Nat Bool Bool GF] [hb₁ : GenHeapBijGS Nat Nat Bool Bool GF]
    [g₂ : GenSimHeapGS Nat Nat Nat Nat GF] [hb₂ : GenHeapBijGS Nat Nat Nat Nat GF]

example (R : Bool → Bool → IProp GF) : IProp GF := by
  fail_if_success exact genHeapBijInv (g := g₁) R
  exact genHeapBijInv (g := g₁) (hb := hb₁) R

example (R : Nat → Nat → IProp GF) : IProp GF := genHeapBijInv (g := g₂) R

end Heaps

end Simuliris
