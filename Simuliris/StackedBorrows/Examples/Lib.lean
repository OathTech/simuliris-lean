/-
Copyright (c) Iris developers and Simuliris developers
Released under the BSD 3-Clause license as described in LICENSE.
Port of simuliris/theories/stacked_borrows/examples/lib.v at 669e5f6.
-/
module

public import Simuliris.Simulation.Lifting
public import Simuliris.StackedBorrows.PrimitiveLaws
public import Simuliris.StackedBorrows.Proofmode
public import Simuliris.StackedBorrows.StepsProgress

/-! Allocation and retagging of the local variable used by the examples. -/

@[expose] public section

namespace Simuliris.StackedBorrows.Examples
open BorLang Iris Iris.BI
open scoped SimProof

local stepindex Nat
local bi (IProp GF)

@[rocq_alias simuliris.stacked_borrows.examples.lib.new_place]
abbrev newPlace (T : Ty) (v : Expr) : Expr :=
  sb(let: x := ~(.alloc T) in x <- ~v ;; x)

@[rocq_alias simuliris.stacked_borrows.examples.lib.retag_place]
def retagPlace (p : Expr) (pk : PointerKind) (T : Ty) (kind : RetagKind) (c : Expr) : Expr :=
  sb(let: p := ~p in p <- ~(.retag (.copy sb(p)) c pk T kind))

@[rocq_alias simuliris.stacked_borrows.examples.lib.sim_new_place_local]
theorem sim_new_place_local {GF : BundledGFunctors} [SBorGS GF] (T : Ty) (vt vs : Value)
    (π : ThreadId) (Φ : Expr → Expr → IProp GF) :
    ⊢ ⌜vt.length = vs.length⌝ -∗
      (∀ t l, ⌜vs.length = tsize T⌝ -∗ ⌜vt.length = tsize T⌝ -∗
        t $$ᵏ .local_ -∗ l ↦t∗[.local_]{t} vt -∗ l ↦s∗[.local_]{t} vs -∗
        simExpr (Λ := borLang) Φ π
          (ofResult (.place l (.tagged t) T)) (ofResult (.place l (.tagged t) T))) -∗
      simExpr (Λ := borLang) Φ π (newPlace T (.val vt)) (newPlace T (.val vs)) := by
  dsimp only [ofResult_place]
  iintro %hlen Hsim
  unfold newPlace
  sim_bind (.alloc _) (.alloc _)
  iapply sim_alloc_local
  iintro %t %l Htag Ht Hs
  iapply simExpr_base (Λ := borLang)
  sim_pures
  source_bind (.write _ _)
  iapply sourceRed_safe_implies (Λ := borLang) (vs.length = tsize T) _ _ _
    (fun P σ => safe_implies_write_weak P σ l (.tagged t) T vs)
  iintro %hsize
  iapply source_write_local _ vs T l t _ _ List.length_replicate hsize $$ Htag Hs
  iintro Hs Htag
  source_finish
  target_bind (.write _ _)
  iapply target_write_local _ vt T l t _ List.length_replicate (hlen.trans hsize) $$ Htag Ht
  iintro Ht Htag
  target_finish
  sim_pures
  iapply Hsim $$ %t %l %hsize %(hlen.trans hsize) Htag Ht Hs

@[rocq_alias simuliris.stacked_borrows.examples.lib.new_place_safe_reach]
theorem newPlace_safe_reach (P : Prog) (σ : State) (T : Ty) (r : Result) :
    SafeReach (Λ := borLang) P (newPlace T (ofResult r)) σ
      (fun _ _ => ∃ v, r = .val v ∧ v.length = tsize T) := by
  unfold newPlace
  safe_reach_bind (.alloc _)
  refine safe_reach_base_step (Λ := borLang) P _ _ _ _ _ (alloc_base_step P σ T) ?_
  refine safe_reach_refl (Λ := borLang) P _ _ _ ?_
  safe_reach_bind (.let_ _ _ _)
  refine safe_reach_pure (Λ := borLang) _ _ _ _ P _ _ (hp := pure_iota_place _ _ _ _ _) trivial ?_
  refine safe_reach_refl (Λ := borLang) P _ _ _ ?_
  cases r <;> simp only [ofResult, subst', subst, ↓reduceIte]
  · safe_reach_bind (.write _ _)
    refine safe_reach_safe_implies (Λ := borLang) _ _ _ P _ (hi := safe_implies_write _ _ _ _ _ _) ?_
    rintro ⟨-, -, h⟩
    refine safe_reach_refl (Λ := borLang) P _ _ _ ?_
    exact safe_reach_refl (Λ := borLang) P _ _ _ ⟨_, rfl, h⟩
  · safe_reach_bind (.write _ _)
    exact safe_reach_safe_implies (Λ := borLang) _ _ _ P _
      (hi := safe_implies_write_place_right _ _ _ _ _ _ _ _) False.elim

end Simuliris.StackedBorrows.Examples
