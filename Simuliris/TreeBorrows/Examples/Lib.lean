/-
Copyright (c) Iris developers and Simuliris developers
Released under the BSD 3-Clause license as described in LICENSE.
Port of simuliris/theories/tree_borrows/examples/lib.v at 669e5f6.
-/
module

public import Simuliris.Simulation.Lifting
public import Simuliris.TreeBorrows.PrimitiveLaws
public import Simuliris.TreeBorrows.Proofmode
public import Simuliris.TreeBorrows.StepsProgress

/-! Allocation and retagging of the local variable used by the examples. -/

@[expose] public section

namespace Simuliris.TreeBorrows.Examples
open BorLang Iris Iris.BI
open scoped SimProof

local stepindex Nat
local bi (IProp GF)

@[rocq_alias simuliris.tree_borrows.examples.lib.sizeof_scalar]
abbrev sizeofScalar : Nat := 1

@[rocq_alias simuliris.tree_borrows.examples.lib.new_place]
abbrev newPlace (sz : Nat) (v : Expr) : Expr :=
  tb(let: x := ~(.alloc sz) in x <- ~v ;; x)

@[rocq_alias simuliris.tree_borrows.examples.lib.retag_place]
def retagPlace (p : Expr) (pk : PointerKind) (im : InteriorMut) (sz : Nat)
    (kind : RetagKind) (c : Expr) : Expr :=
  tb(let: p := ~p in p <- ~(.retag (.copy tb(p)) c pk im sz kind))

@[rocq_alias simuliris.tree_borrows.examples.lib.write_entire_range]
theorem write_entire_range {T : Type _} (l : Int) (sz : Nat) (v v' : List T)
    (h : v.length = sz) (h' : v'.length = sz) : writeRange l l v' v = some v' := by
  unfold writeRange
  rw [ite_eq_left (by omega)]
  congr 1
  apply List.ext_getElem?
  intro i
  apply write_range_to_list_lookup
  rw [Int.sub_self, Int.toNat_zero]
  constructor
  · intro _
    rfl
  · intro hn
    rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]

@[rocq_alias simuliris.tree_borrows.examples.lib.sim_new_place_local]
theorem sim_new_place_local {GF : BundledGFunctors} [SBorGS GF] (sz : Nat) (vt vs : Value)
    (π : ThreadId) (Φ : Expr → Expr → IProp GF) :
    ⊢ ⌜vt.length = vs.length⌝ -∗
      (∀ t l, ⌜vs.length = sz⌝ -∗ ⌜vt.length = sz⌝ -∗
        t $$ᵏ .local_ -∗ l ↦t∗[.local_]{t} vt -∗ l ↦s∗[.local_]{t} vs -∗
        simExpr (Λ := borLang) Φ π
          (ofResult (.place l t sz)) (ofResult (.place l t sz))) -∗
      simExpr (Λ := borLang) Φ π (newPlace sz (.val vt)) (newPlace sz (.val vs)) := by
  dsimp only [ofResult_place]
  iintro %hlen Hsim
  unfold newPlace
  sim_bind (.alloc _) (.alloc _)
  iapply sim_alloc_local
  iintro %t %l Htag Ht Hs
  iapply simExpr_base (Λ := borLang)
  sim_pures
  source_bind (.write _ _)
  iapply sourceRed_safe_implies (Λ := borLang) (vs.length = sz) _ _ _
    (fun P σ => safe_implies_write_weak P σ l t sz vs)
  iintro %hsize
  iapply source_write_local _ vs sz l l vs t _ _
    (write_entire_range _ sz _ _ List.length_replicate hsize) rfl $$ Htag Hs
  iintro Hs Htag
  source_finish
  target_bind (.write _ _)
  iapply target_write_local _ vt sz l l vt t _
    (write_entire_range _ sz _ _ List.length_replicate (hlen.trans hsize)) rfl
    (hlen.trans hsize).symm $$ Htag Ht
  iintro Ht Htag
  target_finish
  sim_pures
  iapply Hsim $$ %t %l %hsize %(hlen.trans hsize) Htag Ht Hs

@[rocq_alias simuliris.tree_borrows.examples.lib.new_place_safe_reach]
theorem newPlace_safe_reach (P : Prog) (σ : State) (sz : Nat) (r : Result) :
    SafeReach (Λ := borLang) P (newPlace sz (ofResult r)) σ
      (fun _ _ => ∃ v, r = .val v ∧ v.length = sz) := by
  unfold newPlace
  safe_reach_bind (.alloc _)
  refine safe_reach_safe_implies (Λ := borLang) _ _ _ P _ (hi := safe_implies_alloc_strong _ _ _) ?_
  rintro ⟨hpos, hfresh⟩
  refine safe_reach_base_step (Λ := borLang) P _ _ _ _ _
    (BaseStep.headImpure σ _ _ _ _ _ _ _ _ _ (.alloc _ _) (.alloc _ _ _ hfresh hpos)) ?_
  refine safe_reach_refl (Λ := borLang) P _ _ _ ?_
  safe_reach_bind (.let_ _ _ _)
  refine safe_reach_pure (Λ := borLang) _ _ _ _ P _ _ (hp := pure_iota_place _ _ _ _ _) trivial ?_
  refine safe_reach_refl (Λ := borLang) P _ _ _ ?_
  cases r <;> simp only [ofResult, subst', subst, ↓reduceIte]
  · safe_reach_bind (.write _ _)
    refine safe_reach_safe_implies (Λ := borLang) _ _ _ P _ (hi := safe_implies_write_weak _ _ _ _ _ _) ?_
    intro h
    refine safe_reach_refl (Λ := borLang) P _ _ _ ?_
    exact safe_reach_refl (Λ := borLang) P _ _ _ ⟨_, rfl, h⟩
  · safe_reach_bind (.write _ _)
    exact safe_reach_safe_implies (Λ := borLang) _ _ _ P _
      (hi := safe_implies_write_place_right _ _ _ _ _ _ _ _) False.elim

end Simuliris.TreeBorrows.Examples
