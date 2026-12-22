/-
Copyright (c) The Iris-Lean Contributors
Released under Apache 2.0 as described in third_party/iris-lean/LICENSE.
Adapted from Iris/HeapLang/ProofMode.lean:677–685 at dd3afcc7.
Authors: Fernando Leal, Klaus Kraßnitzer
-/
module

public import Iris.ProofMode

/-! Splitting a named hypothesis off a proof-mode environment. -/

@[expose] public section

namespace Simuliris
open Iris Iris.BI

/-- The environment split of Iris's `envs_lookup_split`, keeping the persistence flag
on both occurrences. The remaining context is the one returned by `Hyps.removeG`. -/
theorem lookup_split_boxed {PROP : Type _} [BI PROP] {Δ Δ' P : PROP} {b : Bool}
    (hsplit : Δ ⊣⊢ Δ' ∗ □?b P) : Δ ⊢ □?b P ∗ (□?b P -∗ Δ) :=
  hsplit.mp.trans (sep_comm.mp.trans (sep_mono_right (wand_intro hsplit.mpr)))

/-- For a read, use the returned spatial entry or restore the saved persistent copy. -/
theorem lookup_split {PROP : Type _} [BI PROP] {Δ Δ' P : PROP} [Affine P] {b : Bool}
    (hsplit : Δ ⊣⊢ Δ' ∗ □?b P) : Δ ⊢ P ∗ (P -∗ Δ) := by
  refine (lookup_split_boxed hsplit).trans ?_
  match b with
  | false => exact .rfl
  | true =>
    refine (sep_mono_left intuitionistically_sep_idem.mpr).trans (sep_assoc.mp.trans ?_)
    exact sep_mono intuitionistically_elim (wand_intro (sep_elim_left.trans wand_elim_right))

/-- Spatial single-entry instance of `envs_simple_replace_sound`. -/
theorem replace_spatial {PROP : Type _} [BI PROP] {Δ Δ' P : PROP} (Q : PROP)
    (hsplit : Δ ⊣⊢ Δ' ∗ P) : Δ ⊢ P ∗ (Q -∗ Δ' ∗ Q) :=
  hsplit.mp.trans (sep_comm.mp.trans (sep_mono_right (wand_intro .rfl)))

end Simuliris
