/-
Copyright (c) The Iris-Lean Contributors
Released under Apache 2.0 as described in LICENSE.iris-lean.
Adapted from Iris/HeapLang/ProofMode.lean:677–685 at dd3afcc7.
Authors: Fernando Leal, Klaus Kraßnitzer
-/
module

public import Iris.ProofMode

/-! Splitting a named hypothesis off a proof-mode environment. -/

@[expose] public section

namespace Simuliris
open Iris Iris.BI

/-- Eliminate a lookup certificate. For a persistent entry, keep a copy
of the boxed hypothesis to reconstruct the original environment. -/
theorem lookup_split {PROP : Type _} [BI PROP] {Δ Δ' P : PROP} [Affine P] {b : Bool}
    (hsplit : Δ ⊣⊢ Δ' ∗ □?b P) : Δ ⊢ P ∗ (P -∗ Δ) := by
  match b with
  | false => exact hsplit.1.trans (sep_comm.1.trans (sep_mono .rfl (wand_intro hsplit.2)))
  | true =>
    refine hsplit.1.trans ?_
    refine (sep_mono .rfl intuitionistically_sep_idem.2).trans ?_
    refine sep_left_comm.1.trans ?_
    exact sep_mono intuitionistically_elim (wand_intro (sep_elim_left.trans hsplit.2))

end Simuliris
