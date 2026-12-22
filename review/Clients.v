(* Client checks against Simuliris at 669e5f6. See DISCUSSION.md. *)
From simuliris.simulation Require slsls language.
From simuliris.simulang Require proofmode.
From simuliris.stacked_borrows Require proofmode.
From simuliris.tree_borrows Require early_proofmode.
From iris.prelude Require prelude.
From simuliris.playground Require fixpoints.
From simuliris.base_logic Require gen_sim_heap gen_heap_bij.

Module Apply.
Import simuliris.simulation.slsls simuliris.simulation.language.
Import simuliris.simulang.proofmode.
Section Retry.
Context `{!sheapGS Σ} `{sheapInv Σ}.
Lemma retry (t : expr) (Ψ : expr → iProp Σ) :
  ⊢ target_red t Ψ -∗ target_red (If (LitV (LitBool true)) t t) Ψ.
Proof.
  iIntros "H".
  target_apply_core "H" ltac:(fun H => iApplyHyp H)
    ltac:(fun cont => target_if_true; []; cont ()).
Qed.
Lemma source_retry (t : expr) π (Ψ : expr → iProp Σ) :
  ⊢ source_red t π Ψ -∗
    source_red (If (LitV (LitBool false)) t (If (LitV (LitBool false)) t t)) π Ψ.
Proof.
  iIntros "H".
  source_apply_core "H" ltac:(fun H => iApplyHyp H)
    ltac:(fun cont => source_if_false; []; cont ()).
Qed.
End Retry.
End Apply.

Module Stacked.
Import simuliris.stacked_borrows.proofmode.
Section LocalRule.
Context `{!sborGS Σ}.
Definition eq_val (r s : result) : iProp Σ := ⌜r = s⌝.
Lemma under_let π :
  ⊢ (let: "x" := #[ScInt 1] in "x") ⪯{π} (#[ScInt 1]) {{ eq_val }}.
Proof.
  pose (swapped := fun Kt Ks => tac_sim_bind_val Ks Kt).
  Fail sim_bind_base swapped (Val _) (Val _).
  pose (local_bind := tac_sim_bind_val).
  sim_bind_base local_bind (Val _) (Val _).
  sim_val. sim_pures. sim_val. eauto.
Qed.
End LocalRule.
End Stacked.

Module Tree.
Import simuliris.tree_borrows.early_proofmode.
Section LocalRule.
Context `{!sborGS Σ}.
Definition eq_val (r s : result) : iProp Σ := ⌜r = s⌝.
Lemma under_let π :
  ⊢ (let: "x" := #[ScInt 1] in "x") ⪯{π} (#[ScInt 1]) {{ eq_val }}.
Proof.
  pose (swapped := fun Kt Ks => tac_sim_bind_val Ks Kt).
  Fail sim_bind_base swapped (Val _) (Val _).
  pose (local_bind := tac_sim_bind_val).
  sim_bind_base local_bind (Val _) (Val _).
  sim_val. sim_pures. sim_val. eauto.
Qed.
End LocalRule.
End Tree.

Module Orders.
Import iris.prelude.prelude.
Import simuliris.playground.fixpoints.
Section TwoOrders.
Context {L : Type} `{!Equiv L} {r s : relation L} `{!Lattice L r} `{!Lattice L s}.
Goal ∀ x, r x (top (leq:=r)). Proof. exact (top_upper_bound (leq:=r)). Qed.
Goal ∀ x, s x (top (leq:=s)). Proof. exact (top_upper_bound (leq:=s)). Qed.
End TwoOrders.
End Orders.

Module Heaps.
Import simuliris.base_logic.gen_sim_heap simuliris.base_logic.gen_heap_bij.
Section TwoHeaps.
Context {Σ : gFunctors}.
Context {g1 : gen_sim_heapGS nat nat bool bool Σ}.
Context {h1 : gen_heap_bijGS (L_t := nat) (L_s := nat) (V_t := bool) (V_s := bool) (Σ := Σ)}.
Context {g2 : gen_sim_heapGS nat nat nat nat Σ}.
Context {h2 : gen_heap_bijGS (L_t := nat) (L_s := nat) (V_t := nat) (V_s := nat) (Σ := Σ)}.
Definition inv1 (R : bool → bool → iProp Σ) := gen_heap_bij_inv (L_t := nat) (L_s := nat) R.
Definition inv2 (R : nat → nat → iProp Σ) := gen_heap_bij_inv (L_t := nat) (L_s := nat) R.
Definition by_target (t s : nat) : iProp Σ := gen_heap_bij_elem (V_t := bool) t s.
Definition by_source (t s : nat) : iProp Σ := gen_heap_bij_elem (V_s := bool) t s.
Example same_elem t s : by_target t s = by_source t s.
Proof. reflexivity. Qed.
End TwoHeaps.
End Heaps.
