(* Mixed payloads at base_logic/gen_sim_heap.v:69–76, pin 669e5f6. *)
From simuliris.base_logic Require Import gen_sim_heap.
From iris.proofmode Require Import proofmode.
From stdpp Require Import countable strings.
Import uPred.

Example payload_codes :
  [encode true; encode false; encode 1%Z; encode (-1)%Z;
   encode (@None nat); encode (Some 0%nat); encode (0%nat, 0%nat);
   encode (String.String (Ascii.ascii_of_nat 0) String.EmptyString)] =
  [1; 2; 2; 3; 1; 2; 3; 256]%positive.
Proof. reflexivity. Qed.

Section MixedPayloads.
Context {γh γm : gname} {Σ : gFunctors} `{!gen_heapGS_named nat nat Σ γh γm}.

Lemma true_is_zero l N : (meta l N true : iProp Σ) = meta l N 0%nat.
Proof. rw meta_unseal. reflexivity. Qed.

Lemma false_excludes_zero l N :
  meta l N false -∗ meta l N 0%nat -∗ ⌜False⌝.
Proof.
  rw -(true_is_zero l N).
  iIntros "A B". iDestruct (meta_agree with "A B") as %h. discriminate.
Qed.
End MixedPayloads.
