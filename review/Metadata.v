(* Mixed payloads at base_logic/gen_sim_heap.v:69–76, pin 669e5f6. *)
From simuliris.base_logic Require Import gen_sim_heap.
From iris.proofmode Require Import proofmode.
From stdpp Require Import countable strings gmap.
Import uPred.

Definition zero := Ascii.ascii_of_nat 0.
Definition hi := Ascii.ascii_of_nat 255.
Definition mixed := String.String zero (String.String hi String.EmptyString).

Example payload_codes :
  [encode true; encode false; encode 1%Z; encode (-1)%Z;
   encode (@None nat); encode (Some 0%nat); encode (0%nat, 0%nat);
   encode (String.String zero String.EmptyString); encode hi; encode mixed;
   encode [true; false]; encode (Some (false, (-2)%Z)); encode (Some (@None bool));
   encode (inr true : nat + bool); encode (0%nat, Some (true, false)); encode [zero]] =
  [1; 2; 2; 3; 1; 2; 3; 256; 511; 130816; 104; 39; 2; 3; 137; 393216]%positive.
Proof. reflexivity. Qed.

Definition small_map : gmap nat bool := <[1%nat := true]> (<[0%nat := false]> ∅).
Example map_code : encode small_map = 25520%positive.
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
