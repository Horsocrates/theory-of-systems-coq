(* PropagatorSynthesis.v *)
(* E/R/R: Elements = values of the typed-in path table chain_paths (up to 7 steps)
         Roles = numbers of paths from the edge of a chain; first Catalan numbers 1, 1, 2, 5
         Rules = concrete values only; the general Catalan law is not proved *)

Require Import QArith.
Require Import QArith.Qabs.
Require Import Lia.
Require Import ZArith.

From ToS Require Import stdlib.graph.GraphPropagator.

Open Scope Q_scope.

(* === Catalan connection === *)

Lemma catalan_return_sequence :
  chain_paths 0 0 == 1 /\
  chain_paths 2 0 == 1 /\
  chain_paths 4 0 == 2 /\
  chain_paths 6 0 == 5.
Proof.
  split; [| split; [| split]]; vm_compute; reflexivity.
Qed.

(* === One straight path to site n in n steps, n = 5, 6, 7 === *)

Lemma propagator_reaches_far :
  chain_paths 5 5 == 1 /\
  chain_paths 6 6 == 1 /\
  chain_paths 7 7 == 1.
Proof.
  split; [| split]; vm_compute; reflexivity.
Qed.

(* === Path counts at three interior places === *)

Lemma interior_growth :
  chain_paths 4 2 == 3 /\
  chain_paths 6 2 == 9 /\
  chain_paths 7 3 == 14.
Proof.
  split; [| split]; vm_compute; reflexivity.
Qed.

(* === Grand synthesis === *)

Theorem propagator_grand_synthesis :
  (* 1. Return path counts at 0, 4, 6 steps: Catalan numbers 1, 2, 5 *)
  chain_paths 0 0 == 1 /\
  chain_paths 4 0 == 2 /\
  chain_paths 6 0 == 5 /\
  (* 2. No return at steps 1 and 3 *)
  chain_paths 1 0 == 0 /\
  chain_paths 3 0 == 0 /\
  (* 3. Propagator reaches far sites *)
  chain_paths 7 5 > 0 /\
  (* 4. After two steps sites 0 and 2 have one path each *)
  chain_paths 2 0 == chain_paths 2 2.
Proof.
  split; [| split; [| split; [| split; [| split; [| split]]]]].
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
  - unfold chain_paths. unfold Qlt. simpl. lia.
  - vm_compute. reflexivity.
Qed.
