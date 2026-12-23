(** * HilbertAsProcess.v — Lists over Q: length, symmetric inner product, examples
    Elements: QState, inner_product, laplacian_eigenvalues
    Roles:    a state of N amplitudes is a list of length N, computed exactly
    Rules:    no family of spaces and no operator occurs in the statements
    STATUS:   11 Qed, 0 Admitted, 0 new axioms
    Author:   Horsocrates | Date: April 2026

    Standard QM: Hilbert space H = complete inner product space (AXIOM).
    Reading (horizon): the spaces {Q^N}_{N=1,2,...} as a process.
    The statements below concern single finite lists over Q.

    NOTE: the vector [3,4] (norm 5) used below is the 3-4-5 triple, now
    systematically DERIVED as param(1/2) in stdlib/PythagoreanTriples.v.
*)

From Stdlib Require Import QArith Lia ZArith List PeanoNat.
From Stdlib Require Import Lqa.
Import ListNotations.
Open Scope Q_scope.

From ToS Require Import process_qm.QuantumFromVibration.
From ToS Require Import process_qm.MeasurementProcess.

(* ================================================================ *)
(*  FINITE STATE AT EACH N                                           *)
(* ================================================================ *)

Lemma state_has_N_components : forall N,
  length (List.repeat (0:Q) N) = N.
Proof. intro N. apply repeat_length. Qed.

Lemma state_is_finite : forall psi : QState,
  exists n : nat, length psi = n.
Proof. intro psi. exists (length psi). reflexivity. Qed.

(* ================================================================ *)
(*  INNER PRODUCT EXACT OVER Q                                       *)
(* ================================================================ *)

Lemma ip_commutativity : forall psi phi : QState,
  inner_product psi phi == inner_product phi psi.
Proof.
  intro psi. induction psi as [| a rest IH]; intro phi.
  - destruct phi; reflexivity.
  - destruct phi as [| b ps].
    + reflexivity.
    + simpl. rewrite IH. ring.
Qed.

Lemma ip_pythagoras :
  inner_product [3; 4] [3; 4] == 25.
Proof. vm_compute. reflexivity. Qed.

Lemma ip_nonneg_self_concrete :
  0 <= inner_product [3; 4] [3; 4].
Proof. rewrite ip_pythagoras. lra. Qed.

(* ================================================================ *)
(*  TWO NUMERICAL FACTS ABOUT AN ENTERED LIST                        *)
(* ================================================================ *)

(** laplacian_eigenvalues is the entered list {0,2,4,2} *)
(** Spectral decomposition M = Sum lambda_k |k><k| is not proved here *)
(** Stated: the list has length 4, and 0 + 2 + 4 + 2 = 8 *)

Lemma eigenvalue_count_4 : length laplacian_eigenvalues = 4%nat.
Proof. reflexivity. Qed.

Lemma zero_two_four_two_sum_8 :
  0 + 2 + 4 + 2 == 8.
Proof. ring. Qed.

(** Continuous spectrum, eigenvalues dense as N -> infinity: *)
(** not proved here (horizon) *)
(** The two lists below, [0; 4] and laplacian_eigenvalues, have lengths 2 and 4 *)

(* ================================================================ *)
(*  PROCESS VIEW: N INCREASES                                        *)
(* ================================================================ *)

(** The list [0; 4] has length 2 *)
Lemma spectrum_N2 : length [0; 4] = 2%nat.
Proof. reflexivity. Qed.

(** The list laplacian_eigenvalues has length 4 *)
Lemma spectrum_N4 : length laplacian_eigenvalues = 4%nat.
Proof. reflexivity. Qed.

(** 2 < 4: the lengths of the two lists *)
Lemma list_length_2_lt_4 :
  (length ((0:Q) :: (4:Q) :: nil) < length laplacian_eigenvalues)%nat.
Proof. simpl. lia. Qed.

(** Uncertainty: MeasurementProcess.v compares N = 8 with N = 4 *)

(* ================================================================ *)
(*  SYNTHESIS                                                        *)
(* ================================================================ *)

Theorem inner_product_and_lists_summary :
  (* State is finite at each N *)
  (forall psi : QState, exists n, length psi = n) /\
  (* Inner product is commutative *)
  (forall psi phi, inner_product psi phi == inner_product phi psi) /\
  (* Pythagoras: |[3,4]|^2 = 25 *)
  inner_product [3; 4] [3; 4] == 25 /\
  (* The entered list of eigenvalues has length 4 *)
  length laplacian_eigenvalues = 4%nat /\
  (* 2 < 4: the lengths of the two lists *)
  (length ((0:Q) :: (4:Q) :: nil) < length laplacian_eigenvalues)%nat.
Proof.
  split; [exact state_is_finite |
  split; [exact ip_commutativity |
  split; [exact ip_pythagoras |
  split; [exact eigenvalue_count_4 |
  exact list_length_2_lt_4]]]].
Qed.
