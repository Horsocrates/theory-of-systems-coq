(** * SU3Attempt.v — The count n²-1 and the number of pairs of n objects
    Elements: SU(n) dimensions, Lie algebra decomposition, Gell-Mann traces
    Roles:    natural numbers only; the group and its matrices are not defined
    Rules:    n²-1 = 2·C(n,2) + (n-1), checked at n = 2, 3, 4
    Status:   Stdlib
    STATUS: 14 Qed, 0 Admitted, 0 new axioms
    Author: Horsocrates | Date: March 2026
*)

From Stdlib Require Import QArith Qabs.
From Stdlib Require Import Lqa.
From Stdlib Require Import Lia.
Open Scope Q_scope.

(* ================================================================== *)
(*  SU(n) DIMENSION FORMULA                                            *)
(*  dim su(n) = n² - 1                                                *)
(* ================================================================== *)

Definition su_dim (n : nat) : nat := (n * n - 1)%nat.

Lemma su2_dim : su_dim 2%nat = 3%nat.
Proof. reflexivity. Qed.

Lemma su3_dim : su_dim 3%nat = 8%nat.
Proof. reflexivity. Qed.

Lemma su4_dim : su_dim 4%nat = 15%nat.
Proof. reflexivity. Qed.

Lemma su5_dim : su_dim 5%nat = 24%nat.
Proof. reflexivity. Qed.

(* ================================================================== *)
(*  DECOMPOSITION: n²-1 = 2·C(n,2) + (n-1)                           *)
(*  Off-diagonal (pairs): 2·C(n,2) = n(n-1)                          *)
(*  Diagonal (Cartan): n-1                                             *)
(* ================================================================== *)

Definition off_diag (n : nat) : nat := (n * (n - 1))%nat.
Definition cartan_dim (n : nat) : nat := (n - 1)%nat.

Lemma decomposition_su2 :
  (off_diag 2 + cartan_dim 2)%nat = su_dim 2%nat.
Proof. reflexivity. Qed.

Lemma decomposition_su3 :
  (off_diag 3 + cartan_dim 3)%nat = su_dim 3%nat.
Proof. reflexivity. Qed.

Lemma decomposition_su4 :
  (off_diag 4 + cartan_dim 4)%nat = su_dim 4%nat.
Proof. reflexivity. Qed.

(* ================================================================== *)
(*  TWO DIAGONAL SUMS OF su(3): lambda_3 and lambda_8                 *)
(*  The matrices are not defined; that tr(lambda_i) = 0 for all       *)
(*  eight is not stated, only the two sums below are checked          *)
(* ================================================================== *)

(* lambda_3 = diag(1, -1, 0) *)
Definition gellmann_3_trace : Q := 1 + (-(1)) + 0.

(* lambda_8 = (1/sqrt(3)) * diag(1, 1, -2), trace = 0 *)
Definition gellmann_8_trace : Q := 1 + 1 + (-(2)).

Lemma gellmann_3_traceless : gellmann_3_trace == 0.
Proof. unfold gellmann_3_trace. ring. Qed.

Lemma gellmann_8_traceless : gellmann_8_trace == 0.
Proof. unfold gellmann_8_trace. ring. Qed.

(* ================================================================== *)
(*  DISTINCTION PLANES CONNECTION                                      *)
(*  n objects → C(n,2) = n(n-1)/2 distinction planes                  *)
(*  Each plane contributes 2 off-diagonal generators                   *)
(*  Plus n-1 diagonal generators (Cartan subalgebra)                  *)
(* ================================================================== *)

Definition distinction_planes (n : nat) : nat := Nat.div (n * (n - 1)) 2.

Lemma planes_3 : distinction_planes 3%nat = 3%nat.
Proof. reflexivity. Qed.

Lemma planes_4 : distinction_planes 4%nat = 6%nat.
Proof. reflexivity. Qed.

(* 2 * planes + cartan = su_dim *)
Lemma planes_to_generators_3 :
  (2 * distinction_planes 3 + cartan_dim 3)%nat = su_dim 3%nat.
Proof. reflexivity. Qed.

Lemma planes_to_generators_4 :
  (2 * distinction_planes 4 + cartan_dim 4)%nat = su_dim 4%nat.
Proof. reflexivity. Qed.

Theorem su3_attempt_synthesis :
  su_dim 3%nat = 8%nat /\
  (off_diag 3 + cartan_dim 3)%nat = su_dim 3%nat /\
  gellmann_3_trace == 0 /\
  gellmann_8_trace == 0.
Proof.
  split; [exact su3_dim|].
  split; [exact decomposition_su3|].
  split; [exact gellmann_3_traceless|].
  exact gellmann_8_traceless.
Qed.
