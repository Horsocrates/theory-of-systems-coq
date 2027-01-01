(* EntanglementEntropy.v — partial sums of the series for −x·ln(x) over Q *)
From Stdlib Require Import QArith QArith_base Lia ZArith.
From Stdlib Require Import Lqa.
From Stdlib Require Import List.
Import ListNotations.
From ToS Require Import SeriesConvergence.
From ToS Require Import stdlib.DensityMatrix.
Open Scope Q_scope.

(** Von Neumann entropy: S = −Σ λ_i · ln(λ_i) *)
(** Over Q: −x·ln(x) as Taylor process *)
(** x·Σ_{k=1}^N (1−x)^k / k: the partial sum; the logarithm is a role-limit *)

Fixpoint neg_x_ln_x_aux (x : Q) (N : nat) : Q :=
  match N with
  | O => 0
  | S n => neg_x_ln_x_aux x n + x * Qpow (1 - x) (S n) / inject_Z (Z.of_nat (S n))
  end.

Definition neg_x_ln_x (x : Q) (N : nat) : Q := neg_x_ln_x_aux x N.

(** −0·ln(0) = 0 (by convention) *)
Lemma entropy_at_0_0 : neg_x_ln_x 0 0 == 0.
Proof. reflexivity. Qed.

Lemma entropy_at_0_1 : neg_x_ln_x 0 1 == 0.
Proof. unfold neg_x_ln_x, neg_x_ln_x_aux, Qpow, inject_Z. field. Qed.

Lemma entropy_at_0_3 : neg_x_ln_x 0 3 == 0.
Proof. unfold neg_x_ln_x, neg_x_ln_x_aux, Qpow, inject_Z. field. Qed.

(** −1·ln(1) = 0 *)
Lemma entropy_at_1_order1 : neg_x_ln_x 1 1 == 0.
Proof. unfold neg_x_ln_x, neg_x_ln_x_aux, Qpow, inject_Z. field. Qed.

(** −(1/2)·ln(1/2) at order 1: (1/2)·(1/2)/1 = 1/4 *)
Lemma half_entropy_1 : neg_x_ln_x (1#2) 1 == 1 # 4.
Proof. unfold neg_x_ln_x, neg_x_ln_x_aux, Qpow, inject_Z. field. Qed.

(** −(1/2)·ln(1/2) at order 2: 1/4 + (1/2)·(1/4)/2 = 1/4 + 1/16 = 5/16 *)
Lemma half_entropy_2 : neg_x_ln_x (1#2) 2 == 5 # 16.
Proof. unfold neg_x_ln_x, neg_x_ln_x_aux, Qpow, inject_Z. field. Qed.

(** −(1/2)·ln(1/2) at order 3 *)
Lemma half_entropy_3 : neg_x_ln_x (1#2) 3 == 1 # 3.
Proof. vm_compute. reflexivity. Qed.

(** (1/2)·ln(2) = 0.3466 (numerical value, not a theorem) *)
(** Orders 1, 2, 3: 1/4, 5/16, 1/3 (half_entropy_1, half_entropy_2, half_entropy_3) *)

(** ★ TWICE THE SUM AT x = 1/2 *)
(** Reading: the reduced state of a Bell pair has eigenvalues 1/2 and 1/2; psi_bell of DensityMatrix.v is not used here *)
Definition bell_entropy (N : nat) : Q := 2 * neg_x_ln_x (1#2) N.

Lemma bell_entropy_1 : bell_entropy 1 == 1 # 2.
Proof. unfold bell_entropy. rewrite half_entropy_1. field. Qed.

Lemma bell_entropy_2 : bell_entropy 2 == 5 # 8.
Proof. unfold bell_entropy. rewrite half_entropy_2. field. Qed.

Lemma bell_entropy_3 : bell_entropy 3 == 2 # 3.
Proof. unfold bell_entropy. rewrite half_entropy_3. field. Qed.

(** ln(2) = 0.6931 (numerical value, not a theorem); convergence is not proved here *)
(** Orders 1, 2, 3: 1/2, 5/8, 2/3 (bell_entropy_1, bell_entropy_2, bell_entropy_3) *)

Lemma bell_entropy_positive : 0 < bell_entropy 1.
Proof. rewrite bell_entropy_1. lra. Qed.

Lemma bell_entropy_increasing : bell_entropy 1 < bell_entropy 2.
Proof. rewrite bell_entropy_1, bell_entropy_2. lra. Qed.

Lemma bell_entropy_increasing2 : bell_entropy 2 < bell_entropy 3.
Proof. rewrite bell_entropy_2, bell_entropy_3. lra. Qed.

(** ★ THE EMPTY SUM: order N = 0 at x = 1/2 *)
(** The case λ = 1 of a product state is entropy_at_1_order1 *)
Lemma bell_entropy_order_0 : bell_entropy 0 == 0.
Proof. unfold bell_entropy, neg_x_ln_x, neg_x_ln_x_aux. field. Qed.

(** ★ AREA LAW: a horizon, not proved here *)
(** No region, boundary or gap occurs in the statements of this file. *)
(** The number 289/384 (gap_at_beta_1 in gauge/ExactMassGap.v (removed on 2027-01-01)) is not used. *)
(** The summary below collects the values at orders 0, 1, 2, 3. *)

Theorem bell_entropy_orders_0_to_3 :
  bell_entropy 0 == 0 /\
  bell_entropy 1 == 1 # 2 /\
  bell_entropy 2 == 5 # 8 /\
  bell_entropy 3 == 2 # 3 /\
  0 < bell_entropy 1.
Proof.
  split; [|split; [|split; [|split]]].
  - exact bell_entropy_order_0.
  - exact bell_entropy_1.
  - exact bell_entropy_2.
  - exact bell_entropy_3.
  - exact bell_entropy_positive.
Qed.

(* 24.12.2026: the counter entropy_count := 14 was removed: it did not equal the number of statements proved in this file (15). *)
