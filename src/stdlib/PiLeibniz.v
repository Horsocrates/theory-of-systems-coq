(** * PiLeibniz.v -- π via Leibniz series: π/4 = 1 - 1/3 + 1/5 - ...
    Elements: leibniz_sum, pi_leibniz, oscillation, convergence
    Roles:    partial sums over Q; pi itself is a role-limit outside the statements
    Rules:    each partial sum is an exact Q; sums K = 0..4 are compared to each other
    Status:   Stdlib
    STATUS: 14 Qed, 0 Admitted, 0 new axioms
    Author: Horsocrates | Date: March 2026
*)

From Stdlib Require Import QArith Qabs Lia ZArith List.
From Stdlib Require Import Lqa.
Import ListNotations.

Open Scope Q_scope.

(* ================================================================== *)
(*  LEIBNIZ PARTIAL SUM                                                *)
(* ================================================================== *)

Fixpoint Qpow_pi (q : Q) (n : nat) : Q :=
  match n with O => 1 | S k => q * Qpow_pi q k end.

(** Leibniz term k: (-1)^k / (2k+1) *)
Definition leibniz_term (k : nat) : Q :=
  Qpow_pi (-(1)) k / inject_Z (Z.of_nat (2*k+1)).

(** π/4 ≈ Σ_{k=0}^{K} (-1)^k / (2k+1) *)
Fixpoint leibniz_sum (K : nat) : Q :=
  match K with
  | O => leibniz_term 0
  | S k => leibniz_sum k + leibniz_term (S k)
  end.

Definition pi_leibniz (K : nat) : Q := 4 * leibniz_sum K.

(* ================================================================== *)
(*  CONCRETE VALUES                                                    *)
(* ================================================================== *)

Lemma pi_leib_0 : pi_leibniz 0 == 4.
Proof. vm_compute. reflexivity. Qed.

Lemma pi_leib_1 : pi_leibniz 1 == 8#3.
Proof. vm_compute. reflexivity. Qed.

Lemma pi_leib_2 : pi_leibniz 2 == 52#15.
Proof. vm_compute. reflexivity. Qed.

Lemma pi_leib_3 : pi_leibniz 3 == 304#105.
Proof. vm_compute. reflexivity. Qed.

Lemma pi_leib_4 : pi_leibniz 4 == 1052#315.
Proof. vm_compute. reflexivity. Qed.

(* ================================================================== *)
(*  OSCILLATION                                                        *)
(* ================================================================== *)

(** Neighbouring partial sums go down, up, down for K = 0..3 *)
Lemma pi_leib_osc_01 : pi_leibniz 1 < pi_leibniz 0.
Proof. rewrite pi_leib_0, pi_leib_1. lra. Qed.

Lemma pi_leib_osc_12 : pi_leibniz 1 < pi_leibniz 2.
Proof. rewrite pi_leib_1, pi_leib_2. lra. Qed.

Lemma pi_leib_osc_23 : pi_leibniz 3 < pi_leibniz 2.
Proof. rewrite pi_leib_2, pi_leib_3. lra. Qed.

Theorem pi_leib_oscillates :
  pi_leibniz 1 < pi_leibniz 0 /\
  pi_leibniz 1 < pi_leibniz 2 /\
  pi_leibniz 3 < pi_leibniz 2.
Proof.
  split; [|split].
  - exact pi_leib_osc_01.
  - exact pi_leib_osc_12.
  - exact pi_leib_osc_23.
Qed.

(* ================================================================== *)
(*  BOUNDS: the sum at K=4 lies between the sums at K=3 and K=2        *)
(* ================================================================== *)

Lemma pi_leib_3_lt_4_lt_2 :
  pi_leibniz 3 < pi_leibniz 4 /\
  pi_leibniz 4 < pi_leibniz 2.
Proof.
  rewrite pi_leib_2, pi_leib_3, pi_leib_4.
  split; lra.
Qed.

(** Distance between neighbouring sums; compared below at K = 1 and 2 *)
Definition leibniz_step (K : nat) : Q :=
  Qabs (pi_leibniz (S K) - pi_leibniz K).

Lemma leib_step_1 : leibniz_step 1 == 4#5.
Proof. unfold leibniz_step. rewrite pi_leib_1, pi_leib_2. vm_compute. reflexivity. Qed.

Lemma leib_step_2 : leibniz_step 2 == 4#7.
Proof. unfold leibniz_step. rewrite pi_leib_2, pi_leib_3. vm_compute. reflexivity. Qed.

Lemma leib_step_decreasing : leibniz_step 2 < leibniz_step 1.
Proof. rewrite leib_step_1, leib_step_2. lra. Qed.

(** SYNTHESIS *)
Theorem pi_leibniz_synthesis :
  pi_leibniz 0 == 4 /\
  pi_leibniz 4 == 1052#315 /\
  pi_leibniz 3 < pi_leibniz 4 /\
  pi_leibniz 4 < pi_leibniz 2 /\
  leibniz_step 2 < leibniz_step 1.
Proof.
  split; [|split; [|split; [|split]]].
  - exact pi_leib_0.
  - exact pi_leib_4.
  - exact (proj1 pi_leib_3_lt_4_lt_2).
  - exact (proj2 pi_leib_3_lt_4_lt_2).
  - exact leib_step_decreasing.
Qed.
