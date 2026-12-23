(** * HausdorffDimension.v -- Steps 0, 1, 2 of the Cantor rule and the fraction 2/3
    Elements: cantor_count, cantor_width, cantor_log_ratio_approx, dim_process
    Roles:    cantor_log_ratio_approx → ratio of two typed-in fractions standing for ln(2), ln(3)
    Rules:    0 < 2/3 < 1; dim_process does not depend on K by definition
    Status:   Stdlib
    STATUS: 9 Qed, 0 Admitted, 0 new axioms
    Author: Horsocrates | Date: March 2026
*)

From Stdlib Require Import QArith Qabs Lia ZArith.
From Stdlib Require Import Lqa.

Open Scope Q_scope.

(* ================================================================== *)
(*  CANTOR MIDDLE-THIRD SET                                            *)
(* ================================================================== *)

(** Remove middle third repeatedly: [0,1] → [0,1/3]∪[2/3,1] → ...
    At step n: 2^n intervals of width 3^{-n}
    The notion of Hausdorff dimension is not defined here; the usual value ln(2)/ln(3) is a horizon *)

Definition cantor_count (n : nat) : nat := Nat.pow 2 n.

Definition cantor_width (n : nat) : Q :=
  1 / inject_Z (Z.of_nat (Nat.pow 3 n)).

Lemma cantor_count_0 : cantor_count 0 = 1%nat.
Proof. reflexivity. Qed.

Lemma cantor_count_1 : cantor_count 1 = 2%nat.
Proof. reflexivity. Qed.

Lemma cantor_count_2 : cantor_count 2 = 4%nat.
Proof. reflexivity. Qed.

Lemma cantor_width_0 : cantor_width 0 == 1.
Proof. unfold cantor_width. vm_compute. reflexivity. Qed.

Lemma cantor_width_1 : cantor_width 1 == 1#3.
Proof. unfold cantor_width. vm_compute. reflexivity. Qed.

Lemma cantor_width_2 : cantor_width 2 == 1#9.
Proof. unfold cantor_width. vm_compute. reflexivity. Qed.

(* ================================================================== *)
(*  HAUSDORFF DIMENSION                                                *)
(* ================================================================== *)

(** Over Q: ln(2) ≈ 2/3 (Padé), ln(3) ≈ 1 (Padé[1,1]: 2·(3-1)/(3+1) = 1)
    d = ln(2)/ln(3) ≈ (2/3)/1 = 2/3
    ln(2)/ln(3) ≈ 0.6309, 2/3 is 5.7% greater (numerical value, not a theorem) *)

Definition ln2_q : Q := 2#3.
Definition ln3_q : Q := 1.

Definition cantor_log_ratio_approx : Q := ln2_q / ln3_q.

Lemma hausdorff_cantor_value : cantor_log_ratio_approx == 2#3.
Proof. unfold cantor_log_ratio_approx, ln2_q, ln3_q. field. Qed.

(* ================================================================== *)
(*  DIMENSION AS PROCESS                                               *)
(* ================================================================== *)

(** d_K = ln(count(K)) / ln(1/width(K)) = K·ln(2) / (K·ln(3))
    The K cancels! d_K = ln(2)/ln(3) for all K.
    Process is CONSTANT. *)

Definition dim_process (K : nat) : Q := cantor_log_ratio_approx.

Theorem dim_process_constant : forall K1 K2,
  dim_process K1 == dim_process K2.
Proof. intros. unfold dim_process. reflexivity. Qed.

(** 0 < 2/3 < 1 for the fraction cantor_log_ratio_approx *)
Theorem dim_is_fractal :
  0 < cantor_log_ratio_approx /\ cantor_log_ratio_approx < 1.
Proof.
  unfold cantor_log_ratio_approx, ln2_q, ln3_q.
  split.
  - field_simplify. lra.
  - field_simplify. lra.
Qed.
