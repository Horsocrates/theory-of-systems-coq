(** * PiConvergenceRate.v -- Three formulas for π compared at their first steps
    Elements: values at K = 0..4, two step sizes
    Roles:    Different values at K = 0 = distinguishable processes
    Rules:    The common role-limit π and the rates are known, not proved here
    Status:   Stdlib
    STATUS: 13 Qed, 0 Admitted, 0 new axioms
    Author: Horsocrates | Date: March 2026
*)

From Stdlib Require Import QArith Qabs Lia ZArith.
From Stdlib Require Import Lqa.
From ToS Require Import stdlib.PiLeibniz.
From ToS Require Import stdlib.PiMachin.
From ToS Require Import stdlib.PiBBP.
From ToS Require Import stdlib.PiBasel.

Open Scope Q_scope.

(* ================================================================== *)
(*  VALUES AT K = 0 ARE PAIRWISE DIFFERENT                            *)
(* ================================================================== *)

Definition pi_process_distance (K : nat) : Q :=
  Qabs (pi_leibniz K - pi_machin K).

Lemma leib_neq_machin : ~ (pi_leibniz 0 == pi_machin 0).
Proof. rewrite pi_leib_0, pi_machin_0. unfold Qeq. simpl. lia. Qed.

Lemma leib_gt_machin : pi_machin 0 < pi_leibniz 0.
Proof. rewrite pi_leib_0, pi_machin_0. lra. Qed.

(** They give DIFFERENT values at K=0 *)
Lemma leib_neq_bbp : ~ (pi_leibniz 0 == pi_bbp 0).
Proof. rewrite pi_leib_0, pi_bbp_0. unfold Qeq. simpl. lia. Qed.

Lemma machin_neq_bbp : ~ (pi_machin 0 == pi_bbp 0).
Proof. rewrite pi_machin_0, pi_bbp_0. unfold Qeq. simpl. lia. Qed.

(** The same three inequalities once more *)
Lemma pi_distance_0 : ~ (pi_leibniz 0 == pi_machin 0).
Proof. exact leib_neq_machin. Qed.

Lemma pi_leib_bbp_0 : ~ (pi_leibniz 0 == pi_bbp 0).
Proof. exact leib_neq_bbp. Qed.

Lemma pi_machin_bbp_0 : ~ (pi_machin 0 == pi_bbp 0).
Proof. exact machin_neq_bbp. Qed.

(* ================================================================== *)
(*  TWO STEP SIZES: BBP at K=0, LEIBNIZ at K=1                        *)
(* ================================================================== *)

(** BBP step = |bbp_term(1)| which is tiny (order 1/100) *)
(** Leibniz: the step at K=0 is 4/3 (no lemma here), at K=1 it is 4/5 *)

Lemma bbp_step_small : bbp_step 0 < 1#100.
Proof. exact bbp_step_0_small. Qed.

Lemma leibniz_step_1_val : leibniz_step 1 == 4#5.
Proof. exact leib_step_1. Qed.

(* ================================================================== *)
(*  LEIBNIZ VALUES ON BOTH SIDES OF 3                                 *)
(* ================================================================== *)

(** Leibniz oscillates: π₁ = 8/3 < 3 < π₂ = 52/15 *)
Lemma leib_1_below_3 : pi_leibniz 1 < 3.
Proof. unfold pi_leibniz, leibniz_sum, leibniz_term, Qpow_pi, Qlt. vm_compute. reflexivity. Qed.

Lemma leib_2_above_3 : 3 < pi_leibniz 2.
Proof. unfold pi_leibniz, leibniz_sum, leibniz_term, Qpow_pi, Qlt. vm_compute. reflexivity. Qed.

(** Order of three Leibniz values: 304/105 < 1052/315 < 52/15 *)
Lemma leibniz_tight :
  pi_leibniz 3 < pi_leibniz 4 /\ pi_leibniz 4 < pi_leibniz 2.
Proof. exact pi_leib_3_lt_4_lt_2. Qed.

(** SYNTHESIS *)
Theorem pi_convergence_synthesis :
  (* Values at K = 0 pairwise different *)
  ~ (pi_leibniz 0 == pi_machin 0) /\
  ~ (pi_leibniz 0 == pi_bbp 0) /\
  ~ (pi_machin 0 == pi_bbp 0) /\
  (* BBP step tiny *)
  bbp_step 0 < 1#100 /\
  (* Leibniz: value 1 below 3, value 2 above 3 *)
  pi_leibniz 1 < 3 /\
  3 < pi_leibniz 2.
Proof.
  split; [|split; [|split; [|split; [|split]]]].
  - exact pi_distance_0.
  - exact pi_leib_bbp_0.
  - exact pi_machin_bbp_0.
  - exact bbp_step_small.
  - exact leib_1_below_3.
  - exact leib_2_above_3.
Qed.
