(** * ProcessRGPrecision.v - Convergence Rate and Fixed Point Precision

    Theory of Systems - Phase 31: Higher-Order RG (File 2)

    Elements: rg_derivative_at_4, distance_from_fp, blocked_gap_ratio
    Roles:    quadratic law for the distance to the fixed point
    Rules:    f(4-h) = 4 - h^2/4, so the next distance is the square over 4
    Status:   complete

    The RG map f(u) = 2u - u^2/4 has fixed point u=4 with f'(4)=0.
    This means convergence is QUADRATIC: |u_{n+1} - 4| = |u_n - 4|^2/4.
    The distance chain 3, 9/4, 81/64, 6561/16384: each is the last squared over 4.
    The number M of Bessel terms does not enter rg_step in this file.

    STATUS: 16 Qed, 0 Admitted
    Author: Horsocrates | Date: March 2026
*)

From Stdlib Require Import QArith QArith.Qabs Lia ZArith.
From Stdlib Require Import Lqa.

Open Scope Q_scope.

From ToS Require Import process.ProcessCore.
From ToS Require Import process.ProcessBlocking.
From ToS Require Import process.ProcessRGFlow.
From ToS Require Import process.ProcessAsymptoticFreedom.
From ToS Require Import gauge.CharacterTransfer.
From ToS Require Import process.ProcessRGHigherOrder.

(* ================================================================== *)
(*  Part I: Fixed Point Stability  (~6 lemmas)                        *)
(* ================================================================== *)

(** The RG derivative at the fixed point *)
Definition rg_derivative_at_4 : Q := 2 - 4 / 2.

(** f'(4) = 0: the derivative vanishes at the fixed point *)
Lemma rg_derivative_zero : rg_derivative_at_4 == 0.
Proof. unfold rg_derivative_at_4. vm_compute. reflexivity. Qed.

(** Key identity: f(4-h) = 4 - h^2/4 *)
(** This is WHY convergence is quadratic *)
Lemma rg_step_near_4 : forall h : Q,
  rg_step (4 - h) == 4 - h * h / 4.
Proof.
  intros h. unfold rg_step. field.
Qed.

(** Distance from fixed point *)
Definition distance_from_fp (u : Q) (n : nat) : Q :=
  Qabs (rg_iterate u n - 4).

(** Initial distance from u=1 *)
Lemma distance_0 : distance_from_fp 1 0%nat == 3.
Proof. unfold distance_from_fp, rg_iterate. vm_compute. reflexivity. Qed.

(** After one step: |7/4 - 4| = 9/4 *)
Lemma distance_1 : distance_from_fp 1 1%nat == 9 # 4.
Proof. unfold distance_from_fp. vm_compute. reflexivity. Qed.

(** After two steps: |175/64 - 4| = 81/64 *)
Lemma distance_2 : distance_from_fp 1 2%nat == 81 # 64.
Proof. unfold distance_from_fp. vm_compute. reflexivity. Qed.

(* ================================================================== *)
(*  Part II: Quadratic Convergence  (~6 lemmas)                       *)
(* ================================================================== *)

(** Distance decreases at each step *)
Lemma distance_decreases_01 :
  distance_from_fp 1 1%nat < distance_from_fp 1 0%nat.
Proof. unfold distance_from_fp. vm_compute. reflexivity. Qed.

Lemma distance_decreases_12 :
  distance_from_fp 1 2%nat < distance_from_fp 1 1%nat.
Proof. unfold distance_from_fp. vm_compute. reflexivity. Qed.

(** The quadratic convergence law: d_{n+1} = d_n^2 / 4 *)
(** Verified concretely: *)
(** d_0 = 3, d_1 = 9/4 = 3^2/4 *)
(** d_1 = 9/4, d_2 = 81/64 = (9/4)^2/4 *)
Lemma quadratic_rate_01 :
  distance_from_fp 1 1%nat == distance_from_fp 1 0%nat *
                               distance_from_fp 1 0%nat / 4.
Proof. unfold distance_from_fp. vm_compute. reflexivity. Qed.

Lemma quadratic_rate_12 :
  distance_from_fp 1 2%nat == distance_from_fp 1 1%nat *
                               distance_from_fp 1 1%nat / 4.
Proof. unfold distance_from_fp. vm_compute. reflexivity. Qed.

(** After three steps: d_3 = (81/64)^2/4 = 6561/16384 *)
Lemma distance_3 : distance_from_fp 1 3%nat == 6561 # 16384.
Proof. unfold distance_from_fp. vm_compute. reflexivity. Qed.

Lemma quadratic_rate_23 :
  distance_from_fp 1 3%nat == distance_from_fp 1 2%nat *
                               distance_from_fp 1 2%nat / 4.
Proof. unfold distance_from_fp. vm_compute. reflexivity. Qed.

(* ================================================================== *)
(*  Part III: M-Dependence and Synthesis  (~6 lemmas)                 *)
(* ================================================================== *)

(** The ratio blocked_t1 / t1 at level M *)
(** rg_step itself does not depend on M *)
(** Levels M > 0 are not compared here *)

(** A ratio of two eigenvalues, not a gap *)
Definition blocked_gap_ratio (beta : Q) (M : nat) : Q :=
  blocked_t1 beta M / (transfer_eigenvalue 1 beta M).

(** At M=0: blocked_t1/t1 = t1 (since blocked = t1^2) *)
Lemma blocked_ratio_is_t1_M0 :
  0 < transfer_eigenvalue 1 1 0 ->
  blocked_gap_ratio 1 0 == transfer_eigenvalue 1 1 0.
Proof.
  intros Hpos. unfold blocked_gap_ratio, blocked_t1.
  field. lra.
Qed.

(** Convergence of an RG map as M increases is not proved here *)
(** The statement below does not contain M *)
Theorem rg_fixed_point_and_zero_derivative :
  (* Proved: 4 is a fixed point of rg_step and 2 - 4/2 = 0 *)
  (* No mass-gap record is applied to the RG map *)
  (* Two parameters of the wider plan: *)
  (*   n (blocking steps) -> flow to the fixed point *)
  (*   M (Taylor order) -> not connected with rg_step here *)
  rg_step 4 == 4 /\ rg_derivative_at_4 == 0.
Proof. split; [apply rg_fixed_point_4 | apply rg_derivative_zero]. Qed.

(** Step 6 RG analysis complete *)
Theorem step6_rg_complete :
  (* M=0: u' = 2u - u^2/4, FP = 4, chain 1->7/4->175/64->4 *)
  (* M=1: not part of this statement *)
  (* Convergence: quadratic (f'(4)=0) *)
  (* d(n+1) = d(n)^2/4 for n = 0, 1, 2: quadratic_rate_01, quadratic_rate_12, quadratic_rate_23 *)
  rg_step 4 == 4 /\
  rg_derivative_at_4 == 0 /\
  distance_from_fp 1 0%nat == 3.
Proof.
  split; [apply rg_fixed_point_4|].
  split; [apply rg_derivative_zero|].
  apply distance_0.
Qed.

(** Full Step 6 summary *)
Theorem step6_complete :
  (* Phases 28-30 are in other files and are not part of this statement: *)
  (* sin^2(theta) = 3/13, rho = 1; T_H = 7/(176M), S = (88/7)M^2; Wilson doubling fix *)
  (* Phase 31, stated here: the first step of the distance chain, *)
  (* d_1 = d_0^2/4 *)
  distance_from_fp 1 1%nat == distance_from_fp 1 0%nat *
                               distance_from_fp 1 0%nat / 4.
Proof. apply quadratic_rate_01. Qed.

Theorem phase_31_complete :
  (* Stated here: the distance after three steps is 6561/16384. *)
  (* 1. t_1 increases from M=0 to M=1: t1_increases_M0_M1, ProcessRGHigherOrder.v *)
  (* 2. The gap increases from M=0 to M=1: gap_increases_M0_M1, same file *)
  (* 3. Blocked t_1 below 1 at M=0 and M=1: blocked_t1_lt_1_M0_M1 *)
  (* 4. f'(4) = 0: quadratic convergence *)
  (* 5. Distance chain: 3 -> 9/4 -> 81/64 -> 6561/16384 *)
  (* 6. Each step: the square of the distance over 4, d_{n+1} = d_n^2/4 *)
  distance_from_fp 1 3%nat == 6561 # 16384.
Proof. apply distance_3. Qed.
