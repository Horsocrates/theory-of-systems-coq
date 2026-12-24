(** * PiConnections.v -- 22/7 in the formula for β₀; two Newton steps for √2
    Elements: pi_old = 22/7, beta_0_with, sqrt_newton 2 1 K
    Roles:    22/7 as a stand-in for π in one formula
    Rules:    β₀ = 49/88 at 22/7; pi_machin 2 is not substituted anywhere here
    Status:   Stdlib
    STATUS: 6 Qed, 0 Admitted, 0 new axioms
    Author: Horsocrates | Date: March 2026
*)

From Stdlib Require Import QArith Qabs Lia ZArith.
From Stdlib Require Import Lqa.
From ToS Require Import stdlib.PiMachin.
From ToS Require Import stdlib.PiBasel.

Open Scope Q_scope.

(* ================================================================== *)
(*  THE STAND-IN 22/7                                                 *)
(* ================================================================== *)

(** Current: pi_approx = 22/7 ≈ 3.1429 (error 0.04%) *)
(** Not used here: pi_machin 2 = 3.14162 (error 2.8e-5, numerical value) *)

Definition pi_old : Q := 22#7.

Lemma pi_old_bounds : 3 < pi_old /\ pi_old < 4.
Proof. unfold pi_old. split; lra. Qed.

(** 22/7 is closer to π than pi_machin 0 (numerical values, not theorems):
    |22/7 - π| ≈ 0.00126, |3804/1195 - π| ≈ 0.0417.
    22/7 is one number, pi_machin K a process (role-limit π, not proved). *)

(** β₀ = (11·N_c - 2·N_f) / (12·π) *)
Definition beta_0_with (N_c N_f : nat) (pi : Q) : Q :=
  (11 * inject_Z (Z.of_nat N_c) - 2 * inject_Z (Z.of_nat N_f)) /
  (12 * pi).

(** SU(3) with 6 flavors: β₀ = (33-12)/(12π) = 21/(12π) = 7/(4π) *)
(** β₀(SU3,6f) = 21/(12·22/7) = 21·7/(12·22) = 147/264 = 49/88 *)
Lemma beta_0_su3_old : beta_0_with 3 6 pi_old == 49#88.
Proof. unfold beta_0_with, pi_old, Qeq. vm_compute. reflexivity. Qed.

(** pi_machin 0 = 3804/1195 ≈ 3.1833 is greater than 22/7 *)
(** Both numbers are above π, so they do not bracket it *)
Lemma machin_gt_old : pi_old < pi_machin 0.
Proof. rewrite pi_machin_0. unfold pi_old. lra. Qed.

(* ================================================================== *)
(*  √2 BY NEWTON STEPS (√2 enters Onsager's critical temperature)     *)
(* ================================================================== *)

(** β_c = (1/2)·ln(1+√2) ≈ 0.4407
    Known, not proved here: the free energy involves π through elliptic integrals.
    β_c is a role-limit: a process, not a fixed fraction.
    √2 ≈ sqrt_newton 2 1 K: two values below; neither lemma mentions β_c or π.
    ln(1+√2) is not computed in this file. *)

Lemma sqrt2_newton_2 : sqrt_newton 2 1 2 == 17#12.
Proof. vm_compute. reflexivity. Qed.

(** 17/12 = 1.41667. True √2 = 1.41421. Error: 0.17% (numerical value) *)

Lemma sqrt2_newton_3 : sqrt_newton 2 1 3 == 577#408.
Proof. vm_compute. reflexivity. Qed.

(** 577/408 = 1.414216. True √2 = 1.414214. Error: 0.00015% (numerical value) *)

(** SYNTHESIS *)
Theorem pi_connections_synthesis :
  (* Old π ≈ 22/7 *)
  3 < pi_old /\
  (* β₀ computable with old π *)
  beta_0_with 3 6 pi_old == 49#88 /\
  (* √2 as process *)
  sqrt_newton 2 1 2 == 17#12 /\
  sqrt_newton 2 1 3 == 577#408.
Proof.
  split; [|split; [|split]].
  - exact (proj1 pi_old_bounds).
  - exact beta_0_su3_old.
  - exact sqrt2_newton_2.
  - exact sqrt2_newton_3.
Qed.
