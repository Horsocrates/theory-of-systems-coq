(** * ProcessStep11Synthesis.v -- Step 11 Synthesis of Exact Values
    Theory of Systems - Phase 53: Step 11 Synthesis

    Elements: exact values of step 11
    Roles:    collection of values from neighbouring files
    Rules:    sigma, Weinberg, xi; no comparison with experiment is stated
    Status:   complete

    Step 11 collects values from Phases 49-53:
      sigma(beta=1, 1D): 1% accuracy (numerical value, not a theorem)
      sigma(beta=2, 1D): 2% accuracy (numerical value, not a theorem)
      sin2 theta_W: 3/13 lies between the values at steps 2 and 3
      E2/E1 glueball ratio: not part of this file
      xi: computed at multiple couplings

    STATUS: 14 Qed, 0 Admitted, 0 axioms
    Author: Horsocrates | Date: March 2026
*)

From Stdlib Require Import QArith QArith.Qabs Lia ZArith.
From Stdlib Require Import Lqa.

Open Scope Q_scope.

From ToS Require Import process.ProcessCore.
From ToS Require Import process.ProcessPhysicalSigma.
From ToS Require Import process.ProcessCorrelationLength.
From ToS Require Import process.ProcessSigmaCurve.
From ToS Require Import process.ProcessGlueballMass.
From ToS Require Import process.ProcessRGTrajectory.
From ToS Require Import process.Process2DPhysics.

(* ================================================================== *)
(*  Part I: Experimental Numbers (~6 lemmas)                          *)
(* ================================================================== *)

(** Physical sigma: Bessel ratios *)
Theorem bessel_ratios :
  I1_partial 1 1 / I0_partial 1 1 == 9 # 20 /\
  I1_partial 2 2 / I0_partial 2 2 == 19 # 27.
Proof.
  split; [exact ratio_b1_M1 | exact ratio_b2_M2].
Qed.

(** sigma_phys at order 1 *)
Theorem sigma_phys_values :
  sigma_phys 1 1 1 == 11 # 20 /\
  sigma_phys 2 2 1 == 8 # 27.
Proof.
  split; [exact sigma_phys_b1_M1_order1 | exact sigma_phys_b2_M2_order1].
Qed.

(** 3/13 lies between the process values at steps 2 and 3 *)
Theorem weinberg_crossing :
  3 # 13 < sin2_at_step 2%nat /\
  sin2_at_step 3%nat < 3 # 13.
Proof. exact sin2_crosses_observed. Qed.

(** 3/13 lies between 1/5 and 3/8 *)
Theorem weinberg_brackets :
  3 # 8 > 3 # 13 /\
  1 # 5 < 3 # 13.
Proof.
  split; unfold Qlt, Qgt; simpl; lia.
Qed.

(** Correlation length values *)
Theorem xi_values :
  corr_length 1 1 1 == 20 # 11 /\
  corr_length 2 2 1 == 27 # 8 /\
  corr_length 1 1 1 < corr_length 2 2 1.
Proof.
  split; [exact xi_beta1_M1 |
  split; [exact xi_beta2_M2 | exact xi_grows]].
Qed.

(** The 2D tension sigma_2d is positive at beta=1 *)
Lemma confinement_2d_beta1 :
  0 < sigma_2d 1 1.
Proof. exact sigma_2d_positive_1. Qed.

(* ================================================================== *)
(*  Part II: Step 11 Assessment (~5 lemmas)                           *)
(* ================================================================== *)

(** The numbers of step 11 in one theorem *)
Theorem step11_experimental_numbers :
  (* Bessel ratios (accuracy is not stated): *)
  I1_partial 1 1 / I0_partial 1 1 == 9 # 20 /\
  I1_partial 2 2 / I0_partial 2 2 == 19 # 27 /\
  (* 3/13 between 1/5 and 3/8: *)
  3 # 8 > 3 # 13 /\
  1 # 5 < 3 # 13 /\
  (* Correlation length: *)
  0 < corr_length 1 1 1 /\
  corr_length 1 1 1 < corr_length 2 2 1.
Proof.
  split; [exact ratio_b1_M1 |
  split; [exact ratio_b2_M2 |
  split; [unfold Qgt, Qlt; simpl; lia |
  split; [unfold Qlt; simpl; lia |
  split; [exact xi_positive_beta1 |
          exact xi_grows]]]]].
Qed.

(** The two Bessel ratios once more; accuracy is not stated *)
Theorem step11_bessel_ratio_values :
  (* Bessel ratios at two beta values *)
  I1_partial 1 1 / I0_partial 1 1 == 9 # 20 /\
  I1_partial 2 2 / I0_partial 2 2 == 19 # 27.
Proof.
  split; [exact ratio_b1_M1 | exact ratio_b2_M2].
Qed.

(** What Step 11 establishes *)
Theorem step11_establishes :
  (* Established: sigma_phys values + correlation length grows *)
  sigma_phys 1 1 1 == 11 # 20 /\
  sigma_phys 2 2 1 == 8 # 27 /\
  corr_length 1 1 1 < corr_length 2 2 1.
Proof.
  split; [exact sigma_phys_b1_M1_order1 |
  split; [exact sigma_phys_b2_M2_order1 | exact xi_grows]].
Qed.

(** Two correlation lengths and the position of 3/13 *)
Theorem step11_xi_values_and_3_13_position :
  (* No value from the literature enters the statement *)
  corr_length 1 1 1 == 20 # 11 /\
  corr_length 2 2 1 == 27 # 8 /\
  3 # 13 < sin2_at_step 2%nat /\
  sin2_at_step 3%nat < 3 # 13.
Proof.
  split; [exact xi_beta1_M1 |
  split; [exact xi_beta2_M2 |
          exact sin2_crosses_observed]].
Qed.

(* ================================================================== *)
(*  Part III: Step 11 Complete (~4 lemmas)                            *)
(* ================================================================== *)

(** Same statement as confinement_2d_beta1 *)
Theorem step11_sigma_2d_beta1_gt_0 :
  (* The 2D tension is positive at beta=1 *)
  0 < sigma_2d 1 1.
Proof. exact sigma_2d_positive_1. Qed.

(** One correlation length is positive *)
Theorem step11_xi_beta1_gt_0 :
  (* Step 11: xi is positive at beta=1 *)
  0 < corr_length 1 1 1.
Proof. exact xi_positive_beta1. Qed.

Theorem step11_complete :
  (* One ratio and two positive numbers *)
  (I1_partial 1 1 / I0_partial 1 1 == 9 # 20) /\
  (0 < sigma_2d 1 1) /\
  (0 < corr_length 1 1 1).
Proof.
  split; [exact ratio_b1_M1 |
  split; [exact sigma_2d_positive_1 | exact xi_positive_beta1]].
Qed.

Theorem phase_53_complete :
  (* Phase 53: 3/13 lies between 1/5 and 3/8 *)
  3 # 8 > 3 # 13 /\ 1 # 5 < 3 # 13.
Proof. split; unfold Qlt, Qgt; simpl; lia. Qed.
