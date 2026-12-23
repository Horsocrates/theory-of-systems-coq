(** * ProcessQuotedNumbers.v — Rational numbers quoted in comments, proved from the definitions
    Elements: rational values of library definitions: the third step of the dual
              RG iteration, the crossing steps in D = 1, 2, 3, the corrected
              Higgs ratio at K = 41 and K = 42, the one-loop W/Z ratio, single
              Bessel terms at beta = 1, three plaquette ratios
    Roles:    each lemma pins a decimal or a step number that a comment in a
              process/ file quotes; the comment refers to the lemma by name
    Rules:    exact computation in Q; a decimal d with unit u is stated as the
              bracket d - u/2 < x < d + u/2, an inequality of two fractions
    Status:   brackets and equalities of rational numbers only. Values of full
              series, logarithms and roots are not stated here; the comments
              mark them as numerical values, not theorems
    STATUS: 24 Qed, 0 Admitted, 0 axioms
    Author: Horsocrates | Date: December 2026
*)

From Stdlib Require Import QArith Lia ZArith.

From ToS Require Import process.ProcessCore.
From ToS Require Import process.ProcessRGFlow.
From ToS Require Import process.ProcessRGWeinberg.
From ToS Require Import process.ProcessCrossingD.
From ToS Require Import process.ProcessFermionLoop.
From ToS Require Import process.ProcessHiggsMassCorrected.
From ToS Require Import process.ProcessWeinbergAngle.
From ToS Require Import process.ProcessWMassRatio.
From ToS Require Import process.ProcessMWOneLoop.
From ToS Require Import gauge.CharacterTransfer.
From ToS Require Import process.ProcessSpectralIndex.
From ToS Require Import process.ProcessStringTension.
From ToS Require Import process.Process3DGlueball.
From ToS Require Import process.ProcessPlaquette.

Open Scope Q_scope.

(** Two tactics: a strict inequality and an equality of closed rational terms,
    decided by computing both sides. *)
Ltac q_lt := apply (proj2 (Qlt_alt _ _)); vm_compute; reflexivity.
Ltac q_eq := vm_compute; reflexivity.

(* ================================================================== *)
(*  Part I: the dual RG iteration, step 3                             *)
(*  (comments of ProcessRGWeinberg.v and ProcessGUTScale.v)           *)
(* ================================================================== *)

(** r(3) as a fraction *)
Lemma ratio_step3 :
  ratio_process gut_u_w gut_u_y 3%nat == 913686528 # 3291015625.
Proof. q_eq. Qed.

(** r(3) is already below 3/10: the rule passes the value 3/10 at step 3 *)
Lemma ratio_step3_below_target :
  ratio_process gut_u_w gut_u_y 3%nat < 3 # 10.
Proof. q_lt. Qed.

(** r(3) rounds to 0.278 *)
Lemma ratio_step3_decimal :
  2775 # 10000 < ratio_process gut_u_w gut_u_y 3%nat /\
  ratio_process gut_u_w gut_u_y 3%nat < 2785 # 10000.
Proof. split; q_lt. Qed.

(** The ratio of the two fixed points, u_y = 1 and u_w = 4, is 1/4.
    That r(n) approaches this value is not stated. *)
Lemma fixed_point_ratio :
  rg_hyper_mild 1 == 1 /\ rg_weak 4 == 4 /\ rg_hyper_mild 1 / rg_weak 4 == 1 # 4.
Proof. split; [ q_eq | split; q_eq ]. Qed.

(* ================================================================== *)
(*  Part II: crossing steps in D dimensions                           *)
(*  (comments of ProcessCrossingD.v; beta = 1, kappa = 1/10, L = 10)  *)
(* ================================================================== *)

Lemma crossing_point_D1 : is_crossing_point_D 1 (1 # 10) 10 1 0.
Proof.
  unfold is_crossing_point_D. split.
  - apply (proj2 (Qle_alt _ _)). vm_compute. discriminate.
  - q_lt.
Qed.

Lemma crossing_point_D2 : is_crossing_point_D 1 (1 # 10) 10 2 2.
Proof.
  unfold is_crossing_point_D. split.
  - apply (proj2 (Qle_alt _ _)). vm_compute. discriminate.
  - q_lt.
Qed.

Lemma crossing_point_D3 : is_crossing_point_D 1 (1 # 10) 10 3 4.
Proof.
  unfold is_crossing_point_D. split.
  - apply (proj2 (Qle_alt _ _)). vm_compute. discriminate.
  - q_lt.
Qed.

(* ================================================================== *)
(*  Part III: the corrected Higgs ratio passes 1883/1000              *)
(*  (comment of ProcessHiggsMassCorrected.v)                          *)
(* ================================================================== *)

Lemma mH2_corrected_passes_observed :
  mH2_corrected 41 < mH2_mZ2_observed /\ mH2_mZ2_observed < mH2_corrected 42.
Proof. split; q_lt. Qed.

(* ================================================================== *)
(*  Part IV: the W/Z ratio                                            *)
(*  (comments of ProcessWMassRatio.v and ProcessMWOneLoop.v)          *)
(* ================================================================== *)

(** The square of the ratio of the two masses quoted in those comments,
    80.369 and 91.188. The two numbers are an input taken from measurement. *)
Definition mW_mZ_quoted_sq : Q := (80369 # 91188) * (80369 # 91188).

(** It rounds to 0.77679 *)
Lemma quoted_sq_decimal :
  776785 # 1000000 < mW_mZ_quoted_sq /\ mW_mZ_quoted_sq < 776795 # 1000000.
Proof. split; q_lt. Qed.

(** The one-loop value 1459460/1880736 rounds to 0.77600 *)
Lemma corrected_decimal :
  775995 # 1000000 < mW_mZ_corrected /\ mW_mZ_corrected < 776005 # 1000000.
Proof. split; q_lt. Qed.

(** The difference between the quoted value and the tree value 10/13
    rounds to 0.00756 *)
Lemma tree_gap_decimal :
  7555 # 1000000 < mW_mZ_quoted_sq - mW_sq_over_mZ_sq /\
  mW_mZ_quoted_sq - mW_sq_over_mZ_sq < 7565 # 1000000.
Proof. split; q_lt. Qed.

(** Relative deviation of the tree value: rounds to 0.97 percent *)
Lemma tree_error_decimal :
  965 # 100000 < (mW_mZ_quoted_sq - mW_sq_over_mZ_sq) / mW_mZ_quoted_sq /\
  (mW_mZ_quoted_sq - mW_sq_over_mZ_sq) / mW_mZ_quoted_sq < 975 # 100000.
Proof. split; q_lt. Qed.

(** Relative deviation of the one-loop value: rounds to 0.10 percent *)
Lemma one_loop_error_decimal :
  95 # 100000 < (mW_mZ_quoted_sq - mW_mZ_corrected) / mW_mZ_quoted_sq /\
  (mW_mZ_quoted_sq - mW_mZ_corrected) / mW_mZ_quoted_sq < 105 # 100000.
Proof. split; q_lt. Qed.

(** (78/89)^2 = 6084/7921 against 10/13: the relative deviation
    rounds to 0.15 percent *)
Lemma approx_squares_error_decimal :
  145 # 100000 < (mW_sq_over_mZ_sq - (6084 # 7921)) / mW_sq_over_mZ_sq /\
  (mW_sq_over_mZ_sq - (6084 # 7921)) / mW_sq_over_mZ_sq < 155 # 100000.
Proof. split; q_lt. Qed.

(* ================================================================== *)
(*  Part V: single terms of the two Bessel series at beta = 1         *)
(*  (table of ProcessExtremeAccuracy.v)                               *)
(* ================================================================== *)

(** Index 3: the sum of the two terms rounds to 4.9e-4 *)
Lemma next_terms_M2_decimal :
  485 # 1000000 < bessel_term 0 3 1 + bessel_term 1 3 1 /\
  bessel_term 0 3 1 + bessel_term 1 3 1 < 495 # 1000000.
Proof. split; q_lt. Qed.

(** Index 4: the sum of the two terms rounds to 7.5e-6 *)
Lemma next_terms_M3_decimal :
  745 # 100000000 < bessel_term 0 4 1 + bessel_term 1 4 1 /\
  bessel_term 0 4 1 + bessel_term 1 4 1 < 755 # 100000000.
Proof. split; q_lt. Qed.

(** Index 6: the sum of the two terms rounds to 5.0e-10 *)
Lemma next_terms_M5_decimal :
  495 # 1000000000000 < bessel_term 0 6 1 + bessel_term 1 6 1 /\
  bessel_term 0 6 1 + bessel_term 1 6 1 < 505 # 1000000000000.
Proof. split; q_lt. Qed.

(* ================================================================== *)
(*  Part VI: the spectral index against the quoted observation        *)
(*  (comment of ProcessSpectralIndex.v: 0.9649 with error 0.0042)     *)
(* ================================================================== *)

(** The deviation rounds to 3.3 percent of the quoted value *)
Lemma ns_deviation_percent :
  325 # 10000 < (spectral_index - (9649 # 10000)) / (9649 # 10000) /\
  (spectral_index - (9649 # 10000)) / (9649 # 10000) < 335 # 10000.
Proof. split; q_lt. Qed.

(** The deviation rounds to 7.5 quoted errors *)
Lemma ns_deviation_in_errors :
  745 # 100 < (spectral_index - (9649 # 10000)) / (42 # 10000) /\
  (spectral_index - (9649 # 10000)) / (42 # 10000) < 755 # 100.
Proof. split; q_lt. Qed.

(* ================================================================== *)
(*  Part VII: the glueball ratio at beta = 4, order 1                 *)
(*  (comment of Process3DGlueball.v)                                  *)
(* ================================================================== *)

Lemma glueball_ratio_at_4 :
  glueball_energy 4 1 == 21 # 64 /\ sigma_2d 4 1 == 1 # 4 /\
  glueball_energy 4 1 / sigma_2d 4 1 == 21 # 16.
Proof. split; [ q_eq | split; q_eq ]. Qed.

(* ================================================================== *)
(*  Part VIII: three plaquette ratios as decimals                     *)
(*  (comments of ProcessPlaquetteExtended.v)                          *)
(* ================================================================== *)

(** plaquette 1/2 2 = 3169/13068 rounds to 0.24250 *)
Lemma plaquette_b05_M2_decimal :
  242495 # 1000000 < plaquette (1 # 2) 2 /\ plaquette (1 # 2) 2 < 242505 # 1000000.
Proof. split; q_lt. Qed.

(** plaquette 1 3 = 10417/23336 rounds to 0.44639 *)
Lemma plaquette_b1_M3_decimal :
  446385 # 1000000 < plaquette 1 3 /\ plaquette 1 3 < 446395 # 1000000.
Proof. split; q_lt. Qed.

(** plaquette 5 3 = 418205/438632 rounds to 0.9534 *)
Lemma plaquette_b5_M3_decimal :
  95335 # 100000 < plaquette 5 3 /\ plaquette 5 3 < 95345 # 100000.
Proof. split; q_lt. Qed.

(* ================================================================== *)
(*  Part IX: the factor 1/68 of ProcessSimplex4D.v                    *)
(* ================================================================== *)

(** In squares: 96/68 lies below the square root of 2 and 96/67 above it,
    so the root of 2 over 96 lies between 1/68 and 1/67; 96/43 lies below the
    square root of 5 and 96/42 above it, so the root of 5 over 96 lies between
    1/43 and 1/42. The roots themselves are role-limits and are not objects here. *)
Lemma simplex_factor_squares :
  (96 # 68) * (96 # 68) < 2 /\ 2 < (96 # 67) * (96 # 67) /\
  (96 # 43) * (96 # 43) < 5 /\ 5 < (96 # 42) * (96 # 42).
Proof. split; [ q_lt | split; [ q_lt | split; q_lt ] ]. Qed.
