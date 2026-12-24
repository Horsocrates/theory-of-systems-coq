(** * ScreeningFit.v -- Chosen numbers against a table: He, Li, Be
    Elements: he_match, li_mismatch, honest_assessment
    Roles:    differences between typed-in model numbers and NIST data
    Rules:    Imports NIST_Splitting. The model numbers are chosen, not derived.
    Status:   Stdlib
    STATUS: 11 Qed, 0 Admitted, 0 new axioms
    Author: Horsocrates | Date: March 2026
*)

From Stdlib Require Import QArith Qabs ZArith.
From Stdlib Require Import Lqa.
From ToS Require Import stdlib.NIST_Splitting.

Open Scope Q_scope.

(* ================================================================== *)
(*  HELIUM: GOOD MATCH                                                  *)
(* ================================================================== *)

(** He: |difference| < 1/100; it is 5/10000, about 1.1% of 466/10000 *)
Lemma he_match : Qabs he_diff < 1 # 100.
Proof. exact he_close_to_nist. Qed.

(** He prediction is close: |471 - 466|/10000 = 5/10000 *)
Lemma he_error_5_parts : Qabs he_diff == 5 # 10000.
Proof. exact he_diff_abs. Qed.

(** He prediction is positive (our value slightly above NIST) *)
Lemma he_our_above_nist : our_delta_He > nist_splitting_He.
Proof.
  rewrite our_delta_He_val, nist_He_val. lra.
Qed.

(* ================================================================== *)
(*  LITHIUM: MISMATCH                                                   *)
(* ================================================================== *)

(** Li prediction differs from NIST *)
Lemma li_mismatch : our_delta_Li == 326 # 10000.
Proof. exact our_delta_Li_val. Qed.

(** Li NIST is 337/10000, our is 326/10000 => we underpredict *)
Lemma li_underprediction : our_delta_Li < nist_splitting_Li.
Proof.
  rewrite our_delta_Li_val, nist_Li_val. lra.
Qed.

(** Li error is ~11/10000 *)
Lemma li_error_magnitude : Qabs li_diff == 11 # 10000.
Proof. exact li_diff_abs. Qed.

(** Li: |difference| > 1/1000; it is 11/10000, about 3.3% of 337/10000 *)
Lemma li_exceeds_threshold : Qabs li_diff > 1 # 1000.
Proof. rewrite li_diff_abs. lra. Qed.

(* ================================================================== *)
(*  BERYLLIUM: EQUAL BY THE CHOICE OF 2239/10000                      *)
(* ================================================================== *)

Lemma be_screening_exact : nist_splitting_Be == our_delta_Be.
Proof. exact be_exact_match. Qed.

(* ================================================================== *)
(*  HONEST ASSESSMENT                                                   *)
(* ================================================================== *)

(** He within 1/100, Be equal by choice, Li below the tabulated number *)
Theorem honest_assessment :
  Qabs he_diff < 1 # 100 /\
  nist_splitting_Be == our_delta_Be /\
  our_delta_Li < nist_splitting_Li.
Proof.
  split; [| split].
  - exact he_close_to_nist.
  - exact be_exact_match.
  - rewrite our_delta_Li_val, nist_Li_val. lra.
Qed.

(** The difference for He is smaller than for Li (for Be it is 0) *)
Theorem error_grows_with_z :
  Qabs he_diff < Qabs li_diff.
Proof.
  rewrite he_diff_abs, li_diff_abs. lra.
Qed.

(** Screening model verdict *)
Theorem screening_verdict :
  (* He: match *)
  Qabs he_diff < 1 # 100 /\
  (* Be: exact *)
  nist_splitting_Be == our_delta_Be /\
  (* Li: mismatch above 1/1000 (the cause is not in the statement) *)
  Qabs li_diff > 1 # 1000.
Proof.
  split; [| split].
  - exact he_close_to_nist.
  - exact be_exact_match.
  - rewrite li_diff_abs. lra.
Qed.
