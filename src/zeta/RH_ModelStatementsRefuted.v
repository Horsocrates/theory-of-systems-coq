(** * RH_ModelStatementsRefuted.v — Four model statements that are not the Riemann Hypothesis, as ToS System
    Elements: the rationals of the open interval (0,1); the model width c/(1+|t|) and its
              gap to 1/2; the witness 1/4
    Roles:    four definitions of the zeta layer stood in the role "statement of RH"
              (before 2026-12-04: rh_requires_gap_to_zero, the_honest_gap, rh_zero_variance,
              rh_holds); in fact three of them speak about ALL rationals of (0,1) and one
              about a model width — no zero of zeta occurs in any of them
    Rules:    each statement is refuted by an explicit witness, without axioms; the three
              "every rational of (0,1) equals 1/2" are one and the same statement; the theorem
              that had such a statement as its premise holds without the premise
    Status:   complete. A statement of RH needs a predicate of zero that speaks about zeta
              (see zeta/RH_Forms.v); it is not available here (horizon).
    STATUS: 8 Qed, 0 Admitted, 0 axioms
    Author: Horsocrates | Date: December 2026
*)

(* ========================================================================= *)
(*  WHY THIS FILE (audit of Part XIII, step 1, 2026-12-04)                   *)
(*                                                                           *)
(*  Renamed by meaning (decision of the author):                             *)
(*    rh_requires_gap_to_zero -> model_gap_to_zero      (RH_Phase1_Synthesis)*)
(*    the_honest_gap          -> strip_rational_is_half (RH_FinalAssessment) *)
(*    rh_zero_variance        -> strip_beta_is_half     (ZeroCountingProcess)*)
(*    rh_holds                -> strip_sigma_is_half    (ExplicitFormula)    *)
(*  Here each of them is refuted as an open theorem.                         *)
(* ========================================================================= *)

From Stdlib Require Import QArith.QArith.
From Stdlib Require Import QArith.Qabs.
From Stdlib Require Import micromega.Lqa.
From Stdlib Require Import micromega.Lia.

From ToS Require Import CauchyReal.
From ToS Require Import zeta.PartialSumZeros.
From ToS Require Import zeta.ZeroFreeRegion.
From ToS Require Import zeta.ExplicitFormula.
From ToS Require Import zeta.ZeroCountingProcess.
From ToS Require Import zeta.RH_Phase1_Synthesis.
From ToS Require Import zeta.RH_FinalAssessment.

Open Scope Q_scope.

(* ========================================================================= *)
(* SECTION 1: "EVERY RATIONAL OF (0,1) EQUALS 1/2" IS FALSE                  *)
(* ========================================================================= *)

(** The witness 1/4 lies strictly between 0 and 1 and differs from 1/2 *)
Theorem open_unit_not_all_half :
  ~ (forall q : Q, 0 < q -> q < 1 -> q == (1#2)).
Proof.
  intro H.
  assert (E : (1#4) == (1#2)) by (apply H; reflexivity).
  discriminate E.
Qed.

(** RH_FinalAssessment.v (before: the_honest_gap) *)
Theorem strip_rational_is_half_false : ~ strip_rational_is_half.
Proof.
  exact open_unit_not_all_half.
Qed.

(** ZeroCountingProcess.v (before: rh_zero_variance) *)
Theorem strip_beta_is_half_false : ~ strip_beta_is_half.
Proof.
  intro H. apply open_unit_not_all_half.
  intros q H0 H1. exact (H q H0 H1).
Qed.

(** ExplicitFormula.v (before: rh_holds) *)
Theorem strip_sigma_is_half_false : ~ strip_sigma_is_half.
Proof.
  intro H. apply open_unit_not_all_half.
  intros q H0 H1. exact (H q H0 H1).
Qed.

(** The three definitions are one and the same statement *)
Theorem three_model_statements_same :
  (strip_rational_is_half <-> strip_beta_is_half) /\
  (strip_beta_is_half <-> strip_sigma_is_half).
Proof.
  split; split; intros H q H0 H1; exact (H q H0 H1).
Qed.

(* ========================================================================= *)
(* SECTION 2: THE MODEL GAP DOES NOT GO TO ZERO                              *)
(* ========================================================================= *)

(** RH_Phase1_Synthesis.v (before: rh_requires_gap_to_zero).
    The gap of the model width c/(1+|t|) approaches 1/2 for every c > 0
    (rh_gap_approaches_half), so it cannot be made smaller than 1/4. *)
Theorem model_gap_to_zero_false : ~ model_gap_to_zero.
Proof.
  intro H.
  destruct (H (1#4) eq_refl) as [T [c [HT [Hc Hall]]]].
  destruct (rh_gap_approaches_half c Hc (1#4) eq_refl) as [T1 [HT1 Hall1]].
  assert (Hpos : 0 <= T + T1 + 1) by lra.
  assert (Ht : T < Qabs (T + T1 + 1)) by (rewrite (Qabs_pos _ Hpos); lra).
  assert (Ht1 : T1 < Qabs (T + T1 + 1)) by (rewrite (Qabs_pos _ Hpos); lra).
  specialize (Hall _ Ht). specialize (Hall1 _ Ht1). lra.
Qed.

(* ========================================================================= *)
(* SECTION 3: WHAT THE DEPENDENT THEOREM REALLY SAYS                         *)
(* ========================================================================= *)

(** ExplicitFormula.v states strip_sigma_half_implies_pnt_optimal :
    strip_sigma_is_half -> pnt_optimal. The premise is never used:
    pnt_optimal (a comparison of two model error bounds) holds by itself. *)
Theorem pnt_optimal_holds : pnt_optimal.
Proof.
  intros x Hx. apply rh_better_than_dvp. exact Hx.
Qed.

(* ========================================================================= *)
(* SECTION 4: SUMMARY                                                        *)
(* ========================================================================= *)

(** None of the four model statements holds *)
Theorem model_statements_all_false :
  ~ model_gap_to_zero /\
  ~ strip_rational_is_half /\
  ~ strip_beta_is_half /\
  ~ strip_sigma_is_half.
Proof.
  split; [exact model_gap_to_zero_false|].
  split; [exact strip_rational_is_half_false|].
  split; [exact strip_beta_is_half_false | exact strip_sigma_is_half_false].
Qed.

Check open_unit_not_all_half.
Check strip_rational_is_half_false.
Check strip_beta_is_half_false.
Check strip_sigma_is_half_false.
Check three_model_statements_same.
Check model_gap_to_zero_false.
Check pnt_optimal_holds.
Check model_statements_all_false.
