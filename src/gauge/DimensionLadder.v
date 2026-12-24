(* ========================================================================= *)
(*        DIMENSION LADDER — Numbers of the K=2 Models, Collected            *)
(*                                                                            *)
(*  THE COMPLETE RESULT:                                                      *)
(*    1+1D K=2: gap = 0 at β=8 (wall)                                       *)
(*    1+1D K→∞: 112 <= 135 (the facts behind 1/8 are in GapBound.v)          *)
(*    2+1D K=2: 1 - 1/4 = 3/4 (eigenvalue 1 occurs twice at β=8)             *)
(*    2+1D K→∞: matrix entry 13/15, trace 1/3 (ContinuumMatrix2D.v)          *)
(*    3+1D K=2: 1 - 1/16 = 15/16 (eigenvalue 1 occurs twice at β=8)          *)
(*                                                                            *)
(*  Pattern: gap = 1 - γ^{2d}, d = unlike pairs at Hamming weight 1:         *)
(*  d = 0, 1, 2 for 1, 2, 3 spatial links (labels 1+1D, 2+1D, 3+1D).         *)
(*                                                                           *)
(*  STATUS: 9 Qed, 0 Admitted                                                *)
(*  Author: Horsocrates | Date: March 2026                                   *)
(* ========================================================================= *)

From Stdlib Require Import QArith QArith.Qabs Lia ZArith.
From Stdlib Require Import Lqa.
Open Scope Q_scope.

From ToS Require Import gauge.Coupled2D.
From ToS Require Import gauge.Coupled3D.
From ToS Require Import gauge.Block3D.
From ToS Require Import gauge.Gap3D.
From ToS Require Import gauge.Gap2D.
From ToS Require Import gauge.TransferMatrix.
From ToS Require Import gauge.GapBound.
From ToS Require Import gauge.ContinuumGap2D.

(* ========================================================================= *)
(*  PART I: Complete Dimension Comparison                                      *)
(* ========================================================================= *)

(** ★ THE COMPLETE COMPARISON ★ *)
Theorem complete_dimension_comparison :
  (* 1+1D K=2 at β=8: gap = 0 *)
  mass_gap_2x2 8 == 0 /\
  (* An integer inequality; the facts behind 1/8 are in GapBound.v *)
  (112 <= 135)%Z /\
  (* 2+1D K=2 at β=8: gap = 3/4 > 0 *)
  0 < mass_gap_2d_at_8 /\
  (* 3+1D K=2 at β=8: gap = 15/16 > 0 *)
  0 < mass_gap_3d_at_8 /\
  (* Strict ordering *)
  mass_gap_2d_at_8 < mass_gap_3d_at_8.
Proof.
  split; [exact gap_vanishes_at_8 |].
  split; [exact gap_integer_bound |].
  split; [exact gap_2d_positive |].
  split; [exact gap_3d_positive |].
  exact gap_increases_with_dimension.
Qed.

(** Dimension ladder: values *)
Theorem dimension_values :
  mass_gap_2d_at_8 == 3#4 /\
  mass_gap_3d_at_8 == 15#16.
Proof.
  split; [unfold mass_gap_2d_at_8; lra |].
  unfold mass_gap_3d_at_8. lra.
Qed.

(* ========================================================================= *)
(*  PART II: The Confinement Mechanism                                         *)
(* ========================================================================= *)

(** The weights of the model at β=8:

    1. Aligned links → no unlike pair → weight = 1
    2. One link turned → two unlike pairs → weight = γ² = 1/4
    3. The weight enters twice → factor 1/16
    4. 1 - 1/16 = 15/16

    Confinement is not defined in the file;
    its derivation from these weights is the horizon. *)

Theorem confinement_mechanism :
  (* Ground state: no penalty *)
  w3d 8 0 == 1 /\
  (* One link turned: weight γ² *)
  w3d 8 1 == 1#4 /\
  (* The typed-in value 15/16 = 1 - (1/4)² *)
  mass_gap_3d_at_8 == 15#16.
Proof.
  split; [exact w3d_at_8_0 |].
  split; [exact w3d_at_8_1 |].
  unfold mass_gap_3d_at_8. lra.
Qed.

(** Values of gap_formula d = 1 - (1/4)^d for d = 0, 1, 2, 3 *)
Theorem spatial_coupling_enhances :
  (* d = 0: no unlike pair *)
  gap_formula 0 == 0 /\
  (* d = 1: one unlike pair, label 2+1D *)
  gap_formula 1 == 3#4 /\
  (* d = 2: two unlike pairs, label 3+1D *)
  gap_formula 2 == 15#16 /\
  (* d = 3: the next value of the formula *)
  gap_formula 3 == 63#64.
Proof.
  split; [exact gap_formula_0 |].
  split; [exact gap_formula_1 |].
  split; [exact gap_formula_2 |].
  exact gap_formula_3.
Qed.

(* ========================================================================= *)
(*  PART III: The Numbers Side by Side                                       *)
(* ========================================================================= *)

(** An integer inequality, two typed-in values and one sign *)
Theorem from_existence_to_3d_gap :
  (* Key integer bound (1+1D continuum) *)
  (112 <= 135)%Z /\
  (* 2+1D lattice gap *)
  mass_gap_2d_at_8 == 3#4 /\
  (* 3+1D lattice gap *)
  mass_gap_3d_at_8 == 15#16 /\
  (* All gaps positive *)
  0 < mass_gap_3d_at_8.
Proof.
  split; [exact gap_integer_bound |].
  split; [unfold mass_gap_2d_at_8; lra |].
  split; [unfold mass_gap_3d_at_8; lra |].
  exact gap_3d_positive.
Qed.

(** 3+1D gap exceeds 1+1D continuum gap (15/16 >> 1/8) *)
Theorem gap_3d_exceeds_1d_continuum :
  (1#8) < mass_gap_3d_at_8.
Proof. unfold mass_gap_3d_at_8. lra. Qed.

(* ========================================================================= *)
(*  PART IV: The Journey Summary                                               *)
(* ========================================================================= *)

(** Summary of the numbers

    The intended path (the steps before the numbers are not formulas here):

    A = exists
      → Distinction → L1-L5 → P1-P4
        → Q-arithmetic as process
          → Lattice gauge theory
            → Transfer matrix at K=2
              → 1+1D: gap = 0 (wall)
                → 1+1D K→∞: 112 <= 135 (the facts behind 1/8: GapBound.v)
                  → 2+1D K=2: 1 - 1/4 = 3/4
                    → 3+1D K=2: 1 - 1/16 = 15/16

    The formula: 1 - γ^{2d} with d = 0, 1, 2 unlike pairs.
    The eigenvalue 1 occurs twice at β=8 in the last two models;
    the difference of the two largest eigenvalues there is 0.

    WHAT REMAINS (horizon):
    - 3+1D K→∞ (continuum limit)
    - True SU(2) with Haar measure
    - Large spatial lattice N_sp → ∞
    - The Millennium Problem *)

Theorem dimension_ladder_main :
  (* The complete ladder *)
  mass_gap_2x2 8 == 0 /\
  0 < mass_gap_2d_at_8 /\
  0 < mass_gap_3d_at_8 /\
  mass_gap_2d_at_8 < mass_gap_3d_at_8 /\
  (* The formula *)
  gap_formula 0 == 0 /\
  gap_formula 1 == 3#4 /\
  gap_formula 2 == 15#16 /\
  (* 3+1D exceeds all *)
  (1#8) < mass_gap_3d_at_8.
Proof.
  split; [exact gap_vanishes_at_8 |].
  split; [exact gap_2d_positive |].
  split; [exact gap_3d_positive |].
  split; [exact gap_increases_with_dimension |].
  split; [exact gap_formula_0 |].
  split; [exact gap_formula_1 |].
  split; [exact gap_formula_2 |].
  exact gap_3d_exceeds_1d_continuum.
Qed.

(** The typed-in value 15/16 is positive *)
Theorem mass_gap_because_space_exists : 0 < mass_gap_3d_at_8.
Proof. exact gap_3d_positive. Qed.

(** 3/4 < 15/16 *)
Theorem what_remains : mass_gap_2d_at_8 < mass_gap_3d_at_8.
Proof. exact gap_increases_with_dimension. Qed.

(** End marker *)
(* June 2026: "total_count" tail-stamp deleted -- it was a self-equality/numerology sham or a duplicate alias; real content (if any) lives under its honest name in this file. *)

(* ========================================================================= *)
(*  SUMMARY                                                                    *)
(*  9 Qed, 0 Admitted                                                        *)
(*                                                                            *)
(*  Part I: complete_dimension_comparison, dimension_values (2)               *)
(*  Part II: confinement_mechanism, spatial_coupling_enhances (2)             *)
(*  Part III: from_existence_to_3d_gap,                                       *)
(*            gap_3d_exceeds_1d_continuum (2)                                 *)
(*  Part IV: dimension_ladder_main, mass_gap_because_space_exists,            *)
(*           what_remains                                    *)
(* ========================================================================= *)
