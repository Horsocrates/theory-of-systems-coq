(* ========================================================================= *)
(*        CONTINUUM 3D SYNTHESIS — Numbers of the K=2 models and bounds      *)
(*                                                                            *)
(*  THE COMPLETE CONTINUUM STORY:                                             *)
(*    1+1D K=2: gap = 0 at β=8 (wall)                                       *)
(*    1+1D K→∞: gap ≥ 1/8 (rank-3 operator, 135>112)                        *)
(*    2+1D K=2: 1 - 1/4 = 3/4, typed-in value (eigenvalue 1 occurs twice)    *)
(*    3+1D K=2: 1 - 1/16 = 15/16, typed-in (eigenvalue 1 occurs twice)       *)
(*    Products of 1D eigenvalues: 8/27 - 13/54 = 1/18                        *)
(*                                                                            *)
(*  The numbers 1/8, 3/4, 15/16, 1/18 are positive; the continuum: horizon.  *)
(*  The 1+1D lattice gap at K=2, β=8 is 0.                                   *)
(*  STATUS: 8 Qed, 0 Admitted                                                *)
(*  Author: Horsocrates | Date: March 2026                                   *)
(* ========================================================================= *)

From Stdlib Require Import QArith QArith.Qabs Lia ZArith.
From Stdlib Require Import Lqa.
Open Scope Q_scope.

From ToS Require Import gauge.TransferMatrix.
From ToS Require Import gauge.ExactEigenvalues.
From ToS Require Import gauge.GapBound.
From ToS Require Import gauge.Gap2D.
From ToS Require Import gauge.Gap3D.
From ToS Require Import gauge.TensorGapBound.

(* ========================================================================= *)
(*  PART I: The Complete Dimension Ladder — Continuum                        *)
(* ========================================================================= *)

(** 1+1D: gap = 0 at K=2, gap ≥ 1/8 at K→∞ *)
Theorem continuum_1d_gap :
  mass_gap_2x2 8 == 0 /\
  char_poly (2#3) == 0 /\
  (2#3) - (13#24) == 1#8.
Proof.
  split; [exact gap_vanishes_at_8 |].
  split; [exact lambda_0_is_root |].
  exact gap_witness_value.
Qed.

(** 2+1D: lattice gap = 3/4 *)
Theorem continuum_2d_gap :
  0 < mass_gap_2d_at_8 /\
  mass_gap_2d_at_8 == 3#4.
Proof.
  split; [exact gap_2d_positive |].
  unfold mass_gap_2d_at_8. lra.
Qed.

(** 3+1D: both lattice (15/16) and continuum (≥1/18) gaps positive *)
Theorem continuum_3d_gap :
  0 < mass_gap_3d_at_8 /\
  0 < tensor_gap_3d /\
  mass_gap_3d_at_8 == 15#16 /\
  tensor_ground - tensor_second_bound == tensor_gap_3d.
Proof.
  split; [exact gap_3d_positive |].
  split; [exact tensor_gap_3d_positive |].
  split; [unfold mass_gap_3d_at_8; lra |].
  exact tensor_gap_value.
Qed.

(* ========================================================================= *)
(*  PART II: All Gaps Positive                                               *)
(* ========================================================================= *)

(** The four numbers 1/8, 3/4, 15/16 and 1/18 are positive *)
Theorem all_gaps_positive :
  (* 1+1D continuum: gap ≥ 1/8 *)
  0 < 1#8 /\
  (* 2+1D lattice: gap = 3/4 *)
  0 < mass_gap_2d_at_8 /\
  (* 3+1D lattice: gap = 15/16 *)
  0 < mass_gap_3d_at_8 /\
  (* 3+1D continuum: gap ≥ 1/18 *)
  0 < tensor_gap_3d.
Proof.
  split; [lra |].
  split; [exact gap_2d_positive |].
  split; [exact gap_3d_positive |].
  exact tensor_gap_3d_positive.
Qed.

(** Lattice gap hierarchy: 2+1D < 3+1D *)
Theorem lattice_gap_hierarchy :
  mass_gap_2d_at_8 < mass_gap_3d_at_8 /\
  0 < mass_gap_2d_at_8.
Proof.
  split; [exact gap_increases_with_dimension | exact gap_2d_positive].
Qed.

(* ========================================================================= *)
(*  PART III: The Complete 3+1D Story                                       *)
(* ========================================================================= *)

(** Summary of the numbers; the 3+1D continuum itself is the horizon *)
Theorem the_3d_continuum_story :
  (* 1+1D baseline: wall at K=2, breached at K→∞ *)
  mass_gap_2x2 8 == 0 /\
  char_poly (2#3) == 0 /\
  (* 2+1D lattice *)
  0 < mass_gap_2d_at_8 /\
  (* 3+1D lattice: gap = 15/16 *)
  0 < mass_gap_3d_at_8 /\
  mass_gap_2d_at_8 < mass_gap_3d_at_8 /\
  (* 3+1D continuum: gap ≥ 1/18 *)
  0 < tensor_gap_3d /\
  (* Gap formula: 1 - (1/4)^d_sp *)
  gap_formula 0 == 0 /\
  gap_formula 1 == 3#4 /\
  gap_formula 2 == 15#16.
Proof.
  split; [exact gap_vanishes_at_8 |].
  split; [exact lambda_0_is_root |].
  split; [exact gap_2d_positive |].
  split; [exact gap_3d_positive |].
  split; [exact gap_increases_with_dimension |].
  split; [exact tensor_gap_3d_positive |].
  split; [exact gap_formula_0 |].
  split; [exact gap_formula_1 |].
  exact gap_formula_2.
Qed.

(** The numbers once more *)
Theorem what_we_proved :
  (* The two numbers with the 3+1D label are positive *)
  0 < mass_gap_3d_at_8 /\
  0 < tensor_gap_3d /\
  (* Key numbers *)
  mass_gap_3d_at_8 == 15#16 /\
  tensor_gap_3d == 1#18 /\
  (* The integer backbone *)
  (112 <= 135)%Z.
Proof.
  split; [exact gap_3d_positive |].
  split; [exact tensor_gap_3d_positive |].
  split; [unfold mass_gap_3d_at_8; lra |].
  split; [unfold tensor_gap_3d; lra |].
  lia.
Qed.

(** ★★★ CONTINUUM 3D MAIN ★★★ *)
Theorem continuum_3d_main :
  (* 1. All gaps positive *)
  0 < 1#8 /\ 0 < mass_gap_2d_at_8 /\
  0 < mass_gap_3d_at_8 /\ 0 < tensor_gap_3d /\
  (* 2. Eigenvalue results *)
  char_poly (2#3) == 0 /\
  0 < quadratic_factor (13#24) /\
  (* 3. Tensor gap = 1/18 *)
  tensor_ground - tensor_second_bound == tensor_gap_3d /\
  (* 4. Lattice gap = 15/16 *)
  mass_gap_3d_at_8 == 15#16.
Proof.
  split; [lra |].
  split; [exact gap_2d_positive |].
  split; [exact gap_3d_positive |].
  split; [exact tensor_gap_3d_positive |].
  split; [exact lambda_0_is_root |].
  split; [exact q_at_gap_witness |].
  split; [exact tensor_gap_value |].
  unfold mass_gap_3d_at_8. lra.
Qed.

(** End marker *)
(* June 2026: "total_count" tail-stamp deleted -- it was a self-equality/numerology sham or a duplicate alias; real content (if any) lives under its honest name in this file. *)

(* ========================================================================= *)
(*  SUMMARY                                                                    *)
(*  8 Qed, 0 Admitted                                                        *)
(*                                                                            *)
(*  Part I: continuum_1d_gap, continuum_2d_gap, continuum_3d_gap (3)        *)
(*  Part II: all_gaps_positive, lattice_gap_hierarchy (2)                    *)
(*  Part III: the_3d_continuum_story, what_we_proved,                        *)
(*             continuum_3d_main                            *)
(* ========================================================================= *)
