(* ========================================================================= *)
(*  GAP 3D — The Step 1 - 1/16 at β=8 in 3+1D                                *)
(*                                                                            *)
(*  At β=8: eigenvalues {1, 1, 1/16×6}; step to the next distinct: 15/16.    *)
(*  Numbers side by side: 0 (1+1D, with multiplicity), 3/4, 15/16 (steps).   *)
(*  Formula 1 - (1/4)^d_sp is set by definition, compared at d_sp=0,1,2.     *)
(*                                                                            *)
(*  STATUS: 13 Qed, 0 Admitted                                               *)
(*  Author: Horsocrates | Date: March 2026                                   *)
(* ========================================================================= *)

From Stdlib Require Import QArith QArith.Qabs Lia ZArith.
From Stdlib Require Import Lqa.
Open Scope Q_scope.

From ToS Require Import gauge.Coupled2D.
From ToS Require Import gauge.Coupled3D.
From ToS Require Import gauge.Block3D.
From ToS Require Import gauge.Gap2D.
From ToS Require Import gauge.TransferMatrix.

(* ========================================================================= *)
(*  PART I: Mass Gap at β=8                                                   *)
(* ========================================================================= *)

Definition mass_gap_3d_at_8 : Q := 15#16.

Theorem gap_3d_value : 1 - (1#16) == mass_gap_3d_at_8.
Proof. unfold mass_gap_3d_at_8, Qeq. simpl. lia. Qed.

Theorem gap_3d_positive : 0 < mass_gap_3d_at_8.
Proof. unfold mass_gap_3d_at_8. lra. Qed.

(** Diagonal entries of the even block at β=8 and the value of the constant 15/16 *)
Theorem gap_from_eigenvalues :
  (* Eigenvalue 1 from even block *)
  even_block_00 8 == 1 * 2 /\
  (* Eigenvalue 1/16 from even block *)
  even_block_11 8 == (1#16) * 6 /\
  (* Gap = 1 - 1/16 = 15/16 *)
  mass_gap_3d_at_8 == 15#16.
Proof.
  split; [exact even_eigenvalue_ground |].
  split; [exact even_eigenvalue_excited |].
  unfold mass_gap_3d_at_8. lra.
Qed.

(* ========================================================================= *)
(*  PART II: Dimension Ladder                                                  *)
(* ========================================================================= *)

(** ★ THREE FACTS AT β=8: one gap is zero, two steps are positive ★ *)
Theorem dimension_ladder_at_8 :
  (* 1+1D: difference of the eigenvalues 1 and 1 *)
  mass_gap_2x2 8 == 0 /\
  (* 2+1D: step from 1 to the next distinct eigenvalue *)
  0 < mass_gap_2d_at_8 /\
  (* 3+1D: step from 1 to the next distinct eigenvalue *)
  0 < mass_gap_3d_at_8.
Proof.
  split; [exact gap_vanishes_at_8 |].
  split; [exact gap_2d_positive |].
  exact gap_3d_positive.
Qed.

(** Strict ordering: 0 < 3/4 < 15/16 *)
Theorem gap_increases_with_dimension :
  mass_gap_2d_at_8 < mass_gap_3d_at_8.
Proof. unfold mass_gap_2d_at_8, mass_gap_3d_at_8. lra. Qed.

(** 3+1D gap exceeds both lower-dim gaps *)
Theorem gap_3d_exceeds_all :
  mass_gap_2x2 8 < mass_gap_3d_at_8 /\
  mass_gap_2d_at_8 < mass_gap_3d_at_8.
Proof.
  split.
  - assert (H := gap_vanishes_at_8). assert (Hp := gap_3d_positive). lra.
  - exact gap_increases_with_dimension.
Qed.

(* ========================================================================= *)
(*  PART III: Gap Formula                                                      *)
(* ========================================================================= *)

(** (γ²)^d_sp = (1/4)^d_sp at γ=1/2 *)
Fixpoint gamma_sq_power (d_sp : nat) : Q :=
  match d_sp with
  | O => 1
  | S m => (1#4) * gamma_sq_power m
  end.

(** Set by definition: 1 - (1/4)^d_sp *)
Definition gap_formula (d_sp : nat) : Q :=
  1 - gamma_sq_power d_sp.

Theorem gap_formula_0 : gap_formula 0 == 0.
Proof. unfold gap_formula, gamma_sq_power. lra. Qed.

Theorem gap_formula_1 : gap_formula 1 == 3#4.
Proof. unfold gap_formula, gamma_sq_power, Qeq. simpl. lia. Qed.

Theorem gap_formula_2 : gap_formula 2 == 15#16.
Proof. unfold gap_formula, gamma_sq_power, Qeq. simpl. lia. Qed.

Theorem gap_formula_3 : gap_formula 3 == 63#64.
Proof. unfold gap_formula, gamma_sq_power, Qeq. simpl. lia. Qed.

(** The formula agrees with the constants 0, 3/4, 15/16 at d_sp = 0, 1, 2 *)
Theorem gap_formula_matches :
  gap_formula 0 == 0 /\
  gap_formula 1 == mass_gap_2d_at_8 /\
  gap_formula 2 == mass_gap_3d_at_8.
Proof.
  split; [exact gap_formula_0 |].
  split.
  - assert (H := gap_formula_1). unfold mass_gap_2d_at_8. lra.
  - assert (H := gap_formula_2). unfold mass_gap_3d_at_8. lra.
Qed.

(** Weights at β=8: 1 for class 0, 1/4 for class 1 *)
Theorem confinement_weights :
  w3d 8 0 == 1 /\
  w3d 8 1 == 1#4.
Proof.
  split; [exact w3d_at_8_0 | exact w3d_at_8_1].
Qed.

(* ========================================================================= *)
(*  PART IV: Summary                                                          *)
(* ========================================================================= *)

(** ★ GAP 3D MAIN ★ *)
Theorem gap_3d_main :
  (* 1. Gap = 15/16 *)
  mass_gap_3d_at_8 == 15#16 /\
  (* 2. Gap > 0 *)
  0 < mass_gap_3d_at_8 /\
  (* 3. Gap exceeds 2+1D *)
  mass_gap_2d_at_8 < mass_gap_3d_at_8 /\
  (* 4. Formula matches *)
  gap_formula 2 == mass_gap_3d_at_8.
Proof.
  split; [unfold mass_gap_3d_at_8; lra |].
  split; [exact gap_3d_positive |].
  split; [exact gap_increases_with_dimension |].
  exact (proj2 (proj2 gap_formula_matches)).
Qed.

(** End marker *)
(* June 2026: "total_count" tail-stamp deleted -- it was a self-equality/numerology sham or a duplicate alias; real content (if any) lives under its honest name in this file. *)

(* ========================================================================= *)
(*  SUMMARY                                                                    *)
(*  13 Qed, 0 Admitted                                                       *)
(*                                                                            *)
(*  Part I: gap_3d_value, gap_3d_positive, gap_from_eigenvalues (3)          *)
(*  Part II: dimension_ladder_at_8, gap_increases_with_dimension,             *)
(*           gap_3d_exceeds_all (3)                                           *)
(*  Part III: gap_formula_0/1/2/3, gap_formula_matches,                      *)
(*            confinement_weights (6)                                         *)
(*  Part IV: gap_3d_main                                    *)
(* ========================================================================= *)
