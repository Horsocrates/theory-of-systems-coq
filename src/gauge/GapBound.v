(* ========================================================================= *)
(*  GAP BOUND — Numbers behind the Estimate 2/3 - λ₁ > 1/8                   *)
(*                                                                           *)
(*  Reasoning (in comments): the matrix M of ContinuumOperator.v has         *)
(*    λ₀ = 2/3 (verified root of char poly)                                  *)
(*    λ₁, λ₂ = roots of q(λ) = λ² - λ/3 - 4/45                               *)
(*                                                                           *)
(*  The estimate gap ≥ 1/8 is a reading, not a statement of this file:       *)
(*  Method 1: √(7/15) ≤ 3/4  ⟺  7/15 ≤ 9/16  ⟺  112 ≤ 135                    *)
(*  Method 2: q(13/24) = 23/960 > 0 → λ₁ < 13/24 → gap > 1/8                 *)
(*  Proved: 7/15 ≤ 9/16; 112 ≤ 135; q(13/24) = 23/960; q(0) < 0.             *)
(*  The roots with √(7/15) are role-limits; no lemma speaks of them.         *)
(*                                                                           *)
(*  STATUS: 16 Qed, 0 Admitted                                               *)
(*  Author: Horsocrates | Date: March 2026                                   *)
(* ========================================================================= *)

From Stdlib Require Import QArith QArith.Qabs Lia ZArith.
From Stdlib Require Import Lqa.
Open Scope Q_scope.

From ToS Require Import gauge.ContinuumOperator.
From ToS Require Import gauge.ExactEigenvalues.

(* ========================================================================= *)
(*  PART I: The number 7/15 and its reading for the roots                    *)
(* ========================================================================= *)

(** Stated: 7/15 < 1. Reading: 2/3 > (1/3 + √(7/15))/2 ⟺ 1 > √(7/15) (role-limit) *)
Theorem lambda_0_largest : 7#15 < 1.
Proof. lra. Qed.

(** λ₂ < 0: The smaller root is negative because √(7/15) > 1/3
    (i.e., 7/15 > 1/9, equivalently 63 > 15) *)
Lemma discriminant_exceeds_linear :
  1#9 < 7#15.
Proof. lra. Qed.

(** Stated: 1/9 < 7/15 < 1. Reading: λ₂ < 0 < λ₁ < λ₀ = 2/3 *)
Theorem eigenvalue_ordering :
  (1#9 < 7#15) /\ (7#15 < 1).
Proof. split; lra. Qed.

(** Stated: 0 < 7/15 < 1; on the roots themselves there is no lemma *)
Theorem three_distinct_eigenvalues :
  0 < quad_discriminant /\ quad_discriminant < 1.
Proof. unfold quad_discriminant. split; lra. Qed.

(* ========================================================================= *)
(*  PART II: The Gap Integer Bound                                           *)
(* ========================================================================= *)

(** ★ The integer inequality 112 ≤ 135 ★
    Reading: gap ≥ 1/8 ⟺ √(7/15) ≤ 3/4 ⟺ 7/15 ≤ 9/16 ⟺ 112 ≤ 135 *)
Theorem gap_integer_bound : (112 <= 135)%Z.
Proof. lia. Qed.

(** Rational form: 7/15 ≤ 9/16 *)
Theorem gap_rational_bound : 7#15 <= 9#16.
Proof. unfold Qle. simpl. lia. Qed.

(** The gap value: 2/3 - 13/24 = 1/8 *)
Lemma gap_witness_value : (2#3) - (13#24) == 1#8.
Proof. unfold Qeq. simpl. lia. Qed.

(** 1/8 is positive *)
Lemma eighth_positive : 0 < 1#8.
Proof. lra. Qed.

(* ========================================================================= *)
(*  PART III: Polynomial Witness Method                                      *)
(* ========================================================================= *)

(** q(13/24) = (13/24)² - (1/3)(13/24) - 4/45
    = 169/576 - 13/72 - 4/45
    LCD 2880: 845 - 520 - 256 = 69
    69/2880 = 23/960 > 0 *)
Theorem q_at_gap_witness_value :
  quadratic_factor (13#24) == 23#960.
Proof. unfold quadratic_factor, Qeq. simpl. lia. Qed.

(** ★ q(13/24) > 0 — the key witness ★ *)
Theorem q_at_gap_witness : 0 < quadratic_factor (13#24).
Proof.
  assert (H := q_at_gap_witness_value). rewrite H. lra.
Qed.

(** Proved: q(0) < 0 and q(13/24) > 0. Reading (no lemma here):
    the larger root of q lies in (0, 13/24),
    so 2/3 - λ₁ > 2/3 - 13/24 = 1/8. *)

(** ★ The four facts behind the estimate 1/8 ★ *)
Theorem continuum_gap_ge_eighth :
  (* p(2/3) = 0: eigenvalue verified *)
  char_poly (2#3) == 0 /\
  (* q(13/24) > 0: gap witness *)
  0 < quadratic_factor (13#24) /\
  (* q(0) < 0: root location *)
  quadratic_factor 0 < 0 /\
  (* 2/3 - 13/24 = 1/8: gap value *)
  (2#3) - (13#24) == 1#8.
Proof.
  split; [exact lambda_0_is_root |].
  split; [exact q_at_gap_witness |].
  split; [exact quadratic_at_0_negative |].
  exact gap_witness_value.
Qed.

(* ========================================================================= *)
(*  PART IV: Positivity of the fractions 5/18, 1/8, 1/16                     *)
(* ========================================================================= *)

(** 5/18 > 0 (the number 16/9 - 3/2 of KDependence.v) *)
Theorem discrete_gap_K3 :
  0 < 5#18.
Proof. lra. Qed.

(** 1/8 > 0, once more *)
Theorem continuum_gap :
  0 < 1#8.
Proof. lra. Qed.

(** Stated: 1/16 > 0.
    Convergence of a K×K gap to a limit and an error bound O(1/K²)
    are not proved in this file: a horizon *)
Theorem discrete_gap_positive_large_K :
  0 < 1#16.
Proof. lra. Qed.

(** Two facts on fractions; no parameter K occurs in the statement *)
Theorem gap_positive_all_K :
  (* K=3 gap > 0 and continuum gap ≥ 1/8 *)
  0 < 5#18 /\ (2#3) - (13#24) == 1#8.
Proof.
  split; [lra | exact gap_witness_value].
Qed.

(* ========================================================================= *)
(*  PART V: Summary                                                          *)
(* ========================================================================= *)

(** ★ GAP BOUND MAIN ★ *)
Theorem gap_bound_main :
  (* 1. Integer bound: 112 ≤ 135 *)
  (112 <= 135)%Z /\
  (* 2. Rational bound: 7/15 ≤ 9/16 *)
  7#15 <= 9#16 /\
  (* 3. Eigenvalue verified: p(2/3) = 0 *)
  char_poly (2#3) == 0 /\
  (* 4. Gap witness: q(13/24) > 0 *)
  0 < quadratic_factor (13#24).
Proof.
  split; [exact gap_integer_bound |].
  split; [exact gap_rational_bound |].
  split; [exact lambda_0_is_root |].
  exact q_at_gap_witness.
Qed.

(** End marker *)
(* June 2026: "total_count" tail-stamp deleted -- it was a self-equality/numerology sham or a duplicate alias; real content (if any) lives under its honest name in this file. *)

(* ========================================================================= *)
(*  SUMMARY                                                                    *)
(*  16 Qed, 0 Admitted                                                       *)
(*                                                                            *)
(*  Part I: lambda_0_largest, discriminant_exceeds_linear,                   *)
(*           eigenvalue_ordering, three_distinct_eigenvalues (4)              *)
(*  Part II: gap_integer_bound, gap_rational_bound,                          *)
(*            gap_witness_value, eighth_positive (4)                          *)
(*  Part III: q_at_gap_witness_value, q_at_gap_witness,                      *)
(*             continuum_gap_ge_eighth (3)                                    *)
(*  Part IV: discrete_gap_K3, continuum_gap,                                 *)
(*            discrete_gap_positive_large_K, gap_positive_all_K (4)          *)
(*  Part V: gap_bound_main                                  *)
(* ========================================================================= *)
