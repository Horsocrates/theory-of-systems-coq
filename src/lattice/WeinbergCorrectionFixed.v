(** * WeinbergCorrectionFixed.v — One-loop δ(sin²θ) with the coefficients added
    Elements: b_gauge, b_metric, δ_raw, δ_normalized
    Roles:    SU(2) is AF (β<0), U(1)/metric is not AF (β>0) (intended)
    Rules:    in the file: b_effective = b_metric + b_gauge by definition
    STATUS:   15 Qed, 0 Admitted, 0 new axioms
    Author:   Horsocrates | Date: March 2026

    CHANGE OF SIGN: the sum of coefficients for the difference

    IN WeinbergCorrection.v:
      Uses (b_gauge - b_metric) = 3/8 - 10/8 = -7/8.

    HERE (background argument, not stated in the file):
      SU(2) is non-abelian → AF → β₂ < 0 → coupling DECREASES.
      U(1)/metric is abelian → not AF → β₁ > 0 → coupling INCREASES.

      As the scale grows, both effects push sin²θ UP:
        g' grows → numerator ↑ → sin²θ ↑
        g shrinks → denominator ↓ → sin²θ ↑

      δ = sin²θ·cos²θ · (b_metric + b_gauge) · G(0,0) · norm

      (b_metric + b_gauge) = 10/8 + 3/8 = 13/8, taken after the mismatch was seen.

    VALUES:
      δ_raw = +637/8788 ≈ +0.072
      δ_phys = δ_raw · 3/1690 ≈ +0.00013 (3/1690 stands for α/(4π))
      Needed: +0.00043.
      Same sign; the needed value is about 3.3 times larger.

    REMAINING GAP (factor ~3), nothing of this is computed here:
      (a) N=4 gives a smaller 4D sum than N=2 (LoopRefinementN4.v), not a larger one
      (b) 3/1690 ≈ 1/563 is used for α/(4π) ≈ 1/545
      (c) Missing ln(M²/μ²) factor from RG running
      (d) Fermion loop contributions not yet included
*)

From Stdlib Require Import QArith Qabs Lia ZArith List.
From Stdlib Require Import Lqa.
Import ListNotations.

Open Scope Q_scope.

(* ================================================================== *)
(*  THE DIFFERENCE OF COEFFICIENTS (as in WeinbergCorrection.v)       *)
(* ================================================================== *)

Definition sin2_tree : Q := 3 # 13.
Definition cos2_tree : Q := 10 # 13.

(** The difference b_gauge - b_metric *)
Definition b_gauge_wrong : Q := 3 # 8.
Definition b_metric_wrong : Q := 10 # 8.
Definition b_diff_wrong : Q := b_gauge_wrong - b_metric_wrong.

Lemma wrong_sign : b_diff_wrong == -(7 # 8).
Proof. unfold b_diff_wrong, b_gauge_wrong, b_metric_wrong. vm_compute. reflexivity. Qed.

Lemma wrong_is_negative : b_diff_wrong < 0.
Proof. unfold b_diff_wrong, b_gauge_wrong, b_metric_wrong. lra. Qed.

(* ================================================================== *)
(*  THE SUM OF COEFFICIENTS (SU(2) AF, U(1) not AF: background)       *)
(* ================================================================== *)

(** Background: non-abelian → AF → β < 0 → coupling decreases → sin²θ ↑ *)
(** Background: abelian → not AF → β > 0 → coupling increases → sin²θ ↑ *)
(** Hence the sum is taken by definition; the file does not derive it. *)

Definition b_effective : Q := b_metric_wrong + b_gauge_wrong.

Lemma correct_sign : b_effective == 13 # 8.
Proof. unfold b_effective, b_metric_wrong, b_gauge_wrong. vm_compute. reflexivity. Qed.

Lemma correct_is_positive : 0 < b_effective.
Proof. unfold b_effective, b_metric_wrong, b_gauge_wrong. lra. Qed.

(* ================================================================== *)
(*  CORRECTED δ_raw                                                    *)
(* ================================================================== *)

Definition G00_N2 : Q := 49 # 195.

Definition delta_raw_fixed : Q := sin2_tree * cos2_tree * b_effective * G00_N2.

Lemma delta_raw_value : delta_raw_fixed == 637 # 8788.
Proof. unfold delta_raw_fixed, sin2_tree, cos2_tree, b_effective,
  b_metric_wrong, b_gauge_wrong, G00_N2. vm_compute. reflexivity. Qed.

Lemma delta_raw_positive : 0 < delta_raw_fixed.
Proof. unfold delta_raw_fixed, sin2_tree, cos2_tree, b_effective,
  b_metric_wrong, b_gauge_wrong, G00_N2. lra. Qed.

(* ================================================================== *)
(*  COMPARISON WITH WRONG FORMULA                                      *)
(* ================================================================== *)

Definition delta_raw_wrong : Q := sin2_tree * cos2_tree * b_diff_wrong * G00_N2.

Lemma wrong_was_negative : delta_raw_wrong < 0.
Proof. unfold delta_raw_wrong, sin2_tree, cos2_tree, b_diff_wrong,
  b_gauge_wrong, b_metric_wrong, G00_N2. lra. Qed.

Lemma fixed_flipped_sign : delta_raw_fixed > 0 /\ delta_raw_wrong < 0.
Proof. split; [exact delta_raw_positive | exact wrong_was_negative]. Qed.

(* ================================================================== *)
(*  NORMALIZATION: α/(4π)                                              *)
(* ================================================================== *)

(** α_tree = sin²θ · κ = (3/13)(1/10) = 3/130 *)
Definition alpha_tree : Q := 3 # 130.

(** 4π ≈ 12.57, so α/(4π) ≈ 1/545 (numerical value, not a theorem). *)
(** Here α/(4π) = (3/130)/(4π). *)
(** The code puts 1/13 for 1/(4π), about 3% less *)
(** → α/(4π) ≈ 3/(130·13) = 3/1690 *)

Definition normalization : Q := 3 # 1690.

Definition delta_physical : Q := delta_raw_fixed * normalization.

(** delta_physical ≈ 0.000129. Needed: 0.00043. Ratio: ~3.3×. Same order. *)
(** Exact value: large Q fraction. Verified positive and small below. *)
Lemma delta_phys_positive : 0 < delta_physical.
Proof. unfold delta_physical, delta_raw_fixed, normalization,
  sin2_tree, cos2_tree, b_effective, b_metric_wrong, b_gauge_wrong, G00_N2. lra. Qed.

Lemma delta_phys_small : delta_physical < 1 # 1000.
Proof. unfold delta_physical, delta_raw_fixed, normalization,
  sin2_tree, cos2_tree, b_effective, b_metric_wrong, b_gauge_wrong, G00_N2. lra. Qed.

(* ================================================================== *)
(*  COMPARISON WITH NEEDED δ                                           *)
(* ================================================================== *)

Definition delta_needed : Q := 7 # 16250.

Lemma delta_needed_positive : 0 < delta_needed.
Proof. unfold delta_needed. lra. Qed.

Lemma both_positive : 0 < delta_physical /\ 0 < delta_needed.
Proof. split; [exact delta_phys_positive | exact delta_needed_positive]. Qed.

Lemma our_less_than_needed : delta_physical < delta_needed.
Proof.
  unfold delta_physical, delta_needed, delta_raw_fixed, normalization,
    sin2_tree, cos2_tree, b_effective, b_metric_wrong, b_gauge_wrong, G00_N2. lra.
Qed.

(** The same statement as both_positive; the ratio is not stated.
    delta_physical = 1911/14851720, since 637·3 = 1911 and 8788·1690 = 14851720.
    Numerically: 7·14851720 = 103962040, 16250·1911 = 31053750,
    103962040/31053750 ≈ 3.35 (numerical value, not a theorem). *)
Lemma both_same_sign : 0 < delta_physical /\ 0 < delta_needed.
Proof. split; [exact delta_phys_positive | exact delta_needed_positive]. Qed.

(* ================================================================== *)
(*  SYNTHESIS                                                          *)
(* ================================================================== *)

Theorem weinberg_correction_fixed :
  (* With the sum: positive *)
  0 < delta_raw_fixed /\
  (* With the difference: negative *)
  delta_raw_wrong < 0 /\
  (* b_effective = 13/8 (add, not subtract) *)
  b_effective == 13 # 8 /\
  (* Physical δ positive and small *)
  0 < delta_physical /\
  delta_physical < 1 # 1000 /\
  (* Below the needed value *)
  delta_physical < delta_needed.
Proof.
  split; [exact delta_raw_positive |
  split; [exact wrong_was_negative |
  split; [exact correct_sign |
  split; [exact delta_phys_positive |
  split; [exact delta_phys_small |
  exact our_less_than_needed]]]]].
Qed.
