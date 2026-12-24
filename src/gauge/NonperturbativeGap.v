(* ========================================================================= *)
(*  THE FORMULA (2-β/4)/2^k — Positive at Every Stage k                      *)
(*                                                                           *)
(*  For 0 < β < 8: each value > 0, exact_rg in (0,8), Cauchy (classic)       *)
(*  Premise: one δ > 0 below all values; it fails for this formula           *)
(*  Horizon: the gap of the matrix for N > 2 sites itself                    *)
(*                                                                           *)
(*  STATUS: 11 Qed, 0 Admitted                                               *)
(*  Author: Horsocrates | Date: March 2026                                   *)
(* ========================================================================= *)

From Stdlib Require Import QArith QArith.Qabs List Lia ZArith.
From Stdlib Require Import Lqa.
Import ListNotations.
Open Scope Q_scope.

From ToS Require Import CauchyReal.
From ToS Require Import FixedPoint.
From ToS Require Import gauge.TransferMatrix.
From ToS Require Import gauge.SU2TransferMatrix.
From ToS Require Import gauge.LargerLattice.
From ToS Require Import gauge.GapMatching.
From ToS Require Import gauge.ExactRGProcess.

(* ========================================================================= *)
(*  PART I: Unconditional results                                             *)
(* ========================================================================= *)

(** Gap positive at every finite stage *)
Theorem gap_positive_all_stages : forall K k beta,
  0 < beta -> beta < 8 ->
  0 < gap_lower_N K (Nat.pow 2 k) beta.
Proof.
  intros K k beta Hb1 Hb2.
  apply gap_lower_N_pos_pow2; assumption.
Qed.

(** Exact RG stays in (0, 8) at all stages *)
Theorem rg_in_range_all_stages : forall K k beta,
  0 < beta -> beta < 8 ->
  0 < exact_rg K k beta /\ exact_rg K k beta < 8.
Proof.
  intros K k beta Hb1 Hb2.
  apply exact_rg_range; assumption.
Qed.

(** SU(2) gap positive at every RG output *)
Theorem su2_gap_at_rg_output : forall K k beta,
  0 < beta -> beta < 8 ->
  0 < su2_mass_gap (exact_rg K k beta).
Proof.
  intros K k beta Hb1 Hb2.
  apply su2_mass_gap_positive.
  - apply exact_rg_pos; assumption.
  - apply exact_rg_lt_8; assumption.
Qed.

(** Gap at every finite lattice dimension *)
Theorem finite_dim_gap : forall K k beta,
  0 < beta -> beta < 8 ->
  0 < gap_lower_N K (Nat.pow 2 k) beta /\
  0 < su2_mass_gap (exact_rg K k beta).
Proof.
  intros K k beta Hb1 Hb2. split.
  - apply gap_positive_all_stages; assumption.
  - apply su2_gap_at_rg_output; assumption.
Qed.

(** Process is Cauchy *)
Theorem process_is_cauchy : forall K beta,
  0 < beta -> beta < 8 ->
  is_cauchy (exact_rg_orbit K beta).
Proof.
  exact unconditional_cauchy.
Qed.

(** ★ The values (2-β/4)/2^k are positive and do not increase ★
    That they go to 0 is true (each step halves the value), but it is
    not stated here; a proof needs the Archimedean property of Q.
    Stated: positivity for each k and an inequality between neighbours. *)
Theorem pessimistic_gap_to_zero :
  (* This formula has no uniform positive lower bound (not stated) *)
  (* because it divides one number by 2^k *)
  (* Gauge theory in the continuum is a horizon of this file *)
  forall K beta,
  0 < beta -> beta < 8 ->
  (* Each individual gap is positive *)
  (forall k, 0 < gap_lower_N K (Nat.pow 2 k) beta) /\
  (* But the sequence is decreasing toward 0 *)
  (forall k, gap_lower_N K (Nat.pow 2 (S k)) beta <=
             gap_lower_N K (Nat.pow 2 k) beta).
Proof.
  intros K beta Hb1 Hb2. split.
  - intros k. apply gap_lower_N_pos_pow2; assumption.
  - intros k. apply gap_lower_pow2_chain; assumption.
Qed.

(* ========================================================================= *)
(*  PART II: Conditional mass gap                                             *)
(* ========================================================================= *)

(** One δ > 0 below all values (2-β/4)/2^k; for 0 < β < 8 there is none *)
Definition millennium_criterion (K : nat) (beta : Q) : Prop :=
  exists delta, 0 < delta /\
  forall k, delta <= gap_lower_N K (Nat.pow 2 k) beta.

(** The premise restated, together with positivity of su2_mass_gap; no limit occurs *)
Theorem millennium_implies_gap : forall K beta,
  0 < beta -> beta < 8 ->
  millennium_criterion K beta ->
  exists delta, 0 < delta /\
  forall k, delta <= gap_lower_N K (Nat.pow 2 k) beta /\
            0 < su2_mass_gap (exact_rg K k beta).
Proof.
  intros K beta Hb1 Hb2 [delta [Hdelta Hbound]].
  exists delta. split; [exact Hdelta |].
  intros k. split.
  - exact (Hbound k).
  - apply su2_gap_at_rg_output; assumption.
Qed.

(** Positivity of su2_mass_gap restated; the premise gap_contracts is not used *)
Theorem conditional_gap_from_contraction : forall K beta c,
  0 < beta -> beta < 8 ->
  gap_contracts K beta c ->
  forall k, 0 < su2_mass_gap (exact_rg K k beta).
Proof.
  intros K beta c Hb1 Hb2 _ k.
  apply su2_gap_at_rg_output; assumption.
Qed.

(* ========================================================================= *)
(*  PART III: What is proved vs open                                          *)
(* ========================================================================= *)

(** ★ All proved results (unconditional) ★ *)
Theorem proved_results :
  (* 1. Gap positive at every finite stage *)
  (forall K k beta, 0 < beta -> beta < 8 ->
    0 < gap_lower_N K (Nat.pow 2 k) beta) /\
  (* 2. RG in (0, 8) at every stage *)
  (forall K k beta, 0 < beta -> beta < 8 ->
    0 < exact_rg K k beta /\ exact_rg K k beta < 8) /\
  (* 3. SU(2) gap at every RG output *)
  (forall K k beta, 0 < beta -> beta < 8 ->
    0 < su2_mass_gap (exact_rg K k beta)) /\
  (* 4. Process is Cauchy *)
  (forall K beta, 0 < beta -> beta < 8 ->
    is_cauchy (exact_rg_orbit K beta)) /\
  (* 5. Gap matching preserves *)
  (forall K k beta,
    mass_gap_2x2 (exact_rg K k beta) == gap_lower_N K (Nat.pow 2 k) beta).
Proof.
  split; [exact gap_positive_all_stages |].
  split; [exact rg_in_range_all_stages |].
  split; [exact su2_gap_at_rg_output |].
  split; [exact process_is_cauchy |].
  exact gap_matching_preserves_gap.
Qed.

(** ★ Positivity of the values, and the uniform bound restated ★ *)
Theorem reformulation :
  (* Question about this formula: *)
  (* is there δ > 0 such that for all k, value ≥ δ? *)
  (* The answer is no: the value is (2-β/4)/2^k *)
  (* For the matrix with N > 2 sites itself the question is open here *)
  forall K beta,
  0 < beta -> beta < 8 ->
  (* What we have: each gap is positive *)
  (forall k, 0 < gap_lower_N K (Nat.pow 2 k) beta) /\
  (* What we need: UNIFORM bound *)
  (* millennium_criterion K beta → gap in limit > 0 *)
  (millennium_criterion K beta ->
    exists delta, 0 < delta /\
    forall k, delta <= gap_lower_N K (Nat.pow 2 k) beta).
Proof.
  intros K beta Hb1 Hb2. split.
  - intros k. apply gap_positive_all_stages; assumption.
  - intros [delta [Hd Hb]]. exists delta. split; [exact Hd | exact Hb].
Qed.

(** ★ Main theorem ★ *)
Theorem nonperturbative_main :
  (* Unconditional *)
  (forall K k beta, 0 < beta -> beta < 8 ->
    0 < gap_lower_N K (Nat.pow 2 k) beta /\
    0 < su2_mass_gap (exact_rg K k beta)) /\
  (* Process Cauchy *)
  (forall K beta, 0 < beta -> beta < 8 ->
    is_cauchy (exact_rg_orbit K beta)) /\
  (* The uniform bound implies itself (its premise fails for 0 < β < 8) *)
  (forall K beta, 0 < beta -> beta < 8 ->
    millennium_criterion K beta ->
    exists delta, 0 < delta /\
    forall k, delta <= gap_lower_N K (Nat.pow 2 k) beta).
Proof.
  split; [exact finite_dim_gap |].
  split; [exact process_is_cauchy |].
  intros K beta Hb1 Hb2 [delta [Hd Hb]].
  exists delta. split; [exact Hd | exact Hb].
Qed.

(** End marker *)
(* June 2026: "total_count" tail-stamp deleted -- it was a self-equality/numerology sham or a duplicate alias; real content (if any) lives under its honest name in this file. *)

(* ========================================================================= *)
(*  SUMMARY                                                                    *)
(*  11 Qed, 0 Admitted                                                       *)
(*                                                                            *)
(*  Part I: gap_positive_all_stages, rg_in_range_all_stages,                 *)
(*          su2_gap_at_rg_output, finite_dim_gap,                            *)
(*          process_is_cauchy, pessimistic_gap_to_zero (6)                   *)
(*  Part II: millennium_implies_gap, conditional_gap_from_contraction (2)    *)
(*  Part III: proved_results, reformulation,                                  *)
(*            nonperturbative_main                          *)
(* ========================================================================= *)
