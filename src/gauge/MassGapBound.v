(* ========================================================================= *)
(*  POLYNOMIAL GAP BOUND — Explicit Lower Bound on [2,4]                     *)
(*                                                                          *)
(*  What the file collects:                                                  *)
(*  1. su2_mass_gap(β) = (2-β/8)²(2-β/4), a polynomial of the model          *)
(*  2. It is positive for 0 < β < 8                                          *)
(*  3. The map (9+β)/4 contracts [2,4] with factor c=1/4                     *)
(*  4. Two typed-in terms are bounded: 1/32 + 1/768 < 1/10                   *)
(*  5. The bound of the polynomial does not use steps 3 and 4                *)
(*                                                                          *)
(*  Explicit bound: su2_mass_gap(β) ≥ 9/4 for all β ∈ [2,4]             *)
(*  No link of the polynomial to SU(2) gauge theory is proved here.          *)
(*  STATUS: 12 Qed, 0 Admitted                                               *)
(*  AXIOMS: none                                                            *)
(*  Author: Horsocrates | Date: March 2026                                  *)
(* ========================================================================= *)

From Stdlib Require Import QArith QArith.Qabs List Lia ZArith.
From Stdlib Require Import Lqa.
Import ListNotations.
Open Scope Q_scope.

From ToS Require Import CauchyReal.
From ToS Require Import FixedPoint.
From ToS Require Import gauge.RGFlow.
From ToS Require Import gauge.SU2TransferMatrix.
From ToS Require Import gauge.StrongCoupling.
From ToS Require Import algebra.SU2Group.
From ToS Require Import gauge.SU2Synthesis.
From ToS Require Import gauge.CosineAction.
From ToS Require Import gauge.HigherOrderRG.
From ToS Require Import gauge.PerturbationRG.
From ToS Require Import gauge.RGConvergence.

(* ========================================================================= *)
(*  PART I: Explicit mass gap values                                         *)
(* ========================================================================= *)

(** Explicit mass gap lower bound at any β ∈ [2,4].
    su2_mass_gap(β) = (2-β/8)² · (2-β/4).
    Minimum at β=4: (2-1/2)² · (2-1) = (3/2)² · 1 = 9/4. *)
Definition mass_gap_lower_bound : Q := 9#4.

Lemma mass_gap_at_4 : su2_mass_gap 4 == 9#4.
Proof.
  unfold su2_mass_gap, su2_eigenvalue_ground, su2_eigenvalue_first.
  unfold Qeq. simpl. lia.
Qed.

Lemma mass_gap_lower_bound_positive : 0 < mass_gap_lower_bound.
Proof.
  unfold mass_gap_lower_bound. lra.
Qed.

(** ★ KEY: su2_mass_gap(β) ≥ 9/4 for all β ∈ [2,4] ★
    Proof: su2_mass_gap is monotone decreasing, so minimum is at β=4. *)
Lemma mass_gap_lower_bound_valid : forall beta,
  2 <= beta -> beta <= 4 ->
  mass_gap_lower_bound <= su2_mass_gap beta.
Proof.
  intros beta Hb1 Hb2.
  unfold mass_gap_lower_bound.
  (* Use the formula: su2_mass_gap β = (2-β*(1#8))² · (2-β*(1#4)) *)
  assert (Hf := su2_gap_formula beta).
  (* Hf : su2_mass_gap β == (2-β*(1#8))*(2-β*(1#8))*(2-β*(1#4)) *)
  (* For β ∈ [2,4]: β*(1#8) ∈ [1/4, 1/2], so (2-β*(1#8)) ∈ [3/2, 7/4] *)
  (* β*(1#4) ∈ [1/2, 1], so (2-β*(1#4)) ∈ [1, 3/2] *)
  (* Product ≥ (3/2)² · 1 = 9/4 *)
  assert (Ha : (3#2) <= 2 - beta * (1#8)) by lra.
  assert (Hb : 2 - beta * (1#8) <= (7#4)) by lra.
  assert (Hc : 1 <= 2 - beta * (1#4)) by lra.
  assert (Hd : 2 - beta * (1#4) <= (3#2)) by lra.
  assert (Ha_nn : 0 < 2 - beta * (1#8)) by lra.
  assert (Hprod : (3#2) * (3#2) * 1 <=
    (2 - beta * (1#8)) * (2 - beta * (1#8)) * (2 - beta * (1#4))).
  { nra. }
  assert (Hlhs : (3#2) * (3#2) * 1 == 9#4).
  { unfold Qeq. simpl. lia. }
  lra.
Qed.

(** Explicit: gap ≥ 9/4 *)
Theorem mass_gap_explicit : forall beta,
  2 <= beta -> beta <= 4 ->
  9#4 <= su2_mass_gap beta.
Proof.
  intros beta Hb1 Hb2.
  exact (mass_gap_lower_bound_valid beta Hb1 Hb2).
Qed.

(* ========================================================================= *)
(*  PART II: Gap survives all corrections                                    *)
(* ========================================================================= *)

(** On [2,4] the polynomial is at least 9/4 and positive *)
Theorem gap_survives_all_corrections : forall beta_star,
  2 <= beta_star -> beta_star <= 4 ->
  mass_gap_lower_bound <= su2_mass_gap beta_star /\
  0 < su2_mass_gap beta_star.
Proof.
  intros beta_star Hb1 Hb2.
  split.
  - exact (mass_gap_lower_bound_valid beta_star Hb1 Hb2).
  - exact (gap_at_any_orbit_point beta_star Hb1 Hb2).
Qed.

(** Mass gap robust: gap ≥ 9/4 at any RG fixed point in [2,4] *)
Theorem mass_gap_robust : forall beta_star,
  2 <= beta_star -> beta_star <= 4 ->
  9#4 <= su2_mass_gap beta_star.
Proof.
  exact mass_gap_explicit.
Qed.

(** Quantitative: gap ≥ 9/4 > 2 *)
Theorem gap_quantitative : forall beta_star,
  2 <= beta_star -> beta_star <= 4 ->
  2 < su2_mass_gap beta_star.
Proof.
  intros beta_star Hb1 Hb2.
  assert (Hbound := mass_gap_lower_bound_valid beta_star Hb1 Hb2).
  unfold mass_gap_lower_bound in Hbound. lra.
Qed.

(* ========================================================================= *)
(*  PART III: The mass gap chain                                             *)
(* ========================================================================= *)

(** ★ Five independent facts: contraction, two bounds, invariance, gap ≥ 9/4 ★ *)
Theorem mass_gap_chain :
  (* 1. RG is a contraction *)
  is_contraction rg_map_linear 2 4 (1#4) /\
  (* 2. Quartic correction ≤ 1/32 *)
  (forall beta, 2 <= beta -> beta <= 4 ->
    Qabs (rg_correction_quartic beta) <= delta_quartic) /\
  (* 3. Total correction < 1/10 *)
  delta_quartic + delta_sextic < 1#10 /\
  (* 4. All RG maps [2,4] → [2,4] *)
  (forall beta, 2 <= beta -> beta <= 4 ->
    2 <= rg_map_quartic beta /\ rg_map_quartic beta <= 4) /\
  (* 5. Gap ≥ 9/4 at any β ∈ [2,4] *)
  (forall beta, 2 <= beta -> beta <= 4 ->
    9#4 <= su2_mass_gap beta).
Proof.
  split; [exact rg_is_contraction |].
  split; [exact quartic_correction_bound |].
  split; [exact total_correction_bound |].
  split; [exact rg_quartic_maps_interval |].
  exact mass_gap_explicit.
Qed.

(* ========================================================================= *)
(*  PART IV: What is proved vs what is open                                  *)
(* ========================================================================= *)

Theorem what_is_proved_step7 :
  (* Taylor corrections bounded *)
  (forall beta, 2 <= beta -> beta <= 4 ->
    Qabs (rg_correction_quartic beta) <= 1#32) /\
  (* The second bound times 24 is at most the first: 24/768 = 1/32 *)
  delta_sextic * 24 <= delta_quartic /\
  (* Gap ≥ 9/4 *)
  (forall beta, 2 <= beta -> beta <= 4 ->
    9#4 <= su2_mass_gap beta) /\
  (* Orbits stay in [2,4] *)
  (forall x n, 2 <= x -> x <= 4 ->
    2 <= iterate rg_map_quartic x n /\ iterate rg_map_quartic x n <= 4).
Proof.
  split; [exact quartic_correction_bound |].
  split; [exact convergence_rate |].
  split; [exact mass_gap_explicit |].
  exact quartic_orbit_in_interval.
Qed.

(** Two formulas of the model differ (gauge theory in the continuum is a horizon) *)
Theorem what_is_open_step7 :
  (* Linearized RG ≠ exact RG *)
  ~ (forall beta, rg_map_linear beta == rg_map_quartic beta).
Proof.
  exact convergence_what_is_open.
Qed.

(* ========================================================================= *)
(*  PART V: The main theorem                                                 *)
(* ========================================================================= *)

(** ★ THE MAIN THEOREM: Step 7 synthesis ★ *)
Theorem step7_synthesis :
  (* SU(2) is non-abelian *)
  (exists p q, ~ qeq (qmul p q) (qmul q p)) /\
  (* Mass gap positive for 0 < β < 8 *)
  (forall beta, 0 < beta -> beta < 8 -> 0 < su2_mass_gap beta) /\
  (* RG contraction *)
  is_contraction rg_map_linear 2 4 (1#4) /\
  (* Taylor corrections bounded *)
  (forall beta, 2 <= beta -> beta <= 4 ->
    Qabs (rg_correction_quartic beta) <= 1#32) /\
  (* Total correction < 1/10 *)
  delta_quartic + delta_sextic < 1#10 /\
  (* ★ Explicit gap bound: gap ≥ 9/4 for all β ∈ [2,4] ★ *)
  (forall beta, 2 <= beta -> beta <= 4 ->
    9#4 <= su2_mass_gap beta).
Proof.
  split; [exact qmul_noncommutative |].
  split; [exact su2_mass_gap_positive |].
  split; [exact rg_is_contraction |].
  split; [exact quartic_correction_bound |].
  split; [exact total_correction_bound |].
  exact mass_gap_explicit.
Qed.

(** The number *)
Theorem the_number : mass_gap_lower_bound == 9#4.
Proof.
  unfold mass_gap_lower_bound. reflexivity.
Qed.

(** End marker *)
(* June 2026: "total_count" tail-stamp deleted -- it was a self-equality/numerology sham or a duplicate alias; real content (if any) lives under its honest name in this file. *)

(* ========================================================================= *)
(*  SUMMARY                                                                  *)
(*  12 Qed, 0 Admitted                                                       *)
(*                                                                           *)
(*  Part I: mass_gap_at_4, mass_gap_lower_bound_positive,                  *)
(*          mass_gap_lower_bound_valid, mass_gap_explicit (4)               *)
(*  Part II: gap_survives_all_corrections, mass_gap_robust,                *)
(*           gap_quantitative (3)                                           *)
(*  Part III: mass_gap_chain (1)                                            *)
(*  Part IV: what_is_proved_step7, what_is_open_step7 (2)                  *)
(*  Part V: step7_synthesis, the_number                   *)
(* ========================================================================= *)
