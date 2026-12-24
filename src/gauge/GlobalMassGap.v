(* ========================================================================= *)
(*        GLOBAL MASS GAP — Complete Steps 1-9 Synthesis                    *)
(*                                                                          *)
(*  Collects facts about the map f and the polynomial su2_mass_gap:          *)
(*    Step 8: f(β)=4β/(1+β) is contraction on [3/2,B], c=16/25, fp=3         *)
(*    Step 9: All orbits are Cauchy for β>0, values below 8 from step 1      *)
(*    Steps 1-7: Linear map, two typed-in corrections, gap ≥ 9/4 on [2,4]    *)
(*    The mass gap of the theory itself: horizon                             *)
(*  STATUS: 17 Qed, 0 Admitted                                               *)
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
From ToS Require Import algebra.SU2Group.
From ToS Require Import gauge.SU2Synthesis.
From ToS Require Import gauge.HigherOrderRG.
From ToS Require Import gauge.PerturbationRG.
From ToS Require Import gauge.MassGapBound.
From ToS Require Import gauge.NonlinearRG.
From ToS Require Import gauge.ExtendedInterval.

(* ========================================================================= *)
(*  PART I: Step 8 reexports                                                 *)
(* ========================================================================= *)

(** Step 8: f(β)=4β/(1+β) is a contraction *)
Theorem step8_contraction : forall B,
  4 <= B -> is_contraction rg_map_quadratic (3#2) B (16#25).
Proof. exact rg_quad_is_contraction. Qed.

(** Step 8: Unique fixed point is 3 *)
Theorem step8_unique_fp : forall p,
  (3#2) <= p -> p <= 4 -> rg_map_quadratic p == p -> p == 3.
Proof. exact rg_quad_unique_fp. Qed.

(** Step 8: f(3) = 3 *)
Theorem step8_fp_eq_3 : rg_map_quadratic 3 == 3.
Proof. exact rg_quadratic_at_3. Qed.

(** Step 8: Linear and quadratic agree at fp but differ elsewhere *)
Theorem step8_linear_vs_quad :
  rg_map_linear 3 == 3 /\
  rg_map_quadratic 3 == 3 /\
  ~ (forall beta, rg_map_linear beta == rg_map_quadratic beta).
Proof.
  split; [exact rg_linear_fixed_point |].
  split; [exact rg_quadratic_at_3 |].
  exact rg_linear_neq_quadratic.
Qed.

(* ========================================================================= *)
(*  PART II: Step 9 reexports                                                *)
(* ========================================================================= *)

(** Step 9: All orbits are Cauchy *)
Theorem step9_all_converge : forall beta,
  0 < beta -> is_cauchy (iterate rg_map_quadratic beta).
Proof. exact orbit_cauchy_all. Qed.

(** Step 9: From step 1 on the orbit stays below 8 *)
Theorem step9_deconfinement : forall beta n,
  0 < beta -> (1 <= n)%nat ->
  iterate rg_map_quadratic beta n < 8.
Proof. exact confinement_via_rg. Qed.

(** Step 9: Gap positive along orbits *)
Theorem step9_gap_orbits : forall beta n,
  0 < beta -> (1 <= n)%nat ->
  0 < su2_mass_gap (iterate rg_map_quadratic beta n).
Proof. exact orbit_gap_positive. Qed.

(** Step 9: Gap at fixed point β*=3 *)
Theorem step9_gap_at_3 :
  0 < su2_mass_gap 3.
Proof. exact su2_gap_at_beta_3. Qed.

(* ========================================================================= *)
(*  PART III: Quantitative gap                                               *)
(* ========================================================================= *)

(** Gap at fp: ≥ 9/4 (the value is 845/256) *)
Theorem gap_at_fp_quantitative : 9#4 <= su2_mass_gap 3.
Proof.
  apply mass_gap_explicit; lra.
Qed.

(** The quartic correction is ≤ 1/32 on [2,4]; two typed-in numbers add to 25/768 *)
Theorem corrections_still_bounded :
  (forall beta, 2 <= beta -> beta <= 4 ->
    Qabs (rg_correction_quartic beta) <= 1#32) /\
  delta_quartic + delta_sextic < 1#10.
Proof.
  split; [exact quartic_correction_bound | exact total_correction_bound].
Qed.

(* ========================================================================= *)
(*  PART IV: The main theorem                                                *)
(* ========================================================================= *)

(** Main summary: six facts about f and the polynomial su2_mass_gap *)
Theorem global_mass_gap :
  (* 1. Nonlinear RG contraction with c=16/25 *)
  is_contraction rg_map_quadratic (3#2) 4 (16#25) /\
  (* 2. Unique fixed point β*=3 *)
  (forall p, (3#2) <= p -> p <= 4 -> rg_map_quadratic p == p -> p == 3) /\
  (* 3. All orbits are Cauchy for β > 0 *)
  (forall beta, 0 < beta ->
    is_cauchy (iterate rg_map_quadratic beta)) /\
  (* 4. Gap positive at every iterate from n≥1 *)
  (forall beta n, 0 < beta -> (1 <= n)%nat ->
    0 < su2_mass_gap (iterate rg_map_quadratic beta n)) /\
  (* 5. Orbits stay below 8 *)
  (forall beta n, 0 < beta -> (1 <= n)%nat ->
    iterate rg_map_quadratic beta n < 8) /\
  (* 6. Taylor corrections bounded *)
  delta_quartic + delta_sextic < 1#10.
Proof.
  split; [exact rg_quad_contraction_4 |].
  split; [exact rg_quad_unique_fp |].
  split; [exact orbit_cauchy_all |].
  split; [exact orbit_gap_positive |].
  split; [exact confinement_via_rg |].
  exact total_correction_bound.
Qed.

(** ★ THE COMPLETE CHAIN: Steps 1-9 ★ *)
Theorem the_complete_chain :
  (* A. Quaternion multiplication is not commutative *)
  (exists p q, ~ qeq (qmul p q) (qmul q p)) /\
  (* B. Mass gap positive for 0 < β < 8 *)
  (forall beta, 0 < beta -> beta < 8 -> 0 < su2_mass_gap beta) /\
  (* C. Linear RG contraction (Step 7) *)
  is_contraction rg_map_linear 2 4 (1#4) /\
  (* D. Nonlinear RG contraction (Step 8) *)
  is_contraction rg_map_quadratic (3#2) 4 (16#25) /\
  (* E. All orbits converge (Step 9) *)
  (forall beta, 0 < beta ->
    is_cauchy (iterate rg_map_quadratic beta)) /\
  (* F. Explicit gap bound: gap ≥ 9/4 for β ∈ [2,4] *)
  (forall beta, 2 <= beta -> beta <= 4 ->
    9#4 <= su2_mass_gap beta).
Proof.
  split; [exact qmul_noncommutative |].
  split; [exact su2_mass_gap_positive |].
  split; [exact rg_is_contraction |].
  split; [exact rg_quad_contraction_4 |].
  split; [exact orbit_cauchy_all |].
  exact mass_gap_explicit.
Qed.

(** What Steps 8-9 prove *)
Theorem what_is_proved_steps_8_9 :
  (* Nonlinear contraction *)
  is_contraction rg_map_quadratic (3#2) 4 (16#25) /\
  (* Unique fp *)
  (forall p, (3#2) <= p -> p <= 4 -> rg_map_quadratic p == p -> p == 3) /\
  (* All orbits converge *)
  (forall beta, 0 < beta ->
    is_cauchy (iterate rg_map_quadratic beta)) /\
  (* Gap at fp *)
  0 < su2_mass_gap 3.
Proof.
  split; [exact rg_quad_contraction_4 |].
  split; [exact rg_quad_unique_fp |].
  split; [exact orbit_cauchy_all |].
  exact su2_gap_at_beta_3.
Qed.

(* ========================================================================= *)
(*  PART V: Distance to Millennium                                           *)
(* ========================================================================= *)

(** The two model maps differ *)
Theorem what_is_open_steps_8_9 :
  (* The full nonperturbative RG map is not in the file: horizon *)
  ~ (forall beta, rg_map_linear beta == rg_map_quadratic beta).
Proof.
  exact rg_linear_neq_quadratic.
Qed.

(** Model limitations *)
Theorem model_limitations :
  (* f(β) < 4 for all β > 0: no asymptotic freedom *)
  (forall beta, 0 < beta -> rg_map_quadratic beta < 4) /\
  (* f(β) < 8: follows from the first item *)
  (forall beta, 0 < beta -> rg_map_quadratic beta < 8).
Proof.
  split.
  - exact rg_quad_lt_4.
  - intros beta Hpos. assert (H := rg_quad_lt_4 beta Hpos). lra.
Qed.

(** ★ Complete Steps 8-9 synthesis ★ *)
Theorem steps_8_9_synthesis :
  (* Step 8 *)
  is_contraction rg_map_quadratic (3#2) 4 (16#25) /\
  rg_map_quadratic 3 == 3 /\
  (* Step 9 *)
  (forall beta, 0 < beta ->
    is_cauchy (iterate rg_map_quadratic beta)) /\
  (forall beta n, 0 < beta -> (1 <= n)%nat ->
    0 < su2_mass_gap (iterate rg_map_quadratic beta n)) /\
  (* Steps 1-7 *)
  (forall beta, 2 <= beta -> beta <= 4 ->
    9#4 <= su2_mass_gap beta).
Proof.
  split; [exact rg_quad_contraction_4 |].
  split; [exact rg_quadratic_at_3 |].
  split; [exact orbit_cauchy_all |].
  split; [exact orbit_gap_positive |].
  exact mass_gap_explicit.
Qed.

(** Global summary *)
Theorem global_summary :
  (* Total steps completed: 1-9 *)
  (* Key numbers: gap ≥ 9/4, contraction c=16/25, fp=3 *)
  9#4 <= su2_mass_gap 3 /\
  is_contraction rg_map_quadratic (3#2) 4 (16#25) /\
  rg_map_quadratic 3 == 3.
Proof.
  split; [apply mass_gap_explicit; lra |].
  split; [exact rg_quad_contraction_4 |].
  exact rg_quadratic_at_3.
Qed.

(** End marker *)
(* June 2026: "total_count" tail-stamp deleted -- it was a self-equality/numerology sham or a duplicate alias; real content (if any) lives under its honest name in this file. *)

(* ========================================================================= *)
(*  SUMMARY                                                                  *)
(*  17 Qed, 0 Admitted                                                       *)
(*                                                                           *)
(*  Part I: step8_contraction, step8_unique_fp, step8_fp_eq_3,             *)
(*          step8_linear_vs_quad (4)                                        *)
(*  Part II: step9_all_converge, step9_deconfinement,                       *)
(*           step9_gap_orbits, step9_gap_at_3 (4)                          *)
(*  Part III: gap_at_fp_quantitative, corrections_still_bounded (2)        *)
(*  Part IV: global_mass_gap, the_complete_chain,                           *)
(*           what_is_proved_steps_8_9 (3)                                  *)
(*  Part V: what_is_open_steps_8_9, model_limitations,                      *)
(*          steps_8_9_synthesis, global_summary           *)
(* ========================================================================= *)
