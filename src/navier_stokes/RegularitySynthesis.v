(* ========================================================================= *)
(*        REGULARITY SYNTHESIS — What the Per-Mode Analysis Achieves        *)
(*                                                                          *)
(*  THE PLAN (steps 1, 3-6 are not proved here):                             *)
(*  1. Forcing on mode k ≤ 2C_B·k·E₀ (taken as a formula)                    *)
(*  2. Damping of mode k = νk² (from viscosity)                              *)
(*  3. Balance: |a_k| ≤ 2C_B·E₀/(νk); then every k²|a_k|² may be equal       *)
(*  4. Bootstrap: |a_k| ≤ C·ln(k)/k² (second iteration)                      *)
(*  5. Only with step 4: Σk²|a_k|² ≤ C·Σln²(k)/k² < ∞                        *)
(*  6. Regularity would then follow from bounded enstrophy                   *)
(*                                                                           *)
(*  PROVED: signs and monotonicity of the numbers named in these steps       *)
(*                                                                          *)
(*  Elements: per-mode numbers, balance point, damping rates                 *)
(*  Roles:    sufficient reason as method, process as physics              *)
(*  Rules:    positivity and monotonicity in k and K; regularity: a horizon  *)
(*  STATUS: 19 Qed, 0 Admitted, 0 Axioms                                     *)
(*  Author: Horsocrates | Date: March 2026                                 *)
(* ========================================================================= *)

From Stdlib Require Import QArith QArith.Qabs Lia ZArith.
From Stdlib Require Import Lqa.
From ToS Require Import navier_stokes.GridFunction.
From ToS Require Import navier_stokes.GalerkinSystem.
From ToS Require Import navier_stokes.EnergyEstimate.
From ToS Require Import navier_stokes.Vorticity.
From ToS Require Import navier_stokes.BKMCriterion.
From ToS Require Import navier_stokes.EnstrophyProduction.
From ToS Require Import navier_stokes.GronwallAnalysis.
From ToS Require Import navier_stokes.ProcessNS.
From ToS Require Import navier_stokes.ProcessVorticity.
From ToS Require Import navier_stokes.TriadicInteraction.
From ToS Require Import navier_stokes.PerModeBound.
From ToS Require Import navier_stokes.EnstrophyConvergence.
From ToS Require Import navier_stokes.ConcentrationBound.
Open Scope Q_scope.

Section WithNSCoupling.
Context `{nsc : NSCoupling}.

(* ================================================================== *)
(*  Part I: The Complete Per-Mode Chain  (~10 lemmas)                 *)
(* ================================================================== *)

(** Step 1: Energy lies between 0 and its initial value (premise: well-formed process) *)
Theorem chain_step1_energy : forall p nu,
  process_wellformed p nu ->
  forall K n, 0 <= process_energy p K n /\
              process_energy p K n <= process_initial_energy p K.
Proof.
  intros. apply wellformed_energy_bounded with (nu := nu). exact H.
Qed.

(** Step 2: Per-mode amplitude positive and decreasing *)
Theorem chain_step2_per_mode : forall nu E0,
  0 < nu -> 0 < E0 ->
  (forall k, (1 <= k)%nat -> 0 < per_mode_amplitude nu E0 k) /\
  (forall k1 k2, (1 <= k1)%nat -> (k1 <= k2)%nat ->
    per_mode_amplitude nu E0 k2 <= per_mode_amplitude nu E0 k1).
Proof.
  intros. split.
  - intros. apply per_mode_positive; assumption.
  - intros. apply per_mode_decreasing; assumption.
Qed.

(** Step 3: The number 2*C_B*k*E0 is nonnegative; that it bounds the forcing is not proved *)
Theorem chain_step3_forcing : forall k E0,
  0 <= E0 -> 0 <= uniform_forcing_bound k E0.
Proof.
  intros. apply uniform_forcing_nonneg. exact H.
Qed.

(** Step 4: The self-consistent amplitude is positive *)
Theorem chain_step4_self_consistent : forall nu,
  0 < nu -> 0 < self_consistent_amplitude nu.
Proof.
  intros. apply self_consistent_positive. exact H.
Qed.

(** Step 5: Iterated amplitude well-defined *)
Theorem chain_step5_iterated : forall nu A k,
  0 < nu -> 0 <= A ->
  0 <= iterated_amplitude nu A k.
Proof.
  intros. apply iterated_amplitude_nonneg; assumption.
Qed.

(** Step 6: Enstrophy contributions nonneg *)
Theorem chain_step6_enstrophy : forall k nu E0,
  0 <= enstrophy_contribution nu E0 k.
Proof.
  intros. apply enstrophy_contribution_nonneg.
Qed.

(** Step 7: Partial sums do not decrease; equal terms for k >= 1 make them grow with K *)
Theorem chain_step7_monotone : forall nu E0 K,
  partial_enstrophy nu E0 K <= partial_enstrophy nu E0 (S K).
Proof.
  intros. apply partial_enstrophy_monotone.
Qed.

(** ★ The proved facts of the per-mode plan ★ *)
Theorem per_mode_chain : forall nu E0,
  0 < nu -> 0 < E0 ->
  (* Step 2: Amplitudes positive *)
  (forall k, (1 <= k)%nat -> 0 < per_mode_amplitude nu E0 k) /\
  (* Step 4: Self-consistent exists *)
  0 < self_consistent_amplitude nu /\
  (* Step 6: Enstrophy nonneg *)
  (forall k, 0 <= enstrophy_contribution nu E0 k) /\
  (* Step 7: Monotone *)
  (forall K, partial_enstrophy nu E0 K <= partial_enstrophy nu E0 (S K)).
Proof.
  intros. split.
  - intros. apply per_mode_positive; assumption.
  - split.
    + apply self_consistent_positive. exact H.
    + split.
      * intros. apply enstrophy_contribution_nonneg.
      * intros. apply partial_enstrophy_monotone.
Qed.

(* ================================================================== *)
(*  Part II: The Remaining Gap  (4 lemmas)                            *)
(* ================================================================== *)

(** Motivation, not proved here: with a constant forcing F_k the balance attracts *)
(** da_k/dt = −νk²a_k + F_k *)
(** |a_k| > F_k/(νk²): damping > forcing; here F_k depends on the other modes *)

Definition balance_point (nu : Q) (k : nat) (F_max : Q) : Q :=
  F_max / (nu * inject_Z (Z.of_nat (k * k))).

Lemma balance_point_nonneg : forall nu k F_max,
  0 < nu -> (1 <= k)%nat -> 0 <= F_max ->
  0 <= balance_point nu k F_max.
Proof.
  intros nu k F_max Hnu Hk HF.
  unfold balance_point, Qdiv.
  apply Qmult_le_0_compat; [exact HF |].
  apply Qlt_le_weak. apply Qinv_lt_0_compat.
  apply Qmult_lt_0_compat; [exact Hnu |].
  unfold Qlt, inject_Z. simpl. nia.
Qed.

(** Damping rate nu*k^2 is positive *)
Lemma damping_quadratic : forall nu k,
  0 < nu -> (1 <= k)%nat ->
  0 < damping_rate nu k.
Proof.
  intros. unfold damping_rate.
  apply Qmult_lt_0_compat; [exact H |].
  unfold Qlt, inject_Z. simpl. nia.
Qed.

(** The same positivity again; the forcing does not occur in the statement *)
Lemma high_mode_damped : forall nu k E0,
  0 < nu -> 0 < E0 -> (1 <= k)%nat ->
  0 < damping_rate nu k.
Proof.
  intros. apply damping_quadratic; assumption.
Qed.

(** Cascade damping: each successive mode gets damped more *)
Lemma cascade_damping : forall nu k1 k2,
  0 < nu -> (1 <= k1)%nat -> (k1 <= k2)%nat ->
  damping_rate nu k1 <= damping_rate nu k2.
Proof.
  intros nu k1 k2 Hnu Hk1 Hk1k2.
  unfold damping_rate.
  apply Qmult_le_compat_nonneg.
  - split; [lra | lra].
  - split; [unfold Qle, inject_Z; simpl; nia |
            unfold Qle, inject_Z; simpl; nia].
Qed.

(* ================================================================== *)
(*  Part III: The Per-Mode Resolution  (4 lemmas)                     *)
(* ================================================================== *)

(** ★ THE PLAN AND WHAT IS PROVED OF IT: ★ *)
(**   1. Forcing per mode k: ≤ 2C_B·k·E₀ (plan; the number is ≥ 0) *)
(**   2. Damping per mode k: νk² (proved: positive, nondecreasing in k) *)
(**   3. Balance: |a_k| ≤ 2C_B·E₀/(νk) (plan; the number is positive) *)
(**   4. Bootstrap: |a_k| ≤ C·ln(k)/k² (plan; the number is ≥ 0) *)
(**   5. Balance as an attractor of mode dynamics (plan) *)
(**   6. Cascade: the damping rate does not decrease with k (proved) *)
(**   CONCLUSION: regularity does not follow from the proved part. *)

(** Norm hierarchy still holds *)
Theorem norm_hierarchy_preserved : forall K a,
  modal_energy K a <= modal_enstrophy K a /\
  modal_enstrophy K a <= palinstrophy K a.
Proof.
  intros. exact (norm_hierarchy K a).
Qed.

(** 2D enstrophy dissipation *)
Theorem enstrophy_2d_dissipation : forall nu K a,
  0 < nu -> enstrophy_production_rate nu 0 K a <= 0.
Proof.
  intros. apply enstrophy_dissipation_2d. exact H.
Qed.

(** BKM sum at each level: nonnegative *)
Theorem bkm_at_level : forall p K T,
  0 <= process_bkm_sum p K T.
Proof.
  intros. apply process_bkm_nonneg.
Qed.

(** Discrete Gronwall still applies *)
Theorem gronwall_applies : forall y g n,
  0 < g -> y 0%nat <= 1 -> (forall k, y (S k) <= g * y k) ->
  y n <= iterated_growth g n.
Proof.
  intros. apply discrete_gronwall; assumption.
Qed.

(* ================================================================== *)
(*  Part IV: Comparison and Final Assessment  (3 lemmas)              *)
(* ================================================================== *)

(** ★ Per-mode vs standard approach (motivation) ★ *)
(**   STANDARD (Phase 2-3):       PER-MODE (Phase 4):                *)
(**   dΩ/dt ≤ CΩ² (assumed)      da_k/dt = −νk²a_k + F_k           *)
(**   α=2 → potential blowup      |a_k| ≤ C/(νk): the bound of Σk²|a_k|² grows with K *)
(**   Young inequality barrier     needs a bound of the triads        *)
(**   Uniform bound: not proved    Uniform bound: not proved          *)

Theorem per_mode_advantage :
  (* Three facts about the per-mode numbers: *)
  (* 1. Damping does not decrease with k *)
  (forall nu k1 k2, 0 < nu -> (1 <= k1)%nat -> (k1 <= k2)%nat ->
    damping_rate nu k1 <= damping_rate nu k2) /\
  (* 2. Per-mode amplitude does not grow with k *)
  (forall nu E0 k1 k2, 0 < nu -> 0 < E0 -> (1 <= k1)%nat -> (k1 <= k2)%nat ->
    per_mode_amplitude nu E0 k2 <= per_mode_amplitude nu E0 k1) /\
  (* 3. Enstrophy contributions are nonneg *)
  (forall k nu E0, 0 <= enstrophy_contribution nu E0 k).
Proof.
  split; [exact cascade_damping |].
  split.
  - intros. apply per_mode_decreasing; assumption.
  - exact enstrophy_contribution_nonneg.
Qed.

(** ★ FIVE FACTS COLLECTED ★ *)
Theorem ns_final_assessment :
  (* Facts of Phases 1-3: *)
  (* - Energy at most enstrophy *)
  (forall K a, modal_energy K a <= modal_enstrophy K a) /\
  (* - Norm hierarchy *)
  (forall K a, modal_enstrophy K a <= palinstrophy K a) /\
  (* - 2D enstrophy dissipation *)
  (forall nu K a, 0 < nu -> enstrophy_production_rate nu 0 K a <= 0) /\
  (* Per-mode results (Phase 4): *)
  (* - Per-mode amplitude positive *)
  (forall nu E0 k, 0 < nu -> 0 < E0 -> (1 <= k)%nat ->
    0 < per_mode_amplitude nu E0 k) /\
  (* - Self-consistent amplitude positive *)
  (forall nu, 0 < nu -> 0 < self_consistent_amplitude nu).
Proof.
  split.
  - intros K a. exact (proj1 (norm_hierarchy K a)).
  - split.
    + intros K a. exact (proj2 (norm_hierarchy K a)).
    + split.
      * exact enstrophy_dissipation_2d.
      * split.
        -- intros. apply per_mode_positive; assumption.
        -- exact self_consistent_positive.
Qed.

(** ★★★ THE OUTLINE OF THE NS LINE (a plan, not a proof) ★★★ *)
(**
  A = exists
    → L1-L5, P1-P4
      → P4: infinity as process
        → Galerkin as process
          → viscosity → dE/dt = −2νΩ ≤ 0 (energy)
            → BKM: blowup ⟺ ∫‖ω‖_∞ = ∞ (classical, not proved here)
              → Standard: dΩ/dt ≤ CΩ² (an assumption, α=2)
                → Three attacks: no bound uniform in K
                  → L4 (Sufficient Reason) →
                    Per-mode plan:
                    forcing/mode ≤ 2C_B·k·E₀ (a formula)
                    damping/mode = νk²
                    balance: |a_k| ≤ 2C_B·E₀/(νk) (not proved)
                    → enstrophy converges only with a faster decay
                    → regularity: a horizon

  The per-mode plan leaves this question open:
  "Does the damping/forcing balance survive the transient?"

  It is a question about single modes, and it is not answered here.
  The balance attracts for a constant forcing; here the forcing depends on a.

  Counts of theorems: docs/database.
  Regularity in 3D is not proved.
*)

Theorem ns_phase4_complete :
  (* Phase 1: Energy nonnegative *)
  (forall p nu, process_wellformed p nu ->
    forall K n, 0 <= process_energy p K n) /\
  (* Phase 2: BKM sum nonnegative *)
  (forall p K T, 0 <= process_bkm_sum p K T) /\
  (* Phase 2: Gronwall *)
  (forall y g n, 0 < g -> y 0%nat <= 1 ->
    (forall k, y (S k) <= g * y k) -> y n <= iterated_growth g n) /\
  (* Phase 4: Per-mode positive *)
  (forall nu E0 k, 0 < nu -> 0 < E0 -> (1 <= k)%nat ->
    0 < per_mode_amplitude nu E0 k) /\
  (* Phase 4: Cascade damped *)
  (forall nu k1 k2, 0 < nu -> (1 <= k1)%nat -> (k1 <= k2)%nat ->
    damping_rate nu k1 <= damping_rate nu k2) /\
  (* Phase 4: Partial enstrophy monotone *)
  (forall nu E0 K,
    partial_enstrophy nu E0 K <= partial_enstrophy nu E0 (S K)).
Proof.
  split.
  - intros p nu Hwf K n. destruct (wellformed_energy_bounded p nu K n Hwf). exact H.
  - split; [exact process_bkm_nonneg |].
    split; [exact discrete_gronwall |].
    split.
    + intros. apply per_mode_positive; assumption.
    + split; [exact cascade_damping |].
      exact partial_enstrophy_monotone.
Qed.

(* ========================================================================= *)
(*  SUMMARY                                                                    *)
(*  19 Qed, 0 Admitted, 0 Axioms                                             *)
(* ========================================================================= *)

End WithNSCoupling.
