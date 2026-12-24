(* ========================================================================= *)
(*        TRANSIENT CLOSURE — Links of the Chain from Region to Regularity   *)
(*                                                                           *)
(*  Proved here:                                                             *)
(*    1. smooth_initial data with C₀ ≤ ν/C_B lie in R (SmoothInitialData.v)  *)
(*    2. On the boundary of R forcing ≤ damping (InvariantRegion.v)          *)
(*    3. The numbers of the bootstrap are positive                           *)
(*  Not proved here: that a(t) stays in R, that enstrophy is bounded,        *)
(*  that the solution is smooth for all time (a horizon in 3D).              *)
(*                                                                          *)
(*  Elements: regularity chain, enstrophy bound, Sobolev hierarchy         *)
(*  Roles:    invariance as regulator, bootstrap as amplifier              *)
(*  Rules:    data ∈ R, forcing ≤ damping on the boundary, positive numbers  *)
(*  STATUS: 7 Qed, 0 Admitted                                                *)
(*  24.12.2026 (audit, author's answer 652-A): 12 statements were removed.   *)
(*  Each repeated a premise, stated the sign of a number, unfolded a         *)
(*  definition or repeated another statement; the classical facts the        *)
(*  names pointed to are not proved in this file.                            *)
(*  AXIOMS: none. PREMISES (record NSCoupling, since 13.11.2026): C_B_positive, the coupling bound    *)
(*  Author: Horsocrates | Date: March 2026                                 *)
(* ========================================================================= *)

From Stdlib Require Import QArith QArith.Qabs Lia ZArith.
From Stdlib Require Import Lqa.
From ToS Require Import analysis.GridFunction.
From ToS Require Import navier_stokes.GalerkinSystem.
From ToS Require Import navier_stokes.EnergyEstimate.
From ToS Require Import navier_stokes.TriadicInteraction.
From ToS Require Import navier_stokes.PerModeBound.
From ToS Require Import navier_stokes.EnstrophyConvergence.
From ToS Require Import navier_stokes.InvariantRegion.
From ToS Require Import navier_stokes.SmoothInitialData.
Open Scope Q_scope.

Section WithNSCoupling.
Context `{nsc : NSCoupling}.

(* ================================================================== *)
(*  Part I: The Main Chain  (4 lemmas)                                *)
(* ================================================================== *)

(* Step 1: Smooth initial data with C₀ ≤ A = ν/C_B → a(0) ∈ R *)
Theorem step1_smooth_enters_region : forall nu K (a0 : modal_state) C0,
  0 < nu ->
  smooth_initial K a0 C0 ->
  C0 <= A_inv nu ->
  in_region nu K a0.
Proof.
  intros. eapply smooth_in_region; eassumption.
Qed.

(* Step 3: a ∈ R means |a_k| ≤ A/k for 1 ≤ k ≤ K (the definition of R) *)
Theorem step3_per_mode_bound : forall nu K (a : modal_state) k,
  in_region nu K a ->
  (1 <= k)%nat -> (k <= K)%nat ->
  Qabs (a k) <= A_inv nu / inject_Z (Z.of_nat k).
Proof.
  intros nu K a k Hin Hk1 HkK.
  apply Hin; assumption.
Qed.

(* Step 4: the amplitude ν/(4·C_B) is positive; the bound C·H_k/k² is not proved here *)
Theorem step4_bootstrap : forall nu,
  0 < nu ->
  0 < self_consistent_amplitude nu.
Proof.
  intros nu Hnu. unfold self_consistent_amplitude.
  unfold Qdiv.
  apply Qmult_lt_0_compat; [exact Hnu |].
  apply Qinv_lt_0_compat.
  assert (HCB := C_B_positive). lra.
Qed.

(* The proved links of the chain, collected *)
Theorem regularity_chain : forall nu K (a0 : modal_state) C0,
  0 < nu -> (1 <= K)%nat ->
  smooth_initial K a0 C0 ->
  C0 <= A_inv nu ->
  (* a(0) ∈ R *)
  in_region nu K a0 /\
  (* boundary flow inward *)
  (forall k, (1 <= k)%nat -> (k <= K)%nat ->
    forcing_in_region nu k <= boundary_damping nu k) /\
  (* self-consistent amplitude exists *)
  0 < self_consistent_amplitude nu.
Proof.
  intros nu K a0 C0 Hnu HK Hsmooth HC0A.
  repeat split.
  - eapply smooth_in_region; eassumption.
  - intros. apply boundary_flow_all_modes; assumption.
  - apply step4_bootstrap. exact Hnu.
Qed.

(* ================================================================== *)
(*  Part II: Enstrophy Bound from Invariance  (1 lemma)               *)
(* ================================================================== *)

(* In R: |a_k| ≤ A/k = ν/(C_B·k), so (1/2)Σk²a_k² ≤ Kν²/(2C_B²) for modes 1..K (by hand) *)
(* 10·(ν/C_B)⁴ below is not this bound: ν/C_B = a_1 = 1/10 gives enstrophy 1/50 > 1/1000 *)

Definition enstrophy_bound_in_region (nu : Q) : Q :=
  nu * nu * nu * nu / (C_B * C_B * C_B * C_B) * 10.

Lemma enstrophy_bound_positive : forall nu,
  0 < nu -> 0 < enstrophy_bound_in_region nu.
Proof.
  intros nu Hnu.
  unfold enstrophy_bound_in_region.
  assert (HCB := C_B_positive).
  assert (Hnu4: 0 < nu * nu * nu * nu).
  { apply Qmult_lt_0_compat; [| exact Hnu].
    apply Qmult_lt_0_compat; [| exact Hnu].
    apply Qmult_lt_0_compat; exact Hnu. }
  assert (HCB4: 0 < C_B * C_B * C_B * C_B).
  { apply Qmult_lt_0_compat; [| exact HCB].
    apply Qmult_lt_0_compat; [| exact HCB].
    apply Qmult_lt_0_compat; exact HCB. }
  unfold Qdiv.
  apply Qmult_lt_0_compat.
  - apply Qmult_lt_0_compat; [exact Hnu4 |].
    apply Qinv_lt_0_compat. exact HCB4.
  - lra.
Qed.

(* ================================================================== *)
(*  Part IV: Uniformity in K (Galerkin Convergence)  (2 lemmas)       *)
(* ================================================================== *)

(* Partial enstrophy sums do not decrease with K *)
Theorem partial_enstrophy_monotone : forall nu E0 K,
  partial_enstrophy nu E0 K <= partial_enstrophy nu E0 (S K).
Proof.
  intros. unfold partial_enstrophy. simpl.
  assert (Hec: 0 <= enstrophy_contribution nu E0 K).
  { unfold enstrophy_contribution, per_mode_sq, per_mode_amplitude.
    apply Qmult_le_0_compat.
    - unfold Qle, inject_Z. simpl. lia.
    - apply Qsq_nonneg. }
  lra.
Qed.

(* ★ TRANSIENT CLOSURE MAIN THEOREM ★ *)
Theorem transient_closure_main :
  (* 1. smooth_initial data with C₀ ≤ A lie in R *)
  (forall nu K a0 C0, 0 < nu -> (1 <= K)%nat ->
    smooth_initial K a0 C0 -> C0 <= A_inv nu ->
    in_region nu K a0) /\
  (* 2. Enstrophy bound is positive *)
  (forall nu, 0 < nu -> 0 < enstrophy_bound_in_region nu) /\
  (* 3. Bootstrap produces self-consistent amplitude *)
  (forall nu, 0 < nu -> 0 < self_consistent_amplitude nu) /\
  (* 4. Partial enstrophy is monotone *)
  (forall nu E0 K, partial_enstrophy nu E0 K <= partial_enstrophy nu E0 (S K)) /\
  (* 5. Key inequality: 2H_n ≤ n+1 *)
  (forall n, (1 <= n)%nat -> 2 * harmonic_sum n <= inject_Z (Z.of_nat n) + 1).
Proof.
  repeat split.
  - intros. eapply smooth_in_region; eassumption.
  - apply enstrophy_bound_positive.
  - apply step4_bootstrap.
  - apply partial_enstrophy_monotone.
  - apply harmonic_linear_bound.
Qed.

End WithNSCoupling.
