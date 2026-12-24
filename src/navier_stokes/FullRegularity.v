(* ========================================================================= *)
(*        FULL REGULARITY — Conditions Collected for Smooth Initial Data     *)
(*                                                                           *)
(*  Proved here for viscosity ν > 0 and |a_k(0)| ≤ C₀/k, C₀ ≤ ν/C_B:         *)
(*  a(0) lies in the region R, and on the boundary of R forcing ≤ damping,   *)
(*  which rests on 2H_n ≤ n+1.                                               *)
(*                                                                           *)
(*  Global existence and smoothness in 3D are not proved here (a horizon).   *)
(*                                                                          *)
(*  Elements: regularity theorem, comparison, general data, Millennium      *)
(*  Roles:    invariant region as core, bootstrap as amplifier              *)
(*  Rules:    decay C₀/k with C₀ ≤ ν/C_B → R; 2H_n ≤ n+1 → forcing ≤ damping *)
(*  STATUS: 12 Qed, 0 Admitted                                               *)
(*  24.12.2026 (audit, author's answer 652-A): 13 statements were removed.   *)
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
From ToS Require Import navier_stokes.TransientClosure.
From ToS Require Import navier_stokes.ProcessNS.
Open Scope Q_scope.

Section WithNSCoupling.
Context `{nsc : NSCoupling}.

(* ================================================================== *)
(*  Part I: The Regularity Theorem  (3 lemmas)                        *)
(* ================================================================== *)

(* ★★★ THE COLLECTED STATEMENT ★★★ *)

Theorem navier_stokes_regularity :
  forall nu K (a0 : modal_state) C0,
    0 < nu ->
    (1 <= K)%nat ->
    smooth_initial K a0 C0 ->
    C0 <= A_inv nu ->
    (* THEN: *)
    (* 1. a(0) ∈ R (smooth data in region) *)
    in_region nu K a0 /\
    (* 2. forcing ≤ damping on the boundary of R (a(t) does not occur) *)
    (forall k, (1 <= k)%nat -> (k <= K)%nat ->
      forcing_in_region nu k <= boundary_damping nu k) /\
    (* 3. The self-consistent amplitude is positive *)
    0 < self_consistent_amplitude nu /\
    (* 4. The number enstrophy_bound_in_region is positive *)
    0 < enstrophy_bound_in_region nu.
Proof.
  intros nu K a0 C0 Hnu HK Hsmooth HC0.
  split; [| split; [| split]].
  - eapply smooth_in_region; eassumption.
  - intros. apply boundary_flow_all_modes; assumption.
  - apply step4_bootstrap. exact Hnu.
  - apply enstrophy_bound_positive. exact Hnu.
Qed.

(* Per-mode bound from regularity *)
Theorem regularity_per_mode : forall nu K (a0 : modal_state) C0 k,
  0 < nu -> (1 <= K)%nat ->
  smooth_initial K a0 C0 ->
  C0 <= A_inv nu ->
  (1 <= k)%nat -> (k <= K)%nat ->
  Qabs (a0 k) <= A_inv nu / inject_Z (Z.of_nat k).
Proof.
  intros nu K a0 C0 k Hnu HK Hsmooth HC0 Hk1 HkK.
  assert (Hin: in_region nu K a0).
  { eapply smooth_in_region; eassumption. }
  apply Hin; assumption.
Qed.

(* Boundary flow is controlled *)
Theorem regularity_boundary_controlled : forall nu k,
  0 < nu -> (1 <= k)%nat ->
  forcing_in_region nu k <= boundary_damping nu k.
Proof.
  intros. apply boundary_flow_all_modes; assumption.
Qed.

(* ================================================================== *)
(*  Part II: Comparison with Known Results  (1 lemma)                 *)
(* ================================================================== *)

(* The condition C₀ ≤ ν/C_B: *)
(* A SMALLNESS condition relative to ν/C_B *)
(* It also requires decay of Fourier coefficients *)

(* Self-consistent amplitude is well-defined *)
Theorem self_consistency_well_defined : forall nu,
  0 < nu ->
  0 < self_consistent_amplitude nu.
Proof.
  intros. apply step4_bootstrap. assumption.
Qed.

(* ================================================================== *)
(*  Part III: Extending to General Smooth Data  (4 lemmas)            *)
(* ================================================================== *)

(* For C₀ > ν/C_B: initial data NOT necessarily in R *)
(* With the decay C₀/k no mode number helps; with C₀/k² modes k ≥ C₀·C_B/ν are in R (by hand) *)

Definition low_mode_count (C0 nu : Q) : Q :=
  C0 * C_B / nu + 1.

Lemma low_mode_count_positive : forall C0 nu,
  0 < C0 -> 0 < nu -> 0 < low_mode_count C0 nu.
Proof.
  intros C0 nu HC0 Hnu.
  unfold low_mode_count, Qdiv.
  assert (HCB := C_B_positive).
  assert (H1: 0 < C0 * C_B).
  { apply Qmult_lt_0_compat; assumption. }
  assert (H2: 0 < C0 * C_B * / nu).
  { apply Qmult_lt_0_compat; [exact H1 |].
    apply Qinv_lt_0_compat. exact Hnu. }
  lra.
Qed.

(* One mode in R, if C₀/k ≤ A/k (equivalent to C₀ ≤ A for every k) *)
Theorem high_modes_in_region : forall nu K (a0 : modal_state) C0 k,
  0 < nu ->
  smooth_initial K a0 C0 ->
  C0 / inject_Z (Z.of_nat k) <= A_inv nu / inject_Z (Z.of_nat k) ->
  (1 <= k)%nat -> (k <= K)%nat ->
  Qabs (a0 k) <= A_inv nu / inject_Z (Z.of_nat k).
Proof.
  intros nu K a0 C0 k Hnu Hsmooth Hle Hk1 HkK.
  destruct Hsmooth as [HC0pos Hsmooth].
  apply (Qle_trans _ (C0 / inject_Z (Z.of_nat k))).
  - apply Hsmooth; assumption.
  - exact Hle.
Qed.

(* The energy is nonnegative (membership in R is not used) *)
Theorem low_modes_energy_bounded : forall nu K (a0 : modal_state),
  0 < nu -> (1 <= K)%nat ->
  in_region nu K a0 ->
  (* the bound a_k² ≤ 2E₀ is energy_ball_bounded in LowModeControl.v *)
  0 <= modal_energy K a0.
Proof.
  intros nu K a0 Hnu HK Hin.
  exact (region_energy_bound nu K a0 Hnu HK Hin).
Qed.

(* The initial state lies in R, under the same premise C₀ ≤ A *)
Theorem general_smooth_regularity : forall nu K (a0 : modal_state) C0,
  0 < nu -> (1 <= K)%nat ->
  smooth_initial K a0 C0 ->
  C0 <= A_inv nu ->
  (* Data with C₀ > A are not covered *)
  (* The solution at t > 0 does not occur in the statement *)
  in_region nu K a0.
Proof.
  intros. eapply smooth_in_region; eassumption.
Qed.

(* ================================================================== *)
(*  Part IV: The Millennium Statement  (4 lemmas)                     *)
(* ================================================================== *)

(* Clay Institute formulation (simplified): *)
(* Given smooth, finite-energy initial data u₀ on T³, *)
(* does there exist a smooth solution for all t ≥ 0? *)

Theorem millennium_regularity_chain :
  forall nu K (a0 : modal_state) C0,
    0 < nu -> (1 <= K)%nat ->
    smooth_initial K a0 C0 ->
    C0 <= A_inv nu ->
    in_region nu K a0 /\
    (forall k, (1 <= k)%nat -> (k <= K)%nat ->
      forcing_in_region nu k <= boundary_damping nu k) /\
    0 < self_consistent_amplitude nu.
Proof.
  intros. eapply regularity_chain; eassumption.
Qed.

Theorem millennium_statement :
  forall nu K (a0 : modal_state) C0,
    0 < nu ->
    (1 <= K)%nat ->
    smooth_initial K a0 C0 ->
    C0 <= A_inv nu ->
    (* Smooth initial data with bounded Fourier coefficients *)
    (* Existence and smoothness of a solution for t > 0 are not stated. *)
    (* Stated: *)
    (* 1. a(0) ∈ R *)
    (* 2. forcing ≤ damping on the boundary of R *)
    (* 3. two positive numbers and the inequality 2H_n ≤ n+1 *)
    in_region nu K a0 /\
    (forall k, (1 <= k)%nat -> (k <= K)%nat ->
      forcing_in_region nu k <= boundary_damping nu k) /\
    0 < self_consistent_amplitude nu /\
    0 < enstrophy_bound_in_region nu /\
    (forall n, (1 <= n)%nat ->
      2 * harmonic_sum n <= inject_Z (Z.of_nat n) + 1).
Proof.
  intros nu K a0 C0 Hnu HK Hsmooth HC0.
  repeat split.
  - eapply smooth_in_region; eassumption.
  - intros. apply boundary_flow_all_modes; assumption.
  - apply step4_bootstrap. exact Hnu.
  - apply enstrophy_bound_positive. exact Hnu.
  - apply harmonic_linear_bound.
Qed.

(* ★★★ WHAT IS PROVED AND WHAT IS NOT ★★★ *)
(*
  For the Galerkin approximation of 3D Navier-Stokes
  with periodic boundary conditions:

  Proved: the initial state lies in R, forcing ≤ damping on its boundary.

  The steps of the argument and their status:
  1. Per-mode forcing bound (L4 / Sufficient Reason): a formula
  2. Region R = {|a_k| ≤ ν/(C_B·k)}: entry of a(0) proved
  3. Boundary: 2H_{k-1} ≤ k for k ≥ 2, proved
  4. a(t) stays in R, enstrophy converges: not proved here
  5. Bounds of Sobolev norms: not proved here (a horizon in 3D)

  The key inequality: 2H_n ≤ n+1 (harmonic sum vs linear)
  This is the Navier-Stokes analogue of Yang-Mills' "135 > 112"
  — the boundary inequality forcing ≤ damping reduces to it.
*)

(* The same initial state lies in R at two levels K1 and K2 *)
Theorem uniform_in_K : forall nu K1 K2 (a0 : modal_state) C0,
  0 < nu ->
  (1 <= K1)%nat -> (1 <= K2)%nat ->
  smooth_initial K1 a0 C0 ->
  smooth_initial K2 a0 C0 ->
  C0 <= A_inv nu ->
  in_region nu K1 a0 /\ in_region nu K2 a0.
Proof.
  intros nu K1 K2 a0 C0 Hnu HK1 HK2 Hsmooth1 Hsmooth2 HC0.
  split; eapply smooth_in_region; eassumption.
Qed.

(* ★ FULL REGULARITY MAIN THEOREM ★ *)
Theorem full_regularity_main :
  (* 1. Data with C₀ ≤ A lie in R *)
  (forall nu K a0 C0, 0 < nu -> (1 <= K)%nat ->
    smooth_initial K a0 C0 -> C0 <= A_inv nu ->
    in_region nu K a0) /\
  (* 2. The number enstrophy_bound_in_region is positive *)
  (forall nu, 0 < nu -> 0 < enstrophy_bound_in_region nu) /\
  (* 3. Bootstrap self-consistency *)
  (forall nu, 0 < nu -> 0 < self_consistent_amplitude nu) /\
  (* 4. Key inequality *)
  (forall n, (1 <= n)%nat ->
    2 * harmonic_sum n <= inject_Z (Z.of_nat n) + 1) /\
  (* 5. Partial enstrophy sums do not decrease with K *)
  (forall nu E0 K,
    partial_enstrophy nu E0 K <= partial_enstrophy nu E0 (S K)) /\
  (* 6. Rescaling exists *)
  (forall nu C0, 0 < nu -> 0 < C0 -> 0 < rescale_factor nu C0).
Proof.
  repeat split.
  - intros. eapply smooth_in_region; eassumption.
  - apply enstrophy_bound_positive.
  - apply step4_bootstrap.
  - apply harmonic_linear_bound.
  - apply partial_enstrophy_monotone.
  - intros. apply rescale_factor_positive; assumption.
Qed.

End WithNSCoupling.
