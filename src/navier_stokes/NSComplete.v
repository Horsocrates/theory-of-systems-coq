(* ========================================================================= *)
(*        NS COMPLETE — Summary of the Navier-Stokes Line                    *)
(*                                                                           *)
(*  This file collects facts of the neighbouring files and names where the   *)
(*  argument stops. Regularity in 3D is not proved: a horizon.               *)
(*                                                                           *)
(*  Elements: energy bound, harmonic bound, threshold nu/C_B, numbers        *)
(*  Roles:    proved, conditional and not proved kept apart                  *)
(*  Rules:    positivity of the numbers; 2H_n <= n+1; energy premise         *)
(*  STATUS: 22 Qed, 0 Admitted                                               *)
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
From ToS Require Import navier_stokes.EnstrophyProduction.
From ToS Require Import navier_stokes.InvariantRegion.
From ToS Require Import navier_stokes.TransientClosure.
From ToS Require Import navier_stokes.FullRegularity.
From ToS Require Import navier_stokes.LowModeControl.
From ToS Require Import navier_stokes.UniformBounds.
From ToS Require Import navier_stokes.HonestAssessment.
From ToS Require Import navier_stokes.FatouRegularity.
From ToS Require Import navier_stokes.ResolutionRegularity.
From ToS Require Import navier_stokes.AttackSynthesis.
From ToS Require Import navier_stokes.ProcessNS.
From ToS Require Import gauge.StripSpectrum.
Open Scope Q_scope.

Section WithNSCoupling.
Context `{nsc : NSCoupling}.

(* ================================================================== *)
(*  Part I: Unconditional Results  (7 lemmas)                         *)
(* ================================================================== *)

(* U1: Energy at most initial, if it does not grow from step to step *)
Theorem ns_u1_energy : forall (p : galerkin_process),
  process_energy_bounded p ->
  forall K n, process_energy p K n <= process_initial_energy p K.
Proof.
  intros p Hp K n. apply process_energy_le_initial. apply Hp.
Qed.

(* U2: The number enstrophy_bound_in_region is positive *)
Theorem ns_u2_2d : forall nu,
  0 < nu ->
  (* the 2D case (stretching set to 0) is in Vorticity.v, not here *)
  0 < enstrophy_bound_in_region nu.
Proof. intros. apply enstrophy_bound_positive; assumption. Qed.

(* U3: The number E0/(2*nu) is positive *)
Theorem ns_u3_integrated : forall E0 nu,
  0 < E0 -> 0 < nu ->
  0 < integrated_enstrophy_bound E0 nu.
Proof.
  intros. apply integrated_bound_positive; assumption.
Qed.

(* U4: The same statement as U3 *)
Theorem ns_u4_fatou : forall E0 nu,
  0 < E0 -> 0 < nu ->
  (* a counting bound for steps with large enstrophy is in FatouRegularity.v *)
  0 < integrated_enstrophy_bound E0 nu.
Proof.
  intros. apply integrated_bound_positive; assumption.
Qed.

(* U5: The premise 0 < nu repeated *)
Theorem ns_u5_galerkin : forall nu K,
  0 < nu -> (1 <= K)%nat ->
  (* Finite ODE, energy bounded -> global existence: classical, not proved here *)
  0 < nu.
Proof. intros; assumption. Qed.

(* U6: The value of the scheme euler_evolve is a fraction *)
Theorem ns_u6_resolution :
  (* true of every number in Q; the scheme has no nonlinear term *)
  forall nu K N n (a0 : modal_state) k,
  exists (num : Z) (den : BinNums.positive), euler_evolve nu K N n a0 k = num # den.
Proof.
  intros. destruct (euler_evolve nu K N n a0 k) as [num den]. exists num, den. reflexivity.
Qed.

(* Collected: three positive numbers and the harmonic bound *)
Theorem ns_unconditional : forall E0 nu,
  0 < E0 -> 0 < nu ->
  (* Energy *) 0 < E0 /\
  (* Integrated enstrophy *) 0 < integrated_enstrophy_bound E0 nu /\
  (* Enstrophy bound *) 0 < enstrophy_bound_in_region nu /\
  (* Harmonic bound *) (forall n, (1 <= n)%nat ->
    2 * harmonic_sum n <= inject_Z (Z.of_nat n) + 1).
Proof.
  intros E0 nu HE0 Hnu.
  split; [exact HE0 |].
  split; [apply integrated_bound_positive; assumption |].
  split; [apply enstrophy_bound_positive; assumption |].
  apply harmonic_linear_bound.
Qed.

(* ================================================================== *)
(*  Part II: Conditional Results  (6 lemmas)                          *)
(* ================================================================== *)

(* C1: The amplitude of the region is positive *)
Theorem ns_c1_invariant : forall nu,
  0 < nu ->
  (* for |a_k| <= A_inv(nu)/k only the boundary inequality is proved, in InvariantRegion.v *)
  0 < A_inv nu.
Proof.
  intros. apply A_inv_positive; assumption.
Qed.

(* C2: Two positive numbers of the bootstrap *)
Theorem ns_c2_bootstrap : forall nu,
  0 < nu ->
  0 < self_consistent_amplitude nu /\ 0 < enstrophy_bound_in_region nu.
Proof.
  intros nu Hnu. split.
  - apply step4_bootstrap; exact Hnu.
  - apply enstrophy_bound_positive; exact Hnu.
Qed.

(* C3: The numbers sobolev_bound are positive; norms do not occur *)
Theorem ns_c3_sobolev : forall nu E0 s,
  0 < nu -> 0 < E0 ->
  0 < sobolev_bound nu E0 s.
Proof.
  intros. apply uniform_sobolev; assumption.
Qed.

(* C4: The number compactness_const is positive; convergence is not stated *)
Theorem ns_c4_galerkin : forall nu E0,
  0 < nu -> 0 < E0 ->
  0 < compactness_const nu E0 1.
Proof.
  intros. apply compactness_const_positive; assumption.
Qed.

(* C5: The same numbers together; a limit does not occur *)
Theorem ns_c5_smooth : forall nu E0,
  0 < nu -> 0 < E0 ->
  (forall s, 0 < sobolev_bound nu E0 s) /\ 0 < compactness_const nu E0 1.
Proof.
  intros nu E0 Hnu HE0. split.
  - intro s. apply uniform_sobolev; assumption.
  - apply compactness_const_positive; assumption.
Qed.

(* Collected: positive numbers; the condition C0 <= nu/C_B does not occur *)
Theorem ns_conditional : forall nu E0,
  0 < nu -> 0 < E0 ->
  (* Invariant *) 0 < A_inv nu /\
  (* Bootstrap *) 0 < self_consistent_amplitude nu /\
  (* Sobolev *) (forall s, 0 < sobolev_bound nu E0 s) /\
  (* Compactness *) 0 < compactness_const nu E0 1.
Proof.
  intros nu E0 Hnu HE0.
  split; [apply A_inv_positive; exact Hnu |].
  split; [apply step4_bootstrap; exact Hnu |].
  split.
  - intro s. apply uniform_sobolev; assumption.
  - apply compactness_const_positive; assumption.
Qed.

(* ================================================================== *)
(*  Part III: The Exact Gap  (5 lemmas)                               *)
(* ================================================================== *)

(* The threshold by definition: A_inv nu = nu/C_B *)
Theorem proved_conditional : forall nu,
  0 < nu ->
  A_inv nu == nu / C_B.
Proof.
  intros. unfold A_inv. lra.
Qed.

(* Regularity for C0 > nu/C_B is not proved; the inequality below holds for every C0 > 0 *)
Theorem not_proved_wall : forall nu C0,
  0 < nu -> 0 < C0 ->
  C0 > A_inv nu ->
  (* Then: (C0 + A_inv nu)^2 > (A_inv nu)^2 *)
  (* that the region fails above the threshold is not proved here *)
  (C0 + A_inv nu) * (C0 + A_inv nu) > A_inv nu * A_inv nu.
Proof.
  intros. apply wall_face_3_rdt; assumption.
Qed.

(* THE WALL: quadratic nonlinearity *)
Theorem the_wall : forall nu,
  0 < nu ->
  (* The wall is at A = A_inv(nu) = nu/C_B *)
  (* Below: on the boundary of the region forcing <= damping *)
  (* Above: C_B*A^2 > nu*A, see HonestAssessment.v *)
  0 < A_inv nu /\
  A_inv nu == nu / C_B.
Proof.
  intros nu Hnu. split.
  - apply A_inv_positive; exact Hnu.
  - unfold A_inv. lra.
Qed.

(* The inequality of not_proved_wall again, without the premise C0 > A_inv nu *)
Theorem closing_the_gap : forall nu C0,
  0 < nu -> 0 < C0 ->
  (* It holds on both sides of the threshold *)
  (C0 + A_inv nu) * (C0 + A_inv nu) > A_inv nu * A_inv nu.
Proof. intros. apply wall_face_3_rdt; assumption. Qed.

(* The threshold is positive, and so is the difference of the squares above *)
Theorem gap_identified : forall nu,
  0 < nu ->
  (* (C0 + A)^2 - A^2 = C0^2 + 2*C0*A *)
  0 < A_inv nu /\
  (forall C0, 0 < C0 -> 0 < C0 * C0 + 2 * C0 * A_inv nu).
Proof.
  intros nu Hnu. split.
  - apply A_inv_positive; exact Hnu.
  - intros. apply rdt_excess_grows; assumption.
Qed.

(* ================================================================== *)
(*  Part IV: Publication Summary  (4 lemmas)                          *)
(* ================================================================== *)

(* Main results summary *)
Theorem main_results : forall nu E0,
  0 < nu -> 0 < E0 ->
  (* Number for enstrophy *) 0 < enstrophy_bound_in_region nu /\
  (* The premise *) 0 < E0 /\
  (* Amplitude of the region *) 0 < A_inv nu /\
  (* The number E0/(2*nu) *) 0 < integrated_enstrophy_bound E0 nu /\
  (* Harmonic bound *) (forall n, (1 <= n)%nat ->
    2 * harmonic_sum n <= inject_Z (Z.of_nat n) + 1).
Proof.
  intros nu E0 Hnu HE0.
  split; [apply enstrophy_bound_positive; exact Hnu |].
  split; [exact HE0 |].
  split; [apply A_inv_positive; exact Hnu |].
  split; [apply integrated_bound_positive; assumption |].
  apply harmonic_linear_bound.
Qed.

(* Combined with Yang-Mills *)
Theorem combined_with_ym :
  (* lattice strip at beta = 8 *) strip_gap_at_8 == 3#4 /\
  (* amplitude of the region *) (forall nu, 0 < nu -> 0 < A_inv nu) /\
  (* Harmonic bound *) (forall n, (1 <= n)%nat ->
    2 * harmonic_sum n <= inject_Z (Z.of_nat n) + 1).
Proof.
  split; [unfold strip_gap_at_8; lra |].
  split; [apply A_inv_positive |].
  apply harmonic_linear_bound.
Qed.

(* The harmonic bound, an elementary inequality *)
Theorem novelty :
  (* Key harmonic inequality: 2H_n <= n+1 *)
  forall n, (1 <= n)%nat -> 2 * harmonic_sum n <= inject_Z (Z.of_nat n) + 1.
Proof. apply harmonic_linear_bound. Qed.

(* June 2026: two "documentation theorems" (ns_file_count, ns_axiom_count)
   were DELETED here — literal-number trivia ((4 <= 10)%Z) with the actual
   claims in comments.  The honest ledgers: CLAUDE.md axiom table,
   foundation/HeavyWallAudit.v (removed on 2027-01-01), docs/database/navier_stokes.json. *)

(* ★ THE COLLECTED STATEMENT ★ *)
Theorem ns_synthesis_main : forall nu E0,
  0 < nu -> 0 < E0 ->
  (* The premise and the number E0/(2*nu) *)
  0 < E0 /\
  0 < integrated_enstrophy_bound E0 nu /\
  (* Positive numbers *)
  0 < A_inv nu /\
  0 < self_consistent_amplitude nu /\
  0 < enstrophy_bound_in_region nu /\
  (forall s, 0 < sobolev_bound nu E0 s) /\
  (* The threshold by definition *)
  A_inv nu == nu / C_B /\
  (* The lattice strip at beta = 8 *)
  strip_gap_at_8 == 3#4.
Proof.
  intros nu E0 Hnu HE0.
  split; [exact HE0 |].
  split; [apply integrated_bound_positive; assumption |].
  split; [apply A_inv_positive; exact Hnu |].
  split; [apply step4_bootstrap; exact Hnu |].
  split; [apply enstrophy_bound_positive; exact Hnu |].
  split; [intro s; apply uniform_sobolev; assumption |].
  split; [unfold A_inv; lra |].
  unfold strip_gap_at_8. lra.
Qed.

(* ★★★ THE HONEST FINAL STATEMENT ★★★ *)
(*
  Counts: docs/database. No axioms; the premises are the record NSCoupling.

  PROVED FOR FINITE SETS OF MODES:
  - the viscous energy rate -2*nu*Omega <= 0
  - enstrophy rate <= 0 when the stretching coefficient is 0 (2D)
  - a counting bound for steps with large enstrophy
  - energy at most initial, if it does not grow on steps

  CONDITIONAL, C0 <= nu/C_B:
  - the initial state lies in the region |a_k| <= A/k
  - forcing <= damping on its boundary (2H_n <= n+1)
  - the bootstrap form C*ln(k)/k^2 is a formula, not a proved bound of |a_k|

  THE WALL:
  - Quadratic nonlinearity: A^2 vs A
  - Same wall in three forms: alpha=2, per-mode, R(t)
  - The three techniques tried in AttackSynthesis.v do not pass it

  P4:
  - Statements are made for each resolution K
  - Computation (CFD) also works at a finite resolution
  - The limit in K is a role-limit

  WHAT WE DID NOT ACHIEVE:
  - Unconditional 3D regularity
  - This remains the Millennium Problem
  - This argument stops at the condition C0 <= nu/C_B

  THIS IS AN HONEST RESULT.
*)

End WithNSCoupling.
