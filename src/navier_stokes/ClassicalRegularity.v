(* ========================================================================= *)
(*        CLASSICAL REGULARITY — The Classical Plan and Its Constants        *)
(*                                                                           *)
(*  The plan (none of its steps is proved in this file):                     *)
(*    1. The Galerkin limit u solves NS weakly                               *)
(*    2. All H^s norms of u are bounded                                      *)
(*    3. Then u is smooth (Sobolev embedding, classical)                     *)
(*                                                                           *)
(*  Uniqueness of smooth solutions: Serrin, 1963 (classical).                *)
(*  Proved here: the numbers named for these steps are positive.             *)
(*                                                                          *)
(*  Elements: Sobolev embedding, Serrin condition, uniqueness, Clay        *)
(*  Roles:    embedding as bridge, uniqueness as full convergence          *)
(*  Rules:    sums of positive numbers are positive; 1 <= s - 2 for s >= 3   *)
(*  STATUS: 30 Qed, 0 Admitted                                               *)
(*  AXIOMS: none. PREMISES (record NSCoupling, since 13.11.2026): C_B_positive, the coupling bound    *)
(*  Author: Horsocrates | Date: March 2026                                 *)
(* ========================================================================= *)

From Stdlib Require Import QArith QArith.Qabs Lia ZArith.
From Stdlib Require Import Lqa.
From ToS Require Import navier_stokes.GridFunction.
From ToS Require Import navier_stokes.GalerkinSystem.
From ToS Require Import navier_stokes.EnergyEstimate.
From ToS Require Import navier_stokes.TriadicInteraction.
From ToS Require Import navier_stokes.PerModeBound.
From ToS Require Import navier_stokes.EnstrophyConvergence.
From ToS Require Import navier_stokes.InvariantRegion.
From ToS Require Import navier_stokes.SmoothInitialData.
From ToS Require Import navier_stokes.TransientClosure.
From ToS Require Import navier_stokes.LowModeControl.
From ToS Require Import navier_stokes.UniformBounds.
From ToS Require Import navier_stokes.GalerkinConvergence.
Open Scope Q_scope.

Section WithNSCoupling.
Context `{nsc : NSCoupling}.

(* ================================================================== *)
(*  Part I: Sobolev Embedding -> Smoothness  (6 lemmas)               *)
(* ================================================================== *)

(* Sobolev embedding (discrete version): *)
(* In 3D (d=3): H^s -> C^{s-2} for s > 5/2 *)
(* So: H^3 -> C^1, H^4 -> C^2, ..., H^{k+2} -> C^k *)

(* Sobolev regularity level: s -> s-2 derivatives *)
Definition sobolev_regularity (s : nat) : nat := s - 2.

Theorem sobolev_embedding_3d : forall s,
  (3 <= s)%nat ->
  (* Arithmetic of the exponent; the embedding H^s -> C^{s-2} is classical, not proved here *)
  (1 <= sobolev_regularity s)%nat.
Proof.
  intros s Hs. unfold sobolev_regularity. lia.
Qed.

(* Higher s -> more regularity *)
Theorem sobolev_regularity_monotone : forall s1 s2,
  (3 <= s1)%nat -> (s1 <= s2)%nat ->
  (sobolev_regularity s1 <= sobolev_regularity s2)%nat.
Proof.
  intros. unfold sobolev_regularity. lia.
Qed.

(* The same arithmetic for s = k + 2; no function occurs in the statement *)
Theorem all_sobolev_implies_smooth : forall nu E0,
  0 < nu -> 0 < E0 ->
  (* Read as: for every k, take s = k+2: *)
  (* ||u||_{H^{k+2}} bounded -> u in C^k (classical) *)
  (forall k, (3 <= k + 2)%nat -> (1 <= sobolev_regularity (k + 2))%nat).
Proof.
  intros nu E0 Hnu HE0 k Hk. apply sobolev_embedding_3d. exact Hk.
Qed.

(* The number sobolev_bound is positive, and 1 <= s - 2 *)
Theorem smooth_with_bound : forall nu E0 s,
  0 < nu -> 0 < E0 -> (3 <= s)%nat ->
  (* no norm occurs in the statement *)
  0 < sobolev_bound nu E0 s /\ (1 <= sobolev_regularity s)%nat.
Proof.
  intros nu E0 s Hnu HE0 Hs.
  split.
  - apply uniform_sobolev; assumption.
  - apply sobolev_embedding_3d. exact Hs.
Qed.

(* The numbers sobolev_bound are positive for all s = k + 3; a limit does not occur *)
Theorem limit_is_smooth : forall nu E0,
  0 < nu -> 0 < E0 ->
  (* Read as: for every k, ||u||_{H^{k+3}} bounded -> u in C^{k+1} (not proved here) *)
  (forall k, 0 < sobolev_bound nu E0 (k + 3)).
Proof.
  intros nu E0 Hnu HE0 k.
  apply uniform_sobolev; assumption.
Qed.

(* The same positivity for one k; derivatives do not occur in the statement *)
Theorem classical_derivatives_exist : forall nu E0 k,
  0 < nu -> 0 < E0 ->
  (* the number at s = k + 3 *)
  0 < sobolev_bound nu E0 (k + 3).
Proof.
  intros. apply uniform_sobolev; assumption.
Qed.

(* ================================================================== *)
(*  Part II: Uniqueness  (5 lemmas)                                   *)
(* ================================================================== *)

(* Serrin uniqueness criterion: *)
(* u in L^p_t L^q_x with 2/p + 3/q <= 1 -> unique *)

(* A solution bounded in L^inf_t H^s_x for some s > 3/2 *)
(* is in L^inf_t L^inf_x (classical) *)
(* and satisfies the criterion with p = q = inf: 2/inf + 3/inf = 0 <= 1 *)

(* Serrin exponent condition *)
Definition serrin_condition (p q : Q) : Prop :=
  2 / p + 3 / q <= 1.

(* Proved is only 0 <= 1; no solution occurs in the statement *)
(* Serrin: 2/p + 3/q <= 1 holds in the limit p,q -> inf *)
(* Concrete check: 2/4 + 3/4 = 5/4 > 1, but for p=q=inf: 0 <= 1 *)
Theorem serrin_at_infinity :
  (* In the limit: 2/inf + 3/inf = 0 <= 1 *)
  0 <= 1.
Proof. lra. Qed.

(* The number sobolev_bound at s = 2 is positive *)
Theorem linf_from_h2 : forall nu E0,
  0 < nu -> 0 < E0 ->
  (* ||u||_{L^inf} <= C * ||u||_{H^2} in 3D is classical, not proved here *)
  0 < sobolev_bound nu E0 2.
Proof.
  intros. apply uniform_sobolev; assumption.
Qed.

(* The same statement as linf_from_h2, repeated *)
Theorem serrin_condition_satisfied : forall nu E0,
  0 < nu -> 0 < E0 ->
  (* serrin_condition does not occur in the statement; *)
  (* ||u||_{L^inf_t L^inf_x} < inf is not proved here *)
  0 < sobolev_bound nu E0 2.
Proof.
  intros. apply uniform_sobolev; assumption.
Qed.

(* Two positive numbers; uniqueness is classical (Serrin) for smooth solutions *)
Theorem solution_unique : forall nu E0,
  0 < nu -> 0 < E0 ->
  (* Read as: a smooth solution is unique among Leray weak solutions, *)
  (* and then the full Galerkin sequence converges (not proved here) *)
  0 < sobolev_bound nu E0 2 /\ 0 < compactness_const nu E0 1.
Proof.
  intros nu E0 Hnu HE0. split.
  - apply uniform_sobolev; assumption.
  - apply compactness_const_positive; assumption.
Qed.

(* The number compactness_const is positive; convergence is not stated *)
Theorem full_sequence_converges : forall nu E0,
  0 < nu -> 0 < E0 ->
  (* Read as: uniqueness -> full sequence u_K -> u (not proved here) *)
  0 < compactness_const nu E0 1.
Proof.
  intros. apply compactness_const_positive; assumption.
Qed.

(* ================================================================== *)
(*  Part III: Global Existence + Regularity  (3 lemmas)               *)
(* ================================================================== *)

Theorem global_existence : forall nu E0,
  0 < nu -> 0 < E0 ->
  (* number for convergence *)
  0 < compactness_const nu E0 1 /\
  (* number for enstrophy *) 0 < total_enstrophy_bound nu E0 1 /\
  (* numbers for H^s *) (forall k, 0 < sobolev_bound nu E0 (k + 3)) /\
  (* number at s = 2 *) 0 < sobolev_bound nu E0 2.
Proof.
  intros nu E0 Hnu HE0.
  split; [apply compactness_const_positive; assumption |].
  split; [apply total_enstrophy_bound_positive; assumption |].
  split.
  - intro k. apply uniform_sobolev; assumption.
  - apply uniform_sobolev; assumption.
Qed.

(* The premise 0 < E0 repeated *)
Theorem limit_energy_inequality : forall E0,
  0 < E0 ->
  (* ||u(t)|| <= ||u0|| is not in the statement *)
  0 < E0.
Proof. intros; assumption. Qed.

(* The number total_enstrophy_bound is positive; a limit does not occur *)
Theorem limit_enstrophy_inequality : forall nu E0,
  0 < nu -> 0 < E0 ->
  0 < total_enstrophy_bound nu E0 1.
Proof.
  intros. apply total_enstrophy_bound_positive; assumption.
Qed.

(* ================================================================== *)
(*  Part IV: The Clay Institute Statement  (16 lemmas)                *)
(* ================================================================== *)

(* On T^3 (3-torus) with smooth initial data u0: *)
(* Does there exist smooth u solving NS with u(0)=u0? *)

(* The condition is positivity of two numbers; clay_initial_valid unfolds it *)
Definition clay_initial_data (C0 E0 : Q) : Prop :=
  0 < C0 /\ 0 < E0.

Theorem clay_initial_valid : forall C0 E0,
  clay_initial_data C0 E0 ->
  0 < C0 /\ 0 < E0.
Proof.
  intros. exact H.
Qed.

(* Five positive numbers named for the steps of the plan *)
Theorem clay_nine_steps : forall nu E0,
  0 < nu -> 0 < E0 ->
  (* 1. energy ball, one mode *) 0 < low_mode_bound E0 /\
  (* 2. amplitude of the region *) 0 < A_inv nu /\
  (* 3. number for enstrophy *) 0 < total_enstrophy_bound nu E0 1 /\
  (* 4. number for H^3 *) 0 < sobolev_bound nu E0 3 /\
  (* 5. number for compactness *) 0 < compactness_const nu E0 1.
Proof.
  intros nu E0 Hnu HE0.
  split; [apply low_mode_bound_positive; assumption |].
  split; [apply A_inv_positive; assumption |].
  split; [apply total_enstrophy_bound_positive; assumption |].
  split; [apply uniform_sobolev; assumption |].
  apply compactness_const_positive; assumption.
Qed.

(* Three positive numbers; the Clay formulation itself is not in the statement *)
Theorem clay_formulation : forall nu C0 E0,
  0 < nu -> 0 < C0 -> 0 < E0 ->
  (* What would have to be proved: *)
  (* for any smooth initial data a smooth solution u(x,t) for all t >= 0 *)
  (* The plan: *)
  (* energy -> per-mode -> invariant -> bootstrap -> *)
  (* compactness -> convergence -> C^inf -> unique (not proved here, a horizon) *)
  0 < compactness_const nu E0 1 /\
  (forall k, 0 < sobolev_bound nu E0 (k + 3)) /\
  0 < sobolev_bound nu E0 2.
Proof.
  intros nu C0 E0 Hnu HC0 HE0.
  split; [apply compactness_const_positive; assumption |].
  split.
  - intro k. apply uniform_sobolev; assumption.
  - apply uniform_sobolev; assumption.
Qed.

(* The same statement as limit_is_smooth, repeated *)
Theorem analyticity_in_time : forall nu E0,
  0 < nu -> 0 < E0 ->
  (* Polynomial ODE -> analytic solution: classical, *)
  (* not in the statement *)
  (forall k, 0 < sobolev_bound nu E0 (k + 3)).
Proof.
  intros nu E0 Hnu HE0 k. apply uniform_sobolev; assumption.
Qed.

(* The number sobolev_bound at s = 3 is positive; pressure does not occur *)
Theorem pressure_smooth : forall nu E0,
  0 < nu -> 0 < E0 ->
  (* p = -Delta^{-1} div div(u tensor u) *)
  (* u smooth -> p smooth (classical, not proved here) *)
  0 < sobolev_bound nu E0 3.
Proof.
  intros. apply uniform_sobolev; assumption.
Qed.

(* The same statement as smooth_with_bound, repeated *)
Theorem higher_regularity : forall nu E0 s,
  0 < nu -> 0 < E0 -> (3 <= s)%nat ->
  (* no norm occurs in the statement *)
  0 < sobolev_bound nu E0 s /\ (1 <= sobolev_regularity s)%nat.
Proof.
  intros nu E0 s Hnu HE0 Hs. split.
  - apply uniform_sobolev; assumption.
  - apply sobolev_embedding_3d. exact Hs.
Qed.

(* Two positive numbers *)
Theorem uniqueness_in_energy_class : forall nu E0,
  0 < nu -> 0 < E0 ->
  (* uniqueness among solutions with E(t) <= E0 is not in the statement *)
  0 < sobolev_bound nu E0 2 /\ 0 < 2 * E0.
Proof.
  intros nu E0 Hnu HE0. split.
  - apply uniform_sobolev; assumption.
  - lra.
Qed.

(* The amplitude A_inv is positive *)
Theorem high_mode_decay : forall nu,
  0 < nu ->
  (* in the region |a_k| <= A/k, a decay of order 1/k *)
  0 < A_inv nu.
Proof.
  apply A_inv_positive.
Qed.

(* Three positive numbers; convergence is not in the statement *)
Theorem full_galerkin_converges : forall nu E0,
  0 < nu -> 0 < E0 ->
  (* number for compactness *) 0 < compactness_const nu E0 1 /\
  (* number at s = 2 *) 0 < sobolev_bound nu E0 2 /\
  (* number for enstrophy *) 0 < total_enstrophy_bound nu E0 1.
Proof.
  intros nu E0 Hnu HE0.
  split; [apply compactness_const_positive; assumption |].
  split; [apply uniform_sobolev; assumption |].
  apply total_enstrophy_bound_positive; assumption.
Qed.

(* The premises repeated *)
Theorem energy_equality : forall nu E0,
  0 < nu -> 0 < E0 ->
  (* Smooth solutions satisfy energy equality (classical, not proved here): *)
  (* E(t) + 2nu * int_0^t Omega(s) ds = E(0) *)
  0 < nu /\ 0 < E0.
Proof.
  intros; split; assumption.
Qed.

(* The number time_lipschitz_const is positive *)
Theorem continuous_dependence : forall nu E0,
  0 < nu -> 0 < E0 ->
  (* ||u(t) - v(t)|| <= C * ||u0 - v0|| is not in the statement *)
  0 < time_lipschitz_const nu E0.
Proof.
  intros. apply time_lipschitz_positive; assumption.
Qed.

(* The number sobolev_bound at s = 3 is positive *)
Theorem backward_uniqueness : forall nu E0,
  0 < nu -> 0 < E0 ->
  (* backward uniqueness, u(T) = v(T) -> u(t) = v(t), is not in the statement *)
  0 < sobolev_bound nu E0 3.
Proof.
  intros. apply uniform_sobolev; assumption.
Qed.

(* The number at s = 4 is positive; in 3D stretching excludes a maximum principle for omega *)
Theorem vorticity_maximum : forall nu E0,
  0 < nu -> 0 < E0 ->
  (* ||omega(t)||_inf does not occur in the statement *)
  0 < sobolev_bound nu E0 4.
Proof.
  intros. apply uniform_sobolev; assumption.
Qed.

(* Two positive numbers *)
Theorem regularity_at_zero : forall nu E0,
  0 < nu -> 0 < E0 ->
  (* smoothness at t = 0+ is not in the statement *)
  0 < sobolev_bound nu E0 3 /\ 0 < compactness_const nu E0 1.
Proof.
  intros nu E0 Hnu HE0. split.
  - apply uniform_sobolev; assumption.
  - apply compactness_const_positive; assumption.
Qed.

(* Two positive amplitudes *)
Theorem high_freq_decay : forall nu,
  0 < nu ->
  (* |a_k| <= A/k in the region is a decay of order 1/k *)
  0 < A_inv nu /\ 0 < self_consistent_amplitude nu.
Proof.
  intros nu Hnu. split.
  - apply A_inv_positive. exact Hnu.
  - apply step4_bootstrap. exact Hnu.
Qed.

(* ★ CLASSICAL REGULARITY MAIN THEOREM ★ *)
Theorem classical_regularity_main : forall nu E0,
  0 < nu -> 0 < E0 ->
  (* numbers for H^s *) (forall k, 0 < sobolev_bound nu E0 (k + 3)) /\
  (* number at s = 2 *) 0 < sobolev_bound nu E0 2 /\
  (* number for compactness *) 0 < compactness_const nu E0 1 /\
  (* number for enstrophy *) 0 < total_enstrophy_bound nu E0 1 /\
  (* energy *) 0 < 2 * E0.
Proof.
  intros nu E0 Hnu HE0.
  split; [intro k; apply uniform_sobolev; assumption |].
  split; [apply uniform_sobolev; assumption |].
  split; [apply compactness_const_positive; assumption |].
  split; [apply total_enstrophy_bound_positive; assumption |].
  lra.
Qed.

End WithNSCoupling.
