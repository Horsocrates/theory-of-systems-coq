(* ========================================================================= *)
(*        ENSTROPHY PRODUCTION — How Fast Can Vorticity Grow?                *)
(*                                                                          *)
(*  The enstrophy equation:                                                 *)
(*  dΩ/dt = −2νP + S                                                      *)
(*  where P = palinstrophy (dissipation) and S = stretching (production)   *)
(*                                                                          *)
(*  ASSUMED BOUND (not proved here): S ≤ 2νP + C·Ω², exponent α = 2.         *)
(*  In 2D: S = 0. In 3D the classical estimate gives α = 3 after Young.      *)
(*  The critical exponent determines regularity.                            *)
(*                                                                          *)
(*  Elements: stretching bounds, interpolation, enstrophy ODE              *)
(*  Roles:    C_lady as coupling, nu as dissipation, E₀ as threshold      *)
(*  Rules:    assumed dΩ/dt ≤ CΩ²; Ω² ≤ EP (classical), small energy sign    *)
(*  STATUS: 17 Qed, 0 Admitted, 0 Axioms                                     *)
(*  Author: Horsocrates | Date: March 2026                                 *)
(* ========================================================================= *)

From Stdlib Require Import QArith QArith.Qabs Lia ZArith.
From Stdlib Require Import Lqa.
From ToS Require Import navier_stokes.GridFunction.
From ToS Require Import navier_stokes.FiniteDifference.
From ToS Require Import navier_stokes.GalerkinSystem.
From ToS Require Import navier_stokes.EnergyEstimate.
From ToS Require Import navier_stokes.Vorticity.
Open Scope Q_scope.

Section WithNSCoupling.
Context `{nsc : NSCoupling}.

(* ========================================================================= *)
(*  PART I: Stretching Interpolation Bounds                                  *)
(* ========================================================================= *)

(** Ladyzhenskaya-type bound |S| <= C * Omega * P^{1/2}, assumed here, not proved *)
(** Where P >= 1, P^{1/2} <= P gives the form used in the definition: C * Omega * P *)
Definition stretching_interpolation (C_lady : Q) (Omega P : Q) : Q :=
  C_lady * Omega * P.

Lemma stretching_interpolation_nonneg : forall C_lady Omega P,
  0 <= C_lady -> 0 <= Omega -> 0 <= P ->
  0 <= stretching_interpolation C_lady Omega P.
Proof.
  intros. unfold stretching_interpolation.
  apply Qmult_le_0_compat.
  - apply Qmult_le_0_compat; auto.
  - auto.
Qed.

Lemma stretching_interpolation_zero_omega : forall C_lady P,
  stretching_interpolation C_lady 0 P == 0.
Proof.
  intros. unfold stretching_interpolation. ring.
Qed.

Lemma stretching_interpolation_zero_P : forall C_lady Omega,
  stretching_interpolation C_lady Omega 0 == 0.
Proof.
  intros. unfold stretching_interpolation. ring.
Qed.

(** Young's inequality: ab <= eps*b^2 + a^2/(4*eps) *)
(** Applied: C*Omega*P <= nu*P^2 + C^2*Omega^2/(4*nu) *)
(** With P^{1/2} in place of P: C*Omega*P^{1/2} <= nu*P + C^2*Omega^2/(4*nu) *)
(** (with P itself on the left it fails: nu = C = 1, Omega = 8, P = 4 gives 32 > 20) *)

(** After Young: |S| <= 2*nu*P + (C^2/(4*nu)) * Omega^2 *)
(** The 2*nu*P gets absorbed into the -2*nu*P dissipation *)
(** Leaving: dOmega/dt <= C^2/(4*nu) * Omega^2 *)
Definition effective_quadratic_constant (C_lady nu : Q) : Q :=
  C_lady * C_lady / (4 * nu).

Lemma effective_constant_positive : forall C_lady nu,
  0 < C_lady -> 0 < nu ->
  0 < effective_quadratic_constant C_lady nu.
Proof.
  intros. unfold effective_quadratic_constant, Qdiv.
  apply Qmult_lt_0_compat.
  - apply Qmult_lt_0_compat; auto.
  - apply Qinv_lt_0_compat.
    apply Qmult_lt_0_compat; lra.
Qed.

Lemma effective_constant_nonneg : forall C_lady nu,
  0 <= C_lady -> 0 < nu ->
  0 <= effective_quadratic_constant C_lady nu.
Proof.
  intros. unfold effective_quadratic_constant, Qdiv.
  apply Qmult_le_0_compat.
  - apply Qmult_le_0_compat; auto.
  - apply Qle_shift_inv_l.
    + apply Qmult_lt_0_compat; lra.
    + lra.
Qed.

(* ========================================================================= *)
(*  PART II: The Enstrophy ODE                                               *)
(* ========================================================================= *)

(** dOmega/dt <= C_eff * Omega^2 *)
(** This is the CRITICAL quadratic ODE bound *)
Definition enstrophy_ode_rhs (C_eff : Q) (Omega : Q) : Q :=
  C_eff * Omega * Omega.

Lemma enstrophy_ode_rhs_nonneg : forall C_eff Omega,
  0 <= C_eff -> 0 <= Omega ->
  0 <= enstrophy_ode_rhs C_eff Omega.
Proof.
  intros. unfold enstrophy_ode_rhs.
  apply Qmult_le_0_compat.
  - apply Qmult_le_0_compat; auto.
  - auto.
Qed.

Lemma enstrophy_ode_rhs_zero : forall C_eff,
  enstrophy_ode_rhs C_eff 0 == 0.
Proof.
  intros. unfold enstrophy_ode_rhs. ring.
Qed.

Lemma enstrophy_ode_rhs_monotone : forall C_eff Omega1 Omega2,
  0 <= C_eff -> 0 <= Omega1 -> Omega1 <= Omega2 ->
  enstrophy_ode_rhs C_eff Omega1 <= enstrophy_ode_rhs C_eff Omega2.
Proof.
  intros. unfold enstrophy_ode_rhs.
  assert (Hdiff : 0 <= C_eff * Omega2 * Omega2 - C_eff * Omega1 * Omega1).
  { assert (Heq : C_eff * Omega2 * Omega2 - C_eff * Omega1 * Omega1 ==
                   C_eff * (Omega2 * Omega2 - Omega1 * Omega1)) by ring.
    rewrite Heq.
    apply Qmult_le_0_compat; [auto |].
    assert (Heq2 : Omega2 * Omega2 - Omega1 * Omega1 ==
                    (Omega2 - Omega1) * (Omega2 + Omega1)) by ring.
    rewrite Heq2.
    apply Qmult_le_0_compat; lra. }
  lra.
Qed.

(** ODE blowup time: t* = 1/(C*Omega_0) *)
Definition ode_blowup_time (C_eff Omega_0 : Q) : Q :=
  1 / (C_eff * Omega_0).

Lemma ode_blowup_time_positive : forall C_eff Omega_0,
  0 < C_eff -> 0 < Omega_0 ->
  0 < ode_blowup_time C_eff Omega_0.
Proof.
  intros. unfold ode_blowup_time, Qdiv.
  apply Qmult_lt_0_compat; [lra |].
  apply Qinv_lt_0_compat.
  apply Qmult_lt_0_compat; auto.
Qed.

(** ★ THE WALL: the comparison equation dΩ/dt = C*Omega^2 has the solution *)
(** Omega_0 / (1 - C*Omega_0*t), which blows up at t*; proved here: t* > 0 *)
Theorem the_quadratic_wall : forall C_eff Omega_0,
  0 < C_eff -> 0 < Omega_0 ->
  0 < ode_blowup_time C_eff Omega_0 /\
  enstrophy_ode_rhs C_eff Omega_0 == C_eff * Omega_0 * Omega_0.
Proof.
  intros. split.
  - apply ode_blowup_time_positive; auto.
  - unfold enstrophy_ode_rhs. lra.
Qed.

(* ========================================================================= *)
(*  PART III: Better Bounds (Small Energy Regime)                            *)
(* ========================================================================= *)

(** Cauchy-Schwarz interpolation: Omega^2 <= E * P (classical, not proved here) *)
(** It motivates the threshold below *)

(** Threshold set by definition: 2*nu/C^2; the bounds above would give 4*nu^2/C^2 by hand *)
Definition critical_energy_cs (nu C_lady : Q) : Q :=
  2 * nu / (C_lady * C_lady).

Lemma critical_energy_positive : forall nu C_lady,
  0 < nu -> 0 < C_lady ->
  0 < critical_energy_cs nu C_lady.
Proof.
  intros. unfold critical_energy_cs, Qdiv.
  apply Qmult_lt_0_compat.
  - lra.
  - apply Qinv_lt_0_compat.
    apply Qmult_lt_0_compat; auto.
Qed.

(** If E < E_crit: the coefficient (C^2*E - 2*nu) is negative *)
Definition enstrophy_rate_coefficient (C_lady nu E : Q) : Q :=
  C_lady * C_lady * E - 2 * nu.

Lemma small_energy_negative_rate : forall C_lady nu E,
  0 < nu -> 0 < C_lady ->
  E < critical_energy_cs nu C_lady ->
  enstrophy_rate_coefficient C_lady nu E < 0.
Proof.
  intros. unfold enstrophy_rate_coefficient, critical_energy_cs in *.
  assert (Hcs : 0 < C_lady * C_lady).
  { apply Qmult_lt_0_compat; auto. }
  unfold Qdiv in H1.
  assert (HE : C_lady * C_lady * E < 2 * nu).
  { assert (Hmul : C_lady * C_lady * E <
                    C_lady * C_lady * (2 * nu * / (C_lady * C_lady))).
    { apply Qmult_lt_compat_r with (z := C_lady * C_lady) in H1; [| auto].
      assert (Heq1 : E * (C_lady * C_lady) == C_lady * C_lady * E) by ring.
      assert (Heq2 : 2 * nu * / (C_lady * C_lady) * (C_lady * C_lady) ==
                      C_lady * C_lady * (2 * nu * / (C_lady * C_lady))).
      { ring. }
      lra. }
    assert (Heq : C_lady * C_lady * (2 * nu * / (C_lady * C_lady)) == 2 * nu).
    { field. lra. }
    lra. }
  lra.
Qed.

(** The same statement as small_energy_negative_rate, repeated *)
Theorem small_energy_regularity : forall C_lady nu E,
  0 < nu -> 0 < C_lady ->
  E < critical_energy_cs nu C_lady ->
  enstrophy_rate_coefficient C_lady nu E < 0.
Proof.
  exact small_energy_negative_rate.
Qed.

(* ========================================================================= *)
(*  PART IV: The Exponent Table                                              *)
(* ========================================================================= *)

(** At fixed Galerkin K: P <= K^2 * Omega (by hand, not proved here) *)
(** After Young the rate is at most C^2*Omega^2/(4*nu) *)
(** With Omega^2 <= E*P <= E_0*P this is at most C^2*E_0*P/(4*nu) *)
(** And P <= K^2*Omega gives C^2*E_0*K^2*Omega/(4*nu), below the constant defined next *)
(** Which is LINEAR in Omega: no blowup at any finite K *)

Definition linear_rate_constant (C_lady : Q) (K : nat) (E_0 nu : Q) : Q :=
  C_lady * C_lady * E_0 * inject_Z (Z.of_nat (K * K)) / nu.

Lemma linear_rate_constant_nonneg : forall C_lady K E_0 nu,
  0 <= C_lady -> 0 <= E_0 -> 0 < nu ->
  0 <= linear_rate_constant C_lady K E_0 nu.
Proof.
  intros. unfold linear_rate_constant, Qdiv.
  apply Qmult_le_0_compat.
  - apply Qmult_le_0_compat.
    + apply Qmult_le_0_compat.
      * apply Qmult_le_0_compat; auto.
      * auto.
    + change 0 with (inject_Z 0). rewrite <- Zle_Qle. lia.
  - apply Qle_shift_inv_l; lra.
Qed.

(** ★ KEY: C(K) grows with K; a bound common to all K is a horizon *)
Lemma linear_rate_grows_with_K : forall C_lady K1 K2 E_0 nu,
  0 <= C_lady -> 0 <= E_0 -> 0 < nu ->
  (K1 <= K2)%nat ->
  linear_rate_constant C_lady K1 E_0 nu <=
  linear_rate_constant C_lady K2 E_0 nu.
Proof.
  intros. unfold linear_rate_constant.
  assert (Hk : inject_Z (Z.of_nat (K1 * K1)) <= inject_Z (Z.of_nat (K2 * K2))).
  { rewrite <- Zle_Qle. nia. }
  unfold linear_rate_constant, Qdiv.
  assert (Hdiff : 0 <= (C_lady * C_lady * E_0) *
                       (inject_Z (Z.of_nat (K2 * K2)) - inject_Z (Z.of_nat (K1 * K1))) * / nu).
  { apply Qmult_le_0_compat.
    - apply Qmult_le_0_compat.
      + apply Qmult_le_0_compat.
        * apply Qmult_le_0_compat; auto.
        * auto.
      + lra.
    - apply Qle_shift_inv_l; lra. }
  lra.
Qed.

(** The same statement as linear_rate_constant_nonneg, repeated *)
Theorem enstrophy_at_fixed_K : forall C_lady K E_0 nu,
  0 <= C_lady -> 0 <= E_0 -> 0 < nu ->
  0 <= linear_rate_constant C_lady K E_0 nu.
Proof.
  exact linear_rate_constant_nonneg.
Qed.

(* ========================================================================= *)
(*  PART V: Enstrophy Production Summary                                     *)
(* ========================================================================= *)

Theorem enstrophy_production_main :
  (* 1. Quadratic ODE rhs is nonneg *)
  (forall C_eff Omega, 0 <= C_eff -> 0 <= Omega ->
    0 <= enstrophy_ode_rhs C_eff Omega) /\
  (* 2. Quadratic ODE rhs is monotone *)
  (forall C_eff O1 O2, 0 <= C_eff -> 0 <= O1 -> O1 <= O2 ->
    enstrophy_ode_rhs C_eff O1 <= enstrophy_ode_rhs C_eff O2) /\
  (* 3. Blowup time is positive *)
  (forall C_eff O0, 0 < C_eff -> 0 < O0 ->
    0 < ode_blowup_time C_eff O0) /\
  (* 4. Small energy gives negative rate *)
  (forall C_lady nu E, 0 < nu -> 0 < C_lady ->
    E < critical_energy_cs nu C_lady ->
    enstrophy_rate_coefficient C_lady nu E < 0) /\
  (* 5. Linear rate grows with K *)
  (forall C_lady K1 K2 E_0 nu,
    0 <= C_lady -> 0 <= E_0 -> 0 < nu -> (K1 <= K2)%nat ->
    linear_rate_constant C_lady K1 E_0 nu <=
    linear_rate_constant C_lady K2 E_0 nu).
Proof.
  split; [exact enstrophy_ode_rhs_nonneg |].
  split; [exact enstrophy_ode_rhs_monotone |].
  split; [exact ode_blowup_time_positive |].
  split; [exact small_energy_negative_rate |].
  exact linear_rate_grows_with_K.
Qed.

(* ========================================================================= *)
(*  SUMMARY                                                                    *)
(*  17 Qed, 0 Admitted, 0 Axioms                                             *)
(* ========================================================================= *)

End WithNSCoupling.
