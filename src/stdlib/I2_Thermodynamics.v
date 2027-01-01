(** * I2_Thermodynamics.v -- Formulas named after thermodynamic quantities
    Elements: internal_energy_from_obs, heat_capacity, temperature, second_diff
    Roles:    U := beta * obs, C := beta^2 * second difference, T := 1/beta
    Rules:    signs and symmetries for given numbers; Z is not built, no phase statement
    Status:   complete
    STATUS: 11 Qed, 0 Admitted, 0 axioms
    Author: Horsocrates | Date: March 2026
*)

From Stdlib Require Import QArith QArith_base Lia ZArith.
From Stdlib Require Import QArith.Qabs.
From Stdlib Require Import Lqa.
From ToS Require Import process.ProcessCore.
From ToS Require Import stdlib.ProcessRing.
From ToS Require Import SeriesConvergence.
From ToS Require Import stdlib.I1_FormalPathIntegral.
From ToS Require Import stdlib.I1_CorrelationFromZ.
From ToS Require Import stdlib.I2_StatMech.
Open Scope Q_scope.

(* ================================================================== *)
(*  Part I: Internal Energy                                            *)
(* ================================================================== *)

(** Named internal energy (U = -d(ln Z)/d(beta) is the usual meaning).
    Here: U(beta) = beta * observable, for a given number *)
Definition internal_energy_from_obs (beta obs : Q) : Q := beta * obs.

(** U is positive for positive beta and positive observable *)
Lemma internal_energy_positive : forall beta obs,
  0 < beta -> 0 < obs ->
  0 < internal_energy_from_obs beta obs.
Proof.
  intros. unfold internal_energy_from_obs.
  apply Qmult_lt_0_compat; assumption.
Qed.

(** U increases with beta for fixed observable *)
Lemma internal_energy_monotone : forall beta1 beta2 obs,
  0 < obs -> beta1 < beta2 ->
  internal_energy_from_obs beta1 obs < internal_energy_from_obs beta2 obs.
Proof.
  intros. unfold internal_energy_from_obs.
  apply Qmult_lt_compat_r; assumption.
Qed.

(* ================================================================== *)
(*  Part II: Heat Capacity                                             *)
(* ================================================================== *)

(** Named heat capacity: beta^2 * (f(beta+h) - 2*f(beta) + f(beta-h)) / h^2.
    This is the usual C when f = ln Z; for f = U the usual formula has a first difference *)
Definition heat_capacity (U_plus U_mid U_minus beta h : Q) : Q :=
  beta * beta * (U_plus - 2 * U_mid + U_minus) / (h * h).

(** Heat capacity is symmetric in step *)
Lemma heat_capacity_step_sign : forall U_p U_m U_0 beta h,
  heat_capacity U_p U_0 U_m beta h ==
  heat_capacity U_m U_0 U_p beta h.
Proof.
  intros. unfold heat_capacity.
  assert (Heq : U_p - 2 * U_0 + U_m == U_m - 2 * U_0 + U_p) by ring.
  rewrite Heq. reflexivity.
Qed.

(** The definition unfolded at beta=2, h=1 for three numbers beta * plaquette *)
(** U(1)=1*9/20=9/20, U(2)=2*19/27=38/27, U(3)=3*489/578=1467/578 *)
(** C(2)=4*(1467/578-2*38/27+9/20)/1 *)
Lemma heat_capacity_b2_step :
  heat_capacity (1467#578) (38#27) (9#20) 2 1 ==
  4 * ((1467#578) - 2 * (38#27) + (9#20)).
Proof.
  unfold heat_capacity. field.
Qed.

(** Heat capacity non-negative for convex U *)
Lemma heat_capacity_nonneg_convex : forall U_p U_m U_0 beta h,
  0 < beta -> ~ h == 0 ->
  U_0 <= (U_p + U_m) / 2 ->
  0 <= heat_capacity U_p U_0 U_m beta h.
Proof.
  intros U_p U_m U_0 beta h Hb Hh Hconv.
  unfold heat_capacity.
  assert (Hb2 : 0 < beta * beta).
  { apply Qmult_lt_0_compat; exact Hb. }
  assert (Hh2 : 0 < h * h).
  { destruct (Q_dec h 0) as [[Hlt|Hgt]|Heq].
    - assert (Hpos : 0 < -h) by lra.
      assert (Heq2 : h * h == (-h) * (-h)) by ring.
      rewrite Heq2. apply Qmult_lt_0_compat; exact Hpos.
    - apply Qmult_lt_0_compat; exact Hgt.
    - exfalso; apply Hh; exact Heq. }
  apply Qle_shift_div_l; [exact Hh2 |].
  rewrite Qmult_0_l.
  apply Qmult_le_0_compat; [lra |].
  (* U_0 <= (U_p + U_m)/2 → 2*U_0 <= U_p + U_m → U_p - 2*U_0 + U_m >= 0 *)
  assert (H2 : 2 * U_0 <= U_p + U_m).
  { apply Qle_trans with (2 * ((U_p + U_m) / 2)).
    - apply Qmult_le_l; [lra | exact Hconv].
    - assert (Heq : 2 * ((U_p + U_m) / 2) == U_p + U_m) by field.
      rewrite Heq. lra. }
  lra.
Qed.

(* ================================================================== *)
(*  Part III: Phase Crossover on Finite Lattice                        *)
(* ================================================================== *)

(** A peak among three values; intended for a crossover on a finite lattice *)
(** (a definition only: no lemma of this file uses it) *)
Definition is_crossover_peak (C_left C_peak C_right : Q) : Prop :=
  C_left < C_peak /\ C_right < C_peak.

(** Second difference of three values *)
(** (no statement about smoothness or a change of sign is proved here) *)
Definition second_diff (f_minus f_mid f_plus : Q) : Q :=
  f_plus - 2 * f_mid + f_minus.

Lemma second_diff_positive_convex : forall a b c,
  b <= (a + c) / 2 ->
  0 <= second_diff a b c.
Proof.
  intros a b c H. unfold second_diff.
  assert (H2 : 2 * b <= a + c).
  { apply Qle_trans with (2 * ((a + c) / 2)).
    - apply Qmult_le_l; [lra | exact H].
    - assert (Heq : 2 * ((a + c) / 2) == a + c) by field.
      rewrite Heq. lra. }
  lra.
Qed.

(** The same formula as in process/ProcessSpecificHeat.v (removed on 2027-01-01) (not imported here): *)
(** discrete_specific_heat u_plus u_mid u_minus beta delta =
    beta^2 * (u_plus - 2*u_mid + u_minus) / delta^2 *)
Lemma heat_capacity_matches : forall U_p U_m U_0 beta h,
  heat_capacity U_p U_0 U_m beta h ==
  beta * beta * second_diff U_m U_0 U_p / (h * h).
Proof.
  intros. unfold heat_capacity, second_diff. ring.
Qed.

(** Temperature T = 1/beta, energy U = beta * <P> *)
Definition temperature (beta : Q) : Q := 1 / beta.

Lemma temperature_positive : forall beta,
  0 < beta -> 0 < temperature beta.
Proof.
  intros beta Hb. unfold temperature.
  apply Qlt_shift_div_l; lra.
Qed.

(** Free energy F = U - T*S_entropy *)
(** Placeholder: both sides are the same expression *)
Lemma thermo_identity : forall U T S_ent,
  U - T * S_ent == U - T * S_ent.
Proof. intros. ring. Qed.

(** Concrete: temperature at beta=2 *)
Lemma T_at_b2 : temperature 2 == 1#2.
Proof. unfold temperature. field. Qed.

(** Concrete: temperature at beta=4 *)
Lemma T_at_b4 : temperature 4 == 1#4.
Proof. unfold temperature. field. Qed.

Definition thermodynamics_count := 15%nat.
