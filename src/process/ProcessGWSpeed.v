(* ProcessGWSpeed.v — GW speed = c on lattice *)
From Stdlib Require Import QArith QArith_base Lia ZArith.
From Stdlib Require Import Lqa.
From ToS Require Import process.ProcessCore.
From ToS Require Import process.ProcessGravWave.
Open Scope Q_scope.

(** ★ TWO LATTICE SPEEDS, BOTH SET TO 1 *)
(** GW speed: 1 edge per time step, by definition *)
(** EM speed: 1 edge per time step, by definition *)
(** → c_gw/c_em = 1 *)

(** GW170817: |c_gw/c − 1| < 10⁻¹⁵ *)
(** A derivation of c_gw = c from propagation on the lattice: horizon *)

Definition gw_speed_lattice : Q := 1.
Definition em_speed_lattice : Q := 1.
Definition gw_em_ratio : Q := gw_speed_lattice / em_speed_lattice.

Lemma gw_equals_em : gw_em_ratio == 1.
Proof. unfold gw_em_ratio, gw_speed_lattice, em_speed_lattice. field. Qed.

Lemma gw_positive : 0 < gw_speed_lattice.
Proof. unfold gw_speed_lattice. lra. Qed.

(** GW polarizations: 10 − 4 gauge − 4 constraints = 2 *)
Definition gw_polarizations : nat := 2.

Lemma gw_dof : (n_metric_components - 4 - 4 = 2)%nat.
Proof. unfold n_metric_components. lia. Qed.

Lemma gw_dof_positive : (0 < gw_polarizations)%nat.
Proof. unfold gw_polarizations. lia. Qed.

(** Massless: speed = c (no dispersion) *)
(** Spin-2: from metric perturbation (symmetric tensor) *)
(** Transverse: 2 of 10 components physical *)

Theorem gw_speed_verified :
  gw_em_ratio == 1 /\
  (n_metric_components - 4 - 4 = 2)%nat.
Proof. split; [exact gw_equals_em | exact gw_dof]. Qed.

Definition gw_speed_count := 6%nat.
