(* GravitonSpectrum.v — Potential of valence 5 minus valence 6, read as a graviton *)
From Stdlib Require Import QArith QArith_base Lia ZArith.
From Stdlib Require Import Lqa.
From ToS Require Import process.ProcessCore.
From ToS Require Import stdlib.ProcessWheelerDeWitt.
From ToS Require Import process.ProcessRegge.
Open Scope Q_scope.

(** Potential difference of valence 5 and flat valence 6 (graviton energy as a reading) *)
Definition graviton_energy : Q :=
  gravity_potential 5 1 - gravity_potential 6 1.

Lemma graviton_energy_value : graviton_energy == (22#21) * (433#1000).
Proof.
  unfold graviton_energy. rewrite gravity_potential_curved, gravity_potential_flat.
  ring.
Qed.

Lemma graviton_energy_positive : 0 < graviton_energy.
Proof. rewrite graviton_energy_value. lra. Qed.

(** The quantity E/(K+1)²; its limit as K→∞ is not proved here *)
Definition graviton_mass_sq (K : nat) : Q :=
  graviton_energy / inject_Z (Z.of_nat (S K * S K)).

Lemma graviton_mass_K0 : graviton_mass_sq 0%nat == graviton_energy.
Proof. unfold graviton_mass_sq. simpl. field. Qed.

Lemma graviton_mass_K0_positive : 0 < graviton_mass_sq 0%nat.
Proof. rewrite graviton_mass_K0. exact graviton_energy_positive. Qed.

Lemma graviton_mass_K9_value : graviton_mass_sq 9%nat == graviton_energy / 100.
Proof. unfold graviton_mass_sq. simpl. field. Qed.

Lemma graviton_lighter_K9 : graviton_mass_sq 9%nat < graviton_mass_sq 0%nat.
Proof.
  unfold graviton_mass_sq, graviton_energy, gravity_potential,
    deficit_angle, triangle_area. simpl.
  unfold Qlt; simpl; lia.
Qed.

(** One positive difference is computed; a spectrum {E_n} is a horizon *)
(** valence 6: flat vertex, potential 0 *)
(** valence 5: one missing triangle, potential (22/21)·(433/1000) *)

Theorem graviton_foundation :
  0 < graviton_energy /\
  0 < graviton_mass_sq 0%nat /\
  graviton_mass_sq 9%nat < graviton_mass_sq 0%nat.
Proof.
  split; [|split].
  - exact graviton_energy_positive.
  - exact graviton_mass_K0_positive.
  - exact graviton_lighter_K9.
Qed.

Definition graviton_count := 7%nat.
