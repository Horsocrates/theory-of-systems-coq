(** * HeliumLattice.v — Diagonal Elements for Helium on a Lattice as ToS System
    Elements: He atom (Z=2, 2 electrons), diagonal Hamiltonian
    Roles:    nuclear attraction (Z=2), electron-electron repulsion
    Rules:    ground state energy estimate, ionization energy
    Status:   Dir 1, File 2 of Atomic Physics
    STATUS: 11 Qed, 0 Admitted, 0 axioms
    Author: Horsocrates | Date: March 2026
*)

From Stdlib Require Import QArith.
From Stdlib Require Import Qabs.
From Stdlib Require Import Lqa.
From Stdlib Require Import Lia.
From Stdlib Require Import PeanoNat.

From ToS Require Import CauchyReal.
From ToS Require Import SeriesConvergence.
From ToS Require Import MonotoneConvergence.
From ToS Require Import experimental.TwoParticleLattice.

(* ========================================================================= *)
(*              HELIUM PARAMETERS                                            *)
(* ========================================================================= *)

(** Helium nuclear charge *)
Definition Z_He : Q := 2.

(** Helium has 2 electrons — use two-particle framework *)

(** He diagonal element: both electrons see Z=2 nucleus + mutual repulsion.
    H_diag(i,j) = T_i + T_j + V_nuc(Z=2,i) + V_nuc(Z=2,j) + V_ee(i,j) *)
Definition he_diagonal (K center : nat) (n : nat) : Q :=
  let i := (n / S K)%nat in
  let j := (n mod S K)%nat in
  two_particle_diag Z_He K center i j.

Open Scope Q_scope.

(* ========================================================================= *)
(*              CONCRETE HE DIAGONAL ELEMENTS                                *)
(* ========================================================================= *)

(** He diagonal at K=3, center=1, config (0,0) *)
Lemma he_diag_K3_00 :
  two_particle_diag Z_He 3 1 0 0 == 1/4 - 2/2 - 2/2 + 1.
Proof.
  unfold two_particle_diag, kinetic_per_particle, nuclear_potential,
         electron_repulsion, Z_He, nat_dist. simpl.
  vm_compute. reflexivity.
Qed.

(** He diagonal at K=3, center=1, config (1,1) — both at nucleus *)
Lemma he_diag_K3_11 :
  two_particle_diag Z_He 3 1 1 1 == 1/4 - 2 - 2 + 1.
Proof.
  unfold two_particle_diag, kinetic_per_particle, nuclear_potential,
         electron_repulsion, Z_He, nat_dist. simpl.
  vm_compute. reflexivity.
Qed.

(** He diagonal at K=3, center=1, config (0,2) *)
Lemma he_diag_K3_02 :
  two_particle_diag Z_He 3 1 0 2 == 1/4 - 1 - 2/2 + 1/3.
Proof.
  unfold two_particle_diag, kinetic_per_particle, nuclear_potential,
         electron_repulsion, Z_He, nat_dist. simpl.
  vm_compute. reflexivity.
Qed.

(* ========================================================================= *)
(*              GROUND STATE ESTIMATE                                        *)
(* ========================================================================= *)

(** He estimate: the diagonal element at the config (center, center), that is,
    both electrons at the nucleus. That it is the least one is not proved,
    and it is not an eigenvalue of the Hamiltonian. *)
Definition he_ground_estimate (K center : nat) : Q :=
  two_particle_diag Z_He K center center center.

(** At K=3, center=1: ground estimate = 1/4 - 4 + 1 = -11/4 *)
Lemma he_ground_K3 : he_ground_estimate 3 1 == -(11#4).
Proof.
  unfold he_ground_estimate.
  unfold two_particle_diag, kinetic_per_particle, nuclear_potential,
         electron_repulsion, Z_He, nat_dist. simpl.
  vm_compute. reflexivity.
Qed.

(** At K=4, center=2: ground estimate *)
Lemma he_ground_K4 : he_ground_estimate 4 2 == -(11#4).
Proof.
  unfold he_ground_estimate.
  unfold two_particle_diag, kinetic_per_particle, nuclear_potential,
         electron_repulsion, Z_He, nat_dist. simpl.
  vm_compute. reflexivity.
Qed.

(* ========================================================================= *)
(*              IONIZATION ENERGY                                            *)
(* ========================================================================= *)

(** He ionization energy: energy to remove one electron.
    IE = E(He+) - E(He) where E(He+) = hydrogen-like with Z=2.
    Textbook He+ ground state = -Z^2/2 = -2 (typed-in; the lattice gives 1/8 - 2).
    IE = -2 - E_He *)
Definition he_ionization (K center : nat) : Q :=
  -(2) - he_ground_estimate K center.

(** Ionization at K=3: IE = -2 - (-11/4) = 3/4 *)
Lemma he_ionization_K3 : he_ionization 3 1 == 3#4.
Proof.
  unfold he_ionization. rewrite he_ground_K3.
  vm_compute. reflexivity.
Qed.

(** The difference 3/4 is positive (read: bound state) *)
Lemma he_ionization_positive_K3 : 0 < he_ionization 3 1.
Proof.
  rewrite he_ionization_K3. lra.
Qed.

(** The estimate -11/4 is below the typed-in He+ value -2 *)
Lemma he_ground_below_ion : he_ground_estimate 3 1 < -(2).
Proof.
  rewrite he_ground_K3. lra.
Qed.

(* ========================================================================= *)
(*              ELECTRON REPULSION RAISES ENERGY                             *)
(* ========================================================================= *)

(** The same sum without repulsion: 1/4 - 4 = -15/4 at K=3 (textbook value -4) *)
Definition he_no_repulsion (K center : nat) : Q :=
  kinetic_per_particle K + kinetic_per_particle K +
  nuclear_potential Z_He K center center +
  nuclear_potential Z_He K center center.

Lemma he_no_repulsion_K3 : he_no_repulsion 3 1 == -(15#4).
Proof.
  unfold he_no_repulsion, kinetic_per_particle, nuclear_potential,
         Z_He, nat_dist. simpl.
  vm_compute. reflexivity.
Qed.

(** Repulsion raises energy: E(with repulsion) > E(without) *)
Lemma repulsion_raises_energy :
  he_no_repulsion 3 1 < he_ground_estimate 3 1.
Proof.
  rewrite he_no_repulsion_K3, he_ground_K3. lra.
Qed.

(** Summary at K=3: negative estimate, positive difference, repulsion raises the value *)
Theorem he_first_verified :
  he_ground_estimate 3 1 < 0 /\
  0 < he_ionization 3 1 /\
  he_no_repulsion 3 1 < he_ground_estimate 3 1.
Proof.
  split; [|split].
  - rewrite he_ground_K3. lra.
  - rewrite he_ionization_K3. lra.
  - rewrite he_no_repulsion_K3, he_ground_K3. lra.
Qed.
