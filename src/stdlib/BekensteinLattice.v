(* BekensteinLattice.v *)
(* Elements: lattice paths, grid boundaries, gapped Ising model *)
(* Roles: boundary counts surface sites, volume counts bulk sites *)
(* Rules: 4*L < L*L at L = 5 and L = 10; an area law for entropy is not proved here *)

From Stdlib Require Import QArith.
From Stdlib Require Import List.
From Stdlib Require Import Lia.
From Stdlib Require Import Lra.
Import ListNotations.

From ToS Require Import stdlib.GraphCuts.

Open Scope Q_scope.

(** * 1D path boundary: endpoints only *)

Definition path_boundary (N : nat) : nat :=
  match N with
  | O => 0%nat
  | S O => 1%nat
  | S (S _) => 2%nat
  end.

(** * 2D grid boundary: perimeter = 4*L for L x L grid *)

Definition grid_boundary (L : nat) : nat := (4 * L)%nat.

(** * Volume (bulk sites) *)

Definition grid_volume (L : nat) : nat := (L * L)%nat.

(** * Concrete boundary values *)

Lemma path_boundary_1 : path_boundary 1 = 1%nat.
Proof. reflexivity. Qed.

Lemma path_boundary_5 : path_boundary 5 = 2%nat.
Proof. reflexivity. Qed.

Lemma path_boundary_10 : path_boundary 10 = 2%nat.
Proof. reflexivity. Qed.

Lemma grid_boundary_3 : grid_boundary 3 = 12%nat.
Proof. reflexivity. Qed.

Lemma grid_boundary_5 : grid_boundary 5 = 20%nat.
Proof. reflexivity. Qed.

Lemma grid_boundary_10 : grid_boundary 10 = 40%nat.
Proof. reflexivity. Qed.

(** * Volume values *)

Lemma grid_volume_3 : grid_volume 3 = 9%nat.
Proof. reflexivity. Qed.

Lemma grid_volume_10 : grid_volume 10 = 100%nat.
Proof. reflexivity. Qed.

(** * Volume exceeds boundary at L = 5 and L = 10 *)

Lemma volume_exceeds_boundary_5 :
  (grid_boundary 5 < grid_volume 5)%nat.
Proof. unfold grid_boundary, grid_volume. lia. Qed.

Lemma volume_exceeds_boundary_10 :
  (grid_boundary 10 < grid_volume 10)%nat.
Proof. unfold grid_boundary, grid_volume. lia. Qed.

(** * A rational constant for the 1D Ising chain at beta = 1 *)
(* For 1D Ising at inverse temperature beta, *)
(* transfer matrix eigenvalue ratio = tanh(beta); this is not proved here. *)
(* tanh(1) ~ 0.7616 (numerical value, not a theorem); 289/384 ~ 0.7526 is set instead *)

Definition ising_ratio_beta1 : Q := 289#384.

Lemma ising_ratio_beta1_pos : 0 < ising_ratio_beta1.
Proof. unfold ising_ratio_beta1, Qlt. vm_compute. reflexivity. Qed.

Lemma ising_ratio_lt_1 : ising_ratio_beta1 < 1.
Proof. unfold ising_ratio_beta1, Qlt. vm_compute. reflexivity. Qed.

(** * Correlation length from ratio: xi = -1/ln(ratio) *)
(* ln(289/384) ~ -0.284, so xi ~ 3.52 (numerical values, not theorems) *)
(* We encode xi_inv = 284/1000 = 71/250 *)

Definition xi_inv_beta1 : Q := 71#250.

Lemma xi_inv_positive : 0 < xi_inv_beta1.
Proof. unfold xi_inv_beta1, Qlt. vm_compute. reflexivity. Qed.

(** * The product boundary * xi; entropy is not defined in this file *)

Definition boundary_times_xi (boundary : nat) (xi : Q) : Q :=
  inject_Z (Z.of_nat boundary) * xi.

Lemma path_10_boundary_times_xi_inv :
  boundary_times_xi (path_boundary 10) xi_inv_beta1 == 71#125.
Proof. vm_compute. reflexivity. Qed.

(** * Summary *)

Theorem boundary_volume_ising_constants :
  (* Boundary is less than volume at L = 10 *)
  (grid_boundary 10 < grid_volume 10)%nat /\
  (* The constant ising_ratio_beta1 lies between 0 and 1 *)
  0 < ising_ratio_beta1 /\
  ising_ratio_beta1 < 1 /\
  (* The constant xi_inv_beta1 is positive *)
  0 < xi_inv_beta1.
Proof.
  split. { unfold grid_boundary, grid_volume. lia. }
  split. { unfold ising_ratio_beta1, Qlt. vm_compute. reflexivity. }
  split. { unfold ising_ratio_beta1, Qlt. vm_compute. reflexivity. }
  unfold xi_inv_beta1, Qlt. vm_compute. reflexivity.
Qed.
