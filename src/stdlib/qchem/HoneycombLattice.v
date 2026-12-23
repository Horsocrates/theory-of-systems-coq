(** * HoneycombLattice.v — Constants of the tight-binding model of graphene

    Elements: hopping t, coordination, bandwidth, Dirac velocity, sublattices
    Roles:    each constant is set by definition; no lattice or bands are computed
    Rules:    coordination = 3; bandwidth = 6t; Dirac velocity = 3t/2; t = 1
    Status:   verified | lattice geometry

    STATUS: 11 Qed, 0 Admitted, 0 axioms
    Author: Horsocrates | Date: March 2026
*)

From Stdlib Require Import QArith Qabs Lqa.
Open Scope Q_scope.

(** Hopping parameter (normalized) *)
Definition t_hop : Q := 1.

(** Nearest-neighbor coordination on honeycomb *)
Definition coordination_honeycomb : nat := 3%nat.

(** Bandwidth = 2 * z * t where z = coordination *)
Definition bandwidth : Q := 2 * 3 * t_hop.

Theorem bandwidth_concrete : bandwidth == 6.
Proof. vm_compute. reflexivity. Qed.

(** Dirac velocity: v_D = (3/2) * t * a/hbar, normalized *)
Definition dirac_velocity : Q := 3 * t_hop / 2.

Theorem dirac_concrete : dirac_velocity == 3 # 2.
Proof. vm_compute. reflexivity. Qed.

(** Sublattice labels *)
Definition sublattice_A : nat := 0%nat.
Definition sublattice_B : nat := 1%nat.
Definition n_sublattices : nat := 2%nat.

(** Bandwidth positive *)
Theorem bandwidth_positive : 0 < bandwidth.
Proof. vm_compute. reflexivity. Qed.

(** Dirac velocity positive *)
Theorem dirac_velocity_positive : 0 < dirac_velocity.
Proof. vm_compute. reflexivity. Qed.

(** Dirac velocity < bandwidth *)
Theorem dirac_lt_bandwidth : dirac_velocity < bandwidth.
Proof. vm_compute. reflexivity. Qed.

(** Half bandwidth = 3t *)
Definition half_bandwidth : Q := bandwidth / 2.

Theorem half_bandwidth_value : half_bandwidth == 3.
Proof. vm_compute. reflexivity. Qed.

(** Energy at the K point, set to 0 by definition *)
Definition E_at_K : Q := 0.

Theorem E_at_K_zero : E_at_K == 0.
Proof. vm_compute. reflexivity. Qed.

(** Energy at Gamma point = +/- 3t (band extremum) *)
Definition E_at_Gamma : Q := 3 * t_hop.

Theorem E_at_Gamma_value : E_at_Gamma == 3.
Proof. vm_compute. reflexivity. Qed.

(** Comparison of two constants: 0 < 3 *)
Theorem E_at_K_lt_E_at_Gamma : E_at_K < E_at_Gamma.
Proof. vm_compute. reflexivity. Qed.

(** The number of bands is set equal to the number of sublattices, 2. *)
(** Bipartiteness and the two bands are not derived here. *)
Definition n_bands : nat := n_sublattices.

(** The gap, set to 0 by definition *)
Definition gap_graphene : Q := 0.

Theorem gap_zero : gap_graphene == 0.
Proof. vm_compute. reflexivity. Qed.

(** Two constants set to 0 are equal *)
Theorem gap_graphene_eq_E_at_K : gap_graphene == E_at_K.
Proof. vm_compute. reflexivity. Qed.
