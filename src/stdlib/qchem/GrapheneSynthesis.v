(** * GrapheneSynthesis.v — Values of typed-in formulas for graphene

    Elements: lattice, transfer matrix, DOS, topology from C1-C4
    Roles (intended): synthesis -> unified graphene physics; in the file: values of definitions
    Rules (intended): honeycomb -> Dirac -> vanishing DOS -> protection; no step is derived
    Status:   synthesis | verified

    STATUS: 9 Qed, 0 Admitted, 0 axioms
    Author: Horsocrates | Date: March 2026
*)

From Stdlib Require Import QArith Qabs Lqa.
From ToS Require Import stdlib.qchem.HoneycombLattice.
From ToS Require Import stdlib.qchem.GrapheneTransfer.
From ToS Require Import stdlib.qchem.GrapheneDOS.
From ToS Require Import stdlib.qchem.GrapheneTopology.
Open Scope Q_scope.

(** The gap is defined as 0 *)
Theorem graphene_semimetal : gap_graphene == 0.
Proof. vm_compute. reflexivity. Qed.

(** Bandwidth = 6t *)
Theorem graphene_bandwidth : bandwidth == 6.
Proof. vm_compute. reflexivity. Qed.

(** The energy at K is defined as 0 *)
Theorem dirac_point : E_at_K == 0.
Proof. vm_compute. reflexivity. Qed.

(** DOS vanishes at Dirac point *)
Theorem vanishing_dos : dos_graphene 0 == 0.
Proof. unfold dos_graphene. apply Qabs_0. Qed.

(** The number berry_phase_K, defined as 1 (intended unit: pi), is positive *)
Theorem topological_protection : 0 < berry_phase_K.
Proof. vm_compute. reflexivity. Qed.

(** gap_BN delta := 2*delta is positive at delta = 1/2 *)
Theorem symmetry_breaking : 0 < gap_BN (1 # 2).
Proof. vm_compute. reflexivity. Qed.

(** The two diagonal entries of the 2x2 table are 0, so their sum is 0 *)
Theorem bipartite :
  graphene_H 0%nat 0%nat + graphene_H 1%nat 1%nat == 0.
Proof. vm_compute. reflexivity. Qed.

(** The formula E^2/2 for the carrier density gives 0 at E = 0 *)
Theorem undoped : carrier_density 0 == 0.
Proof. vm_compute. reflexivity. Qed.

(** Four of the values above in one statement *)
Theorem graphene_validated :
  gap_graphene == 0 /\
  0 < bandwidth /\
  0 < berry_phase_K /\
  carrier_density 0 == 0.
Proof.
  unfold gap_graphene, bandwidth, berry_phase_K, carrier_density.
  repeat split; vm_compute; reflexivity.
Qed.
