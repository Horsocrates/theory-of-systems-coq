(** * GrapheneTransfer.v — Two-site hopping Hamiltonian: trace and determinant

    Elements: 2x2 two-site Hamiltonian, trace, determinant, -det
    Roles:    one bond between two sublattice sites; no bands are computed here
    Rules:    tr = 0; det = -t^2 at t = 1; energies +/- t follow (known, not proved)
    Status:   verified | matrix mechanics

    STATUS: 10 Qed, 0 Admitted, 0 axioms
    Author: Horsocrates | Date: March 2026
*)

From Stdlib Require Import QArith Qabs Lqa.
From ToS Require Import stdlib.qchem.HoneycombLattice.

(** Graphene minimal Hamiltonian: off-diagonal t *)
Definition graphene_H (i j : nat) : Q :=
  match i, j with
  | O, O => 0%Q
  | O, S O => t_hop
  | S O, O => t_hop
  | S O, S O => 0%Q
  | _, _ => 0%Q
  end.

Open Scope Q_scope.

(** Trace = 0 (bipartite lattice: no diagonal terms) *)
Theorem graphene_trace :
  graphene_H 0%nat 0%nat + graphene_H 1%nat 1%nat == 0.
Proof. vm_compute. reflexivity. Qed.

(** Determinant = -t^2 *)
Definition graphene_det : Q :=
  graphene_H 0%nat 0%nat * graphene_H 1%nat 1%nat
  - graphene_H 0%nat 1%nat * graphene_H 1%nat 0%nat.

Theorem graphene_det_value : graphene_det == -(1).
Proof. vm_compute. reflexivity. Qed.

(** Known for this zero-diagonal symmetric 2x2 table: the eigenvalues are +/- t = +/- 1 *)
(** The number -det = t^2 is taken as E^2 (definition) *)
Definition eigenvalue_sq : Q := -(graphene_det).

Theorem eigenvalue_sq_value : eigenvalue_sq == 1.
Proof. vm_compute. reflexivity. Qed.

(** The entry (0,0) is 0; the K point is not treated (this table has levels +1, -1) *)
Theorem gap_at_K : graphene_H 0%nat 0%nat == 0.
Proof. vm_compute. reflexivity. Qed.

(** Off-diagonal elements are equal (symmetric Hamiltonian) *)
Theorem H_symmetric :
  graphene_H 0%nat 1%nat == graphene_H 1%nat 0%nat.
Proof. vm_compute. reflexivity. Qed.

(** Off-diagonal = hopping *)
Theorem H_hopping :
  graphene_H 0%nat 1%nat == t_hop.
Proof. vm_compute. reflexivity. Qed.

(** Diagonal = 0 (sublattices equivalent in graphene) *)
Theorem H_no_onsite :
  graphene_H 0%nat 0%nat == 0 /\ graphene_H 1%nat 1%nat == 0.
Proof. split; vm_compute; reflexivity. Qed.

(** BN-like: breaking sublattice symmetry *)
Definition H_BN (delta_onsite : Q) (i j : nat) : Q :=
  match i, j with
  | O, O => delta_onsite
  | O, S O => t_hop
  | S O, O => t_hop
  | S O, S O => Qopp delta_onsite
  | _, _ => 0%Q
  end.

(** BN-like table: tr = delta + (-delta) = 0, checked at delta = 1/2 *)
Theorem BN_trace :
  H_BN (1 # 2) 0%nat 0%nat + H_BN (1 # 2) 1%nat 1%nat == 0.
Proof. vm_compute. reflexivity. Qed.

(** BN determinant: -(delta^2 + t^2) *)
Definition det_BN (delta_onsite : Q) : Q :=
  H_BN delta_onsite 0%nat 0%nat * H_BN delta_onsite 1%nat 1%nat
  - H_BN delta_onsite 0%nat 1%nat * H_BN delta_onsite 1%nat 0%nat.

Theorem BN_det_concrete : det_BN (1 # 2) == -(5 # 4).
Proof. vm_compute. reflexivity. Qed.

(** Only the number 2·(1/2); the gap 2·delta belongs to the K point, not treated here *)
Theorem BN_gap_nonzero : 0 < 2 * (1 # 2).
Proof. vm_compute. reflexivity. Qed.
