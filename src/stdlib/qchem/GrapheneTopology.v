(** * GrapheneTopology.v — Typed-in Berry phases of graphene and the gap 2·delta

    Elements: Berry phase, winding number, BN gap from symmetry breaking
    Roles:    phases as typed-in labels of K and Gamma; delta as sublattice asymmetry
    Rules:    phase 1 (in units of pi) at K, 0 at Gamma, gap 2·delta: all definitions
    Status:   typed-in data | no topological invariant is computed here

    STATUS: 10 Qed, 0 Admitted, 0 axioms
    Author: Horsocrates | Date: March 2026
*)

From Stdlib Require Import QArith Qabs Lqa.
Open Scope Q_scope.

(** Berry phase at K point (in units of pi), typed in *)
Definition berry_phase_K : Q := 1.

(** Berry phase at Gamma point, typed in *)
Definition berry_phase_Gamma : Q := 0.

(** Winding number at K, typed in *)
Definition winding_K : Q := 1.

(** The number typed in for K is positive *)
Theorem K_nontrivial : 0 < berry_phase_K.
Proof. vm_compute. reflexivity. Qed.

(** The number typed in for Gamma is 0 *)
Theorem Gamma_trivial : berry_phase_Gamma == 0.
Proof. vm_compute. reflexivity. Qed.

(** Berry phase difference = pi *)
Theorem berry_difference : berry_phase_K - berry_phase_Gamma == 1.
Proof. vm_compute. reflexivity. Qed.

(** The typed-in winding number is 1 *)
Theorem winding_integer : winding_K == 1.
Proof. vm_compute. reflexivity. Qed.

(** BN gap from sublattice symmetry breaking *)
Definition gap_BN (delta : Q) : Q := 2 * delta.

Theorem gap_BN_at_half : gap_BN (1 # 2) == 1.
Proof. vm_compute. reflexivity. Qed.

Theorem gap_BN_positive : 0 < gap_BN (1 # 2).
Proof. vm_compute. reflexivity. Qed.

(** Graphene: delta=0 -> gap=0 (sublattice symmetric) *)
Theorem graphene_gapless : gap_BN 0 == 0.
Proof. vm_compute. reflexivity. Qed.

(** delta = 1/4 -> gap > 0 *)
Theorem BN_gapped : 0 < gap_BN (1 # 4).
Proof. vm_compute. reflexivity. Qed.

(** The gap at 1/2 is larger than at 1/4 *)
Theorem gap_increases : gap_BN (1 # 4) < gap_BN (1 # 2).
Proof. vm_compute. reflexivity. Qed.

(** The gap at 1 is twice the gap at 1/2 *)
Theorem gap_linear : gap_BN 1 == 2 * gap_BN (1 # 2).
Proof. vm_compute. reflexivity. Qed.
