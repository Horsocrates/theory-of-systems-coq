(** * QuantumClassicalMapQ.v — The number K under two names; a sign test

    Elements: lattice_sites K, propagator_steps K, is_efficient gap
    Roles:    names for a lattice-quantum correspondence, which is a horizon
    Rules:    both functions return K; is_efficient tests 0 < gap
    Status:   verified | lattice-quantum correspondence

    STATUS: 10 Qed, 0 Admitted, 0 axioms
    Author: Horsocrates | Date: March 2026
*)

From Stdlib Require Import QArith Qabs Lqa Bool ZArith Lia.
Open Scope Q_scope.

(** Q strict less-than as bool *)
Definition Qlt_bool (a b : Q) : bool :=
  andb (Qle_bool a b) (negb (Qeq_bool a b)).

(** Number of lattice sites as Q *)
Definition lattice_sites (K : nat) : Q := inject_Z (Z.of_nat K).

(** Propagator step: G^K_{ij} represents K time steps *)
Definition propagator_steps (K : nat) : Q := inject_Z (Z.of_nat K).

(** The test 0 < gap; the cost of a simulation is not defined here *)
Definition is_efficient (gap : Q) : bool := Qlt_bool 0 gap.

(** ---- Concrete lattice sites ---- *)

Theorem lattice_sites_4 : lattice_sites 4 == 4.
Proof. vm_compute. reflexivity. Qed.

Theorem lattice_sites_8 : lattice_sites 8 == 8.
Proof. vm_compute. reflexivity. Qed.

Theorem lattice_sites_16 : lattice_sites 16 == 16.
Proof. vm_compute. reflexivity. Qed.

(** ---- Propagator ---- *)

Theorem propagator_step_1 : propagator_steps 1 == 1.
Proof. vm_compute. reflexivity. Qed.

Theorem propagator_step_K : propagator_steps 10 == 10.
Proof. vm_compute. reflexivity. Qed.

(** ---- The sign test at 1/2 and at 0 ---- *)

Theorem speedup_from_gap : is_efficient (1#2) = true.
Proof. simpl. reflexivity. Qed.

Theorem no_speedup_zero : is_efficient 0 = false.
Proof. simpl. reflexivity. Qed.

(** Two values: 4 sites and 2 steps; no search is stated *)
Theorem grover_is_lattice :
  lattice_sites 4 == 4 /\ propagator_steps 2 == 2.
Proof. split; vm_compute; reflexivity. Qed.

(** The two functions are equal because their definitions coincide *)
Theorem transfer_is_propagator : forall K,
  lattice_sites K == propagator_steps K.
Proof.
  intros. unfold lattice_sites, propagator_steps. apply Qeq_refl.
Qed.

(** The definition of is_efficient unfolded *)
Theorem gap_is_speedup : forall gap,
  is_efficient gap = true ->
  Qlt_bool 0 gap = true.
Proof.
  intros. unfold is_efficient in H. exact H.
Qed.
