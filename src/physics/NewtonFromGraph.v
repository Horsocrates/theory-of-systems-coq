(** * NewtonFromGraph.v — Newtonian gravity from graph propagation as ToS System
    Elements: grav_potential, grav_force, discrete 1/r potential
    Roles:    Potential = -mass/r, Force = -dV/dr (finite difference)
    Rules:    Force ~ 1/(r(r+1)) ≈ 1/r² for large r, potential well ordering
    STATUS:   13 Qed, 0 Admitted, 0 new axioms
    Author:   Horsocrates | Date: March 2026

    DISCRETE POTENTIAL AND ITS DIFFERENCES
    GIVEN: the potential V(r) = -m/r at integer r (typed-in; no graph in the file)
    COMPUTED: F(r) = V(r+1) - V(r) = m/(r(r+1)), the magnitude of the force
    → F decreases with r (values at 1, 2, 5)
    → Potential well: V(1) < V(2) < V(3)
    → For large r: 1/(r(r+1)) ≈ 1/r² (role-limit, not stated as a theorem)

    NOT IN THE FILE: the potential from graph propagation, continuous Newton's law,
    tensor formulation, the general formula for every r.
*)

From Stdlib Require Import QArith Qabs Lia ZArith List.
From Stdlib Require Import Lqa.

Open Scope Q_scope.

(* ================================================================== *)
(*  GRAVITATIONAL POTENTIAL AND FORCE                                  *)
(* ================================================================== *)

(** Gravitational potential: V(r) = -mass/r, V(0) = 0 (regularized) *)
Definition grav_potential (mass : Q) (r : nat) : Q :=
  match r with
  | O => 0
  | S n => -(mass) / inject_Z (Z.of_nat (S n))
  end.

(** Magnitude of the force: V(r+1) - V(r), positive for V = -mass/r. *)
(** The force -(dV/dr) has the opposite sign: it points towards the source. *)
Definition grav_force (mass : Q) (r : nat) : Q :=
  match r with
  | O => 0
  | S n => grav_potential mass (S (S n)) - grav_potential mass (S n)
  end.

(* ================================================================== *)
(*  CONCRETE FORCE VALUES                                              *)
(* ================================================================== *)

(** Force at r=1: V(2)-V(1) = -1/2+1 = 1/2 *)
Lemma force_at_1 : grav_force 1 1 == 1 # 2.
Proof. vm_compute. reflexivity. Qed.

(** Force at r=2: V(3)-V(2) = -1/3+1/2 = 1/6 *)
Lemma force_at_2 : grav_force 1 2 == 1 # 6.
Proof. vm_compute. reflexivity. Qed.

(** Force at r=5: V(6)-V(5) = -1/6+1/5 = 1/30 *)
Lemma force_at_5 : grav_force 1 5 == 1 # 30.
Proof. vm_compute. reflexivity. Qed.

(** Force at r=10: V(11)-V(10) = -1/11+1/10 = 1/110 *)
Lemma force_at_10 : grav_force 1 10 == 1 # 110.
Proof. vm_compute. reflexivity. Qed.

(* ================================================================== *)
(*  FORCE PROPERTIES                                                   *)
(* ================================================================== *)

(** Force at r=1 is positive *)
Lemma force_positive : grav_force 1 1 > 0.
Proof. vm_compute. reflexivity. Qed.

(** Force decreases with distance: F(2) < F(1) *)
Lemma force_decreases_1_2 : grav_force 1 2 < grav_force 1 1.
Proof. vm_compute. reflexivity. Qed.

(** Force decreases further: F(5) < F(2) *)
Lemma force_decreases_2_5 : grav_force 1 5 < grav_force 1 2.
Proof. vm_compute. reflexivity. Qed.

(* ================================================================== *)
(*  POTENTIAL WELL ORDERING                                            *)
(* ================================================================== *)

(** Potential well: V(1) < V(2) (deeper closer to mass) *)
Lemma potential_well_1_2 : grav_potential 1 1 < grav_potential 1 2.
Proof. vm_compute. reflexivity. Qed.

(** Potential well: V(2) < V(3) *)
Lemma potential_well_2_3 : grav_potential 1 2 < grav_potential 1 3.
Proof. vm_compute. reflexivity. Qed.

(** Potential approaches 0 from below: V(10) < 0 *)
Lemma potential_negative : grav_potential 1 10 < 0.
Proof. vm_compute. reflexivity. Qed.

(* ================================================================== *)
(*  INVERSE SQUARE APPROXIMATION                                       *)
(* ================================================================== *)

(** Inverse square comparison at r=10:
    Exact: 1/110 ≈ 0.00909
    1/r²:  1/100 = 0.01
    Error: ~10% — approaches 0 as r→∞ *)
Lemma inverse_square_approx_10 :
  grav_force 1 10 < 1 # 100.
Proof. vm_compute. reflexivity. Qed.

(** At r=100: F = 1/10100, 1/r² = 1/10000, error ~1% *)
Lemma force_at_100 : grav_force 1 100 == 1 # 10100.
Proof. vm_compute. reflexivity. Qed.

(** Newton synthesis: the magnitude is positive and decreases at r = 1, 2, 5 *)
Lemma newton_synthesis :
  grav_force 1 1 > 0 /\
  grav_force 1 2 < grav_force 1 1 /\
  grav_force 1 5 < grav_force 1 2 /\
  grav_potential 1 1 < grav_potential 1 2.
Proof.
  repeat split; vm_compute; reflexivity.
Qed.
