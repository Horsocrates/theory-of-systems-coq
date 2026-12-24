(** * PiOriginsSynthesis.v — One value from each of five computations that lead to π
    Elements: values taken from the Pi origin files
    Roles (intended): Distinction → binary → L₂ → SO(2) → π; no step of this chain is proved here
    Rules:    exact computation of five values; the number of sides of a distinction is typed in as 2
    Status:   Stdlib
    STATUS: 6 Qed, 0 Admitted, 0 new axioms
    Author: Horsocrates | Date: March 2026
*)

From Stdlib Require Import QArith ZArith.
From ToS Require Import stdlib.PiBasel.
From ToS Require Import stdlib.PiArchimedes.
From ToS Require Import stdlib.PiGaussCircle.
From ToS Require Import stdlib.PiGaussian.
From ToS Require Import stdlib.PiLp.
From ToS Require Import stdlib.PiFromDistinction.
From ToS Require Import stdlib.PiRandomWalk.

Open Scope Q_scope.

(* ================================================================== *)
(*  ONE VALUE FROM EACH ROUTE                                         *)
(* ================================================================== *)

(** Route 1: Basel (ζ(2) = π²/6) — from PiBasel.v *)
Theorem route_basel : pi_sq_process 5 == 5269#600.
Proof. exact pi_sq_5. Qed.

(** Route 2: Archimedes (inscribed polygons) — from PiArchimedes.v *)
Theorem route_archimedes : archimedes_perim_sq 0 3 == 32.
Proof. exact archimedes_perim_sq_0. Qed.

(** Route 3: Gauss circle (lattice points / R²) — from PiGaussCircle.v *)
Theorem route_gauss_circle : pi_lattice 3 == 29#9.
Proof. exact pi_lattice_3. Qed.

(** Route 4: Lp balls (L₂ = circle) — from PiLp.v *)
Theorem route_lp : lp_lattice_count 2 3 = 29%Z.
Proof. exact l2_count_3. Qed.

(** Route 5: Random walk, P = return_prob K; 1/(K·P²) has the role-limit π (textbook) *)
Theorem route_random_walk : return_prob 3 == 5#16.
Proof. exact return_prob_3. Qed.

(* ================================================================== *)
(*  THE GRAND THEOREM                                                  *)
(* ================================================================== *)

(** Five values, computed and Qed-verified; the Gaussian route is not in the theorem.
    What the number 2 has to do with each of them is an observation, not a theorem:
    - Basel: 1/n² series (quadratic denominators)
    - Archimedes: doubling polygon sides
    - Gauss circle: m² + n² ≤ R² (L₂ norm)
    - Lp: |x|^2 + |y|^2 ≤ R^2 (for p=2 the same count as Gauss circle)
    - Gaussian: e^{-n²} (quadratic exponent)
    - Random walk: binary choice at each step → C(2K,K)/4^K *)

Theorem pi_origins_grand_synthesis :
  pi_sq_process 5 == 5269#600 /\
  archimedes_perim_sq 0 3 == 32 /\
  pi_lattice 3 == 29#9 /\
  lp_lattice_count 2 3 = 29%Z /\
  return_prob 3 == 5#16 /\
  distinction_sides = 2%nat.
Proof.
  split; [|split; [|split; [|split; [|split]]]].
  - exact route_basel.
  - exact route_archimedes.
  - exact route_gauss_circle.
  - exact route_lp.
  - exact route_random_walk.
  - exact distinction_is_binary.
Qed.
