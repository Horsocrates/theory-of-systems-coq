(** * HolographicSynthesis.v — Values around the holographic principle, side by side
    Elements: definitions from the Boundary, Entropy, Bound, Kac modules
    Roles:    intended: distinction, boundary, entropy, bound, lattice as steps of one chain
    Rules:    in the file: values of definitions; one inequality for M = 1 (not saturation)
    Status:   complete
    STATUS: 7 Qed, 0 Admitted, 0 axioms
    Author: Horsocrates | Date: March 2026
*)

From Stdlib Require Import QArith QArith_base Lia.
From Stdlib Require Import Lqa.
From ToS Require Import stdlib.DistinctionAsBoundary.
From ToS Require Import stdlib.HolographicEntropy.
From ToS Require Import stdlib.HolographicBound.
From ToS Require Import stdlib.HolographicKac.
Open Scope Q_scope.

(* ================================================================== *)
(*  Part I: The Holographic Chain                                      *)
(* ================================================================== *)

(** Step 1: boundary_dim n is defined as n - 1. *)
Theorem chain_step1_boundary :
  boundary_dim 4%nat = 3%nat /\ boundary_dim 3%nat = 2%nat.
Proof. split; reflexivity. Qed.

(** Step 2: The typed-in factor 4 equals 2 * 2 (an equality of numbers). *)
Theorem chain_step2_four_from_binary :
  sphere_area_coefficient == inject_Z (Z.of_nat (2 * 2)%nat).
Proof. exact area_law_factor_eq_2x2. Qed.

(** Step 3: Entropy = Area / Planck area, with Planck area = 4G = 1/25. *)
Theorem chain_step3_entropy :
  four_G_newton == 1 # 25 /\ bekenstein_entropy 1 == 25.
Proof.
  split.
  - exact four_G_newton_value.
  - exact entropy_unit_sphere.
Qed.

(** Step 4: Black holes satisfy the holographic bound (concrete M=1). *)
Theorem chain_step4_saturation :
  satisfies_holographic_bound (bh_entropy 1) (bh_horizon_area 1).
Proof. exact bh_bound_M1. Qed.

(** Step 5: On the 3 x 3 lattice 8 sites are on the boundary, 1 is inside. *)
Theorem chain_step5_lattice :
  (interior_sites 3%nat < boundary_sites 3%nat)%nat /\
  (boundary_sites 3%nat + interior_sites 3%nat = total_sites 3%nat)%nat.
Proof.
  split.
  - exact boundary_dominates_small.
  - reflexivity.
Qed.

(* ================================================================== *)
(*  Part II: Grand Synthesis                                            *)
(* ================================================================== *)

(** What is collected below (values of definitions):
    1. boundary_dim 4 = 3 (defined as n - 1)
    2. info_per_distinction = 1 (defined)
    3. 4G = 1/25 for the typed-in G = 1/100
    4. bh_entropy at masses 1 and 2, in order
    5. interior against boundary sites of the 3 x 3 lattice
    The holographic principle itself is not derived. *)
Theorem holographic_grand_synthesis :
  (* Boundary is codimension 1 *)
  boundary_dim 4%nat = 3%nat /\
  (* 1 bit per distinction *)
  info_per_distinction == 1 /\
  (* Planck area from G *)
  four_G_newton == 1 # 25 /\
  (* BH entropy grows with mass *)
  bh_entropy 1 < bh_entropy 2 /\
  (* Lattice boundary dominates *)
  (interior_sites 3%nat < boundary_sites 3%nat)%nat.
Proof.
  split. { reflexivity. }
  split. { unfold info_per_distinction. reflexivity. }
  split. { exact four_G_newton_value. }
  split. { exact bh_entropy_M1_lt_M2. }
  exact boundary_dominates_small.
Qed.

(** Two definitions unfolded for every n: entropy_from_area is the identity,
    and bekenstein_entropy (n * 4G) = n.  Intended reading:
    information is counted on boundaries. *)
Theorem information_on_boundaries :
  forall (n : nat),
  entropy_from_area (boundary_area n) == boundary_area n /\
  bekenstein_entropy (inject_Z (Z.of_nat n) * four_G_newton) == inject_Z (Z.of_nat n).
Proof.
  intros n. split.
  - apply entropy_identity.
  - apply entropy_counts_cells.
Qed.
