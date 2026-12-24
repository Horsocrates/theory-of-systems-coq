(** * DeeperPhysicsSynthesis.v -- Numerical facts from four files side by side
    Elements: error correction, ionization, general relativity, cosmology
    Roles:    all four read as modes on finite graphs (intended; not proved)
    Rules:    one root → four branches (intended); in the file: numerical facts
    STATUS:   8 Qed, 0 Admitted, 0 axioms
    Author:   Horsocrates | Date: April 2026

    FOUR GROUPS OF NUMERICAL FACTS; ONE ROOT IS A READING.
    B1. Error Correction = mode protection via boundary overlap + code distance
    B2. Ionization = bound/free classification via sign of effective energy
    B3. Curvature = degree deviation from average (read as General Relativity)
    B4. Cosmology = expanding graph with matter dilution + vacuum dominance
    The four imported files share no common graph and no common modes.
*)

From Stdlib Require Import QArith Qabs Lia ZArith List PeanoNat.
From Stdlib Require Import Lqa.
Import ListNotations.
Open Scope Q_scope.

From ToS Require Import error_correction.ModeProtection.
From ToS Require Import ionization.CoulombOnGraph.
From ToS Require Import gravity.CurvatureFromGraph.
From ToS Require Import cosmology_ext.ExpandingGraph.

(* ================================================================ *)
(*  BRANCH 1: ERROR CORRECTION                                      *)
(* ================================================================ *)

Theorem branch1_error_correction :
  (* Low modes more protected than high modes *)
  boundary_overlap 1 8 < boundary_overlap 7 8 /\
  (* Rate + distance/N = 1 *)
  code_rate 3 8 + distance_as_Q 3 8 == 1.
Proof.
  split.
  - exact low_modes_protected.
  - exact rate_distance_tradeoff.
Qed.

(* ================================================================ *)
(*  BRANCH 2: IONIZATION                                             *)
(* ================================================================ *)

Theorem branch2_ionization :
  (* Ground state is bound *)
  nth_energy 0%nat < 0 /\
  (* The next value of the typed-in list is positive *)
  nth_energy 1%nat > 0 /\
  (* Exactly 1 bound state *)
  n_bound = 1%nat /\
  (* Ionization energy = 1/2 *)
  ionization_energy == 1 # 2.
Proof.
  split. { exact ground_state_negative. }
  split. { exact excited_positive. }
  split. { exact n_bound_is_1. }
  exact ionization_energy_half.
Qed.

(* ================================================================ *)
(*  BRANCH 3: GENERAL RELATIVITY                                    *)
(* ================================================================ *)

Theorem branch3_general_relativity :
  (* Equal degrees 2, 2, 2, 2: the deviations sum to 0 *)
  scalar_curvature (curvatures cycle4_degrees (avg_degree cycle4_degrees 4%nat)) == 0 /\
  (* Degree 3 is above the average 9/4 of the list 3, 2, 2, 2 *)
  curvature_at 3 (avg_degree dense_degrees 4%nat) > 0 /\
  (* Deviations from the average sum to 0, as for any list *)
  scalar_curvature (curvatures dense_degrees (avg_degree dense_degrees 4%nat)) == 0.
Proof.
  split. { exact total_curvature_zero_cycle4. }
  split. { exact mass_creates_curvature. }
  exact total_curvature_zero_dense.
Qed.

(* ================================================================ *)
(*  BRANCH 4: COSMOLOGY                                              *)
(* ================================================================ *)

Theorem branch4_cosmology :
  (* Expansion positive *)
  hubble 100%nat 110%nat > 0 /\
  (* Matter dilutes *)
  matter_density_cosm 10%nat 100%nat > matter_density_cosm 10%nat 200%nat /\
  (* 10/100 < 1/2 (read: dark energy dominates late) *)
  matter_density_cosm 10%nat 100%nat < vacuum_density_cosm /\
  (* 10/2 > 1/2 (read: matter dominates early) *)
  matter_density_cosm 10%nat 2%nat > vacuum_density_cosm.
Proof.
  split. { exact expansion_positive. }
  split. { exact matter_dilutes. }
  split. { exact dark_energy_dominates_late. }
  exact matter_dominates_early.
Qed.

(* ================================================================ *)
(*  THEOREM 5: Four facts, one from each file                       *)
(* ================================================================ *)

Theorem four_directions_connected :
  (* EC: mode protection *)
  boundary_overlap 1 8 < boundary_overlap 7 8 /\
  (* Ionization: bound states *)
  nth_energy 0%nat < 0 /\
  (* GR: curvature from degree *)
  curvature_at 3 (avg_degree dense_degrees 4%nat) > 0 /\
  (* Cosmology: expansion *)
  hubble 100%nat 110%nat > 0.
Proof.
  split. { exact low_modes_protected. }
  split. { exact ground_state_negative. }
  split. { exact mass_creates_curvature. }
  exact expansion_positive.
Qed.

(* ================================================================ *)
(*  THEOREM 6: Four more values                                     *)
(* ================================================================ *)

Theorem full_physics_tree :
  (* Names defined in the four files (there is no common graph):
     EC: boundary_overlap, code_distance, code_rate, distance_as_Q
     Ionization: effective_energies_4, nth_energy, n_bound, ionization_energy, coulomb_potential
     GR: avg_degree, curvature_at, curvatures, scalar_curvature
     Cosmology: hubble, matter_density_cosm, vacuum_density_cosm, total_density_cosm
     Each group is defined separately over Q. *)
  boundary_overlap 0 8 == 0 /\
  n_bound = 1%nat /\
  avg_degree cycle4_degrees 4%nat == 2 /\
  vacuum_density_cosm == 1 # 2.
Proof.
  split. { exact zero_overlap. }
  split. { exact n_bound_is_1. }
  split. { exact avg_degree_regular. }
  exact vacuum_constant.
Qed.

(* ================================================================ *)
(*  THEOREM 7: One value from each file                             *)
(* ================================================================ *)

Theorem project_total :
  (* Each branch has a synthesis theorem *)
  (boundary_overlap 1 8 < boundary_overlap 7 8) /\
  (ionization_energy == 1 # 2) /\
  (scalar_curvature (curvatures dense_degrees (avg_degree dense_degrees 4%nat)) == 0) /\
  (hubble 100%nat 110%nat == 1 # 10).
Proof.
  split. { exact low_modes_protected. }
  split. { exact ionization_energy_half. }
  split. { exact total_curvature_zero_dense. }
  exact hubble_concrete.
Qed.

(* ================================================================ *)
(*  GRAND SYNTHESIS                                                  *)
(* ================================================================ *)

Theorem deeper_physics_grand_synthesis :
  (* Branch 1: Error correction from modes *)
  boundary_overlap 1 8 < boundary_overlap 7 8 /\
  code_rate 3 8 + distance_as_Q 3 8 == 1 /\
  (* Branch 2: Ionization from graph Coulomb *)
  nth_energy 0%nat < 0 /\
  ionization_energy == 1 # 2 /\
  (* Branch 3: GR from degree deviation *)
  curvature_at 3 (avg_degree dense_degrees 4%nat) > 0 /\
  scalar_curvature (curvatures dense_degrees (avg_degree dense_degrees 4%nat)) == 0 /\
  (* Branch 4: Cosmology from expansion *)
  hubble 100%nat 110%nat > 0 /\
  matter_density_cosm 10%nat 2%nat > vacuum_density_cosm.
Proof.
  split. { exact low_modes_protected. }
  split. { exact rate_distance_tradeoff. }
  split. { exact ground_state_negative. }
  split. { exact ionization_energy_half. }
  split. { exact mass_creates_curvature. }
  split. { exact total_curvature_zero_dense. }
  split. { exact expansion_positive. }
  exact matter_dominates_early.
Qed.
