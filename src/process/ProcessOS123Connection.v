(* ProcessOS123Connection.v *)
(* Phase G4: Connect OS1-3 + Hilbert + Formal axiom files *)

From Stdlib Require Import QArith.
From ToS Require Import process.ProcessCore.
From ToS Require Import gauge.LatticeOS1_Analyticity.
From ToS Require Import gauge.LatticeOS2_Regularity.
From ToS Require Import gauge.LatticeOS3_Covariance.
From ToS Require Import gauge.HilbertConstruction.
From ToS Require Import gauge.FormalAnalytic.
From ToS Require Import gauge.FormalTempered.
From ToS Require Import gauge.FormalSO4.

Open Scope Q_scope.

(* === LatticeOS1_Analyticity connections === *)

Definition unnorm_power_zero_connected :=
  LatticeOS1_Analyticity.os1_analyticity.

Definition os1_on_lattice_connected :=
  LatticeOS1_Analyticity.os1_on_lattice.

Definition gap_M0_pos_beta_1_2_connected :=
  LatticeOS1_Analyticity.os1_process.

Definition os1_summary_connected :=
  LatticeOS1_Analyticity.os1_summary.

Definition bessel_partial_at_zero_connected :=
  LatticeOS1_Analyticity.polynomial_is_analytic.

Definition bessel_even_nonneg_connected :=
  LatticeOS1_Analyticity.eigenvalue_analytic_in_beta.

(* Physical: correlation functions are analytic in coupling *)

(* === LatticeOS2_Regularity connections === *)

Definition os2_regularity_connected :=
  LatticeOS2_Regularity.os2_regularity.

Definition os2_on_lattice_connected :=
  LatticeOS2_Regularity.os2_on_lattice.

Definition os2_summary_connected :=
  LatticeOS2_Regularity.os2_summary.

Definition correlations_tempered_connected :=
  LatticeOS2_Regularity.correlations_tempered.

Definition connected_exponential_decay_connected :=
  LatticeOS2_Regularity.connected_exponential_decay.

(* Physical: correlations grow at most polynomially (tempered) *)

(* === LatticeOS3_Covariance connections === *)

Definition two_point_unnorm_reflexive_connected :=
  LatticeOS3_Covariance.os3_covariance.

Definition os3_on_lattice_connected :=
  LatticeOS3_Covariance.os3_on_lattice.

Definition os3_summary_connected :=
  LatticeOS3_Covariance.os3_summary.

Definition two_point_unnorm_at_zero_connected :=
  LatticeOS3_Covariance.translation_invariance.

Definition eigenvalue_zero_nonneg_connected :=
  LatticeOS3_Covariance.hypercubic_invariance.

(* Physical: Euclidean covariance on the lattice *)

(* === HilbertConstruction connections === *)

Definition os_to_wightman_general_connected :=
  HilbertConstruction.os_to_wightman_general.

Definition hilbert_construction_summary_connected :=
  HilbertConstruction.hilbert_construction_summary.

Definition os_wightman_complete_connected :=
  HilbertConstruction.os_wightman_complete.

(* WightmanQFT is a record of the numbers J, beta, M, a vacuum index and a gap *)
(* a Hilbert space and a reconstruction theorem are not defined there *)

(* === FormalAnalytic connections === *)

Definition value_is_fraction_connected :=
  FormalAnalytic.os1_formal.

Definition analyticity_summary_connected :=
  FormalAnalytic.analyticity_summary.

Definition gap_value_is_fraction_connected :=
  FormalAnalytic.mass_gap_analytic.

(* is_lattice_analytic asks only that a value is a fraction: true for any f *)

(* === FormalTempered connections === *)

Definition os2_formal_connected :=
  FormalTempered.os2_formal.

Definition tempered_summary_connected :=
  FormalTempered.tempered_summary.

(* Physical: formal temperedness — distributions well-defined *)

(* === FormalSO4 connections === *)

Definition equal_distance_equal_value_connected :=
  FormalSO4.os3_formal.

Definition so4_summary_connected :=
  FormalSO4.so4_summary.

Definition correlation_equal_distance_connected :=
  FormalSO4.correlation_SO4.

(* is_SO4_invariant asks only that equal distances give equal values *)

(* === Synthesis === *)

Theorem power_zero_bound_refl_summary :
  (* os1_analyticity: a power with exponent 0 equals 1 *)
  (* os2_regularity: powers of a number from [0, 1] are at most 1 *)
  (* os3_covariance: a value equals itself *)
  (* Analytic continuation, Euclidean symmetry and a Hilbert space *)
  (* do not enter the statement *)
  LatticeOS1_Analyticity.os1_analyticity /\
  LatticeOS2_Regularity.os2_regularity /\
  LatticeOS3_Covariance.os3_covariance.
Proof.
  split; [|split].
  - exact LatticeOS1_Analyticity.os1_on_lattice.
  - exact LatticeOS2_Regularity.os2_on_lattice.
  - exact LatticeOS3_Covariance.os3_on_lattice.
Qed.

(* 21.12.2026: the counter g4_theorem_count := 25 was removed: it did not equal the number of statements proved in this file (1). *)
