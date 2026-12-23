(* ProcessContinuumGapConnection.v *)
(* Phase G2: Connect continuum limit gauge files to process framework *)
(* Imports: ContinuumGap, ContinuumCharacter, ContinuumCovariance, *)
(*          ContinuumOperator, ContinuumMatrix2D, ContinuumGap2D, *)
(*          ContinuumSynthesis, Continuum3DSynthesis *)

From Stdlib Require Import QArith.
From ToS Require Import process.ProcessCore.
From ToS Require Import gauge.ContinuumGap.
From ToS Require Import gauge.ContinuumCharacter.
From ToS Require Import gauge.ContinuumCovariance.
From ToS Require Import gauge.ContinuumOperator.
From ToS Require Import gauge.ContinuumMatrix2D.
From ToS Require Import gauge.ContinuumGap2D.
From ToS Require Import gauge.ContinuumSynthesis.
From ToS Require Import gauge.Continuum3DSynthesis.

Open Scope Q_scope.

(* === ContinuumGap connections === *)
(* Physical mass is positive at every lattice spacing a > 0 *)

Definition continuum_mass_gap_3d_connected :=
  ContinuumGap.continuum_mass_gap_3d.

Definition continuum_mass_gap_exists_connected :=
  ContinuumGap.continuum_mass_gap_exists.

Definition p4_mass_gap_statement_connected :=
  ContinuumGap.p4_mass_gap_statement.

Definition physical_mass_positive_connected :=
  ContinuumGap.physical_mass_positive.

Definition mass_from_gap_connected :=
  ContinuumGap.mass_from_gap.

Definition continuum_gap_summary_connected :=
  ContinuumGap.continuum_gap_summary.

(* Proved there: positive at every a > 0 and after any number of RG steps; no limit a→0 *)

(* === ContinuumCharacter connections === *)
(* Character-based gap analysis across dimensions *)

Definition physical_gap_connected :=
  ContinuumCharacter.physical_gap.

Definition physical_gap_positive_1_connected :=
  ContinuumCharacter.physical_gap_positive_1.

Definition physical_gap_positive_2_connected :=
  ContinuumCharacter.physical_gap_positive_2.

Definition enhanced_gap_connected :=
  ContinuumCharacter.enhanced_gap.

Definition wall_breach_verified_connected :=
  ContinuumCharacter.wall_breach_verified.

Definition continuum_character_summary_connected :=
  ContinuumCharacter.continuum_character_summary.

(* Physical: gap enhanced in higher dimensions *)

(* === ContinuumCovariance connections === *)
(* Bound on so4_violation at large beta (reading: Euclidean covariance) *)

Definition so4_restored_at_fixed_point_connected :=
  ContinuumCovariance.so4_restored_at_fixed_point.

Definition all_os_in_continuum_connected :=
  ContinuumCovariance.all_os_in_continuum.

Definition continuum_mass_gap_positive_connected :=
  ContinuumCovariance.continuum_mass_gap_positive.

Definition continuum_covariance_summary_connected :=
  ContinuumCovariance.continuum_covariance_summary.

(* Proved there: so4_violation beta < 1/40 for beta >= 42 (reading: SO(4) restored) *)
(* all_os_in_continuum: five facts named after OS1-OS5; no continuum theory in them *)

(* === ContinuumOperator connections === *)
(* Continuum transfer matrix structure *)

Definition cont_matrix_trace_connected :=
  ContinuumOperator.cont_matrix_trace.

Definition operator_rank_le_3_connected :=
  ContinuumOperator.operator_rank_le_3.

Definition continuum_operator_main_connected :=
  ContinuumOperator.continuum_operator_main.

(* Proved there: the trace of the 3×3 matrix equals 1; the rank is not stated *)

(* === ContinuumMatrix2D connections === *)
(* 2D continuum matrix properties *)

Definition n_trace_value_connected :=
  ContinuumMatrix2D.n_trace_value.

Definition trace_reduction_connected :=
  ContinuumMatrix2D.trace_reduction.

Definition ground_state_enhanced_connected :=
  ContinuumMatrix2D.ground_state_enhanced.

Definition continuum_matrix_2d_main_connected :=
  ContinuumMatrix2D.continuum_matrix_2d_main.

(* Physical: 2D enhancement of gap in continuum *)

(* === ContinuumGap2D connections === *)
(* Dimension ladder in continuum *)

Definition dim_ladder_step1_connected :=
  ContinuumGap2D.dim_ladder_step1.

Definition enhancement_factor_connected :=
  ContinuumGap2D.enhancement_factor.

Definition the_2d_continuum_story_connected :=
  ContinuumGap2D.the_2d_continuum_story.

Definition continuum_gap_2d_main_connected :=
  ContinuumGap2D.continuum_gap_2d_main.

(* Physical: gap persists across dimensional ladder *)

(* === ContinuumSynthesis connections === *)
(* Complete continuum synthesis *)

Definition continuum_mass_gap_synth_connected :=
  ContinuumSynthesis.continuum_mass_gap.

Definition what_we_proved_connected :=
  ContinuumSynthesis.what_we_proved.

(* === Continuum3DSynthesis connections === *)
(* 3+1D continuum limit *)

Definition continuum_1d_gap_connected :=
  Continuum3DSynthesis.continuum_1d_gap.

Definition continuum_2d_gap_connected :=
  Continuum3DSynthesis.continuum_2d_gap.

Definition continuum_3d_gap_connected :=
  Continuum3DSynthesis.continuum_3d_gap.

Definition all_gaps_positive_connected :=
  Continuum3DSynthesis.all_gaps_positive.

Definition continuum_3d_main_connected :=
  Continuum3DSynthesis.continuum_3d_main.

(* Proved there: the gap values chosen for 1D, 2D, 3D are positive numbers *)
(* The limit a→0 is not stated; persistence of the gap in it is a reading *)

(* === Synthesis === *)

Theorem continuum_gap_complete :
  (* 8 continuum gauge modules connected *)
  (* Four positive numbers: 1/8 and the 2D, 3D and tensor gap values *)
  0 < 1 # 8 /\
  0 < Gap2D.mass_gap_2d_at_8 /\
  0 < Gap3D.mass_gap_3d_at_8 /\
  0 < TensorGapBound.tensor_gap_3d.
Proof. exact Continuum3DSynthesis.all_gaps_positive. Qed.

(* 21.12.2026: the counter g2_theorem_count := 30 was removed: it did not equal the number of statements proved in this file (1). *)
