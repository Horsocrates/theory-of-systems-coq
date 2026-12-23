(* ProcessMillenniumConnection.v *)
(* Phase G3: Connect Yang-Mills completeness gauge files to process framework *)

From Stdlib Require Import QArith.
From ToS Require Import process.ProcessCore.
From ToS Require Import gauge.YMLevel4Complete.
From ToS Require Import gauge.YMLevel5Complete.
From ToS Require Import gauge.ProofClosure.
From ToS Require Import gauge.MillenniumSynthesis.
From ToS Require Import gauge.YangMillsProcess.
From ToS Require Import gauge.YangMillsCorrected.
From ToS Require Import gauge.YangMillsComplete.
From ToS Require Import gauge.YangMillsFinal.
From ToS Require Import gauge.YangMillsSealed.
From ToS Require Import gauge.YMWallBreach.
From ToS Require Import gauge.WallTheorem.
From ToS Require Import gauge.WallBreachSynthesis.
From ToS Require Import gauge.YM3DComplete.

Open Scope Q_scope.

(* === YMLevel4Complete connections === *)
(* Names of step1 - step5 and of the summary statements of that file *)

Definition step1_eigenvalues_positive_connected :=
  YMLevel4Complete.step1_eigenvalues_positive.

Definition step2_lattice_gap_positive_connected :=
  YMLevel4Complete.step2_lattice_gap_positive.

Definition step3_gap_ratio_bounded_connected :=
  YMLevel4Complete.step3_gap_ratio_bounded.

Definition step4_rg_contraction_connected :=
  YMLevel4Complete.step4_rg_contraction.

Definition step5_physical_mass_positive_connected :=
  YMLevel4Complete.step5_physical_mass_positive.

Definition lattice_gap_beta_1_2_connected :=
  YMLevel4Complete.yang_mills_continuum_mass_gap.

Definition clay_mass_gap_positive_connected :=
  YMLevel4Complete.clay_mass_gap_positive.

Definition clay_reflection_positivity_connected :=
  YMLevel4Complete.clay_reflection_positivity.

Definition gap_M0_double_complement_pos_connected :=
  YMLevel4Complete.clay_cluster_property.

Definition ym_level4_achieved_connected :=
  YMLevel4Complete.ym_level4_achieved.

(* step6 - step10 are not among these names; a continuum limit is not stated *)

(* === YMLevel5Complete connections === *)
(* Names of the statements clay_os1 - clay_os5 *)

Definition two_point_at_zero_connected :=
  YMLevel5Complete.clay_os1.

Definition clay_os2_connected :=
  YMLevel5Complete.clay_os2.

Definition two_point_reflexive_connected :=
  YMLevel5Complete.clay_os3.

Definition clay_os4_connected :=
  YMLevel5Complete.clay_os4.

Definition clay_os5_connected :=
  YMLevel5Complete.clay_os5.

Definition gap_and_qmult_comm_connected :=
  YMLevel5Complete.clay_wightman.

Definition gap_M0_and_ratio_values_connected :=
  YMLevel5Complete.three_millennium_complete.

(* clay_os1: a power with exponent 0 is 1; clay_os3: a value equals itself *)

(* === ProofClosure connections === *)
(* Nine statements of ProofClosure about the diagonal matrix of the model *)

Definition gap1_PROVED_connected :=
  ProofClosure.gap1_diagonal_PROVED.

Definition gap9_PROVED_connected :=
  ProofClosure.gap9_mass_gap_PROVED.

Definition diagonal_matrix_gap_M0_connected :=
  ProofClosure.yang_mills_mass_gap_FINAL.

Definition all_nine_gaps_closed_connected :=
  ProofClosure.all_nine_gaps_closed.

(* Facts of the lattice model at given J, beta, M, not the mass gap problem *)

(* === MillenniumSynthesis connections === *)

Definition level1_lattice_model_connected :=
  MillenniumSynthesis.level1_lattice_model.

Definition millennium_synthesis_connected :=
  MillenniumSynthesis.millennium_synthesis.

(* === YangMillsProcess connections === *)

Definition p4_mass_gap_exists_connected :=
  YangMillsProcess.p4_mass_gap_exists.

Definition p4_mass_gap_beta_1_connected :=
  YangMillsProcess.p4_mass_gap_beta_1.

Definition yang_mills_with_process_connected :=
  YangMillsProcess.yang_mills_with_process.

Definition spectral_gap_universal_connected :=
  YangMillsProcess.spectral_gap_universal.

(* p4_mass_gap_beta_1: a record has_process_mass_gap at beta = 1 *)

(* === YangMillsCorrected connections === *)

Definition yang_mills_CORRECTED_connected :=
  YangMillsCorrected.yang_mills_CORRECTED.

Definition corrected_summary_connected :=
  YangMillsCorrected.corrected_summary.

(* === YangMillsComplete connections === *)

Definition yang_mills_mass_gap_connected :=
  YangMillsComplete.yang_mills_mass_gap.

Definition yang_mills_complete_summary_connected :=
  YangMillsComplete.yang_mills_complete_summary.

(* === YangMillsFinal connections === *)

Definition yang_mills_complete_connected :=
  YangMillsFinal.yang_mills_complete.

(* === YangMillsSealed connections === *)

Definition ym_lattice_os_bundle_connected :=
  YangMillsSealed.ym_lattice_os_bundle.

Definition ym_lattice_os_summary_connected :=
  YangMillsSealed.ym_lattice_os_summary.

(* === YMWallBreach connections === *)

Definition yang_mills_wall_breach_connected :=
  YMWallBreach.yang_mills_wall_breach.

Definition diagonal_and_gap_M0_pos_connected :=
  YMWallBreach.ym_wall_broken.

(* === WallTheorem connections === *)

Definition the_wall_connected :=
  WallTheorem.the_wall.

Definition wall_main_connected :=
  WallTheorem.wall_main.

(* === WallBreachSynthesis connections === *)

Definition wall_breach_complete_connected :=
  WallBreachSynthesis.wall_breach_complete.

Definition corrected_gap_summary_connected :=
  WallBreachSynthesis.breach_main.

(* === YM3DComplete connections === *)

Definition combined_gap_bounds_connected :=
  YM3DComplete.yang_mills_3plus1D_complete.

(* === Synthesis === *)

(* June 2026: the "millennium_fully_connected" doc-theorem was DELETED —
   it proved the literal (13 > 0)%nat with the actual claims living in
   comments (and used lia without importing Lia, so the file never
   recompiled under Rocq 9 until now).  The real connection content is the
   Definition aliases above, each re-exporting a named gauge result. *)

(* 21.12.2026: the counter g3_theorem_count := 35 was removed: it did not equal the number of statements proved in this file (0). *)
