(* ProcessGaugeFullSynthesis.v *)
(* Phase G8: Final synthesis — all gauge/ files connected to process/ *)

From Stdlib Require Import QArith Lia.
From ToS Require Import process.ProcessCore.
From ToS Require Import process.ProcessRGRigorConnection.
From ToS Require Import process.ProcessContinuumGapConnection.
From ToS Require Import process.ProcessMillenniumConnection.
From ToS Require Import process.ProcessOS123Connection.
From ToS Require Import process.ProcessGlobalGapConnection.
From ToS Require Import process.ProcessExactSpectrumConnection.
From ToS Require Import process.ProcessSU2DetailConnection.

Open Scope Q_scope.

(* === G1: RG Rigor === *)
(* 8 modules: NonlinearRG, RGContraction, HigherOrderRG, IrrelevantOperators, *)
(*            LatticeRG, RGFlow, RGConvergence, PerturbationRG *)
(* Statement below: rg_gap 1 > 0 and rg_gap 2 > 0 *)

Definition g1_summary :=
  ProcessRGRigorConnection.rg_gap_pos_at_1_and_2.

(* === G2: Continuum Gap === *)
(* 8 modules: ContinuumGap, ContinuumCharacter, ContinuumCovariance, *)
(*            ContinuumOperator, ContinuumMatrix2D, ContinuumGap2D, *)
(*            ContinuumSynthesis, Continuum3DSynthesis *)
(* Statement below: four given numbers are positive (1/8, 3/4, 15/16, 1/18) *)

Definition g2_summary :=
  ProcessContinuumGapConnection.four_gap_numbers_positive.

(* === G3: Millennium === *)
(* 13 modules: YMLevel4Complete, YMLevel5Complete, ProofClosure, *)
(*             MillenniumSynthesis, YangMillsProcess, YangMillsCorrected, *)
(*             YangMillsComplete, YangMillsFinal, YangMillsSealed, *)
(*             YMWallBreach, WallTheorem, WallBreachSynthesis, YM3DComplete *)
(* Statement below: nine facts about the transfer matrix at a finite cut-off, see ProofClosure.v *)

(* Nov 2026: g3_summary used to alias
   ProcessMillenniumConnection.millennium_fully_connected, which was DELETED
   there in June 2026 as a doc-theorem (it proved the literal (13 > 0)%nat).
   It now re-exports a surviving result with real content and NO assumptions
   (Print Assumptions: Closed under the global context):
   ProofClosure.all_nine_gaps_closed -- the "all 9 proof gaps closed" half of
   the section comment above.  The level 1-4 synthesis
   (ProcessMillenniumConnection.millennium_synthesis_connected) is the other
   candidate, but two of its conjuncts rest on classic, so it is not used here. *)
Definition g3_summary :=
  ProcessMillenniumConnection.all_nine_gaps_closed_connected.

(* === G4: OS1-3 === *)
(* 7 modules: LatticeOS1_Analyticity, LatticeOS2_Regularity, *)
(*            LatticeOS3_Covariance, HilbertConstruction, *)
(*            FormalAnalytic, FormalTempered, FormalSO4 *)
(* Statement below: the three conditions OS1, OS2, OS3 as defined in those modules *)

Definition g4_summary :=
  ProcessOS123Connection.power_zero_bound_refl_summary.

(* === G5: Global Gap === *)
(* 9 modules: SpectralBound, GapBound, GapDecayRate, GlobalMassGap, *)
(*            MassGapBound, MassGapProcess, NonperturbativeGap, *)
(*            TensorGapBound, TridiagonalGap *)
(* Statement below: the one number tensor_gap_3d is positive; beta is not in it *)

Definition g5_summary :=
  ProcessGlobalGapConnection.tensor_gap_number_positive.

(* === G6: Exact Spectrum === *)
(* 6 modules: KDependence, ExactEigenvalues, StripTransfer, *)
(*            StripSpectrum, StripSynthesis, UniversalityClass *)
(* Statement below: 0 < 5/18; spectrum and universality are not in it *)

Definition g6_summary :=
  ProcessExactSpectrumConnection.t3_gap_value_positive.

(* === G7: SU(2) Detail === *)
(* 10 modules: SU2Characters, SU2Group, SU2Lattice, SU2TransferMatrix, *)
(*             SU2Synthesis, ConfinementCorrection, InstantonEnhanced, *)
(*             TopologicalObstruction, PhaseB_Synthesis, GaugeSynthesis *)
(* Statement below: su2_mass_gap beta > 0 for 0 < beta < 8 *)

Definition g7_summary :=
  ProcessSU2DetailConnection.su2_detail_complete.

(* === Full Synthesis === *)

(* NOTE (Nov 2026): eighty_three_positive is a doc-theorem of the same kind
   as the deleted millennium_fully_connected: its formal content is only the
   literal (83 > 0)%nat, the claims are comments.  The real content of this
   file is g1_summary..g7_summary and gauge_mass_gap_chain.  Kept (statement
   untouched; Lia imported so that it compiles under Rocq 9) pending the
   author's decision to delete it as was done in ProcessMillenniumConnection.v. *)
Theorem eighty_three_positive :
  (* The formula below is 83 > 0; the list is not proved by it: *)
  (* G1: rg_gap 1 > 0 and rg_gap 2 > 0 *)
  (* G2: four given numbers are positive *)
  (* G3: nine facts about the transfer matrix, ProofClosure.v *)
  (* G4: OS1-3 as defined in those modules *)
  (* G5: the one number tensor_gap_3d is positive *)
  (* G6: 0 < 5/18 *)
  (* G7: su2_mass_gap beta > 0 for 0 < beta < 8 *)
  (* *)
  (* 61 gauge modules connected through 7 connection files *)
  (* Combined with existing 22 direct connections: *)
  (* 83+ gauge modules accessible from process/ *)
  (* ~2000+ gauge Qed in the derivation chain *)
  (83 > 0)%nat.
Proof. lia. Qed.

Theorem gauge_mass_gap_chain :
  (* The statement is the three inequalities below: *)
  (* rg_gap at 1 and at 2, su2_mass_gap for 0 < beta < 8. *)
  (* The OS conditions are in other files; continuum limit, *)
  (* physical mass, reconstruction and QFT remain a horizon. *)
  0 < LatticeRG.rg_gap 1 /\
  0 < LatticeRG.rg_gap 2 /\
  (forall beta : Q, 0 < beta -> beta < 8 ->
    0 < SU2TransferMatrix.su2_mass_gap beta).
Proof.
  split; [|split].
  - exact LatticeRG.rg_gap_positive_1.
  - exact LatticeRG.rg_gap_positive_2.
  - exact SU2TransferMatrix.su2_mass_gap_positive.
Qed.

(* 21.12.2026: the counter g8_theorem_count := 10 was removed: it did not equal the number of statements proved in this file (2). *)
Definition total_gauge_connection_count := 210%nat.
