(* ProcessSynthesisCleanup3.v — Close True in Lorentzian/Step8/Step11/PathB *)
From Stdlib Require Import QArith QArith_base Lia.
From Stdlib Require Import Lqa.
Open Scope Q_scope.

From ToS Require Import stdlib.TheoremBundle.
From ToS Require Import stdlib.OS1Closure.
From ToS Require Import stdlib.OS2Closure.
From ToS Require Import stdlib.OS3Closure.
From ToS Require Import gauge.CharacterTransfer.
From ToS Require Import gauge.TransferMatrixProof.
From ToS Require Import gauge.ProofClosure.
From ToS Require Import process.ProcessPhysicalSigma.
From ToS Require Import process.ProcessWeinbergAngle.
From ToS Require Import process.ProcessSpacetime.
From ToS Require Import process.ProcessRegge.

(** LorentzianSynthesis: two conditions on the empty lattice *)
Theorem synth_empty_lattice_reversibility :
  space_reversible empty_stlattice /\ time_irreversible empty_stlattice.
Proof.
  split; [exact bundle_space_reversible_empty | exact bundle_time_irreversible_empty].
Qed.

(** Step8Synthesis: one value of matrix_mass_gap, the difference of two diagonal entries *)
Theorem synth_step8_gap : matrix_mass_gap 1 1 0 == 289 # 384.
Proof. exact bundle_gap_value. Qed.

(** Step11Synthesis: two exact values *)
(** Weinberg angle *)
Theorem synth_step11_weinberg : sin2_weinberg r_physical == 3 # 13.
Proof. exact bundle_weinberg. Qed.

(** Bessel ratio from which the string tension is computed *)
Theorem synth_step11_sigma : I1_partial 1 1 / I0_partial 1 1 == 9 # 20.
Proof. exact bundle_I1_I0_ratio_b1. Qed.

(** PathBSynthesis: deficit angle flat *)
Theorem synth_pathb_deficit : deficit_angle 6 == 0.
Proof. exact bundle_deficit_flat. Qed.

(** Three OS-type facts for simple models; lattice model: stdlib/GaugeOSClosure.v *)
Theorem synth_os_simple_models_summary :
  os1_small_facts /\ os2_toy_facts /\ os3_toy_facts.
Proof.
  split; [|split].
  - exact os1_small_facts_hold.
  - exact os2_toy_facts_hold.
  - exact os3_toy_facts_hold.
Qed.

(* 24.12.2026: the counter synth_cleanup3_count := 7 was removed: it did not equal the number of statements proved in this file (6). *)
