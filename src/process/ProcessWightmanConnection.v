(** * ProcessWightmanConnection.v -- Lattice facts under the names W1-W5

    Theory of Systems -- Process Physics (Wave 1, Phase E1)

    Elements: facts named W1-W5, eigenvalue ratios, energies at M = 0
    Roles:    each theorem restates lemmas of the gauge layer
    Rules:    fractions and inequalities; no fields and no space of states
    Status:   complete — the Wightman axioms themselves are a horizon

    STATUS: 18 Qed, 0 Admitted, 0 axioms
    Author: Horsocrates | Date: March 2026
*)

From Stdlib Require Import QArith QArith.Qabs Lia ZArith.
From Stdlib Require Import Lqa.

Open Scope Q_scope.

From ToS Require Import process.ProcessCore.
From ToS Require Import SeriesConvergence.
From ToS Require Import gauge.TransferMatrixProof.
From ToS Require Import gauge.CharacterTransfer.
From ToS Require Import gauge.ExactMassGap.
From ToS Require Import gauge.ReflectionPositivity.
From ToS Require Import gauge.WightmanReconstruction.
From ToS Require Import gauge.SpectralGapCorrect.
From ToS Require Import gauge.CorrelationProof.
From ToS Require Import gauge.ClebschGordan.
From ToS Require Import gauge.GapRatio.
From ToS Require Import gauge.LatticeCorrelations.

(* ================================================================== *)
(*  Part I: Facts under the Names W1-W5                               *)
(* ================================================================== *)

(** W1: every physical_energy j 1 is a fraction, as any rational number is *)
Theorem physical_energy_at_1_is_fraction :
  forall j : nat, exists (num : Z) (den : BinNums.positive), physical_energy j 1 = num # den.
Proof. exact wightman_W1. Qed.

(** W2: for t_0 > 0 the level-1 correlations at M = 0 multiply when the separations add *)
Theorem w2_from_lattice :
  forall J beta t1 t2,
    0 < transfer_eigenvalue 0 beta 0 ->
    full_correlation J t1 1 beta 0 * full_correlation J t2 1 beta 0 ==
    full_correlation J (t1 + t2) 1 beta 0.
Proof. exact wightman_W2. Qed.

(** W3: Spectral condition — E_j >= 0 *)
Theorem w3_from_lattice :
  forall j beta,
    0 < transfer_eigenvalue 0 beta 0 ->
    0 <= transfer_eigenvalue j beta 0 ->
    transfer_eigenvalue j beta 0 <= transfer_eigenvalue 0 beta 0 ->
    0 <= physical_energy j beta.
Proof. exact wightman_W3. Qed.

(** W4: multiplication of rational numbers is commutative *)
Theorem Qmult_comm_restated :
  forall a b : Q, a * b == b * a.
Proof. exact wightman_W4. Qed.

(** W5: gap_M0 = t_0 - t_1 is positive at beta = 1 and 2 *)
Theorem gap_M0_pos_at_1_and_2 :
  0 < gap_M0 1 /\ 0 < gap_M0 2.
Proof. exact wightman_W5. Qed.

(** One statement of five members: W1 and W5 as above; its W2 and W4 are both a * b == b * a, its W3 is 0 < physical_energy 1 1 *)
Theorem wightman_axioms_satisfied_restated : wightman_axioms_satisfied.
Proof. exact wightman_from_os. Qed.

(* ================================================================== *)
(*  Part II: Mass Gap Connection                                      *)
(* ================================================================== *)

(** The energy of level 1 at beta = 1 is positive (first_excited_positive) *)
Theorem wightman_gap_physical :
  0 < physical_energy 1 1.
Proof. exact first_excited_positive. Qed.

(** Ground state energy = 0 (under positivity condition) *)
Theorem wightman_ground_zero :
  forall beta,
  0 < transfer_eigenvalue 0 beta 0 ->
  physical_energy 0%nat beta == 0.
Proof. exact ground_energy_is_zero. Qed.

(** Energy is nonneg (under eigenvalue conditions) *)
Theorem wightman_energy_nonneg :
  forall j beta,
  0 < transfer_eigenvalue 0 beta 0 ->
  0 <= transfer_eigenvalue j beta 0 ->
  transfer_eigenvalue j beta 0 <= transfer_eigenvalue 0 beta 0 ->
  0 <= physical_energy j beta.
Proof. exact energy_nonneg. Qed.

(** Spectral gap at beta=1 is positive *)
Theorem spectral_gap_positive_1 :
  0 < spectral_gap 1 1 0.
Proof. exact gap_pos_1. Qed.

(** Spectral gap at beta=2 is positive *)
Theorem spectral_gap_positive_2 :
  0 < spectral_gap 1 2 0.
Proof. exact gap_pos_2. Qed.

(** Mass gap unified: Wightman + spectral *)
Theorem mass_gap_unified :
  0 < physical_energy 1 1 /\
  0 < spectral_gap 1 1 0 /\
  0 < spectral_gap 1 2 0.
Proof.
  split; [| split].
  - exact first_excited_positive.
  - exact gap_pos_1.
  - exact gap_pos_2.
Qed.

(* ================================================================== *)
(*  Part III: P4 Interpretation                                       *)
(* ================================================================== *)

(** Reading (horizon): a sequence of lattices {K} as a process *)
(** The statements concern M = 0 at beta = 1 and 2, *)
(** or eigenvalues under stated premises *)
(** No parameter K and no sequence of theories occurs in them *)

(** gap_M0 is positive at beta = 1, 2: the same statement as W5 *)
Theorem gap_M0_pos_at_1_and_2_restated :
  0 < gap_M0 1 /\ 0 < gap_M0 2.
Proof. exact vacuum_unique. Qed.

(** Hamiltonian bounded below *)
Theorem hamiltonian_physical :
  forall j beta,
  0 < transfer_eigenvalue 0 beta 0 ->
  0 <= transfer_eigenvalue j beta 0 ->
  transfer_eigenvalue j beta 0 <= transfer_eigenvalue 0 beta 0 ->
  0 <= physical_energy j beta.
Proof. exact energy_nonneg. Qed.

(** Spectral representation: correlation = ratio of transfer matrix entries *)
(** full_correlation J t j beta M = t_j^t / t_0^t  (eigenvalue ratio) *)
Theorem spectral_physical :
  forall J beta M j t_sep,
  0 < dm_entry (transfer_mat J beta M) 0 ->
  full_correlation J t_sep j beta M ==
    Qpow (dm_entry (transfer_mat J beta M) j) t_sep /
    Qpow (dm_entry (transfer_mat J beta M) 0) t_sep.
Proof. exact correlation_is_ratio. Qed.

(** Correlation is bounded: 0 <= C(t) when eigenvalues nonneg *)
Theorem correlation_bounded :
  forall J beta M j t_sep,
  0 <= dm_entry (transfer_mat J beta M) j ->
  0 < dm_entry (transfer_mat J beta M) 0 ->
  0 <= full_correlation J t_sep j beta M.
Proof. exact correlation_nonneg. Qed.

(** Correlation is at most 1 when the eigenvalue ratio is at most 1 *)
Theorem full_correlation_le_1 :
  forall J beta M j t_sep,
  0 <= dm_entry (transfer_mat J beta M) j ->
  dm_entry (transfer_mat J beta M) j <=
    dm_entry (transfer_mat J beta M) 0 ->
  0 < dm_entry (transfer_mat J beta M) 0 ->
  full_correlation J t_sep j beta M <= 1.
Proof. exact correlation_le_1. Qed.

(* ================================================================== *)
(*  Part IV: Summary                                                  *)
(* ================================================================== *)

Theorem wightman_fractions_and_gaps_summary :
  wightman_axioms_satisfied /\
  0 < physical_energy 1 1 /\
  0 < spectral_gap 1 1 0 /\
  0 < spectral_gap 1 2 0.
Proof.
  split; [| split; [| split]].
  - exact wightman_from_os.
  - exact first_excited_positive.
  - exact gap_pos_1.
  - exact gap_pos_2.
Qed.
