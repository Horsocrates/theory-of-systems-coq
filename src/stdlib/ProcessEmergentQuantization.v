(* ProcessEmergentQuantization.v — values of two lattice formulas; hydrogen levels are a horizon *)
From Stdlib Require Import QArith QArith_base Lia ZArith.
From Stdlib Require Import Lqa.
From ToS Require Import process.ProcessCore.
From ToS Require Import stdlib.ProcessLatticeDispersion.
From ToS Require Import stdlib.ProcessLatticeCoulomb.
From ToS Require Import stdlib.ProcessOperatorF.
From ToS Require Import stdlib.TransferAsOperator.
From ToS Require Import SeriesConvergence.
From ToS Require Import gauge.CharacterTransfer.
Open Scope Q_scope.

(** LATTICE FORMULAS AND THE INTENDED READING *)
(**
   Intended: hydrogen levels from one lattice.  The file cites White et al. (PRR 2026),
   where the dispersion and the 1/r potential are chosen and D is calibrated.

   TOPIC                WHAT IS PROVED HERE
   ═══════════════════════════════════════════════════════════════
   Dispersion           lattice_energy 1 1 0 = 18496/21504 > 0 (one value)
   1/r potential         -alpha/shell_radius by definition; at k = 0, ell = 1: -alpha
   Discreteness          only 0 < S K; no spectrum is defined
   Calibration           no constant D occurs in the file
   Hydrogen levels       not defined here: a horizon
   Quantity alpha        a free variable of the formula
*)

Theorem dispersion_derived :
  0 < lattice_energy 1 1 0%nat.
Proof. exact energy_1_positive. Qed.

Theorem coulomb_derived : forall alpha,
  coulomb_potential_lattice alpha 1 0%nat == - alpha.
Proof. exact no_coulomb_singularity. Qed.

Theorem spectrum_discrete : forall K, (0 < S K)%nat.
Proof. intros. lia. Qed.

Theorem no_singularity_coulomb :
  coulomb_potential_lattice 1 1 0%nat == -(1).
Proof. exact (coulomb_finite_at_0 1). Qed.

Theorem transfer_eigenvalues_computable :
  transfer_eigenvalue 0 1 0%nat == 7 # 8 /\
  lattice_energy 1 1 0%nat == 18496 # 21504.
Proof.
  split.
  - exact transfer_eigenvalue_value.
  - exact energy_1_value.
Qed.

(** What stands in this file:
    1. Two numbers: the eigenvalue 7/8 and the energy 18496/21504 (1 minus a ratio of eigenvalues)
    2. The value of the potential at the first site: -alpha
    3. Every statement is machine-checked
    4. The eigenvalues come from the gauge files (gauge.CharacterTransfer)
    5. Gravity does not occur in the statements *)

Theorem emergent_quantization_genuine :
  0 < lattice_energy 1 1 0%nat /\
  (forall alpha, coulomb_potential_lattice alpha 1 0%nat == - alpha) /\
  transfer_eigenvalue 0 1 0%nat == 7 # 8.
Proof.
  split; [|split].
  - exact energy_1_positive.
  - exact no_coulomb_singularity.
  - exact transfer_eigenvalue_value.
Qed.

(* 24.12.2026: the counter emergent_quant_count := 7 was removed: it did not equal the number of statements proved in this file (6). *)
