(* ProcessYMCapstone.v *)
(* Phase 1, File 1: Yang-Mills lattice facts at M = 0, collected in one place *)

From Stdlib Require Import QArith QArith_base Lia.
From Stdlib Require Import Lqa.
From ToS Require Import process.ProcessCore.
From ToS Require Import gauge.YMLevel5Complete.
From ToS Require Import gauge.YMLevel4Complete.
From ToS Require Import gauge.YM3DComplete.
From ToS Require Import gauge.ProofClosure.
From ToS Require Import gauge.TransferMatrixProof.
From ToS Require Import gauge.ExactMassGap.
From ToS Require Import gauge.LatticeOS1_Analyticity.
From ToS Require Import gauge.LatticeOS2_Regularity.
From ToS Require Import gauge.LatticeOS3_Covariance.
From ToS Require Import gauge.ReflectionPositivity.
From ToS Require Import gauge.GapRatio.
From ToS Require Import gauge.LatticeCorrelations.
From ToS Require Import gauge.WightmanReconstruction.
From ToS Require Import gauge.CharacterTransfer.
From ToS Require Import gauge.ContinuumGap.

Open Scope Q_scope.

(* ================================================================== *)
(*  Part I: Seven Named Properties — Direct Import                   *)
(* ================================================================== *)

(** ★ Seven properties named after the Clay requirements, as defined in gauge/ *)
Theorem seven_named_properties_restated :
  os1_analyticity /\ os2_regularity /\ os3_covariance /\
  (forall (f : nat -> Q),
    0 <= weighted_sum_sq f (fun j => transfer_eigenvalue j 1 0) 1) /\
  (forall t beta, 0 < gap_ratio beta -> gap_ratio beta < 1 ->
    0 < connected_two_point 1 t beta) /\
  wightman_axioms_satisfied /\
  (0 < physical_energy 1 1 /\ 0 < physical_energy 1 2).
Proof. exact clay_requirements_complete. Qed.

(** Individual members of that list *)
Theorem two_point_at_0_is_1 : os1_analyticity.
Proof. exact clay_os1. Qed.

Theorem two_point_le_1 : os2_regularity.
Proof. exact clay_os2. Qed.

Theorem two_point_refl : os3_covariance.
Proof. exact clay_os3. Qed.

Theorem clay_mass_gap_imported :
  0 < physical_energy 1 1 /\ 0 < physical_energy 1 2.
Proof. exact clay_mass_gap. Qed.

(* ================================================================== *)
(*  Part II: Nine Named Items — Direct Import                        *)
(* ================================================================== *)

(** ★ The last member of all_nine_gaps_closed: a positive difference *)
Theorem matrix_mass_gap_1_1_0_pos : 0 < matrix_mass_gap 1 1 0.
Proof. exact (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 all_nine_gaps_closed)))))))). Qed.

(** The specific mass gap values *)
Theorem gap_289_384 : matrix_mass_gap 1 1 0 == 289 # 384.
Proof. exact mass_gap_value_beta_1. Qed.

Theorem gap_1_24 : matrix_mass_gap 1 2 0 == 1 # 24.
Proof. exact mass_gap_value_beta_2. Qed.

Theorem gap_positive_1 : 0 < matrix_mass_gap 1 1 0.
Proof. exact mass_gap_positive_beta_1. Qed.

Theorem gap_positive_2 : 0 < matrix_mass_gap 1 2 0.
Proof. exact mass_gap_positive_beta_2. Qed.

(* ================================================================== *)
(*  Part III: Level 4 — Exact RG + Eigenvalues                       *)
(* ================================================================== *)

Theorem level4_eigenvalues :
  0 < transfer_eigenvalue 0 1 0 /\ 0 < transfer_eigenvalue 0 2 0.
Proof. exact step1_eigenvalues_positive. Qed.

Theorem level4_gap :
  0 < gap_M0 1 /\ 0 < gap_M0 2.
Proof. exact step2_lattice_gap_positive. Qed.

Theorem level4_ratio :
  0 < gap_ratio 1 < 1 /\ 0 < gap_ratio 2 < 1.
Proof. exact step3_gap_ratio_bounded. Qed.

Theorem level4_contraction :
  forall r, 0 < r -> r < 1 -> rg_ratio_step r < r.
Proof. exact step4_rg_contraction. Qed.

Theorem level4_mass :
  (forall a, 0 < a -> 0 < physical_mass (gap_ratio 1) a) /\
  (forall a, 0 < a -> 0 < physical_mass (gap_ratio 2) a).
Proof. exact step5_physical_mass_positive. Qed.

(* ================================================================== *)
(*  Part IV: Physical Interpretation                                  *)
(* ================================================================== *)

(** ★ WHAT IS PROVED: ONE DIFFERENCE OF EIGENVALUES *)
(**
   STEPS CARRIED BY THE IMPORTED FILES:
   diagonal matrix with entries t_j, differences of Bessel partial sums
   → difference t₀ − t₁ at M = 0, beta = 1
   → its value 289/384 and its sign.
   A derivation from A = exists to SU(2) is not stated in this file.

   The seven named properties are the members of seven_named_properties_restated.
   The nine named items are the members of all_nine_gaps_closed.
   The value 289/384 is mass_gap_value_beta_1.

   LIMITS OF THE RESULT:
   - os1_analyticity is t_j^0 == 1, os3_covariance is x == x, os2_regularity is t_j^t <= 1 for 0 <= t_j <= 1 (M = 0)
   - Hypercubic ≠ SO(4) (lattice vs continuum)
   - The continuum theory is a horizon
*)

Theorem gap_1_1_0_pos_and_289_384 :
  0 < matrix_mass_gap 1 1 0 /\
  matrix_mass_gap 1 1 0 == 289 # 384.
Proof.
  split.
  - exact mass_gap_positive_beta_1.
  - exact mass_gap_value_beta_1.
Qed.

(** gap_M0 is positive at beta = 1, 2; the dimension is not in the statement *)
Theorem gap_M0_pos_1_2_restated :
  0 < gap_M0 1 /\ 0 < gap_M0 2.
Proof. exact step2_lattice_gap_positive. Qed.

Theorem capstone_summary :
  (* The values 289/384 and 1/24 and their signs *)
  matrix_mass_gap 1 1 0 == 289 # 384 /\
  matrix_mass_gap 1 2 0 == 1 # 24 /\
  0 < matrix_mass_gap 1 1 0 /\
  0 < matrix_mass_gap 1 2 0.
Proof.
  split; [|split; [|split]].
  - exact mass_gap_value_beta_1.
  - exact mass_gap_value_beta_2.
  - exact mass_gap_positive_beta_1.
  - exact mass_gap_positive_beta_2.
Qed.

Definition ym_capstone_count := 18%nat.
