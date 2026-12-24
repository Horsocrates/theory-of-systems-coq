(* ProcessStepASynthesis.v *)
(* Step A, File 5: Complete synthesis *)

From Stdlib Require Import QArith QArith_base Lia.
From Stdlib Require Import Lqa.
From ToS Require Import process.ProcessCore.
From ToS Require Import process.ProcessPlaquette.
From ToS Require Import process.ProcessPlaquetteCurve.
From ToS Require Import process.ProcessPlaquetteExtended.
From ToS Require Import process.ProcessSpecificHeat.
From ToS Require Import process.ProcessPolyakovLoop.
From ToS Require Import process.ProcessWMassRatio.
From ToS Require Import process.ProcessMWOneLoop.
From ToS Require Import process.ProcessWeinbergAngle.

Open Scope Q_scope.

(** ★★★ STEP A SYNTHESIS ★★★ *)
(**
   VALUES added in Step A (exact fractions with decimal readings):
   1. plaquette(beta=0.5, M=2) = 3169/13068 = 0.2425
   2. plaquette(beta=1, M=3)   = 10417/23336 = 0.44639
   3. plaquette(beta=5, M=3)   = 418205/438632 = 0.9534
   4. C(beta=2)                = 216296/312120 = 0.693     (thermodynamic)
   5. L(beta=1, N_t=2)         = 47089/236196 = 0.199     (Polyakov)
   6. L(beta=1, N_t=3)         = 10218313/114791256        (Polyakov)
   7. m_W^2/m_Z^2 (1-loop)    = 1459460/1880736 = 0.7760

   ACCURACY against the full series or experiment is not stated here.

   MASS RATIO:
   m_W^2/m_Z^2 from 10/13 (tree) to 0.7760 (1-loop)
   Input numbers: r=3/10, 1/137, 14/3, 22/7 (ProcessMWOneLoop.v)
*)

(** Six plaquette values *)
Theorem plaquette_complete :
  plaquette (1#2) 2 == 3169 # 13068 /\
  plaquette 1 2 == 217 # 486 /\
  plaquette 1 3 == 10417 # 23336 /\
  plaquette 2 2 == 19 # 27 /\
  plaquette 3 2 == 489 # 578 /\
  plaquette 5 3 == 418205 # 438632.
Proof.
  split; [|split; [|split; [|split; [|split]]]].
  - exact plaquette_b05_M2.
  - exact plaquette_b1_M2.
  - exact plaquette_b1_M3.
  - exact plaquette_b2_M2.
  - exact plaquette_b3_M2.
  - exact plaquette_b5_M3.
Qed.

(** Powers of one plaquette decrease over N_t = 1, 2, 3 *)
Theorem polyakov_loop_decreases_1_2_3 :
  polyakov_loop 1 2 2 < polyakov_loop 1 2 1 /\
  polyakov_loop 1 2 3 < polyakov_loop 1 2 2.
Proof.
  split.
  - exact polyakov_decay_b1.
  - exact polyakov_decay_b1_23.
Qed.

(** Mass ratio 1-loop *)
Theorem mass_ratio_improved :
  mW_sq_over_mZ_sq == 10 # 13 /\
  mW_sq_over_mZ_sq < mW_mZ_corrected /\
  mW_mZ_corrected < 1.
Proof.
  split; [|split].
  - exact mW_mZ_ratio.
  - exact correction_improves.
  - exact corrected_lt_1.
Qed.

(** Two positive numbers: C_beta_2 and dP_at_2 *)
Theorem C_and_dP_at_2_positive :
  0 < C_beta_2 /\ 0 < dP_at_2.
Proof. exact specific_heat_positive. Qed.

(** PLAN OF THE CHAIN (a reading, not a statement of this file) *)
(**
   A = exists
   → L1-L5 logic
   → P1-P4 principles
   → E/R/R gauge symmetry
   → SU(2) lattice action
   → Transfer matrix T
   → Bessel eigenvalues I_n(beta)
   → Plaquette <P> = I_1/I_0
   → exact values at beta = 1/2, 1, 2, 3, 5 (plaquette_complete)
   → sigma = -ln(<P>) (string tension)
   → sin^2(theta) = 3/13 (Weinberg angle, for the chosen r = 3/10)
   → m_W^2/m_Z^2 = 10/13 → 0.7760 (1-loop)
   → L decreases over N_t = 1, 2, 3
   → C(beta=2) > 0 (thermodynamics)

   Input numbers: 3/10, 1/137, 14/3, 22/7.
   Machine-checked over Q: the fractions above. Zero Admitted.
*)

Theorem step_a_complete :
  plaquette 1 2 == 217 # 486 /\
  mW_sq_over_mZ_sq == 10 # 13 /\
  sin2_weinberg r_physical == 3 # 13 /\
  0 < C_beta_2.
Proof.
  split; [|split; [|split]].
  - exact plaquette_b1_M2.
  - exact mW_mZ_ratio.
  - exact sin2_physical.
  - exact C_beta_2_positive.
Qed.

(* 24.12.2026: the counter step_a_count := 8 was removed: it did not equal the number of statements proved in this file (5). *)
