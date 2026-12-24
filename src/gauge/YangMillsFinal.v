(* ========================================================================= *)
(*        YANG-MILLS FINAL SYNTHESIS — Facts about the lattice models        *)
(*                                                                           *)
(*  Positive and negative results on the SU(2) lattice models side by side.  *)
(*  Levels 1-8 of the gauge theory chain + the first-terms gap:              *)
(*    L1: SU(2) lattice, L2: Taylor corrections, L3: Gaussian RG,            *)
(*    L4: Nonlinear RG, L5: Exact RG process, L6: Gap decay rate,            *)
(*    L7: Wall theorem, L8: P4 reading (positive at every stage),            *)
(*    L9: |1 - β²/4 + β⁴/384| > 0 for every rational β > 0.                  *)
(*                                                                           *)
(*  L9 (SpectralGapCorrect.v): the roots β² = 48 ± √1920 are irrational.     *)
(*  Near the root β = 2.045... the value is as small as one likes, so        *)
(*  there is no common lower bound; the mass gap of the theory: horizon.     *)
(*                                                                           *)
(*  STATUS: 8 Qed, 0 Admitted                                                *)
(*  Author: Horsocrates | Date: March 2026                                   *)
(* ========================================================================= *)

From Stdlib Require Import QArith QArith.Qabs Lia ZArith.
From Stdlib Require Import Lqa.
Open Scope Q_scope.

From ToS Require Import CauchyReal.
From ToS Require Import FixedPoint.
From ToS Require Import gauge.TransferMatrix.
From ToS Require Import gauge.SU2TransferMatrix.
From ToS Require Import algebra.SU2Group.
From ToS Require Import gauge.StrongCoupling.
From ToS Require Import gauge.RGFlow.
From ToS Require Import gauge.SU2Synthesis.
From ToS Require Import gauge.HigherOrderRG.
From ToS Require Import gauge.PerturbationRG.
From ToS Require Import gauge.MassGapBound.
From ToS Require Import gauge.NonlinearRG.
From ToS Require Import gauge.ExtendedInterval.
From ToS Require Import gauge.LargerLattice.
From ToS Require Import gauge.GapMatching.
From ToS Require Import gauge.ExactRGProcess.
From ToS Require Import gauge.NonperturbativeGap.
From ToS Require Import gauge.MillenniumSynthesis.
From ToS Require Import gauge.GapDecayRate.
From ToS Require Import gauge.ConfinementCorrection.
From ToS Require Import gauge.TopologicalObstruction.
From ToS Require Import gauge.WallTheorem.
From ToS Require Import gauge.SpectralGapCorrect.

(* ========================================================================= *)
(*  PART I: Positive results                                                  *)
(* ========================================================================= *)

(** All positive results proved *)
Theorem positive_results :
  (* 1. Quaternion multiplication is not commutative *)
  (exists p q, ~ qeq (qmul p q) (qmul q p)) /\
  (* 2. Mass gap > 0 for β ∈ (0,8) *)
  (forall beta, 0 < beta -> beta < 8 -> 0 < su2_mass_gap beta) /\
  (* 3. RG contraction *)
  is_contraction rg_map_quadratic (3#2) 4 (16#25) /\
  (* 4. RG fixed point *)
  rg_map_quadratic 3 == 3 /\
  (* 5. All orbits Cauchy *)
  (forall beta, 0 < beta -> is_cauchy (iterate rg_map_quadratic beta)) /\
  (* 6. Exact RG process Cauchy *)
  (forall K beta, 0 < beta -> beta < 8 ->
    is_cauchy (exact_rg_orbit K beta)) /\
  (* 7. Gap positive at every finite stage *)
  (forall beta (k : nat), 0 < beta -> beta < 8 -> 0 < su2_gap_at_k beta k) /\
  (* 8. String tension σ > 0 *)
  (forall beta, 0 < beta -> 0 < string_tension beta).
Proof.
  split; [exact qmul_noncommutative |].
  split; [exact su2_mass_gap_positive |].
  split; [exact rg_quad_contraction_4 |].
  split; [exact rg_quadratic_at_3 |].
  split; [exact orbit_cauchy_all |].
  split; [exact unconditional_cauchy |].
  split; [exact su2_gap_positive_all_k |].
  exact string_tension_positive.
Qed.

(* ========================================================================= *)
(*  PART II: Negative results                                                 *)
(* ========================================================================= *)

(** All negative/obstruction results *)
Theorem negative_results :
  (* 1. Gap vanishes along orbit *)
  (forall beta eps, 0 < beta -> beta < 8 -> 0 < eps ->
    exists k : nat, su2_gap_at_k beta k < eps) /\
  (* 2. No RG-compatible correction *)
  (forall beta m, 0 < beta -> beta < 8 -> 0 < m ->
    ~ exists delta, rg_compatible beta delta /\ preserves_gap delta m) /\
  (* 3. Tension-gap paradox *)
  (0 < string_tension 8 /\ su2_mass_gap 8 == 0) /\
  (* 4. Coupling grows (not asymptotic freedom) *)
  (forall beta (k : nat), 0 < beta -> beta < 8 ->
    beta_k beta k <= beta_k beta (S k)).
Proof.
  split; [exact su2_gap_vanishes |].
  split; [exact no_compatible_gap |].
  split; [exact tension_gap_paradox |].
  exact beta_k_increasing.
Qed.

(* ========================================================================= *)
(*  PART III: Resolution                                                      *)
(* ========================================================================= *)

(** Resolution paths *)
Theorem resolution_paths :
  (* The gap is positive at every stage (the P4 reading) *)
  (forall beta (k : nat), 0 < beta -> beta < 8 -> 0 < su2_gap_at_k beta k) /\
  (* Gap vanishes in continuum limit *)
  (forall beta eps, 0 < beta -> beta < 8 -> 0 < eps ->
    exists k : nat, su2_gap_at_k beta k < eps) /\
  (* No RG-compatible correction preserves gap *)
  (forall beta m, 0 < beta -> beta < 8 -> 0 < m ->
    ~ exists delta, rg_compatible beta delta /\ preserves_gap delta m).
Proof.
  split; [exact su2_gap_positive_all_k |].
  split; [exact su2_gap_vanishes |].
  exact no_compatible_gap.
Qed.

(** P4 resolution *)
Theorem p4_resolution :
  (* The P4 reading takes positivity at every stage as the mass gap; *)
  (* this positivity is what is proved for the model *)
  (forall beta (k : nat), 0 < beta -> beta < 8 -> 0 < su2_gap_at_k beta k) /\
  (* RG process is Cauchy *)
  (forall K beta, 0 < beta -> beta < 8 ->
    is_cauchy (exact_rg_orbit K beta)) /\
  (* Gap matching preserves gap *)
  (forall K (k : nat) beta,
    mass_gap_2x2 (exact_rg K k beta) == gap_lower_N K (Nat.pow 2 k) beta).
Proof.
  split; [exact su2_gap_positive_all_k |].
  split; [exact unconditional_cauchy |].
  exact gap_matching_preserves_gap.
Qed.

(** What remains open *)
Theorem what_remains_open :
  (* From SpectralGapCorrect.v: |1 - β²/4 + β⁴/384| > 0 for rational β, *)
  (* since its roots are irrational (48 ± √1920 is not a square in Q). *)
  (* First terms (M = 0), eigenvalues j = 0 and j = 1 only. *)
  (* *)
  (* Horizon (not expressed by the formula below): *)
  (* 1. Continuum limit (a → 0) *)
  (* 2. Infinite volume limit *)
  (* 3. Lorentz-covariant formulation *)
  forall beta, 0 < beta -> 0 < spectral_gap 1 beta 0.
Proof. exact spectral_gap_pos_all_rational. Qed.

(** The RG wall: gap vanishes along RG orbits *)
Theorem rg_wall_persists :
  (* Two quantities from two different models: *)
  (* su2_gap_at_k is (2-x)²(2-2x) at x = β_k/8 and goes to 0; *)
  (* spectral_gap 1 β 0 is |1 - β²/4 + β⁴/384| at a FIXED β. *)
  (* The second fact therefore neither contradicts *)
  (* nor repairs the first *)
  (forall beta eps, 0 < beta -> beta < 8 -> 0 < eps ->
    exists k : nat, su2_gap_at_k beta k < eps) /\
  (forall beta, 0 < beta -> 0 < spectral_gap 1 beta 0).
Proof.
  split.
  - exact su2_gap_vanishes.
  - exact spectral_gap_pos_all_rational.
Qed.

(* ========================================================================= *)
(*  PART IV: The complete eight levels                                        *)
(* ========================================================================= *)

(** Summary: ten facts about the models *)
Theorem yang_mills_complete :
  (* L1: SU(2) lattice gauge theory *)
  (exists p q, ~ qeq (qmul p q) (qmul q p)) /\
  (forall beta, 0 < beta -> beta < 8 -> 0 < su2_mass_gap beta) /\
  (* L2: RG contraction *)
  is_contraction rg_map_quadratic (3#2) 4 (16#25) /\
  (* L3: All orbits converge *)
  (forall beta, 0 < beta -> is_cauchy (iterate rg_map_quadratic beta)) /\
  (* L4: Exact RG process *)
  (forall K beta, 0 < beta -> beta < 8 ->
    is_cauchy (exact_rg_orbit K beta)) /\
  (* L5: Gap positive at every stage *)
  (forall beta (k : nat), 0 < beta -> beta < 8 -> 0 < su2_gap_at_k beta k) /\
  (* L6: Gap vanishes in limit *)
  (forall beta eps, 0 < beta -> beta < 8 -> 0 < eps ->
    exists k : nat, su2_gap_at_k beta k < eps) /\
  (* L7: No correction saves gap *)
  (forall beta m, 0 < beta -> beta < 8 -> 0 < m ->
    ~ exists delta, rg_compatible beta delta /\ preserves_gap delta m) /\
  (* L8: the same positivity once more, as the P4 reading *)
  (forall beta (k : nat), 0 < beta -> beta < 8 -> 0 < su2_gap_at_k beta k) /\
  (* L9: |1 - β²/4 + β⁴/384| > 0 for every rational β > 0 *)
  (forall beta, 0 < beta -> 0 < spectral_gap 1 beta 0).
Proof.
  split; [exact qmul_noncommutative |].
  split; [exact su2_mass_gap_positive |].
  split; [exact rg_quad_contraction_4 |].
  split; [exact orbit_cauchy_all |].
  split; [exact unconditional_cauchy |].
  split; [exact su2_gap_positive_all_k |].
  split; [exact su2_gap_vanishes |].
  split; [exact no_compatible_gap |].
  split; [exact su2_gap_positive_all_k |].
  exact spectral_gap_pos_all_rational.
Qed.

(** What ToS proves about Yang-Mills *)
Theorem what_tos_proves_about_ym :
  (* The statement: |1 - β²/4 + β⁴/384| > 0 for every rational β > 0. *)
  (* Facts of the imported files: *)
  (* • su2_gap_at_k > 0 at every stage, and it goes to 0 *)
  (* • the orbit of β is Cauchy *)
  (* • No RG-compatible correction preserves the gap *)
  (* • String tension 3/(4β) positive for all β > 0 *)
  (* Horizon: *)
  (* • the mass gap of the theory itself *)
  (* • the OS and Wightman axioms (see YMLevel5Complete.v) *)
  (* • Continuum limit with UV completion *)
  (* • Infinite volume limit *)
  (* • Lorentz-covariant formulation *)
  forall beta, 0 < beta -> 0 < spectral_gap 1 beta 0.
Proof. exact spectral_gap_pos_all_rational. Qed.

(* ========================================================================= *)
(*  SUMMARY                                                                    *)
(*  8 Qed, 0 Admitted                                                        *)
(*                                                                            *)
(*  Part I: positive_results (1)                                              *)
(*  Part II: negative_results (1)                                              *)
(*  Part III: resolution_paths, p4_resolution,                                *)
(*            what_remains_open, rg_wall_persists (4)                         *)
(*  Part IV: yang_mills_complete, what_tos_proves_about_ym (2)                *)
(* ========================================================================= *)
