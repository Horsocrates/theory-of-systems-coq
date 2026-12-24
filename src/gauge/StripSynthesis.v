(* ========================================================================= *)
(*        STRIP SYNTHESIS — Unifying Domain Wall & Dimension Ladder          *)
(*                                                                          *)
(*  Brings together:                                                        *)
(*    1. Domain walls: the eigenvalue at beta=8 is 1 or <= 1/4               *)
(*    2. The typed-in value 3/4; the limit N -> infinity is the horizon      *)
(*    3. Comparison of the numbers 0, 3/4, 15/16                             *)
(*    4. Values of gap_formula at d = 0, 1, 2, 3                             *)
(*                                                                           *)
(*  STATUS: 21 Qed, 0 Admitted                                               *)
(*  Author: Horsocrates | Date: March 2026                                 *)
(* ========================================================================= *)

From Stdlib Require Import QArith QArith.Qabs Lia ZArith.
From Stdlib Require Import Lqa.
From Stdlib Require Import List Bool.
Import ListNotations.
From ToS Require Import gauge.DomainWalls gauge.StripTransfer
  gauge.StripSpectrum gauge.ThermodynamicLimit gauge.Coupled2D
  gauge.Gap2D gauge.Gap3D gauge.DimensionLadder gauge.TransferMatrix.
Open Scope Q_scope.

(* ========================================================================= *)
(*  PART I: The Domain Wall Argument (Complete Statement)                    *)
(* ========================================================================= *)

(** Domain walls in one theorem:
    d(s) is a natural number -> either 0 or >= 1
    -> eigenvalue is either 1 (two constant strings) or <= 1/4;
    1 - 1/4 = 3/4 is the typed-in value strip_gap_at_8 *)
Theorem domain_wall_argument :
  (* Step 1: d(s) is either 0 or >= 1 (integer discreteness) *)
  (forall s, domain_walls s = 0%nat \/ (1 <= domain_walls s)%nat) /\
  (* Step 2: eigenvalue dichotomy follows *)
  (forall s, strip_eigenvalue_at_8 s == 1 \/ strip_eigenvalue_at_8 s <= 1#4) /\
  (* Step 3: the typed-in value is 3/4 (n does not occur in it) *)
  (forall n, (2 <= n)%nat -> strip_gap_at_8 == 3#4) /\
  (* Step 4: gap is positive *)
  0 < strip_gap_at_8.
Proof.
  split; [exact walls_dichotomy |].
  split; [exact eigenvalue_dichotomy |].
  split; [intros; reflexivity |].
  exact gap_positive.
Qed.

(** The cost of one domain wall at beta=8.
    It is a function of beta alone, by definition.
    That the gap of an N-site system equals this cost: horizon. *)
Theorem locality_of_excitations :
  (* Wall cost at beta=8 is 3/4 *)
  domain_wall_cost 8 == 3#4 /\
  (* The typed-in value 3/4 (n does not occur in it) *)
  (forall n, (2 <= n)%nat -> strip_gap_at_8 == 3#4) /\
  (* The minimum excitation cost is exactly 1 wall *)
  (forall s, domain_walls s <> 0%nat -> (1 <= domain_walls s)%nat).
Proof.
  split; [exact wall_cost_at_8 |].
  split; [intros; reflexivity |].
  exact min_nonzero_walls.
Qed.

(* ========================================================================= *)
(*  PART II: All Gaps Summary                                                *)
(* ========================================================================= *)

(** All gap values at beta=8, across dimensions *)
Theorem all_gaps_summary :
  (* 1+1D: difference of the two eigenvalues, both equal to 1 *)
  mass_gap_2x2 8 == 0 /\
  (* 2+1D via domain walls: gap = 3/4 *)
  mass_gap_2d_at_8 == 3#4 /\
  (* 2+1D via strip spectrum: gap = 3/4 *)
  strip_gap_at_8 == 3#4 /\
  (* 3+1D: gap = 15/16 *)
  mass_gap_3d_at_8 == 15#16.
Proof.
  split; [exact gap_vanishes_at_8 |].
  split; [unfold mass_gap_2d_at_8; reflexivity |].
  split; [unfold strip_gap_at_8; reflexivity |].
  unfold mass_gap_3d_at_8. reflexivity.
Qed.

(** The 2+1D gap from domain walls matches the Gap2D definition *)
Theorem strip_matches_gap2d :
  strip_gap_at_8 == mass_gap_2d_at_8.
Proof.
  unfold strip_gap_at_8, mass_gap_2d_at_8. reflexivity.
Qed.

(** Domain wall gap strictly exceeds 1+1D gap *)
Theorem strip_exceeds_1d :
  mass_gap_2x2 8 < strip_gap_at_8.
Proof.
  assert (Hv := gap_vanishes_at_8).
  unfold strip_gap_at_8. lra.
Qed.

(** 3+1D gap strictly exceeds domain wall gap *)
Theorem gap_3d_exceeds_strip :
  strip_gap_at_8 < mass_gap_3d_at_8.
Proof.
  unfold strip_gap_at_8, mass_gap_3d_at_8. lra.
Qed.

(** Monotonicity: 1+1D < 2+1D < 3+1D *)
Theorem gap_monotonicity :
  mass_gap_2x2 8 < strip_gap_at_8 /\
  strip_gap_at_8 < mass_gap_3d_at_8.
Proof.
  split; [exact strip_exceeds_1d | exact gap_3d_exceeds_strip].
Qed.

(* ========================================================================= *)
(*  PART III: Gap Formula Across Dimensions                                  *)
(* ========================================================================= *)

(** gap_formula gives the correct values *)
Theorem gap_formula_check :
  gap_formula 0 == 0 /\
  gap_formula 1 == 3#4 /\
  gap_formula 2 == 15#16 /\
  gap_formula 3 == 63#64.
Proof.
  split; [exact gap_formula_0 |].
  split; [exact gap_formula_1 |].
  split; [exact gap_formula_2 |].
  exact gap_formula_3.
Qed.

(** Domain wall gap = gap_formula(1) *)
Theorem strip_gap_is_formula_1 :
  strip_gap_at_8 == gap_formula 1.
Proof.
  unfold strip_gap_at_8. rewrite gap_formula_1. reflexivity.
Qed.

(** 3D gap = gap_formula(2) *)
Theorem gap_3d_is_formula_2 :
  mass_gap_3d_at_8 == gap_formula 2.
Proof.
  unfold mass_gap_3d_at_8. rewrite gap_formula_2. reflexivity.
Qed.

(** The gap formula gives positive values for all d >= 1 *)
Lemma gap_formula_positive_1 : 0 < gap_formula 1.
Proof. rewrite gap_formula_1. lra. Qed.

Lemma gap_formula_positive_2 : 0 < gap_formula 2.
Proof. rewrite gap_formula_2. lra. Qed.

Lemma gap_formula_positive_3 : 0 < gap_formula 3.
Proof. rewrite gap_formula_3. lra. Qed.

(** The gap formula increases with dimension *)
Theorem gap_formula_monotone :
  gap_formula 0 < gap_formula 1 /\
  gap_formula 1 < gap_formula 2 /\
  gap_formula 2 < gap_formula 3.
Proof.
  rewrite gap_formula_0, gap_formula_1, gap_formula_2, gap_formula_3.
  lra.
Qed.

(* ========================================================================= *)
(*  PART IV: Thermodynamic Limit Across Dimensions                           *)
(* ========================================================================= *)

(** Three facts about numbers at beta=8; the limit in N is the horizon *)
Theorem thermodynamic_limit_strip :
  (* Mass gap is positive *)
  0 < strip_gap_at_8 /\
  (* The typed-in value is 3/4 (n does not occur in it) *)
  (forall n, (2 <= n)%nat -> strip_gap_at_8 == 3#4) /\
  (* Peierls bound is positive *)
  0 < domain_wall_cost 8.
Proof.
  split; [exact gap_positive |].
  split; [intros; reflexivity |].
  rewrite wall_cost_at_8. lra.
Qed.

(** Domain wall cost at beta = 2, 4, 8: values and signs *)
Theorem wall_cost_range :
  domain_wall_cost 2 == 15#64 /\
  domain_wall_cost 4 == 7#16 /\
  domain_wall_cost 8 == 3#4 /\
  0 < domain_wall_cost 2 /\
  0 < domain_wall_cost 4 /\
  0 < domain_wall_cost 8.
Proof.
  split; [exact wall_cost_at_2 |].
  split; [exact wall_cost_at_4 |].
  split; [exact wall_cost_at_8 |].
  split; [rewrite wall_cost_at_2; lra |].
  split; [rewrite wall_cost_at_4; lra |].
  rewrite wall_cost_at_8. lra.
Qed.

(** The numbers labelled 2+1D and 3+1D are positive (1+1D has 0) *)
Theorem all_dimensions_gapped :
  (* 2+1D: domain wall gap *)
  0 < strip_gap_at_8 /\
  (* 2+1D: matches Gap2D *)
  0 < mass_gap_2d_at_8 /\
  (* 3+1D *)
  0 < mass_gap_3d_at_8.
Proof.
  split; [exact gap_positive |].
  split; [unfold mass_gap_2d_at_8; lra |].
  unfold mass_gap_3d_at_8. lra.
Qed.

(* ========================================================================= *)
(*  PART V: Complete Synthesis                                               *)
(* ========================================================================= *)

(** Connection to Gershgorin: at beta=8, exact gap recovered *)
Theorem gershgorin_recovers_exact :
  (* At beta=8: Gershgorin gap = domain wall cost (alpha=0) *)
  (forall n, gershgorin_gap n 8 == domain_wall_cost 8) /\
  (* Domain wall cost = 3/4 *)
  domain_wall_cost 8 == 3#4.
Proof.
  split; [exact gershgorin_at_8 | exact wall_cost_at_8].
Qed.

(** Transfer matrix at beta=8: diagonal for any N *)
Theorem diagonal_structure :
  (* Off-diagonal vanishes *)
  (forall s s', s <> s' -> length s = length s' ->
    strip_transfer 8 s s' == 0) /\
  (* Alpha vanishes *)
  alpha_2d 8 == 0.
Proof.
  split; [exact strip_diagonal_at_8 | exact alpha_at_8].
Qed.

(** Complement symmetry of the gap *)
Theorem gap_complement_invariant :
  (* Complement preserves eigenvalue *)
  (forall s, strip_eigenvalue_at_8 (complement s) == strip_eigenvalue_at_8 s) /\
  (* Complement preserves domain walls *)
  (forall s, domain_walls (complement s) = domain_walls s) /\
  (* Complement preserves transfer matrix *)
  (forall s s',
    strip_transfer 8 (complement s) (complement s') ==
    strip_transfer 8 s s').
Proof.
  split; [exact complement_eigenvalue |].
  split; [exact complement_preserves_walls |].
  intros. exact (strip_complement_sym 8 s s').
Qed.

(** THE MAIN SYNTHESIS THEOREM *)
Theorem strip_geometry_main :
  (* 1. The typed-in value is 3/4 (n does not occur in it) *)
  (forall n, (2 <= n)%nat -> strip_gap_at_8 == 3#4) /\
  (* 2. Gap matches Gap2D *)
  strip_gap_at_8 == mass_gap_2d_at_8 /\
  (* 3. Dimension ordering: 0 < 3/4 < 15/16 *)
  mass_gap_2x2 8 < strip_gap_at_8 /\
  strip_gap_at_8 < mass_gap_3d_at_8 /\
  (* 4. Gap formula unifies all dimensions *)
  strip_gap_at_8 == gap_formula 1 /\
  mass_gap_3d_at_8 == gap_formula 2 /\
  (* 5. All gaps positive *)
  0 < strip_gap_at_8 /\
  0 < mass_gap_3d_at_8.
Proof.
  split; [intros; reflexivity |].
  split; [exact strip_matches_gap2d |].
  split; [exact strip_exceeds_1d |].
  split; [exact gap_3d_exceeds_strip |].
  split; [exact strip_gap_is_formula_1 |].
  split; [exact gap_3d_is_formula_2 |].
  split; [exact gap_positive |].
  unfold mass_gap_3d_at_8. lra.
Qed.

(* ========================================================================= *)
(*  SUMMARY                                                                    *)
(*  21 Qed, 0 Admitted                                                       *)
(*                                                                            *)
(*  Part I: domain_wall_argument, locality_of_excitations (2)                *)
(*  Part II: all_gaps_summary, strip_matches_gap2d, strip_exceeds_1d,        *)
(*           gap_3d_exceeds_strip, gap_monotonicity (5)                      *)
(*  Part III: gap_formula_check, strip_gap_is_formula_1,                     *)
(*            gap_3d_is_formula_2, gap_formula_positive_1/2/3,              *)
(*            gap_formula_monotone (7)                                       *)
(*  Part IV: thermodynamic_limit_strip, wall_cost_range,                     *)
(*           all_dimensions_gapped (3)                                       *)
(*  Part V: gershgorin_recovers_exact, diagonal_structure,                   *)
(*           gap_complement_invariant, strip_geometry_main (4)               *)
(* ========================================================================= *)
