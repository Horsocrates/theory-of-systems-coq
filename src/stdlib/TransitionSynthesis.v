(** * TransitionSynthesis.v -- The family M(ε) of 2×2 matrices: determinant, trace, values
    Elements: All results from TransitionFamily, TransitionPhases, GoldenCritical, TransitionConcrete
    Roles:    labels by |det M(ε)| at ε ≥ 0: dissipative (< 1), critical (= 1), expanding (> 1)
    Rules (intended): ε parametrizes classical→quantum; in the file: algebra of M(ε), any ε
    Status:   Stdlib
    STATUS: 9 Qed, 0 Admitted, 0 new axioms
    Author: Horsocrates | Date: March 2026
*)

From Stdlib Require Import QArith Qabs Lia ZArith.
From Stdlib Require Import Lqa.
From ToS Require Import stdlib.GreenFunction.
From ToS Require Import stdlib.GreenSpectral.
From ToS Require Import stdlib.TransitionFamily.
From ToS Require Import stdlib.TransitionPhases.
From ToS Require Import stdlib.GoldenCritical.
From ToS Require Import stdlib.TransitionConcrete.

Open Scope Q_scope.

(* ================================================================== *)
(*  DETERMINANT ACROSS THE TRANSITION                                   *)
(* ================================================================== *)

Theorem det_transition :
  det_eps 0 == 0 /\
  det_eps (1#4) == -(1#2) /\
  det_eps (1#2) == -(1) /\
  det_eps 1 == -(2).
Proof.
  split; [exact det_at_0|].
  split; [exact det_at_quarter|].
  split; [exact det_at_half|exact det_at_1].
Qed.

(* ================================================================== *)
(*  PHASE STRUCTURE                                                     *)
(* ================================================================== *)

Theorem phase_structure :
  is_dissipative_eps 0 /\
  is_dissipative_eps (1#4) /\
  is_critical_eps (1#2) /\
  is_expanding_eps (3#4) /\
  is_expanding_eps 1.
Proof.
  split; [exact zero_dissipative|].
  split; [exact quarter_dissipative|].
  split; [exact half_critical|].
  split; [exact three_quarter_expanding|exact one_expanding].
Qed.

(* ================================================================== *)
(*  DISCRIMINANT GROWTH                                                 *)
(* ================================================================== *)

Theorem discriminant_growth :
  discriminant_eps 0 == 4 /\
  discriminant_eps (1#2) == 5 /\
  discriminant_eps 1 == 8 /\
  (* Universal formula *)
  (forall eps, discriminant_eps eps == 4 + 4 * eps * eps).
Proof.
  split; [exact disc_at_0|].
  split; [exact disc_at_half|].
  split; [exact disc_at_1|exact discriminant_formula].
Qed.

(* ================================================================== *)
(*  FIBONACCI AT CRITICALITY                                            *)
(* ================================================================== *)

Theorem fibonacci_at_criticality :
  green (M_eps (1#2)) 0%nat 0%nat 2 == 2 /\
  green (M_eps (1#2)) 0%nat 0%nat 3 == 3 /\
  green (M_eps (1#2)) 0%nat 0%nat 4 == 5 /\
  green (M_eps (1#2)) 0%nat 0%nat 5 == 8.
Proof.
  split; [exact fib_critical_2|].
  split; [exact fib_critical_3|].
  split; [exact fib_critical_4|exact fib_critical_5].
Qed.

(* ================================================================== *)
(*  SPECTRAL CRITICALITY                                                *)
(* ================================================================== *)

Theorem spectral_criticality :
  Qabs (det_eps (1#2)) == 1 /\
  char_p (M_eps (1#2)) == 1 /\
  char_q (M_eps (1#2)) == -(1).
Proof.
  split; [exact golden_abs_det|].
  split; [exact critical_char_p|exact critical_char_q].
Qed.

(* ================================================================== *)
(*  GROWTH COMPARISON                                                   *)
(* ================================================================== *)

Theorem growth_comparison :
  (* At K=4 the entry for eps = 1/2 is less than for eps = 0 *)
  green (M_eps (1#2)) 0%nat 0%nat 4 < green (M_eps 0) 0%nat 0%nat 4 /\
  (* The entries at K=3 decrease over eps = 0, 1/2, 1 *)
  green (M_eps 1) 0%nat 0%nat 3 < green (M_eps (1#2)) 0%nat 0%nat 3 /\
  green (M_eps (1#2)) 0%nat 0%nat 3 < green (M_eps 0) 0%nat 0%nat 3.
Proof.
  split; [exact golden_slower_than_classical|exact three_phase_ordering].
Qed.

(* ================================================================== *)
(*  LINK TO EXISTING GOLDEN RESULTS                                     *)
(* ================================================================== *)

Theorem golden_link :
  M_eps (1#2) O O == golden O O /\
  M_eps (1#2) O (S O) == golden O (S O) /\
  M_eps (1#2) (S O) O == golden (S O) O /\
  M_eps (1#2) (S O) (S O) == golden (S O) (S O).
Proof.
  split; [exact M_eps_half_00|].
  split; [exact M_eps_half_01|].
  split; [exact M_eps_half_10|exact M_eps_half_11].
Qed.

(* ================================================================== *)
(*  UNIVERSAL FORMULAS                                                  *)
(* ================================================================== *)

Theorem universal_formulas :
  (forall eps, det_eps eps == -(2) * eps) /\
  (forall eps, trace_eps eps == 2 - 2 * eps).
Proof.
  split; [exact det_formula|exact trace_formula].
Qed.

(* ================================================================== *)
(*  GRAND SYNTHESIS                                                     *)
(* ================================================================== *)

Theorem classical_quantum_transition :
  (* I. Universal algebraic structure *)
  (forall eps, det_eps eps == -(2) * eps) /\
  (forall eps, trace_eps eps == 2 - 2 * eps) /\
  (* II. At eps = 1/2 (the golden matrix): |det| = 1, discriminant 5 *)
  Qabs (det_eps (1#2)) == 1 /\
  discriminant_eps (1#2) == 5 /\
  (* III. Two Fibonacci values at eps = 1/2 *)
  green (M_eps (1#2)) 0%nat 0%nat 4 == 5 /\
  green (M_eps (1#2)) 0%nat 0%nat 5 == 8 /\
  (* IV. Phase ordering *)
  is_dissipative_eps (1#4) /\
  is_critical_eps (1#2) /\
  is_expanding_eps (3#4) /\
  (* V. One comparison at K = 4 *)
  green (M_eps (1#2)) 0%nat 0%nat 4 < green (M_eps 0) 0%nat 0%nat 4.
Proof.
  split; [exact det_formula|].
  split; [exact trace_formula|].
  split; [exact golden_abs_det|].
  split; [exact golden_disc|].
  split; [exact fib_critical_4|].
  split; [exact fib_critical_5|].
  split; [exact quarter_dissipative|].
  split; [exact half_critical|].
  split; [exact three_quarter_expanding|exact golden_slower_than_classical].
Qed.
