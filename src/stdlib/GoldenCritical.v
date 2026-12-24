(** * GoldenCritical.v -- The golden mean matrix as critical point of the transition
    Elements: golden_det, golden_abs_det, golden_trace, golden_disc, Fibonacci values
    Roles:    At ε=1/2 the determinant has modulus 1 and the powers give Fibonacci
    Rules:    Exact values at ε=1/2; the golden ratio is a role-limit, not an object here
    Status:   Stdlib
    STATUS: 11 Qed, 0 Admitted, 0 new axioms
    Author: Horsocrates | Date: March 2026
*)

From Stdlib Require Import QArith Qabs Lia ZArith.
From Stdlib Require Import Lqa.
From ToS Require Import stdlib.GreenFunction.
From ToS Require Import stdlib.GreenSpectral.
From ToS Require Import stdlib.TransitionFamily.

Open Scope Q_scope.

(* ================================================================== *)
(*  THE GOLDEN MATRIX: ε = 1/2, |det| = 1 (called critical here)      *)
(* ================================================================== *)

(** det(golden) = -1 *)
Lemma golden_det : det_eps (1#2) == -(1).
Proof. vm_compute. reflexivity. Qed.

(** |det(golden)| = 1 — the critical condition *)
Lemma golden_abs_det : Qabs (det_eps (1#2)) == 1.
Proof.
  rewrite golden_det.
  vm_compute. reflexivity.
Qed.

(** trace(golden) = 1 *)
Lemma golden_trace : trace_eps (1#2) == 1.
Proof. vm_compute. reflexivity. Qed.

(** discriminant(golden) = 5 — the golden ratio discriminant *)
Lemma golden_disc : discriminant_eps (1#2) == 5.
Proof. vm_compute. reflexivity. Qed.

(* ================================================================== *)
(*  FIBONACCI AT CRITICALITY                                            *)
(* ================================================================== *)

(** G_{00}(K) at the critical point = Fibonacci numbers *)
Lemma fib_critical_2 : green (M_eps (1#2)) 0%nat 0%nat 2 == 2.
Proof. vm_compute. reflexivity. Qed.

Lemma fib_critical_3 : green (M_eps (1#2)) 0%nat 0%nat 3 == 3.
Proof. vm_compute. reflexivity. Qed.

Lemma fib_critical_4 : green (M_eps (1#2)) 0%nat 0%nat 4 == 5.
Proof. vm_compute. reflexivity. Qed.

Lemma fib_critical_5 : green (M_eps (1#2)) 0%nat 0%nat 5 == 8.
Proof. vm_compute. reflexivity. Qed.

(* ================================================================== *)
(*  SPECTRAL MATCH: char_p/char_q agree with GreenSpectral              *)
(* ================================================================== *)

Lemma critical_char_p : char_p (M_eps (1#2)) == 1.
Proof. vm_compute. reflexivity. Qed.

Lemma critical_char_q : char_q (M_eps (1#2)) == -(1).
Proof. vm_compute. reflexivity. Qed.

(* ================================================================== *)
(*  ANALOGY TABLE (comments only — formal content above)                *)
(*                                                                      *)
(*  | Property       | ε=0 (classical) | ε=1/2 (critical) | ε=1       *)
(*  |----------------|-----------------|-------------------|--------    *)
(*  | det            |  0              | -1                | -2         *)
(*  | |det|          |  0              |  1                |  2         *)
(*  | trace          |  2              |  1                |  0         *)
(*  | discriminant   |  4              |  5                |  8         *)
(*  | G_{00}(K),K>=1 |  2^(K-1)        | Fibonacci         | 1,2,2,4,4  *)
(*  | name used here |  dissipative    | critical          | expanding  *)
(* ================================================================== *)

(* ================================================================== *)
(*  CRITICAL PROPERTIES SYNTHESIS                                       *)
(* ================================================================== *)

Theorem critical_properties :
  (* Determinant *)
  det_eps (1#2) == -(1) /\
  Qabs (det_eps (1#2)) == 1 /\
  (* Trace and discriminant *)
  trace_eps (1#2) == 1 /\
  discriminant_eps (1#2) == 5 /\
  (* Fibonacci at criticality *)
  green (M_eps (1#2)) 0%nat 0%nat 3 == 3 /\
  green (M_eps (1#2)) 0%nat 0%nat 4 == 5 /\
  green (M_eps (1#2)) 0%nat 0%nat 5 == 8 /\
  (* Spectral coefficients *)
  char_p (M_eps (1#2)) == 1 /\
  char_q (M_eps (1#2)) == -(1).
Proof.
  split; [exact golden_det|].
  split; [exact golden_abs_det|].
  split; [exact golden_trace|].
  split; [exact golden_disc|].
  split; [exact fib_critical_3|].
  split; [exact fib_critical_4|].
  split; [exact fib_critical_5|].
  split; [exact critical_char_p|exact critical_char_q].
Qed.
