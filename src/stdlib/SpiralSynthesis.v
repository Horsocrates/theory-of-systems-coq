(** * SpiralSynthesis.v -- Fibonacci spiral: values at the first steps, gathered
    Elements: spiral_is_fibonacci, spiral_grows, spiral_golden, grand_spiral
    Roles:    positions, squared distances and ratios of Fibonacci numbers side by side
    Rules:    the spiral is defined by Fibonacci steps and a quarter turn; values up to K = 12
    Status:   Stdlib
    STATUS: 7 Qed, 0 Admitted, 0 new axioms
    Author: Horsocrates | Date: March 2026
*)

From Stdlib Require Import ZArith Lia.
From ToS Require Import stdlib.SpiralProcess.
From ToS Require Import stdlib.SpiralGoldenRatio.
From ToS Require Import stdlib.SpiralFibonacciConnection.
Open Scope Z_scope.

(* ================================================================ *)
(* Synthesis 1: Spiral encodes Fibonacci step sizes                 *)
(* ================================================================ *)

Theorem spiral_is_fibonacci :
  (* Step sizes are Fibonacci numbers *)
  fib_Z 1 = 1 /\ fib_Z 2 = 1 /\ fib_Z 3 = 2 /\
  fib_Z 4 = 3 /\ fib_Z 5 = 5 /\ fib_Z 6 = 8 /\
  fib_Z 7 = 13 /\ fib_Z 8 = 21 /\
  (* Positions after each step are determined *)
  spiral_x 1 = 1 /\ spiral_y 1 = 0 /\
  spiral_x 4 = (-1) /\ spiral_y 4 = (-2) /\
  spiral_x 8 = (-9) /\ spiral_y 8 = (-15).
Proof.
  repeat split; vm_compute; reflexivity.
Qed.

(* ================================================================ *)
(* Synthesis 2: Squared distances at K = 4, 5, 8, 10                *)
(* ================================================================ *)

Theorem spiral_grows :
  spiral_r_sq 4 = 5 /\
  spiral_r_sq 5 = 20 /\
  spiral_r_sq 8 = 306 /\
  spiral_r_sq 10 = 2225.
Proof.
  repeat split; vm_compute; reflexivity.
Qed.

(* ================================================================ *)
(* Synthesis 3: Ratios of squares at K = 4, 6, 9 (near phi^2)       *)
(* ================================================================ *)

Theorem spiral_golden :
  (* Ratio F(K+1)²/F(K)² at K = 4, 6 is above φ², at K = 9 below *)
  fib_ratio_num 4 = 25 /\ fib_ratio_den 4 = 9 /\    (* 2.778 *)
  fib_ratio_num 6 = 169 /\ fib_ratio_den 6 = 64 /\   (* 2.641 *)
  fib_ratio_num 9 = 3025 /\ fib_ratio_den 9 = 1156.   (* 2.617 *)
Proof.
  repeat split; vm_compute; reflexivity.
Qed.

(* ================================================================ *)
(* Synthesis 4: Fibonacci identities, two examples of each          *)
(* ================================================================ *)

Theorem spiral_identities :
  (* Sum-of-squares: F(n)²+F(n+1)²=F(2n+1) *)
  fib_Z 2 * fib_Z 2 + fib_Z 3 * fib_Z 3 = fib_Z 5 /\
  fib_Z 4 * fib_Z 4 + fib_Z 5 * fib_Z 5 = fib_Z 9 /\
  (* Cassini: F(n-1)*F(n+1)-F(n)²=±1 *)
  fib_Z 1 * fib_Z 3 - fib_Z 2 * fib_Z 2 = 1 /\
  fib_Z 2 * fib_Z 4 - fib_Z 3 * fib_Z 3 = (-1).
Proof.
  repeat split; vm_compute; reflexivity.
Qed.

(* ================================================================ *)
(* Synthesis 5: Squared distance after 1, 2 and 3 full turns        *)
(* ================================================================ *)

Theorem spiral_full_turn_growth :
  (* r²(4) = 5, r²(8) = 306, r²(12) = 14912 *)
  spiral_r_sq 4 = 5 /\
  spiral_r_sq 8 = 306 /\
  spiral_r_sq 12 = 14912.
Proof.
  repeat split; vm_compute; reflexivity.
Qed.

(* ================================================================ *)
(* Grand Synthesis: steps, directions and distances together        *)
(* ================================================================ *)

Theorem grand_spiral_theorem :
  (* Values for three properties of the Fibonacci spiral: *)
  (* (1) Fibonacci step sizes *)
  fib_Z 5 = 5 /\
  (* (2) Period-4 directional cycling *)
  spiral_dx 1%nat = 1 /\ spiral_dx 2%nat = 0 /\
  spiral_dx 3%nat = (-1) /\ spiral_dx 4%nat = 0 /\
  (* (3) Squared distances at K = 1, 4, 8, 10 *)
  spiral_r_sq 1 = 1 /\ spiral_r_sq 4 = 5 /\
  spiral_r_sq 8 = 306 /\ spiral_r_sq 10 = 2225.
Proof.
  repeat split; vm_compute; reflexivity.
Qed.

(* ================================================================ *)
(* Process interpretation: spiral as observable sequence             *)
(* ================================================================ *)

Theorem spiral_as_process :
  (* The spiral position (x_K, y_K) is a Z²-valued process.
     The squared distance r²_K = x_K² + y_K² is a Z-valued process.
     In the statement below:
     - r² at K = 4, 8, 10 increases
     - one Cassini value, at the index 4
     (monotone growth and the identities for every K are not proved here) *)
  spiral_r_sq 4 < spiral_r_sq 8 /\
  spiral_r_sq 8 < spiral_r_sq 10 /\
  fib_Z 3 * fib_Z 5 - fib_Z 4 * fib_Z 4 = 1.
Proof.
  change (spiral_r_sq 4) with 5.
  change (spiral_r_sq 8) with 306.
  change (spiral_r_sq 10) with 2225.
  change (fib_Z 3 * fib_Z 5 - fib_Z 4 * fib_Z 4) with 1.
  lia.
Qed.
