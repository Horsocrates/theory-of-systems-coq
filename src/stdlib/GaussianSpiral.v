(** * GaussianSpiral.v — Fibonacci spiral as Gaussian integer trajectory
    Elements: fib_Q, two product instances, squared distances of the spiral
    Roles:    Instances of the Brahmagupta identity; points of the spiral on Z²
    Rules:    Exact values; the identity |z·w|² = |z|²·|w|² is checked at two pairs
    Status:   Stdlib
    STATUS: 14 Qed, 0 Admitted, 0 axioms
    Author: Horsocrates | Date: March 2026
*)

From Stdlib Require Import QArith Qabs Lia ZArith List.
From Stdlib Require Import Lqa.
Import ListNotations.
From ToS Require Import stdlib.GreenFunction.
From ToS Require Import stdlib.ComplexOverQ.
From ToS Require Import stdlib.DistinctionConnection.
From ToS Require Import stdlib.SpiralProcess.
Open Scope Q_scope.

(* ================================================================== *)
(*  PART I: FIBONACCI OVER Q                                           *)
(* ================================================================== *)

Fixpoint fib_Q (n : nat) : Q :=
  match n with
  | O => 0
  | S O => 1
  | S (S m as p) => fib_Q p + fib_Q m
  end.

Lemma fib_Q_1 : fib_Q 1 == 1.
Proof. vm_compute. reflexivity. Qed.

Lemma fib_Q_2 : fib_Q 2 == 1.
Proof. vm_compute. reflexivity. Qed.

Lemma fib_Q_3 : fib_Q 3 == 2.
Proof. vm_compute. reflexivity. Qed.

Lemma fib_Q_4 : fib_Q 4 == 3.
Proof. vm_compute. reflexivity. Qed.

Lemma fib_Q_5 : fib_Q 5 == 5.
Proof. vm_compute. reflexivity. Qed.

(* ================================================================== *)
(*  PART II: TWO INSTANCES OF THE BRAHMAGUPTA-FIBONACCI IDENTITY      *)
(* ================================================================== *)

(* (a²+b²)(c²+d²) = (ac-bd)² + (ad+bc)²  — concrete instance *)
(* (1²+1²)(2²+1²) = 2·5 = 10 = 3²+1² *)
Lemma norm_multiplicative :
  (1*1 + 1*1) * (2*2 + 1*1) == 3*3 + 1*1.
Proof. vm_compute. reflexivity. Qed.

(* Another instance: (1²+1²)(1²+1²) = 2·2 = 4 = 2²+0² *)
Lemma norm_multiplicative_2 :
  (1*1 + 1*1) * (1*1 + 1*1) == 2*2 + 0*0.
Proof. vm_compute. reflexivity. Qed.

(* ================================================================== *)
(*  PART III: SPIRAL SQUARED DISTANCE AT STEP 4 IS 5                  *)
(* ================================================================== *)

Lemma r_sq_4_is_5 : spiral_r_sq 4 = 5%Z.
Proof. vm_compute. reflexivity. Qed.

Lemma five_factors : 2*2 + 1*1 == 5.
Proof. vm_compute. reflexivity. Qed.

(* Growth: two comparisons; r²(2) = r²(3) = 2, so not every step grows *)
Lemma spiral_growth_1_2 : (spiral_r_sq 1 < spiral_r_sq 2)%Z.
Proof. vm_compute. reflexivity. Qed.

Lemma spiral_growth_2_4 : (spiral_r_sq 2 < spiral_r_sq 4)%Z.
Proof. vm_compute. reflexivity. Qed.

(* ================================================================== *)
(*  PART IV: SUMS OF SQUARES F(n)² + F(n+1)² AT n = 2 AND n = 3       *)
(* ================================================================== *)

(* F(n)² + F(n+1)² = F(2n+1) for n=2: F(2)²+F(3)² = 1+4 = 5 = F(5) *)
Lemma fibonacci_sum_of_squares :
  fib_Q 2 * fib_Q 2 + fib_Q 3 * fib_Q 3 == fib_Q 5.
Proof. vm_compute. reflexivity. Qed.

(* For n=3: F(3)²+F(4)² = 4+9 = 13 = F(7) *)
Lemma fibonacci_sum_of_squares_3 :
  fib_Q 3 * fib_Q 3 + fib_Q 4 * fib_Q 4 == inject_Z (fib_Z 7).
Proof. vm_compute. reflexivity. Qed.

(* ================================================================== *)
(*  SYNTHESIS                                                          *)
(* ================================================================== *)

Theorem gaussian_spiral_synthesis :
  fib_Q 5 == 5 /\
  (1*1 + 1*1) * (2*2 + 1*1) == 3*3 + 1*1 /\
  spiral_r_sq 4 = 5%Z /\
  fib_Q 2 * fib_Q 2 + fib_Q 3 * fib_Q 3 == fib_Q 5.
Proof.
  split; [exact fib_Q_5 |].
  split; [exact norm_multiplicative |].
  split; [exact r_sq_4_is_5 |].
  exact fibonacci_sum_of_squares.
Qed.
