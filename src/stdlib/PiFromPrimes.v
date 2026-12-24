(** * PiFromPrimes.v — Finite products over the primes 2, 3, 5, 7 for pi^2 and for pi
    Elements: contribution per prime, two routes to π, dominance
    Roles:    Each prime contributes a factor p²/(p²-1); the factor for 2 exceeds the one for 3
    Rules:    Route 1 (ζ(2)): adding 5 increases. Route 2 (L): adding 3 decreases. No role-limit is proved.
    Status:   Stdlib
    STATUS: 13 Qed, 0 Admitted, 0 new axioms
    Author: Horsocrates | Date: March 2026
*)

From Stdlib Require Import QArith Qabs Lia ZArith List.
From Stdlib Require Import Lqa.
Import ListNotations.
From ToS Require Import stdlib.EulerProductQ.
From ToS Require Import stdlib.LFunctionQ.

Open Scope Q_scope.

(** Finite product, 6·Euler_product; its role-limit is π² (not proved here) *)
Definition pi_sq_approx (ps : list nat) : Q := 6 * euler_product_2 ps.
Definition pi_approx_L (ps : list nat) : Q := 4 * L_product_1 ps.

(** Excess over 1 of the factor of each prime: 1/(p²-1) *)
Lemma contribution_p2 : euler_factor_2 2%nat - 1 == 1#3.
Proof. unfold euler_factor_2. vm_compute. reflexivity. Qed.

Lemma contribution_p3 : euler_factor_2 3%nat - 1 == 1#8.
Proof. unfold euler_factor_2. vm_compute. reflexivity. Qed.

Lemma contribution_p5 : euler_factor_2 5%nat - 1 == 1#24.
Proof. unfold euler_factor_2. vm_compute. reflexivity. Qed.

Lemma contribution_p7 : euler_factor_2 7%nat - 1 == 1#48.
Proof. unfold euler_factor_2. vm_compute. reflexivity. Qed.

(** The contribution of 3 is less than that of 2 *)
Lemma contributions_decrease :
  euler_factor_2 3%nat - 1 < euler_factor_2 2%nat - 1.
Proof. rewrite contribution_p3, contribution_p2. lra. Qed.

(** The first 2 primes give exactly 9 *)
(** Numerical value, not a theorem: π² ≈ 9.8696, so 9 is 91.2% of it *)
Lemma two_prime_product : pi_sq_approx [2%nat; 3%nat] == 9.
Proof. unfold pi_sq_approx. vm_compute. reflexivity. Qed.

Lemma four_prime_product : pi_sq_approx [2%nat; 3%nat; 5%nat; 7%nat] == 1225#128.
Proof. unfold pi_sq_approx. vm_compute. reflexivity. Qed.

(** Route 1 vs Route 2 comparison *)
Lemma route1_4primes : pi_sq_approx [2%nat; 3%nat; 5%nat; 7%nat] == 1225#128.
Proof. exact four_prime_product. Qed.

Lemma route2_4primes : pi_approx_L [2%nat; 3%nat; 5%nat; 7%nat] == 105#32.
Proof. unfold pi_approx_L. vm_compute. reflexivity. Qed.

(** Route 1: adding the prime 5 to 2, 3 increases the product *)
Lemma route1_increases :
  pi_sq_approx [2%nat; 3%nat] < pi_sq_approx [2%nat; 3%nat; 5%nat].
Proof.
  assert (H1 : pi_sq_approx [2%nat; 3%nat] == 9) by (vm_compute; reflexivity).
  assert (H2 : pi_sq_approx [2%nat; 3%nat; 5%nat] == 75#8) by (vm_compute; reflexivity).
  rewrite H1, H2. lra.
Qed.

(** Route 2 can decrease: adding p=3 (≡3 mod 4) decreases L *)
Lemma route2_p3_decreases :
  pi_approx_L [2%nat; 3%nat] < pi_approx_L [2%nat].
Proof.
  assert (H1 : pi_approx_L [2%nat; 3%nat] == 3) by (vm_compute; reflexivity).
  assert (H2 : pi_approx_L [2%nat] == 4) by (vm_compute; reflexivity).
  rewrite H1, H2. lra.
Qed.

(** 9 < 1225/128; numerically both lie below π² ≈ 9.87, so the second is closer *)
Lemma four_closer_than_two :
  9 < 1225#128.
Proof. lra. Qed.

(** GRAND SYNTHESIS *)
Theorem pi_from_primes_synthesis :
  (* Route 1: π² from Euler product *)
  pi_sq_approx [2%nat; 3%nat; 5%nat; 7%nat] == 1225#128 /\
  (* Route 2: π from L-function *)
  pi_approx_L [2%nat; 3%nat; 5%nat; 7%nat] == 105#32 /\
  (* The contribution of 2 is larger than that of 3 *)
  euler_factor_2 3%nat - 1 < euler_factor_2 2%nat - 1 /\
  (* Route 1: adding the prime 5 increases the product *)
  pi_sq_approx [2%nat; 3%nat] < pi_sq_approx [2%nat; 3%nat; 5%nat].
Proof.
  split; [|split; [|split]].
  - exact four_prime_product.
  - exact route2_4primes.
  - exact contributions_decrease.
  - exact route1_increases.
Qed.
