(** * CFunction.v — Approximate entropy of the uniform distribution on K+1 points
    Elements: C_function, its values at K = 0, 1, 2, 3, 4
    Roles:    C_function K → entropy of uniform K, with log2_approx for the logarithm
    Rules:    the five values do not decrease; the c-theorem for an RG flow is a horizon
    Status:   Stdlib
    STATUS: 10 Qed, 0 Admitted, 0 new axioms
    Author: Horsocrates | Date: March 2026
*)

From Stdlib Require Import QArith Lia ZArith List.
From Stdlib Require Import Lqa.
Import ListNotations.
From ToS Require Import stdlib.DiscreteEntropy.
From ToS Require Import stdlib.ProcessOptimalTransport.

Open Scope Q_scope.

(* ================================================================== *)
(*  C-FUNCTION: ENTROPY CAPACITY AT RESOLUTION K                      *)
(* ================================================================== *)

(** C(K) = entropy of uniform distribution on K+1 points
    = H(uniform(K)), with log2_approx for the logarithm.
    That this is the maximum on K+1 states is not proved here.

    Zamolodchikov c-theorem (2D):
      exists C(g) with dC/dg <= 0 along RG flow, C(g_star) = central charge.

    Here:
      C(K) = H(uniform(K)), compared for K from 0 to 4.
      An RG step and its flow are not defined; the link is a horizon. *)

Definition C_function (K : nat) : Q :=
  discrete_entropy (uniform K).

(** Concrete values *)
Lemma C_at_0 : C_function 0 == 0.
Proof. unfold C_function, uniform. vm_compute. reflexivity. Qed.

Lemma C_at_1 : C_function 1 == 2 # 3.
Proof. unfold C_function, uniform. vm_compute. reflexivity. Qed.

Lemma C_at_2 : C_function 2 == 1.
Proof. unfold C_function. exact entropy_uniform_2. Qed.

Lemma C_at_3 : C_function 3 == 6 # 5.
Proof. unfold C_function, uniform. vm_compute. reflexivity. Qed.

Lemma C_at_4 : C_function 4 == 4 # 3.
Proof. unfold C_function, uniform. vm_compute. reflexivity. Qed.

(** THE FIRST FIVE VALUES DO NOT DECREASE
    Four inequalities, for K = 0, 1, 2, 3, 4 *)
Theorem C_monotone_01 : C_function 0 <= C_function 1.
Proof. rewrite C_at_0. rewrite C_at_1. lra. Qed.

Theorem C_monotone_12 : C_function 1 <= C_function 2.
Proof. rewrite C_at_1. rewrite C_at_2. lra. Qed.

Theorem C_monotone_23 : C_function 2 <= C_function 3.
Proof. rewrite C_at_2. rewrite C_at_3. lra. Qed.

Theorem C_monotone_34 : C_function 3 <= C_function 4.
Proof. rewrite C_at_3. rewrite C_at_4. lra. Qed.

(** The four inequalities together with C(0) = 0.
    The c-theorem for an RG flow is not stated here (horizon). *)
Theorem C_function_nondecreasing_0_to_4 :
  C_function 0 <= C_function 1 /\
  C_function 1 <= C_function 2 /\
  C_function 2 <= C_function 3 /\
  C_function 3 <= C_function 4 /\
  C_function 0 == 0.
Proof.
  split; [|split; [|split; [|split]]].
  - exact C_monotone_01.
  - exact C_monotone_12.
  - exact C_monotone_23.
  - exact C_monotone_34.
  - exact C_at_0.
Qed.

(** ZAMOLODCHIKOV AS A HORIZON
    Zamolodchikov: C(g_UV) ≥ C(g_IR)
    Here: C(K) ≤ C(K+1) for K = 0, 1, 2, 3
    UV = large K (fine lattice), IR = small K (coarse)
    No link between C(2) = 1 and a central charge is proved. *)
