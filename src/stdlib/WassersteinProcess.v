(** * WassersteinProcess.v — Cost of transport plans as process
    Elements: plan_cost_at_K, transpose_plan, costs of named plans
    Roles:    each plan has its cost; the least cost over all plans is not treated
    Rules:    All values exact Q, process indexed by K
    Status:   Stdlib
    STATUS: 12 Qed, 0 Admitted, 0 new axioms
    Author: Horsocrates | Date: March 2026
*)

From Stdlib Require Import QArith Lia ZArith List.
From Stdlib Require Import Lqa.
Import ListNotations.
From ToS Require Import stdlib.ProcessOptimalTransport.

Open Scope Q_scope.

(* ================================================================== *)
(*  W1 SELF ZERO                                                       *)
(* ================================================================== *)

(** The identity plan of the uniform distribution on 0, 1, 2 has zero cost *)
Lemma W1_self_zero_concrete :
  transport_cost (identity_plan [1#3; 1#3; 1#3]) lattice_cost 2 == 0.
Proof. exact identity_cost_concrete. Qed.

(** The cost is nonnegative for two named plans *)
Lemma W1_nonneg_plan012 :
  0 <= transport_cost plan_delta_0_to_2 lattice_cost 2.
Proof.
  assert (H : transport_cost plan_delta_0_to_2 lattice_cost 2 == 2)
    by exact plan_012_cost.
  lra.
Qed.

Lemma W1_nonneg_plan_utd :
  0 <= transport_cost plan_uniform_to_delta1 lattice_cost 2.
Proof.
  assert (H : transport_cost plan_uniform_to_delta1 lattice_cost 2 == 2 # 3)
    by exact plan_utd_cost.
  lra.
Qed.

(* ================================================================== *)
(*  SYMMETRY                                                           *)
(* ================================================================== *)

(** Transpose plan *)
Definition transpose_plan (pi : TransportPlan) : TransportPlan :=
  fun i j => pi j i.

(** Symmetry for concrete examples *)
Lemma transpose_012_cost :
  transport_cost (transpose_plan plan_delta_0_to_2) lattice_cost 2 == 2.
Proof.
  unfold transport_cost, transpose_plan, plan_delta_0_to_2, lattice_cost.
  vm_compute. reflexivity.
Qed.

(** Transposing the plan from 0 to 2 preserves its cost *)
Lemma W1_symmetric_012 :
  transport_cost plan_delta_0_to_2 lattice_cost 2 ==
  transport_cost (transpose_plan plan_delta_0_to_2) lattice_cost 2.
Proof.
  rewrite plan_012_cost. rewrite transpose_012_cost. reflexivity.
Qed.

(* ================================================================== *)
(*  WASSERSTEIN AS PROCESS                                             *)
(* ================================================================== *)

(** At resolution K: distributions are in Q^{K+1} *)
(** plan_cost_at_K: cost of plan number K of a given sequence; no minimum is taken *)
Definition plan_cost_at_K (plan_process : nat -> TransportPlan) (K : nat) : Q :=
  transport_cost (plan_process K) lattice_cost K.

(** Process is well-defined: a finite ratio BY TYPE at each K (June 2026:
    was the vacuous `exists q, _ == q`). *)
Theorem W1_process_defined : forall pp K,
  exists (num : Z) (den : BinNums.positive), plan_cost_at_K pp K = num # den.
Proof.
  intros. destruct (plan_cost_at_K pp K) as [num den]. exists num, den. reflexivity.
Qed.

(* ================================================================== *)
(*  CONCRETE WASSERSTEIN VALUES                                        *)
(* ================================================================== *)

(** The plan from delta(0) to delta(2) costs 2 on the K=2 lattice *)
Lemma W1_delta_02 :
  transport_cost plan_delta_0_to_2 lattice_cost 2 == 2.
Proof. exact plan_012_cost. Qed.

(** The plan from uniform to delta(1) costs 2/3 on the K=2 lattice *)
Lemma W1_uniform_delta :
  transport_cost plan_uniform_to_delta1 lattice_cost 2 == 2 # 3.
Proof. exact plan_utd_cost. Qed.

(** The plan from delta(0) to delta(1): cost = 1 *)
Definition plan_delta_0_to_1 : TransportPlan :=
  fun i j => if (Nat.eqb i 0 && Nat.eqb j 1)%bool then 1 else 0.

Lemma W1_delta_01 :
  transport_cost plan_delta_0_to_1 lattice_cost 2 == 1.
Proof.
  unfold transport_cost, plan_delta_0_to_1, lattice_cost.
  vm_compute. reflexivity.
Qed.

(** The identity plan of the uniform distribution again: cost = 0 *)
Lemma W1_same_zero :
  transport_cost (identity_plan [1#3; 1#3; 1#3]) lattice_cost 2 == 0.
Proof. exact identity_cost_concrete. Qed.

(** Three plans, the third unnamed: cost of 0 to 2 <= cost of 0 to 1 + cost of 1 to 2 *)
Lemma W1_triangle_instance :
  transport_cost plan_delta_0_to_2 lattice_cost 2 <=
  transport_cost plan_delta_0_to_1 lattice_cost 2 +
  transport_cost (fun i j => if (Nat.eqb i 1 && Nat.eqb j 2)%bool then 1 else 0) lattice_cost 2.
Proof.
  rewrite plan_012_cost. rewrite W1_delta_01.
  assert (H : transport_cost (fun i j => if (Nat.eqb i 1 && Nat.eqb j 2)%bool then 1 else 0) lattice_cost 2 == 1).
  { unfold transport_cost, lattice_cost. vm_compute. reflexivity. }
  lra.
Qed.

(* ================================================================== *)
(*  SUMMARY: COSTS OF NAMED PLANS                                     *)
(* ================================================================== *)

Theorem plan_cost_facts_K2 :
  (* Self = 0 *)
  transport_cost (identity_plan [1#3; 1#3; 1#3]) lattice_cost 2 == 0 /\
  (* Nonneg *)
  0 <= transport_cost plan_delta_0_to_2 lattice_cost 2 /\
  (* Concrete values *)
  transport_cost plan_delta_0_to_2 lattice_cost 2 == 2 /\
  transport_cost plan_uniform_to_delta1 lattice_cost 2 == 2 # 3 /\
  transport_cost plan_delta_0_to_1 lattice_cost 2 == 1.
Proof.
  split; [|split; [|split; [|split]]].
  - exact identity_cost_concrete.
  - exact W1_nonneg_plan012.
  - exact plan_012_cost.
  - exact plan_utd_cost.
  - exact W1_delta_01.
Qed.
