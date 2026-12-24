(** * OTSynthesis.v — Kantorovich–Rubinstein sums for three pairs on the points 0, 1, 2
    Elements: is_dual_feasible, dual_objective, KR_objective
    Roles:    dual value = cost of one plan for delta(0)->delta(2); three 1-Lipschitz witnesses
    Rules:    computation in Q; general weak duality is not proved (the first two names have no lemma)
    Status:   Stdlib
    STATUS: 9 Qed, 0 Admitted, 0 new axioms
    Author: Horsocrates | Date: March 2026
*)

From Stdlib Require Import QArith Lia ZArith List.
From Stdlib Require Import Lqa Qabs.
Import ListNotations.
From ToS Require Import stdlib.ProcessOptimalTransport.
From ToS Require Import stdlib.WassersteinProcess.

Open Scope Q_scope.

(* ================================================================== *)
(*  KANTOROVICH DUALITY (discrete version)                             *)
(* ================================================================== *)

(** Dual pair: (f, g) with f_i + g_j <= C_ij *)
Definition is_dual_feasible (f g : nat -> Q) (C : CostMatrix) (K : nat) : Prop :=
  forall i j, (i <= K)%nat -> (j <= K)%nat ->
  f i + g j <= C i j.

(** Dual objective: sum f_i mu_i + sum g_j nu_j *)
Definition dual_objective (f g : nat -> Q)
    (mu nu : list Q) (K : nat) : Q :=
  fold_left (fun acc i => acc + f i * nth i mu 0) (seq 0 (S K)) 0 +
  fold_left (fun acc j => acc + g j * nth j nu 0) (seq 0 (S K)) 0.

(* ================================================================== *)
(*  1-LIPSCHITZ FUNCTIONS                                              *)
(* ================================================================== *)

(** 1-Lipschitz: |f(i) - f(j)| <= |i-j| *)
Definition is_1_lipschitz (f : nat -> Q) (K : nat) : Prop :=
  forall i j, (i <= K)%nat -> (j <= K)%nat ->
  Qabs (f i - f j) <= lattice_cost i j.

(** Kantorovich-Rubinstein objective: sum f_i (mu_i - nu_i) *)
Definition KR_objective (f : nat -> Q) (mu nu : list Q) (K : nat) : Q :=
  fold_left (fun acc i => acc + f i * (nth i mu 0 - nth i nu 0))
    (seq 0 (S K)) 0.

(** Concrete 1-Lipschitz witness: f(i) = -i *)
Definition lip_fn_neg (i : nat) : Q := - inject_Z (Z.of_nat i).

Lemma lip_neg_is_1lip : is_1_lipschitz lip_fn_neg 2.
Proof.
  unfold is_1_lipschitz, lip_fn_neg, lattice_cost.
  intros i j Hi Hj.
  destruct i as [|[|[|i']]]; try lia;
  destruct j as [|[|[|j']]]; try lia;
  unfold Qabs, Qle; simpl; try lia.
Qed.

(** KR witness for delta(0) -> delta(2): f(i) = -i *)
Lemma KR_delta_02 :
  KR_objective lip_fn_neg (delta 2 0) (delta 2 2) 2 == 2.
Proof.
  unfold KR_objective, lip_fn_neg, delta.
  vm_compute. reflexivity.
Qed.

(** Concrete 1-Lipschitz: f(i) = i *)
Definition lip_fn_pos (i : nat) : Q := inject_Z (Z.of_nat i).

Lemma lip_pos_is_1lip : is_1_lipschitz lip_fn_pos 2.
Proof.
  unfold is_1_lipschitz, lip_fn_pos, lattice_cost.
  intros i j Hi Hj.
  destruct i as [|[|[|i']]]; try lia;
  destruct j as [|[|[|j']]]; try lia;
  unfold Qabs, Qle; simpl; try lia.
Qed.

(** KR with positive function: delta(2) -> delta(0) *)
Lemma KR_delta_20 :
  KR_objective lip_fn_pos (delta 2 2) (delta 2 0) 2 == 2.
Proof.
  unfold KR_objective, lip_fn_pos, delta.
  vm_compute. reflexivity.
Qed.

(** Zero function is 1-Lipschitz, gives KR = 0 for same dist *)
Definition lip_fn_zero (_ : nat) : Q := 0.

Lemma lip_zero_is_1lip : is_1_lipschitz lip_fn_zero 2.
Proof.
  unfold is_1_lipschitz, lip_fn_zero.
  intros. unfold lip_fn_zero. unfold Qabs, Qle. simpl. lia.
Qed.

Lemma KR_same_zero :
  KR_objective lip_fn_zero (delta 2 1) (delta 2 1) 2 == 0.
Proof.
  unfold KR_objective, lip_fn_zero, delta.
  vm_compute. reflexivity.
Qed.

(* ================================================================== *)
(*  DUALITY INSTANCES                                                  *)
(* ================================================================== *)

(** The KR sum equals the cost of the chosen plan for delta(0)->delta(2): both are 2 *)
Theorem duality_delta_02 :
  KR_objective lip_fn_neg (delta 2 0) (delta 2 2) 2 ==
  transport_cost plan_delta_0_to_2 lattice_cost 2.
Proof.
  rewrite KR_delta_02. rewrite plan_012_cost. reflexivity.
Qed.

(** The dual value ≤ primal value (verified concretely) *)
Lemma weak_duality_instance :
  KR_objective lip_fn_neg (delta 2 0) (delta 2 2) 2 <=
  transport_cost plan_delta_0_to_2 lattice_cost 2.
Proof.
  rewrite duality_delta_02. lra.
Qed.

(* ================================================================== *)
(*  SYNTHESIS                                                          *)
(* ================================================================== *)

(** TRANSPORT ON THE POINTS 0, 1, 2: WHAT IS IN THE FILES

  WHAT WE HAVE:
  1. Discrete distributions over Q (lists of fractions)
  2. Transport plans: functions of (i,j); marginals are not required
  3. Cost of a given plan: exact Q computation
  4. For named plans: cost nonneg, 0 for the identity plan, equal for the transpose
  5. Costs of the named plans: 2 for delta(0)->delta(2), 2/3 for uniform->delta(1)
  6. One pair for which the KR sum equals the plan cost
  7. Three 1-Lipschitz functions on 0, 1, 2
  8. The cost of a chosen plan is a fraction at each K

  WHAT IS NOT PROVED HERE:
  that a named plan is the cheapest, so W1 itself is not defined;
  weak duality for all plans and all 1-Lipschitz functions.
  Compared with the usual setting (measures, infimum over couplings) the lattice
  is finite and the numbers are fractions; the least cost over all plans
  is a minimum over an infinite set of rational plans and
  needs a separate argument. *)

Theorem ot_complete :
  (* Self = 0 *)
  transport_cost (identity_plan [1#3; 1#3; 1#3]) lattice_cost 2 == 0 /\
  (* Concrete value *)
  transport_cost plan_delta_0_to_2 lattice_cost 2 == 2 /\
  (* KR duality witness *)
  KR_objective lip_fn_neg (delta 2 0) (delta 2 2) 2 == 2.
Proof.
  split; [|split].
  - exact identity_cost_concrete.
  - exact plan_012_cost.
  - exact KR_delta_02.
Qed.
