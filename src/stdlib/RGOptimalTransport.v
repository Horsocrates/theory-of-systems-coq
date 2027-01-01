(** * RGOptimalTransport.v — One coarse-graining step 4→2 as a transport plan
    Elements: rg_plan_4to2, rg_cost_4to2, entropy_uniform_2pt
    Roles:    RG = coarse-graining = transport from fine to coarse
    Rules:    typed-in cost 1/2 > 0; approximate entropy on two points is below that on three
    Status:   Stdlib
    STATUS: 10 Qed, 0 Admitted, 0 new axioms
    Author: Horsocrates | Date: March 2026
*)

From Stdlib Require Import QArith Lia ZArith List.
From Stdlib Require Import Lqa Qabs.
Import ListNotations.
From ToS Require Import stdlib.ProcessOptimalTransport.
From ToS Require Import stdlib.WassersteinProcess.
From ToS Require Import stdlib.DiscreteEntropy.

Open Scope Q_scope.

(* ================================================================== *)
(*  RG AS COARSE-GRAINING = TRANSPORT                                  *)
(* ================================================================== *)

(** RG flow on lattice: merge pairs of sites
    Resolution K: sites {0, 1, 2, ..., 2K-1}
    Resolution K-1: sites {0, 1, ..., K-1}
    Block-spin: site j at K-1 = average of sites 2j, 2j+1 at K
    This is a TRANSPORT PLAN: mass from fine to coarse lattice *)

(** On 4→2 point lattice:
    Fine: {0,1,2,3}, distribution [1/4, 1/4, 1/4, 1/4]
    Coarse: {0,1}, distribution [1/2, 1/2]
    Plan: 0→0, 1→0, 2→1, 3→1 (each with weight 1/4) *)
Definition rg_plan_4to2 : TransportPlan :=
  fun i j => match i, j with
  | O, O => 1#4  | S O, O => 1#4
  | S (S O), S O => 1#4  | S (S (S O)), S O => 1#4
  | _, _ => 0
  end.

(** Cost of RG: sites move at most 1 lattice unit
    Cost(0→0) = 0, Cost(1→0) = 1, Cost(2→1) = 1, Cost(3→1) = 0 *)
Definition rg_cost_4to2 : Q :=
  0 * (1#4) + 1 * (1#4) + 1 * (1#4) + 0 * (1#4).

Lemma rg_cost_4to2_value : rg_cost_4to2 == 1 # 2.
Proof. unfold rg_cost_4to2. lra. Qed.

(** The typed-in cost of the step 4→2 is positive.
    Reading: coarsening merges two distinctions of the fine level into one.
    A link between this cost and indivisibility of distinction is a horizon *)
Theorem rg_cost_positive : 0 < rg_cost_4to2.
Proof. unfold rg_cost_4to2. lra. Qed.

(** RG plan is non-negative *)
Lemma rg_plan_nonneg : forall i j, 0 <= rg_plan_4to2 i j.
Proof.
  intros i j. unfold rg_plan_4to2.
  destruct i as [|[|[|[|i']]]]; destruct j as [|[|j']]; lra.
Qed.

(** Uniform → uniform under RG:
    1/4 + 1/4 = 1/2 for each coarse block *)
Lemma rg_marginal_coarse_0 :
  rg_plan_4to2 0%nat 0%nat + rg_plan_4to2 1%nat 0%nat +
  rg_plan_4to2 2%nat 0%nat + rg_plan_4to2 3%nat 0%nat == 1#2.
Proof. vm_compute. reflexivity. Qed.

Lemma rg_marginal_coarse_1 :
  rg_plan_4to2 0%nat 1%nat + rg_plan_4to2 1%nat 1%nat +
  rg_plan_4to2 2%nat 1%nat + rg_plan_4to2 3%nat 1%nat == 1#2.
Proof. vm_compute. reflexivity. Qed.

(* ================================================================== *)
(*  RG ENTROPY: COARSENING LOSES INFORMATION                           *)
(* ================================================================== *)

(** Fine state: more distinctions = more entropy possible
    Coarse state: fewer distinctions = less entropy *)

Definition entropy_uniform_2pt : Q :=
  discrete_entropy [1#2; 1#2].

Definition entropy_uniform_3pt : Q :=
  discrete_entropy (uniform 2).

Lemma entropy_2pt_value : entropy_uniform_2pt == 2#3.
Proof. unfold entropy_uniform_2pt, discrete_entropy, entropy_term, ln_pade11. vm_compute. reflexivity. Qed.

Lemma entropy_3pt_value : entropy_uniform_3pt == 1.
Proof. unfold entropy_uniform_3pt. exact entropy_uniform_2. Qed.

(** More points = more entropy *)
Theorem entropy_2pt_le_3pt :
  entropy_uniform_2pt <= entropy_uniform_3pt.
Proof. rewrite entropy_2pt_value. rewrite entropy_3pt_value. lra. Qed.

Theorem entropy_2pt_lt_3pt :
  entropy_uniform_2pt < entropy_uniform_3pt.
Proof. rewrite entropy_2pt_value. rewrite entropy_3pt_value. lra. Qed.

(* ================================================================== *)
(*  CONNECTION TO EXISTING RG                                          *)
(* ================================================================== *)

(** READING:
    The step 4→2 merges distinctions of the fine level.
    - Its typed-in cost is positive (rg_cost_positive)
    - Two points carry less approximate entropy than three (entropy_2pt_lt_3pt)
    - Irreversibility of the RG flow is not stated in this file

    Files on neighbouring subjects:
    1. ArrowFromDistinction (removed on 2027-01-01) (not imported)
    2. IndivisibleDistinction (not imported)
    3. ProcessOptimalTransport → the type TransportPlan used here; the cost is typed by hand
    4. LatticeRG (removed on 2027-01-01) (not imported)

    Irreversibility of RG as a consequence of indivisibility of distinction is a horizon:
    no theorem here derives it.
    The step merges two distinctions into one (coarsen);
    a reverse step (refine) is not defined in this file. *)

Theorem rg_cost_positive_and_entropy_lt :
  (* RG step has positive cost *)
  0 < rg_cost_4to2 /\
  (* Coarsening loses entropy capacity *)
  entropy_uniform_2pt < entropy_uniform_3pt.
Proof.
  split.
  - exact rg_cost_positive.
  - exact entropy_2pt_lt_3pt.
Qed.
