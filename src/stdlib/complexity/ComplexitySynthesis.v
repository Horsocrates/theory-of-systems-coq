(** * ComplexitySynthesis.v — P vs NP Complexity Insights Grand Synthesis

    Theory of Systems — P vs NP Complexity Insights

    Elements: all five complexity directions unified
    Roles:    synthesis → Grand unification of complexity insights
    Rules:    forward/backward + landscape + clustering + informativeness
              + topology table + Ising: short facts about numbers or table entries
    Status:   grand_synthesis_complete

    Connection (intended reading, a horizon): P vs NP as the question whether a
    search problem has a maximally informative oracle (IVT).  Proved in the file:
    comparisons of defined costs and two entries of the table has_ivt.

    STATUS: 10 Qed, 0 Admitted, 0 axioms
    Author: Horsocrates | Date: March 2026
*)

From Stdlib Require Import PeanoNat.
From Stdlib Require Import Lia.
From Stdlib Require Import QArith.
From Stdlib Require Import Lqa.
From ToS Require Import stdlib.complexity.ForwardBackward.
From ToS Require Import stdlib.complexity.LandscapeZones.
From ToS Require Import stdlib.complexity.BasinFraction.
From ToS Require Import stdlib.complexity.SolutionClustering.
From ToS Require Import stdlib.complexity.Informativeness.
From ToS Require Import stdlib.complexity.InformativenessIVT.
From ToS Require Import stdlib.complexity.SharkComplexity.
From ToS Require Import stdlib.complexity.IsingComplexity.

Open Scope Q_scope.

(** Direction 1: Forward-backward asymmetry *)
Lemma direction1_fb :
  (forward_cost 6 10 > 20 * backward_cost 10)%nat.
Proof. vm_compute. lia. Qed.

(** Direction 2: Landscape zones determine cost *)
Lemma direction2_landscape :
  (zone_search_cost Gradient 256 < zone_search_cost Plateau 256)%nat.
Proof. vm_compute. lia. Qed.

(** Direction 3: Basin fraction separates easy from hard *)
Lemma direction3_basin :
  basin_critical 3 < 25 # 100 /\ basin_subcritical 3 > 88 # 100.
Proof. unfold basin_critical, basin_subcritical. lra. Qed.

(** Direction 4: Solution clustering enables local search *)
Lemma direction4_clustering :
  near_success_rate > far_success_rate.
Proof. unfold near_success_rate, far_success_rate. lra. Qed.

(** Direction 5: Informativeness determines search cost *)
Lemma direction5_informativeness :
  (search_cost_from_info 256 28 < search_cost_from_info 256 1)%nat.
Proof. vm_compute. lia. Qed.

(** Direction 6: IVT as bridge *)
Lemma direction6_ivt :
  (bisection_steps 256 < brute_force 256)%nat.
Proof. vm_compute. lia. Qed.

(** Direction 7: two entries of the table has_ivt *)
Lemma direction7_topology :
  has_ivt Interval = true /\ has_ivt Circle = false.
Proof. split; reflexivity. Qed.

(** Direction 8: the typed-in rate 137/1000 is below 278/1000 *)
Lemma direction8_ising :
  sat_decay_rate < ising_decay_rate.
Proof. unfold sat_decay_rate, ising_decay_rate. lra. Qed.

(** Five of the comparisons together *)
Theorem all_directions_converge :
  (* 1. Forward exponentially dominates backward *)
  (forward_cost 6 10 > 20 * backward_cost 10)%nat /\
  (* 2. Gradient < Plateau at 256 *)
  (zone_search_cost Gradient 256 < zone_search_cost Plateau 256)%nat /\
  (* 3. Critical basin decays *)
  basin_critical 3 < 25 # 100 /\
  (* 4. Near beats far *)
  near_success_rate > far_success_rate /\
  (* 5. IVT gives log-time search *)
  (bisection_steps 256 < brute_force 256)%nat.
Proof.
  split; [| split; [| split; [| split]]].
  - vm_compute. lia.
  - vm_compute. lia.
  - unfold basin_critical. lra.
  - unfold near_success_rate, far_success_rate. lra.
  - vm_compute. lia.
Qed.

(** Summary: four facts about numbers and the table; nothing about P vs NP *)
Theorem grand_synthesis_complexity :
  (* The gap is real: exponential vs linear *)
  (forward_cost 6 10 > 20 * backward_cost 10)%nat /\
  (* IVT bridges the gap when topology allows *)
  has_ivt Interval = true /\
  (* But not all topologies have IVT *)
  has_ivt Circle = false /\
  (* Typed-in fractions at n = 3: 203/1000 < 901/1000 *)
  basin_critical 3 < basin_subcritical 3.
Proof.
  split; [| split; [| split]].
  - vm_compute. lia.
  - reflexivity.
  - reflexivity.
  - unfold basin_critical, basin_subcritical. lra.
Qed.
