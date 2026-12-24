(** * RGOTSynthesis.v — Values for one heat step and two coarsening steps
    Elements: rg_ot_unified
    Roles (intended): heat = entropy gradient flow, RG = coarsening transport
    Rules (intended): both irreversible from indivisibility; in the file: comparisons of numbers
    Status:   Stdlib
    STATUS: 4 Qed, 0 Admitted, 0 new axioms
    Author: Horsocrates | Date: March 2026
*)

From Stdlib Require Import QArith Lia ZArith List.
From Stdlib Require Import Lqa.
Import ListNotations.
From ToS Require Import stdlib.ProcessOptimalTransport.
From ToS Require Import stdlib.DiscreteEntropy.
From ToS Require Import stdlib.DiscreteGradientFlow.
From ToS Require Import stdlib.GradientFlowSynthesis.
From ToS Require Import stdlib.RGOptimalTransport.
From ToS Require Import stdlib.RGTransportProcess.

Open Scope Q_scope.

(** HEAT, COARSENING, DISTINCTION: THE INTENDED CONNECTION

  THREE PROCESSES SIDE BY SIDE:

  1. HEAT STEP (three points)
     each value is replaced by the average of the three
     in the file: one step, (1, 0, 0) to (1/3, 1/3, 1/3)
     entropy (with a Padé fraction for ln) goes from 0 to 1

  2. COARSENING
     merging four points into two costs 1/2
     the coupling follows u ↦ 2u − u²/4: 1, 7/4, 175/64
     the cost of a step is the change of the coupling: 3/4, 63/64

  3. DISTINCTION PROCESS (in words only)
     each step = one indivisible act
     the arrow = structural asymmetry
     no statement below mentions it

  INTENDED READING, NOT PROVED:
  the irreversible spreading/coarsening of distinction.

  Heat equation spreads mass (equilibration).
  RG changes the coupling (coarsening).
  Irreversibility: here two inequalities between entropies, 0 < 1 and 2/3 < 1.
  Quantized cost: not shown.
  Computable: yes, the lattice is finite and the numbers are in Q.

  INTENDED CHAIN (the arrows are a horizon):
  A = exists → Distinction (co-constituted, indivisible)
    → nat (counting) → processes (nat→Q)
    → OT (transport cost between distributions)
    → Gradient flow (entropy increases)
    → RG flow (coarsening = transport between scales)
    → Irreversibility (arrow of time)
    → Second law (not derived in this file) *)

Theorem rg_ot_unified :
  (* Heat increases entropy *)
  discrete_entropy (delta 2 0) < discrete_entropy (uniform 2) /\
  (* RG has positive cost *)
  0 < rg_cost_4to2 /\
  (* The RG step at n = 0 costs > 0 *)
  0 < rg_transport_cost 0 /\
  (* The entropy of the uniform distribution on three points is 1 *)
  discrete_entropy (uniform 2) == 1.
Proof.
  split; [|split; [|split]].
  - rewrite entropy_delta_2_0. rewrite entropy_uniform_2. lra.
  - exact rg_cost_positive.
  - exact rg_step_cost_positive_0.
  - exact entropy_uniform_2.
Qed.

(** Heat and RG: four inequalities between numbers *)
Theorem irreversibility_unified :
  (* Heat: entropy strictly increases *)
  discrete_entropy (heat_process [1; 0; 0] 0) <
  discrete_entropy (heat_process [1; 0; 0] 1) /\
  (* The uniform distribution on 2 points has less entropy than on 3 *)
  entropy_uniform_2pt < entropy_uniform_3pt /\
  (* RG: the coupling changes at the steps n = 0 and n = 1 *)
  0 < rg_transport_cost 0 /\
  0 < rg_transport_cost 1.
Proof.
  split; [|split; [|split]].
  - exact gradient_flow_arrow.
  - exact entropy_2pt_lt_3pt.
  - exact rg_step_cost_positive_0.
  - exact rg_step_cost_positive_1.
Qed.

(** Exact Q values: everything computable *)
Theorem exact_computations :
  (* Entropy values *)
  discrete_entropy (delta 2 0) == 0 /\
  discrete_entropy (uniform 2) == 1 /\
  entropy_uniform_2pt == 2#3 /\
  (* OT cost of heat step *)
  transport_cost heat_plan lattice_cost 2 == 1 /\
  (* RG cost *)
  rg_cost_4to2 == 1#2 /\
  (* RG transport costs *)
  rg_transport_cost 0 == 3#4 /\
  rg_transport_cost 1 == 63#64.
Proof.
  split; [|split; [|split; [|split; [|split; [|split]]]]].
  - exact entropy_delta_2_0.
  - exact entropy_uniform_2.
  - exact entropy_2pt_value.
  - exact heat_plan_cost.
  - exact rg_cost_4to2_value.
  - exact rg_cost_step_0.
  - exact rg_cost_step_1.
Qed.

(** Coupling evolution: three values of u ↦ 2u - u^2/4 from u = 1; they grow *)
Theorem coupling_evolution :
  coupling_local 1 0 == 1 /\
  coupling_local 1 1 == 7#4 /\
  coupling_local 1 2 == 175#64 /\
  coupling_local 1 0 < coupling_local 1 1 /\
  coupling_local 1 1 < coupling_local 1 2.
Proof.
  split; [|split; [|split; [|split]]].
  - exact coupling_local_0.
  - exact coupling_local_1.
  - exact coupling_local_2.
  - exact coupling_increasing_01.
  - exact coupling_increasing_12.
Qed.
