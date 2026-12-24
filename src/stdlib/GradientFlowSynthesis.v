(** * GradientFlowSynthesis.v — One equal-spreading step on three points: three numbers
    Elements: gradient_flow_synthesis
    Roles:    Puts entropy, transport cost and mass of one step side by side
    Rules:    One step from (1,0,0); PDE view and gradient flow are a horizon
    Status:   Stdlib
    STATUS: 5 Qed, 0 Admitted, 0 new axioms
    Author: Horsocrates | Date: March 2026
*)

From Stdlib Require Import QArith Lia ZArith List.
From Stdlib Require Import Lqa.
Import ListNotations.
From ToS Require Import stdlib.ProcessOptimalTransport.
From ToS Require Import stdlib.WassersteinProcess.
From ToS Require Import stdlib.DiscreteEntropy.
From ToS Require Import stdlib.DiscreteGradientFlow.

Open Scope Q_scope.

(** ★★★ ONE STEP ON THREE POINTS ★★★

  What is computed for the step (1,0,0) -> (1/3,1/3,1/3):
  1. A PROCESS: state at each step is a list of rationals
  2. A TRANSPORT PLAN: its cost with |i-j| is 1 (minimality is not proved)
  3. AN ENTROPY VALUE: 0 before the step, 1 after it
  4. MASS: the shares add up to 1 after the step

  Three views meant by the title, not proved to agree here:
    PDE view: ∂ρ/∂t = Δρ (heat equation) — a horizon
    OT view:  a minimizing step for W₂ and entropy — a horizon
    ToS view: each step read as one act of distinction-spreading

  All values are exact rationals. No floating point.

  Connection to ArrowFromDistinction, as a reading only:
    entropy increases in this one step
    from this one starting point;
    the second law in general is not proved here *)

Theorem gradient_flow_synthesis :
  (* Entropy values: delta < uniform *)
  discrete_entropy (delta 2 0) < discrete_entropy (uniform 2) /\
  (* This plan has cost 1 with |i-j| *)
  transport_cost heat_plan lattice_cost 2 == 1 /\
  (* Entropy of the uniform distribution on three points is 1 *)
  discrete_entropy (uniform 2) == 1.
Proof.
  split; [|split].
  - rewrite entropy_delta_2_0. rewrite entropy_uniform_2. lra.
  - exact heat_plan_cost.
  - exact entropy_uniform_2.
Qed.

(** The step from (1,0,0) preserves total mass *)
Lemma heat_preserves_mass :
  list_sum (heat_step_3 [1; 0; 0]) == 1.
Proof. exact heat_step_preserves_sum. Qed.

(** Entropy after the step equals the entropy of the uniform distribution *)
Lemma equilibrium_is_max_entropy :
  discrete_entropy (heat_step_3 [1; 0; 0]) == discrete_entropy (uniform 2).
Proof.
  rewrite heat_step_delta_entropy. rewrite entropy_uniform_2. reflexivity.
Qed.

(** One comparison: entropy at step 0 and at step 1 from (1,0,0) *)
Theorem second_law_on_lattice :
  (* Entropy at step 0 ≤ entropy at step 1 *)
  discrete_entropy (heat_process [1; 0; 0] 0) <=
  discrete_entropy (heat_process [1; 0; 0] 1).
Proof.
  exact heat_entropy_monotone.
Qed.

Lemma gradient_flow_arrow :
  (* Strict increase in this one step; irreversibility is not defined *)
  discrete_entropy (heat_process [1; 0; 0] 0) <
  discrete_entropy (heat_process [1; 0; 0] 1).
Proof.
  rewrite heat_process_entropy_0. rewrite heat_process_entropy_1. lra.
Qed.
