(** * ConvergenceSynthesis.v — Lattice convergence rate synthesis
    Elements: convergence_synthesis
    Roles:    costs of two refinement steps (convergence to the continuum is not proved)
    Rules:    Each refinement = one act of distinction (splitting sites)
    Status:   Stdlib
    STATUS: 3 Qed, 0 Admitted, 0 new axioms
    Author: Horsocrates | Date: March 2026
*)

From Stdlib Require Import QArith Lia ZArith.
From Stdlib Require Import Lqa.
From ToS Require Import stdlib.ProcessOptimalTransport.
From ToS Require Import stdlib.WassersteinConvergence.
From ToS Require Import stdlib.WassersteinRefinement.

Open Scope Q_scope.

(** CONVERGENCE SYNTHESIS

  Two refinement steps of a lattice: 2 to 4 sites and 4 to 8 sites.
  Each refinement = one act of distinction (splitting sites).

  CONTEXT (not formalized here):
  Regge calculus: error = O(l^2) where l = lattice spacing.
  After n doublings: l = l_0/2^n.
  Our transport_cost measures the cost of a given plan per refinement.
  The error (deviation from the continuum) is not defined in this file.

  Proved exactly over Q: the costs only. *)

Theorem convergence_synthesis :
  (* Refinement 2to4 has cost 1 *)
  transport_cost refinement_plan_2to4 lattice_cost 3 == 1 /\
  (* Refinement 4to8 has cost 2 *)
  transport_cost refinement_plan_4to8 lattice_cost 7 == 2 /\
  (* Cost scales with lattice size *)
  transport_cost refinement_plan_4to8 lattice_cost 7 ==
    2 * transport_cost refinement_plan_2to4 lattice_cost 3 /\
  (* Each step costs > 0 *)
  0 < transport_cost refinement_plan_2to4 lattice_cost 3.
Proof.
  split; [|split; [|split]].
  - exact refinement_cost_2to4.
  - exact refinement_cost_4to8.
  - exact refinement_cost_scaling.
  - exact refinement_cost_positive.
Qed.

Theorem convergence_total_grows :
  total_refinement 0 == 0 /\
  total_refinement 1 == 1 /\
  total_refinement 2 == 3.
Proof.
  split; [|split].
  - exact total_refinement_0.
  - exact total_refinement_1.
  - exact total_refinement_2.
Qed.

(** Transport cost per site.
    Cost per site at K=2: 1/2 = 0.5.
    Cost per site at K=4: 2/4 = 0.5.
    The two values are equal.
    Nothing about an error or its decrease is proved here. *)
Lemma per_site_cost_2to4 :
  transport_cost refinement_plan_2to4 lattice_cost 3 / 2 == 1 # 2.
Proof. rewrite refinement_cost_2to4. vm_compute. reflexivity. Qed.
