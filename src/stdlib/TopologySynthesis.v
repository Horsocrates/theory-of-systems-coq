(** * TopologySynthesis.v — One overlap product, two parity labels, one comparison
    Elements: Berry curvature, Chern number, topological distinction
    Roles (intended): unify lattice Berry phase with distinction structure; here on typed-in vectors
    Rules (intended): Berry plaquette → Chern parity → distinction; in the file: three checks
    Status:   Stdlib
    STATUS: 5 Qed, 0 Admitted, 0 new axioms
    Author: Horsocrates | Date: March 2026
*)

From Stdlib Require Import QArith Qabs.
From Stdlib Require Import Lqa.
From ToS Require Import stdlib.LatticeBerryCurvature.
From ToS Require Import stdlib.ChernNumber.
From ToS Require Import stdlib.TopologicalDistinction.
Open Scope Q_scope.

(* ================================================================== *)
(*  THREE CHECKS: OVERLAPS, PARITY AT m = 1, 5, COMPARISON            *)
(* ================================================================== *)

Lemma berry_plaquette_well_defined :
  0 < plaquette_product.
Proof. exact plaquette_positive. Qed.

Lemma chern_classifies_m1 :
  is_topological 1 = true.
Proof. exact topological_m1. Qed.

Lemma chern_classifies_m5 :
  is_topological 5 = false.
Proof. exact trivial_m5. Qed.

Lemma distinction_from_chern :
  phases_distinct 1 5 = true.
Proof. exact distinct_1_5. Qed.

Theorem topology_grand_synthesis :
  (* The product of four overlaps of typed-in vectors is positive *)
  0 < plaquette_product /\
  (* The parity label at m = 1 and at m = 5 *)
  is_topological 1 = true /\
  is_topological 5 = false /\
  (* The labels at 1 and 5 differ *)
  phases_distinct 1 5 = true.
Proof.
  split; [exact berry_plaquette_well_defined|].
  split; [exact chern_classifies_m1|].
  split; [exact chern_classifies_m5|].
  exact distinction_from_chern.
Qed.
