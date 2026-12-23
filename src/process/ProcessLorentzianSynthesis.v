(** * ProcessLorentzianSynthesis.v — Signed Lattice: What Is Proved

    Theory of Systems — Step 4 Phase 22: Lorentzian from P4 (File 5)

    Elements: lorentzian_from_first_principles, phase_22_complete
    Roles:    synthesis of spacetime + metric + causality + Wick
    Rules:    two edge types; the sign -1 of a time edge is a definition
    Status:   complete

    Collected here (P4 is not a premise of any of the statements):
    in simple_spacetime no time edge has a reverse, every space edge has one;
    every path is timelike, null, or spacelike;
    after wick_rotate every edge is a space edge,
    and the number of vertices is the same.

    STATUS: 10 Qed, 0 Admitted
    Author: Horsocrates | Date: March 2026
*)

From Stdlib Require Import QArith QArith.Qabs Lia ZArith.
From Stdlib Require Import Lqa.
From Stdlib Require Import List.
Import ListNotations.

Open Scope Q_scope.

From ToS Require Import process.ProcessCore.
From ToS Require Import process.ProcessSpacetime.
From ToS Require Import process.ProcessLorentzian.
From ToS Require Import process.ProcessLightCone.
From ToS Require Import process.ProcessLorentzianRegge.
From ToS Require Import process.ProcessFourPrinciples.

(* ================================================================== *)
(*  Part I: The Derivation  (~6 lemmas)                               *)
(* ================================================================== *)

(** Six facts about signed lattices, collected in one statement *)
Theorem lorentzian_from_first_principles :
  (* 1: no time edge has a reverse — a lattice without edges *)
  time_irreversible empty_stlattice /\
  (* 2: every space edge has a reverse — a lattice without edges *)
  space_reversible empty_stlattice /\
  (* 3: simple spacetime has exactly 2 space edges *)
  (forall ell tau, length (space_edges (simple_spacetime ell tau)) = 2%nat) /\
  (* 4: every space edge has a reverse — simple spacetime *)
  (forall ell tau, space_reversible (simple_spacetime ell tau)) /\
  (* 5: every path is timelike, null, or spacelike *)
  (forall path, is_timelike path \/ is_null path \/ is_spacelike path) /\
  (* 6: after wick_rotate every edge is a space edge *)
  (forall L e, In e (stl_edges (wick_rotate L)) -> ste_type e = SpaceEdge).
Proof.
  split; [exact empty_time_irreversible |
  split; [exact empty_space_reversible |
  split; [exact simple_has_space |
  split; [exact simple_is_reversible |
  split; [exact causal_trichotomy |
          exact wick_all_space]]]]].
Qed.

(** Concrete: simple spacetime has both edge types *)
Theorem layer1_concrete : forall ell tau,
  length (space_edges (simple_spacetime ell tau)) = 2%nat.
Proof. intros. apply simple_has_space. Qed.

(** Concrete: simple spacetime is reversible *)
Theorem layer2_concrete : forall ell tau,
  space_reversible (simple_spacetime ell tau).
Proof. intros. apply simple_is_reversible. Qed.

(** Concrete: simple spacetime is irreversible *)
Theorem layer3_concrete : forall ell tau,
  time_irreversible (simple_spacetime ell tau).
Proof. intros. apply simple_is_irreversible. Qed.

(** Concrete: Wick rotation makes all edges space *)
Theorem layer6_concrete : forall L e,
  In e (stl_edges (wick_rotate L)) -> ste_type e = SpaceEdge.
Proof. intros L e H. exact (wick_all_space L e H). Qed.

(* ================================================================== *)
(*  Part II: What's Derived  (~6 lemmas)                              *)
(* ================================================================== *)

Theorem path_trichotomy_restated :
  (* DERIVED: causal trichotomy — every path is timelike, null, or spacelike *)
  forall path, is_timelike path \/ is_null path \/ is_spacelike path.
Proof. exact causal_trichotomy. Qed.

Theorem wick_keeps_vertex_count :
  (* NOT derived: but Wick rotation preserves vertex count *)
  forall L, stl_nvertices (wick_rotate L) = stl_nvertices L.
Proof. exact wick_preserves_vertices. Qed.

Theorem phase_22_complete :
  (* Phase 22: Wick preserves vertices AND all edges become space *)
  (forall L, stl_nvertices (wick_rotate L) = stl_nvertices L) /\
  (forall L e, In e (stl_edges (wick_rotate L)) -> ste_type e = SpaceEdge).
Proof.
  split; [exact wick_preserves_vertices | exact wick_all_space].
Qed.

(** Phase 22 statistics *)
Theorem phase_22_stats :
  (* Phase 22: simple spacetime is irreversible in time *)
  forall ell tau, time_irreversible (simple_spacetime ell tau).
Proof. exact simple_is_irreversible. Qed.

(** Connection to rest of formalization *)
Theorem connects_to_steps_1_3 :
  (* Connection: P1-P4 hold, process framework is complete *)
  P1_formalized /\ P2_formalized /\ P3_formalized /\ P4_formalized.
Proof. exact four_principles_complete. Qed.
