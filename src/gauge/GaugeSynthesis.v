(* ========================================================================= *)
(*        GAUGE SYNTHESIS — Integration of Lattice Gauge Theory              *)
(*                                                                            *)
(*  Collects the results on the 1+1D U(1) model into a single summary.       *)
(*  Key theorem: lattice_gauge_main — six facts, K=2, quadratic action.      *)
(*                                                                           *)
(*  STATUS: 10 Qed, 0 Admitted                                               *)
(*  AXIOMS: none                                                              *)
(*  Author: Horsocrates | Date: March 2026                                    *)
(* ========================================================================= *)

From Stdlib Require Import QArith QArith.Qabs List Lia ZArith.
From Stdlib Require Import Lqa.
Import ListNotations.
Open Scope Q_scope.

From ToS Require Import LinearAlgebra.
From ToS Require Import CauchyReal.
From ToS Require Import physics.InnerProductSpace.
From ToS Require Import physics.Orthogonality.
From ToS Require Import physics.QObservable.
From ToS Require Import physics.QState.
From ToS Require Import linalg.MatrixOps.
From ToS Require Import linalg.EigenvalueTheory.
From ToS Require Import projective.ProjectiveSystem.
From ToS Require Import gauge.LatticeStructure.
From ToS Require Import gauge.GaugeField.
From ToS Require Import gauge.WilsonAction.
From ToS Require Import gauge.TransferMatrix.
From ToS Require Import gauge.MassGapProcess.

(* ========================================================================= *)
(*  PART I: End-to-end pipeline                                               *)
(* ========================================================================= *)

(** Lattice → Gauge field → Wilson action → Transfer matrix → Mass gap *)

(** Step 1: Lattice has periodic boundary conditions *)
Lemma pipeline_lattice : forall N x,
  (x < N)%nat -> wrap N x = x.
Proof.
  intros N x H. apply Nat.mod_small. exact H.
Qed.

(** Step 2: Gauge field action is gauge-invariant *)
Lemma pipeline_gauge_invariance : forall N beta g phi,
  wilson_action_quad N beta (gauge_transform N g phi) ==
  wilson_action_quad N beta g.
Proof.
  exact action_gauge_invariant.
Qed.

(** Step 3: Hessian captures physical mode *)
Lemma pipeline_hessian : forall beta,
  is_eigenvalue (hessian_1plaq beta) 0 /\
  is_eigenvalue (hessian_1plaq beta) (2 * beta).
Proof.
  intros beta. split.
  - exact (hessian_eigenvalue_zero beta).
  - exact (hessian_eigenvalue_2beta beta).
Qed.

(** Step 4: Transfer matrix has eigenvalue gap *)
Lemma pipeline_transfer : forall beta,
  is_eigenvalue (transfer_2x2 beta) (2 - beta * (1#8)) /\
  is_eigenvalue (transfer_2x2 beta) (beta * (1#8)).
Proof.
  intros beta. split.
  - exact (transfer_2x2_eigenvalue_0 beta).
  - exact (transfer_2x2_eigenvalue_1 beta).
Qed.

(** Step 5: Mass gap is positive *)
Lemma pipeline_mass_gap : forall beta,
  0 < beta -> beta < 8 -> 0 < mass_gap_2x2 beta.
Proof.
  exact mass_gap_2x2_positive.
Qed.

(* ========================================================================= *)
(*  PART II: Physics interpretation                                           *)
(* ========================================================================= *)

(** For 0 < β <= 1 the difference is at least 3/2 *)
Lemma confinement_regime : forall beta,
  0 < beta -> beta <= 1 ->
  (3 # 2) <= mass_gap_2x2 beta /\ 0 < mass_gap_2x2 beta.
Proof.
  intros beta H1 H2. split.
  - exact (strong_coupling_large_gap beta H1 H2).
  - apply mass_gap_2x2_positive; lra.
Qed.

(** At β = 8 the two eigenvalues of the 2×2 matrix are equal *)
Lemma deconfinement_transition :
  mass_gap_2x2 8 == 0.
Proof.
  exact gap_vanishes_at_8.
Qed.

(** Below β = 8 the difference takes values smaller than any ε *)
Lemma continuous_transition : forall eps,
  0 < eps ->
  exists beta, 0 < beta /\ beta < 8 /\ mass_gap_2x2 beta < eps.
Proof.
  exact continuum_limit_gap.
Qed.

(* ========================================================================= *)
(*  PART III: Main theorems                                                    *)
(* ========================================================================= *)

(** MAIN SUMMARY OF THE 1+1D MODEL

    For 1+1D U(1) lattice gauge theory with K=2 discretization:
    1. The quadratic action is gauge-invariant
    2. The transfer matrix is symmetric with eigenvalues 2-β/8 and β/8
    3. Their difference Δ = 2 - β/4 is positive for 0 < β < 8
    4. It is zero at β = 8, where the two eigenvalues are equal
    (a projective system for a growing lattice: horizon) *)
Theorem lattice_gauge_main :
  (* Gauge invariance *)
  (forall N beta g phi,
    wilson_action_quad N beta (gauge_transform N g phi) ==
    wilson_action_quad N beta g) /\
  (* Transfer matrix symmetry *)
  (forall beta, is_symmetric (transfer_2x2 beta)) /\
  (* Eigenvalues *)
  (forall beta, is_eigenvalue (transfer_2x2 beta) (2 - beta * (1#8))) /\
  (forall beta, is_eigenvalue (transfer_2x2 beta) (beta * (1#8))) /\
  (* Mass gap positive *)
  (forall beta, 0 < beta -> beta < 8 -> 0 < mass_gap_2x2 beta) /\
  (* Equal eigenvalues at β = 8 *)
  (mass_gap_2x2 8 == 0).
Proof.
  split; [exact action_gauge_invariant |].
  split; [exact transfer_2x2_symmetric |].
  split; [exact transfer_2x2_eigenvalue_0 |].
  split; [exact transfer_2x2_eigenvalue_1 |].
  split; [exact mass_gap_2x2_positive |].
  exact gap_vanishes_at_8.
Qed.

(** Connection theorem: mass gap and eigenvector orthogonality *)
Theorem mass_gap_eigenvector_theorem :
  (* Mass gap formula *)
  (forall beta, mass_gap_2x2 beta == 2 - beta * (1 # 4)) /\
  (* Eigenvectors orthogonal *)
  (dot_product (qvec2 1 1) (qvec2 1 (-(1))) == 0) /\
  (* Mass gap monotone in β *)
  (forall beta1 beta2,
    0 < beta1 -> beta1 < beta2 -> beta2 < 8 ->
    mass_gap_2x2 beta2 < mass_gap_2x2 beta1).
Proof.
  split; [exact mass_gap_2x2_formula |].
  split; [exact eigenvectors_orthogonal |].
  exact gap_monotone_beta.
Qed.

(** End marker *)
(* June 2026: "total_count" tail-stamp deleted -- it was a self-equality/numerology sham or a duplicate alias; real content (if any) lives under its honest name in this file. *)

(* ========================================================================= *)
(*  SUMMARY                                                                    *)
(*  10 Qed, 0 Admitted                                                       *)
(*                                                                            *)
(*  Part I: pipeline_lattice, pipeline_gauge_invariance, pipeline_hessian,   *)
(*          pipeline_transfer, pipeline_mass_gap (5)                         *)
(*  Part II: confinement_regime, deconfinement_transition,                   *)
(*           continuous_transition (3)                                       *)
(*  Part III: lattice_gauge_main, mass_gap_eigenvector_theorem,              *)
(*            tail-stamp removed                                                *)
(* ========================================================================= *)
