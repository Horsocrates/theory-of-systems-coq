(* ========================================================================= *)
(*        QOBSERVABLE — Quantum Observables as Symmetric Matrix Processes   *)
(*                                                                          *)
(*  Part of: Theory of Systems — Process Physics (Phase 3A)                 *)
(*                                                                          *)
(*  An observable is a process (nat → QMat dim dim) of symmetric matrices   *)
(*  whose entries are component-wise Cauchy.  This models real symmetric     *)
(*  operators on finite-dimensional spaces over Q (no complex entries).      *)
(*                                                                          *)
(*  Elements: QObservable, matrix entry access, identity/diagonal matrices  *)
(*  Roles:    observable → measurable quantity in quantum mechanics         *)
(*  Rules:    symmetry (self-adjoint), entry-wise Cauchy convergence        *)
(*  Status:   diagonal observable | identity observable | general           *)
(*                                                                          *)
(*  STATUS: 7 Qed, 0 Admitted                                                *)
(*  AXIOMS: none (purely constructive over Q)                               *)
(*  Author: Horsocrates | Date: March 2026                                  *)
(* ========================================================================= *)

From Stdlib Require Import QArith Qabs List Lia ZArith.
From Stdlib Require Import Lqa.
Import ListNotations.
Open Scope Q_scope.

From ToS Require Import LinearAlgebra.
From ToS Require Import CauchyReal.
From ToS Require Import linalg.InnerProductSpace.
From ToS Require Import linalg.Orthogonality.
From ToS Require Export linalg.BasisAndMatrices.
From ToS Require Import physics.QState.

(* ========================================================================= *)
(*  SECTION 1: Matrix Entry Access                                          *)
(* ========================================================================= *)

(* 24.12.2026: mat_row, mat_entry, nth_map_general and mat_vec_mul_nth stand in
   linalg/BasisAndMatrices.v (exported above). *)

(* ========================================================================= *)
(*  SECTION 2: Symmetric Matrices                                           *)
(* ========================================================================= *)

(* 24.12.2026: is_symmetric stands in
   linalg/BasisAndMatrices.v (exported above). *)

(* ========================================================================= *)
(*  SECTION 3: Observable Definition                                        *)
(* ========================================================================= *)

(** A quantum observable of dimension dim: a process of symmetric matrices
    whose entries converge (entry-wise Cauchy) *)
Record QObservable (dim : nat) := mkQObservable {
  obs_seq : nat -> QMat dim dim;
  obs_symmetric : forall k, is_symmetric (obs_seq k);
  obs_cauchy : forall i j, (i < dim)%nat -> (j < dim)%nat ->
    is_cauchy (fun k => mat_entry (obs_seq k) i j)
}.

(** Access observable matrix at step k *)
Definition obs_at {dim} (A : QObservable dim) (k : nat) : QMat dim dim :=
  obs_seq dim A k.

(** Observable action on a state vector at step k *)
Definition obs_action_at {dim} (A : QObservable dim) (s : QState dim) (k : nat) : QVec dim :=
  mat_vec_mul (obs_at A k) (state_at s k).

(** Observable symmetry at each step *)
Lemma obs_symmetric_at : forall {dim} (A : QObservable dim) k i j,
  (i < dim)%nat -> (j < dim)%nat ->
  mat_entry (obs_at A k) i j == mat_entry (obs_at A k) j i.
Proof.
  intros dim A k i j Hi Hj. unfold obs_at.
  apply (obs_symmetric dim A k). exact Hi. exact Hj.
Qed.

(* ========================================================================= *)
(*  SECTION 4: Identity Observable                                          *)
(* ========================================================================= *)

(* 24.12.2026: id_mat, id_mat_entry and id_mat_symmetric stand in
   linalg/BasisAndMatrices.v (exported above). *)

(** Identity observable: constant process of identity matrix *)
Definition id_observable (dim : nat) : QObservable dim.
Proof.
  refine (mkQObservable dim (fun _ => id_mat dim) _ _).
  - intro k. exact (id_mat_symmetric dim).
  - intros i j Hi Hj. intros eps Heps.
    exists 0%nat. intros m p _ _.
    setoid_replace (mat_entry (id_mat dim) i j - mat_entry (id_mat dim) i j)
      with 0 by ring.
    rewrite Qabs_pos; lra.
Defined.

(* 24.12.2026: fold_left_Qplus_single_val and dot_basis_extracts stand in
   linalg/BasisAndMatrices.v (exported above). *)

(** Identity acts as identity — using dot_basis_extracts *)
Lemma id_action_identity : forall dim (s : QState dim) k i,
  (i < dim)%nat ->
  qv_nth (obs_action_at (id_observable dim) s k) i ==
  qv_nth (state_at s k) i.
Proof.
  intros dim s k i Hi.
  unfold obs_action_at, obs_at. simpl.
  rewrite mat_vec_mul_nth; [| exact Hi].
  unfold mat_row, id_mat. simpl.
  rewrite (nth_map_general _ (seq 0 _) 0%nat _ i); [| rewrite seq_length; exact Hi].
  rewrite seq_nth; [| exact Hi]. simpl.
  apply dot_basis_extracts. exact Hi.
Qed.

(* ========================================================================= *)
(*  SECTION 5: Diagonal Observable                                          *)
(* ========================================================================= *)

(* 24.12.2026: diag_mat, diag_mat_entry and diag_mat_symmetric stand in
   linalg/BasisAndMatrices.v (exported above). *)

(** Diagonal observable: constant process of diagonal matrix *)
Definition diag_observable {dim} (eigenvals : QVec dim) : QObservable dim.
Proof.
  refine (mkQObservable dim (fun _ => diag_mat eigenvals) _ _).
  - intro k. exact (diag_mat_symmetric eigenvals).
  - intros i j Hi Hj. intros eps Heps.
    exists 0%nat. intros m p _ _.
    setoid_replace (mat_entry (diag_mat eigenvals) i j -
                    mat_entry (diag_mat eigenvals) i j)
      with 0 by ring.
    rewrite Qabs_pos; lra.
Defined.

(** Diagonal observable action on basis state *)
Lemma diag_action_basis : forall {dim} (eigenvals : QVec dim) j k i,
  (j < dim)%nat -> (i < dim)%nat ->
  qv_nth (obs_action_at (diag_observable eigenvals) (basis_state dim j) k) i ==
  (if Nat.eq_dec i j then qv_nth eigenvals j else 0).
Proof.
  intros dim eigenvals j k i Hj Hi.
  unfold obs_action_at, obs_at. simpl.
  rewrite mat_vec_mul_nth; [| exact Hi].
  (* dot_product (mat_row (diag_mat eigenvals) i) (basis_vec dim j) *)
  rewrite dot_product_comm.
  (* dot_product (basis_vec dim j) (mat_row (diag_mat eigenvals) i) *)
  rewrite dot_basis_extracts; [| exact Hj].
  unfold mat_row, diag_mat. simpl.
  rewrite (nth_map_general _ (seq 0 _) 0%nat _ i); [| rewrite seq_length; exact Hi].
  rewrite seq_nth; [| exact Hi]. simpl.
  (* qv_nth (qv_scale (qv_nth eigenvals i) (basis_vec dim i)) j *)
  rewrite qv_scale_nth; [| exact Hj].
  destruct (Nat.eq_dec i j) as [Heq | Hneq].
  - subst i. rewrite basis_vec_same; [ring | exact Hj].
  - rewrite basis_vec_diff; [ring | exact Hj | auto].
Qed.

(* ========================================================================= *)
(*  SECTION 6: Eigenstates                                                  *)
(* ========================================================================= *)

(** An eigenstate of observable A with eigenvalue lambda: A·ψ and λ·ψ get
    arbitrarily close component-wise (psi may be zero: no norm condition) *)
Definition is_eigenstate {dim} (A : QObservable dim) (psi : QState dim) (lambda : Q) : Prop :=
  forall i, (i < dim)%nat ->
    forall eps, 0 < eps ->
      exists N, forall k, (N <= k)%nat ->
        Qabs (qv_nth (obs_action_at A psi k) i - lambda * qv_nth (state_at psi k) i) < eps.

(** Basis state is eigenstate of diagonal observable *)
Theorem diag_eigenstate : forall {dim} (eigenvals : QVec dim) j,
  (j < dim)%nat ->
  is_eigenstate (diag_observable eigenvals) (basis_state dim j) (qv_nth eigenvals j).
Proof.
  intros dim eigenvals j Hj i Hi eps Heps.
  exists 0%nat. intros k _.
  rewrite diag_action_basis; [| exact Hj | exact Hi].
  rewrite basis_state_at.
  destruct (Nat.eq_dec i j) as [Heq | Hneq].
  - subst i. rewrite basis_vec_same; [| exact Hj].
    setoid_replace (qv_nth eigenvals j - qv_nth eigenvals j * 1) with 0 by ring.
    rewrite Qabs_pos; lra.
  - rewrite basis_vec_diff; [| exact Hi | exact Hneq].
    setoid_replace (0 - qv_nth eigenvals j * 0) with 0 by ring.
    rewrite Qabs_pos; lra.
Qed.


(* ========================================================================= *)
(*  SECTION 7: Observable Equivalence                                       *)
(* ========================================================================= *)

(** Two observables are equivalent if their entries get arbitrarily close (one shared role-limit) *)
Definition obs_equiv {dim} (A B : QObservable dim) : Prop :=
  forall i j, (i < dim)%nat -> (j < dim)%nat ->
    forall eps, 0 < eps ->
      exists N, forall k, (N <= k)%nat ->
        Qabs (mat_entry (obs_at A k) i j - mat_entry (obs_at B k) i j) < eps.

Lemma obs_equiv_refl : forall {dim} (A : QObservable dim),
  obs_equiv A A.
Proof.
  intros dim A i j Hi Hj eps Heps.
  exists 0%nat. intros k _.
  setoid_replace (mat_entry (obs_at A k) i j - mat_entry (obs_at A k) i j)
    with 0 by ring.
  rewrite Qabs_pos; lra.
Qed.

Lemma obs_equiv_sym : forall {dim} (A B : QObservable dim),
  obs_equiv A B -> obs_equiv B A.
Proof.
  intros dim A B HAB i j Hi Hj eps Heps.
  destruct (HAB i j Hi Hj eps Heps) as [N HN].
  exists N. intros k Hk.
  specialize (HN k Hk).
  set (a := mat_entry (obs_at A k) i j) in *.
  set (b := mat_entry (obs_at B k) i j) in *.
  assert (Hopp : b - a == -(a - b)) by ring.
  assert (Habs := Qabs_wd _ _ Hopp). rewrite Habs.
  rewrite Qabs_opp. exact HN.
Qed.

Lemma obs_equiv_trans : forall {dim} (A B C : QObservable dim),
  obs_equiv A B -> obs_equiv B C -> obs_equiv A C.
Proof.
  intros dim A B C HAB HBC i j Hi Hj eps Heps.
  assert (Heps2 : 0 < eps * (1#2)) by lra.
  destruct (HAB i j Hi Hj _ Heps2) as [N1 HN1].
  destruct (HBC i j Hi Hj _ Heps2) as [N2 HN2].
  exists (Nat.max N1 N2). intros k Hk.
  apply Qle_lt_trans with
    (Qabs (mat_entry (obs_at A k) i j - mat_entry (obs_at B k) i j) +
     Qabs (mat_entry (obs_at B k) i j - mat_entry (obs_at C k) i j)).
  - apply Qle_trans with
      (Qabs ((mat_entry (obs_at A k) i j - mat_entry (obs_at B k) i j) +
             (mat_entry (obs_at B k) i j - mat_entry (obs_at C k) i j))).
    + apply Qeq_Qle. apply Qabs_wd.
      set (a := mat_entry (obs_at A k) i j).
      set (b := mat_entry (obs_at B k) i j).
      set (c := mat_entry (obs_at C k) i j). ring.
    + apply Qabs_triangle.
  - specialize (HN1 k ltac:(lia)). specialize (HN2 k ltac:(lia)). lra.
Qed.

(** Summary:
    QObservable: quantum observables as symmetric matrix processes.
    - Matrix access: mat_row, mat_entry, mat_vec_mul_nth
    - Symmetry: is_symmetric, obs_symmetric_at
    - Identity: id_mat, id_mat_symmetric, id_observable, id_action_identity
    - Diagonal: diag_mat, diag_mat_symmetric, diag_observable, diag_action_basis
    - Eigenstates: is_eigenstate, diag_eigenstate
    - Equivalence: obs_equiv_refl, obs_equiv_sym, obs_equiv_trans
    - Key tool: dot_basis_extracts
*)
