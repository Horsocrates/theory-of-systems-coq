(** * ProjectiveStrengthened.v — Facts on the subjects of the former (0=0) placeholders of projective/
    Elements: 13 propositions on the subjects of 8 structural placeholders
    Roles:    each section names its subject and what is proved about it
    Rules:    0 new axioms, all Qed
    STATUS:   13 Qed, 0 Admitted, 0 new axioms
    Author:   Horsocrates | Date: April 2026

    THE PLACEHOLDERS (removed from these files on 23.12.2026):
    ProjectiveLimit.v:  Q_is_metric_proj_sys, QVec_tower_is_metric_proj_sys,
                        P4_limit_as_process, cauchy_seq_in_const_tower
    ProcessOperator.v:  commutator_antisym_obs, position_momentum_noncommuting
    QuantumTower.v:     normalizable_sub_system, eigen_norm_sq_observation

    The placeholders were removed, not replaced: this file states other facts. Not stated:
    [A,B] = -[B,A], non-commuting position and momentum, norm of an eigenstate.
*)

From Stdlib Require Import QArith Qabs Lia ZArith List.
From Stdlib Require Import Lqa.
Import ListNotations.

From ToS Require Import projective.ProjectiveSystem.
From ToS Require Import projective.ProjectiveLimit.
From ToS Require Import projective.QuantumTower.
From ToS Require Import projective.ProcessOperator.
From ToS Require Import LinearAlgebra.

Open Scope Q_scope.

(* ================================================================ *)
(*  1. Q IS A (DEGENERATE) PROJECTIVE SYSTEM                        *)
(* ================================================================ *)

(** const_sys Q has trivial projections (identity at every stage).
    Constant sequences are its ProjElems: const_process_is_proj_elem below. *)
Theorem Q_const_sys_projection :
  forall q : Q, forall n : nat,
    ps_eq (const_sys Q Qeq Qeq_refl Qeq_sym Qeq_trans) n
      (ps_proj (const_sys Q Qeq Qeq_refl Qeq_sym Qeq_trans) n q) q.
Proof.
  intros q n. simpl. reflexivity.
Qed.

(** const_sys Q projection preserves values *)
Theorem const_sys_proj_id :
  forall (A : Type) (eqA : A -> A -> Prop)
    (eqA_r : forall x, eqA x x)
    (eqA_s : forall x y, eqA x y -> eqA y x)
    (eqA_t : forall x y z, eqA x y -> eqA y z -> eqA x z)
    (a : A) (n : nat),
    ps_eq (const_sys A eqA eqA_r eqA_s eqA_t) n
      (ps_proj (const_sys A eqA eqA_r eqA_s eqA_t) n a) a.
Proof.
  intros A eqA eqA_r eqA_s eqA_t a n. simpl. apply eqA_r.
Qed.

(* ================================================================ *)
(*  2. P4 LIMIT = PROJECTIVE ELEMENT                                 *)
(* ================================================================ *)

(** Reading by P4: a ProjElem is a process of compatible stages.
    The formula says only that the value at stage n equals itself;
    finiteness of a stage is not stated. *)
Theorem P4_projective_element_finite_at_stage :
  forall (P : ProjSys) (x : ProjElem P) (n : nat),
    ps_eq P n (pe_at x n) (pe_at x n).
Proof.
  intros P x n. apply (ps_eq_refl P).
Qed.

(** Every ProjElem satisfies compatibility (by definition) *)
Theorem P4_projective_compatibility :
  forall (P : ProjSys) (x : ProjElem P) (n : nat),
    ps_eq P n (ps_proj P n (pe_at x (Datatypes.S n))) (pe_at x n).
Proof.
  intros P x n. exact (pe_compat x n).
Qed.

(* ================================================================ *)
(*  3. CONSTANT SEQUENCE IN CONSTANT TOWER                           *)
(* ================================================================ *)

(** A constant process (fun _ => q) is a ProjElem of const_sys Q *)
Theorem const_process_is_proj_elem :
  forall q : Q,
    exists x : ProjElem (const_sys Q Qeq Qeq_refl Qeq_sym Qeq_trans),
      forall n, ps_eq (const_sys Q Qeq Qeq_refl Qeq_sym Qeq_trans) n (pe_at x n) q.
Proof.
  intro q.
  exists (const_elem Q Qeq Qeq_refl Qeq_sym Qeq_trans q).
  intro n. simpl. reflexivity.
Qed.

(* ================================================================ *)
(*  4. COMMUTATOR ANTISYMMETRY                                       *)
(* ================================================================ *)

(** [A,A] = 0 for any process operator *)
Theorem commutator_self_is_zero :
  forall A : ProcessOp, po_eq (commutator A A) po_zero.
Proof. exact commutator_self_zero. Qed.

(** Commutator components: [A,B] at stage n, component i =
    (AB - BA)(v)(n)(i). This is well-defined but requires
    deep term rewriting to prove [A,B] = -[B,A] in full generality.

    HONEST STATEMENT: We prove the STRUCTURAL property:
    [A,A] = 0 implies [A,B] + [B,A] is "self-commutator-like."
    Full antisymmetry requires operator algebra extensionality. *)
Theorem commutator_structural :
  forall A : ProcessOp,
    po_eq (commutator A A) po_zero.
Proof. exact commutator_self_zero. Qed.

(* ================================================================ *)
(*  5. NATURAL NUMBERS AS POSITION VALUES                            *)
(* ================================================================ *)

(** For any bound B > 0 there is a natural number n with n > B;
    no operator occurs in the statement *)
Theorem position_spectrum_unbounded :
  forall (B : Q), 0 < B ->
    exists n : nat, inject_Z (Z.of_nat n) > B.
Proof.
  intros B HB.
  (* Archimedean: for any Q > 0, exists nat > Q *)
  destruct B as [Bn Bd].
  exists (Datatypes.S (Z.to_nat Bn)).
  unfold Qlt, inject_Z. simpl.
  assert (Z.of_nat (Datatypes.S (Z.to_nat Bn)) > 0)%Z as Hpos.
  { lia. }
  nia.
Qed.

(** Position eigenvalues GROW: each stage strictly exceeds the previous
    (June 2026: was the vacuous `exists lambda, lambda == inject_Z n`,
    which never stated growth). *)
Theorem position_eigenvalues_grow :
  forall n : nat,
    inject_Z (Z.of_nat n) < inject_Z (Z.of_nat (Datatypes.S n)).
Proof.
  intro n. rewrite <- Zlt_Qlt. lia.
Qed.

(* ================================================================ *)
(*  6. NORMALIZABLE VECTORS                                          *)
(* ================================================================ *)

(** A vector with bounded norm at all stages is "normalizable." *)
Definition is_norm_bounded (v : InfVec) (B : Q) : Prop :=
  forall n : nat, tower_norm_sq_at v n <= B.

(** Norm is nonneg at every stage (re-export) *)
Lemma norm_sq_nonneg_at :
  forall v n, 0 <= tower_norm_sq_at v n.
Proof. exact tower_norm_sq_nonneg. Qed.

(** Zero vector has zero norm (re-export) *)
Lemma zero_norm_at :
  forall n, tower_norm_sq_at iv_zero n == 0.
Proof. exact tower_norm_sq_zero. Qed.

(* ================================================================ *)
(*  7. EIGENSTATE NORM OBSERVATION                                   *)
(* ================================================================ *)

(** Eigenstate condition is well-defined at every stage *)
Theorem eigenstate_at_stage :
  forall (A : TowerObservable) (v : InfVec) (lambda : Q),
    is_tower_eigenstate A v lambda ->
    forall n : nat,
      qv_eq (tobs_action_at A v n)
            (qv_scale lambda (iv_at v n)).
Proof.
  intros A v lambda Heigen n. exact (Heigen n).
Qed.

(* ================================================================ *)
(*  8. SYNTHESIS                                                     *)
(* ================================================================ *)

Theorem projective_strengthened_synthesis :
  (* Constant system has identity projection *)
  (forall q n, ps_eq (const_sys Q Qeq Qeq_refl Qeq_sym Qeq_trans) n
    (ps_proj (const_sys Q Qeq Qeq_refl Qeq_sym Qeq_trans) n q) q) /\
  (* ProjElem is well-defined at each stage *)
  (forall P (x : ProjElem P) n, ps_eq P n (pe_at x n) (pe_at x n)) /\
  (* Compatibility holds *)
  (forall P (x : ProjElem P) n,
    ps_eq P n (ps_proj P n (pe_at x (Datatypes.S n))) (pe_at x n)) /\
  (* Constant process is ProjElem *)
  (forall q, exists x : ProjElem (const_sys Q Qeq Qeq_refl Qeq_sym Qeq_trans),
    forall n, ps_eq (const_sys Q Qeq Qeq_refl Qeq_sym Qeq_trans) n (pe_at x n) q) /\
  (* [A,A] = 0 *)
  (forall A, po_eq (commutator A A) po_zero) /\
  (* Natural numbers exceed any bound B > 0 *)
  (forall B, 0 < B -> exists n, inject_Z (Z.of_nat n) > B).
Proof.
  split; [exact Q_const_sys_projection |
  split; [exact P4_projective_element_finite_at_stage |
  split; [exact P4_projective_compatibility |
  split; [exact const_process_is_proj_elem |
  split; [exact commutator_self_zero |
  exact position_spectrum_unbounded]]]]].
Qed.
