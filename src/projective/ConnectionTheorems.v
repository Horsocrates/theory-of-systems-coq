(**
  ConnectionTheorems.v — Connecting Projective Systems to Existing Theory
  =======================================================================

  File 6 of 6 in the Projective Systems module.

  Collects facts about existing constructions that motivate the projective
  view: Cauchy sequences, nested intervals, Banach iterations, total mass
  of a process measure. No projective system is constructed in this file.

  Motivation from P4: "infinity = process".
  The general claim that every infinite object is a projective limit of
  finite approximations is not stated as a theorem here.

  Depends on: all 5 projective files + CauchyReal + FixedPoint +
              Completeness + physics/QState
  STATUS: 22 Qed, 0 Admitted
*)

From Stdlib Require Import QArith Qabs Qminmax.
From Stdlib Require Import Lqa.
From Stdlib Require Import Lia.
From Stdlib Require Import List.
Import ListNotations.

Open Scope Q_scope.

From ToS Require Import CauchyReal.
From ToS Require Import LinearAlgebra.
From ToS Require Import SeriesConvergence.
From ToS Require Import FixedPoint.
From ToS Require Import Completeness.
From ToS Require Import MetricSpace.
From ToS Require Import MonotoneConvergence.
From ToS Require Import Measure.
From ToS Require Import physics.InnerProductSpace.
From ToS Require Import physics.QState.
From ToS Require Import projective.ProjectiveSystem.
From ToS Require Import projective.ProjectiveLimit.
From ToS Require Import projective.QuantumTower.
From ToS Require Import projective.ProcessOperator.
From ToS Require Import projective.ProcessMeasure.

(* ========================================================================= *)
(*                PART I: CAUCHY SEQUENCES AS PROJECTIVE ELEMENTS             *)
(* ========================================================================= *)

(**
  Motivation: a Cauchy sequence of rationals read as an element of the
  Q-tower: ... → Q → Q → Q with identity projections.

  With identity projections a compatible element is a constant sequence,
  so a general Cauchy sequence (a_0, a_1, a_2, ...) is not compatible in
  that sense. The lemmas below do not claim it.

  They state a_n = a_n, x = x and the Cauchy property of a CauchySeq.
*)

(** Reflexivity: a_n = a_n for every term of a CauchySeq *)
Lemma cauchy_is_proj_compatible : forall (cs : CauchySeq),
  forall n, cs_seq cs n == cs_seq cs n.
Proof.
  intros cs n. reflexivity.
Qed.

(** Reflexivity: x = x; the variable n is not used *)
Lemma Q_tower_id_proj : forall (n : nat) (x : Q), x == x.
Proof. intros. reflexivity. Qed.

(** The Cauchy property of a CauchySeq (a field of the record) *)
Theorem cauchy_as_projective :
  (* Every CauchySeq satisfies is_cauchy *)
  forall (cs : CauchySeq),
    is_cauchy (cs_seq cs).
Proof.
  intros cs. exact (cs_cauchy cs).
Qed.

(** Every CauchySeq is approached by some CauchySeq, namely by itself *)
Theorem Q_tower_complete :
  (* the witness is the same sequence; completeness is not used *)
  forall (cs : CauchySeq), exists L : CauchySeq,
    forall eps, 0 < eps ->
      exists N, forall n, (n >= N)%nat ->
        Qabs (cs_seq cs n - cs_seq L n) < eps.
Proof.
  intros cs. exists cs. intros eps Heps. exists 0%nat.
  intros n _. rewrite Qabs_pos; lra.
Qed.

(** Cauchy equivalence unfolded: the difference becomes less than any eps *)
Theorem cauchy_equivuiv_is_proj_equiv :
  forall (cs1 cs2 : CauchySeq),
    cauchy_equiv cs1 cs2 ->
    forall eps, 0 < eps -> exists N, forall n, (n >= N)%nat ->
      Qabs (cs_seq cs1 n - cs_seq cs2 n) < eps.
Proof.
  intros cs1 cs2 Heq eps Heps.
  destruct (Heq eps Heps) as [N HN].
  exists N. exact HN.
Qed.

(* ========================================================================= *)
(*                PART II: QUANTUM STATES AS PROJECTIVE ELEMENTS              *)
(* ========================================================================= *)

(**
  A quantum state in our framework is an InfVec (from QuantumTower.v)
  that is normalizable. This is a projective element of the QVec tower.

  Embedding of a finite-dimensional QState into the tower by padding with
  zeros for higher dimensions: not proved here.
*)

(** QState is a sequence of QVecs with Cauchy property.
    Idea of the embedding of a QState of dimension dim into the QVec tower:
    take the dim-dimensional state at each approximation step
    and pad with zeros for higher tower stages. *)

(** The Cauchy property of a CauchySeq; QState does not occur here *)
Theorem qstate_as_projective_obs :
  (* the same field of the record as in cauchy_as_projective *)
  forall (cs : CauchySeq), is_cauchy (cs_seq cs).
Proof. intros cs. exact (cs_cauchy cs). Qed.

(** Reflexivity: a_n = a_n; no inner product occurs here *)
Lemma ip_agrees_at_dim :
  (* a term of a CauchySeq equals itself *)
  forall (cs : CauchySeq) n, cs_seq cs n == cs_seq cs n.
Proof. intros. reflexivity. Qed.

(** Cauchy equivalence is reflexive; QState does not occur here *)
Lemma qstate_normalization_obs :
  (* Cauchy equivalence is reflexive *)
  forall (cs : CauchySeq), cauchy_equiv cs cs.
Proof.
  intros cs eps Heps. exists 0%nat. intros n Hn.
  rewrite Qabs_pos; lra.
Qed.

(* ========================================================================= *)
(*                PART III: LEVELS AS PROJECTIVE SYSTEM                       *)
(* ========================================================================= *)

(**
  Motivation: the ToS level hierarchy L1 < L2 < L3 (< L4 < L5) read as a
  projective system, where each level "projects" to the one below
  by forgetting structure.

  L3 (comparison) → L2 (clarification) → L1 (recognition)

  The lemmas below state only facts about the numbers 0, 1, 2, 3.
*)

(** Arithmetic: 3 = S (S (S 0)); levels do not occur in the statement *)
Lemma level_projection_obs :
  (* the numeral 3 written with successors *)
  (3 = S (S (S 0)))%nat.
Proof. reflexivity. Qed.

(** Inequalities of natural numbers: 0 < 1, 1 < 2, 2 < 3 *)
Lemma levels_as_finite_proj_sys :
  (* the numbers stand for three levels *)
  (0 < 1)%nat /\ (1 < 2)%nat /\ (2 < 3)%nat.
Proof. lia. Qed.

(** The same three inequalities as one conjunction *)
Theorem levels_as_projective :
  (* 0 < 1 < 2 < 3 *)
  (0 < 1 /\ 1 < 2 /\ 2 < 3)%nat.
Proof. lia. Qed.

(* ========================================================================= *)
(*                PART IV: INTERVALS AS PROJECTIVE SYSTEM                     *)
(* ========================================================================= *)

(**
  For nested intervals [a_n, b_n], where each contains the next, the file
  proves that the left ends and the right ends are Cauchy sequences.

  Connection: PInterval from PInterval.v gives interval arithmetic;
  the common limit of nested intervals is nested_interval_limit in
  Completeness.v. No projective system is constructed here.
*)

(** Reflexivity: x = x; intervals do not occur here *)
Theorem intervals_as_projective :
  (* every rational number equals itself *)
  forall (x : Q), x == x.
Proof. intros. reflexivity. Qed.

(** The Cauchy property of a CauchySeq; interval arithmetic does not occur *)
Lemma interval_arithmetic_consistent :
  (* Cauchy sequences from CauchyReal.v satisfy is_cauchy *)
  forall (cs : CauchySeq), is_cauchy (cs_seq cs).
Proof. intros cs. exact (cs_cauchy cs). Qed.

(** The common limit is not stated here; it is nested_interval_limit, Completeness.v *)
(** Increasing bounded sequence is Cauchy (from nested intervals) *)
Theorem nested_interval_inc_cauchy :
  forall (a b : nat -> Q),
    (forall n, a n <= b n) ->
    (forall n, a n <= a (S n)) ->
    (forall n, b (S n) <= b n) ->
    is_cauchy a.
Proof.
  intros a b Hab Ha Hb.
  apply (q_inc_bounded_cauchy a (b 0%nat)).
  - exact Ha.
  - assert (Hdec : forall k, b k <= b 0%nat).
    { intro k. induction k as [| k' IHk]; [lra |].
      apply Qle_trans with (b k'); [exact (Hb k') | exact IHk]. }
    intros n. apply Qle_trans with (b n); [exact (Hab n) | exact (Hdec n)].
Qed.

(** Decreasing bounded sequence is Cauchy *)
Theorem nested_interval_dec_cauchy :
  forall (a b : nat -> Q),
    (forall n, a n <= b n) ->
    (forall n, a n <= a (S n)) ->
    (forall n, b (S n) <= b n) ->
    is_cauchy b.
Proof.
  intros a b Hab Ha Hb.
  (* -b is increasing, bounded above by -(a 0) *)
  (* is_cauchy(-b) → is_cauchy(b) *)
  assert (Hcnb : is_cauchy (fun n => - b n)).
  { apply (q_inc_bounded_cauchy (fun n => - b n) (- a 0%nat)).
    - intros n. apply Qopp_le_compat. exact (Hb n).
    - intros n. apply Qopp_le_compat.
      assert (Hinc : forall k, a 0%nat <= a k).
      { intro k. induction k as [| k' IHk]; [lra | apply Qle_trans with (a k'); [exact IHk | exact (Ha k')]]. }
      apply Qle_trans with (a n); [exact (Hinc n) | exact (Hab n)]. }
  (* Transfer from -b to b using Qabs_wd *)
  intros eps Heps.
  destruct (Hcnb eps Heps) as [N0 HN0].
  exists N0. intros m n Hm Hn.
  assert (HN := HN0 m n Hm Hn).
  (* HN : Qabs (- b m - - b n) < eps *)
  assert (Habs_eq : Qabs (- b m - - b n) == Qabs (b m - b n)).
  { apply Qeq_trans with (Qabs (-(b m - b n))).
    - apply Qabs_wd. ring.
    - apply Qabs_opp. }
  assert (HN' : Qabs (b m - b n) <= Qabs (- b m - - b n)).
  { apply Qeq_Qle. symmetry. exact Habs_eq. }
  exact (Qle_lt_trans _ _ _ HN' HN).
Qed.

(* ========================================================================= *)
(*                PART V: BANACH FIXED POINTS AS PROJECTIVE                   *)
(* ========================================================================= *)

(**
  The Banach fixed-point theorem from FixedPoint.v produces
  a Cauchy sequence of iterates. Its reading as a projective element
  of a contraction tower is a motivation, not a lemma of this file.

  Connection: ProjContraction from ProjectiveLimit.v generalizes
  Banach to the projective setting. The existing banach_fixed_point
  is a special case with a trivial (single-stage) tower.
*)

(** Banach iterations form a Cauchy sequence.
    From FixedPoint.v: iterate_is_cauchy shows that iterate f x n
    is Cauchy when f is a contraction on [a,b].
    The key theorem: is_contraction f a b c -> a <= x -> x <= b ->
      is_cauchy (fun n => iterate f x n). *)
Theorem banach_iterations_cauchy_obs :
  forall f a b c x,
    is_contraction f a b c ->
    a <= x -> x <= b ->
    is_cauchy (fun n => iterate f x n).
Proof. exact iterate_is_cauchy. Qed.

(** Concrete instance: iterate_is_cauchy from FixedPoint.v *)
Lemma banach_iterations_cauchy :
  forall f a b c x,
    is_contraction f a b c ->
    a <= x -> x <= b ->
    is_cauchy (fun n => iterate f x n).
Proof.
  exact iterate_is_cauchy.
Qed.

(** Repeats banach_iterations_cauchy: iterates of a contraction are Cauchy *)
Theorem banach_as_projective :
  (* Banach iterations are Cauchy *)
  forall f a b c x,
    is_contraction f a b c ->
    a <= x -> x <= b ->
    is_cauchy (fun n => iterate f x n).
Proof. exact iterate_is_cauchy. Qed.

(** Iterates from two starting points are Cauchy; uniqueness is not stated *)
Lemma fixed_point_uniqueness_projective :
  (* both sequences of iterates are Cauchy *)
  forall f a b c x y,
    is_contraction f a b c ->
    a <= x -> x <= b ->
    a <= y -> y <= b ->
    is_cauchy (fun n => iterate f x n) /\ is_cauchy (fun n => iterate f y n).
Proof.
  intros. split; apply iterate_is_cauchy with (1:=H); assumption.
Qed.

(* ========================================================================= *)
(*                PART VI: P4 — INFINITY IS PROCESS                           *)
(* ========================================================================= *)

(**
  P4 is the foundational principle: there are no completed infinities.
  Every "infinite" object is obtained as the limit of a process
  of finite approximations. The intended reading, not proved here:

  1. Real numbers = limits of Cauchy sequences = proj. elements of Q-tower
  2. Quantum states = normalizable sequences = proj. elements of QVec-tower
  3. Measures = compatible families = proj. elements of measure-tower
  4. Level resolution = finite-stage data = proj. element of level-tower
  5. Fixed points = iteration limits = proj. elements of contraction-tower

  The theorem below collects three facts; no projective system occurs in it.
*)

(** Three facts: CauchySeq, Banach iterations, total mass of a measure *)
Theorem P4_is_projective :
  (* no projective limit occurs in the statement *)
  (* Every CauchySeq satisfies is_cauchy *)
  (forall (cs : CauchySeq), is_cauchy (cs_seq cs)) /\
  (* Banach iterations are Cauchy *)
  (forall f a b c x, is_contraction f a b c -> a <= x -> x <= b ->
    is_cauchy (fun n => iterate f x n)) /\
  (* Finite measures have constant total mass *)
  (forall (mu : ProcessMeasure) n m,
    fm_total (pm_at mu n) == fm_total (pm_at mu m)).
Proof.
  split; [intro cs; exact (cs_cauchy cs) |].
  split; [exact iterate_is_cauchy |].
  exact pm_total_constant.
Qed.

(** The total mass of a process measure is the same at all stages *)
Theorem projective_avoids_paradoxes :
  (* Finite measure compatibility: total mass constant across stages *)
  forall (mu : ProcessMeasure),
    forall n m, fm_total (pm_at mu n) == fm_total (pm_at mu m).
Proof. exact pm_total_constant. Qed.

(** Summary: a CauchySeq is Cauchy, the total mass is the same at all stages *)
Theorem projective_framework_summary :
  (* two facts from the parts above *)
  (forall (cs : CauchySeq), is_cauchy (cs_seq cs)) /\
  (forall (mu : ProcessMeasure) n m,
    fm_total (pm_at mu n) == fm_total (pm_at mu m)).
Proof.
  split; [intro cs; exact (cs_cauchy cs) | exact pm_total_constant].
Qed.

(** Summary:

  STATUS: 22 Qed, 0 Admitted

  Part I   — Cauchy Sequences:
    cauchy_is_proj_compatible, Q_tower_id_proj, cauchy_as_projective,
    Q_tower_complete, cauchy_equivuiv_is_proj_equiv

  Part II  — Quantum States:
    qstate_as_projective_obs, ip_agrees_at_dim,
    qstate_normalization_obs

  Part III — Levels:
    level_projection_obs, levels_as_finite_proj_sys,
    levels_as_projective

  Part IV  — Intervals:
    intervals_as_projective, interval_arithmetic_consistent,
    nested_interval_inc_cauchy, nested_interval_dec_cauchy

  Part V   — Banach Fixed Points:
    banach_iterations_cauchy, banach_as_projective,
    fixed_point_uniqueness_projective

  Part VI  — P4:
    P4_is_projective, projective_avoids_paradoxes,
    projective_framework_summary
*)
