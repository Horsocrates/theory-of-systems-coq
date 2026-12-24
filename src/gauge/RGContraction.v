(** * RGContraction.v — The Size 1/(24β_n) Decreases along a Typed-in β_n
    Elements: artifact at step n, β growth, double contraction, process convergence
    Roles (intended): proves lattice artifacts vanish under repeated RG steps
    Rules (intended): β increases → 1/β decreases → artifacts shrink, gap survives
    Status:   the triad is the intent; in the file: β_n increases, 1/(24β_n) decreases; no gap, the limit 0 is not stated
    STATUS: 24 Qed, 0 Admitted, 0 axioms
    Author: Horsocrates | Date: March 2026
*)

(* ========================================================================= *)
(*  RG CONTRACTION — The Size 1/(24β_n) for Growing β_n                      *)
(*                                                                            *)
(*  The sequence is set by a formula with a constant increment:              *)
(*  β_n = β₀ + n·b₀·β₀²  (b₀ = 11/237, typed in)                             *)
(*  In LatticeRG.v larger β means a smaller spacing a, so growing            *)
(*  β_n is a passage to finer lattices, not the blocking a → 2a.             *)
(*                                                                            *)
(*  Proved: 1/(24·β_n) is positive and decreases with n.                     *)
(*  Not stated: that it goes to 0 (true for this formula).                   *)
(*                                                                            *)
(*  STATUS: 24 Qed, 0 Admitted                                               *)
(*  AXIOMS: none                                                              *)
(* ========================================================================= *)

From Stdlib Require Import QArith QArith.Qabs Lia ZArith.
From Stdlib Require Import Lqa.
Open Scope Q_scope.

From ToS Require Import CauchyReal.
From ToS Require Import SeriesConvergence.
From ToS Require Import gauge.CharacterTransfer.
From ToS Require Import gauge.ExactMassGap.
From ToS Require Import gauge.GapRatio.
From ToS Require Import gauge.LatticeRG.
From ToS Require Import gauge.IrrelevantOperators.

(* ================================================================== *)
(*  Part I: β Growth Under RG  (~10 lemmas)                           *)
(* ================================================================== *)

(** β_n = β₀ + n·b₀·β₀² is increasing in n *)

Theorem beta_after_n_positive : forall (beta0 : Q) (n : nat),
  0 < beta0 ->
  0 < beta_after_n_steps beta0 n.
Proof.
  intros beta0 n Hb. unfold beta_after_n_steps.
  assert (Hnn : 0 <= inject_Z (Z.of_nat n)).
  { unfold Qle. simpl. lia. }
  assert (Hb0 : 0 < b0_approx) by exact b0_positive.
  assert (Hterm : 0 <= inject_Z (Z.of_nat n) * b0_approx * beta0 * beta0).
  { apply Qmult_le_0_compat.
    - apply Qmult_le_0_compat.
      + apply Qmult_le_0_compat; lra.
      + lra.
    - lra. }
  lra.
Qed.

Theorem beta_growth : forall (beta0 : Q) (n : nat),
  0 < beta0 ->
  beta0 <= beta_after_n_steps beta0 n.
Proof.
  intros beta0 n Hb. unfold beta_after_n_steps.
  assert (Hnn : 0 <= inject_Z (Z.of_nat n)).
  { unfold Qle. simpl. lia. }
  assert (Hb0 : 0 < b0_approx) by exact b0_positive.
  assert (Hterm : 0 <= inject_Z (Z.of_nat n) * b0_approx * beta0 * beta0).
  { apply Qmult_le_0_compat.
    - apply Qmult_le_0_compat.
      + apply Qmult_le_0_compat; lra.
      + lra.
    - lra. }
  lra.
Qed.

Theorem beta_monotone : forall (beta0 : Q) (n : nat),
  0 < beta0 ->
  beta_after_n_steps beta0 n < beta_after_n_steps beta0 (S n).
Proof.
  intros beta0 n Hb. unfold beta_after_n_steps.
  assert (Hb0 : 0 < b0_approx) by exact b0_positive.
  assert (Hstep : inject_Z (Z.of_nat (S n)) == inject_Z (Z.of_nat n) + 1).
  { unfold Qeq. simpl. lia. }
  rewrite Hstep.
  assert (Hb0b2 : 0 < b0_approx * beta0 * beta0).
  { apply Qmult_lt_0_compat; [|exact Hb].
    apply Qmult_lt_0_compat; [exact Hb0 | exact Hb]. }
  lra.
Qed.

(** The formula with the product written out; unboundedness follows from it *)
(** by the Archimedean property but is not stated here *)
Theorem beta_grows_linearly : forall (beta0 : Q) (n : nat),
  0 < beta0 ->
  beta_after_n_steps beta0 n == beta0 + inject_Z (Z.of_nat n) * b0_approx * beta0 * beta0.
Proof.
  intros beta0 n Hb. unfold beta_after_n_steps. ring.
Qed.

(** β at step 1 exceeds β₀ *)
Theorem beta_step_1_exceeds : forall (beta0 : Q),
  0 < beta0 ->
  beta0 < beta_after_n_steps beta0 1.
Proof.
  intros beta0 Hb. exact (beta_increases_with_n beta0 Hb).
Qed.

(** Every later β exceeds β₀ (unboundedness is not stated) *)
Theorem beta_unbounded_structural : forall beta0 : Q,
  0 < beta0 ->
  forall n : nat, beta0 < beta_after_n_steps beta0 (S n).
Proof.
  intros beta0 Hb n. induction n as [|n' IH].
  - exact (beta_step_1_exceeds beta0 Hb).
  - apply Qlt_trans with (beta_after_n_steps beta0 (S n')).
    + exact IH.
    + exact (beta_monotone beta0 (S n') Hb).
Qed.

(* ================================================================== *)
(*  Part II: Artifact Contraction  (~12 lemmas)                       *)
(* ================================================================== *)

(** Artifact at step n *)
Definition artifact_at_step (beta0 : Q) (n : nat) : Q :=
  lattice_artifact_size (beta_after_n_steps beta0 n).

(** Artifact at step 0 equals initial *)
Lemma artifact_at_step_0 : forall (beta0 : Q),
  0 < beta0 ->
  artifact_at_step beta0 0 == lattice_artifact_size beta0.
Proof.
  intros beta0 Hb. unfold artifact_at_step, lattice_artifact_size.
  assert (Heq := beta_after_0 beta0).
  unfold Qdiv.
  apply Qmult_comp; [reflexivity|].
  apply Qinv_comp.
  apply Qmult_comp; [reflexivity|exact Heq].
Qed.

(** Artifact is positive *)
Lemma artifact_at_step_positive : forall (beta0 : Q) (n : nat),
  0 < beta0 ->
  0 < artifact_at_step beta0 n.
Proof.
  intros beta0 n Hb. unfold artifact_at_step.
  apply artifact_positive.
  apply beta_after_n_positive. exact Hb.
Qed.

(** Artifact decreases with each step *)
Theorem artifact_decreasing_steps : forall (beta0 : Q) (n : nat),
  0 < beta0 ->
  artifact_at_step beta0 (S n) < artifact_at_step beta0 n.
Proof.
  intros beta0 n Hb. unfold artifact_at_step.
  apply artifact_decreasing.
  - apply beta_after_n_positive. exact Hb.
  - apply beta_monotone. exact Hb.
Qed.

(** Anisotropy at step n *)
Definition anisotropy_at_step (beta0 : Q) (n : nat) : Q :=
  anisotropy (beta_after_n_steps beta0 n).

(** Anisotropy at step 0 *)
Lemma anisotropy_at_step_0 : forall (beta0 : Q),
  0 < beta0 ->
  anisotropy_at_step beta0 0 == anisotropy beta0.
Proof.
  intros beta0 Hb. unfold anisotropy_at_step, anisotropy.
  assert (Heq := beta_after_0 beta0).
  unfold Qdiv. apply Qmult_comp; [reflexivity|].
  apply Qinv_comp. exact Heq.
Qed.

(** Anisotropy positive *)
Lemma anisotropy_at_step_positive : forall (beta0 : Q) (n : nat),
  0 < beta0 ->
  0 < anisotropy_at_step beta0 n.
Proof.
  intros beta0 n Hb. unfold anisotropy_at_step.
  apply anisotropy_positive.
  apply beta_after_n_positive. exact Hb.
Qed.

(** Anisotropy decreases with each step *)
Theorem anisotropy_decreasing_steps : forall (beta0 : Q) (n : nat),
  0 < beta0 ->
  anisotropy_at_step beta0 (S n) < anisotropy_at_step beta0 n.
Proof.
  intros beta0 n Hb. unfold anisotropy_at_step.
  apply anisotropy_decreasing.
  - apply beta_after_n_positive. exact Hb.
  - apply beta_monotone. exact Hb.
Qed.

(** Artifact bounded by 1/(24*β₀) (initial value) *)
Theorem artifact_bounded_by_initial : forall (beta0 : Q) (n : nat),
  0 < beta0 ->
  artifact_at_step beta0 n <= artifact_at_step beta0 0.
Proof.
  intros beta0 n Hb. induction n as [|n' IH].
  - lra.
  - assert (Hdec := artifact_decreasing_steps beta0 n' Hb). lra.
Qed.

(* ================================================================== *)
(*  Part III: Double Contraction  (~8 lemmas)                         *)
(* ================================================================== *)

(** Two monotone sequences: A_n = 1/(24β_n) goes down,
    β_n goes up.
    The gap ratio r does not occur in this part,
    and no rates are compared. *)

(** At each step: artifact smaller and β larger *)
Theorem double_contraction_step : forall (beta0 : Q) (n : nat),
  0 < beta0 ->
  (* Artifact contracts *)
  artifact_at_step beta0 (S n) < artifact_at_step beta0 n /\
  (* β increases *)
  beta_after_n_steps beta0 n < beta_after_n_steps beta0 (S n).
Proof.
  intros beta0 n Hb. split.
  - exact (artifact_decreasing_steps beta0 n Hb).
  - exact (beta_monotone beta0 n Hb).
Qed.

(** After n steps: artifact is strictly smaller than initial *)
Theorem artifact_strictly_smaller : forall (beta0 : Q) (n : nat),
  0 < beta0 -> (1 <= n)%nat ->
  artifact_at_step beta0 n < artifact_at_step beta0 0.
Proof.
  intros beta0 n Hb Hn. destruct n as [|n'].
  - lia.
  - assert (Hdec := artifact_decreasing_steps beta0 n' Hb).
    assert (Hbound := artifact_bounded_by_initial beta0 n' Hb).
    lra.
Qed.

(** Concrete: artifact at step 1 for β₀=1 *)
Lemma artifact_step_1_beta_1 :
  artifact_at_step 1 1 < artifact_at_step 1 0.
Proof.
  apply artifact_strictly_smaller. lra. lia.
Qed.

(** β_n is positive (restated); the gap does not occur here *)
Theorem gap_positive_all_steps : forall (beta0 : Q) (n : nat),
  0 < beta0 ->
  0 < beta_after_n_steps beta0 n.
Proof.
  intros beta0 n Hb. exact (beta_after_n_positive beta0 n Hb).
Qed.

(** β_n is positive (restated once more) *)
Theorem gap_ratio_persists : forall beta0 : Q,
  0 < beta0 ->
  forall n : nat, 0 < beta_after_n_steps beta0 n.
Proof.
  intros beta0 Hb n. exact (beta_after_n_positive beta0 n Hb).
Qed.

(** Combined double contraction *)
Theorem double_contraction : forall (beta0 : Q) (n : nat),
  0 < beta0 ->
  (* 1. Artifact contracts monotonically *)
  artifact_at_step beta0 n <= artifact_at_step beta0 0 /\
  (* 2. β grows monotonically *)
  beta0 <= beta_after_n_steps beta0 n /\
  (* 3. β is positive at all steps *)
  0 < beta_after_n_steps beta0 n.
Proof.
  intros beta0 n Hb. split; [|split].
  - exact (artifact_bounded_by_initial beta0 n Hb).
  - exact (beta_growth beta0 n Hb).
  - exact (beta_after_n_positive beta0 n Hb).
Qed.

(* ================================================================== *)
(*  Part IV: Process Convergence  (~5 lemmas)                         *)
(* ================================================================== *)

(** The sequence studied is A_n = 1/(24β_n).
    That A_n → 0 is not stated;
    the ratio r_n and the mass m_n
    do not occur in this file. *)

(** Artifact sequence is strictly decreasing *)
Theorem artifact_sequence_decreasing : forall (beta0 : Q),
  0 < beta0 ->
  forall (n : nat), artifact_at_step beta0 (S n) < artifact_at_step beta0 n.
Proof.
  intros beta0 Hb n. exact (artifact_decreasing_steps beta0 n Hb).
Qed.

(** Artifact sequence bounded below by 0 *)
Theorem artifact_sequence_bounded : forall (beta0 : Q) (n : nat),
  0 < beta0 ->
  0 < artifact_at_step beta0 n.
Proof.
  intros beta0 n Hb. exact (artifact_at_step_positive beta0 n Hb).
Qed.

(** Decreasing and positive; convergence is not stated *)
Theorem artifact_process_converges : forall beta0 : Q,
  0 < beta0 ->
  (* Monotone decreasing and bounded below by 0 *)
  (forall n, artifact_at_step beta0 (S n) < artifact_at_step beta0 n) /\
  (forall n, 0 < artifact_at_step beta0 n).
Proof.
  intros beta0 Hb. split.
  - intro n. exact (artifact_decreasing_steps beta0 n Hb).
  - intro n. exact (artifact_at_step_positive beta0 n Hb).
Qed.

(** A_n decreasing and positive, β_n increasing; SO(4) is a horizon *)
Theorem process_converges : forall beta0 : Q,
  0 < beta0 ->
  (* Artifact decreasing + bounded below + β increasing *)
  (forall n, artifact_at_step beta0 (S n) < artifact_at_step beta0 n) /\
  (forall n, 0 < artifact_at_step beta0 n) /\
  (forall n, beta_after_n_steps beta0 n < beta_after_n_steps beta0 (S n)).
Proof.
  intros beta0 Hb. split; [|split].
  - intro n. exact (artifact_decreasing_steps beta0 n Hb).
  - intro n. exact (artifact_at_step_positive beta0 n Hb).
  - intro n. exact (beta_monotone beta0 n Hb).
Qed.

(** Summary *)
Theorem rg_contraction_summary :
  (* Artifact decreasing *) (forall beta0 : Q, 0 < beta0 ->
    forall n : nat, artifact_at_step beta0 (S n) < artifact_at_step beta0 n) /\
  (* β increasing *) (forall beta0 : Q, 0 < beta0 ->
    forall n : nat, beta_after_n_steps beta0 n < beta_after_n_steps beta0 (S n)) /\
  (* Artifact bounded by initial *) (forall beta0 : Q, 0 < beta0 ->
    forall n : nat, artifact_at_step beta0 n <= artifact_at_step beta0 0) /\
  (* Artifact bounded below by 0 *)
  (forall beta0 : Q, 0 < beta0 ->
    forall n : nat, 0 < artifact_at_step beta0 n).
Proof.
  split; [|split; [|split]].
  - exact artifact_sequence_decreasing.
  - intros beta0 Hb n. exact (beta_monotone beta0 n Hb).
  - intros beta0 Hb n. exact (artifact_bounded_by_initial beta0 n Hb).
  - intros beta0 Hb n. exact (artifact_at_step_positive beta0 n Hb).
Qed.

(* ================================================================== *)
(*  CHECKS                                                             *)
(* ================================================================== *)

Check beta_after_n_positive. Check beta_growth. Check beta_monotone.
Check beta_grows_linearly. Check beta_step_1_exceeds.
Check beta_unbounded_structural.
Check artifact_at_step. Check artifact_at_step_0. Check artifact_at_step_positive.
Check artifact_decreasing_steps.
Check anisotropy_at_step. Check anisotropy_at_step_0.
Check anisotropy_at_step_positive. Check anisotropy_decreasing_steps.
Check artifact_bounded_by_initial.
Check double_contraction_step. Check artifact_strictly_smaller.
Check artifact_step_1_beta_1. Check gap_positive_all_steps.
Check gap_ratio_persists. Check double_contraction.
Check artifact_sequence_decreasing. Check artifact_sequence_bounded.
Check artifact_process_converges. Check process_converges.
Check rg_contraction_summary.
