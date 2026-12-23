(** * ProcessSigmaHigherM.v -- Sigma at Higher M: Bessel Truncation Effects
    Theory of Systems - Phase 50.5: Multi-Term Bessel Comparison

    Elements: eigenvalues at M=1 (two Bessel terms), sigma(M) process
    Roles:    M=1 adds correction terms to each eigenvalue
    Rules:    at beta=3 the sign of t0 changes from M=0 to M=1
    Status:   complete

    Key finding: sigma(M=1) > sigma(M=0) at both beta=1,2 (order 1).
    The second Bessel term changes t0, t1 and their ratio.
    The limit of sigma(M) as M grows is not studied in this file;
    two values of M do not show how the ratio behaves further.

    Sign of t0: t0(beta=3, M=0) = -1/8 < 0 but
    t0(beta=3, M=1) = 41/32 > 0. The sign of t0 - t1 there is not stated.

    STATUS: 26 Qed, 0 Admitted, 0 axioms
    Author: Horsocrates | Date: March 2026
*)

From Stdlib Require Import QArith QArith.Qabs Lia ZArith.
From Stdlib Require Import Lqa.

Open Scope Q_scope.

From ToS Require Import process.ProcessCore.
From ToS Require Import process.ProcessArithmetic.
From ToS Require Import process.ProcessBounds.
From ToS Require Import gauge.CharacterTransfer.
From ToS Require Import gauge.ExactMassGap.
From ToS Require Import gauge.SpectralGapCorrect.
From ToS Require Import process.ProcessStringTension.
From ToS Require Import process.ProcessSigmaCurve.
From ToS Require Import process.ProcessGlueballMass.

(* ================================================================== *)
(*  Part I: Eigenvalues at M=1 (~10 lemmas)                           *)
(* ================================================================== *)

(** Eigenvalue definitions at M=1 *)
Definition t0_M1 (beta : Q) : Q := transfer_eigenvalue 0 beta 1.
Definition t1_M1 (beta : Q) : Q := transfer_eigenvalue 1 beta 1.
Definition t2_M1 (beta : Q) : Q := transfer_eigenvalue 2 beta 1.

(** t0(beta=1, M=1) = 107/96 *)
Lemma t0_M1_beta_1 : t0_M1 1 == 107 # 96.
Proof.
  unfold t0_M1, transfer_eigenvalue.
  unfold bessel_partial, bessel_term, fact_prod, fact_Q, fact.
  unfold Qeq. simpl. lia.
Qed.

(** t1(beta=1, M=1) = 1019/7680 *)
Lemma t1_M1_beta_1 : t1_M1 1 == 1019 # 7680.
Proof.
  unfold t1_M1, transfer_eigenvalue.
  unfold bessel_partial, bessel_term, fact_prod, fact_Q, fact.
  unfold Qeq. simpl. lia.
Qed.

(** t0(beta=2, M=1) = 4/3 *)
Lemma t0_M1_beta_2 : t0_M1 2 == 4 # 3.
Proof.
  unfold t0_M1, transfer_eigenvalue.
  unfold bessel_partial, bessel_term, fact_prod, fact_Q, fact.
  unfold Qeq. simpl. lia.
Qed.

(** t1(beta=2, M=1) = 37/60 *)
Lemma t1_M1_beta_2 : t1_M1 2 == 37 # 60.
Proof.
  unfold t1_M1, transfer_eigenvalue.
  unfold bessel_partial, bessel_term, fact_prod, fact_Q, fact.
  unfold Qeq. simpl. lia.
Qed.

(** t0(beta=1, M=1) > 0 *)
Lemma t0_M1_positive_beta_1 : 0 < t0_M1 1.
Proof. rewrite t0_M1_beta_1. lra. Qed.

(** t0(beta=2, M=1) > 0 *)
Lemma t0_M1_positive_beta_2 : 0 < t0_M1 2.
Proof. rewrite t0_M1_beta_2. lra. Qed.

(** t0(beta=3, M=1) = 41/32 > 0.
    The second Bessel term changes the sign of t0:
    t0(beta=3, M=0) = -1/8 < 0.
    The sign of the gap t0 - t1 at beta=3 is not stated here. *)
Lemma t0_M1_beta_3 : t0_M1 3 == 41 # 32.
Proof.
  unfold t0_M1, transfer_eigenvalue.
  unfold bessel_partial, bessel_term, fact_prod, fact_Q, fact.
  unfold Qeq. simpl. lia.
Qed.

Lemma t0_M1_beta_3_positive : 0 < t0_M1 3.
Proof. rewrite t0_M1_beta_3. lra. Qed.

(** At beta=3: t0 is negative at M=0 and positive at M=1 *)
Theorem m1_extends_validity :
  t0_M0 3 < 0 /\ 0 < t0_M1 3.
Proof.
  split.
  - exact t0_beta_3_negative.
  - exact t0_M1_beta_3_positive.
Qed.

(* ================================================================== *)
(*  Part II: Sigma at M=1 (~10 lemmas)                                *)
(* ================================================================== *)

(** Gap at M=1 *)
Definition gap_M1 (beta : Q) : Q := t0_M1 beta - t1_M1 beta.

(** Relative gap at M=1 *)
Definition rel_gap_M1 (beta : Q) : Q := gap_M1 beta / t0_M1 beta.

(** Sigma at M=1 *)
Definition sigma_M1 (beta : Q) (order : nat) : Q :=
  neg_ln_taylor (rel_gap_M1 beta) order.

(** Gap at beta=1, M=1 *)
Lemma gap_M1_beta_1 : gap_M1 1 == 7541 # 7680.
Proof.
  unfold gap_M1.
  rewrite t0_M1_beta_1. rewrite t1_M1_beta_1.
  unfold Qeq. simpl. lia.
Qed.

(** Relative gap at beta=1, M=1 = 7541/8560 *)
Lemma rel_gap_M1_beta_1 : rel_gap_M1 1 == 7541 # 8560.
Proof.
  unfold rel_gap_M1.
  rewrite gap_M1_beta_1. rewrite t0_M1_beta_1.
  unfold Qdiv, Qeq. simpl. lia.
Qed.

(** sigma(beta=1, M=1, order 1) = 7541/8560 ~ 0.881 *)
Lemma sigma_M1_beta_1_order_1 : sigma_M1 1 1 == 7541 # 8560.
Proof.
  unfold sigma_M1.
  assert (Hx : rel_gap_M1 1 == 7541 # 8560) by exact rel_gap_M1_beta_1.
  assert (Htlr := taylor_order_1 (rel_gap_M1 1)).
  lra.
Qed.

(** Gap at beta=2, M=1 *)
Lemma gap_M1_beta_2 : gap_M1 2 == 43 # 60.
Proof.
  unfold gap_M1.
  rewrite t0_M1_beta_2. rewrite t1_M1_beta_2.
  unfold Qeq. simpl. lia.
Qed.

(** Relative gap at beta=2, M=1 = 43/80 *)
Lemma rel_gap_M1_beta_2 : rel_gap_M1 2 == 43 # 80.
Proof.
  unfold rel_gap_M1.
  rewrite gap_M1_beta_2. rewrite t0_M1_beta_2.
  unfold Qdiv, Qeq. simpl. lia.
Qed.

(** sigma(beta=2, M=1, order 1) = 43/80 ~ 0.538 *)
Lemma sigma_M1_beta_2_order_1 : sigma_M1 2 1 == 43 # 80.
Proof.
  unfold sigma_M1.
  assert (Hx : rel_gap_M1 2 == 43 # 80) by exact rel_gap_M1_beta_2.
  assert (Htlr := taylor_order_1 (rel_gap_M1 2)).
  lra.
Qed.

(** rel_gap < 1 at both couplings *)
Lemma rel_gap_M1_lt_1 :
  rel_gap_M1 1 < 1 /\ rel_gap_M1 2 < 1.
Proof.
  split; [rewrite rel_gap_M1_beta_1 | rewrite rel_gap_M1_beta_2]; lra.
Qed.

(* ================================================================== *)
(*  Part III: M=0 vs M=1 Comparison (~5 lemmas)                       *)
(* ================================================================== *)

(** RESULT: sigma(M=1) > sigma(M=0) at beta=1, order 1
    M=0: 289/336 ~ 0.860, M=1: 7541/8560 ~ 0.881
    The value increased; its limit in M is not computed here *)
Theorem sigma_M1_gt_M0_beta_1 :
  string_tension 1 1 < sigma_M1 1 1.
Proof.
  rewrite sigma_order_1. rewrite sigma_M1_beta_1_order_1. lra.
Qed.

(** RESULT: sigma(M=1) > sigma(M=0) at beta=2, order 1
    M=0: 1/12 ~ 0.083, M=1: 43/80 ~ 0.538
    The value increased; its limit in M is not computed here *)
Theorem sigma_M1_gt_M0_beta_2 :
  string_tension 2 1 < sigma_M1 2 1.
Proof.
  rewrite sigma_beta_2_order_1. rewrite sigma_M1_beta_2_order_1. lra.
Qed.

(** HOW sigma(M) changes from M=0 to M=1:
    at beta=1 and beta=2 the second Bessel term increases BOTH t0 and t1.
    - t0(M=0 to 1): 1/2 to 4/3 (x2.67 at beta=2)
    - t1(M=0 to 1): 11/24 to 37/60 (x1.35 at beta=2)
    - t0 grows by a larger factor, so gap/t0 and sigma increase.
    The eigenvalue RATIO t1/t0 at M=0 was 11/12 ~ 0.917.
    At M=1: t1/t0 = 37/80 = 0.4625 (much smaller).
    So -ln(t1/t0) at M=1 is larger than at M=0.

    The behaviour for larger M is not proved in this file.
    Each M gives an exact Q value of the partial-sum observable;
    its limit in M is a role-limit. *)

(** Both sigma values are positive *)
Lemma sigma_M1_positive :
  0 < sigma_M1 1 1 /\ 0 < sigma_M1 2 1.
Proof.
  split.
  - assert (H := sigma_M1_gt_M0_beta_1).
    assert (Hp := sigma_order_1_positive). lra.
  - assert (H := sigma_M1_gt_M0_beta_2).
    assert (Hp := sigma_beta_2_positive). lra.
Qed.

(* ================================================================== *)
(*  Part IV: Sigma(M) Process and Validity (~7 lemmas)                *)
(* ================================================================== *)

(** Sigma as process in M *)
Definition sigma_M_process (beta : Q) (order : nat) : RealProcess :=
  fun M =>
    let t0 := transfer_eigenvalue 0 beta M in
    let t1 := transfer_eigenvalue 1 beta M in
    let rg := (t0 - t1) / t0 in
    neg_ln_taylor rg order.

(** sigma(M=0) matches string_tension *)
Lemma sigma_M_at_0 : forall beta order,
  sigma_M_process beta order 0%nat == string_tension beta order.
Proof. intros. unfold sigma_M_process, string_tension. reflexivity. Qed.

(** sigma(M=1) matches sigma_M1 *)
Lemma sigma_M_at_1 : forall beta order,
  sigma_M_process beta order 1%nat == sigma_M1 beta order.
Proof.
  intros. unfold sigma_M_process, sigma_M1, rel_gap_M1, gap_M1.
  reflexivity.
Qed.

(** Each point of sigma(M) is a definite Q number *)
Lemma sigma_M_is_Q : forall beta order M,
  exists (num : Z) (den : BinNums.positive), sigma_M_process beta order M = num # den.
Proof.
  intros. destruct (sigma_M_process beta order M) as [num den]. exists num, den. reflexivity.
Qed.

(** The sigma(M) process at beta=1 *)
Lemma sigma_M_process_beta_1 :
  sigma_M_process 1 1 0%nat == 289 # 336 /\
  sigma_M_process 1 1 1%nat == 7541 # 8560.
Proof.
  split.
  - rewrite sigma_M_at_0. exact sigma_order_1.
  - rewrite sigma_M_at_1. exact sigma_M1_beta_1_order_1.
Qed.

(** The sigma(M) process at beta=2 *)
Lemma sigma_M_process_beta_2 :
  sigma_M_process 2 1 0%nat == 1 # 12 /\
  sigma_M_process 2 1 1%nat == 43 # 80.
Proof.
  split.
  - rewrite sigma_M_at_0. exact sigma_beta_2_order_1.
  - rewrite sigma_M_at_1. exact sigma_M1_beta_2_order_1.
Qed.

(** Signs of t0 at M=0 and at M=1 *)
Theorem validity_comparison :
  (* M=0: t0 > 0 for beta=1,2; t0 < 0 at beta=3 *)
  0 < t0_M0 1 /\ 0 < t0_M0 2 /\ t0_M0 3 < 0 /\
  (* M=1: t0 > 0 for beta=1,2,3 *)
  0 < t0_M1 1 /\ 0 < t0_M1 2 /\ 0 < t0_M1 3.
Proof.
  split; [exact t0_beta_1_pos |
  split; [exact t0_beta_2_pos |
  split; [exact t0_beta_3_negative |
  split; [exact t0_M1_positive_beta_1 |
  split; [exact t0_M1_positive_beta_2 | exact t0_M1_beta_3_positive]]]]].
Qed.

(** Phase 50.5 summary *)
Theorem qeq_reflexive_phase_50_5 :
  (* The statement is q == q; the results are in other lemmas of the file: *)
  (* t0, t1 at M=1: t0_M1_beta_1, t1_M1_beta_1, t0_M1_beta_2, t1_M1_beta_2 *)
  (* the sign of t0 at beta=3: m1_extends_validity *)
  (* sigma(M=1) > sigma(M=0), order 1: sigma_M1_gt_M0_beta_1, sigma_M1_gt_M0_beta_2 *)
  (* the values as a sequence in M: sigma_M_process *)
  (* The limit in M is not proved here *)
  forall q, q == q.
Proof. intros. reflexivity. Qed.
