(** * TrajectoryStrongLLNAndMarkovErgodic.v — Constructive Trajectory Strong Law
      of Large Numbers, Completed-Run LPO Boundary, and N-State Markov Ergodicity

    Closes the two open probability and stochastic-process horizons of Part XVII
    (IndependentTrials.v line 23 & Chapter 17.3; MixingGeneral.v lines 19-21 &
    Chapter 17.4):
      (1) Exact third and fourth central moments of sums of independent trials
          over IndependentTrials.trials:
            E[(S_n - n*mu)^3] = n * mu_3
            E[(S_n - n*mu)^4] = n * mu_4 + 3 * n * (n - 1) * sigma^4
          and the O(1/n^2) fourth-moment deviation bound
            P(|S_n/n - mu| >= eps) <= (mu_4 + 3 * sigma^4) / (n^2 * eps^4);
      (2) Constructive Trajectory Strong Law of Large Numbers (simultaneous
          uniform horizon bound) & Completed-Run LPO Price:
          - prefix invariance P_M(A(firstn k s)) = P_k(A) for all k <= M,
          - telescoping tail sum_{k=N0}^M 1/k^2 <= 1/(N0 - 1) uniformly in M,
          - explicit computable threshold strong_stage eps delta such that for
            ALL N0 >= strong_stage eps delta and ALL horizons M >= N0,
              P_M(exists k in [N0, M], |S_k/k - mu| >= eps) <= delta
            (controlling the entire trajectory window [N0, M] simultaneously,
            in contrast to Weak LLN which bounds a single fixed n),
          - completed_infinite_tail_event_iff_LPO (<->): deciding on an infinite
            binary trajectory omega : nat -> bool whether a decidable deviation
            event ever fires at some k >= N0 is constructively equivalent to
            RoleLimitLadder.LPO;
      (3) N-State Markov Ergodic Theorem under Doeblin minorization (Dobrushin L^1
          Contraction & Cauchy Convergence over MixingGeneral):
          - under uniform Doeblin minorization eps0 <= T i j (0 < eps0),
            every step contracts L^1 distance by rho = 1 - N * eps0 in [0, 1):
              l1_dist N (move N T p) (move N T q) <= (1 - N*eps0) * l1_dist N p q,
          - n-step geometric contraction by (1 - N * eps0)^n,
          - for EVERY initial distribution p and state j < N, the trajectory
            n |-> run N T p n j is a CauchySeq (ergodic_state_process), and its
            Cauchy limit is independent of the initial distribution p
            (ergodic_limit_independent_of_start),
          - for doubly-stochastic chains (columns_one N T), the uniform
            distribution 1/N is stationary and every initial distribution p
            converges to uniform exponentially in L^1.

    ============ E/R/R decomposition ============
      Elements: finite trial lists (trials n), rational outcome weights,
                and N-state stochastic matrices / distributions.
      Roles:    fourth central moment role (mu4, C4), simultaneous window-tail
                role (trajectory_deviates_in_window), L^1 contraction role
                (l1_dist), and stationary limit role (ergodic_state_process).
      Rules:    fourth-power Markov + 1/(k(k-1)) telescoping union bound;
                completed-tail <-> LPO calibration; Doeblin shifted-kernel L^1
                contraction + geometric Cauchy convergence.
      P4:       trajectory-level stability is formulated and proved uniformly
                over all finite horizons [N0, M] without completed product
                measures; the jump to completed infinite trajectories is priced
                at LPO; 0 axioms, 0 Defined, 0 True, 0 exact I.

    Scope:    the strong law is the finite-horizon statement: one bound for the whole
              window [N0, M], uniform in M; no measure on infinite sequences is used.
              completed_infinite_tail_event_iff_LPO and
              completed_almost_sure_stabilization_iff_LPO_omega are stated for an
              ARBITRARY decidable stage predicate: they are LPO and LPO_omega in the
              vocabulary of trajectories, not statements about the deviation event of
              the trials above.  The ergodic theorems assume Doeblin minorization
              eps0 <= T i j for ALL entries (strictly positive matrices); chains with
              zero entries are outside.  Stationarity of the limit is shown for
              doubly-stochastic chains only (the uniform distribution).

    STATUS: 43 Qed, 0 Admitted, 0 axioms
    Author: Horsocrates | Date: December 2026
*)

From Stdlib Require Import PeanoNat ZArith QArith Qabs Qround Lqa Lia List Bool Setoid Morphisms.
From ToS Require Import CauchyReal.
From ToS Require Import SeriesConvergence.
From ToS Require Import stdlib.FiniteSums.
From ToS Require Import stdlib.FiniteProbabilityModel.
From ToS Require Import stdlib.ChebyshevLLN.
From ToS Require Import stdlib.IndependentTrials.
From ToS Require Import stdlib.foundations.MixingGeneral.
From ToS Require Import foundation.RoleLimitLadder.
Import ListNotations.
Open Scope Q_scope.

(** Helper: left multiplication preserves <= on Q for non-negative multiplier. *)
Lemma Qmult_le_compat_l_local : forall x y z : Q,
  x <= y -> 0 <= z -> z * x <= z * y.
Proof.
  intros x y z Hxy Hz.
  rewrite (Qmult_comm z x), (Qmult_comm z y).
  apply Qmult_le_compat_r; assumption.
Qed.

Lemma qn_zero : qn 0 == 0.
Proof. reflexivity. Qed.

Lemma qn_one : qn 1 == 1.
Proof. reflexivity. Qed.

Lemma qn_le : forall m n : nat, (m <= n)%nat -> qn m <= qn n.
Proof.
  intros m n H. unfold qn. rewrite <- Zle_Qle. lia.
Qed.

Lemma qn_add : forall m n : nat, qn (m + n) == qn m + qn n.
Proof.
  intros m n. unfold qn. rewrite Nat2Z.inj_add, inject_Z_plus. reflexivity.
Qed.

(* ===================================================================== *)
(*  1. Exact Third & Fourth Central Moments and O(1/n^2) Deviation Bound *)
(* ===================================================================== *)

Section TrajectoryLLN.

Variable Out : Type.
Variable space : list Out.
Variable w : Out -> Q.
Hypothesis w_nonneg : forall o, In o space -> 0 <= w o.
Hypothesis w_total : lsum w space == 1.
Variable X : Out -> Q.

Definition mu3 : Q :=
  lsum (fun o =>
    ((X o - mu Out space w X) *
     (X o - mu Out space w X) *
     (X o - mu Out space w X)) * w o) space.

Definition mu4 : Q :=
  lsum (fun o =>
    ((X o - mu Out space w X) *
     (X o - mu Out space w X) *
     (X o - mu Out space w X) *
     (X o - mu Out space w X)) * w o) space.

Definition C4_moment : Q :=
  mu4 + 3 * (sigma2 Out space w X * sigma2 Out space w X).

Lemma mu4_nonneg : 0 <= mu4.
Proof.
  unfold mu4. apply lsum_nonneg. intros o Ho.
  set (d := X o - mu Out space w X).
  setoid_replace (d * d * d * d * w o) with (((d * d) * (d * d)) * w o) by ring.
  apply Qmult_le_0_compat; [ apply Qsq_nonneg_l | apply w_nonneg, Ho ].
Qed.

Lemma C4_moment_nonneg : 0 <= C4_moment.
Proof.
  unfold C4_moment.
  pose proof mu4_nonneg as H4.
  pose proof (Qsq_nonneg_l (sigma2 Out space w X)) as Hs.
  lra.
Qed.

(** Exact third central moment of the n-trial sum: E[(S_n - n*mu)^3] = n * mu_3. *)
Theorem sum_third_central_moment : forall n : nat,
  lsum (fun s =>
    ((total Out X s - qn n * mu Out space w X) *
     (total Out X s - qn n * mu Out space w X) *
     (total Out X s - qn n * mu Out space w X)) * weight Out w s)
    (trials Out space n) == qn n * mu3.
Proof.
  induction n as [| n IH]; [ simpl; unfold qn; simpl; ring | ].
  rewrite trials_step.
  set (m := mu Out space w X).
  set (s2 := sigma2 Out space w X).
  rewrite (lsum_ext _ _
    (fun o =>
      (((X o - m) * (X o - m) * (X o - m)) * w o +
       (3 * qn n * s2) * ((X o - m) * w o)) +
      (qn n * mu3) * w o)).
  - rewrite !lsum_plus, !lsum_scale.
    unfold m, s2. fold mu3.
    rewrite (centred_mean Out space w w_total X), w_total, qn_S.
    ring.
  - intros o _. cbn [total weight].
    rewrite (lsum_ext _ _
      (fun r =>
        ((((X o - m) * (X o - m) * (X o - m)) * w o) * weight Out w r +
         ((3 * (X o - m) * (X o - m) * w o) *
          ((total Out X r - qn n * m) * weight Out w r))) +
        (((3 * (X o - m) * w o) *
          (((total Out X r - qn n * m) * (total Out X r - qn n * m)) * weight Out w r)) +
         (w o *
          (((total Out X r - qn n * m) *
            (total Out X r - qn n * m) *
            (total Out X r - qn n * m)) * weight Out w r)))))
      by (intros r _; rewrite qn_S; ring).
    rewrite !lsum_plus, !lsum_scale.
    unfold m, s2.
    rewrite (trials_total Out space w w_total n),
            (sum_mean Out space w w_total X n),
            (sum_variance Out space w w_total X n),
            IH.
    ring.
Qed.

(** ★★ EXACT FOURTH CENTRAL MOMENT OF INDEPENDENT TRIALS (0 axioms):
    E[(S_n - n*mu)^4] = n * mu_4 + 3 * n * (n - 1) * sigma^4! *)
Theorem sum_fourth_central_moment : forall n : nat,
  lsum (fun s =>
    ((total Out X s - qn n * mu Out space w X) *
     (total Out X s - qn n * mu Out space w X) *
     (total Out X s - qn n * mu Out space w X) *
     (total Out X s - qn n * mu Out space w X)) * weight Out w s)
    (trials Out space n) ==
  qn n * mu4 +
  3 * qn n * (qn n - 1) * (sigma2 Out space w X * sigma2 Out space w X).
Proof.
  induction n as [| n IH]; [ simpl; unfold qn; simpl; ring | ].
  rewrite trials_step.
  set (m := mu Out space w X).
  set (s2 := sigma2 Out space w X).
  rewrite (lsum_ext _ _
    (fun o =>
      ((((X o - m) * (X o - m) * (X o - m) * (X o - m)) * w o +
        (6 * qn n * s2) * (((X o - m) * (X o - m)) * w o)) +
       ((4 * qn n * mu3) * ((X o - m) * w o) +
        (qn n * mu4 + 3 * qn n * (qn n - 1) * (s2 * s2)) * w o)))).
  - rewrite !lsum_plus, !lsum_scale.
    unfold m, s2. fold mu4.
    fold (sigma2 Out space w X).
    rewrite (centred_mean Out space w w_total X), w_total, qn_S.
    ring.
  - intros o _. cbn [total weight].
    rewrite (lsum_ext _ _
      (fun r =>
        (((((X o - m) * (X o - m) * (X o - m) * (X o - m)) * w o) * weight Out w r +
          ((4 * (X o - m) * (X o - m) * (X o - m) * w o) *
           ((total Out X r - qn n * m) * weight Out w r))) +
         (((6 * (X o - m) * (X o - m) * w o) *
           (((total Out X r - qn n * m) * (total Out X r - qn n * m)) * weight Out w r)) +
          (((4 * (X o - m) * w o) *
            (((total Out X r - qn n * m) *
              (total Out X r - qn n * m) *
              (total Out X r - qn n * m)) * weight Out w r)) +
           (w o *
            (((total Out X r - qn n * m) *
              (total Out X r - qn n * m) *
              (total Out X r - qn n * m) *
              (total Out X r - qn n * m)) * weight Out w r)))))))
      by (intros r _; rewrite qn_S; ring).
    rewrite !lsum_plus, !lsum_scale.
    unfold m, s2.
    rewrite (trials_total Out space w w_total n),
            (sum_mean Out space w w_total X n),
            (sum_variance Out space w w_total X n),
            (sum_third_central_moment n),
            IH.
    ring.
Qed.

Lemma fourth_moment_quadratic_upper : forall n : nat,
  (1 <= n)%nat ->
  qn n * mu4 +
  3 * qn n * (qn n - 1) * (sigma2 Out space w X * sigma2 Out space w X) <=
  (qn n * qn n) * C4_moment.
Proof.
  intros n Hn.
  assert (Hn1 : 1 <= qn n) by (rewrite <- qn_one; apply qn_le, Hn).
  pose proof mu4_nonneg as H4.
  pose proof (Qsq_nonneg_l (sigma2 Out space w X)) as Hs4.
  unfold C4_moment.
  assert (Hterm1 : 0 <= qn n * (qn n - 1) * mu4)
    by (apply Qmult_le_0_compat; [ nra | exact H4 ]).
  assert (Hterm2 : 0 <= 3 * qn n * (sigma2 Out space w X * sigma2 Out space w X))
    by (apply Qmult_le_0_compat; [ lra | exact Hs4 ]).
  lra.
Qed.

Lemma deviates_fourth_power_le : forall n eps s,
  (1 <= n)%nat ->
  0 < eps ->
  deviates Out space w X n eps s = true ->
  (qn n * qn n) * (qn n * qn n) * (eps * eps * eps * eps) <=
  (total Out X s - qn n * mu Out space w X) *
  (total Out X s - qn n * mu Out space w X) *
  (total Out X s - qn n * mu Out space w X) *
  (total Out X s - qn n * mu Out space w X).
Proof.
  intros n eps s Hn Heps Hdev.
  pose proof (deviates_sq Out space w X n eps s ltac:(lia) Heps Hdev) as Hsq.
  apply Qle_bool_iff in Hsq.
  unfold sq in Hsq.
  assert (Hnn : 0 <= (qn n * eps) * (qn n * eps)) by apply Qsq_nonneg_l.
  assert (Hpow4 :
    ((qn n * eps) * (qn n * eps)) * ((qn n * eps) * (qn n * eps)) <=
    ((total Out X s - qn n * mu Out space w X) *
     (total Out X s - qn n * mu Out space w X)) *
    ((total Out X s - qn n * mu Out space w X) *
     (total Out X s - qn n * mu Out space w X))).
  { apply Qle_trans with
      (((qn n * eps) * (qn n * eps)) *
       ((total Out X s - qn n * mu Out space w X) *
        (total Out X s - qn n * mu Out space w X))).
    - apply Qmult_le_compat_l_local; [ exact Hsq | exact Hnn ].
    - apply Qmult_le_compat_r; [ exact Hsq | apply Qsq_nonneg_l ]. }
  lra.
Qed.

(** ★★ FOURTH-MOMENT O(1/n^2) DEVIATION BOUND (0 axioms):
    For every n >= 1 and eps > 0,
      P(|S_n/n - mu| >= eps) <= C4_moment / (n^2 * eps^4)! *)
Theorem fourth_moment_deviation_bound : forall n eps,
  (1 <= n)%nat ->
  0 < eps ->
  prob_n Out space w n (deviates Out space w X n eps) <=
  C4_moment / ((qn n * qn n) * (eps * eps * eps * eps)).
Proof.
  intros n eps Hn Heps.
  assert (Hqn : 0 < qn n) by (apply qn_pos; lia).
  assert (Hqn2 : 0 < qn n * qn n) by nra.
  assert (Heps2 : 0 < eps * eps) by nra.
  assert (Heps4 : 0 < eps * eps * eps * eps) by nra.
  set (A4 := (qn n * qn n) * (qn n * qn n) * (eps * eps * eps * eps)).
  assert (HA4_pos : 0 < A4).
  { unfold A4. apply Qmult_lt_0_compat; [ apply Qmult_lt_0_compat; exact Hqn2 | exact Heps4 ]. }
  assert (Hmarkov :
    A4 * prob_n Out space w n (deviates Out space w X n eps) <=
    (qn n * qn n) * C4_moment).
  { unfold prob_n. rewrite prob_sum, <- lsum_scale.
    apply Qle_trans with
      (lsum (fun s =>
        ((total Out X s - qn n * mu Out space w X) *
         (total Out X s - qn n * mu Out space w X) *
         (total Out X s - qn n * mu Out space w X) *
         (total Out X s - qn n * mu Out space w X)) * weight Out w s)
        (trials Out space n));
      [ | rewrite sum_fourth_central_moment; apply (fourth_moment_quadratic_upper n Hn) ].
    apply lsum_le. intros s Hs.
    pose proof (weight_nonneg Out space w w_nonneg n s Hs) as Hws.
    set (d := total Out X s - qn n * mu Out space w X).
    destruct (deviates Out space w X n eps s) eqn:Edev.
    - pose proof (deviates_fourth_power_le n eps s Hn Heps Edev) as H4.
      fold A4 d in H4.
      apply Qmult_le_compat_r; [ exact H4 | exact Hws ].
    - setoid_replace (A4 * 0) with 0 by ring.
      setoid_replace (d * d * d * d * weight Out w s)
        with (((d * d) * (d * d)) * weight Out w s) by ring.
      apply Qmult_le_0_compat; [ apply Qsq_nonneg_l | exact Hws ]. }
  apply Qle_shift_div_l; [ apply Qmult_lt_0_compat; [ exact Hqn2 | exact Heps4 ] | ].
  apply Qmult_le_l with (qn n * qn n); [ exact Hqn2 | ].
  setoid_replace
    ((qn n * qn n) *
     (prob_n Out space w n (deviates Out space w X n eps) *
      ((qn n * qn n) * (eps * eps * eps * eps))))
    with (A4 * prob_n Out space w n (deviates Out space w X n eps))
    by (unfold A4; ring).
  exact Hmarkov.
Qed.

(* ===================================================================== *)
(*  2. Constructive Trajectory Strong Law of Large Numbers               *)
(*     (Simultaneous Uniform Horizon Bound)                             *)
(* ===================================================================== *)

(** Prefix projection invariance: an event depending only on the first k <= M
    outcomes of an M-trial trajectory has the exact same probability on
    trials M as on trials k! *)
Theorem prob_n_firstn : forall (k M : nat) (A : list Out -> bool),
  (k <= M)%nat ->
  prob_n Out space w M (fun s => A (firstn k s)) ==
  prob_n Out space w k A.
Proof.
  induction k as [| k IH]; intros M A HkM.
  - unfold prob_n. rewrite !prob_sum. cbn [firstn trials lsum weight].
    destruct (A []);
      [ rewrite (trials_total Out space w w_total M); ring
      | rewrite lsum_zero; ring ].
  - destruct M as [| M']; [ lia | ].
    assert (HkM' : (k <= M')%nat) by lia.
    unfold prob_n. rewrite !prob_sum, !trials_step.
    apply lsum_ext. intros o _.
    cbn [firstn weight].
    transitivity (w o * prob_n Out space w M' (fun r => A (o :: firstn k r))).
    + unfold prob_n. rewrite prob_sum, <- lsum_scale.
      apply lsum_ext. intros r _. destruct (A (o :: firstn k r)); ring.
    + rewrite (IH M' (fun u => A (o :: u)) HkM').
      unfold prob_n. rewrite prob_sum, <- lsum_scale.
      apply lsum_ext. intros u _. destruct (A (o :: u)); ring.
Qed.

(** Finite union bound for existsb over any finite index list. *)
Lemma prob_existsb_union_bound : forall (ks : list nat) (E : nat -> list Out -> bool) (M : nat),
  prob_n Out space w M (fun s => existsb (fun k => E k s) ks) <=
  lsum (fun k => prob_n Out space w M (E k)) ks.
Proof.
  intros ks E M.
  induction ks as [| k ks IH]; cbn [existsb lsum].
  - unfold prob_n. rewrite prob_sum, lsum_zero. lra.
  - unfold prob_n in *.
    change (fun s : list Out => (E k s || existsb (fun k0 => E k0 s) ks)%bool)
      with (e_or (list Out) (E k) (fun s => existsb (fun k0 => E k0 s) ks)).
    pose proof (inclusion_exclusion (list Out) (trials Out space M) (weight Out w)
                  (E k) (fun s => existsb (fun k0 => E k0 s) ks)) as Hie.
    pose proof (prob_nonneg (list Out) (trials Out space M) (weight Out w)
                  (weight_nonneg Out space w w_nonneg M)
                  (e_and (list Out) (E k) (fun s => existsb (fun k0 => E k0 s) ks))) as Hand.
    lra.
Qed.

Lemma seq_snoc_local : forall start len : nat,
  seq start (S len) = seq start len ++ [start + len]%nat.
Proof.
  intros start len. revert start.
  induction len as [| len IH]; intro start.
  - cbn. rewrite Nat.add_0_r. reflexivity.
  - change (seq start (S (S len))) with (start :: seq (S start) (S len)).
    change (seq start (S len) ++ [start + S len]%nat)
      with (start :: (seq (S start) len ++ [start + S len]%nat)).
    f_equal. rewrite (IH (S start)).
    replace (S start + len)%nat with (start + S len)%nat by lia.
    reflexivity.
Qed.

Lemma telescoping_reciprocals : forall N0 len : nat,
  (2 <= N0)%nat ->
  lsum (fun k => 1 / qn (k - 1) - 1 / qn k) (seq N0 len) ==
  1 / qn (N0 - 1) - 1 / qn (N0 + len - 1).
Proof.
  intros N0 len HN0.
  induction len as [| len IH].
  - cbn [seq lsum]. replace (N0 + 0 - 1)%nat with (N0 - 1)%nat by lia. ring.
  - rewrite seq_snoc_local, lsum_app, IH.
    cbn [lsum].
    replace (N0 + S len - 1)%nat with (N0 + len)%nat by lia.
    ring.
Qed.

Lemma reciprocal_square_le_telescope : forall k : nat,
  (2 <= k)%nat ->
  1 / (qn k * qn k) <= 1 / qn (k - 1) - 1 / qn k.
Proof.
  intros k Hk.
  set (a := qn (k - 1)).
  assert (Ha : 0 < a) by (unfold a; apply qn_pos; lia).
  assert (Hk_eq : qn k == a + 1).
  { replace k with (S (k - 1)) by lia.
    rewrite qn_S. unfold a. replace (S (k - 1) - 1)%nat with (k - 1)%nat by lia. ring. }
  rewrite !Hk_eq.
  assert (Hid :
    (1 / a - 1 / (a + 1)) - 1 / ((a + 1) * (a + 1)) ==
    1 / (a * ((a + 1) * (a + 1)))).
  { field. split; lra. }
  assert (Hpos : 0 <= 1 / (a * ((a + 1) * (a + 1)))).
  { apply Qle_shift_div_l; [ apply Qmult_lt_0_compat; [ exact Ha | nra ] | lra ]. }
  lra.
Qed.

(** Uniform telescoping upper bound on sum_{k=N0}^{N0+len-1} 1/k^2 <= 1/(N0 - 1),
    completely independent of len! *)
Theorem reciprocal_squares_tail_bound : forall N0 len : nat,
  (2 <= N0)%nat ->
  lsum (fun k => 1 / (qn k * qn k)) (seq N0 len) <= 1 / qn (N0 - 1).
Proof.
  intros N0 len HN0.
  eapply Qle_trans.
  - apply lsum_le. intros k Hk. apply in_seq in Hk.
    apply reciprocal_square_le_telescope; lia.
  - rewrite (telescoping_reciprocals N0 len HN0).
    assert (Hlast : 0 <= 1 / qn (N0 + len - 1)).
    { apply Qle_shift_div_l; [ apply qn_pos; lia | lra ]. }
    lra.
Qed.

(** Event on M-trial trajectories: SOME intermediate stage k in [N0, M] deviates
    from mu by at least eps! *)
Definition trajectory_deviates_in_window (N0 M : nat) (eps : Q) (s : list Out) : bool :=
  existsb (fun k => deviates Out space w X k eps (firstn k s))
          (seq N0 (S M - N0)).

(** Explicit computable Strong-LLN threshold stage from eps and delta. *)
Definition strong_stage (eps delta : Q) : nat :=
  (2 + Z.to_nat (Qceiling (C4_moment / (delta * (eps * eps * eps * eps)))))%nat.

Lemma strong_stage_ge_2 : forall eps delta, (2 <= strong_stage eps delta)%nat.
Proof. intros; unfold strong_stage; lia. Qed.

(** Uniform window deviation bound for ANY N0 >= 2 and ANY horizon M >= N0:
    P_M(exists k in [N0, M], |S_k/k - mu| >= eps) <= C4_moment / ((N0 - 1) * eps^4)! *)
Theorem trajectory_window_deviation_bound : forall (N0 M : nat) (eps : Q),
  (2 <= N0)%nat ->
  (N0 <= M)%nat ->
  0 < eps ->
  prob_n Out space w M (trajectory_deviates_in_window N0 M eps) <=
  C4_moment / (qn (N0 - 1) * (eps * eps * eps * eps)).
Proof.
  intros N0 M eps HN0 HNM Heps.
  assert (Heps2 : 0 < eps * eps) by nra.
  assert (Heps4 : 0 < eps * eps * eps * eps) by nra.
  assert (HqN0 : 0 < qn (N0 - 1)) by (apply qn_pos; lia).
  unfold trajectory_deviates_in_window.
  eapply Qle_trans; [ apply prob_existsb_union_bound | ].
  eapply Qle_trans with
    (lsum (fun k => (C4_moment / (eps * eps * eps * eps)) * (1 / (qn k * qn k)))
          (seq N0 (S M - N0))).
  - apply lsum_le. intros k Hk. apply in_seq in Hk.
    rewrite (prob_n_firstn k M (deviates Out space w X k eps) ltac:(lia)).
    eapply Qle_trans; [ apply (fourth_moment_deviation_bound k eps ltac:(lia) Heps) | ].
    assert (Hqk : 0 < qn k) by (apply qn_pos; lia).
    assert (Heq :
      C4_moment / ((qn k * qn k) * (eps * eps * eps * eps)) ==
      (C4_moment / (eps * eps * eps * eps)) * (1 / (qn k * qn k)))
      by (field; split; nra).
    lra.
  - rewrite lsum_scale.
    pose proof C4_moment_nonneg as HC4.
    assert (Hcoef_nn : 0 <= C4_moment / (eps * eps * eps * eps))
      by (apply Qle_shift_div_l; [ exact Heps4 | lra ]).
    eapply Qle_trans.
    + apply Qmult_le_compat_l_local;
        [ apply (reciprocal_squares_tail_bound N0 (S M - N0) HN0) | exact Hcoef_nn ].
    + assert (Heq2 :
        (C4_moment / (eps * eps * eps * eps)) * (1 / qn (N0 - 1)) ==
        C4_moment / (qn (N0 - 1) * (eps * eps * eps * eps)))
        by (field; split; lra).
      lra.
Qed.

(** ★★ CONSTRUCTIVE TRAJECTORY STRONG LAW OF LARGE NUMBERS (0 axioms):
    For EVERY eps > 0 and delta > 0, and for EVERY N0 >= strong_stage eps delta
    and EVERY arbitrarily large horizon M >= N0, the probability on trials M that
    ANY intermediate stage k in [N0, M] deviates from mu by at least eps is <= delta! *)
Theorem trajectory_strong_law_uniform_horizon :
  forall eps delta : Q,
    0 < eps ->
    0 < delta ->
    forall N0 M : nat,
      (strong_stage eps delta <= N0)%nat ->
      (N0 <= M)%nat ->
      prob_n Out space w M (trajectory_deviates_in_window N0 M eps) <= delta.
Proof.
  intros eps delta Heps Hdelta N0 M HN0 HNM.
  assert (HN0_2 : (2 <= N0)%nat) by (unfold strong_stage in HN0; lia).
  assert (Heps2 : 0 < eps * eps) by nra.
  assert (Heps4 : 0 < eps * eps * eps * eps) by nra.
  assert (HqN0 : 0 < qn (N0 - 1)) by (apply qn_pos; lia).
  eapply Qle_trans; [ apply (trajectory_window_deviation_bound N0 M eps HN0_2 HNM Heps) | ].
  apply Qle_shift_div_r; [ apply Qmult_lt_0_compat; [ exact HqN0 | exact Heps4 ] | ].
  assert (Hbig : C4_moment / (delta * (eps * eps * eps * eps)) <= qn (N0 - 1)).
  { apply Qle_trans with (inject_Z (Qceiling (C4_moment / (delta * (eps * eps * eps * eps))))).
    - apply Qle_ceiling.
    - unfold qn. rewrite <- Zle_Qle. unfold strong_stage in HN0. lia. }
  assert (Hid :
    C4_moment ==
    (C4_moment / (delta * (eps * eps * eps * eps))) *
    (delta * (eps * eps * eps * eps)))
    by (field; split; lra).
  rewrite Hid.
  setoid_replace
    (delta * (qn (N0 - 1) * (eps * eps * eps * eps)))
    with (qn (N0 - 1) * (delta * (eps * eps * eps * eps))) by ring.
  apply Qmult_le_compat_r; [ exact Hbig | apply Qlt_le_weak, Qmult_lt_0_compat; assumption ].
Qed.

End TrajectoryLLN.

(** P4 Constructive Boundary of Classical Almost-Sure Completed Trajectories:
    Deciding on an arbitrary infinite binary trajectory omega : nat -> bool
    whether a decidable stage-deviation predicate ever fires at some k >= N0
    is constructively equivalent (<->) to RoleLimitLadder.LPO! *)
Definition CompletedTailDecidable : Prop :=
  forall (bad : (nat -> bool) -> nat -> bool) (omega : nat -> bool) (N0 : nat),
    (exists k : nat, (N0 <= k)%nat /\ bad omega k = true) \/
    (forall k : nat, (N0 <= k)%nat -> bad omega k = false).

Theorem completed_infinite_tail_event_iff_LPO :
  CompletedTailDecidable <-> LPO.
Proof.
  split.
  - intros Hct g.
    destruct (Hct (fun om k => om k) g 0%nat) as [[k [_ Hk]] | Hnone].
    + left. exists k. exact Hk.
    + right. intro n. apply Hnone. lia.
  - intros Hlpo bad omega N0.
    destruct (Hlpo (fun d => bad omega (N0 + d)%nat)) as [[d Hd] | Hnone].
    + left. exists (N0 + d)%nat. split; [ lia | exact Hd ].
    + right. intros k Hk.
      replace k with (N0 + (k - N0))%nat by lia.
      apply Hnone.
Qed.

(** And deciding the full Pi^0_2 completed almost-sure stabilization predicate
    ("exists N0, forall k >= N0, no deviation" vs "infinitely many deviations")
    across countable sequence families is constructively equivalent (<->) to
    the cascade rung RoleLimitLadder.LPO_omega! *)
Definition CompletedAlmostSureStabilizationDecidable : Prop :=
  forall (dev : nat -> nat -> bool),
    (exists N0 : nat, forall k : nat, (N0 <= k)%nat -> forall m : nat, dev k m = false) \/
    (forall N0 : nat, exists k : nat, (N0 <= k)%nat /\ exists m : nat, dev k m = true).

Theorem completed_almost_sure_stabilization_iff_LPO_omega :
  CompletedAlmostSureStabilizationDecidable <-> LPO_omega.
Proof.
  split.
  - intros Hcas a.
    destruct (Hcas a) as [[N0 HN0] | Hinf].
    + left. exists N0. intros k Hk [m Hm].
      rewrite (HN0 k Hk m) in Hm. discriminate.
    + right. intro N0. destruct (Hinf N0) as [k [Hk [m Hm]]].
      exists k. split; [ exact Hk | exists m; exact Hm ].
  - intros Hlo dev.
    destruct (Hlo dev) as [[N0 HN0] | Hinf].
    + left. exists N0. intros k Hk m.
      destruct (dev k m) eqn:Ed; [ | reflexivity ].
      exfalso. apply (HN0 k Hk). exists m. exact Ed.
    + right. intro N0. destruct (Hinf N0) as [k [Hk [m Hm]]].
      exists k. split; [ exact Hk | exists m; exact Hm ].
Qed.

(* ===================================================================== *)
(*  3. General N-State Markov Ergodic Contraction & Cauchy Convergence   *)
(* ===================================================================== *)

Local Open Scope cauchy_scope.

Definition is_dist_N (N : nat) (p : nat -> Q) : Prop :=
  (forall i, (i < N)%nat -> 0 <= p i) /\ ssum N p == 1.

Definition l1_dist (N : nat) (p q : nat -> Q) : Q :=
  ssum N (fun j => Qabs (p j - q j)).

Definition doeblin_minorized (N : nat) (T : Mat) (eps0 : Q) : Prop :=
  0 < eps0 /\ forall i j, (i < N)%nat -> (j < N)%nat -> eps0 <= T i j.

Lemma Qabs_lsum_le : forall (A : Type) (f : A -> Q) (l : list A),
  Qabs (lsum f l) <= lsum (fun x => Qabs (f x)) l.
Proof.
  intros A f l. induction l as [| x l IH]; cbn [lsum].
  - rewrite Qabs_pos; lra.
  - eapply Qle_trans; [ apply Qabs_triangle | lra ].
Qed.

Lemma l1_dist_nonneg : forall N p q, 0 <= l1_dist N p q.
Proof.
  intros N p q. apply lsum_nonneg. intros j _. apply Qabs_nonneg.
Qed.

Lemma l1_dist_component_le : forall N p q j,
  (j < N)%nat -> Qabs (p j - q j) <= l1_dist N p q.
Proof.
  intros N p q j Hj. unfold l1_dist, ssum.
  apply (lsum_term_le nat (fun k => Qabs (p k - q k)) (seq 0 N)).
  - intros k _. apply Qabs_nonneg.
  - apply in_seq; lia.
Qed.

Lemma l1_dist_le_two : forall N p q,
  is_dist_N N p -> is_dist_N N q -> l1_dist N p q <= 2.
Proof.
  intros N p q [Hp0 Hp1] [Hq0 Hq1].
  unfold l1_dist.
  eapply Qle_trans with (ssum N (fun j => p j + q j)).
  - apply lsum_le. intros j Hj. apply in_seq in Hj.
    setoid_replace (p j - q j) with (p j + (- q j)) by ring.
    eapply Qle_trans; [ apply Qabs_triangle | ].
    rewrite Qabs_opp, Qabs_pos, Qabs_pos; try (apply Hp0; lia); try (apply Hq0; lia); lra.
  - unfold ssum in *. rewrite lsum_plus, Hp1, Hq1. lra.
Qed.

Lemma doeblin_implies_nonneg : forall N T eps0,
  doeblin_minorized N T eps0 -> nonneg_mat N T.
Proof.
  intros N T eps0 [Heps Hmin] i j Hi Hj.
  pose proof (Hmin i j Hi Hj). lra.
Qed.

Lemma ssum_const_qn : forall N (c : Q),
  ssum N (fun _ => c) == qn N * c.
Proof.
  intros N c. unfold ssum, qn. rewrite lsum_const, length_seq. reflexivity.
Qed.

Lemma doeblin_rate_bounds : forall N T eps0,
  (1 <= N)%nat ->
  rows_one N T ->
  doeblin_minorized N T eps0 ->
  0 < qn N * eps0 /\ qn N * eps0 <= 1.
Proof.
  intros N T eps0 HN Hrows [Heps Hmin].
  assert (HqN : 0 < qn N) by (apply qn_pos; lia).
  split; [ nra | ].
  rewrite <- (ssum_const_qn N eps0), <- (Hrows 0%nat ltac:(lia)).
  apply lsum_le. intros j Hj. apply in_seq in Hj.
  apply Hmin; lia.
Qed.

Lemma run_keeps_the_whole : forall N T p n,
  rows_one N T -> ssum N (run N T p n) == ssum N p.
Proof.
  intros N T p n Hrows.
  induction n as [| n IH]; [ reflexivity | ].
  cbn [run]. rewrite (step_keeps_the_whole N T _ Hrows). exact IH.
Qed.

Lemma run_preserves_dist_N : forall N T p n,
  nonneg_mat N T -> rows_one N T -> is_dist_N N p -> is_dist_N N (run N T p n).
Proof.
  intros N T p n Hnn Hrows [Hp0 Hp1].
  split.
  - induction n as [| n IH]; [ exact Hp0 | ].
    cbn [run]. apply (step_nonneg N T _ Hnn IH).
  - rewrite (run_keeps_the_whole N T p n Hrows). exact Hp1.
Qed.

Lemma run_add : forall N T p a b,
  run N T p (a + b) = run N T (run N T p b) a.
Proof.
  intros N T p a b. induction a as [| a IH]; [ reflexivity | ].
  cbn [Nat.add run]. rewrite IH. reflexivity.
Qed.

(** Shifted-kernel difference identity: subtracting eps0 from every entry of T
    leaves move(p) - move(q) invariant whenever ssum N p == ssum N q! *)
Lemma move_diff_shifted : forall N T eps0 p q j,
  ssum N p == ssum N q ->
  move N T p j - move N T q j ==
  ssum N (fun i => (p i - q i) * (T i j - eps0)).
Proof.
  intros N T eps0 p q j Hsum.
  unfold move, ssum in *.
  transitivity (lsum (fun i => (p i * T i j - q i * T i j) - (p i - q i) * eps0) (seq 0 N)).
  - rewrite !lsum_minus, lsum_scale_r, lsum_minus, Hsum. ring.
  - apply lsum_ext. intros i _. ring.
Qed.

(** ★★ ONE-STEP DOBRUSHIN / DOEBLIN L^1 CONTRACTION (0 axioms):
    Under uniform minorization eps0 <= T i j (0 < eps0), every step contracts
    the L^1 distance between any two equal-mass vectors by (1 - N * eps0)! *)
Theorem dobrushin_l1_contraction : forall N T eps0 p q,
  (1 <= N)%nat ->
  rows_one N T ->
  doeblin_minorized N T eps0 ->
  ssum N p == ssum N q ->
  l1_dist N (move N T p) (move N T q) <=
  (1 - qn N * eps0) * l1_dist N p q.
Proof.
  intros N T eps0 p q HN Hrows Hdoeb Hsum.
  destruct Hdoeb as [Heps Hmin].
  unfold l1_dist.
  eapply Qle_trans with
    (ssum N (fun j => ssum N (fun i => Qabs (p i - q i) * (T i j - eps0)))).
  - apply lsum_le. intros j Hj. apply in_seq in Hj.
    pose proof (move_diff_shifted N T eps0 p q j Hsum) as Hsh.
    qabs_rw Hsh.
    eapply Qle_trans; [ apply Qabs_lsum_le | ].
    apply lsum_le. intros i Hi. apply in_seq in Hi.
    rewrite Qabs_Qmult.
    pose proof (Hmin i j ltac:(lia) ltac:(lia)) as Hbij.
    rewrite (Qabs_pos (T i j - eps0)) by lra.
    lra.
  - rewrite ssum_swap.
    assert (Heq :
      ssum N (fun i => ssum N (fun j => Qabs (p i - q i) * (T i j - eps0))) ==
      (1 - qn N * eps0) * ssum N (fun i => Qabs (p i - q i))).
    { transitivity (ssum N (fun i => Qabs (p i - q i) * (1 - qn N * eps0))).
      - apply ssum_ext. intros i Hi.
        unfold ssum. rewrite lsum_scale.
        apply Qmult_comp; [ reflexivity | ].
        rewrite lsum_minus.
        fold (ssum N (T i)) (ssum N (fun _ => eps0)).
        rewrite (Hrows i Hi), ssum_const_qn. reflexivity.
      - unfold ssum. rewrite lsum_scale_r. ring. }
    lra.
Qed.

(** ★★ N-STEP GEOMETRIC L^1 CONTRACTION (0 axioms):
    l1_dist N (run N T p n) (run N T q n) <= (1 - N * eps0)^n * l1_dist N p q! *)
Theorem dobrushin_n_step_contraction : forall N T eps0 p q n,
  (1 <= N)%nat ->
  rows_one N T ->
  doeblin_minorized N T eps0 ->
  ssum N p == ssum N q ->
  l1_dist N (run N T p n) (run N T q n) <=
  Qpow (1 - qn N * eps0) n * l1_dist N p q.
Proof.
  intros N T eps0 p q n HN Hrows Hdoeb Hsum.
  pose proof (doeblin_rate_bounds N T eps0 HN Hrows Hdoeb) as [Hr0 Hr1].
  induction n as [| n IH]; cbn [run Qpow].
  - lra.
  - assert (Hsum_n : ssum N (run N T p n) == ssum N (run N T q n)).
    { rewrite !(run_keeps_the_whole N T _ n Hrows). exact Hsum. }
    eapply Qle_trans.
    + apply (dobrushin_l1_contraction N T eps0 (run N T p n) (run N T q n) HN Hrows Hdoeb Hsum_n).
    + setoid_replace
        ((1 - qn N * eps0) * Qpow (1 - qn N * eps0) n * l1_dist N p q)
        with ((1 - qn N * eps0) * (Qpow (1 - qn N * eps0) n * l1_dist N p q)) by ring.
      apply Qmult_le_compat_l_local; [ exact IH | lra ].
Qed.

Lemma Qpow_le_from_stage : forall r K n,
  0 <= r -> r <= 1 -> (K <= n)%nat -> Qpow r n <= Qpow r K.
Proof.
  intros r K n Hr0 Hr1 HKn.
  remember (n - K)%nat as d eqn:Ed.
  replace n with (K + d)%nat by lia. clear Ed HKn.
  induction d as [| d IH]; [ replace (K + 0)%nat with K by lia; lra | ].
  replace (K + S d)%nat with (S (K + d))%nat by lia.
  eapply Qle_trans; [ apply (Qpow_monotone_dec r (K + d) Hr0 Hr1) | exact IH ].
Qed.

Lemma geometric_rate_eventually_small : forall rho C eps : Q,
  0 <= rho -> rho < 1 -> 0 < C -> 0 < eps ->
  exists K : nat, forall n : nat, (K <= n)%nat -> C * Qpow rho n < eps.
Proof.
  intros rho C eps Hr0 Hr1 HC Heps.
  destruct (Qlt_le_dec 0 rho) as [Hpos | Hzero].
  - assert (HepsC : 0 < eps / C) by (apply Qlt_shift_div_l; lra).
    destruct (Qpow_vanish rho (eps / C) Hpos Hr1 HepsC) as [K HK].
    exists K. intros n Hn.
    pose proof (Qpow_le_from_stage rho K n Hr0 (Qlt_le_weak _ _ Hr1) Hn) as Hle.
    assert (HKC : C * Qpow rho K < C * (eps / C)).
    { rewrite (Qmult_comm C (Qpow rho K)), (Qmult_comm C (eps / C)).
      apply Qmult_lt_compat_r; [ exact HC | exact HK ]. }
    assert (HCe : C * (eps / C) == eps) by (field; lra).
    assert (Hmul : C * Qpow rho n <= C * Qpow rho K)
      by (apply Qmult_le_compat_l_local; [ exact Hle | lra ]).
    lra.
  - assert (Hrho0 : rho == 0) by lra.
    exists 1%nat. intros [| n'] Hn; [ lia | ].
    cbn [Qpow].
    assert (Hz : C * (rho * Qpow rho n') == 0).
    { transitivity (C * (0 * Qpow rho n')).
      - apply Qmult_comp; [ reflexivity | apply Qmult_comp; [ exact Hrho0 | reflexivity ] ].
      - ring. }
    lra.
Qed.

(** ★★ GENERAL N-STATE MARKOV ERGODIC CAUCHY CONVERGENCE (0 axioms):
    For EVERY Doeblin-minorized N-state Markov chain, EVERY initial distribution p,
    and EVERY state j < N, the state probability sequence n |-> run N T p n j is
    a Cauchy sequence! *)
Theorem general_markov_ergodic_cauchy : forall N T eps0 p j,
  (1 <= N)%nat ->
  rows_one N T ->
  doeblin_minorized N T eps0 ->
  is_dist_N N p ->
  (j < N)%nat ->
  is_cauchy (fun n => run N T p n j).
Proof.
  intros N T eps0 p j HN Hrows Hdoeb Hp Hj eps Heps.
  pose proof (doeblin_rate_bounds N T eps0 HN Hrows Hdoeb) as [Hr0 Hr1].
  pose proof (doeblin_implies_nonneg N T eps0 Hdoeb) as Hnn.
  set (rho := 1 - qn N * eps0).
  assert (Hrho0 : 0 <= rho) by (unfold rho; lra).
  assert (Hrho1 : rho < 1) by (unfold rho; lra).
  destruct (geometric_rate_eventually_small rho 4 eps Hrho0 Hrho1 ltac:(lra) Heps)
    as [K HK].
  exists K. intros m n Hm Hn.
  (* Compare both run p m and run p n against run p K! *)
  assert (HtoK : forall t : nat, (K <= t)%nat ->
            Qabs (run N T p t j - run N T p K j) <= 2 * Qpow rho K).
  { intros t Ht.
    set (d := (t - K)%nat).
    replace t with (K + d)%nat by lia.
    rewrite (run_add N T p K d).
    set (qd := run N T p d).
    assert (Hqd : is_dist_N N qd)
      by (unfold qd; apply (run_preserves_dist_N N T p d Hnn Hrows Hp)).
    assert (Hsum_qp : ssum N qd == ssum N p)
      by (destruct Hp as [_ A], Hqd as [_ B]; lra).
    eapply Qle_trans; [ apply (l1_dist_component_le N (run N T qd K) (run N T p K) j Hj) | ].
    eapply Qle_trans;
      [ apply (dobrushin_n_step_contraction N T eps0 qd p K HN Hrows Hdoeb Hsum_qp) | ].
    fold rho.
    pose proof (l1_dist_le_two N qd p Hqd Hp) as H2.
    pose proof (Qpow_nonneg rho K Hrho0) as Hpow.
    setoid_replace (2 * Qpow rho K) with (Qpow rho K * 2) by ring.
    apply Qmult_le_compat_l_local; [ exact H2 | exact Hpow ]. }
  pose proof (HtoK m Hm) as HmK.
  pose proof (HtoK n Hn) as HnK.
  pose proof (HK K (Nat.le_refl K)) as H4K.
  setoid_replace (run N T p m j - run N T p n j)
    with ((run N T p m j - run N T p K j) + (- (run N T p n j - run N T p K j))) by ring.
  eapply Qle_lt_trans; [ apply Qabs_triangle | ].
  rewrite Qabs_opp. lra.
Qed.

Definition ergodic_state_process
  (N : nat) (T : Mat) (eps0 : Q) (p : nat -> Q) (j : nat)
  (HN : (1 <= N)%nat)
  (Hrows : rows_one N T)
  (Hdoeb : doeblin_minorized N T eps0)
  (Hp : is_dist_N N p)
  (Hj : (j < N)%nat) : CauchySeq :=
  mkCauchy (fun n => run N T p n j)
           (general_markov_ergodic_cauchy N T eps0 p j HN Hrows Hdoeb Hp Hj).

(** ★★ UNIQUENESS OF THE ERGODIC LIMIT (INDEPENDENCE OF INITIAL DISTRIBUTION):
    For ANY two initial distributions p and q on N states, their state-j
    processes converge to the EXACT SAME Cauchy real (~~)! *)
Theorem ergodic_limit_independent_of_start :
  forall N T eps0 p q j
    (HN : (1 <= N)%nat)
    (Hrows : rows_one N T)
    (Hdoeb : doeblin_minorized N T eps0)
    (Hp : is_dist_N N p)
    (Hq : is_dist_N N q)
    (Hj : (j < N)%nat),
    ergodic_state_process N T eps0 p j HN Hrows Hdoeb Hp Hj ~~
    ergodic_state_process N T eps0 q j HN Hrows Hdoeb Hq Hj.
Proof.
  intros N T eps0 p q j HN Hrows Hdoeb Hp Hq Hj eps Heps.
  pose proof (doeblin_rate_bounds N T eps0 HN Hrows Hdoeb) as [Hr0 Hr1].
  set (rho := 1 - qn N * eps0).
  assert (Hrho0 : 0 <= rho) by (unfold rho; lra).
  assert (Hrho1 : rho < 1) by (unfold rho; lra).
  destruct (geometric_rate_eventually_small rho 2 eps Hrho0 Hrho1 ltac:(lra) Heps)
    as [K HK].
  exists K. intros n Hn. cbn [cs_seq ergodic_state_process].
  assert (Hsum : ssum N p == ssum N q)
    by (destruct Hp as [_ A], Hq as [_ B]; lra).
  apply Qle_lt_trans with (Qpow rho n * 2).
  - eapply Qle_trans; [ apply (l1_dist_component_le N (run N T p n) (run N T q n) j Hj) | ].
    eapply Qle_trans; [ apply (dobrushin_n_step_contraction N T eps0 p q n HN Hrows Hdoeb Hsum) | ].
    fold rho.
    pose proof (l1_dist_le_two N p q Hp Hq) as H2.
    pose proof (Qpow_nonneg rho n Hrho0) as Hpow.
    apply Qmult_le_compat_l_local; [ exact H2 | exact Hpow ].
  - pose proof (HK n Hn) as Hlt. lra.
Qed.

(** Uniform distribution on N >= 1 states & exponential convergence for
    doubly-stochastic Doeblin-minorized chains! *)
Definition uniform_dist_N (N : nat) (_ : nat) : Q := 1 / qn N.

Lemma uniform_dist_N_is_dist : forall N : nat,
  (1 <= N)%nat -> is_dist_N N (uniform_dist_N N).
Proof.
  intros N HN.
  assert (HqN : 0 < qn N) by (apply qn_pos; lia).
  split.
  - intros i _. unfold uniform_dist_N. apply Qle_shift_div_l; [ exact HqN | lra ].
  - unfold uniform_dist_N. rewrite ssum_const_qn. field. lra.
Qed.

Lemma doubly_stochastic_fixes_uniform : forall N T n j,
  (1 <= N)%nat ->
  columns_one N T ->
  (j < N)%nat ->
  run N T (uniform_dist_N N) n j == uniform_dist_N N j.
Proof.
  intros N T n j HN Hcols Hj.
  revert j Hj.
  induction n as [| n IH]; intros j Hj; [ reflexivity | ].
  cbn [run]. unfold move.
  transitivity (ssum N (fun i => uniform_dist_N N i * T i j)).
  - apply ssum_ext. intros i Hi. rewrite (IH i Hi). reflexivity.
  - unfold uniform_dist_N, ssum.
    rewrite lsum_scale. fold (ssum N (fun i => T i j)).
    rewrite (Hcols j Hj). ring.
Qed.

(** ★★ EXPONENTIAL L^1 CONVERGENCE TO UNIFORM FOR DOUBLY-STOCHASTIC CHAINS:
    For EVERY N-state doubly-stochastic Doeblin-minorized chain and EVERY
    initial distribution p,
      l1_dist N (run N T p n) (uniform_dist_N N)
        <= (1 - N * eps0)^n * l1_dist N p (uniform_dist_N N)! *)
Theorem doubly_stochastic_exponential_to_uniform : forall N T eps0 p n,
  (1 <= N)%nat ->
  rows_one N T ->
  columns_one N T ->
  doeblin_minorized N T eps0 ->
  is_dist_N N p ->
  l1_dist N (run N T p n) (uniform_dist_N N) <=
  Qpow (1 - qn N * eps0) n * l1_dist N p (uniform_dist_N N).
Proof.
  intros N T eps0 p n HN Hrows Hcols Hdoeb Hp.
  pose proof (uniform_dist_N_is_dist N HN) as Hu.
  assert (Hsum : ssum N p == ssum N (uniform_dist_N N))
    by (destruct Hp as [_ A], Hu as [_ B]; lra).
  assert (Heq_l1 :
    l1_dist N (run N T p n) (uniform_dist_N N) ==
    l1_dist N (run N T p n) (run N T (uniform_dist_N N) n)).
  { unfold l1_dist. apply ssum_ext. intros j Hj.
    apply Qabs_wd. rewrite (doubly_stochastic_fixes_uniform N T n j HN Hcols Hj). reflexivity. }
  rewrite Heq_l1.
  exact (dobrushin_n_step_contraction N T eps0 p (uniform_dist_N N) n HN Hrows Hdoeb Hsum).
Qed.
