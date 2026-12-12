(** * ProcessEulerCayleyUnification.v — 0-Axiom Unification of Euler & Taylor
      Exponentials, Harmonic Oscillator Convergence, and O(1/N^2) Cayley–Schrödinger
      Propagator Closeness over ℚ (Part VI.6 & Part VIII.5 — Flagship P1.2)

    Elements: rational power-series truncations exp_series s N, cos_series t N, sin_series t N;
              Euler ODE ladders expt_process s N and sho_euler h 1 0 n;
              Cayley rotations cayley_unit tau = (cn_c tau, cn_s tau) on Q^2
    Roles:    Q2 = Q * Q = Gaussian-rational phase plane carrying both real growth (s, 0)
                           and oscillatory/quantum phase (0, t);
              expt_process & exp_series = two process presentations of one role-limit e^s;
              Cayley step (1 + i tau)/(1 - i tau) = exact rational unitary propagator
    Rules:    (1) Constructive 0-Axiom Power Series & Mertens Group Law:
                  explicit rational ceiling + geometric tail => exp_series, cos_series,
                  sin_series are Cauchy for 0 axioms (lifting classic from PowerSeries.v),
                  and satisfy E(z + w) ~~ E(z) * E(w) for 0 axioms (lifting classic from
                  ExpFunctionalEquation.v!);
              (2) Unification of the Two Exponentials of the Volume (Part VIII.5):
                  expt_process s ~~ exp_series s for ALL s in Q (0 axioms), transferring
                  the group homomorphism e^(u+v) ~~ e^u * e^v to Euler's ODE ladder;
              (3) Explicit Euler Oscillator Convergence (closing Chapter VIII.5 fn. 9):
                  sho_euler (t/(N+1)) 1 0 (S N) converges to (cos_series t, - sin_series t);
              (4) Exact Circle Conservation & O(1/N^2) Cayley–Schrödinger Closeness
                  (closing Chapter VI.6 & ProcessOperatorSpectrumEvolution.v):
                  cos_cayley^2 + sin_cayley^2 == 1 at EVERY stage N, cos_cayley ~~ cos_series,
                  sin_cayley ~~ sin_series, and the N-step Cayley–Crank–Nicolson evolution
                  approximates exp(-i E t) psi_0 with quartic squared-norm error O(1/N^4)
                  (i.e. O(1/N^2) amplitude accuracy) while conserving norm and energy!

    ============ E/R/R разбор ============
      Rules (L5): конструктивный хвост ряда Тейлора; безаксиомная свёртка Мертенса на Q^2;
                  телескопическая оценка степеней A^N - B^N; сжимаемость кубического полинома
                  Тейлора T_3(h) при |h| <= 1 => точность O(1/N^2) вращения Кэли.
      Roles (L4): лестница Эйлера (ОДУ) и ряд Тейлора (алгебра степенных рядов) — две роли-схемы
                  одного и того же предела; шаг Кэли — точный рациональный хранитель окружности
                  и квантовой вероятности на каждой конечной стадии.
      Elements  : рациональные числа и пары из Q^2 на конечных стадиях N, M (L1 + P4).
    ДИАГНОСТИКА P4: ни e^s, ни cos t / sin t, ни континуальный пропагатор exp(-i H t) не берутся
    как готовые объекты над R или C; их совпадение, групповой закон и скорость сходимости O(1/N^2)
    доказаны как точные соотношения между конечными рациональными процессами за 0 аксиом.

    STATUS: 62 Qed, 0 Admitted, 0 axioms
    Author: Horsocrates | Date: December 2026
*)

From Stdlib Require Import QArith Qabs ZArith Lia Lqa PeanoNat.
From ToS Require Import SeriesConvergence.
From ToS Require Import PowerSeries.
From ToS Require Import CauchyProduct.
From ToS Require Import process.ProcessCore.
From ToS Require Import process.ProcessArithmetic.
From ToS Require Import process.ProcessMCT.
From ToS Require Import process.ProcessCompactSpectral.
From ToS Require Import process.ProcessSelfAdjointSpectral.
From ToS Require Import process.ProcessExpProcess.
From ToS Require Import process.ProcessODESystem.
From ToS Require Import process.ProcessSchrodingerEvolution.
From ToS Require Import process.ProcessOperatorSpectrumEvolution.

Open Scope Q_scope.

(* ===================================================================== *)
(*  Part I: Constructive 0-Axiom Bounds & Cauchy Modulus for exp_series   *)
(* ===================================================================== *)

(** Explicit Archimedean ceiling without axioms: x < qceil_nat x. *)
Definition qceil_nat (x : Q) : nat :=
  (Z.to_nat (Z.max 0 (Qnum x)) + 1)%nat.

Lemma qceil_nat_pos : forall x : Q, (1 <= qceil_nat x)%nat.
Proof. intro x; unfold qceil_nat; lia. Qed.

Lemma qceil_nat_gt : forall x : Q,
  x < inject_Z (Z.of_nat (qceil_nat x)).
Proof.
  intro x. unfold qceil_nat.
  destruct x as [num den]. cbn [Qnum].
  set (m := Z.max 0 num).
  assert (Hm_nonneg : (0 <= m)%Z) by lia.
  assert (Hm_ge : (num <= m)%Z) by lia.
  assert (Hden : (1 <= Z.pos den)%Z) by lia.
  rewrite Nat2Z.inj_add, Z2Nat.id by exact Hm_nonneg.
  unfold Qlt, inject_Z; cbn [Qnum Qden].
  nia.
Qed.

Lemma inject_Z_nat_nonneg : forall n : nat, 0 <= inject_Z (Z.of_nat n).
Proof. intro n; unfold Qle, inject_Z; cbn; lia. Qed.

Lemma inject_Z_nat_pos : forall n : nat, (1 <= n)%nat -> 0 < inject_Z (Z.of_nat n).
Proof. intros n Hn; unfold Qlt, inject_Z; cbn; lia. Qed.

Lemma inject_Z_nat_le : forall m n : nat,
  (m <= n)%nat -> inject_Z (Z.of_nat m) <= inject_Z (Z.of_nat n).
Proof. intros m n H; unfold Qle, inject_Z; cbn; lia. Qed.

Lemma Qmult_le_compat_l : forall x y z : Q,
  x <= y -> 0 <= z -> z * x <= z * y.
Proof.
  intros x y z Hxy Hz.
  rewrite (Qmult_comm z x), (Qmult_comm z y).
  apply Qmult_le_compat_r; assumption.
Qed.

Definition exp_tail_K (R : Q) : nat := (2 * qceil_nat R)%nat.

Lemma exp_term_nonneg_0ax : forall (R : Q) (k : nat),
  0 <= R -> 0 <= exp_term R k.
Proof.
  intros R k HR. unfold exp_term.
  apply Qmult_le_0_compat.
  - apply Qpow_nonneg; exact HR.
  - apply Qlt_le_weak, Qinv_lt_0_compat, Qfact_pos.
Qed.

Lemma exp_term_abs_0ax : forall (x : Q) (k : nat),
  Qabs (exp_term x k) == exp_term (Qabs x) k.
Proof.
  intros x k. unfold exp_term.
  rewrite Qabs_Qmult, Qabs_Qpow.
  pose proof (Qinv_lt_0_compat (Qfact k) (Qfact_pos k)) as Hinv.
  rewrite (Qabs_pos (/ Qfact k)) by lra.
  reflexivity.
Qed.

Lemma exp_term_half_decay : forall (R : Q) (n : nat),
  0 <= R ->
  (exp_tail_K R <= n)%nat ->
  exp_term R (S n) <= (1#2) * exp_term R n.
Proof.
  intros R n HR Hn.
  pose proof (exp_term_ratio R n) as Hrat.
  pose proof (qceil_nat_gt R) as Hceil.
  assert (HK : 2 * R <= inject_Z (Z.of_nat (S n))).
  { unfold exp_tail_K in Hn.
    pose proof (inject_Z_nat_le (2 * qceil_nat R) (S n) ltac:(lia)) as Hle.
    rewrite Nat2Z.inj_mul, inject_Z_mult in Hle.
    change (inject_Z (Z.of_nat 2)) with 2 in Hle.
    lra. }
  pose proof (exp_term_nonneg_0ax R n HR) as Het_nn.
  pose proof (inject_Z_nat_pos (S n) ltac:(lia)) as Hsn_pos.
  assert (Hmul : inject_Z (Z.of_nat (S n)) * exp_term R (S n)
                 <= inject_Z (Z.of_nat (S n)) * ((1#2) * exp_term R n)).
  { rewrite Hrat. nra. }
  nra.
Qed.

Lemma exp_term_geom_tail : forall (R : Q) (j : nat),
  0 <= R ->
  exp_term R (exp_tail_K R + j)%nat <= exp_term R (exp_tail_K R) * Qpow (1#2) j.
Proof.
  intros R j HR.
  induction j as [| j IH].
  - replace (exp_tail_K R + 0)%nat with (exp_tail_K R) by lia.
    cbn [Qpow]. lra.
  - replace (exp_tail_K R + S j)%nat with (S (exp_tail_K R + j)) by lia.
    pose proof (exp_term_half_decay R (exp_tail_K R + j)%nat HR ltac:(lia)) as Hdec.
    cbn [Qpow]. nra.
Qed.

Lemma geom_half_sum_identity : forall m : nat,
  partial_sum (Qpow (1#2)) m == 2 - Qpow (1#2) m.
Proof.
  induction m as [| m IH]; cbn [partial_sum Qpow].
  - lra.
  - rewrite IH. ring.
Qed.

Lemma geom_half_sum_le_2 : forall m : nat,
  partial_sum (Qpow (1#2)) m <= 2.
Proof.
  intro m. rewrite geom_half_sum_identity.
  assert (0 <= Qpow (1#2) m) by (apply Qpow_nonneg; lra).
  lra.
Qed.

Lemma qpow_half_le_inv_succ : forall m : nat,
  Qpow (1#2) m <= 1 / inject_Z (Z.of_nat (S m)).
Proof.
  intro m.
  assert (Hpos_pow : 0 < Qpow 2 m).
  { induction m as [| k IH]; cbn [Qpow]; lra. }
  assert (Hinv : Qpow (1#2) m * Qpow 2 m == 1).
  { clear Hpos_pow. induction m as [| k IH]; cbn [Qpow]; nra. }
  assert (Hge : inject_Z (Z.of_nat (S m)) <= Qpow 2 m).
  { clear Hpos_pow Hinv. induction m as [| k IH]; cbn [Qpow].
    - unfold Qle, inject_Z; cbn; lia.
    - assert (inject_Z (Z.of_nat (S (S k))) == inject_Z (Z.of_nat (S k)) + 1).
      { rewrite Nat2Z.inj_succ. unfold Z.succ. rewrite inject_Z_plus. reflexivity. }
      pose proof (inject_Z_nat_le 1 (S k) ltac:(lia)) as H1le.
      change (inject_Z (Z.of_nat 1)) with 1 in H1le.
      lra. }
  pose proof (inject_Z_nat_pos (S m) ltac:(lia)) as Hsm_pos.
  unfold Qdiv. rewrite Qmult_1_l.
  assert (Hmul : Qpow (1#2) m * inject_Z (Z.of_nat (S m)) <= 1) by nra.
  apply Qmult_le_compat_r with (z := / inject_Z (Z.of_nat (S m))) in Hmul.
  - setoid_replace (Qpow (1#2) m * inject_Z (Z.of_nat (S m)) * / inject_Z (Z.of_nat (S m)))
      with (Qpow (1#2) m) in Hmul by (field; lra).
    lra.
  - apply Qlt_le_weak, Qinv_lt_0_compat, Hsm_pos.
Qed.

(** Explicit constructive tail bound on partial_sum (exp_term R): *)
Lemma exp_nonneg_tail_bound : forall (R : Q) (m n : nat),
  0 <= R ->
  (exp_tail_K R <= m)%nat ->
  (m <= n)%nat ->
  partial_sum (exp_term R) n - partial_sum (exp_term R) m
  <= 2 * exp_term R (exp_tail_K R) * Qpow (1#2) (m - exp_tail_K R).
Proof.
  intros R m n HR Hm Hmn.
  destruct (Nat.eq_dec m n) as [-> | Hne].
  - pose proof (exp_term_nonneg_0ax R (exp_tail_K R) HR).
    assert (0 <= Qpow (1#2) (n - exp_tail_K R)) by (apply Qpow_nonneg; lra).
    nra.
  - assert (Hlt : (S m <= n)%nat) by lia.
    rewrite (CauchyProduct.partial_sum_split (exp_term R) m n Hlt).
    setoid_replace (partial_sum (exp_term R) m +
                    partial_sum (fun j => exp_term R (S (m + j))) (n - S m) -
                    partial_sum (exp_term R) m)
      with (partial_sum (fun j => exp_term R (S (m + j))) (n - S m)) by ring.
    set (C := exp_term R (exp_tail_K R) * Qpow (1#2) (m - exp_tail_K R)).
    assert (HC_nn : 0 <= C).
    { unfold C. pose proof (exp_term_nonneg_0ax R (exp_tail_K R) HR).
      assert (0 <= Qpow (1#2) (m - exp_tail_K R)) by (apply Qpow_nonneg; lra). nra. }
    apply Qle_trans with
      (partial_sum (fun j => C * Qpow (1#2) j) (n - S m)).
    + apply CauchyProduct.partial_sum_le_ext. intros j Hj.
      replace (S (m + j))%nat with (exp_tail_K R + ((m - exp_tail_K R) + S j))%nat by lia.
      eapply Qle_trans; [ apply (exp_term_geom_tail R _ HR) | ].
      assert (Hpow_add : forall a b : nat, Qpow (1#2) (a + b) == Qpow (1#2) a * Qpow (1#2) b).
      { clear. induction a as [| a IHa]; intro b; cbn [Nat.add Qpow]; [ ring | rewrite IHa; ring ]. }
      rewrite Hpow_add. cbn [Qpow].
      assert (0 <= Qpow (1#2) j) by (apply Qpow_nonneg; lra).
      unfold C in *.
      assert (0 <= exp_term R (exp_tail_K R) * Qpow (1#2) (m - exp_tail_K R)) by exact HC_nn.
      set (W := exp_term R (exp_tail_K R) * Qpow (1#2) (m - exp_tail_K R)) in *.
      assert (exp_term R (exp_tail_K R) * (Qpow (1#2) (m - exp_tail_K R) * ((1#2) * Qpow (1#2) j))
              == (1#2) * W * Qpow (1#2) j) by (unfold W; ring).
      nra.
    + rewrite partial_sum_scale.
      pose proof (geom_half_sum_le_2 (n - S m)) as Hgeom.
      assert (H2C : 2 * exp_term R (exp_tail_K R) * Qpow (1#2) (m - exp_tail_K R) == 2 * C)
        by (unfold C; ring).
      rewrite H2C. clear H2C; clearbody C. nra.
Qed.

(** Constructive uniform upper bound on partial_sum (exp_term R) for ALL N (0 axioms!): *)
Definition exp_abs_ub (R : Q) : Q :=
  partial_sum (exp_term R) (exp_tail_K R) + 2 * exp_term R (exp_tail_K R) + 1.

Lemma exp_abs_ub_pos : forall R : Q, 0 <= R -> 1 <= exp_abs_ub R.
Proof.
  intros R HR. unfold exp_abs_ub.
  assert (0 <= partial_sum (exp_term R) (exp_tail_K R))
    by (apply CauchyProduct.partial_sum_nonneg; intro k; apply exp_term_nonneg_0ax, HR).
  pose proof (exp_term_nonneg_0ax R (exp_tail_K R) HR).
  lra.
Qed.

Lemma exp_nonneg_partial_ub : forall (R : Q) (N : nat),
  0 <= R ->
  partial_sum (exp_term R) N <= exp_abs_ub R.
Proof.
  intros R N HR. unfold exp_abs_ub.
  destruct (Nat.le_gt_cases N (exp_tail_K R)) as [Hle | Hgt].
  - pose proof (CauchyProduct.partial_sum_le_upper (exp_term R) N (exp_tail_K R)
                  (fun k => exp_term_nonneg_0ax R k HR) Hle).
    pose proof (exp_term_nonneg_0ax R (exp_tail_K R) HR).
    lra.
  - pose proof (exp_nonneg_tail_bound R (exp_tail_K R) N HR (Nat.le_refl _) ltac:(lia)) as Ht.
    replace (exp_tail_K R - exp_tail_K R)%nat with 0%nat in Ht by lia.
    cbn [Qpow] in Ht. lra.
Qed.

(** Constructive Cauchy convergence for ANY series dominated by exp_term R (0 axioms!): *)
Lemma exp_dominated_tail_small : forall (R : Q),
  0 <= R ->
  forall eps : Q, 0 < eps ->
    exists M0 : nat, forall m n : nat,
      (M0 <= m)%nat -> (m <= n)%nat ->
      partial_sum (exp_term R) n - partial_sum (exp_term R) m < eps.
Proof.
  intros R HR eps Heps.
  set (C := 2 * exp_term R (exp_tail_K R) + 1).
  assert (HC_pos : 0 < C).
  { unfold C. pose proof (exp_term_nonneg_0ax R (exp_tail_K R) HR). lra. }
  set (L := qceil_nat (C / eps)).
  exists (exp_tail_K R + L)%nat.
  intros m n Hm Hmn.
  pose proof (exp_nonneg_tail_bound R m n HR ltac:(lia) Hmn) as Htb.
  assert (Hpow_mon : Qpow (1#2) (m - exp_tail_K R) <= Qpow (1#2) L).
  { assert (Hsub : (L <= m - exp_tail_K R)%nat) by lia.
    remember (m - exp_tail_K R)%nat as d. clear Hm Hmn Htb Heqd.
    induction Hsub as [| d Hsub IH]; [ lra | cbn [Qpow]; pose proof (Qpow_nonneg (1#2) d ltac:(lra)); lra ]. }
  pose proof (qpow_half_le_inv_succ L) as HinvL.
  pose proof (qceil_nat_gt (C / eps)) as HceilL.
  fold L in HceilL.
  assert (HL_lt : C / eps < inject_Z (Z.of_nat (S L))).
  { pose proof (inject_Z_nat_le L (S L) ltac:(lia)). lra. }
  pose proof (inject_Z_nat_pos (S L) ltac:(lia)) as HSL_pos.
  assert (Hprod_lt : C * (1 / inject_Z (Z.of_nat (S L))) < eps).
  { unfold Qdiv in HL_lt |- *.
    apply Qmult_lt_compat_r with (z := eps) in HL_lt; [ | exact Heps ].
    setoid_replace (C * / eps * eps) with C in HL_lt by (field; lra).
    apply Qmult_lt_compat_r with (z := / inject_Z (Z.of_nat (S L))) in HL_lt.
    - setoid_replace (inject_Z (Z.of_nat (S L)) * eps * / inject_Z (Z.of_nat (S L)))
        with eps in HL_lt by (field; lra).
      nra.
    - apply Qinv_lt_0_compat, HSL_pos. }
  pose proof (exp_term_nonneg_0ax R (exp_tail_K R) HR).
  unfold C in Hprod_lt.
  nra.
Qed.

Theorem exp_dominated_series_Cauchy_0ax : forall (a : nat -> Q) (R : Q),
  0 <= R ->
  (forall k : nat, Qabs (a k) <= exp_term R k) ->
  ProcessCore.is_Cauchy (partial_sum a).
Proof.
  intros a R HR Hdom eps Heps.
  destruct (exp_dominated_tail_small R HR eps Heps) as [M0 HM0].
  exists M0. intros m n Hm Hn.
  destruct (Nat.le_gt_cases m n) as [Hmn | Hnm].
  - rewrite Qabs_Qminus.
    eapply Qle_lt_trans.
    + apply CauchyProduct.partial_sum_block_abs, Hmn.
    + eapply Qle_lt_trans; [ | exact (HM0 m n Hm Hmn) ].
      destruct (Nat.eq_dec m n) as [-> | Hne]; [ lra | ].
      assert (Hlt : (S m <= n)%nat) by lia.
      rewrite (CauchyProduct.partial_sum_split (fun k => Qabs (a k)) m n Hlt).
      rewrite (CauchyProduct.partial_sum_split (exp_term R) m n Hlt).
      assert (Hle_tail :
        partial_sum (fun j => Qabs (a (S (m + j)))) (n - S m)
        <= partial_sum (fun j => exp_term R (S (m + j))) (n - S m)).
      { apply CauchyProduct.partial_sum_le_ext. intros j _. apply Hdom. }
      lra.
  - assert (Hnm' : (n <= m)%nat) by lia.
    eapply Qle_lt_trans.
    + apply CauchyProduct.partial_sum_block_abs, Hnm'.
    + eapply Qle_lt_trans; [ | exact (HM0 n m Hn Hnm') ].
      assert (Hlt : (S n <= m)%nat) by lia.
      rewrite (CauchyProduct.partial_sum_split (fun k => Qabs (a k)) n m Hlt).
      rewrite (CauchyProduct.partial_sum_split (exp_term R) n m Hlt).
      assert (Hle_tail :
        partial_sum (fun j => Qabs (a (S (n + j)))) (m - S n)
        <= partial_sum (fun j => exp_term R (S (n + j))) (m - S n)).
      { apply CauchyProduct.partial_sum_le_ext. intros j _. apply Hdom. }
      lra.
Qed.

(** ★ 0-Axiom Cauchy convergence of exp_series s (lifting classic from PowerSeries.v!): *)
Theorem exp_series_is_Cauchy_0ax : forall s : Q,
  ProcessCore.is_Cauchy (exp_series s).
Proof.
  intro s. unfold exp_series.
  apply (exp_dominated_series_Cauchy_0ax (exp_term s) (Qabs s) (Qabs_nonneg s)).
  intro k. rewrite exp_term_abs_0ax. lra.
Qed.

(** ★ 0-Axiom Mertens Product Theorem for exp_term-dominated series: *)
Theorem mertens_exp_dom_0ax : forall (a b : nat -> Q) (Ra Rb : Q),
  0 <= Ra -> 0 <= Rb ->
  (forall k, Qabs (a k) <= exp_term Ra k) ->
  (forall k, Qabs (b k) <= exp_term Rb k) ->
  forall eps : Q, 0 < eps ->
    exists N0 : nat, forall n : nat, (N0 <= n)%nat ->
      Qabs (partial_sum a n * partial_sum b n - partial_sum (conv a b) n) < eps.
Proof.
  intros a b Ra Rb HRa HRb Ha Hb eps Heps.
  set (Ma := exp_abs_ub Ra).
  set (Mb := exp_abs_ub Rb).
  pose proof (exp_abs_ub_pos Ra HRa) as HMa_pos. fold Ma in HMa_pos.
  pose proof (exp_abs_ub_pos Rb HRb) as HMb_pos. fold Mb in HMb_pos.
  assert (Habs_a_ub : forall N, partial_sum (fun k => Qabs (a k)) N <= Ma).
  { intro N. eapply Qle_trans.
    - apply CauchyProduct.partial_sum_le_ext. intros i _. apply Ha.
    - apply (exp_nonneg_partial_ub Ra N HRa). }
  assert (Habs_b_ub : forall N, partial_sum (fun k => Qabs (b k)) N <= Mb).
  { intro N. eapply Qle_trans.
    - apply CauchyProduct.partial_sum_le_ext. intros i _. apply Hb.
    - apply (exp_nonneg_partial_ub Rb N HRb). }
  assert (Heps_a : 0 < eps / (3 * Mb)) by (unfold Qdiv; apply Qmult_lt_0_compat; [ lra | apply Qinv_lt_0_compat; lra ]).
  assert (Heps_b : 0 < eps / (3 * Ma)) by (unfold Qdiv; apply Qmult_lt_0_compat; [ lra | apply Qinv_lt_0_compat; lra ]).
  destruct (exp_dominated_tail_small Ra HRa (eps / (3 * Mb)) Heps_a) as [Ka HKa].
  destruct (exp_dominated_tail_small Rb HRb (eps / (3 * Ma)) Heps_b) as [Kb HKb].
  exists (S Ka + Kb)%nat.
  intros n Hn.
  pose proof (CauchyProduct.mertens_error_bound a b Ka n Mb ltac:(lia) Habs_b_ub) as Hmert.
  assert (Hdom_diff_a :
    partial_sum (fun k => Qabs (a k)) n - partial_sum (fun k => Qabs (a k)) Ka
    <= partial_sum (exp_term Ra) n - partial_sum (exp_term Ra) Ka).
  { assert (Hlt : (S Ka <= n)%nat) by lia.
    rewrite (CauchyProduct.partial_sum_split (fun k => Qabs (a k)) Ka n Hlt).
    rewrite (CauchyProduct.partial_sum_split (exp_term Ra) Ka n Hlt).
    assert (partial_sum (fun j => Qabs (a (S (Ka + j)))) (n - S Ka)
            <= partial_sum (fun j => exp_term Ra (S (Ka + j))) (n - S Ka))
      by (apply CauchyProduct.partial_sum_le_ext; intros; apply Ha).
    lra. }
  assert (Hdom_diff_b :
    partial_sum (fun k => Qabs (b k)) n - partial_sum (fun k => Qabs (b k)) (n - Ka)%nat
    <= partial_sum (exp_term Rb) n - partial_sum (exp_term Rb) (n - Ka)%nat).
  { destruct (Nat.eq_dec Ka 0%nat) as [-> | HKa_nz].
    - replace (n - 0)%nat with n by lia. lra.
    - assert (Hlt : (S (n - Ka) <= n)%nat) by lia.
      rewrite (CauchyProduct.partial_sum_split (fun k => Qabs (b k)) (n - Ka)%nat n Hlt).
      rewrite (CauchyProduct.partial_sum_split (exp_term Rb) (n - Ka)%nat n Hlt).
      assert (partial_sum (fun j => Qabs (b (S (n - Ka + j)))) (n - S (n - Ka))
              <= partial_sum (fun j => exp_term Rb (S (n - Ka + j))) (n - S (n - Ka)))
        by (apply CauchyProduct.partial_sum_le_ext; intros; apply Hb).
      lra. }
  pose proof (HKa Ka n (Nat.le_refl _) ltac:(lia)) as HTa.
  pose proof (HKb (n - Ka)%nat n ltac:(lia) ltac:(lia)) as HTb.
  pose proof (Habs_a_ub Ka) as HaKa.
  assert (0 <= partial_sum (fun k => Qabs (a k)) Ka)
    by (apply CauchyProduct.partial_sum_nonneg; intro; apply Qabs_nonneg).
  assert (0 <= partial_sum (fun k => Qabs (b k)) n - partial_sum (fun k => Qabs (b k)) (n - Ka)%nat)
    by (pose proof (CauchyProduct.partial_sum_le_upper (fun k => Qabs (b k)) (n - Ka)%nat n
                      (fun _ => Qabs_nonneg _) ltac:(lia)); lra).
  assert (Hthird_a : Mb * (eps / (3 * Mb)) == (1#3) * eps) by (field; lra).
  assert (Hthird_b : Ma * (eps / (3 * Ma)) == (1#3) * eps) by (field; lra).
  assert (Hda_le : partial_sum (fun k => Qabs (a k)) n - partial_sum (fun k => Qabs (a k)) Ka <= eps / (3 * Mb))
    by lra.
  assert (Hdb_le : partial_sum (fun k => Qabs (b k)) n - partial_sum (fun k => Qabs (b k)) (n - Ka)%nat <= eps / (3 * Ma))
    by lra.
  assert (Ht2 : Mb * (partial_sum (fun k => Qabs (a k)) n - partial_sum (fun k => Qabs (a k)) Ka) <= (1#3) * eps).
  { rewrite <- Hthird_a. apply Qmult_le_compat_l; [ exact Hda_le | lra ]. }
  assert (Ht1 : partial_sum (fun k => Qabs (a k)) Ka *
                (partial_sum (fun k => Qabs (b k)) n - partial_sum (fun k => Qabs (b k)) (n - Ka)%nat) <= (1#3) * eps).
  { rewrite <- Hthird_b.
    apply Qle_trans with (Ma * (partial_sum (fun k => Qabs (b k)) n - partial_sum (fun k => Qabs (b k)) (n - Ka)%nat)).
    - apply Qmult_le_compat_r; lra.
    - apply Qmult_le_compat_l; [ exact Hdb_le | lra ]. }
  lra.
Qed.

(* ===================================================================== *)
(*  Part II: Gaussian Rational Exponential cexp & 0-Axiom Group Law       *)
(* ===================================================================== *)

Definition Q2 : Type := (Q * Q)%type.
Definition q2_eq (z w : Q2) : Prop := fst z == fst w /\ snd z == snd w.
Definition q2_zero : Q2 := (0, 0).
Definition q2_one : Q2 := (1, 0).
Definition q2_add (z w : Q2) : Q2 := (fst z + fst w, snd z + snd w).
Definition q2_sub (z w : Q2) : Q2 := (fst z - fst w, snd z - snd w).
Definition q2_conj (z : Q2) : Q2 := (fst z, - snd z).
Definition q2_scale (c : Q) (z : Q2) : Q2 := (c * fst z, c * snd z).
Definition q2_mul (z w : Q2) : Q2 :=
  (fst z * fst w - snd z * snd w, fst z * snd w + snd z * fst w).

Fixpoint q2_pow (z : Q2) (n : nat) : Q2 :=
  match n with
  | O => q2_one
  | S k => q2_mul z (q2_pow z k)
  end.

Definition q2_l1 (z : Q2) : Q := Qabs (fst z) + Qabs (snd z).
Definition q2_norm2 (z : Q2) : Q := fst z * fst z + snd z * snd z.

Lemma q2_l1_nonneg : forall z : Q2, 0 <= q2_l1 z.
Proof. intro z; unfold q2_l1; pose proof (Qabs_nonneg (fst z)); pose proof (Qabs_nonneg (snd z)); lra. Qed.

Lemma q2_l1_triangle : forall z w : Q2,
  q2_l1 (q2_add z w) <= q2_l1 z + q2_l1 w.
Proof.
  intros [a b] [c d]; unfold q2_l1, q2_add; cbn [fst snd].
  pose proof (Qabs_triangle a c); pose proof (Qabs_triangle b d); lra.
Qed.

Lemma q2_l1_submul : forall z w : Q2,
  q2_l1 (q2_mul z w) <= q2_l1 z * q2_l1 w.
Proof.
  intros [a b] [c d]; unfold q2_l1, q2_mul; cbn [fst snd].
  pose proof (Qabs_triangle (a * c) (- (b * d))) as H1.
  setoid_replace (a * c + - (b * d)) with (a * c - b * d) in H1 by ring.
  rewrite Qabs_opp, !Qabs_Qmult in H1.
  pose proof (Qabs_triangle (a * d) (b * c)) as H2.
  rewrite !Qabs_Qmult in H2.
  nra.
Qed.

Lemma q2_l1_pow : forall (z : Q2) (n : nat),
  q2_l1 (q2_pow z n) <= Qpow (q2_l1 z) n.
Proof.
  intros z n. induction n as [| k IH]; cbn [q2_pow Qpow].
  - unfold q2_l1, q2_one; cbn [fst snd].
    change (Qabs 1) with 1; change (Qabs 0) with 0; lra.
  - eapply Qle_trans; [ apply q2_l1_submul | ].
    pose proof (q2_l1_nonneg z). nra.
Qed.

Lemma q2_norm2_nonneg : forall z : Q2, 0 <= q2_norm2 z.
Proof. intros [a b]; unfold q2_norm2; cbn [fst snd]; nra. Qed.

Lemma q2_norm2_mul : forall z w : Q2,
  q2_norm2 (q2_mul z w) == q2_norm2 z * q2_norm2 w.
Proof. intros [a b] [c d]; unfold q2_norm2, q2_mul; cbn [fst snd]; ring. Qed.

Lemma q2_norm2_pow : forall (z : Q2) (n : nat),
  q2_norm2 (q2_pow z n) == Qpow (q2_norm2 z) n.
Proof.
  intros z n; induction n as [| k IH]; cbn [q2_pow Qpow].
  - unfold q2_norm2, q2_one; cbn; ring.
  - rewrite q2_norm2_mul, IH; ring.
Qed.

Lemma q2_norm2_le_l1_sq : forall z : Q2,
  q2_norm2 z <= q2_l1 z * q2_l1 z.
Proof.
  intros [a b]; unfold q2_norm2, q2_l1; cbn [fst snd].
  assert (Ha : a * a == Qabs a * Qabs a) by (rewrite <- Qabs_Qmult, (Qabs_pos (a * a)) by nra; reflexivity).
  assert (Hb : b * b == Qabs b * Qabs b) by (rewrite <- Qabs_Qmult, (Qabs_pos (b * b)) by nra; reflexivity).
  pose proof (Qabs_nonneg a); pose proof (Qabs_nonneg b); nra.
Qed.

Lemma q2_pow_wd : forall (z w : Q2) (n : nat),
  q2_eq z w -> q2_eq (q2_pow z n) (q2_pow w n).
Proof.
  intros [a b] [c d] n [E1 E2]; cbn [fst snd] in E1, E2.
  induction n as [| k [I1 I2]]; unfold q2_eq; cbn [q2_pow q2_one];
    [ cbn [fst snd]; split; reflexivity
    | unfold q2_mul; cbn [fst snd]; split; nra ].
Qed.

Lemma q2_pow_snd0 : forall (z : Q2) (n : nat),
  snd z == 0 ->
  fst (q2_pow z n) == Qpow (fst z) n /\ snd (q2_pow z n) == 0.
Proof.
  intros [a b] n Hb; cbn [fst snd] in *.
  induction n as [| k [I1 I2]]; cbn [q2_pow Qpow q2_one].
  - cbn [fst snd]; split; reflexivity.
  - unfold q2_mul; cbn [fst snd]; split; nra.
Qed.

(** Complex / Gaussian-rational exponential term z^k / k!: *)
Definition cexp_term (z : Q2) (k : nat) : Q2 :=
  q2_scale (/ Qfact k) (q2_pow z k).

Definition cexp_re (z : Q2) : RealProcess :=
  partial_sum (fun k => fst (cexp_term z k)).

Definition cexp_im (z : Q2) : RealProcess :=
  partial_sum (fun k => snd (cexp_term z k)).

Definition cexp_sum (z : Q2) (N : nat) : Q2 :=
  (cexp_re z N, cexp_im z N).

(** Canonical Taylor cos and sin processes over Q: *)
Definition cos_series (t : Q) : RealProcess := cexp_re (0, t).
Definition sin_series (t : Q) : RealProcess := cexp_im (0, t).

Lemma cexp_term_l1_bound : forall (z : Q2) (k : nat),
  q2_l1 (cexp_term z k) <= exp_term (q2_l1 z) k.
Proof.
  intros z k. unfold cexp_term, q2_scale, q2_l1, exp_term; cbn [fst snd].
  rewrite !Qabs_Qmult.
  pose proof (Qinv_lt_0_compat (Qfact k) (Qfact_pos k)) as Hinv.
  rewrite (Qabs_pos (/ Qfact k)) by lra.
  pose proof (q2_l1_pow z k) as Hpow. unfold q2_l1 in Hpow.
  nra.
Qed.

Lemma cexp_re_im_dom : forall (z : Q2) (k : nat),
  Qabs (fst (cexp_term z k)) <= exp_term (q2_l1 z) k /\
  Qabs (snd (cexp_term z k)) <= exp_term (q2_l1 z) k.
Proof.
  intros z k.
  pose proof (cexp_term_l1_bound z k) as Hl1.
  unfold q2_l1 at 1 in Hl1.
  pose proof (Qabs_nonneg (fst (cexp_term z k))).
  pose proof (Qabs_nonneg (snd (cexp_term z k))).
  split; lra.
Qed.

Theorem cos_series_is_Cauchy_0ax : forall t : Q, ProcessCore.is_Cauchy (cos_series t).
Proof.
  intro t; unfold cos_series, cexp_re.
  apply (exp_dominated_series_Cauchy_0ax _ (q2_l1 (0, t)) (q2_l1_nonneg _)).
  intro k; exact (proj1 (cexp_re_im_dom (0, t) k)).
Qed.

Theorem sin_series_is_Cauchy_0ax : forall t : Q, ProcessCore.is_Cauchy (sin_series t).
Proof.
  intro t; unfold sin_series, cexp_im.
  apply (exp_dominated_series_Cauchy_0ax _ (q2_l1 (0, t)) (q2_l1_nonneg _)).
  intro k; exact (proj2 (cexp_re_im_dom (0, t) k)).
Qed.

Lemma cexp_real_axis : forall (s : Q) (N : nat),
  cexp_re (s, 0) N == exp_series s N /\ cexp_im (s, 0) N == 0.
Proof.
  intros s N.
  assert (Hpow : forall k, fst (q2_pow (s, 0) k) == Qpow s k /\ snd (q2_pow (s, 0) k) == 0).
  { induction k as [| k [IH1 IH2]]; cbn [q2_pow Qpow q2_one q2_mul fst snd].
    - split; reflexivity.
    - rewrite IH1, IH2; split; ring. }
  unfold cexp_re, cexp_im, exp_series.
  split.
  - apply partial_sum_Qeq. intros k _.
    unfold cexp_term, q2_scale, exp_term; cbn [fst].
    destruct (Hpow k) as [Hk1 _]. rewrite Hk1. ring.
  - transitivity (partial_sum (fun _ => 0) N).
    + apply partial_sum_Qeq. intros k _.
      unfold cexp_term, q2_scale; cbn [snd].
      destruct (Hpow k) as [_ Hk2]. rewrite Hk2. ring.
    + induction N as [| n IH]; cbn [partial_sum]; [ reflexivity | lra ].
Qed.

Lemma cexp_term_ratio : forall (z : Q2) (n : nat),
  q2_eq (q2_scale (inject_Z (Z.of_nat (S n))) (cexp_term z (S n)))
        (q2_mul z (cexp_term z n)).
Proof.
  intros [a b] n.
  unfold q2_eq, cexp_term, q2_scale, q2_mul; cbn [q2_pow q2_mul fst snd Qfact].
  pose proof (Qfact_nonzero n) as Hfn.
  pose proof (inject_Z_nat_pos (S n) ltac:(lia)) as Hsn.
  split; field; split; lra.
Qed.

Definition q2_conv_re (z w : Q2) (n : nat) : Q :=
  conv (fun i => fst (cexp_term z i)) (fun j => fst (cexp_term w j)) n -
  conv (fun i => snd (cexp_term z i)) (fun j => snd (cexp_term w j)) n.

Definition q2_conv_im (z w : Q2) (n : nat) : Q :=
  conv (fun i => fst (cexp_term z i)) (fun j => snd (cexp_term w j)) n +
  conv (fun i => snd (cexp_term z i)) (fun j => fst (cexp_term w j)) n.

Lemma q2_conv_eq_sum_mul : forall (z w : Q2) (n : nat),
  q2_conv_re z w n == partial_sum (fun i => fst (q2_mul (cexp_term z i) (cexp_term w (n - i)%nat))) n /\
  q2_conv_im z w n == partial_sum (fun i => snd (q2_mul (cexp_term z i) (cexp_term w (n - i)%nat))) n.
Proof.
  intros z w n. unfold q2_conv_re, q2_conv_im, conv.
  split.
  - rewrite <- CauchyProduct.partial_sum_minus.
    apply partial_sum_Qeq. intros i _; unfold q2_mul; cbn [fst snd]; ring.
  - rewrite <- CauchyProduct.partial_sum_plus.
    apply partial_sum_Qeq. intros i _; unfold q2_mul; cbn [fst snd]; ring.
Qed.

Lemma local_partial_sum_head : forall (f : nat -> Q) (n : nat),
  partial_sum f (S n) == f 0%nat + partial_sum (fun i => f (S i)) n.
Proof.
  intros f n. induction n as [| n IH].
  - cbn [partial_sum]; ring.
  - change (partial_sum f (S (S n))) with (partial_sum f (S n) + f (S (S n))).
    rewrite IH.
    change (partial_sum (fun i => f (S i)) (S n))
      with (partial_sum (fun i => f (S i)) n + f (S (S n))).
    ring.
Qed.

(** Vandermonde convolution identity on Q2: q2_conv (cexp_term z) (cexp_term w) == cexp_term (z + w)! *)
Lemma cexp_conv_id : forall (z w : Q2) (n : nat),
  q2_conv_re z w n == fst (cexp_term (q2_add z w) n) /\
  q2_conv_im z w n == snd (cexp_term (q2_add z w) n).
Proof.
  intros z w n.
  induction n as [| n [IHre IHim]].
  - unfold q2_conv_re, q2_conv_im, conv, cexp_term; cbn [Nat.sub partial_sum q2_pow q2_one q2_scale Qfact fst snd].
    split; field.
  - (* Recurrence: (S n) * conv_{S n} == (z + w) * conv_n *)
    set (SnQ := inject_Z (Z.of_nat (S n))).
    pose proof (inject_Z_nat_pos (S n) ltac:(lia)) as HSnQ.
    destruct (q2_conv_eq_sum_mul z w (S n)) as [Hre_Sn Him_Sn].
    destruct (q2_conv_eq_sum_mul z w n) as [Hre_n Him_n].
    assert (Hrec_re :
      SnQ * q2_conv_re z w (S n) ==
      fst (q2_mul (q2_add z w) (q2_conv_re z w n, q2_conv_im z w n))).
    { unfold q2_mul at 1; cbn [fst snd].
      rewrite Hre_Sn, Hre_n, Him_n.
      rewrite <- partial_sum_scale.
      transitivity (
        partial_sum (fun i => inject_Z (Z.of_nat i) *
          fst (q2_mul (cexp_term z i) (cexp_term w (S n - i)%nat))) (S n) +
        partial_sum (fun i => inject_Z (Z.of_nat (S n - i)) *
          fst (q2_mul (cexp_term z i) (cexp_term w (S n - i)%nat))) (S n)).
      - rewrite <- CauchyProduct.partial_sum_plus.
        apply partial_sum_Qeq. intros i Hi. unfold SnQ.
        replace (Z.of_nat (S n)) with (Z.of_nat i + Z.of_nat (S n - i))%Z by lia.
        rewrite inject_Z_plus. ring.
      - rewrite local_partial_sum_head.
        rewrite CauchyProduct.partial_sum_S.
        replace (S n - S n)%nat with 0%nat by lia.
        change (inject_Z (Z.of_nat 0)) with 0.
        setoid_replace (0 * fst (q2_mul (cexp_term z 0) (cexp_term w (S n - 0))) +
          partial_sum (fun i => inject_Z (Z.of_nat (S i)) *
            fst (q2_mul (cexp_term z (S i)) (cexp_term w (S n - S i)))) n +
          (partial_sum (fun i => inject_Z (Z.of_nat (S n - i)) *
            fst (q2_mul (cexp_term z i) (cexp_term w (S n - i)))) n +
           0 * fst (q2_mul (cexp_term z (S n)) (cexp_term w 0))))
          with (partial_sum (fun i =>
            inject_Z (Z.of_nat (S i)) * fst (q2_mul (cexp_term z (S i)) (cexp_term w (S n - S i))) +
            inject_Z (Z.of_nat (S n - i)) * fst (q2_mul (cexp_term z i) (cexp_term w (S n - i)))) n)
          by (rewrite CauchyProduct.partial_sum_plus; ring).
        setoid_replace (fst (q2_add z w) *
          partial_sum (fun i => fst (q2_mul (cexp_term z i) (cexp_term w (n - i)))) n -
          snd (q2_add z w) *
          partial_sum (fun i => snd (q2_mul (cexp_term z i) (cexp_term w (n - i)))) n)
          with (partial_sum (fun i =>
            fst (q2_add z w) * fst (q2_mul (cexp_term z i) (cexp_term w (n - i))) -
            snd (q2_add z w) * snd (q2_mul (cexp_term z i) (cexp_term w (n - i)))) n)
          by (rewrite CauchyProduct.partial_sum_minus, !partial_sum_scale; ring).
        apply partial_sum_Qeq. intros i Hi.
        replace (S n - S i)%nat with (n - i)%nat by lia.
        replace (S n - i)%nat with (S (n - i)) by lia.
        destruct (cexp_term_ratio z i) as [Hzi_re Hzi_im].
        destruct (cexp_term_ratio w (n - i)%nat) as [Hwi_re Hwi_im].
        unfold q2_scale, q2_mul, q2_add in *; cbn [fst snd] in *.
        transitivity (
          (inject_Z (Z.of_nat (S i)) * fst (cexp_term z (S i))) * fst (cexp_term w (n - i)) -
          (inject_Z (Z.of_nat (S i)) * snd (cexp_term z (S i))) * snd (cexp_term w (n - i)) +
          (fst (cexp_term z i) * (inject_Z (Z.of_nat (S (n - i))) * fst (cexp_term w (S (n - i)))) -
           snd (cexp_term z i) * (inject_Z (Z.of_nat (S (n - i))) * snd (cexp_term w (S (n - i)))))).
        + ring.
        + rewrite Hzi_re, Hzi_im, Hwi_re, Hwi_im. ring. }
    assert (Hrec_im :
      SnQ * q2_conv_im z w (S n) ==
      snd (q2_mul (q2_add z w) (q2_conv_re z w n, q2_conv_im z w n))).
    { unfold q2_mul at 1; cbn [fst snd].
      rewrite Him_Sn, Hre_n, Him_n.
      rewrite <- partial_sum_scale.
      transitivity (
        partial_sum (fun i => inject_Z (Z.of_nat i) *
          snd (q2_mul (cexp_term z i) (cexp_term w (S n - i)%nat))) (S n) +
        partial_sum (fun i => inject_Z (Z.of_nat (S n - i)) *
          snd (q2_mul (cexp_term z i) (cexp_term w (S n - i)%nat))) (S n)).
      - rewrite <- CauchyProduct.partial_sum_plus.
        apply partial_sum_Qeq. intros i Hi. unfold SnQ.
        replace (Z.of_nat (S n)) with (Z.of_nat i + Z.of_nat (S n - i))%Z by lia.
        rewrite inject_Z_plus. ring.
      - rewrite local_partial_sum_head.
        rewrite CauchyProduct.partial_sum_S.
        replace (S n - S n)%nat with 0%nat by lia.
        change (inject_Z (Z.of_nat 0)) with 0.
        setoid_replace (0 * snd (q2_mul (cexp_term z 0) (cexp_term w (S n - 0))) +
          partial_sum (fun i => inject_Z (Z.of_nat (S i)) *
            snd (q2_mul (cexp_term z (S i)) (cexp_term w (S n - S i)))) n +
          (partial_sum (fun i => inject_Z (Z.of_nat (S n - i)) *
            snd (q2_mul (cexp_term z i) (cexp_term w (S n - i)))) n +
           0 * snd (q2_mul (cexp_term z (S n)) (cexp_term w 0))))
          with (partial_sum (fun i =>
            inject_Z (Z.of_nat (S i)) * snd (q2_mul (cexp_term z (S i)) (cexp_term w (S n - S i))) +
            inject_Z (Z.of_nat (S n - i)) * snd (q2_mul (cexp_term z i) (cexp_term w (S n - i)))) n)
          by (rewrite CauchyProduct.partial_sum_plus; ring).
        setoid_replace (fst (q2_add z w) *
          partial_sum (fun i => snd (q2_mul (cexp_term z i) (cexp_term w (n - i)))) n +
          snd (q2_add z w) *
          partial_sum (fun i => fst (q2_mul (cexp_term z i) (cexp_term w (n - i)))) n)
          with (partial_sum (fun i =>
            fst (q2_add z w) * snd (q2_mul (cexp_term z i) (cexp_term w (n - i))) +
            snd (q2_add z w) * fst (q2_mul (cexp_term z i) (cexp_term w (n - i)))) n)
          by (rewrite CauchyProduct.partial_sum_plus, !partial_sum_scale; ring).
        apply partial_sum_Qeq. intros i Hi.
        replace (S n - S i)%nat with (n - i)%nat by lia.
        replace (S n - i)%nat with (S (n - i)) by lia.
        destruct (cexp_term_ratio z i) as [Hzi_re Hzi_im].
        destruct (cexp_term_ratio w (n - i)%nat) as [Hwi_re Hwi_im].
        unfold q2_scale, q2_mul, q2_add in *; cbn [fst snd] in *.
        transitivity (
          (inject_Z (Z.of_nat (S i)) * fst (cexp_term z (S i))) * snd (cexp_term w (n - i)) +
          (inject_Z (Z.of_nat (S i)) * snd (cexp_term z (S i))) * fst (cexp_term w (n - i)) +
          (fst (cexp_term z i) * (inject_Z (Z.of_nat (S (n - i))) * snd (cexp_term w (S (n - i)))) +
           snd (cexp_term z i) * (inject_Z (Z.of_nat (S (n - i))) * fst (cexp_term w (S (n - i)))))).
        + ring.
        + rewrite Hzi_re, Hzi_im, Hwi_re, Hwi_im. ring. }
    destruct (cexp_term_ratio (q2_add z w) n) as [Hzw_re Hzw_im].
    unfold q2_scale, q2_mul in Hzw_re, Hzw_im, Hrec_re, Hrec_im; cbn [fst snd] in *.
    fold SnQ in Hzw_re, Hzw_im, HSnQ.
    rewrite IHre, IHim in Hrec_re, Hrec_im.
    rewrite <- Hzw_re in Hrec_re; rewrite <- Hzw_im in Hrec_im.
    clearbody SnQ; split; nra.
Qed.

(** ★★ 0-AXIOM GAUSSIAN-RATIONAL EXPONENTIAL ADDITION THEOREM:
    cexp_sum (z + w) N converges to q2_mul (cexp_sum z N) (cexp_sum w N)! *)
Theorem cexp_add_0ax : forall (z w : Q2) (eps : Q),
  0 < eps ->
  exists N0 : nat, forall n : nat, (N0 <= n)%nat ->
    q2_l1 (q2_sub (cexp_sum (q2_add z w) n) (q2_mul (cexp_sum z n) (cexp_sum w n))) < eps.
Proof.
  intros z w eps Heps.
  assert (He4 : 0 < (1#4) * eps) by lra.
  destruct (mertens_exp_dom_0ax
    (fun i => fst (cexp_term z i)) (fun j => fst (cexp_term w j))
    (q2_l1 z) (q2_l1 w) (q2_l1_nonneg z) (q2_l1_nonneg w)
    (fun k => proj1 (cexp_re_im_dom z k)) (fun k => proj1 (cexp_re_im_dom w k))
    ((1#4) * eps) He4) as [N1 HN1].
  destruct (mertens_exp_dom_0ax
    (fun i => snd (cexp_term z i)) (fun j => snd (cexp_term w j))
    (q2_l1 z) (q2_l1 w) (q2_l1_nonneg z) (q2_l1_nonneg w)
    (fun k => proj2 (cexp_re_im_dom z k)) (fun k => proj2 (cexp_re_im_dom w k))
    ((1#4) * eps) He4) as [N2 HN2].
  destruct (mertens_exp_dom_0ax
    (fun i => fst (cexp_term z i)) (fun j => snd (cexp_term w j))
    (q2_l1 z) (q2_l1 w) (q2_l1_nonneg z) (q2_l1_nonneg w)
    (fun k => proj1 (cexp_re_im_dom z k)) (fun k => proj2 (cexp_re_im_dom w k))
    ((1#4) * eps) He4) as [N3 HN3].
  destruct (mertens_exp_dom_0ax
    (fun i => snd (cexp_term z i)) (fun j => fst (cexp_term w j))
    (q2_l1 z) (q2_l1 w) (q2_l1_nonneg z) (q2_l1_nonneg w)
    (fun k => proj2 (cexp_re_im_dom z k)) (fun k => proj1 (cexp_re_im_dom w k))
    ((1#4) * eps) He4) as [N4 HN4].
  exists (Nat.max (Nat.max N1 N2) (Nat.max N3 N4)).
  intros n Hn.
  pose proof (HN1 n ltac:(lia)) as E1.
  pose proof (HN2 n ltac:(lia)) as E2.
  pose proof (HN3 n ltac:(lia)) as E3.
  pose proof (HN4 n ltac:(lia)) as E4.
  assert (Hid_re : partial_sum (fun k => fst (cexp_term (q2_add z w) k)) n ==
                   partial_sum (conv (fun i => fst (cexp_term z i)) (fun j => fst (cexp_term w j))) n -
                   partial_sum (conv (fun i => snd (cexp_term z i)) (fun j => snd (cexp_term w j))) n).
  { rewrite <- CauchyProduct.partial_sum_minus.
    apply partial_sum_Qeq. intros k _.
    symmetry; exact (proj1 (cexp_conv_id z w k)). }
  assert (Hid_im : partial_sum (fun k => snd (cexp_term (q2_add z w) k)) n ==
                   partial_sum (conv (fun i => fst (cexp_term z i)) (fun j => snd (cexp_term w j))) n +
                   partial_sum (conv (fun i => snd (cexp_term z i)) (fun j => fst (cexp_term w j))) n).
  { rewrite <- CauchyProduct.partial_sum_plus.
    apply partial_sum_Qeq. intros k _.
    symmetry; exact (proj2 (cexp_conv_id z w k)). }
  unfold q2_l1, q2_sub, q2_mul, cexp_sum, cexp_re, cexp_im; cbn [fst snd].
  set (A1 := partial_sum (fun k => fst (cexp_term z k)) n) in *.
  set (A2 := partial_sum (fun k => snd (cexp_term z k)) n) in *.
  set (B1 := partial_sum (fun k => fst (cexp_term w k)) n) in *.
  set (B2 := partial_sum (fun k => snd (cexp_term w k)) n) in *.
  set (C11 := partial_sum (conv (fun i => fst (cexp_term z i)) (fun j => fst (cexp_term w j))) n) in *.
  set (C22 := partial_sum (conv (fun i => snd (cexp_term z i)) (fun j => snd (cexp_term w j))) n) in *.
  set (C12 := partial_sum (conv (fun i => fst (cexp_term z i)) (fun j => snd (cexp_term w j))) n) in *.
  set (C21 := partial_sum (conv (fun i => snd (cexp_term z i)) (fun j => fst (cexp_term w j))) n) in *.
  assert (Hre_tri : Qabs (partial_sum (fun k => fst (cexp_term (q2_add z w) k)) n - (A1 * B1 - A2 * B2))
                    <= Qabs (A1 * B1 - C11) + Qabs (A2 * B2 - C22)).
  { assert (Heq : partial_sum (fun k => fst (cexp_term (q2_add z w) k)) n - (A1 * B1 - A2 * B2) ==
                  (- (A1 * B1 - C11)) + (A2 * B2 - C22)) by (rewrite Hid_re; ring).
    rewrite Heq.
    eapply Qle_trans; [ apply Qabs_triangle | rewrite Qabs_opp; lra ]. }
  assert (Him_tri : Qabs (partial_sum (fun k => snd (cexp_term (q2_add z w) k)) n - (A1 * B2 + A2 * B1))
                    <= Qabs (A1 * B2 - C12) + Qabs (A2 * B1 - C21)).
  { assert (Heq : partial_sum (fun k => snd (cexp_term (q2_add z w) k)) n - (A1 * B2 + A2 * B1) ==
                  (- (A1 * B2 - C12)) + (- (A2 * B1 - C21))) by (rewrite Hid_im; ring).
    rewrite Heq.
    eapply Qle_trans; [ apply Qabs_triangle | rewrite !Qabs_opp; lra ]. }
  lra.
Qed.

(** Pointwise multiplication of processes (0 axioms): *)
Definition process_mul_pt (R1 R2 : RealProcess) : RealProcess :=
  fun n => R1 n * R2 n.

Lemma process_mul_pt_compat_bounded : forall (A1 A2 B1 B2 : RealProcess) (MA MB : Q),
  0 < MA -> 0 < MB ->
  (forall n, Qabs (A1 n) <= MA) ->
  (forall n, Qabs (B2 n) <= MB) ->
  A1 ~~ A2 -> B1 ~~ B2 ->
  process_mul_pt A1 B1 ~~ process_mul_pt A2 B2.
Proof.
  intros A1 A2 B1 B2 MA MB HMA HMB HbA HbB HA HB eps Heps.
  assert (HeB : 0 < eps / (3 * MA))
    by (unfold Qdiv; apply Qmult_lt_0_compat; [ lra | apply Qinv_lt_0_compat; lra ]).
  assert (HeA : 0 < eps / (3 * MB))
    by (unfold Qdiv; apply Qmult_lt_0_compat; [ lra | apply Qinv_lt_0_compat; lra ]).
  destruct (HA (eps / (3 * MB)) HeA) as [N1 HN1].
  destruct (HB (eps / (3 * MA)) HeB) as [N2 HN2].
  exists (Nat.max N1 N2). intros n Hn.
  unfold process_mul_pt.
  pose proof (HN1 n ltac:(lia)) as E1.
  pose proof (HN2 n ltac:(lia)) as E2.
  pose proof (HbA n) as BA.
  pose proof (HbB n) as BB.
  assert (Hid : A1 n * B1 n - A2 n * B2 n == A1 n * (B1 n - B2 n) + (A1 n - A2 n) * B2 n) by ring.
  rewrite Hid.
  eapply Qle_lt_trans; [ apply Qabs_triangle | ].
  rewrite !Qabs_Qmult.
  pose proof (Qabs_nonneg (A1 n)); pose proof (Qabs_nonneg (B2 n)).
  pose proof (Qabs_nonneg (B1 n - B2 n)); pose proof (Qabs_nonneg (A1 n - A2 n)).
  assert (HT1 : Qabs (A1 n) * Qabs (B1 n - B2 n) <= (1#3) * eps).
  { assert (H3A : MA * (eps / (3 * MA)) == (1#3) * eps) by (field; lra).
    rewrite <- H3A.
    apply Qle_trans with (MA * Qabs (B1 n - B2 n));
      [ apply Qmult_le_compat_r; lra | apply Qmult_le_compat_l; lra ]. }
  assert (HT2 : Qabs (A1 n - A2 n) * Qabs (B2 n) <= (1#3) * eps).
  { assert (H3B : MB * (eps / (3 * MB)) == (1#3) * eps) by (field; lra).
    rewrite <- H3B.
    apply Qle_trans with ((eps / (3 * MB)) * Qabs (B2 n));
      [ apply Qmult_le_compat_r; lra | rewrite (Qmult_comm _ (Qabs (B2 n))); apply Qmult_le_compat_r; lra ]. }
  lra.
Qed.

(** ★ Immediate 0-Axiom Corollaries for Real exp_series and Trig Series! *)
Theorem exp_series_add_0ax : forall u v : Q,
  exp_series (u + v) ~~ process_mul_pt (exp_series u) (exp_series v).
Proof.
  intros u v eps Heps.
  destruct (cexp_add_0ax (u, 0) (v, 0) eps Heps) as [N0 HN0].
  exists N0. intros n Hn.
  pose proof (HN0 n Hn) as H.
  unfold q2_l1, q2_sub, q2_mul, q2_add, cexp_sum in H; cbn [fst snd] in H.
  replace (0 + 0) with 0 in H by reflexivity.
  destruct (cexp_real_axis (u + v) n) as [Huv _].
  destruct (cexp_real_axis u n) as [Hu1 Hu2].
  destruct (cexp_real_axis v n) as [Hv1 Hv2].
  unfold process_mul_pt.
  assert (Heq : exp_series (u + v) n - exp_series u n * exp_series v n ==
                cexp_re (u + v, 0) n - (cexp_re (u, 0) n * cexp_re (v, 0) n -
                                        cexp_im (u, 0) n * cexp_im (v, 0) n)).
  { rewrite Huv, Hu1, Hu2, Hv1, Hv2. ring. }
  assert (Habs : Qabs (exp_series (u + v) n - exp_series u n * exp_series v n) ==
                 Qabs (cexp_re (u + v, 0) n - (cexp_re (u, 0) n * cexp_re (v, 0) n -
                                               cexp_im (u, 0) n * cexp_im (v, 0) n)))
    by (apply Qabs_wd, Heq).
  pose proof (Qabs_nonneg (cexp_im (u + v, 0) n - (cexp_re (u, 0) n * cexp_im (v, 0) n +
                                                   cexp_im (u, 0) n * cexp_re (v, 0) n))).
  lra.
Qed.

Theorem cos_sin_pythagorean_0ax : forall t : Q,
  process_add (process_mul_pt (cos_series t) (cos_series t))
              (process_mul_pt (sin_series t) (sin_series t))
  ~~ const_process 1.
Proof.
  intros t eps Heps.
  destruct (cexp_add_0ax (0, t) (0, - t) eps Heps) as [N0 HN0].
  exists N0. intros n Hn.
  pose proof (HN0 n Hn) as H.
  assert (Hconj : forall k,
    fst (cexp_term (0, - t) k) == fst (cexp_term (0, t) k) /\
    snd (cexp_term (0, - t) k) == - snd (cexp_term (0, t) k)).
  { assert (Hpow : forall k,
      fst (q2_pow (0, - t) k) == fst (q2_pow (0, t) k) /\
      snd (q2_pow (0, - t) k) == - snd (q2_pow (0, t) k)).
    { induction k as [| k [IH1 IH2]]; cbn [q2_pow q2_one q2_mul fst snd].
      - split; ring.
      - rewrite IH1, IH2; split; ring. }
    intro k. unfold cexp_term, q2_scale; cbn [fst snd].
    destruct (Hpow k) as [Hk1 Hk2]; rewrite Hk1, Hk2; split; ring. }
  assert (Hre_neg : cexp_re (0, - t) n == cos_series t n).
  { unfold cos_series, cexp_re. apply partial_sum_Qeq. intros k _; apply (proj1 (Hconj k)). }
  assert (Him_neg : cexp_im (0, - t) n == - sin_series t n).
  { unfold sin_series, cexp_im.
    transitivity (partial_sum (fun _ => 0) n - partial_sum (fun k => snd (cexp_term (0, t) k)) n).
    - rewrite <- CauchyProduct.partial_sum_minus.
      apply partial_sum_Qeq. intros k _. rewrite (proj2 (Hconj k)). ring.
    - assert (Hz0 : partial_sum (fun _ : nat => 0) n == 0).
      { clear; induction n as [| m IHm]; cbn [partial_sum]; [ reflexivity | lra ]. }
      rewrite Hz0; ring. }
  assert (Hzero : cexp_re (q2_add (0, t) (0, - t)) n == 1).
  { unfold q2_add; cbn [fst snd].
    assert (Hext : forall k, fst (cexp_term (0 + 0, t + - t) k) == fst (cexp_term (0, 0) k)).
    { assert (Hp : forall k, q2_eq (q2_pow (0 + 0, t + - t) k) (q2_pow (0, 0) k)).
      { induction k as [| k [IH1 IH2]]; unfold q2_eq; cbn [q2_pow q2_one q2_mul fst snd].
        - split; reflexivity.
        - rewrite IH1, IH2; split; ring. }
      intro k; unfold cexp_term, q2_scale; cbn [fst].
      destruct (Hp k) as [Hk _]; rewrite Hk; reflexivity. }
    transitivity (cexp_re (0, 0) n).
    - unfold cexp_re; apply partial_sum_Qeq; intros k _; apply Hext.
    - destruct (cexp_real_axis 0 n) as [H0 _]. rewrite H0.
      unfold exp_series. apply exp_partial_sum_zero. }
  unfold q2_l1, q2_sub, q2_mul, cexp_sum in H; cbn [fst snd] in H.
  unfold process_add, process_mul_pt, const_process, cos_series, sin_series in *.
  assert (Hrew :
    (cexp_re (0, t) n * cexp_re (0, t) n + cexp_im (0, t) n * cexp_im (0, t) n) - 1 ==
    - (cexp_re (q2_add (0, t) (0, - t)) n -
       (cexp_re (0, t) n * cexp_re (0, - t) n - cexp_im (0, t) n * cexp_im (0, - t) n))).
  { rewrite Hzero, Hre_neg, Him_neg. ring. }
  assert (Habs :
    Qabs ((cexp_re (0, t) n * cexp_re (0, t) n + cexp_im (0, t) n * cexp_im (0, t) n) - 1) ==
    Qabs (cexp_re (q2_add (0, t) (0, - t)) n -
          (cexp_re (0, t) n * cexp_re (0, - t) n - cexp_im (0, t) n * cexp_im (0, - t) n)))
    by (rewrite <- Qabs_opp; apply Qabs_wd; lra).
  pose proof (Qabs_nonneg (cexp_im (q2_add (0, t) (0, - t)) n -
                           (cexp_re (0, t) n * cexp_im (0, - t) n +
                            cexp_im (0, t) n * cexp_re (0, - t) n))).
  lra.
Qed.

(* ===================================================================== *)
(*  Part III: Unification of Euler & Taylor Exponentials + SHO Euler     *)
(* ===================================================================== *)

Lemma q2_pow_diff_l1 : forall (A B : Q2) (P : Q) (n : nat),
  1 <= P ->
  q2_l1 A <= P ->
  q2_l1 B <= P ->
  q2_l1 (q2_sub (q2_pow A n) (q2_pow B n))
  <= inject_Z (Z.of_nat n) * q2_l1 (q2_sub A B) * Qpow P n.
Proof.
  intros A B P n HP HA HB.
  induction n as [| k IH]; cbn [q2_pow Qpow].
  - unfold q2_sub, q2_one, q2_l1; cbn [fst snd].
    rewrite (Qabs_wd (1 - 1) 0 ltac:(ring)), (Qabs_wd (0 - 0) 0 ltac:(ring)).
    change (Qabs 0) with 0; change (inject_Z (Z.of_nat 0)) with 0.
    pose proof (q2_l1_nonneg (q2_sub A B)); nra.
  - (* A^(k+1) - B^(k+1) = (A - B)*A^k + B*(A^k - B^k) *)
    assert (Hid : q2_eq (q2_sub (q2_mul A (q2_pow A k)) (q2_mul B (q2_pow B k)))
                        (q2_add (q2_mul (q2_sub A B) (q2_pow A k))
                                (q2_mul B (q2_sub (q2_pow A k) (q2_pow B k))))).
    { unfold q2_eq, q2_sub, q2_add, q2_mul; cbn [fst snd]; split; ring. }
    assert (Hl1_eq : q2_l1 (q2_sub (q2_mul A (q2_pow A k)) (q2_mul B (q2_pow B k))) ==
                     q2_l1 (q2_add (q2_mul (q2_sub A B) (q2_pow A k))
                                   (q2_mul B (q2_sub (q2_pow A k) (q2_pow B k))))).
    { destruct Hid as [H1 H2]; unfold q2_l1.
      rewrite (Qabs_wd _ _ H1), (Qabs_wd _ _ H2); reflexivity. }
    rewrite Hl1_eq.
    eapply Qle_trans; [ apply q2_l1_triangle | ].
    pose proof (q2_l1_submul (q2_sub A B) (q2_pow A k)) as Hmul1.
    pose proof (q2_l1_submul B (q2_sub (q2_pow A k) (q2_pow B k))) as Hmul2.
    pose proof (q2_l1_pow A k) as HpowA.
    assert (HQpowA : Qpow (q2_l1 A) k <= Qpow P k).
    { clear IH Hmul1 Hmul2 HpowA Hid Hl1_eq.
      induction k as [| m IHm]; cbn [Qpow]; [ lra | pose proof (q2_l1_nonneg A); pose proof (Qpow_nonneg (q2_l1 A) m (q2_l1_nonneg A)); nra ]. }
    assert (HSk : inject_Z (Z.of_nat (S k)) == inject_Z (Z.of_nat k) + 1).
    { rewrite Nat2Z.inj_succ; unfold Z.succ; rewrite inject_Z_plus; reflexivity. }
    rewrite HSk.
    pose proof (q2_l1_nonneg (q2_sub A B)) as HD0.
    pose proof (q2_l1_nonneg (q2_sub (q2_pow A k) (q2_pow B k))) as HDk0.
    pose proof (Qpow_nonneg P k ltac:(lra)) as HPk0.
    assert (HAk_le : q2_l1 (q2_pow A k) <= P * Qpow P k).
    { apply Qle_trans with (1 * Qpow P k); [ lra | apply Qmult_le_compat_r; lra ]. }
    assert (HT1 : q2_l1 (q2_sub A B) * q2_l1 (q2_pow A k) <= q2_l1 (q2_sub A B) * (P * Qpow P k))
      by (apply Qmult_le_compat_l; lra).
    assert (HT2 : q2_l1 B * q2_l1 (q2_sub (q2_pow A k) (q2_pow B k)) <=
                  P * (inject_Z (Z.of_nat k) * q2_l1 (q2_sub A B) * Qpow P k)).
    { apply Qle_trans with (P * q2_l1 (q2_sub (q2_pow A k) (q2_pow B k)));
        [ apply Qmult_le_compat_r; lra | apply Qmult_le_compat_l; [ exact IH | lra ] ]. }
    assert (Hring : q2_l1 (q2_sub A B) * (P * Qpow P k) +
                    P * (inject_Z (Z.of_nat k) * q2_l1 (q2_sub A B) * Qpow P k) ==
                    (inject_Z (Z.of_nat k) + 1) * q2_l1 (q2_sub A B) * (P * Qpow P k)) by ring.
    lra.
Qed.

(** N-fold iteration of cexp_add_0ax: (cexp_sum h M)^m -> cexp_sum (m * h) M as M -> infty! *)
Lemma cexp_pow_limit_0ax : forall (h : Q2) (m : nat) (eps : Q),
  0 < eps ->
  exists M0 : nat, forall M : nat, (M0 <= M)%nat ->
    q2_l1 (q2_sub (cexp_sum (q2_scale (inject_Z (Z.of_nat m)) h) M)
                  (q2_pow (cexp_sum h M) m)) < eps.
Proof.
  intros h m.
  induction m as [| m IHm]; intros eps Heps.
  - exists 0%nat. intros M _.
    unfold q2_scale; change (inject_Z (Z.of_nat 0)) with 0.
    assert (Hz : q2_l1 (q2_sub (cexp_sum (0 * fst h, 0 * snd h) M) q2_one) == 0).
    { assert (Hp : forall k, q2_eq (cexp_term (0 * fst h, 0 * snd h) k) (cexp_term (0, 0) k)).
      { assert (Hpw : forall k, q2_eq (q2_pow (0 * fst h, 0 * snd h) k) (q2_pow (0, 0) k)).
        { induction k as [| k [I1 I2]]; unfold q2_eq; cbn [q2_pow q2_one q2_mul fst snd]; [ split; ring | rewrite I1, I2; split; ring ]. }
        intro k; unfold q2_eq, cexp_term, q2_scale; cbn [fst snd].
        destruct (Hpw k) as [P1 P2]; rewrite P1, P2; split; reflexivity. }
      assert (Hre : cexp_re (0 * fst h, 0 * snd h) M == 1).
      { transitivity (cexp_re (0, 0) M).
        - unfold cexp_re; apply partial_sum_Qeq; intros k _; apply (proj1 (Hp k)).
        - destruct (cexp_real_axis 0 M) as [H0 _]; rewrite H0; unfold exp_series.
          apply exp_partial_sum_zero. }
      assert (Him : cexp_im (0 * fst h, 0 * snd h) M == 0).
      { transitivity (cexp_im (0, 0) M).
        - unfold cexp_im; apply partial_sum_Qeq; intros k _; apply (proj2 (Hp k)).
        - exact (proj2 (cexp_real_axis 0 M)). }
      unfold q2_l1, q2_sub, cexp_sum, q2_one; cbn [fst snd].
      rewrite (Qabs_wd (cexp_re (0 * fst h, 0 * snd h) M - 1) 0 ltac:(lra)),
              (Qabs_wd (cexp_im (0 * fst h, 0 * snd h) M - 0) 0 ltac:(lra)).
      change (Qabs 0) with 0; lra. }
    cbn [q2_pow]; lra.
  - set (Bh := 2 * exp_abs_ub (q2_l1 h)).
    assert (HBh_pos : 2 <= Bh).
    { unfold Bh; pose proof (exp_abs_ub_pos (q2_l1 h) (q2_l1_nonneg h)); lra. }
    assert (Hl1_h : forall M, q2_l1 (cexp_sum h M) <= Bh).
    { intro M. unfold q2_l1, cexp_sum, cexp_re, cexp_im; cbn [fst snd].
      pose proof (CauchyProduct.partial_sum_abs_le (fun k => fst (cexp_term h k)) M) as Ha1.
      pose proof (CauchyProduct.partial_sum_abs_le (fun k => snd (cexp_term h k)) M) as Ha2.
      cbv beta in Ha1, Ha2.
      assert (partial_sum (fun k => Qabs (fst (cexp_term h k))) M <= exp_abs_ub (q2_l1 h)).
      { eapply Qle_trans; [ apply CauchyProduct.partial_sum_le_ext; intros i _; apply (proj1 (cexp_re_im_dom h i)) | apply (exp_nonneg_partial_ub _ M (q2_l1_nonneg h)) ]. }
      assert (partial_sum (fun k => Qabs (snd (cexp_term h k))) M <= exp_abs_ub (q2_l1 h)).
      { eapply Qle_trans; [ apply CauchyProduct.partial_sum_le_ext; intros i _; apply (proj2 (cexp_re_im_dom h i)) | apply (exp_nonneg_partial_ub _ M (q2_l1_nonneg h)) ]. }
      unfold Bh; lra. }
    assert (He1 : 0 < (1#2) * eps) by lra.
    assert (He2 : 0 < eps / (3 * Bh))
      by (unfold Qdiv; apply Qmult_lt_0_compat; [ lra | apply Qinv_lt_0_compat; lra ]).
    destruct (cexp_add_0ax h (q2_scale (inject_Z (Z.of_nat m)) h) ((1#2) * eps) He1) as [M1 HM1].
    destruct (IHm (eps / (3 * Bh)) He2) as [M2 HM2].
    exists (Nat.max M1 M2).
    intros M HM.
    pose proof (HM1 M ltac:(lia)) as H1.
    pose proof (HM2 M ltac:(lia)) as H2.
    assert (Hscale_eq : forall k,
      q2_eq (cexp_term (q2_scale (inject_Z (Z.of_nat (S m))) h) k)
            (cexp_term (q2_add h (q2_scale (inject_Z (Z.of_nat m)) h)) k)).
    { assert (Hpw : forall k,
        q2_eq (q2_pow (q2_scale (inject_Z (Z.of_nat (S m))) h) k)
              (q2_pow (q2_add h (q2_scale (inject_Z (Z.of_nat m)) h)) k)).
      { assert (H1eq : q2_eq (q2_scale (inject_Z (Z.of_nat (S m))) h)
                             (q2_add h (q2_scale (inject_Z (Z.of_nat m)) h))).
        { unfold q2_eq, q2_scale, q2_add; cbn [fst snd].
          rewrite Nat2Z.inj_succ; unfold Z.succ; rewrite inject_Z_plus; split; ring. }
        induction k as [| k [I1 I2]]; unfold q2_eq; cbn [q2_pow q2_one q2_mul fst snd].
        - split; reflexivity.
        - destruct H1eq as [E1 E2]; rewrite E1, E2, I1, I2; split; ring. }
      intro k; unfold q2_eq, cexp_term, q2_scale; cbn [fst snd].
      destruct (Hpw k) as [P1 P2]; rewrite P1, P2; split; reflexivity. }
    assert (Hsum_eq : q2_eq (cexp_sum (q2_scale (inject_Z (Z.of_nat (S m))) h) M)
                            (cexp_sum (q2_add h (q2_scale (inject_Z (Z.of_nat m)) h)) M)).
    { unfold q2_eq, cexp_sum, cexp_re, cexp_im; cbn [fst snd]; split;
        apply partial_sum_Qeq; intros k _; [ apply (proj1 (Hscale_eq k)) | apply (proj2 (Hscale_eq k)) ]. }
    cbn [q2_pow].
    (* Triangle: |cexp((m+1)h) - cexp(h)*cexp(h)^m| <= |cexp(h+mh) - cexp(h)*cexp(mh)| + |cexp(h)|*|cexp(mh) - cexp(h)^m| *)
    set (X := cexp_sum (q2_scale (inject_Z (Z.of_nat (S m))) h) M).
    set (X' := cexp_sum (q2_add h (q2_scale (inject_Z (Z.of_nat m)) h)) M).
    set (Uh := cexp_sum h M).
    set (Umh := cexp_sum (q2_scale (inject_Z (Z.of_nat m)) h) M).
    set (Ph := q2_pow Uh m).
    assert (Htri : q2_l1 (q2_sub X (q2_mul Uh Ph))
                   <= q2_l1 (q2_sub X' (q2_mul Uh Umh)) + q2_l1 (q2_mul Uh (q2_sub Umh Ph))).
    { assert (Hd : q2_eq (q2_sub X (q2_mul Uh Ph))
                         (q2_add (q2_sub X' (q2_mul Uh Umh)) (q2_mul Uh (q2_sub Umh Ph)))).
      { destruct Hsum_eq as [S1 S2]; fold X X' in S1, S2.
        unfold q2_eq, q2_sub, q2_add, q2_mul; cbn [fst snd]; rewrite S1, S2; split; ring. }
      destruct Hd as [D1 D2].
      assert (Hl1_eq : q2_l1 (q2_sub X (q2_mul Uh Ph)) ==
              q2_l1 (q2_add (q2_sub X' (q2_mul Uh Umh)) (q2_mul Uh (q2_sub Umh Ph))))
        by (unfold q2_l1; rewrite (Qabs_wd _ _ D1), (Qabs_wd _ _ D2); reflexivity).
      rewrite Hl1_eq; apply q2_l1_triangle. }
    pose proof (q2_l1_submul Uh (q2_sub Umh Ph)) as Hmul.
    pose proof (Hl1_h M) as HUh_ub. fold Uh in HUh_ub.
    pose proof (q2_l1_nonneg (q2_sub Umh Ph)).
    assert (Hprod_ub : q2_l1 Uh * q2_l1 (q2_sub Umh Ph) <= (1#3) * eps).
    { assert (H3B : Bh * (eps / (3 * Bh)) == (1#3) * eps) by (field; lra).
      rewrite <- H3B.
      apply Qle_trans with (Bh * q2_l1 (q2_sub Umh Ph));
        [ apply Qmult_le_compat_r; lra | apply Qmult_le_compat_l; [ fold Uh Umh in H2; fold Ph in H2; lra | lra ] ]. }
    fold X' Uh Umh in H1. lra.
Qed.

(** Single-step quadratic remainder of cexp_sum h M vs Euler step (1 + h): *)
Lemma cexp_minus_euler_one_step : forall (h : Q2) (M : nat),
  (1 <= M)%nat ->
  q2_l1 h <= 1#2 ->
  q2_l1 (q2_sub (cexp_sum h M) (q2_add q2_one h)) <= q2_l1 h * q2_l1 h.
Proof.
  intros h M HM Hh.
  destruct (Nat.eq_dec M 1%nat) as [-> | Hgt1].
  - unfold q2_l1 at 1, cexp_sum, cexp_re, cexp_im, cexp_term, q2_add, q2_sub, q2_one;
      cbn [partial_sum q2_pow q2_one q2_mul q2_scale Qfact fst snd].
    set (a := fst h); set (b := snd h).
    change (inject_Z (Z.of_nat 1)) with 1.
    assert (He1 : / 1 * 1 + / (1 * 1) * (a * 1 - b * 0) - (1 + a) == 0) by field.
    assert (He2 : / 1 * 0 + / (1 * 1) * (a * 0 + b * 1) - (0 + b) == 0) by field.
    rewrite (Qabs_wd _ 0 He1), (Qabs_wd _ 0 He2).
    change (Qabs 0) with 0.
    pose proof (q2_l1_nonneg h); nra.
  - assert (Hlt : (S 1 <= M)%nat) by lia.
    unfold q2_l1 at 1, q2_sub, cexp_sum, cexp_re, cexp_im; cbn [fst snd].
    rewrite (CauchyProduct.partial_sum_split (fun k => fst (cexp_term h k)) 1 M Hlt).
    rewrite (CauchyProduct.partial_sum_split (fun k => snd (cexp_term h k)) 1 M Hlt).
    assert (Hhead_re : partial_sum (fun k => fst (cexp_term h k)) 1 == fst (q2_add q2_one h)).
    { cbn [partial_sum cexp_term q2_pow q2_one q2_mul q2_scale Qfact q2_add fst snd].
      change (inject_Z (Z.of_nat 1)) with 1. field. }
    assert (Hhead_im : partial_sum (fun k => snd (cexp_term h k)) 1 == snd (q2_add q2_one h)).
    { cbn [partial_sum cexp_term q2_pow q2_one q2_mul q2_scale Qfact q2_add fst snd].
      change (inject_Z (Z.of_nat 1)) with 1. field. }
    change (M - S 1)%nat with (M - 2)%nat.
    setoid_replace (partial_sum (fun k => fst (cexp_term h k)) 1 +
                    partial_sum (fun j => fst (cexp_term h (S (1 + j)))) (M - 2) -
                    fst (q2_add q2_one h))
      with (partial_sum (fun j => fst (cexp_term h (2 + j)%nat)) (M - 2))
      by (rewrite Hhead_re; change (fun j => fst (cexp_term h (S (1 + j)))) with (fun j => fst (cexp_term h (2 + j)%nat)); ring).
    setoid_replace (partial_sum (fun k => snd (cexp_term h k)) 1 +
                    partial_sum (fun j => snd (cexp_term h (S (1 + j)))) (M - 2) -
                    snd (q2_add q2_one h))
      with (partial_sum (fun j => snd (cexp_term h (2 + j)%nat)) (M - 2))
      by (rewrite Hhead_im; change (fun j => snd (cexp_term h (S (1 + j)))) with (fun j => snd (cexp_term h (2 + j)%nat)); ring).
    pose proof (CauchyProduct.partial_sum_abs_le (fun j => fst (cexp_term h (2 + j)%nat)) (M - 2)) as T1.
    pose proof (CauchyProduct.partial_sum_abs_le (fun j => snd (cexp_term h (2 + j)%nat)) (M - 2)) as T2.
    cbv beta in T1, T2.
    apply Qle_trans with
      (partial_sum (fun j => q2_l1 (cexp_term h (2 + j)%nat)) (M - 2)).
    + apply Qle_trans with
        (partial_sum (fun i => Qabs (fst (cexp_term h (2 + i)%nat))) (M - 2) +
         partial_sum (fun i => Qabs (snd (cexp_term h (2 + i)%nat))) (M - 2)); [ lra | ].
      rewrite <- CauchyProduct.partial_sum_plus.
      apply CauchyProduct.partial_sum_le_ext. intros j _; unfold q2_l1; lra.
    + apply Qle_trans with
        (partial_sum (fun j => (1#2) * (q2_l1 h * q2_l1 h) * Qpow (1#2) j) (M - 2)).
      * apply CauchyProduct.partial_sum_le_ext. intros j _.
        eapply Qle_trans; [ apply cexp_term_l1_bound | ].
        (* Show exp_term R (2 + j) <= (1/2) * R^2 * (1/2)^j for 0 <= R <= 1/2! *)
        set (R := q2_l1 h) in *.
        pose proof (q2_l1_nonneg h) as HR; fold R in HR.
        clear T1 T2 Hhead_re Hhead_im Hlt Hgt1 HM.
        induction j as [| j IH].
        -- cbn [Nat.add exp_term Qpow Qfact].
           change (inject_Z (Z.of_nat 2)) with 2; change (inject_Z (Z.of_nat 1)) with 1.
           setoid_replace (R * (R * 1) * / (2 * (1 * 1))) with ((1#2) * (R * R) * 1) by field.
           lra.
        -- replace (2 + S j)%nat with (S (2 + j)) by lia.
           pose proof (exp_term_ratio R (2 + j)%nat) as Hrat.
           assert (Hge3 : 2 <= inject_Z (Z.of_nat (S (2 + j)))).
           { change 2 with (inject_Z (Z.of_nat 2)). apply inject_Z_nat_le; lia. }
           pose proof (exp_term_nonneg_0ax R (2 + j)%nat HR).
           pose proof (exp_term_nonneg_0ax R (S (2 + j)) HR).
           cbn [Qpow].
           assert (inject_Z (Z.of_nat (S (2 + j))) * exp_term R (S (2 + j)) <=
                   (1#2) * exp_term R (2 + j)%nat) by nra.
           assert (2 * exp_term R (S (2 + j)) <= (1#2) * exp_term R (2 + j)%nat) by nra.
           set (RR := R * R) in *; clearbody RR; lra.
      * rewrite partial_sum_scale.
        pose proof (geom_half_sum_le_2 (M - 2)).
        assert (0 <= q2_l1 h * q2_l1 h) by (pose proof (q2_l1_nonneg h); nra).
        set (HH := q2_l1 h * q2_l1 h) in *; clearbody HH; nra.
Qed.

(** ★★ MASTER GAUSSIAN-RATIONAL EULER-TO-TAYLOR CONVERGENCE THEOREM (0 axioms!):
    For EVERY z0 in Q2, ((1 + z0/(N+1))^(N+1)) converges to cexp_sum z0! *)
Theorem euler_q2_converges_to_cexp : forall (z0 : Q2) (eps : Q),
  0 < eps ->
  exists N0 : nat, forall N : nat, (N0 <= N)%nat ->
    let h := q2_scale (1 / inject_Z (Z.of_nat (S N))) z0 in
    q2_l1 (q2_sub (q2_pow (q2_add q2_one h) (S N)) (cexp_sum z0 N)) < eps.
Proof.
  intros z0 eps Heps.
  set (R := q2_l1 z0).
  pose proof (q2_l1_nonneg z0) as HR; fold R in HR.
  set (B := exp_abs_ub R + 1).
  assert (HB_pos : 2 <= B) by (unfold B; pose proof (exp_abs_ub_pos R HR); lra).
  assert (He3 : 0 < (1#3) * eps) by lra.
  destruct (exp_dominated_series_Cauchy_0ax
    (fun k => fst (cexp_term z0 k)) R HR (fun k => proj1 (cexp_re_im_dom z0 k))
    ((1#6) * eps) ltac:(lra)) as [Nc1 HNc1].
  destruct (exp_dominated_series_Cauchy_0ax
    (fun k => snd (cexp_term z0 k)) R HR (fun k => proj2 (cexp_re_im_dom z0 k))
    ((1#6) * eps) ltac:(lra)) as [Nc2 HNc2].
  set (N_rate := qceil_nat ((R * R * B + 1) / ((1#3) * eps))).
  exists (Nat.max (Nat.max Nc1 Nc2) (Nat.max (2 * qceil_nat R)%nat N_rate)).
  intros N HN h.
  set (SN := inject_Z (Z.of_nat (S N))) in *.
  pose proof (inject_Z_nat_pos (S N) ltac:(lia)) as HSN_pos; fold SN in HSN_pos.
  assert (Hh_l1 : q2_l1 h == R / SN).
  { unfold R, h, q2_scale, q2_l1, Qdiv; cbn [fst snd].
    rewrite !Qabs_Qmult.
    pose proof (Qinv_lt_0_compat SN HSN_pos).
    change (Qabs 1) with 1; rewrite (Qabs_pos (/ SN)) by lra. ring. }
  assert (Hh_half : q2_l1 h <= 1#2).
  { rewrite Hh_l1.
    pose proof (qceil_nat_gt R) as HcR.
    assert (2 * R <= SN).
    { unfold SN. pose proof (inject_Z_nat_le (2 * qceil_nat R) (S N) ltac:(lia)) as Hle.
      rewrite Nat2Z.inj_mul, inject_Z_mult in Hle.
      change (inject_Z (Z.of_nat 2)) with 2 in Hle; lra. }
    unfold Qdiv.
    apply Qmult_le_compat_r with (z := / SN) in H; [ | apply Qlt_le_weak, Qinv_lt_0_compat, HSN_pos ].
    setoid_replace (SN * / SN) with 1 in H by (field; lra).
    nra. }
  (* Pick large M >= max(1, N) where (cexp_sum h M)^(S N) is close to cexp_sum z0 M
     AND (exp_series |h| M)^(S N) <= exp_abs_ub R + 1 = B! *)
  destruct (cexp_pow_limit_0ax h (S N) ((1#3) * eps) He3) as [M_pow1 HM_pow1].
  destruct (cexp_pow_limit_0ax (q2_l1 h, 0) (S N) 1 ltac:(lra)) as [M_pow2 HM_pow2].
  set (M := Nat.max (Nat.max 1 N) (Nat.max M_pow1 M_pow2)).
  pose proof (HM_pow1 M ltac:(lia)) as Hpow1.
  pose proof (HM_pow2 M ltac:(lia)) as Hpow2.
  (* Notice q2_scale SN h == z0! *)
  assert (Hscale_h : q2_eq (q2_scale SN h) z0).
  { unfold q2_eq, h, q2_scale; cbn [fst snd]; split; field; lra. }
  assert (Hcexp_z0 : q2_eq (cexp_sum (q2_scale SN h) M) (cexp_sum z0 M)).
  { assert (Hpw : forall k, q2_eq (q2_pow (q2_scale SN h) k) (q2_pow z0 k)).
    { induction k as [| k [I1 I2]]; unfold q2_eq; cbn [q2_pow q2_one q2_mul fst snd].
      - split; reflexivity.
      - destruct Hscale_h as [S1 S2]; rewrite S1, S2, I1, I2; split; reflexivity. }
    unfold q2_eq, cexp_sum, cexp_re, cexp_im; cbn [fst snd]; split;
      apply partial_sum_Qeq; intros k _; unfold cexp_term, q2_scale; cbn [fst snd];
      destruct (Hpw k) as [P1 P2]; [ rewrite P1 | rewrite P2 ]; reflexivity. }
  (* Bound P := exp_series (q2_l1 h) M so P^(S N) <= B! *)
  set (P := exp_series (q2_l1 h) M).
  assert (HP_ge1 : 1 <= P).
  { unfold P, exp_series.
    pose proof (CauchyProduct.partial_sum_le_upper (exp_term (q2_l1 h)) 0 M
                  (fun k => exp_term_nonneg_0ax _ k (q2_l1_nonneg h)) ltac:(lia)) as H0.
    assert (H0_eq : partial_sum (exp_term (q2_l1 h)) 0 == 1)
      by (cbn [partial_sum]; unfold exp_term; cbn [Qpow Qfact]; field).
    lra. }
  assert (HA_le_P : q2_l1 (q2_add q2_one h) <= P).
  { eapply Qle_trans; [ apply q2_l1_triangle | ].
    unfold q2_l1 at 1, q2_one; cbn [fst snd]; change (Qabs 1) with 1; change (Qabs 0) with 0.
    unfold P, exp_series.
    pose proof (CauchyProduct.partial_sum_le_upper (exp_term (q2_l1 h)) 1 M
                  (fun k => exp_term_nonneg_0ax _ k (q2_l1_nonneg h)) ltac:(lia)) as H1.
    assert (H1_eq : partial_sum (exp_term (q2_l1 h)) 1 == 1 + q2_l1 h)
      by (cbn [partial_sum]; unfold exp_term; cbn [Qpow Qfact]; change (inject_Z (Z.of_nat 1)) with 1; field).
    lra. }
  assert (HB_le_P : q2_l1 (cexp_sum h M) <= P).
  { unfold q2_l1 at 1, cexp_sum, cexp_re, cexp_im, P, exp_series; cbn [fst snd].
    pose proof (CauchyProduct.partial_sum_abs_le (fun k => fst (cexp_term h k)) M) as T1.
    pose proof (CauchyProduct.partial_sum_abs_le (fun k => snd (cexp_term h k)) M) as T2.
    cbv beta in T1, T2.
    apply Qle_trans with
      (partial_sum (fun i => Qabs (fst (cexp_term h i))) M +
       partial_sum (fun i => Qabs (snd (cexp_term h i))) M); [ lra | ].
    rewrite <- CauchyProduct.partial_sum_plus.
    apply CauchyProduct.partial_sum_le_ext. intros k _; apply cexp_term_l1_bound. }
  assert (HPpow_le_B : Qpow P (S N) <= B).
  { (* From Hpow2: |(exp_series (q2_l1 h) M)^(S N) - exp_series (SN * q2_l1 h) M| < 1 *)
    assert (Hpow_re : fst (q2_pow (cexp_sum (q2_l1 h, 0) M) (S N)) == Qpow P (S N)).
    { destruct (cexp_real_axis (q2_l1 h) M) as [Hre Him].
      destruct (q2_pow_snd0 (cexp_sum (q2_l1 h, 0) M) (S N) Him) as [Hp1 _].
      transitivity (Qpow (cexp_re (q2_l1 h, 0) M) (S N)); [ exact Hp1 | apply Qpow_wd, Hre ]. }
    assert (Hsc_re : cexp_re (q2_scale SN (q2_l1 h, 0)) M == exp_series R M).
    { unfold q2_scale; cbn [fst snd].
      assert (HSNh : SN * q2_l1 h == R) by (rewrite Hh_l1; field; lra).
      assert (Hext : forall k, fst (cexp_term (SN * q2_l1 h, SN * 0) k) == exp_term R k).
      { intro k.
        assert (Hs0 : snd (SN * q2_l1 h, SN * 0) == 0) by (cbn [snd]; ring).
        destruct (q2_pow_snd0 (SN * q2_l1 h, SN * 0) k Hs0) as [Hp1 _].
        cbn [fst] in Hp1.
        unfold cexp_term, q2_scale, exp_term; cbn [fst].
        transitivity (/ Qfact k * Qpow (SN * q2_l1 h) k).
        - apply Qmult_comp; [ reflexivity | exact Hp1 ].
        - transitivity (/ Qfact k * Qpow R k);
            [ apply Qmult_comp; [ reflexivity | apply Qpow_wd, HSNh ] | ring ]. }
      unfold cexp_re, exp_series; apply partial_sum_Qeq; intros k _; apply Hext. }
    fold SN in Hpow2.
    unfold q2_l1 at 1, q2_sub in Hpow2; cbn [fst snd] in Hpow2.
    pose proof (Qabs_nonneg (snd (cexp_sum (q2_scale SN (q2_l1 h, 0)) M) -
                             snd (q2_pow (cexp_sum (q2_l1 h, 0) M) (S N)))).
    change (fst (cexp_sum (q2_scale SN (q2_l1 h, 0)) M))
      with (cexp_re (q2_scale SN (q2_l1 h, 0)) M) in Hpow2.
    assert (Hdiff_abs : Qabs (exp_series R M - Qpow P (S N)) ==
                        Qabs (cexp_re (q2_scale SN (q2_l1 h, 0)) M -
                              fst (q2_pow (cexp_sum (q2_l1 h, 0) M) (S N))))
      by (apply Qabs_wd; rewrite Hsc_re, Hpow_re; reflexivity).
    assert (Qpow P (S N) - exp_series R M <= Qabs (exp_series R M - Qpow P (S N)))
      by (rewrite Qabs_Qminus; apply Qle_Qabs).
    pose proof (exp_nonneg_partial_ub R M HR) as HubR.
    unfold B; unfold exp_series in *; lra. }
  (* Step 1: |(1 + h)^(S N) - (cexp_sum h M)^(S N)| < eps / 3 *)
  pose proof (q2_pow_diff_l1 (q2_add q2_one h) (cexp_sum h M) P (S N)
                HP_ge1 HA_le_P HB_le_P) as Htel.
  pose proof (cexp_minus_euler_one_step h M ltac:(lia) Hh_half) as Hone.
  assert (Hl1_sym : q2_l1 (q2_sub (q2_add q2_one h) (cexp_sum h M)) ==
                    q2_l1 (q2_sub (cexp_sum h M) (q2_add q2_one h))).
  { unfold q2_l1, q2_sub; cbn [fst snd]; rewrite (Qabs_Qminus (fst _)), (Qabs_Qminus (snd _)); reflexivity. }
  rewrite Hl1_sym in Htel.
  assert (Htel_bound :
    q2_l1 (q2_sub (q2_pow (q2_add q2_one h) (S N)) (q2_pow (cexp_sum h M) (S N)))
    <= (R * R * B) / SN).
  { fold SN in Htel.
    assert (Hhh : q2_l1 h * q2_l1 h == (R * R) / (SN * SN))
      by (rewrite Hh_l1; field; lra).
    assert (HSN_simp : SN * ((R * R) / (SN * SN)) * B == (R * R * B) / SN)
      by (field; lra).
    pose proof (Qpow_nonneg P (S N) ltac:(lra)).
    pose proof (q2_l1_nonneg (q2_sub (cexp_sum h M) (q2_add q2_one h))).
    assert (Hprod2 : q2_l1 (q2_sub (cexp_sum h M) (q2_add q2_one h)) * Qpow P (S N)
                     <= (q2_l1 h * q2_l1 h) * B).
    { set (HH := q2_l1 h * q2_l1 h) in *; assert (0 <= HH) by (unfold HH; pose proof (q2_l1_nonneg h); nra).
      clearbody HH B P; nra. }
    assert (Hprod3 : SN * (q2_l1 (q2_sub (cexp_sum h M) (q2_add q2_one h)) * Qpow P (S N))
                     <= SN * ((q2_l1 h * q2_l1 h) * B)).
    { apply Qmult_le_compat_l; [ exact Hprod2 | lra ]. }
    assert (Hrew_rhs : SN * ((q2_l1 h * q2_l1 h) * B) == (R * R * B) / SN)
      by (rewrite Hhh, <- HSN_simp; ring).
    assert (Hrew_lhs : SN * q2_l1 (q2_sub (cexp_sum h M) (q2_add q2_one h)) * Qpow P (S N) ==
                       SN * (q2_l1 (q2_sub (cexp_sum h M) (q2_add q2_one h)) * Qpow P (S N))) by ring.
    lra. }
  assert (Hrate_lt : (R * R * B) / SN < (1#3) * eps).
  { pose proof (qceil_nat_gt ((R * R * B + 1) / ((1#3) * eps))) as HcN.
    fold N_rate in HcN.
    assert (inject_Z (Z.of_nat N_rate) <= SN)
      by (unfold SN; apply inject_Z_nat_le; lia).
    assert (Hlt1 : (R * R * B + 1) / ((1#3) * eps) < SN) by lra.
    unfold Qdiv in Hlt1 |- *.
    apply Qmult_lt_compat_r with (z := (1#3) * eps) in Hlt1; [ | exact He3 ].
    setoid_replace ((R * R * B + 1) * / ((1#3) * eps) * ((1#3) * eps))
      with (R * R * B + 1) in Hlt1 by (field; lra).
    apply Qmult_lt_compat_r with (z := / SN) in Hlt1; [ | apply Qinv_lt_0_compat, HSN_pos ].
    setoid_replace (SN * ((1#3) * eps) * / SN) with ((1#3) * eps) in Hlt1 by (field; lra).
    assert (0 < / SN) by (apply Qinv_lt_0_compat, HSN_pos).
    assert ((R * R * B + 1) * / SN == (R * R * B) * / SN + / SN) by ring.
    lra. }
  (* Step 2: |cexp_sum z0 M - cexp_sum z0 N| < (1#3) * eps *)
  pose proof (HNc1 M N ltac:(lia) ltac:(lia)) as Hc1.
  pose proof (HNc2 M N ltac:(lia) ltac:(lia)) as Hc2.
  (* Combine via 3-way q2_l1 triangle inequality! *)
  set (E_eul := q2_pow (q2_add q2_one h) (S N)) in *.
  set (E_pow := q2_pow (cexp_sum h M) (S N)) in *.
  set (E_zM := cexp_sum z0 M) in *.
  set (E_zN := cexp_sum z0 N) in *.
  assert (Hpow1' : q2_l1 (q2_sub E_pow E_zM) < (1#3) * eps).
  { destruct Hcexp_z0 as [Z1 Z2].
    unfold q2_l1, q2_sub in Hpow1 |- *; cbn [fst snd] in Hpow1 |- *.
    rewrite <- Z1, <- Z2.
    rewrite (Qabs_Qminus (fst E_pow)), (Qabs_Qminus (snd E_pow)).
    exact Hpow1. }
  assert (HcM : q2_l1 (q2_sub E_zM E_zN) < (1#3) * eps).
  { unfold q2_l1, q2_sub, E_zM, E_zN, cexp_sum, cexp_re, cexp_im; cbn [fst snd]; lra. }
  assert (Htri3 : q2_l1 (q2_sub E_eul E_zN) <=
                  q2_l1 (q2_sub E_eul E_pow) + q2_l1 (q2_sub E_pow E_zM) + q2_l1 (q2_sub E_zM E_zN)).
  { assert (Hd : q2_eq (q2_sub E_eul E_zN)
                       (q2_add (q2_add (q2_sub E_eul E_pow) (q2_sub E_pow E_zM))
                               (q2_sub E_zM E_zN)))
      by (unfold q2_eq, q2_sub, q2_add; cbn [fst snd]; split; ring).
    destruct Hd as [D1 D2].
    assert (q2_l1 (q2_sub E_eul E_zN) ==
            q2_l1 (q2_add (q2_add (q2_sub E_eul E_pow) (q2_sub E_pow E_zM)) (q2_sub E_zM E_zN)))
      by (unfold q2_l1; rewrite (Qabs_wd _ _ D1), (Qabs_wd _ _ D2); reflexivity).
    pose proof (q2_l1_triangle (q2_add (q2_sub E_eul E_pow) (q2_sub E_pow E_zM)) (q2_sub E_zM E_zN)).
    pose proof (q2_l1_triangle (q2_sub E_eul E_pow) (q2_sub E_pow E_zM)).
    lra. }
  lra.
Qed.

(** ★★ COROLLARY 1: UNIFICATION OF THE TWO EXPONENTIALS OF THE VOLUME (0 axioms!):
    Euler's ODE ladder expt_process s and Taylor's power series exp_series s
    are process-equivalent for EVERY rational s in Q! *)
Theorem expt_eq_taylor_process : forall s : Q,
  expt_process s ~~ exp_series s.
Proof.
  intros s eps Heps.
  destruct (euler_q2_converges_to_cexp (s, 0) eps Heps) as [N0 HN0].
  exists N0. intros N HN.
  pose proof (HN0 N HN) as H; cbv zeta in H.
  assert (Hre_pow : forall h' m,
    fst (q2_pow (q2_add q2_one (h', 0)) m) == qpow (1 + h') m /\
    snd (q2_pow (q2_add q2_one (h', 0)) m) == 0).
  { intros h' m. induction m as [| k [I1 I2]]; cbn [q2_pow qpow q2_one q2_add q2_mul fst snd].
    - split; reflexivity.
    - rewrite I1, I2; split; ring. }
  assert (Hsc0 : q2_eq (q2_scale (1 / inject_Z (Z.of_nat (S N))) (s, 0))
                       (s / inject_Z (Z.of_nat (S N)), 0)).
  { unfold q2_eq, q2_scale, Qdiv; cbn [fst snd]; split; ring. }
  assert (Hpw_eq :
    fst (q2_pow (q2_add q2_one (q2_scale (1 / inject_Z (Z.of_nat (S N))) (s, 0))) (S N))
    == expt_process s N).
  { unfold expt_process.
    destruct (Hre_pow (s / inject_Z (Z.of_nat (S N))) (S N)) as [Hr _].
    rewrite <- Hr.
    destruct Hsc0 as [S1 S2].
    clear -S1 S2.
    assert (Hp : forall m,
      q2_eq (q2_pow (q2_add q2_one (q2_scale (1 / inject_Z (Z.of_nat (S N))) (s, 0))) m)
            (q2_pow (q2_add q2_one (s / inject_Z (Z.of_nat (S N)), 0)) m)).
    { induction m as [| m [I1 I2]]; unfold q2_eq; cbn [q2_pow q2_one q2_add q2_mul fst snd].
      - split; reflexivity.
      - rewrite S1, S2, I1, I2; split; reflexivity. }
    exact (proj1 (Hp (S N))). }
  destruct (cexp_real_axis s N) as [Hcexp _].
  unfold q2_l1, q2_sub, cexp_sum in H; cbn [fst snd] in H.
  assert (Qabs (expt_process s N - exp_series s N) ==
          Qabs (fst (q2_pow (q2_add q2_one (q2_scale (1 / inject_Z (Z.of_nat (S N))) (s, 0))) (S N)) -
                cexp_re (s, 0) N))
    by (apply Qabs_wd; rewrite Hpw_eq, Hcexp; reflexivity).
  pose proof (Qabs_nonneg (snd (q2_pow (q2_add q2_one (q2_scale (1 / inject_Z (Z.of_nat (S N))) (s, 0))) (S N)) -
                           cexp_im (s, 0) N)).
  lra.
Qed.

(** Note: Qpow and ProcessExpProcess.qpow agree identically! *)
Lemma qpow_eq_Qpow : forall (x : Q) (n : nat), qpow x n == Qpow x n.
Proof.
  intros x n; induction n as [| k IH]; cbn [qpow Qpow]; [ reflexivity | rewrite IH; reflexivity ].
Qed.

(** Transfer of 0-axiom group homomorphism to Euler's ODE ladder: *)
Theorem expt_group_add_0ax : forall u v : Q,
  expt_process (u + v) ~~ process_mul_pt (expt_process u) (expt_process v).
Proof.
  intros u v.
  apply process_equiv_trans with (exp_series (u + v)); [ apply expt_eq_taylor_process | ].
  apply process_equiv_trans with (process_mul_pt (exp_series u) (exp_series v));
    [ apply exp_series_add_0ax | ].
  (* Bound exp_series u and expt_process v uniformly! *)
  destruct (expt_eq_taylor_process v 1 ltac:(lra)) as [Nv HNv].
  (* Finite prefix max of |expt_process v k| for k <= Nv plus exp_abs_ub |v| + 1 *)
  assert (Hfin_ub : forall (f : nat -> Q) (K : nat),
    exists Mf : Q, 1 <= Mf /\ forall k, (k <= K)%nat -> Qabs (f k) <= Mf).
  { intros f K. induction K as [| K [MK [HMK1 HMK]]].
    - exists (Qabs (f 0%nat) + 1).
      split; [ pose proof (Qabs_nonneg (f 0%nat)); lra | ].
      intros k Hk; assert (k = 0)%nat as -> by lia; lra.
    - exists (MK + Qabs (f (S K))).
      split; [ pose proof (Qabs_nonneg (f (S K))); lra | ].
      intros k Hk. destruct (Nat.eq_dec k (S K)) as [-> | Hne].
      + lra.
      + pose proof (HMK k ltac:(lia)); pose proof (Qabs_nonneg (f (S K))); lra. }
  destruct (Hfin_ub (expt_process v) Nv) as [Mfin [HMfin1 HMfin]].
  set (MA := exp_abs_ub (Qabs u)).
  set (MB := Mfin + exp_abs_ub (Qabs v) + 1).
  apply (process_mul_pt_compat_bounded (exp_series u) (expt_process u)
           (exp_series v) (expt_process v) MA MB).
  - unfold MA; pose proof (exp_abs_ub_pos (Qabs u) (Qabs_nonneg u)); lra.
  - unfold MB; pose proof (exp_abs_ub_pos (Qabs v) (Qabs_nonneg v)); lra.
  - intro n. unfold exp_series, MA.
    eapply Qle_trans; [ apply CauchyProduct.partial_sum_abs_le | ].
    apply Qle_trans with (partial_sum (exp_term (Qabs u)) n).
    + apply CauchyProduct.partial_sum_le_ext. intros i _; rewrite exp_term_abs_0ax; lra.
    + apply (exp_nonneg_partial_ub (Qabs u) n (Qabs_nonneg u)).
  - intro n. unfold MB.
    destruct (Nat.le_gt_cases n Nv) as [Hle | Hgt].
    + pose proof (HMfin n Hle).
      pose proof (exp_abs_ub_pos (Qabs v) (Qabs_nonneg v)). lra.
    + pose proof (HNv n ltac:(lia)) as Hdiff.
      assert (Qabs (expt_process v n) <= Qabs (expt_process v n - exp_series v n) + Qabs (exp_series v n)).
      { rewrite (Qabs_wd (expt_process v n) ((expt_process v n - exp_series v n) + exp_series v n) ltac:(ring)).
        apply Qabs_triangle. }
      assert (Qabs (exp_series v n) <= exp_abs_ub (Qabs v)).
      { unfold exp_series.
        eapply Qle_trans; [ apply CauchyProduct.partial_sum_abs_le | ].
        apply Qle_trans with (partial_sum (exp_term (Qabs v)) n);
          [ apply CauchyProduct.partial_sum_le_ext; intros i _; rewrite exp_term_abs_0ax; lra | ].
        apply (exp_nonneg_partial_ub (Qabs v) n (Qabs_nonneg v)). }
      lra.
  - apply process_equiv_sym, expt_eq_taylor_process.
  - apply process_equiv_sym, expt_eq_taylor_process.
Qed.

(** ★★ COROLLARY 2: EXPLICIT EULER HARMONIC OSCILLATOR CONVERGENCE
    (Closing Chapter VIII.5 fn. 9: sho_euler -> (cos_series t, - sin_series t)!): *)
Lemma sho_euler_eq_q2_pow : forall (h : Q) (n : nat),
  q2_eq (sho_euler h 1 0 n) (q2_pow (1, - h) n).
Proof.
  intros h n.
  induction n as [| k [IH1 IH2]].
  - unfold q2_eq; cbn [sho_euler order2_euler sys_euler q2_pow q2_one fst snd]; split; reflexivity.
  - unfold sho_euler, order2_euler in *; cbn [sys_euler fst snd].
    assert (Hcomm : forall z w : Q2, q2_eq (q2_mul z w) (q2_mul w z))
      by (intros [a b] [c d]; unfold q2_eq, q2_mul; cbn; split; ring).
    assert (Hpow_r : forall z m, q2_eq (q2_pow z (S m)) (q2_mul (q2_pow z m) z)).
    { intros z m. induction m as [| r [Ir1 Ir2]]; cbn [q2_pow].
      - apply Hcomm.
      - unfold q2_eq, q2_mul in *; cbn [fst snd] in *; rewrite Ir1, Ir2; split; ring. }
    destruct (Hpow_r (1, - h) k) as [P1 P2].
    unfold q2_eq; cbn [fst snd]; rewrite P1, P2; unfold q2_mul; cbn [fst snd].
    rewrite IH1, IH2; split; ring.
Qed.

Theorem sho_euler_converges_to_cos_sin : forall t : Q,
  ((fun N => fst (sho_euler (t / inject_Z (Z.of_nat (S N))) 1 0 (S N))) ~~ cos_series t) /\
  ((fun N => snd (sho_euler (t / inject_Z (Z.of_nat (S N))) 1 0 (S N))) ~~ process_neg (sin_series t)).
Proof.
  intro t.
  assert (Hboth : forall eps, 0 < eps -> exists N0, forall N, (N0 <= N)%nat ->
    Qabs (fst (sho_euler (t / inject_Z (Z.of_nat (S N))) 1 0 (S N)) - cos_series t N) < eps /\
    Qabs (snd (sho_euler (t / inject_Z (Z.of_nat (S N))) 1 0 (S N)) - (- sin_series t N)) < eps).
  { intros eps Heps.
    destruct (euler_q2_converges_to_cexp (0, - t) eps Heps) as [N0 HN0].
    exists N0. intros N HN.
    pose proof (HN0 N HN) as H; cbv zeta in H.
    destruct (sho_euler_eq_q2_pow (t / inject_Z (Z.of_nat (S N))) (S N)) as [S1 S2].
    assert (Hpow_eq :
      q2_eq (q2_pow (q2_add q2_one (q2_scale (1 / inject_Z (Z.of_nat (S N))) (0, - t))) (S N))
            (q2_pow (1, - (t / inject_Z (Z.of_nat (S N)))) (S N))).
    { assert (H1eq :
        q2_eq (q2_add q2_one (q2_scale (1 / inject_Z (Z.of_nat (S N))) (0, - t)))
              (1, - (t / inject_Z (Z.of_nat (S N))))).
      { unfold q2_eq, q2_add, q2_one, q2_scale, Qdiv; cbn [fst snd]; split; ring. }
      apply q2_pow_wd, H1eq. }
    assert (Hconj :
      cexp_re (0, - t) N == cos_series t N /\ cexp_im (0, - t) N == - sin_series t N).
    { assert (Hpw : forall k,
        fst (q2_pow (0, - t) k) == fst (q2_pow (0, t) k) /\
        snd (q2_pow (0, - t) k) == - snd (q2_pow (0, t) k)).
      { induction k as [| k [I1 I2]]; cbn [q2_pow q2_one q2_mul fst snd]; [ split; ring | rewrite I1, I2; split; ring ]. }
      split.
      - unfold cos_series, cexp_re; apply partial_sum_Qeq; intros k _;
          unfold cexp_term, q2_scale; cbn [fst]; rewrite (proj1 (Hpw k)); reflexivity.
      - unfold sin_series, cexp_im.
        transitivity (partial_sum (fun _ => 0) N - partial_sum (fun k => snd (cexp_term (0, t) k)) N).
        + rewrite <- CauchyProduct.partial_sum_minus.
          apply partial_sum_Qeq; intros k _; unfold cexp_term, q2_scale; cbn [snd];
            rewrite (proj2 (Hpw k)); ring.
        + assert (Hz0 : partial_sum (fun _ : nat => 0) N == 0)
            by (clear; induction N as [| m IHm]; cbn [partial_sum]; [ reflexivity | lra ]).
          rewrite Hz0; ring. }
    destruct Hpow_eq as [P1 P2]; destruct Hconj as [C1 C2].
    unfold q2_l1, q2_sub, cexp_sum in H; cbn [fst snd] in H.
    assert (Qabs (fst (sho_euler (t / inject_Z (Z.of_nat (S N))) 1 0 (S N)) - cos_series t N) ==
            Qabs (fst (q2_pow (q2_add q2_one (q2_scale (1 / inject_Z (Z.of_nat (S N))) (0, - t))) (S N)) -
                  cexp_re (0, - t) N))
      by (apply Qabs_wd; rewrite S1, P1, C1; reflexivity).
    assert (Qabs (snd (sho_euler (t / inject_Z (Z.of_nat (S N))) 1 0 (S N)) - (- sin_series t N)) ==
            Qabs (snd (q2_pow (q2_add q2_one (q2_scale (1 / inject_Z (Z.of_nat (S N))) (0, - t))) (S N)) -
                  cexp_im (0, - t) N))
      by (apply Qabs_wd; rewrite S2, P2, C2; reflexivity).
    pose proof (Qabs_nonneg (fst (q2_pow (q2_add q2_one (q2_scale (1 / inject_Z (Z.of_nat (S N))) (0, - t))) (S N)) -
                             cexp_re (0, - t) N)).
    pose proof (Qabs_nonneg (snd (q2_pow (q2_add q2_one (q2_scale (1 / inject_Z (Z.of_nat (S N))) (0, - t))) (S N)) -
                             cexp_im (0, - t) N)).
    split; lra. }
  split; intros eps Heps; destruct (Hboth eps Heps) as [N0 HN0]; exists N0; intros N HN;
    [ exact (proj1 (HN0 N HN)) | unfold process_neg; exact (proj2 (HN0 N HN)) ].
Qed.

(* ===================================================================== *)
(*  Part IV: Exact Circle & O(1/N^2) Cayley–Schrödinger Closeness         *)
(* ===================================================================== *)

Definition cayley_unit (tau : Q) : Q2 := (cn_c tau, cn_s tau).

Definition cos_cayley (t : Q) (N : nat) : Q :=
  fst (q2_pow (cayley_unit (t / (2 * inject_Z (Z.of_nat (S N))))) (S N)).

Definition sin_cayley (t : Q) (N : nat) : Q :=
  snd (q2_pow (cayley_unit (t / (2 * inject_Z (Z.of_nat (S N))))) (S N)).

Lemma cayley_unit_norm2 : forall tau : Q, q2_norm2 (cayley_unit tau) == 1.
Proof.
  intro tau; unfold q2_norm2, cayley_unit, cn_c, cn_s; cbn [fst snd].
  field; apply one_plus_sq_nonzero.
Qed.

(** ★ Exact circle conservation at EVERY stage N (zero energy drift!): *)
Theorem cayley_trig_unit_circle : forall (t : Q) (N : nat),
  cos_cayley t N * cos_cayley t N + sin_cayley t N * sin_cayley t N == 1.
Proof.
  intros t N. unfold cos_cayley, sin_cayley.
  change (fst ?z * fst ?z + snd ?z * snd ?z) with (q2_norm2 z).
  rewrite q2_norm2_pow.
  transitivity (Qpow 1 (S N)); [ apply Qpow_wd, cayley_unit_norm2 | ].
  clear; induction (S N) as [| k IH]; cbn [Qpow]; [ reflexivity | rewrite IH; ring ].
Qed.

(** Exact bridge to ProcessSchrodingerEvolution.evolve on Q^2: *)
Lemma evolve_cayley_eq_q2_pow : forall (tau : Q) (v : nat -> Q) (n : nat),
  evolve (rotation (cn_c tau) (cn_s tau)) 2 v n 0%nat ==
    fst (q2_mul (q2_pow (cayley_unit tau) n) (v 0%nat, v 1%nat)) /\
  evolve (rotation (cn_c tau) (cn_s tau)) 2 v n 1%nat ==
    snd (q2_mul (q2_pow (cayley_unit tau) n) (v 0%nat, v 1%nat)).
Proof.
  intros tau v n.
  induction n as [| k [IH0 IH1]]; cbn [evolve q2_pow].
  - unfold q2_mul, q2_one; cbn [fst snd]; split; ring.
  - unfold op_apply, rotation; cbn [q_sum].
    rewrite IH0, IH1.
    unfold cayley_unit, q2_mul; cbn [fst snd]; split; ring.
Qed.

(** Degree-3 Taylor polynomial of exp(i h): T_3(h) = (1 - h^2/2, h - h^3/6). *)
Definition t3_rot (h : Q) : Q2 :=
  (1 - (1#2) * h * h, h - (1#6) * h * h * h).

(** Magic contraction property: for |h| <= 1, |T_3(h)|^2 = 1 - h^4(3 - h^2)/36 <= 1! *)
Lemma t3_rot_contraction : forall h : Q,
  Qabs h <= 1 -> q2_norm2 (t3_rot h) <= 1.
Proof.
  intros h Hh.
  apply Qabs_Qle_condition in Hh.
  unfold q2_norm2, t3_rot; cbn [fst snd].
  assert (Hid : (1 - (1#2) * h * h) * (1 - (1#2) * h * h) +
                (h - (1#6) * h * h * h) * (h - (1#6) * h * h * h) ==
                1 - (1#36) * (h * h) * (h * h) * (3 - h * h)) by ring.
  rewrite Hid.
  assert (0 <= h * h) by nra.
  assert (h * h <= 1) by nra.
  nra.
Qed.

(** Local 3rd-order accuracy (6th-order in squared norm!):
    |cayley_unit (h/2) - t3_rot h|^2 <= h^6 for |h| <= 1! *)
Lemma cayley_vs_t3_local_h6 : forall h : Q,
  Qabs h <= 1 ->
  q2_norm2 (q2_sub (cayley_unit (h / 2)) (t3_rot h)) <= Qpow h 6.
Proof.
  intros h Hh.
  apply Qabs_Qle_condition in Hh.
  unfold q2_norm2, q2_sub, cayley_unit, cn_c, cn_s, t3_rot; cbn [fst snd Qpow].
  set (den := 1 + (h / 2) * (h / 2)).
  assert (Hden_pos : 1 <= den)
    by (unfold den; assert (0 <= (h / 2) * (h / 2)) by (set (x := h / 2); clearbody x; nra); lra).
  assert (Hre_id :
    (1 - (h / 2) * (h / 2)) / den - (1 - (1#2) * h * h) ==
    ((1#8) * (h * h) * (h * h)) / den)
    by (unfold den; field; nra).
  assert (Him_id :
    (2 * (h / 2)) / den - (h - (1#6) * h * h * h) ==
    (h * h * h * ((1#24) * h * h - (1#12))) / den)
    by (unfold den; field; nra).
  rewrite Hre_id, Him_id.
  assert (Hsq_le : forall u : Q, (u / den) * (u / den) <= u * u).
  { intro u. unfold Qdiv.
    set (U2 := (u * / den) * (u * / den)).
    set (V2 := u * u).
    set (D2 := den * den).
    assert (0 <= U2) by (unfold U2; set (w := u * / den); clearbody w; nra).
    assert (0 <= V2) by (unfold V2; nra).
    assert (1 <= D2) by (unfold D2; clearbody den; nra).
    assert (U2 * D2 == V2) by (unfold U2, V2, D2; field; lra).
    clearbody U2 V2 D2; nra. }
  pose proof (Hsq_le ((1#8) * (h * h) * (h * h))) as H1.
  pose proof (Hsq_le (h * h * h * ((1#24) * h * h - (1#12)))) as H2.
  assert (Hs0 : 0 <= h * h) by nra.
  assert (Hs1 : h * h <= 1) by nra.
  assert (Halg :
    ((1#8) * (h * h) * (h * h)) * ((1#8) * (h * h) * (h * h)) +
    (h * h * h * ((1#24) * h * h - (1#12))) * (h * h * h * ((1#24) * h * h - (1#12)))
    <= h * (h * (h * (h * (h * (h * 1)))))).
  { assert (Hq6 : h * (h * (h * (h * (h * (h * 1))))) == (h * h) * (h * h) * (h * h)) by ring.
    assert (Hlhs :
      ((1#8) * (h * h) * (h * h)) * ((1#8) * (h * h) * (h * h)) +
      (h * h * h * ((1#24) * h * h - (1#12))) * (h * h * h * ((1#24) * h * h - (1#12))) ==
      ((h * h) * (h * h) * (h * h)) * ((1#64) * (h * h) + ((1#24) * (h * h) - (1#12)) * ((1#24) * (h * h) - (1#12))))
      by ring.
    set (LHS := ((1#8) * (h * h) * (h * h)) * ((1#8) * (h * h) * (h * h)) +
                (h * h * h * ((1#24) * h * h - (1#12))) * (h * h * h * ((1#24) * h * h - (1#12))) ) in *.
    set (RHS := h * (h * (h * (h * (h * (h * 1)))))) in *.
    set (q := h * h) in Hq6, Hlhs, Hs0, Hs1.
    set (Q3 := q * q * q) in Hq6, Hlhs.
    assert (HQ3 : 0 <= Q3)
      by (unfold Q3; assert (0 <= q * q) by (clearbody q; nra); set (q2 := q * q) in *; clearbody q q2; nra).
    assert (Hcoef : (1#64) * q + ((1#24) * q - (1#12)) * ((1#24) * q - (1#12)) <= 1)
      by (clearbody q; nra).
    set (C := (1#64) * q + ((1#24) * q - (1#12)) * ((1#24) * q - (1#12))) in Hlhs, Hcoef.
    assert (Hmul : Q3 * C <= Q3 * 1)
      by (apply Qmult_le_compat_l; [ exact Hcoef | exact HQ3 ]).
    clearbody LHS RHS Q3 C; nra. }
  set (A1 := ((1#8) * (h * h) * (h * h)) / den) in *.
  set (A2 := (h * h * h * ((1#24) * h * h - (1#12))) / den) in *.
  set (B1 := (1#8) * (h * h) * (h * h)) in *.
  set (B2 := h * h * h * ((1#24) * h * h - (1#12))) in *.
  set (RHS := h * (h * (h * (h * (h * (h * 1)))))) in *.
  clearbody A1 A2 B1 B2 RHS; nra.
Qed.

(** Division-free unitary/contraction telescope on Q2:
    if |A|^2 <= 1 and |B|^2 <= 1, then |A^n - B^n|^2 <= n^2 * |A - B|^2! *)
Lemma q2_contraction_pow_diff_norm2 : forall (A B : Q2) (n : nat),
  q2_norm2 A <= 1 ->
  q2_norm2 B <= 1 ->
  q2_norm2 (q2_sub (q2_pow A n) (q2_pow B n))
  <= inject_Z (Z.of_nat n) * inject_Z (Z.of_nat n) * q2_norm2 (q2_sub A B).
Proof.
  intros A B n HA HB.
  set (D := q2_norm2 (q2_sub A B)).
  pose proof (q2_norm2_nonneg (q2_sub A B)) as HD; fold D in HD.
  induction n as [| k IH]; cbn [q2_pow].
  - change (inject_Z (Z.of_nat 0)) with 0; unfold q2_norm2, q2_sub, q2_one; cbn [fst snd]; lra.
  - (* A^(k+1) - B^(k+1) = A*(A^k - B^k) + (A - B)*B^k *)
    set (U := q2_mul A (q2_sub (q2_pow A k) (q2_pow B k))).
    set (V := q2_mul (q2_sub A B) (q2_pow B k)).
    assert (Hid : q2_eq (q2_sub (q2_mul A (q2_pow A k)) (q2_mul B (q2_pow B k)))
                        (q2_add U V))
      by (unfold q2_eq, U, V, q2_sub, q2_add, q2_mul; cbn [fst snd]; split; ring).
    assert (Heq_n2 : q2_norm2 (q2_sub (q2_mul A (q2_pow A k)) (q2_mul B (q2_pow B k))) ==
                     q2_norm2 (q2_add U V)).
    { destruct Hid as [H1 H2]; unfold q2_norm2; rewrite H1, H2; reflexivity. }
    rewrite Heq_n2.
    assert (HU : q2_norm2 U <= inject_Z (Z.of_nat k) * inject_Z (Z.of_nat k) * D).
    { unfold U; rewrite q2_norm2_mul.
      eapply Qle_trans; [ apply Qmult_le_compat_r; [ exact HA | apply q2_norm2_nonneg ] | lra ]. }
    assert (HV : q2_norm2 V <= D).
    { unfold V; rewrite q2_norm2_mul, q2_norm2_pow; fold D.
      assert (HPB : Qpow (q2_norm2 B) k <= 1).
      { clear -HB; induction k as [| m IHm]; cbn [Qpow]; [ lra | pose proof (q2_norm2_nonneg B); nra ]. }
      eapply Qle_trans; [ apply Qmult_le_compat_l; [ exact HPB | exact HD ] | lra ]. }
    assert (HSk : inject_Z (Z.of_nat (S k)) == inject_Z (Z.of_nat k) + 1)
      by (rewrite Nat2Z.inj_succ; unfold Z.succ; rewrite inject_Z_plus; reflexivity).
    rewrite HSk.
    destruct k as [| k'].
    + change (inject_Z (Z.of_nat 0)) with 0 in HU |- *.
      unfold q2_norm2 in HU; assert (fst U == 0 /\ snd U == 0) as [U0 U1] by (split; nra).
      unfold q2_norm2, q2_add; cbn [fst snd]; rewrite U0, U1.
      unfold q2_norm2 in HV; lra.
    + set (K := inject_Z (Z.of_nat (S k'))) in *.
      pose proof (inject_Z_nat_pos (S k') ltac:(lia)) as HK_pos; fold K in HK_pos.
      unfold q2_norm2, q2_add in HU, HV |- *; cbn [fst snd].
      (* Multiply by K > 0: K*|U+V|^2 = (K+1)*|U|^2 + K*(K+1)*|V|^2 - |U - K*V|^2! *)
      assert (Hsq_id :
        K * ((fst U + fst V) * (fst U + fst V) + (snd U + snd V) * (snd U + snd V)) ==
        (K + 1) * (fst U * fst U + snd U * snd U) +
        K * (K + 1) * (fst V * fst V + snd V * snd V) -
        ((fst U - K * fst V) * (fst U - K * fst V) + (snd U - K * snd V) * (snd U - K * snd V)))
        by ring.
      assert (Hsq_nn : 0 <= (fst U - K * fst V) * (fst U - K * fst V) +
                            (snd U - K * snd V) * (snd U - K * snd V)).
      { set (X1 := fst U - K * fst V); set (X2 := snd U - K * snd V); clearbody X1 X2; nra. }
      set (NU := fst U * fst U + snd U * snd U) in *.
      set (NV := fst V * fst V + snd V * snd V) in *.
      set (NUV := (fst U + fst V) * (fst U + fst V) + (snd U + snd V) * (snd U + snd V)) in *.
      set (REM := (fst U - K * fst V) * (fst U - K * fst V) +
                  (snd U - K * snd V) * (snd U - K * snd V)) in *.
      assert (HU1 : (K + 1) * NU <= (K + 1) * (K * K * D))
        by (apply Qmult_le_compat_l; [ exact HU | lra ]).
      assert (HV1 : K * (K + 1) * NV <= K * (K + 1) * D)
        by (apply Qmult_le_compat_l; [ exact HV | clearbody K; nra ]).
      assert (Hrhs_id : (K + 1) * (K * K * D) + K * (K + 1) * D == K * ((K + 1) * (K + 1) * D)) by ring.
      assert (HK_mul : K * NUV <= K * ((K + 1) * (K + 1) * D)) by lra.
      set (RHS := (K + 1) * (K + 1) * D) in *; clearbody K NUV RHS; nra.
Qed.

(** ★★ SECOND-ORDER O(1/N^2) (QUARTIC O(1/N^4) IN SQUARED NORM!) RATE OF CAYLEY vs TAYLOR-3: *)
Theorem cayley_vs_taylor3_rate_N4 : forall (t : Q) (N : nat),
  (qceil_nat (Qabs t) <= S N)%nat ->
  let SN := inject_Z (Z.of_nat (S N)) in
  q2_norm2 (q2_sub (q2_pow (cayley_unit (t / (2 * SN))) (S N))
                   (q2_pow (t3_rot (t / SN)) (S N)))
  <= Qpow t 6 / Qpow SN 4.
Proof.
  intros t N HN SN.
  pose proof (inject_Z_nat_pos (S N) ltac:(lia)) as HSN_pos; fold SN in HSN_pos.
  assert (Hh_le1 : Qabs (t / SN) <= 1).
  { pose proof (qceil_nat_gt (Qabs t)) as Hct.
    pose proof (inject_Z_nat_le (qceil_nat (Qabs t)) (S N) HN) as Hle.
    fold SN in Hle.
    unfold Qdiv; rewrite Qabs_Qmult, (Qabs_pos (/ SN)) by (apply Qlt_le_weak, Qinv_lt_0_compat, HSN_pos).
    apply Qmult_le_compat_r with (z := / SN) in Hle;
      [ | apply Qlt_le_weak, Qinv_lt_0_compat, HSN_pos ].
    assert (Qabs t * / SN <= inject_Z (Z.of_nat (qceil_nat (Qabs t))) * / SN)
      by (apply Qmult_le_compat_r; [ lra | apply Qlt_le_weak, Qinv_lt_0_compat, HSN_pos ]).
    setoid_replace (SN * / SN) with 1 in Hle by (field; lra).
    lra. }
  assert (Hhalf_eq : q2_eq (cayley_unit (t / (2 * SN))) (cayley_unit ((t / SN) / 2))).
  { assert (Ht2 : t / (2 * SN) == (t / SN) / 2) by (field; lra).
    unfold q2_eq, cayley_unit, cn_c, cn_s; cbn [fst snd]; rewrite Ht2; split; reflexivity. }
  assert (Hpow_eq : forall m,
    q2_eq (q2_pow (cayley_unit (t / (2 * SN))) m)
          (q2_pow (cayley_unit ((t / SN) / 2)) m)).
  { intro m; apply q2_pow_wd, Hhalf_eq. }
  destruct (Hpow_eq (S N)) as [P1 P2].
  assert (Hn2_eq :
    q2_norm2 (q2_sub (q2_pow (cayley_unit (t / (2 * SN))) (S N)) (q2_pow (t3_rot (t / SN)) (S N))) ==
    q2_norm2 (q2_sub (q2_pow (cayley_unit ((t / SN) / 2)) (S N)) (q2_pow (t3_rot (t / SN)) (S N))))
    by (unfold q2_norm2, q2_sub; cbn [fst snd]; rewrite P1, P2; reflexivity).
  rewrite Hn2_eq.
  eapply Qle_trans.
  - apply q2_contraction_pow_diff_norm2.
    + rewrite cayley_unit_norm2; lra.
    + exact (t3_rot_contraction (t / SN) Hh_le1).
  - pose proof (cayley_vs_t3_local_h6 (t / SN) Hh_le1) as Hloc.
    fold SN.
    assert (Hpow6 : SN * SN * Qpow (t / SN) 6 == Qpow t 6 / Qpow SN 4)
      by (cbn [Qpow]; field; lra).
    rewrite <- Hpow6.
    apply Qmult_le_compat_l; [ exact Hloc | clearbody SN; nra ].
Qed.

(** Full process equivalence of Cayley cos_cayley / sin_cayley with Taylor cos_series / sin_series: *)
Theorem cayley_trig_eq_taylor_series : forall t : Q,
  (cos_cayley t ~~ cos_series t) /\
  (sin_cayley t ~~ sin_series t).
Proof.
  intro t.
  assert (Hboth : forall eps, 0 < eps -> exists N0, forall N, (N0 <= N)%nat ->
    q2_l1 (q2_sub (cos_cayley t N, sin_cayley t N) (cos_series t N, sin_series t N)) < eps).
  { intros eps Heps.
    set (R := Qabs t).
    set (B2 := exp_abs_ub (2 * R) + 1).
    assert (HB2_pos : 2 <= B2)
      by (unfold B2, R; pose proof (exp_abs_ub_pos (2 * Qabs t) ltac:(pose proof (Qabs_nonneg t); lra)); lra).
    assert (He2 : 0 < (1#2) * eps) by lra.
    destruct (euler_q2_converges_to_cexp (0, t) ((1#2) * eps) He2) as [Neul HNeul].
    destruct (expt_eq_taylor_process (2 * R) 1 ltac:(lra)) as [Nub HNub].
    set (N_rate := qceil_nat ((R * R * B2 + 1) / ((1#2) * eps))).
    exists (Nat.max (Nat.max Neul Nub) (Nat.max (2 * qceil_nat R)%nat N_rate)).
    intros N HN.
    set (SN := inject_Z (Z.of_nat (S N))).
    pose proof (inject_Z_nat_pos (S N) ltac:(lia)) as HSN_pos; fold SN in HSN_pos.
    set (tau := t / (2 * SN)).
    set (h := t / SN).
    assert (Hh_abs : Qabs h == R / SN).
    { unfold h, R, Qdiv; rewrite Qabs_Qmult, (Qabs_pos (/ SN)) by (apply Qlt_le_weak, Qinv_lt_0_compat, HSN_pos); reflexivity. }
    assert (Hh_le_half : Qabs h <= 1#2).
    { rewrite Hh_abs. pose proof (qceil_nat_gt R) as HcR.
      assert (2 * R <= SN).
      { unfold SN; pose proof (inject_Z_nat_le (2 * qceil_nat R) (S N) ltac:(lia)) as Hle.
        rewrite Nat2Z.inj_mul, inject_Z_mult in Hle; change (inject_Z (Z.of_nat 2)) with 2 in Hle; lra. }
      unfold Qdiv; apply Qmult_le_compat_r with (z := / SN) in H;
        [ | apply Qlt_le_weak, Qinv_lt_0_compat, HSN_pos ].
      setoid_replace (SN * / SN) with 1 in H by (field; lra); nra. }
    assert (Hloc_l1 : q2_l1 (q2_sub (cayley_unit tau) (1, h)) <= h * h).
    { unfold q2_l1, q2_sub, cayley_unit, cn_c, cn_s; cbn [fst snd].
      assert (Htau : tau == (1#2) * h) by (unfold tau, h; field; lra).
      set (den := 1 + tau * tau).
      assert (Hden : 1 <= den) by (unfold den; assert (0 <= tau * tau) by (clearbody tau; nra); lra).
      assert (E1 : (1 - tau * tau) / den - 1 == (- ((1#2) * (h * h))) / den)
        by (unfold den; rewrite Htau; clearbody h; field; nra).
      assert (E2 : (2 * tau) / den - h == (- ((1#4) * (h * h * h))) / den)
        by (unfold den; rewrite Htau; clearbody h; field; nra).
      rewrite (Qabs_wd _ _ E1), (Qabs_wd _ _ E2).
      unfold Qdiv; rewrite !Qabs_Qmult, !Qabs_opp, !Qabs_Qmult.
      rewrite (Qabs_pos (/ den)) by (apply Qlt_le_weak, Qinv_lt_0_compat; lra).
      change (Qabs (1#2)) with (1#2); change (Qabs (1#4)) with (1#4).
      assert (Hinv_den : 0 <= / den /\ / den <= 1).
      { clearbody den.
        assert (Hid0 : 0 < / den) by (apply Qinv_lt_0_compat; lra).
        split; [ lra | ].
        pose proof (Qmult_le_compat_r 1 den (/ den) Hden (Qlt_le_weak _ _ Hid0)) as Hmd.
        assert (den * / den == 1) by (field; lra).
        lra. }
      assert (Hhh_abs : Qabs h * Qabs h == h * h)
        by (rewrite <- Qabs_Qmult, (Qabs_pos (h * h)) by (clearbody h; nra); reflexivity).
      pose proof (Qabs_nonneg h) as Hah0.
      set (AA := Qabs h * Qabs h) in *.
      assert (0 <= AA) by (unfold AA; clearbody h; nra).
      assert (AA * Qabs h <= (1#2) * AA) by (clearbody AA h; nra).
      set (HH := h * h) in *.
      clearbody AA HH den h; nra. }
    set (P := 1 + 2 * Qabs h).
    assert (HP_ge1 : 1 <= P) by (unfold P; pose proof (Qabs_nonneg h); lra).
    assert (Hcay_le_P : q2_l1 (cayley_unit tau) <= P).
    { pose proof (q2_l1_triangle (1, h) (q2_sub (cayley_unit tau) (1, h))) as Htri.
      assert (Hd : q2_eq (cayley_unit tau) (q2_add (1, h) (q2_sub (cayley_unit tau) (1, h))))
        by (unfold q2_eq, q2_add, q2_sub; cbn; split; ring).
      destruct Hd as [D1 D2].
      assert (q2_l1 (cayley_unit tau) == q2_l1 (q2_add (1, h) (q2_sub (cayley_unit tau) (1, h))))
        by (unfold q2_l1; rewrite (Qabs_wd _ _ D1), (Qabs_wd _ _ D2); reflexivity).
      unfold q2_l1 at 2 in Htri; cbn [fst snd] in Htri; change (Qabs 1) with 1 in Htri.
      assert (h * h == Qabs h * Qabs h)
        by (rewrite <- Qabs_Qmult, (Qabs_pos (h * h)) by (clearbody h; nra); reflexivity).
      unfold P; pose proof (Qabs_nonneg h); clearbody h; nra. }
    assert (Heul_le_P : q2_l1 (1, h) <= P)
      by (unfold q2_l1, P; cbn [fst snd]; change (Qabs 1) with 1; pose proof (Qabs_nonneg h); lra).
    assert (HPpow_le_B2 : Qpow P (S N) <= B2).
    { assert (HP_eq : Qpow P (S N) == expt_process (2 * R) N).
      { unfold expt_process, P; rewrite qpow_eq_Qpow; fold SN.
        apply Qpow_wd. rewrite Hh_abs; field; lra. }
      rewrite HP_eq.
      pose proof (HNub N ltac:(lia)) as Hub_diff.
      assert (expt_process (2 * R) N - exp_series (2 * R) N <=
              Qabs (expt_process (2 * R) N - exp_series (2 * R) N)) by apply Qle_Qabs.
      pose proof (exp_nonneg_partial_ub (2 * R) N ltac:(unfold R; pose proof (Qabs_nonneg t); lra)).
      unfold B2, exp_series in *; lra. }
    pose proof (q2_pow_diff_l1 (cayley_unit tau) (1, h) P (S N) HP_ge1 Hcay_le_P Heul_le_P) as Htel.
    assert (Htel_bound :
      q2_l1 (q2_sub (q2_pow (cayley_unit tau) (S N)) (q2_pow (1, h) (S N)))
      <= (R * R * B2) / SN).
    { fold SN in Htel.
      assert (Hhh : h * h == (R * R) / (SN * SN)).
      { assert (h * h == Qabs h * Qabs h)
          by (rewrite <- Qabs_Qmult, (Qabs_pos (h * h)) by (clearbody h; nra); reflexivity).
        rewrite H, Hh_abs; field; lra. }
      assert (HSN_simp : SN * ((R * R) / (SN * SN)) * B2 == (R * R * B2) / SN)
        by (field; lra).
      pose proof (Qpow_nonneg P (S N) ltac:(lra)).
      pose proof (q2_l1_nonneg (q2_sub (cayley_unit tau) (1, h))).
      assert (Hprod2 : q2_l1 (q2_sub (cayley_unit tau) (1, h)) * Qpow P (S N)
                       <= (h * h) * B2).
      { set (HH := h * h) in *; assert (0 <= HH) by (unfold HH; clearbody h; nra).
        clearbody HH B2 P; nra. }
      assert (Hprod3 : SN * (q2_l1 (q2_sub (cayley_unit tau) (1, h)) * Qpow P (S N))
                       <= SN * ((h * h) * B2)).
      { apply Qmult_le_compat_l; [ exact Hprod2 | lra ]. }
      assert (Hrew_rhs : SN * ((h * h) * B2) == (R * R * B2) / SN)
        by (rewrite Hhh, <- HSN_simp; ring).
      assert (Hrew_lhs : SN * q2_l1 (q2_sub (cayley_unit tau) (1, h)) * Qpow P (S N) ==
                         SN * (q2_l1 (q2_sub (cayley_unit tau) (1, h)) * Qpow P (S N))) by ring.
      lra. }
    assert (Hrate_lt : (R * R * B2) / SN < (1#2) * eps).
    { pose proof (qceil_nat_gt ((R * R * B2 + 1) / ((1#2) * eps))) as HcN.
      fold N_rate in HcN.
      assert (inject_Z (Z.of_nat N_rate) <= SN) by (unfold SN; apply inject_Z_nat_le; lia).
      assert (Hlt1 : (R * R * B2 + 1) / ((1#2) * eps) < SN) by lra.
      unfold Qdiv in Hlt1 |- *.
      apply Qmult_lt_compat_r with (z := (1#2) * eps) in Hlt1; [ | exact He2 ].
      setoid_replace ((R * R * B2 + 1) * / ((1#2) * eps) * ((1#2) * eps))
        with (R * R * B2 + 1) in Hlt1 by (field; lra).
      apply Qmult_lt_compat_r with (z := / SN) in Hlt1; [ | apply Qinv_lt_0_compat, HSN_pos ].
      setoid_replace (SN * ((1#2) * eps) * / SN) with ((1#2) * eps) in Hlt1 by (field; lra).
      assert (0 < / SN) by (apply Qinv_lt_0_compat, HSN_pos).
      assert ((R * R * B2 + 1) * / SN == (R * R * B2) * / SN + / SN) by ring.
      lra. }
    pose proof (HNeul N ltac:(lia)) as Heul_lim; cbv zeta in Heul_lim.
    fold SN in Heul_lim.
    assert (Heul_pow_eq :
      q2_eq (q2_pow (q2_add q2_one (q2_scale (1 / SN) (0, t))) (S N))
            (q2_pow (1, h) (S N))).
    { assert (H1eq : q2_eq (q2_add q2_one (q2_scale (1 / SN) (0, t))) (1, h))
        by (unfold q2_eq, q2_add, q2_one, q2_scale, h, Qdiv; cbn [fst snd]; split; ring).
      apply q2_pow_wd, H1eq. }
    destruct Heul_pow_eq as [EP1 EP2].
    assert (Heul_lim' : q2_l1 (q2_sub (q2_pow (1, h) (S N)) (cos_series t N, sin_series t N)) < (1#2) * eps).
    { unfold q2_l1, q2_sub, cexp_sum, cos_series, sin_series in Heul_lim |- *; cbn [fst snd] in Heul_lim |- *.
      rewrite <- EP1, <- EP2; exact Heul_lim. }
    unfold cos_cayley, sin_cayley; fold SN tau.
    set (C_N := (fst (q2_pow (cayley_unit tau) (S N)), snd (q2_pow (cayley_unit tau) (S N)))).
    assert (HC_N : C_N = q2_pow (cayley_unit tau) (S N)) by (unfold C_N; destruct (q2_pow (cayley_unit tau) (S N)); reflexivity).
    rewrite HC_N.
    assert (Htri :
      q2_l1 (q2_sub (q2_pow (cayley_unit tau) (S N)) (cos_series t N, sin_series t N)) <=
      q2_l1 (q2_sub (q2_pow (cayley_unit tau) (S N)) (q2_pow (1, h) (S N))) +
      q2_l1 (q2_sub (q2_pow (1, h) (S N)) (cos_series t N, sin_series t N))).
    { set (X1 := q2_pow (cayley_unit tau) (S N)); set (X2 := q2_pow (1, h) (S N)); set (X3 := (cos_series t N, sin_series t N)).
      assert (Hd : q2_eq (q2_sub X1 X3) (q2_add (q2_sub X1 X2) (q2_sub X2 X3)))
        by (unfold q2_eq, q2_sub, q2_add; cbn; split; ring).
      destruct Hd as [D1 D2].
      assert (q2_l1 (q2_sub X1 X3) == q2_l1 (q2_add (q2_sub X1 X2) (q2_sub X2 X3)))
        by (unfold q2_l1; rewrite (Qabs_wd _ _ D1), (Qabs_wd _ _ D2); reflexivity).
      pose proof (q2_l1_triangle (q2_sub X1 X2) (q2_sub X2 X3)); lra. }
    lra. }
  split; intros eps Heps; destruct (Hboth eps Heps) as [N0 HN0]; exists N0; intros N HN;
    pose proof (HN0 N HN) as H; unfold q2_l1, q2_sub in H; cbn [fst snd] in H;
    [ pose proof (Qabs_nonneg (sin_cayley t N - sin_series t N))
    | pose proof (Qabs_nonneg (cos_cayley t N - cos_series t N)) ]; lra.
Qed.

(** ★★ CLOSING CHAPTER VI.6 & ProcessOperatorSpectrumEvolution.v FRONTIER:
    For a quantum state psi0 = (Re psi0, Im psi0) evolving under Hamiltonian H = E * 1
    (Schrödinger equation i d/dt psi = E psi => psi(t) = exp(-i E t) psi0),
    the (S N)-step Cayley–Crank–Nicolson evolution with half-step tau = - E*t / (2*(N+1)):
    (1) Conserves BOTH probability ||psi_N||^2 and energy <psi_N, H psi_N> EXACTLY at every N;
    (2) Satisfies the O(1/N^2) amplitude / O(1/N^4) squared-norm accuracy bound against
        the 3rd-order local exponential propagator (T_3(-E*t/SN))^(S N) psi0;
    (3) Converges as a process (~~) to the exact Taylor Schrödinger state exp(-i E t) psi0! *)
Definition schrodinger_cayley_state (E t : Q) (psi0 : nat -> Q) (N : nat) : nat -> Q :=
  let SN := inject_Z (Z.of_nat (S N)) in
  let tau := (- (E * t)) / (2 * SN) in
  evolve (rotation (cn_c tau) (cn_s tau)) 2 psi0 (S N).

Definition schrodinger_t3_state (E t : Q) (psi0 : nat -> Q) (N : nat) : nat -> Q :=
  let SN := inject_Z (Z.of_nat (S N)) in
  let z := q2_mul (q2_pow (t3_rot ((- (E * t)) / SN)) (S N)) (psi0 0%nat, psi0 1%nat) in
  fun i => match i with O => fst z | S O => snd z | _ => 0 end.

Definition schrodinger_taylor_re (E t : Q) (psi0 : nat -> Q) : RealProcess :=
  fun N => cos_series (E * t) N * psi0 0%nat + sin_series (E * t) N * psi0 1%nat.

Definition schrodinger_taylor_im (E t : Q) (psi0 : nat -> Q) : RealProcess :=
  fun N => - sin_series (E * t) N * psi0 0%nat + cos_series (E * t) N * psi0 1%nat.

Theorem cayley_schrodinger_quartic_l2_bound : forall (E t : Q) (psi0 : nat -> Q) (N : nat),
  (qceil_nat (Qabs (- (E * t))) <= S N)%nat ->
  let SN := inject_Z (Z.of_nat (S N)) in
  let err := fun i => schrodinger_cayley_state E t psi0 N i - schrodinger_t3_state E t psi0 N i in
  seq_inner err err 2 <= (Qpow (E * t) 6 / Qpow SN 4) * seq_inner psi0 psi0 2.
Proof.
  intros E t psi0 N HN SN err.
  unfold err, schrodinger_cayley_state, schrodinger_t3_state.
  fold SN.
  set (tau := (- (E * t)) / (2 * SN)).
  destruct (evolve_cayley_eq_q2_pow tau psi0 (S N)) as [Ev0 Ev1].
  set (U_N := q2_pow (cayley_unit tau) (S N)) in *.
  set (T_N := q2_pow (t3_rot ((- (E * t)) / SN)) (S N)).
  set (v0 := (psi0 0%nat, psi0 1%nat)) in *.
  assert (Hinner_eq :
    seq_inner (fun i => evolve (rotation (cn_c tau) (cn_s tau)) 2 psi0 (S N) i -
                        match i with 0%nat => fst (q2_mul T_N v0) | 1%nat => snd (q2_mul T_N v0) | _ => 0 end)
              (fun i => evolve (rotation (cn_c tau) (cn_s tau)) 2 psi0 (S N) i -
                        match i with 0%nat => fst (q2_mul T_N v0) | 1%nat => snd (q2_mul T_N v0) | _ => 0 end) 2
    == q2_norm2 (q2_mul (q2_sub U_N T_N) v0)).
  { unfold seq_inner; cbn [q_sum].
    rewrite Ev0, Ev1.
    unfold q2_norm2, q2_mul, q2_sub; cbn [fst snd]; ring. }
  rewrite Hinner_eq, q2_norm2_mul.
  pose proof (cayley_vs_taylor3_rate_N4 (- (E * t)) N HN) as Hrate; cbv zeta in Hrate.
  fold SN tau U_N T_N in Hrate.
  assert (Hpow6_even : Qpow (- (E * t)) 6 == Qpow (E * t) 6) by (cbn [Qpow]; ring).
  rewrite Hpow6_even in Hrate.
  assert (Hv0_eq : q2_norm2 v0 == seq_inner psi0 psi0 2)
    by (unfold q2_norm2, v0, seq_inner; cbn [q_sum fst snd]; ring).
  rewrite <- Hv0_eq.
  apply Qmult_le_compat_r; [ exact Hrate | apply q2_norm2_nonneg ].
Qed.

Theorem cayley_schrodinger_conserves_and_converges : forall (E t : Q) (psi0 : nat -> Q),
  (* 1. Exact probability & energy conservation at EVERY stage N: *)
  (forall N : nat,
    seq_inner (schrodinger_cayley_state E t psi0 N)
              (schrodinger_cayley_state E t psi0 N) 2 == seq_inner psi0 psi0 2 /\
    ProcessEnergyConservation.energy (ProcessEnergyConservation.Hdiag E E)
      (schrodinger_cayley_state E t psi0 N) 2 ==
    ProcessEnergyConservation.energy (ProcessEnergyConservation.Hdiag E E) psi0 2) /\
  (* 2. Convergence of Re & Im components to exact Taylor exp(-i E t) psi0: *)
  ((fun N => schrodinger_cayley_state E t psi0 N 0%nat) ~~ schrodinger_taylor_re E t psi0) /\
  ((fun N => schrodinger_cayley_state E t psi0 N 1%nat) ~~ schrodinger_taylor_im E t psi0).
Proof.
  intros E t psi0.
  split; [ | split ].
  - intro N. unfold schrodinger_cayley_state.
    apply cayley_evolution_conserves_both.
  - (* Re component: cos_cayley(-Et)*psi0_0 - sin_cayley(-Et)*psi0_1 -> cos(Et)*psi0_0 + sin(Et)*psi0_1 *)
    destruct (cayley_trig_eq_taylor_series (- (E * t))) as [Hcos Hsin].
    assert (Hcos_even : forall N, cos_series (- (E * t)) N == cos_series (E * t) N).
    { intro N.
      assert (Hpw : forall k, fst (q2_pow (0, - (E * t)) k) == fst (q2_pow (0, E * t) k) /\
                              snd (q2_pow (0, - (E * t)) k) == - snd (q2_pow (0, E * t) k)).
      { induction k as [| k [I1 I2]]; cbn [q2_pow q2_one q2_mul fst snd]; [ split; ring | rewrite I1, I2; split; ring ]. }
      unfold cos_series, cexp_re; apply partial_sum_Qeq; intros k _;
        unfold cexp_term, q2_scale; cbn [fst]; rewrite (proj1 (Hpw k)); reflexivity. }
    assert (Hsin_odd : forall N, sin_series (- (E * t)) N == - sin_series (E * t) N).
    { intro N.
      assert (Hpw : forall k, fst (q2_pow (0, - (E * t)) k) == fst (q2_pow (0, E * t) k) /\
                              snd (q2_pow (0, - (E * t)) k) == - snd (q2_pow (0, E * t) k)).
      { induction k as [| k [I1 I2]]; cbn [q2_pow q2_one q2_mul fst snd]; [ split; ring | rewrite I1, I2; split; ring ]. }
      unfold sin_series, cexp_im.
      transitivity (partial_sum (fun _ => 0) N - partial_sum (fun k => snd (cexp_term (0, E * t) k)) N).
      - rewrite <- CauchyProduct.partial_sum_minus; apply partial_sum_Qeq; intros k _;
          unfold cexp_term, q2_scale; cbn [snd]; rewrite (proj2 (Hpw k)); ring.
      - assert (partial_sum (fun _ : nat => 0) N == 0)
          by (clear; induction N as [| m IHm]; cbn [partial_sum]; [ reflexivity | lra ]); lra. }
    intros eps Heps.
    set (V := Qabs (psi0 0%nat) + Qabs (psi0 1%nat) + 1).
    assert (HV : 1 <= V) by (unfold V; pose proof (Qabs_nonneg (psi0 0%nat)); pose proof (Qabs_nonneg (psi0 1%nat)); lra).
    assert (HeV : 0 < eps / (3 * V)) by (unfold Qdiv; apply Qmult_lt_0_compat; [ lra | apply Qinv_lt_0_compat; lra ]).
    destruct (Hcos (eps / (3 * V)) HeV) as [N1 HN1].
    destruct (Hsin (eps / (3 * V)) HeV) as [N2 HN2].
    exists (Nat.max N1 N2). intros N HN.
    pose proof (HN1 N ltac:(lia)) as E1.
    pose proof (HN2 N ltac:(lia)) as E2.
    unfold schrodinger_cayley_state, schrodinger_taylor_re.
    destruct (evolve_cayley_eq_q2_pow ((- (E * t)) / (2 * inject_Z (Z.of_nat (S N)))) psi0 (S N)) as [Ev0 _].
    unfold q2_mul in Ev0; cbn [fst snd] in Ev0.
    fold (cos_cayley (- (E * t)) N) in Ev0; fold (sin_cayley (- (E * t)) N) in Ev0.
    assert (Hd :
      evolve (rotation (cn_c ((- (E * t)) / (2 * inject_Z (Z.of_nat (S N)))))
                       (cn_s ((- (E * t)) / (2 * inject_Z (Z.of_nat (S N)))))) 2 psi0 (S N) 0%nat -
      (cos_series (E * t) N * psi0 0%nat + sin_series (E * t) N * psi0 1%nat) ==
      (cos_cayley (- (E * t)) N - cos_series (- (E * t)) N) * psi0 0%nat +
      (- (sin_cayley (- (E * t)) N - sin_series (- (E * t)) N)) * psi0 1%nat).
    { rewrite Ev0, (Hcos_even N), (Hsin_odd N); ring. }
    rewrite (Qabs_wd _ _ Hd).
    eapply Qle_lt_trans; [ apply Qabs_triangle | ].
    rewrite !Qabs_Qmult, Qabs_opp.
    pose proof (Qabs_nonneg (psi0 0%nat)); pose proof (Qabs_nonneg (psi0 1%nat)).
    pose proof (Qabs_nonneg (cos_cayley (- (E * t)) N - cos_series (- (E * t)) N)).
    pose proof (Qabs_nonneg (sin_cayley (- (E * t)) N - sin_series (- (E * t)) N)).
    assert (Qabs (psi0 0%nat) <= V /\ Qabs (psi0 1%nat) <= V) as [HV0 HV1]
      by (unfold V; split; lra).
    assert (HT1 : Qabs (cos_cayley (- (E * t)) N - cos_series (- (E * t)) N) * Qabs (psi0 0%nat) <= (1#3) * eps).
    { assert (H3V : V * (eps / (3 * V)) == (1#3) * eps) by (field; lra).
      rewrite <- H3V.
      apply Qle_trans with ((eps / (3 * V)) * Qabs (psi0 0%nat));
        [ apply Qmult_le_compat_r; lra | rewrite (Qmult_comm _ (Qabs (psi0 0%nat))); apply Qmult_le_compat_r; lra ]. }
    assert (HT2 : Qabs (sin_cayley (- (E * t)) N - sin_series (- (E * t)) N) * Qabs (psi0 1%nat) <= (1#3) * eps).
    { assert (H3V : V * (eps / (3 * V)) == (1#3) * eps) by (field; lra).
      rewrite <- H3V.
      apply Qle_trans with ((eps / (3 * V)) * Qabs (psi0 1%nat));
        [ apply Qmult_le_compat_r; lra | rewrite (Qmult_comm _ (Qabs (psi0 1%nat))); apply Qmult_le_compat_r; lra ]. }
    lra.
  - (* Im component: sin_cayley(-Et)*psi0_0 + cos_cayley(-Et)*psi0_1 -> -sin(Et)*psi0_0 + cos(Et)*psi0_1 *)
    destruct (cayley_trig_eq_taylor_series (- (E * t))) as [Hcos Hsin].
    assert (Hcos_even : forall N, cos_series (- (E * t)) N == cos_series (E * t) N).
    { intro N.
      assert (Hpw : forall k, fst (q2_pow (0, - (E * t)) k) == fst (q2_pow (0, E * t) k) /\
                              snd (q2_pow (0, - (E * t)) k) == - snd (q2_pow (0, E * t) k)).
      { induction k as [| k [I1 I2]]; cbn [q2_pow q2_one q2_mul fst snd]; [ split; ring | rewrite I1, I2; split; ring ]. }
      unfold cos_series, cexp_re; apply partial_sum_Qeq; intros k _;
        unfold cexp_term, q2_scale; cbn [fst]; rewrite (proj1 (Hpw k)); reflexivity. }
    assert (Hsin_odd : forall N, sin_series (- (E * t)) N == - sin_series (E * t) N).
    { intro N.
      assert (Hpw : forall k, fst (q2_pow (0, - (E * t)) k) == fst (q2_pow (0, E * t) k) /\
                              snd (q2_pow (0, - (E * t)) k) == - snd (q2_pow (0, E * t) k)).
      { induction k as [| k [I1 I2]]; cbn [q2_pow q2_one q2_mul fst snd]; [ split; ring | rewrite I1, I2; split; ring ]. }
      unfold sin_series, cexp_im.
      transitivity (partial_sum (fun _ => 0) N - partial_sum (fun k => snd (cexp_term (0, E * t) k)) N).
      - rewrite <- CauchyProduct.partial_sum_minus; apply partial_sum_Qeq; intros k _;
          unfold cexp_term, q2_scale; cbn [snd]; rewrite (proj2 (Hpw k)); ring.
      - assert (partial_sum (fun _ : nat => 0) N == 0)
          by (clear; induction N as [| m IHm]; cbn [partial_sum]; [ reflexivity | lra ]); lra. }
    intros eps Heps.
    set (V := Qabs (psi0 0%nat) + Qabs (psi0 1%nat) + 1).
    assert (HV : 1 <= V) by (unfold V; pose proof (Qabs_nonneg (psi0 0%nat)); pose proof (Qabs_nonneg (psi0 1%nat)); lra).
    assert (HeV : 0 < eps / (3 * V)) by (unfold Qdiv; apply Qmult_lt_0_compat; [ lra | apply Qinv_lt_0_compat; lra ]).
    destruct (Hcos (eps / (3 * V)) HeV) as [N1 HN1].
    destruct (Hsin (eps / (3 * V)) HeV) as [N2 HN2].
    exists (Nat.max N1 N2). intros N HN.
    pose proof (HN1 N ltac:(lia)) as E1.
    pose proof (HN2 N ltac:(lia)) as E2.
    unfold schrodinger_cayley_state, schrodinger_taylor_im.
    destruct (evolve_cayley_eq_q2_pow ((- (E * t)) / (2 * inject_Z (Z.of_nat (S N)))) psi0 (S N)) as [_ Ev1].
    unfold q2_mul in Ev1; cbn [fst snd] in Ev1.
    fold (cos_cayley (- (E * t)) N) in Ev1; fold (sin_cayley (- (E * t)) N) in Ev1.
    assert (Hd :
      evolve (rotation (cn_c ((- (E * t)) / (2 * inject_Z (Z.of_nat (S N)))))
                       (cn_s ((- (E * t)) / (2 * inject_Z (Z.of_nat (S N)))))) 2 psi0 (S N) 1%nat -
      (- sin_series (E * t) N * psi0 0%nat + cos_series (E * t) N * psi0 1%nat) ==
      (sin_cayley (- (E * t)) N - sin_series (- (E * t)) N) * psi0 0%nat +
      (cos_cayley (- (E * t)) N - cos_series (- (E * t)) N) * psi0 1%nat).
    { rewrite Ev1, (Hcos_even N), (Hsin_odd N); ring. }
    rewrite (Qabs_wd _ _ Hd).
    eapply Qle_lt_trans; [ apply Qabs_triangle | ].
    rewrite !Qabs_Qmult.
    pose proof (Qabs_nonneg (psi0 0%nat)); pose proof (Qabs_nonneg (psi0 1%nat)).
    pose proof (Qabs_nonneg (cos_cayley (- (E * t)) N - cos_series (- (E * t)) N)).
    pose proof (Qabs_nonneg (sin_cayley (- (E * t)) N - sin_series (- (E * t)) N)).
    assert (Qabs (psi0 0%nat) <= V /\ Qabs (psi0 1%nat) <= V) as [HV0 HV1]
      by (unfold V; split; lra).
    assert (HT1 : Qabs (sin_cayley (- (E * t)) N - sin_series (- (E * t)) N) * Qabs (psi0 0%nat) <= (1#3) * eps).
    { assert (H3V : V * (eps / (3 * V)) == (1#3) * eps) by (field; lra).
      rewrite <- H3V.
      apply Qle_trans with ((eps / (3 * V)) * Qabs (psi0 0%nat));
        [ apply Qmult_le_compat_r; lra | rewrite (Qmult_comm _ (Qabs (psi0 0%nat))); apply Qmult_le_compat_r; lra ]. }
    assert (HT2 : Qabs (cos_cayley (- (E * t)) N - cos_series (- (E * t)) N) * Qabs (psi0 1%nat) <= (1#3) * eps).
    { assert (H3V : V * (eps / (3 * V)) == (1#3) * eps) by (field; lra).
      rewrite <- H3V.
      apply Qle_trans with ((eps / (3 * V)) * Qabs (psi0 1%nat));
        [ apply Qmult_le_compat_r; lra | rewrite (Qmult_comm _ (Qabs (psi0 1%nat))); apply Qmult_le_compat_r; lra ]. }
    lra.
Qed.
