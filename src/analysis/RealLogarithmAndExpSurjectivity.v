(** * RealLogarithmAndExpSurjectivity.v — Full asymmetric Mertens theorem, two-sided
      signed logarithm on |x| < 1, real process logarithm ln_R, and surjectivity of exp_R
       Elements: rational series partial sums, clamped positive rational stages p_k in [q, M],
                 diagonal stages of ln_R_pos
       Roles:    asymmetric Cauchy product (one series abs-convergent, the other merely Cauchy);
                 two-sided signed logarithm ln_signed on |x| < 1; real logarithm ln_R_pos on R_{>0};
                 group isomorphism (R, +) <-> (R_{>0}, mult)
       Rules:    mertens_diff_eq split at K; two-sided Tannery dominated by |z| < 1;
                 uniform Lipschitz bound of ln_Q across 1 via Qpow_diff_bound;
                 fixed-anchor diagonal triangle inequality exp_R (ln_R_pos P) ~~ P
       STATUS: 44 Qed, 0 Admitted, 0 axioms
       Author: Horsocrates | Date: December 2026
*)

From Stdlib Require Import QArith Qabs Lqa Lia ZArith Setoid.
From ToS Require Import CauchyReal.
From ToS Require Import RealField.
From ToS Require Import Completeness.
From ToS Require Import SeriesConvergence.
From ToS Require Import PowerSeries.
From ToS Require Import CauchyProduct.
From ToS Require Import ExpFunctionalEquation.
From ToS Require Import zeta.LogZeta.
From ToS Require Import Log2Process.
From ToS Require Import Log2FunctionalEq.
From ToS Require Import FormalPowerSeries.
From ToS Require Import FPSEval.
From ToS Require Import LnMulComposition.
From ToS Require Import Tannery.
From ToS Require Import ProcessExp.
From ToS Require Import LnMulReduction.
From ToS Require Import LnMulClosed.
From ToS Require Import analysis.ExponentialPositive.

Open Scope Q_scope.
Local Open Scope cauchy_scope.

(* ================================================================== *)
(** ** 1. Full asymmetric Mertens' theorem (1875) for 0 axioms         *)
(* ================================================================== *)

Lemma abs_cauchy_to_cauchy : forall a : nat -> Q,
  is_cauchy (partial_sum (fun k => Qabs (a k))) ->
  is_cauchy (partial_sum a).
Proof.
  intros a Ha_abs.
  apply (absolute_convergence a (fun k => Qabs (a k))).
  - intro n. apply Qle_refl.
  - exact Ha_abs.
Qed.

(** Key off-diagonal vanishing when ONLY sum |a_k| is Cauchy and sum b_k is merely Cauchy. *)
Lemma mertens_asymmetric_diff_vanish : forall (a b : nat -> Q),
  is_cauchy (partial_sum (fun k => Qabs (a k))) ->
  is_cauchy (partial_sum b) ->
  forall eps : Q, 0 < eps ->
    exists N : nat, forall n : nat, (N <= n)%nat ->
      Qabs (partial_sum a n * partial_sum b n - partial_sum (conv a b) n) < eps.
Proof.
  intros a b Ha_abs Hb eps Heps.
  destruct (cauchy_bounded (series_limit (fun k => Qabs (a k)) Ha_abs)) as [MA [HMApos HMA]].
  destruct (cauchy_bounded (series_limit b Hb)) as [MB [HMBpos HMB]].
  assert (HepsA : 0 < eps * / (4 * MB))
    by (apply Qmult_lt_0_compat; [exact Heps | apply Qinv_lt_0_compat; lra]).
  assert (HepsB : 0 < eps * / (4 * MA))
    by (apply Qmult_lt_0_compat; [exact Heps | apply Qinv_lt_0_compat; lra]).
  destruct (Ha_abs (eps * / (4 * MB)) HepsA) as [K HK].
  destruct (Hb (eps * / (4 * MA)) HepsB) as [NB HNB].
  exists (S K + NB)%nat. intros n Hn.
  assert (HSKn : (S K <= n)%nat) by lia.
  rewrite (mertens_diff_eq a b n).
  eapply Qle_lt_trans; [apply partial_sum_abs_le |].
  rewrite (partial_sum_ext_le _
             (fun i => Qabs (a i) * Qabs (partial_sum b n - partial_sum b (n - i)%nat)) n)
    by (intros i _; apply Qabs_Qmult).
  rewrite (CauchyProduct.partial_sum_split
             (fun i => Qabs (a i) * Qabs (partial_sum b n - partial_sum b (n - i)%nat))
             K n HSKn).
  assert (Hhead :
    partial_sum (fun i => Qabs (a i) * Qabs (partial_sum b n - partial_sum b (n - i)%nat)) K
    < eps * (1 # 2)).
  { apply Qle_lt_trans with (partial_sum (fun i => Qabs (a i) * (eps * / (4 * MA))) K).
    - apply partial_sum_mono_le. intros i Hi.
      rewrite (Qmult_comm (Qabs (a i)) (Qabs (partial_sum b n - partial_sum b (n - i)%nat))),
              (Qmult_comm (Qabs (a i)) (eps * / (4 * MA))).
      apply Qmult_le_compat_r; [| apply Qabs_nonneg].
      apply Qlt_le_weak. apply HNB; lia.
    - rewrite partial_sum_scale_r.
      assert (HleA : partial_sum (fun i => Qabs (a i)) K <= MA).
      { specialize (HMA K).
        change (cs_seq (series_limit (fun k => Qabs (a k)) Ha_abs) K)
          with (partial_sum (fun k => Qabs (a k)) K) in HMA.
        assert (Hnn : 0 <= partial_sum (fun k => Qabs (a k)) K)
          by (apply partial_sum_nonneg; intro; apply Qabs_nonneg).
        rewrite (Qabs_pos _ Hnn) in HMA. exact HMA. }
      apply Qle_lt_trans with (MA * (eps * / (4 * MA))).
      + apply Qmult_le_compat_r; [exact HleA | lra].
      + assert (HE : MA * (eps * / (4 * MA)) == eps * (1 # 4)) by (field; lra).
        lra. }
  assert (Htail :
    partial_sum (fun j => Qabs (a (S (K + j))) *
      Qabs (partial_sum b n - partial_sum b (n - S (K + j))%nat)) (n - S K)%nat
    < eps * (1 # 2)).
  { apply Qle_lt_trans with
      (partial_sum (fun j => Qabs (a (S (K + j))) * (2 * MB)) (n - S K)%nat).
    - apply partial_sum_mono_le. intros j _.
      rewrite (Qmult_comm (Qabs (a (S (K + j)))) _),
              (Qmult_comm (Qabs (a (S (K + j)))) (2 * MB)).
      apply Qmult_le_compat_r; [| apply Qabs_nonneg].
      eapply Qle_trans; [apply Qabs_sub_le |].
      pose proof (HMB n) as Hb1. pose proof (HMB (n - S (K + j))%nat) as Hb2.
      change (cs_seq (series_limit b Hb) n) with (partial_sum b n) in Hb1.
      change (cs_seq (series_limit b Hb) (n - S (K + j))%nat)
        with (partial_sum b (n - S (K + j))%nat) in Hb2.
      lra.
    - rewrite partial_sum_scale_r.
      assert (Hsp := CauchyProduct.partial_sum_split (fun k => Qabs (a k)) K n HSKn).
      assert (HdiffA : partial_sum (fun j => Qabs (a (S (K + j)))) (n - S K)%nat
                       == partial_sum (fun k => Qabs (a k)) n - partial_sum (fun k => Qabs (a k)) K)
        by (rewrite Hsp; ring).
      rewrite HdiffA.
      assert (HKn : Qabs (partial_sum (fun k => Qabs (a k)) n - partial_sum (fun k => Qabs (a k)) K)
                    < eps * / (4 * MB))
        by (apply HK; lia).
      apply Qabs_Qlt_condition in HKn.
      apply Qlt_le_trans with ((eps * / (4 * MB)) * (2 * MB)).
      + apply Qmult_lt_compat_r; [lra | lra].
      + apply Qle_lteq; right. field; lra. }
  lra.
Qed.

(** Under asymmetric Mertens hypotheses, the Cauchy convolution series itself is Cauchy! *)
Theorem mertens_asymmetric_conv_cauchy : forall (a b : nat -> Q),
  is_cauchy (partial_sum (fun k => Qabs (a k))) ->
  is_cauchy (partial_sum b) ->
  is_cauchy (partial_sum (conv a b)).
Proof.
  intros a b Ha_abs Hb eps Heps.
  pose (Ha := abs_cauchy_to_cauchy a Ha_abs).
  pose (AB := cauchy_mul (series_limit a Ha) (series_limit b Hb)).
  assert (Heps3 : 0 < eps * (1 # 3)) by lra.
  destruct (mertens_asymmetric_diff_vanish a b Ha_abs Hb (eps * (1 # 3)) Heps3) as [N1 HN1].
  destruct (cs_cauchy AB (eps * (1 # 3)) Heps3) as [N2 HN2].
  exists (Nat.max N1 N2). intros m n Hm Hn.
  pose proof (HN1 m ltac:(lia)) as Hm1.
  pose proof (HN1 n ltac:(lia)) as Hn1.
  pose proof (HN2 m n ltac:(lia) ltac:(lia)) as Hmn2.
  change (cs_seq AB m) with (partial_sum a m * partial_sum b m) in Hmn2.
  change (cs_seq AB n) with (partial_sum a n * partial_sum b n) in Hmn2.
  set (Cm := partial_sum (conv a b) m) in *.
  set (Cn := partial_sum (conv a b) n) in *.
  set (Pm := partial_sum a m * partial_sum b m) in *.
  set (Pn := partial_sum a n * partial_sum b n) in *.
  assert (Hdec : Cm - Cn == - (Pm - Cm) + ((Pm - Pn) + (Pn - Cn))) by ring.
  rewrite (Qabs_wd _ _ Hdec).
  eapply Qle_lt_trans; [apply Qabs_triangle |].
  rewrite Qabs_opp.
  assert (Htri2 : Qabs ((Pm - Pn) + (Pn - Cn)) <= Qabs (Pm - Pn) + Qabs (Pn - Cn))
    by apply Qabs_triangle.
  lra.
Qed.

(** ★★ FULL ASYMMETRIC MERTENS' THEOREM (0 axioms):
      If sum |a_k| is Cauchy and sum b_k is Cauchy, then sum (conv a b)_n converges
      to (sum a_k) * (sum b_k). *)
Theorem mertens_asymmetric_0ax : forall (a b : nat -> Q)
    (Ha_abs : is_cauchy (partial_sum (fun k => Qabs (a k))))
    (Hb : is_cauchy (partial_sum b)),
  series_limit (conv a b) (mertens_asymmetric_conv_cauchy a b Ha_abs Hb)
  ~~ cauchy_mul (series_limit a (abs_cauchy_to_cauchy a Ha_abs)) (series_limit b Hb).
Proof.
  intros a b Ha_abs Hb eps Heps.
  destruct (mertens_asymmetric_diff_vanish a b Ha_abs Hb eps Heps) as [N HN].
  exists N. intros n Hn.
  change (cs_seq (series_limit (conv a b) _) n) with (partial_sum (conv a b) n).
  change (cs_seq (cauchy_mul (series_limit a _) (series_limit b Hb)) n)
    with (partial_sum a n * partial_sum b n).
  assert (Hopp : partial_sum (conv a b) n - partial_sum a n * partial_sum b n
                 == - (partial_sum a n * partial_sum b n - partial_sum (conv a b) n)) by ring.
  rewrite (Qabs_wd _ _ Hopp), Qabs_opp.
  apply HN. exact Hn.
Qed.

(* ================================================================== *)
(** ** 2. Two-sided signed logarithm on |x| < 1 and functional eq.     *)
(* ================================================================== *)

Lemma abs_eval_terms_signed : forall (a : FPS) (z : Q) (k : nat),
  Qabs (eval_terms a z k) == Qabs (a k) * Qpow (Qabs z) k.
Proof.
  intros a z k. unfold eval_terms. rewrite Qabs_Qmult, Qabs_Qpow. reflexivity.
Qed.

Lemma eval_terms_cauchy_signed_le1 : forall (a : FPS) (z : Q),
  Qabs z < 1 -> (forall n, Qabs (a n) <= 1) ->
  is_cauchy (partial_sum (eval_terms a z)).
Proof.
  intros a z Hz Hb.
  apply (absolute_convergence (eval_terms a z) (fun n => Qpow (Qabs z) n)).
  - intro n. rewrite abs_eval_terms_signed.
    rewrite <- (Qmult_1_l (Qpow (Qabs z) n)) at 2.
    apply Qmult_le_compat_r; [apply Hb | apply Qpow_nonneg; apply Qabs_nonneg].
  - apply geometric_series_cauchy; [apply Qabs_nonneg | exact Hz].
Qed.

Lemma abs_conv_signed_eval_cauchy : forall (a : FPS) (z : Q),
  abs_conv a (Qabs z) -> is_cauchy (partial_sum (eval_terms a z)).
Proof.
  intros a z Hac.
  apply (absolute_convergence (eval_terms a z) (fun n => Qabs (a n) * Qpow (Qabs z) n)).
  - intro n. rewrite abs_eval_terms_signed. apply Qle_refl.
  - exact Hac.
Qed.

Lemma eval_mul_signed : forall (a b : FPS) (z : Q)
    (HAa : abs_conv a (Qabs z))
    (H : is_cauchy (partial_sum (eval_terms (fps_mul a b) z)))
    (Ha : is_cauchy (partial_sum (eval_terms a z)))
    (Hb : is_cauchy (partial_sum (eval_terms b z))),
  eval (fps_mul a b) z H ~~ cauchy_mul (eval a z Ha) (eval b z Hb).
Proof.
  intros a b z HAa H Ha Hb.
  assert (HAa' : is_cauchy (partial_sum (fun k => Qabs (eval_terms a z k)))).
  { apply (is_cauchy_ext (partial_sum (fun n => Qabs (a n) * Qpow (Qabs z) n))).
    - intro n. apply partial_sum_ext_le. intros k _. symmetry. apply abs_eval_terms_signed.
    - exact HAa. }
  pose (Hconv := mertens_asymmetric_conv_cauchy (eval_terms a z) (eval_terms b z) HAa' Hb).
  unfold eval.
  eapply cauchy_equiv_trans.
  - apply (series_limit_wd (eval_terms (fps_mul a b) z)
             (conv (eval_terms a z) (eval_terms b z)) H Hconv).
    intro n. apply eval_terms_mul.
  - eapply cauchy_equiv_trans.
    + exact (mertens_asymmetric_0ax (eval_terms a z) (eval_terms b z) HAa' Hb).
    + apply cauchy_mul_compat; [apply series_limit_wd; intro; reflexivity | apply cauchy_equiv_refl].
Qed.

Lemma eval_one_signed : forall (z : Q)
    (H1 : is_cauchy (partial_sum (eval_terms fps_one z))),
  eval fps_one z H1 ~~ cauchy_one.
Proof.
  intros z H1. apply cs_eq_equiv. intro n.
  change (cs_seq (eval fps_one z H1) n) with (partial_sum (eval_terms fps_one z) n).
  change (cs_seq cauchy_one n) with 1.
  induction n as [| m IH].
  - cbn [partial_sum]. unfold eval_terms. cbn [fps_one Qpow]. ring.
  - cbn [partial_sum]. rewrite IH. unfold eval_terms. cbn [fps_one]. ring.
Qed.

Lemma eval_pow_signed : forall (g : FPS) (z : Q),
  Qabs z < 1 ->
  forall (HAg : abs_conv g (Qabs z))
         (Hg : is_cauchy (partial_sum (eval_terms g z)))
         (k : nat)
         (Hk : is_cauchy (partial_sum (eval_terms (fps_pow g k) z))),
  eval (fps_pow g k) z Hk ~~ cauchy_pow (eval g z Hg) k.
Proof.
  intros g z Hz HAg Hg k. induction k as [| k IH]; intro Hk.
  - apply eval_one_signed.
  - assert (HAk : abs_conv (fps_pow g k) (Qabs z))
      by (apply abs_conv_pow; [apply Qabs_nonneg | exact Hz | exact HAg]).
    assert (Hk' : is_cauchy (partial_sum (eval_terms (fps_pow g k) z)))
      by (apply abs_conv_signed_eval_cauchy; exact HAk).
    eapply cauchy_equiv_trans.
    + exact (eval_mul_signed g (fps_pow g k) z HAg Hk Hg Hk').
    + apply cauchy_mul_compat; [apply cauchy_equiv_refl | exact (IH Hk')].
Qed.

(** Two-sided geometric series limit: sum_{n>=0} z^n ~~ 1 / (1 - z) for ALL |z| < 1. *)
Lemma eval_geom_signed_value : forall (z : Q) (Hz : Qabs z < 1)
    (Hg : is_cauchy (partial_sum (eval_terms geom_fps z))),
  eval geom_fps z Hg ~~ cauchy_const (/ (1 - z)).
Proof.
  intros z Hz Hg eps Heps.
  assert (Hz_bounds : - (1) < z /\ z < 1).
  { apply Qabs_Qlt_condition in Hz. lra. }
  assert (H1z : 0 < 1 - z) by lra.
  assert (Heps' : 0 < (1 - z) * eps) by (apply Qmult_lt_0_compat; assumption).
  destruct (Qpow_limit_zero (Qabs z) (Qabs_nonneg z) Hz _ Heps') as [N HN].
  exists N. intros n Hn.
  change (cs_seq (eval geom_fps z Hg) n) with (partial_sum (eval_terms geom_fps z) n).
  change (cs_seq (cauchy_const (/ (1 - z))) n) with (/ (1 - z)).
  assert (Hps : partial_sum (eval_terms geom_fps z) n == partial_sum (fun k => Qpow z k) n).
  { apply partial_sum_ext_le. intros k _. unfold eval_terms, geom_fps. ring. }
  rewrite Hps.
  pose proof (geometric_sum_identity z n) as HI.
  set (s := partial_sum (fun k => Qpow z k) n) in *.
  assert (HE : s - / (1 - z) == - (Qpow z (S n) * / (1 - z))).
  { assert (Hs : s == (1 - Qpow z (S n)) * / (1 - z)) by (rewrite <- HI; field; lra).
    rewrite Hs. ring. }
  rewrite (Qabs_wd _ _ HE), Qabs_opp, Qabs_Qmult, Qabs_Qpow.
  rewrite (Qabs_pos (/ (1 - z))) by (apply Qlt_le_weak; apply Qinv_lt_0_compat; exact H1z).
  specialize (HN (S n) ltac:(lia)).
  apply (Qmult_lt_r _ _ (1 - z) H1z).
  assert (HF : Qpow (Qabs z) (S n) * / (1 - z) * (1 - z) == Qpow (Qabs z) (S n)) by (field; lra).
  rewrite HF. lra.
Qed.

(** Two-sided logarithmic series -ln(1 - z) = sum_{m>=1} z^m / m for ALL |z| < 1. *)
Lemma ln_signed_cauchy : forall z : Q,
  Qabs z < 1 -> is_cauchy (log_series_partial z).
Proof.
  intros z Hz. unfold log_series_partial.
  apply (absolute_convergence (fun m => log_series_term z (S m))
                              (fun n => Qpow (Qabs z) n)).
  - intro n. unfold log_series_term.
    unfold Qdiv. rewrite Qabs_Qmult, Qabs_Qpow.
    assert (HSn : 0 < inject_Z (Z.of_nat (S n)))
      by (change (0:Q) with (inject_Z 0); rewrite <- Zlt_Qlt; lia).
    rewrite (Qabs_pos (/ inject_Z (Z.of_nat (S n))))
      by (apply Qlt_le_weak; apply Qinv_lt_0_compat; exact HSn).
    apply Qle_trans with (Qpow (Qabs z) (S n) * 1).
    + rewrite (Qmult_comm (Qpow (Qabs z) (S n)) _), (Qmult_comm (Qpow (Qabs z) (S n)) 1).
      apply Qmult_le_compat_r; [| apply Qpow_nonneg; apply Qabs_nonneg].
      apply (Qmult_le_l _ _ (inject_Z (Z.of_nat (S n))) HSn).
      rewrite Qmult_inv_r by lra.
      assert (H1 : 1 <= inject_Z (Z.of_nat (S n)))
        by (change (1:Q) with (inject_Z 1); rewrite <- Zle_Qle; lia).
      lra.
    + rewrite Qmult_1_r. apply Qpow_monotone_dec; [apply Qabs_nonneg | lra].
  - apply geometric_series_cauchy; [apply Qabs_nonneg | exact Hz].
Qed.

Definition ln_signed (z : Q) (Hz : Qabs z < 1) : CauchySeq :=
  series_limit (fun m => log_series_term z (S m)) (ln_signed_cauchy z Hz).

Lemma ln_signed_agrees_with_ln_proc : forall (z : Q) (Hz0 : 0 <= z) (Hz1 : z < 1)
    (Hz : Qabs z < 1),
  ln_signed z Hz ~~ ln_proc z Hz0 Hz1.
Proof.
  intros z Hz0 Hz1 Hz. apply cs_eq_equiv. intro n. reflexivity.
Qed.

Lemma eval_log1m_signed : forall (z : Q) (Hz : Qabs z < 1)
    (Hg : is_cauchy (partial_sum (eval_terms log1m_fps z))),
  eval log1m_fps z Hg ~~ ln_signed z Hz.
Proof.
  intros z Hz Hg eps Heps.
  destruct (Hg eps Heps) as [N HN].
  exists N. intros n Hn.
  change (cs_seq (eval log1m_fps z Hg) n) with (partial_sum (eval_terms log1m_fps z) n).
  change (cs_seq (ln_signed z Hz) n) with (log_series_partial z n).
  rewrite <- (eval_log1m_shift z n).
  apply HN; lia.
Qed.

Lemma ln_signed_stage_abs_bound : forall (z : Q) (Hz : Qabs z < 1) (n : nat),
  Qabs (cs_seq (ln_signed z Hz) n) <= / (1 - Qabs z).
Proof.
  intros z Hz n.
  change (cs_seq (ln_signed z Hz) n) with (log_series_partial z n).
  rewrite <- (eval_log1m_shift z n).
  eapply Qle_trans; [apply partial_sum_abs_le |].
  apply Qle_trans with (partial_sum (eval_terms log1m_fps (Qabs z)) (S n)).
  - apply partial_sum_monotone. intro k.
    rewrite abs_eval_terms_signed.
    rewrite (Qabs_pos (log1m_fps k) (log1m_nonneg k)).
    unfold eval_terms. apply Qle_refl.
  - apply sigma_bound; [apply Qabs_nonneg | exact Hz].
Qed.

(** ★★ TWO-SIDED ANALYTIC BRIDGE (closing XVI-П2):
      exp_R (ln_signed z) ~~ 1 / (1 - z) for EVERY rational z with |z| < 1! *)
Theorem exp_R_ln_signed_is_inv_1mz : forall (z : Q) (Hz : Qabs z < 1),
  exp_R (ln_signed z Hz) ~~ cauchy_const (/ (1 - z)).
Proof.
  intros z Hz.
  set (r := Qabs z).
  assert (Hr0 : 0 <= r) by apply Qabs_nonneg.
  assert (Hr1 : r < 1) by exact Hz.
  assert (HAlog : abs_conv log1m_fps r) by (apply abs_conv_log1m; assumption).
  assert (Hg : is_cauchy (partial_sum (eval_terms log1m_fps z)))
    by (apply abs_conv_signed_eval_cauchy; exact HAlog).
  assert (Hk : forall k, is_cauchy (partial_sum (eval_terms (fps_pow log1m_fps k) z))).
  { intro k. apply abs_conv_signed_eval_cauchy.
    apply abs_conv_pow; [exact Hr0 | exact Hr1 | exact HAlog]. }
  assert (Hc : is_cauchy (partial_sum (eval_terms (fps_compose exp_fps log1m_fps) z))).
  { apply (eval_terms_cauchy_signed_le1 (fps_compose exp_fps log1m_fps) z Hz).
    intro m. rewrite (compose_exp_log1m_is_geom m). apply geom_coeff_le1. }
  assert (Hgeom : is_cauchy (partial_sum (eval_terms geom_fps z)))
    by (apply eval_terms_cauchy_signed_le1; [exact Hz | exact geom_coeff_le1]).
  eapply cauchy_equiv_trans with (eval (fps_compose exp_fps log1m_fps) z Hc).
  - (* Tannery bridge on |z| < 1 *)
    set (aT := fun k n =>
      / Qfact k * Qabs (Qpow (cs_seq (ln_signed z Hz) n) k
                        - partial_sum (eval_terms (fps_pow log1m_fps k) z) n)).
    set (MT := lnmul_MT r).
    assert (Hnn : forall k n, 0 <= aT k n).
    { intros k n. unfold aT. apply Qmult_le_0_compat.
      - apply Qlt_le_weak; apply Qinv_lt_0_compat; apply Qfact_pos.
      - apply Qabs_nonneg. }
    assert (Hdom : forall k n, aT k n <= MT k).
    { intros k n. unfold aT, MT, lnmul_MT.
      assert (Hinv : 0 < / Qfact k) by (apply Qinv_lt_0_compat; apply Qfact_pos).
      apply (Qmult_le_l _ _ (/ Qfact k) Hinv).
      eapply Qle_trans; [apply Qabs_sub_le |].
      rewrite Qabs_Qpow.
      assert (Hs1 : Qpow (Qabs (cs_seq (ln_signed z Hz) n)) k <= Qpow (/ (1 - r)) k).
      { apply Qpow_le_compat; [apply Qabs_nonneg | apply ln_signed_stage_abs_bound]. }
      assert (Hs2 : Qabs (partial_sum (eval_terms (fps_pow log1m_fps k) z) n)
                    <= Qpow (/ (1 - r)) k).
      { eapply Qle_trans; [apply partial_sum_abs_le |].
        apply Qle_trans with (partial_sum (eval_terms (fps_pow log1m_fps k) r) n).
        - apply partial_sum_monotone. intro m.
          rewrite abs_eval_terms_signed.
          rewrite (Qabs_pos (fps_pow log1m_fps k m)
                     (fps_pow_nonneg log1m_fps log1m_nonneg k m)).
          unfold eval_terms, r. apply Qle_refl.
        - apply Qle_trans with (Qpow (partial_sum (eval_terms log1m_fps r) n) k).
          + exact (P_le_sigma_pow log1m_fps log1m_nonneg r Hr0 k n).
          + apply Qpow_le_compat.
            * apply partial_sum_nonneg; exact (eval_terms_nonneg log1m_fps r Hr0 log1m_nonneg).
            * apply sigma_bound; [exact Hr0 | exact Hr1]. }
      lra. }
    assert (HM : is_cauchy (partial_sum MT)).
    { pose (W := cauchy_mul (cauchy_const 2) (exp_limit (/ (1 - r)))).
      apply (is_cauchy_ext (cs_seq W) (partial_sum MT)).
      - intro n. change (cs_seq W n) with (2 * partial_sum (exp_term (/ (1 - r))) n).
        rewrite <- (partial_sum_scale 2 (exp_term (/ (1 - r))) n).
        apply partial_sum_ext_le. intros k _. unfold MT, lnmul_MT, exp_term. ring.
      - apply cs_cauchy. }
    assert (Hconv : forall k eps0, 0 < eps0 ->
              exists Nk, forall n, (Nk <= n)%nat -> aT k n < eps0).
    { intros k eps0 Heps0.
      assert (HAB : cauchy_pow (ln_signed z Hz) k ~~ eval (fps_pow log1m_fps k) z (Hk k)).
      { eapply cauchy_equiv_trans.
        - apply cauchy_pow_compat. apply cauchy_equiv_sym. exact (eval_log1m_signed z Hz Hg).
        - apply cauchy_equiv_sym. exact (eval_pow_signed log1m_fps z Hz HAlog Hg k (Hk k)). }
      assert (Hfk : 0 < eps0 * Qfact k)
        by (apply Qmult_lt_0_compat; [exact Heps0 | apply Qfact_pos]).
      destruct (HAB (eps0 * Qfact k) Hfk) as [Nk HNk].
      exists Nk. intros n Hn. unfold aT.
      assert (Heqd : Qpow (cs_seq (ln_signed z Hz) n) k
                     - partial_sum (eval_terms (fps_pow log1m_fps k) z) n
                     == cs_seq (cauchy_pow (ln_signed z Hz) k) n
                        - cs_seq (eval (fps_pow log1m_fps k) z (Hk k)) n).
      { rewrite (cs_seq_cauchy_pow (ln_signed z Hz) k n). reflexivity. }
      rewrite Heqd.
      assert (Hsimp : eps0 == / Qfact k * (eps0 * Qfact k)) by (field; apply Qfact_nonzero).
      rewrite Hsimp.
      apply Qmult_lt_l; [apply Qinv_lt_0_compat; apply Qfact_pos | apply HNk; exact Hn]. }
    intros eps Heps.
    destruct (tannery aT MT Hnn Hdom HM Hconv eps Heps) as [N HN].
    exists N. intros n Hn.
    assert (HD : cs_seq (exp_R (ln_signed z Hz)) n
                 - cs_seq (eval (fps_compose exp_fps log1m_fps) z Hc) n
                 == partial_sum (fun k => / Qfact k *
                      (Qpow (cs_seq (ln_signed z Hz) n) k
                       - partial_sum (eval_terms (fps_pow log1m_fps k) z) n)) n).
    { assert (HL : cs_seq (exp_R (ln_signed z Hz)) n
                   == partial_sum (exp_term (cs_seq (ln_signed z Hz) n)) n)
        by apply exp_R_stage.
      assert (HR : cs_seq (eval (fps_compose exp_fps log1m_fps) z Hc) n
                   == partial_sum (fun k => exp_fps k *
                        partial_sum (eval_terms (fps_pow log1m_fps k) z) n) n).
      { change (cs_seq (eval (fps_compose exp_fps log1m_fps) z Hc) n)
          with (partial_sum (eval_terms (fps_compose exp_fps log1m_fps) z) n).
        apply eval_compose_swap. reflexivity. }
      rewrite HL, HR, <- partial_sum_minus.
      apply partial_sum_ext_le. intros k _. unfold exp_term, exp_fps. ring. }
    rewrite (Qabs_wd _ _ HD).
    eapply Qle_lt_trans; [apply partial_sum_abs_le |].
    apply Qle_lt_trans with (partial_sum (fun k => aT k n) n).
    + apply partial_sum_monotone. intro k. unfold aT. rewrite Qabs_Qmult.
      rewrite (Qabs_pos (/ Qfact k))
        by (apply Qlt_le_weak; apply Qinv_lt_0_compat; apply Qfact_pos).
      apply Qle_refl.
    + apply HN. exact Hn.
  - eapply cauchy_equiv_trans.
    + apply (eval_congr (fps_compose exp_fps log1m_fps) geom_fps z Hc Hgeom).
      exact compose_exp_log1m_is_geom.
    + apply eval_geom_signed_value. exact Hz.
Qed.

(** ★★ TWO-SIDED FUNCTIONAL EQUATION OF THE LOGARITHM on |x| < 1, |y| < 1:
      L(x) + L(y) ~~ L(x + y - x*y), valid for negative as well as positive arguments! *)
Theorem ln_mul_two_sided : forall (x y : Q)
    (Hx : Qabs x < 1) (Hy : Qabs y < 1) (Hxy : Qabs (x + y - x * y) < 1),
  cauchy_add (ln_signed x Hx) (ln_signed y Hy) ~~ ln_signed (x + y - x * y) Hxy.
Proof.
  intros x y Hx Hy Hxy.
  apply exp_R_inj.
  eapply cauchy_equiv_trans; [apply exp_R_add |].
  eapply cauchy_equiv_trans.
  - apply cauchy_mul_compat;
      [apply exp_R_ln_signed_is_inv_1mz | apply exp_R_ln_signed_is_inv_1mz].
  - eapply cauchy_equiv_trans.
    + apply cauchy_equiv_sym. apply cauchy_const_mul.
    + eapply cauchy_equiv_trans.
      * apply (cauchy_const_wd _ (/ (1 - (x + y - x * y)))).
        assert (Hxb : - (1) < x /\ x < 1) by (apply Qabs_Qlt_condition in Hx; lra).
        assert (Hyb : - (1) < y /\ y < 1) by (apply Qabs_Qlt_condition in Hy; lra).
        assert (Hxyb : - (1) < x + y - x * y /\ x + y - x * y < 1)
          by (apply Qabs_Qlt_condition in Hxy; lra).
        field; lra.
      * apply cauchy_equiv_sym. apply exp_R_ln_signed_is_inv_1mz.
Qed.

Lemma ln_signed_zero : forall Hz : Qabs 0 < 1,
  ln_signed 0 Hz ~~ cauchy_const 0.
Proof.
  intro Hz. apply exp_R_inj.
  eapply cauchy_equiv_trans; [apply exp_R_ln_signed_is_inv_1mz |].
  eapply cauchy_equiv_trans; [| apply cauchy_equiv_sym; apply exp_R_zero].
  eapply cauchy_equiv_trans; [apply (cauchy_const_wd _ 1); field |].
  apply cs_eq_equiv; intro; reflexivity.
Qed.

(** Dual cancellation across 0: for |x| < 1 with |-x / (1 - x)| < 1 (i.e. x > -1 and x < 1/2),
    L(x) + L(-x / (1 - x)) ~~ 0, directly pairing a positive argument with a negative one! *)
Corollary ln_signed_dual_cancel : forall (x : Q)
    (Hx : Qabs x < 1) (Hdual : Qabs (- x / (1 - x)) < 1),
  cauchy_add (ln_signed x Hx) (ln_signed (- x / (1 - x)) Hdual) ~~ cauchy_const 0.
Proof.
  intros x Hx Hdual.
  assert (Hxb : - (1) < x /\ x < 1) by (apply Qabs_Qlt_condition in Hx; lra).
  assert (Hz0 : Qabs (x + (- x / (1 - x)) - x * (- x / (1 - x))) < 1).
  { assert (HE : x + (- x / (1 - x)) - x * (- x / (1 - x)) == 0) by (field; lra).
    rewrite (Qabs_wd _ _ HE). vm_compute. reflexivity. }
  eapply cauchy_equiv_trans; [apply (ln_mul_two_sided x (- x / (1 - x)) Hx Hdual Hz0) |].
  apply exp_R_inj.
  eapply cauchy_equiv_trans; [apply exp_R_ln_signed_is_inv_1mz |].
  eapply cauchy_equiv_trans; [| apply cauchy_equiv_sym; apply exp_R_zero].
  eapply cauchy_equiv_trans; [apply (cauchy_const_wd _ 1); (field; lra) |].
  apply cs_eq_equiv; intro; reflexivity.
Qed.

(* ================================================================== *)
(** ** 3. Total rational logarithm ln_Q and uniform Lipschitz bound     *)
(* ================================================================== *)

Lemma inv_above_one_in_unit : forall r : Q,
  1 <= r -> 0 <= 1 - / r /\ 1 - / r < 1.
Proof.
  intros r Hr.
  assert (Hi0 : 0 < / r) by (apply Qinv_lt_0_compat; lra).
  assert (Hi1 : / r <= 1).
  { apply (Qmult_le_r _ _ r ltac:(lra)).
    assert (HE : / r * r == 1) by (field; lra). lra. }
  split; lra.
Qed.

Lemma sub_below_one_in_unit : forall r : Q,
  0 < r -> r < 1 -> 0 <= 1 - r /\ 1 - r < 1.
Proof. intros r Hr0 Hr1. split; lra. Qed.

(** Total rational logarithm Q -> CauchySeq (0 on non-positive rationals). *)
Definition ln_Q (r : Q) : CauchySeq :=
  match Qlt_le_dec 0 r with
  | left Hr =>
      match Qlt_le_dec r 1 with
      | left Hr1 =>
          cauchy_neg (ln_proc (1 - r)
            (proj1 (sub_below_one_in_unit r Hr Hr1))
            (proj2 (sub_below_one_in_unit r Hr Hr1)))
      | right Hr1 =>
          ln_proc (1 - / r)
            (proj1 (inv_above_one_in_unit r Hr1))
            (proj2 (inv_above_one_in_unit r Hr1))
      end
  | right _ => cauchy_const 0
  end.

Theorem exp_R_ln_Q : forall r : Q,
  0 < r -> exp_R (ln_Q r) ~~ cauchy_const r.
Proof.
  intros r Hr. unfold ln_Q.
  destruct (Qlt_le_dec 0 r) as [Hr' | Hnr]; [| lra].
  destruct (Qlt_le_dec r 1) as [Hr1 | Hr1].
  - set (P := ln_proc (1 - r)
                (proj1 (sub_below_one_in_unit r Hr' Hr1))
                (proj2 (sub_below_one_in_unit r Hr' Hr1))).
    assert (HP : exp_R P ~~ cauchy_const (/ r)).
    { unfold P. eapply cauchy_equiv_trans; [apply exp_R_ln_proc_is_geom |].
      eapply cauchy_equiv_trans; [apply geometric_limit_value |].
      apply cauchy_const_wd. field; lra. }
    assert (H1 : cauchy_mul (cauchy_const (/ r)) (exp_R (cauchy_neg P)) ~~ cauchy_one).
    { eapply cauchy_equiv_trans; [| apply (exp_R_neg P)].
      apply cauchy_mul_compat; [apply cauchy_equiv_sym; exact HP | apply cauchy_equiv_refl]. }
    assert (Hi : 0 < / r) by (apply Qinv_lt_0_compat; exact Hr).
    intros eps Heps.
    destruct (H1 (/ r * eps) ltac:(apply Qmult_lt_0_compat; assumption)) as [N HN].
    exists N. intros n Hn. specialize (HN n Hn).
    change (Qabs (/ r * cs_seq (exp_R (cauchy_neg P)) n - 1) < / r * eps) in HN.
    change (Qabs (cs_seq (exp_R (cauchy_neg P)) n - r) < eps).
    set (v := cs_seq (exp_R (cauchy_neg P)) n) in *.
    assert (HE : / r * v - 1 == / r * (v - r)) by (field; lra).
    rewrite (Qabs_wd _ _ HE), Qabs_Qmult, (Qabs_pos (/ r)) in HN by lra.
    apply (Qmult_lt_l _ _ (/ r) Hi). exact HN.
  - eapply cauchy_equiv_trans; [apply exp_R_ln_proc_is_geom |].
    eapply cauchy_equiv_trans; [apply geometric_limit_value |].
    apply cauchy_const_wd.
    assert (HF : 1 - (1 - / r) == / r) by ring.
    rewrite HF, Qinv_involutive. reflexivity.
Qed.

Lemma log_series_partial_zero : forall n : nat, log_series_partial 0 n == 0.
Proof.
  induction n as [| n IH].
  - unfold log_series_partial; cbn [partial_sum log_series_term Qpow]; unfold Qdiv; ring.
  - rewrite log_series_partial_step, IH.
    unfold log_series_term; cbn [Qpow]; unfold Qdiv; ring.
Qed.

(** Termwise Lipschitz of log_series_term: |(z1^{m+1} - z2^{m+1}) / (m+1)| <= rho^m |z1 - z2|. *)
Lemma log_series_term_lipschitz : forall (z1 z2 rho : Q) (m : nat),
  0 <= z1 -> z1 <= rho -> 0 <= z2 -> z2 <= rho ->
  Qabs (log_series_term z1 (S m) - log_series_term z2 (S m))
  <= Qpow rho m * Qabs (z1 - z2).
Proof.
  intros z1 z2 rho m Hz10 Hz1r Hz20 Hz2r.
  assert (Hz1abs : Qabs z1 <= rho) by (rewrite (Qabs_pos z1 Hz10); exact Hz1r).
  assert (Hz2abs : Qabs z2 <= rho) by (rewrite (Qabs_pos z2 Hz20); exact Hz2r).
  assert (HSm : 0 < inject_Z (Z.of_nat (S m)))
    by (change (0:Q) with (inject_Z 0); rewrite <- Zlt_Qlt; lia).
  unfold log_series_term, Qdiv.
  assert (HE : Qpow z1 (S m) * / inject_Z (Z.of_nat (S m))
               - Qpow z2 (S m) * / inject_Z (Z.of_nat (S m))
               == (Qpow z1 (S m) - Qpow z2 (S m)) * / inject_Z (Z.of_nat (S m))) by ring.
  rewrite (Qabs_wd _ _ HE), Qabs_Qmult.
  rewrite (Qabs_pos (/ inject_Z (Z.of_nat (S m))))
    by (apply Qlt_le_weak; apply Qinv_lt_0_compat; exact HSm).
  eapply Qle_trans.
  - apply Qmult_le_compat_r.
    + exact (Qpow_diff_bound z1 z2 rho m Hz1abs Hz2abs).
    + apply Qlt_le_weak; apply Qinv_lt_0_compat; exact HSm.
  - apply Qle_lteq; right. field; lra.
Qed.

(** Partial-sum Lipschitz of log_series_partial on [0, rho] subset [0, 1):
    |L_n(z1) - L_n(z2)| <= (1 / (1 - rho)) * |z1 - z2| for EVERY stage n! *)
Lemma log_series_partial_lipschitz : forall (z1 z2 rho : Q) (n : nat),
  0 <= z1 -> z1 <= rho -> 0 <= z2 -> z2 <= rho -> rho < 1 ->
  Qabs (log_series_partial z1 n - log_series_partial z2 n)
  <= / (1 - rho) * Qabs (z1 - z2).
Proof.
  intros z1 z2 rho n Hz10 Hz1r Hz20 Hz2r Hrho1.
  assert (Hrho0 : 0 <= rho) by lra.
  unfold log_series_partial.
  rewrite <- partial_sum_minus.
  eapply Qle_trans; [apply partial_sum_abs_le |].
  apply Qle_trans with (partial_sum (fun m => Qpow rho m * Qabs (z1 - z2)) n).
  - apply partial_sum_monotone. intro m.
    apply log_series_term_lipschitz; assumption.
  - rewrite partial_sum_scale_r.
    apply Qmult_le_compat_r; [| apply Qabs_nonneg].
    apply geometric_partial_sum_bound; assumption.
Qed.

(** Uniform tail bound for log_series_partial on [0, rho]:
    for z in [0, rho], |L_m(z) - L_n(z)| <= |G_m(rho) - G_n(rho)|. *)
Lemma log_series_partial_uniform_tail : forall (z rho : Q) (m n : nat),
  0 <= z -> z <= rho -> rho < 1 ->
  Qabs (log_series_partial z m - log_series_partial z n)
  <= Qabs (partial_sum (fun k => Qpow rho k) m - partial_sum (fun k => Qpow rho k) n).
Proof.
  intros z rho m n Hz0 Hzr Hrho1.
  assert (Hrho0 : 0 <= rho) by lra.
  assert (Hstep : forall a b, (a <= b)%nat ->
            0 <= log_series_partial z b - log_series_partial z a /\
            log_series_partial z b - log_series_partial z a
            <= partial_sum (fun k => Qpow rho k) b - partial_sum (fun k => Qpow rho k) a).
  { intros a b Hab. induction Hab as [| b Hab [IH1 IH2]].
    - split; lra.
    - rewrite (log_series_partial_step z b).
      change (partial_sum (fun k => Qpow rho k) (S b))
        with (partial_sum (fun k => Qpow rho k) b + Qpow rho (S b)).
      assert (Ht0 : 0 <= log_series_term z (S (S b)))
        by (apply log_series_term_nonneg; exact Hz0).
      assert (Htle : log_series_term z (S (S b)) <= Qpow rho (S b)).
      { apply Qle_trans with (Qpow z (S (S b))).
        - apply log_series_term_le_power; [exact Hz0 | lra | lia].
        - apply Qle_trans with (Qpow z (S b)).
          + apply Qpow_monotone_dec; [exact Hz0 | lra].
          + apply Qpow_le_compat; [exact Hz0 | exact Hzr]. }
      split; lra. }
  destruct (Nat.le_ge_cases n m) as [Hnm | Hmn].
  - destruct (Hstep n m Hnm) as [H1 H2].
    assert (Hg0 : 0 <= partial_sum (fun k => Qpow rho k) m - partial_sum (fun k => Qpow rho k) n)
      by lra.
    rewrite (Qabs_pos _ H1), (Qabs_pos _ Hg0). exact H2.
  - destruct (Hstep m n Hmn) as [H1 H2].
    assert (Hg0 : 0 <= partial_sum (fun k => Qpow rho k) n - partial_sum (fun k => Qpow rho k) m)
      by lra.
    assert (E1 : log_series_partial z m - log_series_partial z n
                 == - (log_series_partial z n - log_series_partial z m)) by ring.
    assert (E2 : partial_sum (fun k => Qpow rho k) m - partial_sum (fun k => Qpow rho k) n
                 == - (partial_sum (fun k => Qpow rho k) n - partial_sum (fun k => Qpow rho k) m)) by ring.
    rewrite (Qabs_wd _ _ E1), (Qabs_wd _ _ E2), !Qabs_opp.
    rewrite (Qabs_pos _ H1), (Qabs_pos _ Hg0). exact H2.
Qed.

(** Compact-interval parameter rho(q, M) := 1 - q / (2 * (1 + q) * M) in (1/2, 1)
    dominates BOTH 1 - r (for q <= r < 1) and 1 - 1/r (for 1 <= r <= M) when 0 < q and 1 < M! *)
Definition ln_compact_delta (q M : Q) : Q :=
  q * / (2 * (1 + q) * M).

Definition ln_compact_rho (q M : Q) : Q :=
  1 - ln_compact_delta q M.

Lemma ln_compact_rho_props : forall q M : Q,
  0 < q -> 1 < M ->
  0 < ln_compact_delta q M /\
  0 <= ln_compact_rho q M /\
  ln_compact_rho q M < 1 /\
  (forall r, q <= r -> r < 1 -> 1 - r <= ln_compact_rho q M) /\
  (forall r, 1 <= r -> r <= M -> 1 - / r <= ln_compact_rho q M).
Proof.
  intros q M Hq HM.
  set (D := 2 * (1 + q) * M).
  assert (HD_gt2 : 2 < D).
  { unfold D.
    assert (H1q : 1 < 1 + q) by lra.
    assert (H2q : 2 < 2 * (1 + q)) by lra.
    assert (Hp : 2 * 1 < (2 * (1 + q)) * M).
    { apply Qlt_trans with (2 * (1 + q) * 1); [lra |].
      apply Qmult_lt_l; lra. }
    lra. }
  assert (HD0 : 0 < D) by lra.
  assert (Hdel0 : 0 < ln_compact_delta q M).
  { unfold ln_compact_delta; fold D.
    apply Qmult_lt_0_compat; [exact Hq | apply Qinv_lt_0_compat; exact HD0]. }
  assert (Hdel_lt_q : ln_compact_delta q M < q).
  { unfold ln_compact_delta; fold D.
    apply (Qmult_lt_r _ _ D HD0).
    assert (HE : q * / D * D == q) by (field; lra).
    rewrite HE.
    assert (HqD : q * 1 < q * D) by (apply Qmult_lt_l; lra).
    lra. }
  assert (Hdel_lt_invM : ln_compact_delta q M < / M).
  { unfold ln_compact_delta; fold D.
    apply (Qmult_lt_r _ _ D HD0).
    assert (HE1 : q * / D * D == q) by (field; lra).
    assert (HE2 : / M * D == 2 * (1 + q)) by (unfold D; field; lra).
    rewrite HE1, HE2. lra. }
  assert (Hdel_lt1 : ln_compact_delta q M < 1)
    by (assert (HiM : / M < 1) by (apply (Qmult_lt_r _ _ M ltac:(lra));
          assert (E : / M * M == 1) by (field; lra); lra); lra).
  unfold ln_compact_rho.
  split; [exact Hdel0 |].
  split; [lra |].
  split; [lra |].
  split.
  - intros r Hqr Hr1. lra.
  - intros r Hr1 HrM.
    assert (Hinv : / M <= / r).
    { apply (Qmult_le_l _ _ M ltac:(lra)).
      apply (Qmult_le_r _ _ r ltac:(lra)).
      assert (E1 : M * / M * r == r) by (field; lra).
      assert (E2 : M * / r * r == M) by (field; lra).
      lra. }
    lra.
Qed.

(** Uniform stagewise bound, equi-Cauchy tail, and Lipschitz bound across r = 1 for ln_Q on [q, M]! *)
Lemma ln_Q_stage_bound_compact : forall (q M r : Q) (n : nat),
  0 < q -> 1 < M -> q <= r -> r <= M ->
  Qabs (cs_seq (ln_Q r) n) <= / (1 - ln_compact_rho q M).
Proof.
  intros q M r n Hq HM Hqr HrM.
  destruct (ln_compact_rho_props q M Hq HM) as [Hdel [Hrho0 [Hrho1 [Hsub Hinv]]]].
  unfold ln_Q.
  destruct (Qlt_le_dec 0 r) as [Hr0 | Hnr]; [| lra].
  destruct (Qlt_le_dec r 1) as [Hr1 | Hr1].
  - change (cs_seq (cauchy_neg _) n) with (- log_series_partial (1 - r) n).
    rewrite Qabs_opp.
    assert (Hz : log_series_partial 0 n == 0) by apply log_series_partial_zero.
    assert (HE : log_series_partial (1 - r) n == log_series_partial (1 - r) n - log_series_partial 0 n)
      by (rewrite Hz; ring).
    rewrite (Qabs_wd _ _ HE).
    eapply Qle_trans.
    + apply (log_series_partial_lipschitz (1 - r) 0 (ln_compact_rho q M) n);
        [lra | apply Hsub; assumption | lra | exact Hrho0 | exact Hrho1].
    + assert (H1r : Qabs (1 - r - 0) <= 1).
      { rewrite (Qabs_pos (1 - r - 0)) by lra. lra. }
      rewrite <- (Qmult_1_r (/ (1 - ln_compact_rho q M))) at 2.
      rewrite (Qmult_comm (/ (1 - ln_compact_rho q M)) _),
              (Qmult_comm (/ (1 - ln_compact_rho q M)) 1).
      apply Qmult_le_compat_r; [exact H1r | apply Qlt_le_weak; apply Qinv_lt_0_compat; lra].
  - change (cs_seq (ln_proc _ _ _) n) with (log_series_partial (1 - / r) n).
    assert (Hz : log_series_partial 0 n == 0) by apply log_series_partial_zero.
    assert (HE : log_series_partial (1 - / r) n
                 == log_series_partial (1 - / r) n - log_series_partial 0 n)
      by (rewrite Hz; ring).
    rewrite (Qabs_wd _ _ HE).
    destruct (inv_above_one_in_unit r Hr1) as [Hi0 Hi1].
    eapply Qle_trans.
    + apply (log_series_partial_lipschitz (1 - / r) 0 (ln_compact_rho q M) n);
        [exact Hi0 | apply Hinv; assumption | lra | exact Hrho0 | exact Hrho1].
    + assert (H1r : Qabs (1 - / r - 0) <= 1).
      { rewrite (Qabs_pos (1 - / r - 0)) by lra. lra. }
      rewrite <- (Qmult_1_r (/ (1 - ln_compact_rho q M))) at 2.
      rewrite (Qmult_comm (/ (1 - ln_compact_rho q M)) _),
              (Qmult_comm (/ (1 - ln_compact_rho q M)) 1).
      apply Qmult_le_compat_r; [exact H1r | apply Qlt_le_weak; apply Qinv_lt_0_compat; lra].
Qed.

Lemma ln_Q_uniform_tail_compact : forall (q M r : Q) (m n : nat),
  0 < q -> 1 < M -> q <= r -> r <= M ->
  Qabs (cs_seq (ln_Q r) m - cs_seq (ln_Q r) n)
  <= Qabs (partial_sum (fun k => Qpow (ln_compact_rho q M) k) m
           - partial_sum (fun k => Qpow (ln_compact_rho q M) k) n).
Proof.
  intros q M r m n Hq HM Hqr HrM.
  destruct (ln_compact_rho_props q M Hq HM) as [_ [Hrho0 [Hrho1 [Hsub Hinv]]]].
  unfold ln_Q.
  destruct (Qlt_le_dec 0 r) as [Hr0 | Hnr]; [| lra].
  destruct (Qlt_le_dec r 1) as [Hr1 | Hr1].
  - change (cs_seq (cauchy_neg _) m - cs_seq (cauchy_neg _) n)
      with (- log_series_partial (1 - r) m - - log_series_partial (1 - r) n).
    assert (HE : - log_series_partial (1 - r) m - - log_series_partial (1 - r) n
                 == - (log_series_partial (1 - r) m - log_series_partial (1 - r) n)) by ring.
    rewrite (Qabs_wd _ _ HE), Qabs_opp.
    apply log_series_partial_uniform_tail; [lra | apply Hsub; assumption | exact Hrho1].
  - change (cs_seq (ln_proc _ _ _) m - cs_seq (ln_proc _ _ _) n)
      with (log_series_partial (1 - / r) m - log_series_partial (1 - / r) n).
    destruct (inv_above_one_in_unit r Hr1) as [Hi0 _].
    apply log_series_partial_uniform_tail; [exact Hi0 | apply Hinv; assumption | exact Hrho1].
Qed.

(** Uniform stagewise Lipschitz bound across ALL 4 sign regimes around 1:
    |(ln_Q a)_n - (ln_Q b)_n| <= (1 / (1 - rho(q, M))) * |a - b| for ALL a, b in [q, M]! *)
Lemma ln_Q_lipschitz_compact : forall (q M a b : Q) (n : nat),
  0 < q -> 1 < M -> q <= a -> a <= M -> q <= b -> b <= M ->
  Qabs (cs_seq (ln_Q a) n - cs_seq (ln_Q b) n)
  <= / (1 - ln_compact_rho q M) * Qabs (a - b).
Proof.
  intros q M a b n Hq HM Hqa HaM Hqb HbM.
  destruct (ln_compact_rho_props q M Hq HM) as [Hdel [Hrho0 [Hrho1 [Hsub Hinv]]]].
  set (rho := ln_compact_rho q M) in *.
  assert (Hinv_pos : 0 < / (1 - rho)) by (apply Qinv_lt_0_compat; lra).
  assert (Hdiff_inv : forall u v, 1 <= u -> 1 <= v -> Qabs ((1 - / u) - (1 - / v)) <= Qabs (u - v)).
  { intros u v Hu Hv.
    assert (HE : (1 - / u) - (1 - / v) == (u - v) * / (u * v)) by (field; lra).
    rewrite (Qabs_wd _ _ HE), Qabs_Qmult.
    assert (Huv1 : 1 <= u * v).
    { apply Qle_trans with (u * 1); [lra | apply Qmult_le_l; lra]. }
    assert (Hiuv : / (u * v) <= 1).
    { apply (Qmult_le_r _ _ (u * v) ltac:(lra)).
      assert (E : / (u * v) * (u * v) == 1) by (field; lra). lra. }
    rewrite (Qabs_pos (/ (u * v))) by (apply Qlt_le_weak; apply Qinv_lt_0_compat; lra).
    rewrite <- (Qmult_1_r (Qabs (u - v))) at 2.
    rewrite (Qmult_comm (Qabs (u - v)) (/ (u * v))), (Qmult_comm (Qabs (u - v)) 1).
    apply Qmult_le_compat_r; [exact Hiuv | apply Qabs_nonneg]. }
  unfold ln_Q.
  destruct (Qlt_le_dec 0 a) as [Ha0 |]; [| lra].
  destruct (Qlt_le_dec 0 b) as [Hb0 |]; [| lra].
  destruct (Qlt_le_dec a 1) as [Ha1 | Ha1]; destruct (Qlt_le_dec b 1) as [Hb1 | Hb1].
  - (* Case 1: a < 1, b < 1 *)
    change (cs_seq (cauchy_neg _) n - cs_seq (cauchy_neg _) n)
      with (- log_series_partial (1 - a) n - - log_series_partial (1 - b) n).
    assert (HE : - log_series_partial (1 - a) n - - log_series_partial (1 - b) n
                 == - (log_series_partial (1 - a) n - log_series_partial (1 - b) n)) by ring.
    rewrite (Qabs_wd _ _ HE), Qabs_opp.
    eapply Qle_trans.
    + apply (log_series_partial_lipschitz (1 - a) (1 - b) rho n);
        [lra | apply Hsub; assumption | lra | apply Hsub; assumption | exact Hrho1].
    + assert (HE2 : (1 - a) - (1 - b) == - (a - b)) by ring.
      rewrite (Qabs_wd _ _ HE2), Qabs_opp. apply Qle_refl.
  - (* Case 2: a < 1 <= b — split across 1 via log_series_partial 0 n == 0 *)
    change (- log_series_partial (1 - a) n - log_series_partial (1 - / b) n)
      with (- (log_series_partial (1 - a) n + log_series_partial (1 - / b) n)).
    assert (HE : - log_series_partial (1 - a) n - log_series_partial (1 - / b) n
                 == (log_series_partial 0 n - log_series_partial (1 - a) n)
                    + (log_series_partial 0 n - log_series_partial (1 - / b) n)).
    { rewrite (log_series_partial_zero n). ring. }
    change (Qabs (- log_series_partial (1 - a) n - log_series_partial (1 - / b) n)
            <= / (1 - rho) * Qabs (a - b)).
    rewrite (Qabs_wd _ _ HE).
    eapply Qle_trans; [apply Qabs_triangle |].
    destruct (inv_above_one_in_unit b Hb1) as [Hbi0 _].
    assert (L1 := log_series_partial_lipschitz 0 (1 - a) rho n
                    ltac:(lra) Hrho0 ltac:(lra) (Hsub a Hqa Ha1) Hrho1).
    assert (L2 := log_series_partial_lipschitz 0 (1 - / b) rho n
                    ltac:(lra) Hrho0 Hbi0 (Hinv b Hb1 HbM) Hrho1).
    assert (Ea : Qabs (0 - (1 - a)) == 1 - a).
    { assert (E : 0 - (1 - a) == - (1 - a)) by ring.
      rewrite (Qabs_wd _ _ E), Qabs_opp, (Qabs_pos (1 - a)) by lra. reflexivity. }
    assert (Eb : Qabs (0 - (1 - / b)) <= b - 1).
    { assert (E : 0 - (1 - / b) == (1 - / 1) - (1 - / b)) by (field; lra).
      rewrite (Qabs_wd _ _ E).
      eapply Qle_trans; [apply (Hdiff_inv 1 b ltac:(lra) Hb1) |].
      assert (E2 : 1 - b == - (b - 1)) by ring.
      rewrite (Qabs_wd _ _ E2), Qabs_opp, (Qabs_pos (b - 1)) by lra. apply Qle_refl. }
    assert (Eab : Qabs (a - b) == (1 - a) + (b - 1)).
    { assert (E : a - b == - ((1 - a) + (b - 1))) by ring.
      rewrite (Qabs_wd _ _ E), Qabs_opp, Qabs_pos by lra. reflexivity. }
    rewrite Ea in L1.
    assert (L2' : / (1 - rho) * Qabs (0 - (1 - / b)) <= / (1 - rho) * (b - 1)).
    { rewrite (Qmult_comm (/ (1 - rho)) _), (Qmult_comm (/ (1 - rho)) (b - 1)).
      apply Qmult_le_compat_r; [exact Eb | lra]. }
    rewrite Eab. lra.
  - (* Case 3: b < 1 <= a — symmetric split across 1 *)
    change (Qabs (log_series_partial (1 - / a) n - - log_series_partial (1 - b) n)
            <= / (1 - rho) * Qabs (a - b)).
    assert (HE : log_series_partial (1 - / a) n - - log_series_partial (1 - b) n
                 == (log_series_partial (1 - / a) n - log_series_partial 0 n)
                    + (log_series_partial (1 - b) n - log_series_partial 0 n)).
    { rewrite (log_series_partial_zero n). ring. }
    rewrite (Qabs_wd _ _ HE).
    eapply Qle_trans; [apply Qabs_triangle |].
    destruct (inv_above_one_in_unit a Ha1) as [Hai0 _].
    assert (L1 := log_series_partial_lipschitz (1 - / a) 0 rho n
                    Hai0 (Hinv a Ha1 HaM) ltac:(lra) Hrho0 Hrho1).
    assert (L2 := log_series_partial_lipschitz (1 - b) 0 rho n
                    ltac:(lra) (Hsub b Hqb Hb1) ltac:(lra) Hrho0 Hrho1).
    assert (Ea : Qabs (1 - / a - 0) <= a - 1).
    { assert (E : 1 - / a - 0 == (1 - / a) - (1 - / 1)) by (field; lra).
      rewrite (Qabs_wd _ _ E).
      eapply Qle_trans; [apply (Hdiff_inv a 1 Ha1 ltac:(lra)) |].
      rewrite (Qabs_pos (a - 1)) by lra. apply Qle_refl. }
    assert (Eb : Qabs (1 - b - 0) == 1 - b).
    { assert (E : 1 - b - 0 == 1 - b) by ring.
      rewrite (Qabs_wd _ _ E), (Qabs_pos (1 - b)) by lra. reflexivity. }
    assert (Eab : Qabs (a - b) == (a - 1) + (1 - b)).
    { assert (E : a - b == (a - 1) + (1 - b)) by ring.
      rewrite (Qabs_wd _ _ E), Qabs_pos by lra. reflexivity. }
    rewrite Eb in L2.
    assert (L1' : / (1 - rho) * Qabs (1 - / a - 0) <= / (1 - rho) * (a - 1)).
    { rewrite (Qmult_comm (/ (1 - rho)) _), (Qmult_comm (/ (1 - rho)) (a - 1)).
      apply Qmult_le_compat_r; [exact Ea | lra]. }
    rewrite Eab. lra.
  - (* Case 4: 1 <= a, 1 <= b *)
    change (Qabs (log_series_partial (1 - / a) n - log_series_partial (1 - / b) n)
            <= / (1 - rho) * Qabs (a - b)).
    destruct (inv_above_one_in_unit a Ha1) as [Hai0 _].
    destruct (inv_above_one_in_unit b Hb1) as [Hbi0 _].
    eapply Qle_trans.
    + apply (log_series_partial_lipschitz (1 - / a) (1 - / b) rho n);
        [exact Hai0 | apply Hinv; assumption | exact Hbi0 | apply Hinv; assumption | exact Hrho1].
    + rewrite (Qmult_comm (/ (1 - rho)) _), (Qmult_comm (/ (1 - rho)) (Qabs (a - b))).
      apply Qmult_le_compat_r; [apply Hdiff_inv; assumption | lra].
Qed.

(* ================================================================== *)
(** ** 4. Real process logarithm ln_R_pos and surjectivity of exp_R    *)
(* ================================================================== *)

Definition clamp_above (q x : Q) : Q :=
  if Qlt_le_dec x q then q else x.

Lemma clamp_above_bounds : forall (P : CauchySeq) (q B : Q) (N : nat),
  0 < q -> 0 < B ->
  (forall k, Qabs (cs_seq P k) <= B) ->
  (forall k, (N <= k)%nat -> q < cs_seq P k) ->
  (forall k, q <= clamp_above q (cs_seq P k) /\
             clamp_above q (cs_seq P k) <= q + B + 1) /\
  (forall k, (N <= k)%nat -> clamp_above q (cs_seq P k) = cs_seq P k).
Proof.
  intros P q B N Hq HB HBnd HPN. split.
  - intro k. unfold clamp_above.
    destruct (Qlt_le_dec (cs_seq P k) q) as [Hlt | Hge].
    + split; lra.
    + pose proof (HBnd k) as Hk.
      assert (HleB : cs_seq P k <= B)
        by (eapply Qle_trans; [apply Qle_Qabs | exact Hk]).
      split; lra.
  - intros k Hk. unfold clamp_above.
    pose proof (HPN k Hk) as Hgt.
    destruct (Qlt_le_dec (cs_seq P k) q); [lra | reflexivity].
Qed.

Lemma ln_R_meta_cauchy : forall (P : CauchySeq) (q : Q) (N : nat),
  0 < q ->
  (forall n : nat, (N <= n)%nat -> q < cs_seq P n) ->
  meta_cauchy (fun k => ln_Q (clamp_above q (cs_seq P k))).
Proof.
  intros P q N Hq HPN eps Heps.
  destruct (cauchy_bounded P) as [B [HBpos HB]].
  set (M := q + B + 1).
  assert (HM1 : 1 < M) by (unfold M; lra).
  destruct (clamp_above_bounds P q B N Hq HBpos HB HPN) as [Hcl Htail].
  destruct (ln_compact_rho_props q M Hq HM1) as [Hdel [Hrho0 [Hrho1 _]]].
  set (rho := ln_compact_rho q M) in *.
  assert (H1mrho : 0 < 1 - rho) by (unfold rho, ln_compact_rho; lra).
  destruct (geometric_series_cauchy rho Hrho0 Hrho1 eps Heps) as [Ng HNg].
  assert (HepsP : 0 < (1 - rho) * eps) by (apply Qmult_lt_0_compat; assumption).
  destruct (cs_cauchy P ((1 - rho) * eps) HepsP) as [NP HNP].
  exists (Nat.max Ng (Nat.max N NP)).
  split.
  - intros k m n Hk Hm Hn.
    destruct (Hcl k) as [Hkq HkM].
    eapply Qle_lt_trans.
    + exact (ln_Q_uniform_tail_compact q M (clamp_above q (cs_seq P k)) m n Hq HM1 Hkq HkM).
    + apply HNg; lia.
  - intros k l n Hk Hl Hn.
    destruct (Hcl k) as [Hkq HkM].
    destruct (Hcl l) as [Hlq HlM].
    eapply Qle_lt_trans.
    + exact (ln_Q_lipschitz_compact q M (clamp_above q (cs_seq P k))
               (clamp_above q (cs_seq P l)) n Hq HM1 Hkq HkM Hlq HlM).
    + rewrite (Htail k ltac:(lia)), (Htail l ltac:(lia)).
      fold rho.
      apply (Qmult_lt_l _ _ (1 - rho) H1mrho).
      assert (HE : (1 - rho) * (/ (1 - rho) * Qabs (cs_seq P k - cs_seq P l))
                   == Qabs (cs_seq P k - cs_seq P l)) by (field; lra).
      rewrite HE. apply HNP; lia.
Qed.

(** ★★ CONSTRUCTIVE REAL PROCESS LOGARITHM on R_{>0} (parallel to RealField.cauchy_inv_pos). *)
Definition ln_R_pos (P : CauchySeq) (q : Q) (N : nat)
  (Hq : 0 < q) (HPN : forall n : nat, (N <= n)%nat -> q < cs_seq P n) : CauchySeq :=
  diagonal_limit (fun k => ln_Q (clamp_above q (cs_seq P k)))
                 (ln_R_meta_cauchy P q N Hq HPN).

(** ★★ SURJECTIVITY KERNEL: exp_R (ln_R_pos P ...) ~~ P! *)
Theorem exp_R_ln_R_pos : forall (P : CauchySeq) (q : Q) (N : nat)
    (Hq : 0 < q) (HPN : forall n : nat, (N <= n)%nat -> q < cs_seq P n),
  exp_R (ln_R_pos P q N Hq HPN) ~~ P.
Proof.
  intros P q N Hq HPN eps Heps.
  destruct (cauchy_bounded P) as [B [HBpos HB]].
  set (M := q + B + 1).
  assert (HM1 : 1 < M) by (unfold M; lra).
  destruct (clamp_above_bounds P q B N Hq HBpos HB HPN) as [Hcl Htail].
  destruct (ln_compact_rho_props q M Hq HM1) as [Hdel _].
  set (rho := ln_compact_rho q M).
  set (BL := / (1 - rho)).
  assert (H1mrho : 0 < 1 - rho) by (unfold rho, ln_compact_rho; lra).
  assert (HBL0 : 0 <= BL)
    by (unfold BL; apply Qlt_le_weak; apply Qinv_lt_0_compat; exact H1mrho).
  (* Uniform bound BL on L := ln_R_pos P and every s_k := ln_Q (clamp_above q (P_k)) *)
  set (s := fun k => ln_Q (clamp_above q (cs_seq P k))).
  set (L := ln_R_pos P q N Hq HPN).
  assert (Hs_bnd : forall k n, Qabs (cs_seq (s k) n) <= BL).
  { intros k n. destruct (Hcl k) as [Hkq HkM].
    exact (ln_Q_stage_bound_compact q M (clamp_above q (cs_seq P k)) n Hq HM1 Hkq HkM). }
  assert (HL_bnd : forall n, Qabs (cs_seq L n) <= BL).
  { intro n. change (cs_seq L n) with (cs_seq (s n) n). apply Hs_bnd. }
  (* Uniform Lipschitz constant CL of exp_R on [-BL, BL] *)
  destruct (cauchy_bounded (exp_limit BL)) as [MBL [HMBLpos HMBL']].
  assert (HMBL : forall K, partial_sum (exp_term BL) K <= MBL).
  { intro K. pose proof (HMBL' K) as Hk.
    change (cs_seq (exp_limit BL) K) with (partial_sum (exp_term BL) K) in Hk.
    assert (Hnn : 0 <= partial_sum (exp_term BL) K)
      by (apply partial_sum_nonneg; intro; apply exp_term_nonneg; exact HBL0).
    rewrite (Qabs_pos _ Hnn) in Hk. exact Hk. }
  set (CL := exp_term BL 0 + MBL).
  assert (HCL : 0 < CL).
  { unfold CL. assert (H0 : exp_term BL 0 == 1) by apply exp_term_0. lra. }
  (* Choose ONE fixed anchor index k0 *)
  assert (Heps3 : 0 < eps * (1 # 3)) by lra.
  assert (HepsCL : 0 < eps * (1 # 3) * / CL)
    by (apply Qmult_lt_0_compat; [exact Heps3 | apply Qinv_lt_0_compat; exact HCL]).
  destruct (cs_cauchy P (eps * (1 # 3)) Heps3) as [NP HNP].
  destruct (diagonal_converges s (ln_R_meta_cauchy P q N Hq HPN)
              (eps * (1 # 3) * / CL) HepsCL) as [KD HKD].
  set (k0 := Nat.max N (Nat.max NP KD)).
  destruct (HKD k0 ltac:(lia)) as [N1 HN1].
  assert (Hpk0_pos : 0 < clamp_above q (cs_seq P k0))
    by (destruct (Hcl k0); lra).
  destruct (exp_R_ln_Q (clamp_above q (cs_seq P k0)) Hpk0_pos (eps * (1 # 3)) Heps3)
    as [N2 HN2].
  exists (Nat.max k0 (Nat.max N1 N2)). intros n Hn.
  (* Term 1: |(exp_R L)_n - (exp_R (s k0))_n| < eps / 3 *)
  assert (HT1 : Qabs (cs_seq (exp_R L) n - cs_seq (exp_R (s k0)) n) < eps * (1 # 3)).
  { change (cs_seq (exp_R L) n) with (partial_sum (exp_term (cs_seq L n)) n).
    change (cs_seq (exp_R (s k0)) n) with (partial_sum (exp_term (cs_seq (s k0) n)) n).
    eapply Qle_lt_trans.
    - exact (exp_partial_lipschitz (cs_seq L n) (cs_seq (s k0) n) BL n
               (HL_bnd n) (Hs_bnd k0 n)).
    - eapply Qle_lt_trans with (Qabs (cs_seq L n - cs_seq (s k0) n) * CL).
      + rewrite (Qmult_comm (Qabs (cs_seq L n - cs_seq (s k0) n)) _),
                (Qmult_comm (Qabs (cs_seq L n - cs_seq (s k0) n)) CL).
        apply Qmult_le_compat_r; [apply exp_pred_sum_bound; [exact HBL0 | exact HMBL] | apply Qabs_nonneg].
      + pose proof (HN1 n ltac:(lia)) as Hclose.
        fold L in Hclose.
        assert (Hopp : cs_seq L n - cs_seq (s k0) n == - (cs_seq (s k0) n - cs_seq L n)) by ring.
        rewrite (Qabs_wd _ _ Hopp), Qabs_opp.
        apply Qlt_le_trans with ((eps * (1 # 3) * / CL) * CL).
        * apply Qmult_lt_compat_r; [exact HCL | exact Hclose].
        * apply Qle_lteq; right. field; lra. }
  (* Term 2: |(exp_R (s k0))_n - P_{k0}| < eps / 3 *)
  assert (HT2 : Qabs (cs_seq (exp_R (s k0)) n - cs_seq P k0) < eps * (1 # 3)).
  { pose proof (HN2 n ltac:(lia)) as H2.
    unfold s. rewrite <- (Htail k0 ltac:(lia)) at 2.
    exact H2. }
  (* Term 3: |P_{k0} - P_n| < eps / 3 *)
  assert (HT3 : Qabs (cs_seq P k0 - cs_seq P n) < eps * (1 # 3))
    by (apply HNP; lia).
  assert (Hdec : cs_seq (exp_R L) n - cs_seq P n
                 == (cs_seq (exp_R L) n - cs_seq (exp_R (s k0)) n)
                    + ((cs_seq (exp_R (s k0)) n - cs_seq P k0)
                       + (cs_seq P k0 - cs_seq P n))) by ring.
  change (Qabs (cs_seq (exp_R L) n - cs_seq P n) < eps).
  rewrite (Qabs_wd _ _ Hdec).
  eapply Qle_lt_trans; [apply Qabs_triangle |].
  assert (Htri2 : Qabs ((cs_seq (exp_R (s k0)) n - cs_seq P k0) + (cs_seq P k0 - cs_seq P n))
                  <= Qabs (cs_seq (exp_R (s k0)) n - cs_seq P k0) + Qabs (cs_seq P k0 - cs_seq P n))
    by apply Qabs_triangle.
  lra.
Qed.

(** ★★★ CLOSING THE CHAPTER 16.4 HORIZON:
      Every positive Cauchy process is a value of exp_R, with a unique preimage up to ~~! *)
Theorem exp_R_onto_positive_processes : forall P : CauchySeq,
  cauchy_pos P -> exists A : CauchySeq, exp_R A ~~ P.
Proof.
  intros P [q [Hq [N HPN]]].
  exists (ln_R_pos P q N Hq HPN).
  apply exp_R_ln_R_pos.
Qed.

Theorem exp_R_bijection_onto_pos :
  (forall A : CauchySeq, cauchy_pos (exp_R A)) /\
  (forall A B : CauchySeq, exp_R A ~~ exp_R B -> A ~~ B) /\
  (forall P : CauchySeq, cauchy_pos P ->
     exists A : CauchySeq, exp_R A ~~ P /\ (forall B : CauchySeq, exp_R B ~~ P -> B ~~ A)).
Proof.
  split; [exact exp_R_positive |].
  split; [exact exp_R_inj |].
  intros P [q [Hq [N HPN]]].
  exists (ln_R_pos P q N Hq HPN). split.
  - apply exp_R_ln_R_pos.
  - intros B HB. apply exp_R_inj.
    eapply cauchy_equiv_trans; [exact HB |].
    apply cauchy_equiv_sym. apply exp_R_ln_R_pos.
Qed.

(** Witness-independence & extensionality of ln_R_pos (immediate from exp_R_inj!). *)
Theorem ln_R_pos_wd : forall (P1 : CauchySeq) q1 N1 Hq1 HP1
                              (P2 : CauchySeq) q2 N2 Hq2 HP2,
  P1 ~~ P2 ->
  ln_R_pos P1 q1 N1 Hq1 HP1 ~~ ln_R_pos P2 q2 N2 Hq2 HP2.
Proof.
  intros P1 q1 N1 Hq1 HP1 P2 q2 N2 Hq2 HP2 H12.
  apply exp_R_inj.
  eapply cauchy_equiv_trans; [apply exp_R_ln_R_pos |].
  eapply cauchy_equiv_trans; [exact H12 |].
  apply cauchy_equiv_sym. apply exp_R_ln_R_pos.
Qed.

(** Left inverse law: ln_R_pos (exp_R A) ~~ A! *)
Theorem ln_R_pos_exp_R : forall (A : CauchySeq) q N Hq Hexp,
  ln_R_pos (exp_R A) q N Hq Hexp ~~ A.
Proof.
  intros A q N Hq Hexp.
  apply exp_R_inj. apply exp_R_ln_R_pos.
Qed.

(** Group isomorphism law on R_{>0}: ln_R_pos (P * R) ~~ ln_R_pos P + ln_R_pos R! *)
Theorem ln_R_pos_mul : forall (P : CauchySeq) qP NP HqP HPP
                               (R : CauchySeq) qR NR HqR HRR
                               qPR NPR HqPR HPPR,
  ln_R_pos (cauchy_mul P R) qPR NPR HqPR HPPR
  ~~ cauchy_add (ln_R_pos P qP NP HqP HPP) (ln_R_pos R qR NR HqR HRR).
Proof.
  intros. apply exp_R_inj.
  eapply cauchy_equiv_trans; [apply exp_R_ln_R_pos |].
  apply cauchy_equiv_sym.
  eapply cauchy_equiv_trans; [apply exp_R_add |].
  apply cauchy_mul_compat; apply exp_R_ln_R_pos.
Qed.

Theorem ln_R_pos_one : forall q N Hq Hone,
  ln_R_pos cauchy_one q N Hq Hone ~~ cauchy_const 0.
Proof.
  intros. apply exp_R_inj.
  eapply cauchy_equiv_trans; [apply exp_R_ln_R_pos |].
  apply cauchy_equiv_sym. exact exp_R_zero.
Qed.

Theorem ln_R_pos_inv : forall (P : CauchySeq) q N Hq HPN qI NI HqI HPI,
  ln_R_pos (cauchy_inv_pos P q N Hq HPN) qI NI HqI HPI
  ~~ cauchy_neg (ln_R_pos P q N Hq HPN).
Proof.
  intros P q N Hq HPN qI NI HqI HPI.
  set (L := ln_R_pos P q N Hq HPN).
  set (LI := ln_R_pos (cauchy_inv_pos P q N Hq HPN) qI NI HqI HPI).
  assert (Hsum : cauchy_add LI L ~~ cauchy_const 0).
  { apply exp_R_inj.
    eapply cauchy_equiv_trans; [apply exp_R_add |].
    eapply cauchy_equiv_trans.
    - apply cauchy_mul_compat; [apply exp_R_ln_R_pos | apply exp_R_ln_R_pos].
    - eapply cauchy_equiv_trans; [apply cauchy_mul_comm |].
      eapply cauchy_equiv_trans; [apply cauchy_mul_inv_r_pos |].
      apply cauchy_equiv_sym. exact exp_R_zero. }
  intros eps Heps.
  destruct (Hsum eps Heps) as [K HK].
  exists K. intros n Hn. specialize (HK n Hn).
  change (Qabs ((cs_seq LI n + cs_seq L n) - 0) < eps) in HK.
  change (Qabs (cs_seq LI n - - cs_seq L n) < eps).
  assert (HE : cs_seq LI n - - cs_seq L n == (cs_seq LI n + cs_seq L n) - 0) by ring.
  rewrite (Qabs_wd _ _ HE). exact HK.
Qed.

(** Cauchy positivity respects Cauchy equivalence ~~. *)
Lemma cauchy_pos_wd : forall A B : CauchySeq,
  A ~~ B -> cauchy_pos A -> cauchy_pos B.
Proof.
  intros A B HAB [q [Hq [N1 HN1]]].
  destruct (HAB (q * (1 # 2)) ltac:(lra)) as [N2 HN2].
  exists (q * (1 # 2)). split; [lra |].
  exists (Nat.max N1 N2). intros n Hn.
  pose proof (HN1 n ltac:(lia)) as H1.
  pose proof (HN2 n ltac:(lia)) as H2.
  apply Qabs_Qlt_condition in H2. lra.
Qed.

(** Product of two positive Cauchy processes is positive. *)
Lemma cauchy_pos_mul_compat : forall A B : CauchySeq,
  cauchy_pos A -> cauchy_pos B -> cauchy_pos (cauchy_mul A B).
Proof.
  intros A B [qa [Hqa [Na HNa]]] [qb [Hqb [Nb HNb]]].
  exists (qa * qb). split; [apply Qmult_lt_0_compat; assumption |].
  exists (Nat.max Na Nb). intros n Hn.
  pose proof (HNa n ltac:(lia)) as Ha.
  pose proof (HNb n ltac:(lia)) as Hb.
  change (cs_seq (cauchy_mul A B) n) with (cs_seq A n * cs_seq B n).
  apply Qlt_trans with (qa * cs_seq B n).
  - apply Qmult_lt_l; [exact Hqa | exact Hb].
  - apply Qmult_lt_r; [lra | exact Ha].
Qed.

(** ★★ STRICT ORDER ISOMORPHISM: A < B <-> exp_R A < exp_R B (0 axioms). *)
Theorem exp_R_strict_mono_iff : forall A B : CauchySeq,
  cauchy_pos (cauchy_sub B A) <-> cauchy_pos (cauchy_sub (exp_R B) (exp_R A)).
Proof.
  intros A B.
  set (D := cauchy_sub B A).
  assert (Hfactor : cauchy_mul (exp_R A) (cauchy_sub (exp_R D) cauchy_one)
                    ~~ cauchy_sub (exp_R B) (exp_R A)).
  { eapply cauchy_equiv_trans; [apply cauchy_distrib_l |].
    assert (HAD : exp_R B ~~ cauchy_mul (exp_R A) (exp_R D)).
    { eapply cauchy_equiv_trans; [| apply exp_R_add].
      apply exp_R_wd. apply cs_eq_equiv. intro n.
      change (cs_seq B n == cs_seq A n + (cs_seq B n + - cs_seq A n)). ring. }
    intros eps Heps.
    destruct (HAD eps Heps) as [N HN].
    exists N. intros n Hn. specialize (HN n Hn).
    change (Qabs (cs_seq (exp_R B) n - cs_seq (exp_R A) n * cs_seq (exp_R D) n) < eps) in HN.
    change (Qabs ((cs_seq (exp_R A) n * cs_seq (exp_R D) n + cs_seq (exp_R A) n * - (1))
                  - (cs_seq (exp_R B) n + - cs_seq (exp_R A) n)) < eps).
    assert (HE : (cs_seq (exp_R A) n * cs_seq (exp_R D) n + cs_seq (exp_R A) n * - (1))
                 - (cs_seq (exp_R B) n + - cs_seq (exp_R A) n)
                 == - (cs_seq (exp_R B) n - cs_seq (exp_R A) n * cs_seq (exp_R D) n)) by ring.
    rewrite (Qabs_wd _ _ HE), Qabs_opp. exact HN. }
  split.
  - (* A < B ==> exp_R A < exp_R B *)
    intros [q [Hq [N HN]]].
    apply (cauchy_pos_wd (cauchy_mul (exp_R A) (cauchy_sub (exp_R D) cauchy_one)) _ Hfactor).
    apply cauchy_pos_mul_compat; [apply exp_R_positive |].
    exists q. split; [exact Hq |].
    exists (S N). intros n Hn.
    pose proof (HN n ltac:(lia)) as HDn.
    change (cs_seq (cauchy_sub (exp_R D) cauchy_one) n)
      with (partial_sum (exp_term (cs_seq D n)) n + - (1)).
    pose proof (exp_lower_bound (cs_seq D n) n ltac:(lra) ltac:(lia)) as Hlb.
    lra.
  - (* exp_R A < exp_R B ==> A < B *)
    intro Hpos_diff.
    assert (Hpos_D1 : cauchy_pos (cauchy_sub (exp_R D) cauchy_one)).
    { assert (Hback : cauchy_mul (exp_R (cauchy_neg A)) (cauchy_sub (exp_R B) (exp_R A))
                      ~~ cauchy_sub (exp_R D) cauchy_one).
      { eapply cauchy_equiv_trans.
        - apply cauchy_mul_compat; [apply cauchy_equiv_refl | apply cauchy_equiv_sym; exact Hfactor].
        - eapply cauchy_equiv_trans; [apply cauchy_equiv_sym; apply cauchy_mul_assoc |].
          eapply cauchy_equiv_trans.
          + apply cauchy_mul_compat; [| apply cauchy_equiv_refl].
            eapply cauchy_equiv_trans; [apply cauchy_mul_comm | apply exp_R_neg].
          + apply cauchy_mul_one_l. }
      apply (cauchy_pos_wd _ _ Hback).
      apply cauchy_pos_mul_compat; [apply exp_R_positive | exact Hpos_diff]. }
    destruct Hpos_D1 as [q [Hq [N1 HN1]]].
    destruct (exp_R_neg D (q * (1 # 2)) ltac:(lra)) as [N2 HN2].
    destruct (cauchy_bounded D) as [BD [HBDpos HBD]].
    assert (HBD0 : 0 <= BD) by lra.
    destruct (cauchy_bounded (exp_limit BD)) as [MB [HMBpos HMB']].
    assert (HMB : forall K, partial_sum (exp_term BD) K <= MB).
    { intro K. pose proof (HMB' K) as Hk.
      change (cs_seq (exp_limit BD) K) with (partial_sum (exp_term BD) K) in Hk.
      assert (Hnn : 0 <= partial_sum (exp_term BD) K)
        by (apply partial_sum_nonneg; intro; apply exp_term_nonneg; exact HBD0).
      rewrite (Qabs_pos _ Hnn) in Hk. exact Hk. }
    set (CD := exp_term BD 0 + MB).
    assert (HCD : 0 < CD)
      by (unfold CD; assert (H0 : exp_term BD 0 == 1) by apply exp_term_0; lra).
    exists (q * / (2 * CD)). split.
    + apply Qmult_lt_0_compat; [exact Hq | apply Qinv_lt_0_compat; lra].
    + exists (S (Nat.max N1 N2)). intros n Hn.
      pose proof (HN1 n ltac:(lia)) as H1.
      pose proof (HN2 n ltac:(lia)) as H2.
      change (q < partial_sum (exp_term (cs_seq D n)) n + - (1)) in H1.
      change (Qabs (partial_sum (exp_term (cs_seq D n)) n
                    * partial_sum (exp_term (- cs_seq D n)) n - 1) < q * (1 # 2)) in H2.
      (* Step 1: cs_seq D n > 0 (if <= 0, exp(-D_n) >= 1 so product >= 1 + q, contradiction!) *)
      assert (HDn_pos : 0 < cs_seq D n).
      { destruct (Qlt_le_dec 0 (cs_seq D n)) as [Hp | Hnp]; [exact Hp |].
        pose proof (exp_lower_bound (- cs_seq D n) n ltac:(lra) ltac:(lia)) as Hlb_neg.
        apply Qabs_Qlt_condition in H2.
        set (u := partial_sum (exp_term (cs_seq D n)) n) in *.
        set (v := partial_sum (exp_term (- cs_seq D n)) n) in *.
        assert (Huv : (1 + q) * 1 <= u * v).
        { apply Qle_trans with (u * 1); [lra |].
          apply Qmult_le_l; lra. }
        lra. }
      (* Step 2: Lipschitz upper bound exp_partial_lipschitz gives q < D_n * CD *)
      assert (Hz0 : Qabs 0 <= BD) by (change (Qabs 0) with 0; lra).
      pose proof (exp_partial_lipschitz (cs_seq D n) 0 BD n (HBD n) Hz0) as Hlip.
      rewrite (exp_partial_zero n) in Hlip.
      assert (He1 : partial_sum (exp_term (cs_seq D n)) n - 1
                    <= Qabs (partial_sum (exp_term (cs_seq D n)) n - 1)) by apply Qle_Qabs.
      assert (He2 : Qabs (cs_seq D n - 0) == cs_seq D n).
      { assert (E : cs_seq D n - 0 == cs_seq D n) by ring.
        rewrite (Qabs_wd _ _ E), (Qabs_pos (cs_seq D n)) by lra. reflexivity. }
      rewrite He2 in Hlip.
      assert (Hsum_le : partial_sum (fun k => exp_term BD (pred k)) n <= CD)
        by (apply exp_pred_sum_bound; [exact HBD0 | exact HMB]).
      assert (Hq_lt : q < cs_seq D n * CD).
      { apply Qlt_le_trans with (partial_sum (exp_term (cs_seq D n)) n - 1); [lra |].
        eapply Qle_trans; [exact He1 |].
        eapply Qle_trans; [exact Hlip |].
        rewrite (Qmult_comm (cs_seq D n) _), (Qmult_comm (cs_seq D n) CD).
        apply Qmult_le_compat_r; [exact Hsum_le | lra]. }
      apply (Qmult_lt_r _ _ (2 * CD) ltac:(lra)).
      assert (HE : q * / (2 * CD) * (2 * CD) == q) by (field; lra).
      rewrite HE. lra.
Qed.

Corollary ln_R_pos_strict_mono_iff :
  forall (P1 : CauchySeq) q1 N1 Hq1 HP1
         (P2 : CauchySeq) q2 N2 Hq2 HP2,
  cauchy_pos (cauchy_sub P2 P1) <->
  cauchy_pos (cauchy_sub (ln_R_pos P2 q2 N2 Hq2 HP2) (ln_R_pos P1 q1 N1 Hq1 HP1)).
Proof.
  intros.
  rewrite (exp_R_strict_mono_iff (ln_R_pos P1 q1 N1 Hq1 HP1) (ln_R_pos P2 q2 N2 Hq2 HP2)).
  assert (Hsub : cauchy_sub P2 P1
                 ~~ cauchy_sub (exp_R (ln_R_pos P2 q2 N2 Hq2 HP2))
                               (exp_R (ln_R_pos P1 q1 N1 Hq1 HP1))).
  { apply cauchy_add_compat.
    - apply cauchy_equiv_sym. apply exp_R_ln_R_pos.
    - apply cauchy_neg_compat. apply cauchy_equiv_sym. apply exp_R_ln_R_pos. }
  split; intro H.
  - exact (cauchy_pos_wd _ _ Hsub H).
  - exact (cauchy_pos_wd _ _ (cauchy_equiv_sym _ _ Hsub) H).
Qed.

Print Assumptions mertens_asymmetric_0ax.
Print Assumptions exp_R_ln_signed_is_inv_1mz.
Print Assumptions ln_mul_two_sided.
Print Assumptions exp_R_ln_R_pos.
Print Assumptions exp_R_onto_positive_processes.
Print Assumptions exp_R_bijection_onto_pos.
Print Assumptions ln_R_pos_mul.
Print Assumptions exp_R_strict_mono_iff.
Print Assumptions ln_R_pos_strict_mono_iff.
