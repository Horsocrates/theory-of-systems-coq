(** * ExponentialPositive.v — Values of the exponential as ToS System
       Elements: the processes exp_R P, P a Cauchy process
       Roles:    value of the exponential; its inverse exp_R (- P)
       Rules:    exp_R (P + R) = exp_R P * exp_R R; a value is the square of the value at the half
       Status:   every value is positive, and every positive rational is a value
       STATUS: 8 Qed, 0 Admitted, 0 axioms
       Author: Horsocrates | Date: December 2026
*)

From Stdlib Require Import QArith Qabs Lqa Lia ZArith Setoid.
From ToS Require Import CauchyReal.
From ToS Require Import RealField.
From ToS Require Import SeriesConvergence.
From ToS Require Import PowerSeries.
From ToS Require Import Log2Process.
From ToS Require Import ExpFunctionalEquation.
From ToS Require Import ProcessExp.
From ToS Require Import LnMulReduction.
From ToS Require Import LnMulClosed.

Open Scope Q_scope.

Definition half (P : CauchySeq) : CauchySeq := cauchy_mul (cauchy_const (1 # 2)) P.

Lemma half_twice : forall P, P ~~ cauchy_add (half P) (half P).
Proof.
  intros P eps Heps. exists 0%nat. intros n _.
  change (cs_seq (cauchy_add (half P) (half P)) n)
    with ((1 # 2) * cs_seq P n + (1 # 2) * cs_seq P n).
  assert (HE : cs_seq P n - ((1 # 2) * cs_seq P n + (1 # 2) * cs_seq P n) == 0) by ring.
  rewrite (Qabs_wd _ _ HE). exact Heps.
Qed.

(** exp_R P is the square of exp_R (P / 2). *)
Lemma exp_R_square : forall P, exp_R P ~~ cauchy_mul (exp_R (half P)) (exp_R (half P)).
Proof.
  intro P. eapply cauchy_equiv_trans; [apply (exp_R_wd _ _ (half_twice P)) | apply exp_R_add].
Qed.

(** Every value of the exponential is positive. *)
Theorem exp_R_positive : forall P, cauchy_pos (exp_R P).
Proof.
  intro P. set (Y := exp_R (half P)). set (W := exp_R (cauchy_neg (half P))).
  destruct (cauchy_bounded W) as [M [HM HW]].
  destruct (exp_R_neg (half P) (1 # 2) ltac:(lra)) as [N1 H1].
  set (c := / (2 * M)).
  assert (Hc : 0 < c) by (apply Qinv_lt_0_compat; lra).
  assert (HcM : c * M == 1 # 2) by (unfold c; field; lra).
  assert (Hcc : 0 < c * c) by (apply Qmult_lt_0_compat; assumption).
  destruct (exp_R_square P (c * c * (1 # 2)) ltac:(lra)) as [N2 H2].
  exists (c * c * (1 # 4)). split; [lra |].
  exists (N1 + N2)%nat. intros n Hn.
  specialize (H1 n ltac:(lia)). specialize (H2 n ltac:(lia)).
  change (cs_seq (cauchy_mul (exp_R (half P)) (exp_R (cauchy_neg (half P)))) n)
    with (cs_seq Y n * cs_seq W n) in H1.
  change (cs_seq cauchy_one n) with 1 in H1.
  change (cs_seq (cauchy_mul (exp_R (half P)) (exp_R (half P))) n)
    with (cs_seq Y n * cs_seq Y n) in H2.
  specialize (HW n). set (y := cs_seq Y n) in *. set (w := cs_seq W n) in *.
  (* |y| M >= |y| |w| >= 1/2 *)
  assert (Hyw : 1 # 2 < Qabs y * M).
  { apply Qlt_le_trans with (Qabs y * Qabs w).
    - rewrite <- Qabs_Qmult. apply Qabs_Qlt_condition in H1.
      assert (H3 := Qle_Qabs (y * w)). lra.
    - rewrite !(Qmult_comm (Qabs y)). apply Qmult_le_compat_r; [exact HW | apply Qabs_nonneg]. }
  assert (Hyc : c < Qabs y).
  { apply (Qmult_lt_r _ _ M HM). lra. }
  assert (Hyy : c * c < y * y).
  { assert (HE : y * y == Qabs y * Qabs y).
    { destruct (Qlt_le_dec y 0); [rewrite (Qabs_neg y) by lra | rewrite (Qabs_pos y) by lra]; ring. }
    rewrite HE. apply Qlt_trans with (c * Qabs y).
    - apply Qmult_lt_l; assumption.
    - apply Qmult_lt_r; [lra | exact Hyc]. }
  apply Qabs_Qlt_condition in H2. lra.
Qed.

(** A value of the exponential is never zero. *)
Corollary exp_R_not_zero : forall P, ~ exp_R P ~~ cauchy_const 0.
Proof. intro P. apply cauchy_pos_not_zero. apply exp_R_positive. Qed.

Lemma geometric_limit_value : forall z (Hz : 0 <= z) (Hz1 : z < 1),
  geometric_limit z Hz Hz1 ~~ cauchy_const (/ (1 - z)).
Proof.
  intros z Hz Hz1 eps Heps.
  assert (H1z : 0 < 1 - z) by lra.
  assert (Heps' : 0 < (1 - z) * eps) by (apply Qmult_lt_0_compat; assumption).
  destruct (Qpow_limit_zero z Hz Hz1 _ Heps') as [N HN].
  exists N. intros n Hn.
  change (cs_seq (geometric_limit z Hz Hz1) n) with (partial_sum (fun k => Qpow z k) n).
  change (cs_seq (cauchy_const (/ (1 - z))) n) with (/ (1 - z)).
  assert (HI := geometric_sum_identity z n). assert (HP := Qpow_nonneg z (S n) Hz).
  specialize (HN (S n) ltac:(lia)).
  set (s := partial_sum (fun k => Qpow z k) n) in *.
  assert (HE : s - / (1 - z) == - (Qpow z (S n) * / (1 - z))).
  { assert (Hs : s == (1 - Qpow z (S n)) * / (1 - z)) by (rewrite <- HI; field; lra).
    rewrite Hs. ring. }
  rewrite (Qabs_wd _ _ HE), Qabs_opp, Qabs_pos.
  - apply (Qmult_lt_r _ _ (1 - z) H1z).
    assert (HF : Qpow z (S n) * / (1 - z) * (1 - z) == Qpow z (S n)) by (field; lra).
    rewrite HF. lra.
  - apply Qmult_le_0_compat; [exact HP | apply Qlt_le_weak; apply Qinv_lt_0_compat; exact H1z].
Qed.

Lemma exp_R_onto_above_one : forall q, 1 <= q -> exists P, exp_R P ~~ cauchy_const q.
Proof.
  intros q Hq.
  assert (Hi : 0 < / q) by (apply Qinv_lt_0_compat; lra).
  assert (Hi1 : / q <= 1).
  { apply (Qmult_le_r _ _ q ltac:(lra)). assert (HE : / q * q == 1) by (field; lra). lra. }
  assert (Hz : 0 <= 1 - / q) by lra. assert (Hz1 : 1 - / q < 1) by lra.
  exists (ln_proc (1 - / q) Hz Hz1).
  eapply cauchy_equiv_trans; [apply exp_R_ln_proc_is_geom |].
  eapply cauchy_equiv_trans; [apply geometric_limit_value |].
  intros eps Heps. exists 0%nat. intros n _.
  change (Qabs (/ (1 - (1 - / q)) - q) < eps).
  assert (HE : / (1 - (1 - / q)) - q == 0).
  { assert (HF : 1 - (1 - / q) == / q) by ring. rewrite HF, Qinv_involutive. ring. }
  rewrite (Qabs_wd _ _ HE). exact Heps.
Qed.

(** Every positive rational is a value of the exponential. *)
Theorem exp_R_onto_positive_rationals : forall q, 0 < q -> exists P, exp_R P ~~ cauchy_const q.
Proof.
  intros q Hq. destruct (Qlt_le_dec q 1) as [Hl | Hl]; [| apply exp_R_onto_above_one; exact Hl].
  assert (Hi : 0 < / q) by (apply Qinv_lt_0_compat; exact Hq).
  assert (Hi1 : 1 <= / q).
  { apply (Qmult_le_r _ _ q Hq). assert (HE : / q * q == 1) by (field; lra). lra. }
  destruct (exp_R_onto_above_one (/ q) Hi1) as [P HP].
  exists (cauchy_neg P).
  (* exp_R P * exp_R (-P) = 1 and exp_R P = 1/q *)
  assert (H1 : cauchy_mul (cauchy_const (/ q)) (exp_R (cauchy_neg P)) ~~ cauchy_one).
  { eapply cauchy_equiv_trans; [| apply (exp_R_neg P)].
    apply cauchy_mul_compat; [apply cauchy_equiv_sym; exact HP | apply cauchy_equiv_refl]. }
  intros eps Heps.
  destruct (H1 (/ q * eps)) as [N HN]; [apply Qmult_lt_0_compat; assumption |].
  exists N. intros n Hn. specialize (HN n Hn).
  change (Qabs (/ q * cs_seq (exp_R (cauchy_neg P)) n - 1) < / q * eps) in HN.
  change (Qabs (cs_seq (exp_R (cauchy_neg P)) n - q) < eps).
  set (v := cs_seq (exp_R (cauchy_neg P)) n) in *.
  assert (HE : / q * v - 1 == / q * (v - q)) by (field; lra).
  rewrite (Qabs_wd _ _ HE), Qabs_Qmult, (Qabs_pos (/ q)) in HN by lra.
  apply (Qmult_lt_l _ _ (/ q) Hi). exact HN.
Qed.

Theorem exponential_values_capstone :
  (forall P, cauchy_pos (exp_R P)) /\
  (forall q, 0 < q -> exists P, exp_R P ~~ cauchy_const q).
Proof. split; [exact exp_R_positive | exact exp_R_onto_positive_rationals]. Qed.

Print Assumptions exponential_values_capstone.
