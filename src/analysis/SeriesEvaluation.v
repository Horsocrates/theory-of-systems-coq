(** * SeriesEvaluation.v — From a series to its values, as ToS System
       Elements: the partial sums of a series at a rational point
       Roles:    value of the series (the limit of the partial sums), coefficient
       Rules:    |a_n| <= B R^n gives a value wherever |x| R < 1; the values near zero fix
                 every coefficient; the product of values fixes the convolution; the formal
                 derivative is the derivative of the values
       Status:   a formal series is always given; its value is given only where the partial
                 sums form a Cauchy process, and the series of n! x^n has no value at any x <> 0
       STATUS: 36 Qed, 0 Admitted, 0 axioms
       Author: Horsocrates | Date: December 2026
*)

From Stdlib Require Import QArith Qabs Lqa Lia ZArith Setoid Morphisms Ring.
From ToS Require Import CauchyReal.
From ToS Require Import RealField.
From ToS Require Import MonotoneConvergence.
From ToS Require Import SeriesConvergence.
From ToS Require Import PowerSeries.
From ToS Require Import CauchyProduct.
From ToS Require Import ExpFunctionalEquation.
From ToS Require Import FormalPowerSeries.
From ToS Require Import FPSEval.

Open Scope Q_scope.

(** The n-th partial sum of the series at x. *)
Definition stage (a : FPS) (x : Q) (n : nat) : Q := partial_sum (eval_terms a x) n.

Lemma stage_S : forall a x n, stage a x (S n) == stage a x n + a (S n) * Qpow x (S n).
Proof. intros. unfold stage. cbn [partial_sum]. unfold eval_terms. reflexivity. Qed.

(** Dropping the first coefficient. *)
Definition tail (a : FPS) : FPS := fun n => a (S n).

Lemma stage_head : forall a x n, stage a x (S n) == a 0%nat + x * stage (tail a) x n.
Proof.
  intros a x n. unfold stage. rewrite partial_sum_head. rewrite <- partial_sum_scale.
  unfold eval_terms, tail. cbn [Qpow].
  rewrite (partial_sum_ext_le (fun i => a (S i) * (x * Qpow x i)) (fun k => x * (a (S k) * Qpow x k)))
    by (intros; ring).
  ring.
Qed.

(* ================================================================== *)
(** ** 1. Where a series has a value                                    *)
(* ================================================================== *)

(** The coefficients grow not faster than a geometric progression. *)
Definition geom_bounded (a : FPS) (B R : Q) : Prop :=
  0 <= B /\ 0 <= R /\ forall n, Qabs (a n) <= B * Qpow R n.

Lemma term_bound : forall a B R x n, geom_bounded a B R ->
  Qabs (eval_terms a x n) <= B * Qpow (R * Qabs x) n.
Proof.
  intros a B R x n [HB [HR H]]. unfold eval_terms.
  rewrite Qabs_Qmult, Qabs_Qpow, Qpow_mul_distr.
  apply Qle_trans with ((B * Qpow R n) * Qpow (Qabs x) n).
  - apply Qmult_le_compat_r; [apply H | apply Qpow_nonneg; apply Qabs_nonneg].
  - apply Qle_lteq. right. ring.
Qed.

Lemma scaled_geometric_cauchy : forall B q, 0 <= B -> 0 <= q -> q < 1 ->
  is_cauchy (partial_sum (fun n => B * Qpow q n)).
Proof.
  intros B q HB Hq Hq1.
  apply (cauchy_from_tail _ (partial_sum (fun k => Qpow q k)) 0 0 B HB).
  - intro m. rewrite (partial_sum_scale B (fun k => Qpow q k) (0 + m)). simpl. ring.
  - apply geometric_series_cauchy; assumption.
Qed.

Lemma ratio_nonneg : forall R x, 0 <= R -> 0 <= R * Qabs x.
Proof. intros R x HR. apply Qmult_le_0_compat; [exact HR | apply Qabs_nonneg]. Qed.

(** Inside the radius the partial sums form a Cauchy process. *)
Theorem geom_bounded_converges : forall a B R x, geom_bounded a B R -> R * Qabs x < 1 ->
  is_cauchy (partial_sum (eval_terms a x)).
Proof.
  intros a B R x H Hx.
  apply (absolute_convergence (eval_terms a x) (fun n => B * Qpow (R * Qabs x) n)).
  - intro n. apply term_bound. exact H.
  - destruct H as [HB [HR _]]. apply scaled_geometric_cauchy; [exact HB | | exact Hx].
    apply ratio_nonneg. exact HR.
Qed.

Lemma geom_bounded_abs_converges : forall a B R x, geom_bounded a B R -> R * Qabs x < 1 ->
  is_cauchy (partial_sum (fun k => Qabs (eval_terms a x k))).
Proof.
  intros a B R x H Hx. assert (HG := H). destruct H as [HB [HR _]].
  apply (comparison_test _ (fun n => B * Qpow (R * Qabs x) n)).
  - intro n. apply Qabs_nonneg.
  - intro n. apply Qmult_le_0_compat; [exact HB |]. apply Qpow_nonneg. apply ratio_nonneg. exact HR.
  - intro n. apply term_bound. exact HG.
  - apply scaled_geometric_cauchy; [exact HB | | exact Hx]. apply ratio_nonneg. exact HR.
Qed.

Lemma Qabs_pos_of_nonzero : forall x, ~ x == 0 -> 0 < Qabs x.
Proof.
  intros x Hx. destruct (Qlt_le_dec 0 (Qabs x)) as [H | H]; [exact H |].
  exfalso. apply Hx. apply Qabs_Qle_condition in H. lra.
Qed.

(** The series of n! x^n. *)
Definition factorial_fps : FPS := Qfact.

(** It has no value at any x <> 0: after some place the terms stop getting smaller. *)
Theorem factorial_series_diverges : forall x, ~ x == 0 ->
  ~ is_cauchy (partial_sum (eval_terms factorial_fps x)).
Proof.
  intros x Hx Hc.
  assert (Hax := Qabs_pos_of_nonzero x Hx).
  destruct (nat_archimedean (/ Qabs x) 1 ltac:(lra)) as [M HM].
  set (t := fun n => Qabs (eval_terms factorial_fps x n)).
  assert (Hstep : forall n, (M <= n)%nat -> t n <= t (S n)).
  { intros n Hn. unfold t, eval_terms, factorial_fps. cbn [Qfact Qpow].
    rewrite !Qabs_Qmult.
    assert (Hbig : 1 <= Qabs (inject_Z (Z.of_nat (S n))) * Qabs x).
    { assert (HSn : 0 <= inject_Z (Z.of_nat (S n))) by (unfold Qle; cbn; lia).
      rewrite (Qabs_pos _ HSn).
      assert (HMn : inject_Z (Z.of_nat M) <= inject_Z (Z.of_nat (S n)))
        by (rewrite <- Zle_Qle; lia).
      assert (H1 : / Qabs x <= inject_Z (Z.of_nat (S n))) by lra.
      assert (H2 : / Qabs x * Qabs x == 1) by (field; lra).
      rewrite <- H2. apply Qmult_le_compat_r; [exact H1 | apply Qabs_nonneg]. }
    set (u := Qabs (Qfact n) * Qabs (Qpow x n)).
    assert (Hu : 0 <= u) by (apply Qmult_le_0_compat; apply Qabs_nonneg).
    assert (HE : Qabs (inject_Z (Z.of_nat (S n))) * Qabs (Qfact n) * (Qabs x * Qabs (Qpow x n))
                 == (Qabs (inject_Z (Z.of_nat (S n))) * Qabs x) * u) by (unfold u; ring).
    rewrite HE. apply Qle_trans with (1 * u); [lra |].
    apply Qmult_le_compat_r; assumption. }
  assert (Hpos : 0 < t M).
  { unfold t, eval_terms, factorial_fps. rewrite Qabs_Qmult, Qabs_Qpow.
    apply Qmult_lt_0_compat; [| apply Qpow_pos; exact Hax].
    rewrite Qabs_pos; [apply Qfact_pos | apply Qlt_le_weak; apply Qfact_pos]. }
  assert (Hall : forall k, t M <= t (M + k)%nat).
  { induction k as [| k IH]; [replace (M + 0)%nat with M by lia; apply Qle_refl |].
    replace (M + S k)%nat with (S (M + k)) by lia.
    eapply Qle_trans; [exact IH | apply Hstep; lia]. }
  destruct (Hc (t M) Hpos) as [N HN].
  specialize (HN (S (M + N)) (M + N)%nat ltac:(lia) ltac:(lia)).
  assert (Hd : partial_sum (eval_terms factorial_fps x) (S (M + N))
               - partial_sum (eval_terms factorial_fps x) (M + N)%nat
               == eval_terms factorial_fps x (S (M + N))) by (cbn [partial_sum]; ring).
  rewrite (Qabs_wd _ _ Hd) in HN. specialize (Hall (S N)).
  replace (M + S N)%nat with (S (M + N)) in Hall by lia. unfold t in *. lra.
Qed.

(* ================================================================== *)
(** ** 2. The values near zero fix the coefficients                     *)
(* ================================================================== *)

Lemma stage_bound : forall a B R x n, geom_bounded a B R -> R * Qabs x <= 1 # 2 ->
  Qabs (stage a x n) <= 2 * B.
Proof.
  intros a B R x n H Hx. assert (HG := H). destruct H as [HB [HR _]].
  assert (Hq := ratio_nonneg R x HR).
  unfold stage. eapply Qle_trans; [apply partial_sum_abs_le |].
  apply Qle_trans with (partial_sum (fun k => B * Qpow (R * Qabs x) k) n).
  { apply partial_sum_monotone. intro k. apply term_bound. exact HG. }
  rewrite partial_sum_scale. set (q := R * Qabs x) in *.
  assert (Hid := geometric_sum_identity q n). assert (Hp := Qpow_nonneg q (S n) Hq).
  assert (Hs : 0 <= partial_sum (fun k => Qpow q k) n)
    by (apply partial_sum_nonneg; intro; apply Qpow_nonneg; exact Hq).
  set (s := partial_sum (fun k => Qpow q k) n) in *.
  assert (H1 : (1 # 2) * s <= (1 - q) * s) by (apply Qmult_le_compat_r; lra).
  rewrite (Qmult_comm B s). apply Qmult_le_compat_r; [lra | exact HB].
Qed.

Lemma tail_geom_bounded : forall a B R, geom_bounded a B R -> geom_bounded (tail a) (B * R) R.
Proof.
  intros a B R [HB [HR H]]. split; [apply Qmult_le_0_compat; assumption | split; [exact HR |]].
  intro n. unfold tail. specialize (H (S n)). cbn [Qpow] in H.
  eapply Qle_trans; [exact H |]. apply Qle_lteq. right. ring.
Qed.

(** A positive x below r with x u <= 1 and x v <= 1. *)
Lemma small_point : forall r u v, 0 < r -> 0 <= u -> 0 <= v ->
  exists x, 0 < x /\ x < r /\ x * u <= 1 /\ x * v <= 1.
Proof.
  intros r u v Hr Hu Hv.
  assert (Hir : 0 < / r) by (apply Qinv_lt_0_compat; exact Hr).
  assert (Hd : 0 < 2 * / r + u + v) by lra.
  set (d := 2 * / r + u + v) in *.
  assert (Hx : 0 < / d) by (apply Qinv_lt_0_compat; exact Hd).
  assert (H1 : / d * d == 1) by (field; lra).
  assert (H2 : r * / r == 1) by (field; lra).
  assert (Hxr : 0 < / d * / r) by (apply Qmult_lt_0_compat; assumption).
  assert (Hxu : 0 <= / d * u) by (apply Qmult_le_0_compat; lra).
  assert (Hxv : 0 <= / d * v) by (apply Qmult_le_0_compat; lra).
  assert (HE : 2 * (/ d * / r) + / d * u + / d * v == 1).
  { transitivity (/ d * d); [unfold d at 5; ring | exact H1]. }
  exists (/ d). split; [exact Hx |]. split; [| split; lra].
  apply (Qmult_lt_r _ _ (/ r) Hir). lra.
Qed.

(** The values on a small interval tend to zero. *)
Definition vanishes_near_zero (a : FPS) (r : Q) : Prop :=
  forall x, 0 < x -> x < r -> forall eps, 0 < eps ->
    exists N, forall n, (N <= n)%nat -> Qabs (stage a x n) < eps.

Lemma first_coefficient_zero : forall a B R r, geom_bounded a B R -> 0 < r ->
  vanishes_near_zero a r -> a 0%nat == 0.
Proof.
  intros a B R r H Hr Hv.
  destruct (Qeq_dec (a 0%nat) 0) as [Hz | Hz]; [exact Hz | exfalso].
  assert (Hal := Qabs_pos_of_nonzero _ Hz).
  assert (HT := tail_geom_bounded a B R H). destruct H as [HB [HR _]].
  assert (HBR : 0 <= B * R) by (apply Qmult_le_0_compat; assumption).
  remember (Qabs (a 0%nat)) as al eqn:Eal.
  assert (Hia : 0 < / al) by (apply Qinv_lt_0_compat; exact Hal).
  assert (H4 : 0 <= 4 * (B * R) * / al) by (apply Qmult_le_0_compat; lra).
  destruct (small_point r (2 * R) (4 * (B * R) * / al) Hr ltac:(lra) H4) as [x [Hx [Hxr [Hx1 Hx2]]]].
  assert (Hxa : Qabs x == x) by (apply Qabs_pos; lra).
  assert (HRx : R * Qabs x <= 1 # 2) by (rewrite Hxa; lra).
  assert (Hsm : x * (4 * (B * R)) <= al).
  { assert (HE : x * (4 * (B * R) * / al) * al == x * (4 * (B * R))) by (field; lra).
    assert (H5 : x * (4 * (B * R) * / al) * al <= 1 * al) by (apply Qmult_le_compat_r; lra). lra. }
  destruct (Hv x Hx Hxr (al * (1 # 4)) ltac:(lra)) as [N HN].
  specialize (HN (S N) ltac:(lia)). rewrite stage_head in HN.
  assert (HS := stage_bound (tail a) (B * R) R x N HT HRx).
  set (w := stage (tail a) x N) in *.
  assert (Hw : Qabs (x * w) <= x * (2 * (B * R))).
  { rewrite Qabs_Qmult, Hxa, (Qmult_comm x (Qabs w)), (Qmult_comm x (2 * (B * R))).
    apply Qmult_le_compat_r; lra. }
  assert (Htri : al <= Qabs (a 0%nat + x * w) + Qabs (x * w)).
  { rewrite Eal. assert (HE : a 0%nat == (a 0%nat + x * w) + - (x * w)) by ring.
    rewrite (Qabs_wd _ _ HE). eapply Qle_trans; [apply Qabs_triangle |].
    rewrite Qabs_opp. apply Qle_refl. }
  lra.
Qed.

Lemma tail_vanishes : forall a r, a 0%nat == 0 ->
  vanishes_near_zero a r -> vanishes_near_zero (tail a) r.
Proof.
  intros a r H0 Hv x Hx Hxr eps Heps.
  destruct (Hv x Hx Hxr (x * eps)) as [N HN]; [apply Qmult_lt_0_compat; assumption |].
  exists N. intros n Hn. specialize (HN (S n) ltac:(lia)).
  rewrite stage_head, H0, Qplus_0_l, Qabs_Qmult, (Qabs_pos x) in HN by lra.
  apply (Qmult_lt_l _ _ x Hx). exact HN.
Qed.

(** The identity theorem: a series whose values near zero are zero is the zero series. *)
Theorem identity_theorem : forall n a B R r, geom_bounded a B R -> 0 < r ->
  vanishes_near_zero a r -> a n == 0.
Proof.
  induction n as [| n IH]; intros a B R r H Hr Hv.
  - exact (first_coefficient_zero a B R r H Hr Hv).
  - apply (IH (tail a) (B * R) R r (tail_geom_bounded a B R H) Hr).
    apply tail_vanishes; [exact (first_coefficient_zero a B R r H Hr Hv) | exact Hv].
Qed.

Lemma stage_sub : forall a b x n, stage (fps_sub a b) x n == stage a x n - stage b x n.
Proof.
  intros a b x n. induction n as [| n IH].
  - unfold stage, eval_terms, fps_sub. cbn [partial_sum]. ring.
  - rewrite !stage_S, IH. unfold fps_sub. ring.
Qed.

Lemma Qmult_le_l_nonneg : forall a b c, 0 <= c -> a <= b -> c * a <= c * b.
Proof.
  intros a b c Hc H. rewrite (Qmult_comm c a), (Qmult_comm c b).
  apply Qmult_le_compat_r; assumption.
Qed.

Lemma geom_bounded_weaken : forall a B R R', geom_bounded a B R -> R <= R' -> geom_bounded a B R'.
Proof.
  intros a B R R' [HB [HR H]] Hle. split; [exact HB | split; [lra |]].
  intro n. eapply Qle_trans; [apply H |]. apply Qmult_le_l_nonneg; [exact HB |].
  clear H. induction n as [| n IH]; cbn [Qpow]; [lra |].
  apply Qle_trans with (R' * Qpow R n).
  - apply Qmult_le_compat_r; [exact Hle | apply Qpow_nonneg; exact HR].
  - apply Qmult_le_l_nonneg; [lra | exact IH].
Qed.

Lemma geom_bounded_sub : forall a b A B R, geom_bounded a A R -> geom_bounded b B R ->
  geom_bounded (fps_sub a b) (A + B) R.
Proof.
  intros a b A B R [HA [HR Ha]] [HB [_ Hb]]. split; [lra | split; [exact HR |]].
  intro n. unfold fps_sub. specialize (Ha n). specialize (Hb n).
  assert (Ht := Qabs_triangle (a n) (- b n)). rewrite Qabs_opp in Ht.
  unfold Qminus. lra.
Qed.

(** Two series whose values agree near zero have the same coefficients. *)
Theorem function_fixes_coefficients : forall a b A B Ra Rb r,
  geom_bounded a A Ra -> geom_bounded b B Rb -> 0 < r ->
  (forall x, 0 < x -> x < r ->
     forall (Ha : is_cauchy (partial_sum (eval_terms a x)))
            (Hb : is_cauchy (partial_sum (eval_terms b x))), eval a x Ha ~~ eval b x Hb) ->
  fps_eq a b.
Proof.
  intros a b A B Ra Rb r HA HB Hr Heq.
  assert (HRa : 0 <= Ra) by apply HA. assert (HRb : 0 <= Rb) by apply HB.
  destruct (small_point r (2 * Ra) (2 * Rb) Hr ltac:(lra) ltac:(lra)) as [r' [Hr' [Hrr [H1 H2]]]].
  assert (HD : geom_bounded (fps_sub a b) (A + B) (Ra + Rb)).
  { apply geom_bounded_sub;
      [apply (geom_bounded_weaken a A Ra); [exact HA | lra]
      |apply (geom_bounded_weaken b B Rb); [exact HB | lra]]. }
  assert (Hv : vanishes_near_zero (fps_sub a b) r').
  { intros x Hx Hxr eps Heps.
    assert (Hxa : Qabs x == x) by (apply Qabs_pos; lra).
    assert (Hca : is_cauchy (partial_sum (eval_terms a x))).
    { apply (geom_bounded_converges a A Ra x HA). rewrite Hxa.
      assert (Ra * x <= Ra * r') by (apply Qmult_le_l_nonneg; lra). lra. }
    assert (Hcb : is_cauchy (partial_sum (eval_terms b x))).
    { apply (geom_bounded_converges b B Rb x HB). rewrite Hxa.
      assert (Rb * x <= Rb * r') by (apply Qmult_le_l_nonneg; lra). lra. }
    destruct (Heq x Hx ltac:(lra) Hca Hcb eps Heps) as [N HN].
    exists N. intros n Hn. rewrite stage_sub. exact (HN n Hn). }
  intro n. assert (H := identity_theorem n _ _ _ r' HD Hr' Hv). unfold fps_sub in H. lra.
Qed.

(* ================================================================== *)
(** ** 3. The product of values fixes the convolution                   *)
(* ================================================================== *)

Lemma pow_two_bound : forall n, inject_Z (Z.of_nat (S n)) <= Qpow 2 n.
Proof.
  induction n as [| n IH]; [cbn [Qpow]; unfold Qle; cbn; lia |].
  replace (Z.of_nat (S (S n))) with (Z.of_nat (S n) + 1)%Z by lia.
  rewrite inject_Z_plus. cbn [Qpow].
  assert (H1 : 1 <= inject_Z (Z.of_nat (S n))) by (unfold Qle; cbn; lia).
  change (inject_Z 1) with 1. lra.
Qed.

Lemma partial_sum_const_bound : forall f c n, (forall k, (k <= n)%nat -> f k <= c) ->
  partial_sum f n <= inject_Z (Z.of_nat (S n)) * c.
Proof.
  intros f c n. induction n as [| n IH]; intro H.
  - cbn [partial_sum]. specialize (H 0%nat (le_n _)). change (inject_Z (Z.of_nat 1)) with 1. lra.
  - cbn [partial_sum]. replace (Z.of_nat (S (S n))) with (Z.of_nat (S n) + 1)%Z by lia.
    rewrite inject_Z_plus. assert (H1 := IH (fun k Hk => H k (le_S _ _ Hk))).
    assert (H2 := H (S n) (le_n _)). change (inject_Z 1) with 1.
    rewrite Qmult_plus_distr_l. lra.
Qed.

Lemma geom_bounded_mul : forall a b A B R, geom_bounded a A R -> geom_bounded b B R ->
  geom_bounded (fps_mul a b) (A * B) (2 * R).
Proof.
  intros a b A B R [HA [HR Ha]] [HB [_ Hb]].
  assert (HAB : 0 <= A * B) by (apply Qmult_le_0_compat; assumption).
  split; [exact HAB | split; [lra |]].
  intro n. unfold fps_mul, conv.
  eapply Qle_trans; [apply partial_sum_abs_le |].
  eapply Qle_trans; [apply (partial_sum_const_bound _ (A * B * Qpow R n) n) |].
  - intros k Hk. cbv beta. rewrite Qabs_Qmult.
    assert (Hp : Qpow R n == Qpow R k * Qpow R (n - k)%nat)
      by (rewrite <- Qpow_add; replace (k + (n - k))%nat with n by lia; reflexivity).
    rewrite Hp. apply Qle_trans with ((A * Qpow R k) * Qabs (b (n - k)%nat)).
    + apply Qmult_le_compat_r; [apply Ha | apply Qabs_nonneg].
    + apply Qle_trans with ((A * Qpow R k) * (B * Qpow R (n - k)%nat)).
      * apply Qmult_le_l_nonneg; [| apply Hb].
        apply Qmult_le_0_compat; [exact HA | apply Qpow_nonneg; exact HR].
      * apply Qle_lteq. right. ring.
  - rewrite Qpow_mul_distr.
    apply Qle_trans with (Qpow 2 n * (A * B * Qpow R n)).
    + apply Qmult_le_compat_r; [apply pow_two_bound |].
      apply Qmult_le_0_compat; [exact HAB | apply Qpow_nonneg; exact HR].
    + apply Qle_lteq. right. ring.
Qed.

(** If the values of c near zero are the products of the values of a and b, then c is the
    convolution of a and b. *)
Theorem product_of_values_is_convolution : forall a b c A B C R Rc r,
  geom_bounded a A R -> geom_bounded b B R -> geom_bounded c C Rc -> 0 < r ->
  (forall x, 0 < x -> x < r ->
     forall (Ha : is_cauchy (partial_sum (eval_terms a x)))
            (Hb : is_cauchy (partial_sum (eval_terms b x)))
            (Hc : is_cauchy (partial_sum (eval_terms c x))),
       eval c x Hc ~~ cauchy_mul (eval a x Ha) (eval b x Hb)) ->
  fps_eq c (fps_mul a b).
Proof.
  intros a b c A B C R Rc r HA HB HC Hr Heq.
  assert (HR : 0 <= R) by apply HA.
  destruct (small_point r (2 * R) 0 Hr ltac:(lra) ltac:(lra)) as [r' [Hr' [Hrr [H1 _]]]].
  apply (function_fixes_coefficients c (fps_mul a b) C (A * B) Rc (2 * R) r' HC
           (geom_bounded_mul a b A B R HA HB) Hr').
  intros x Hx Hxr Hc Hm.
  assert (HRx : R * Qabs x < 1).
  { rewrite (Qabs_pos x) by lra.
    assert (R * x <= R * r') by (apply Qmult_le_l_nonneg; lra). lra. }
  assert (Ha := geom_bounded_converges a A R x HA HRx).
  assert (Hb := geom_bounded_converges b B R x HB HRx).
  eapply cauchy_equiv_trans; [apply (Heq x Hx ltac:(lra) Ha Hb Hc) |].
  apply cauchy_equiv_sym.
  assert (Hcv : is_cauchy (partial_sum (conv (eval_terms a x) (eval_terms b x)))).
  { apply conv_cauchy_abs; [apply (geom_bounded_abs_converges a A R x HA HRx)
                           |apply (geom_bounded_abs_converges b B R x HB HRx)]. }
  eapply cauchy_equiv_trans;
    [| apply (mertens_cauchy_abs (eval_terms a x) (eval_terms b x)
               (geom_bounded_abs_converges a A R x HA HRx)
               (geom_bounded_abs_converges b B R x HB HRx) Ha Hb Hcv)].
  unfold eval. apply series_limit_wd. intro n. apply eval_terms_mul.
Qed.

(* ================================================================== *)
(** ** 4. The formal derivative is the derivative of the values         *)
(* ================================================================== *)

Fixpoint tri (n : nat) : Q :=
  match n with O => 1 | S m => tri m + inject_Z (Z.of_nat (S (S m))) end.

Lemma inject_nat_nonneg : forall n, 0 <= inject_Z (Z.of_nat n).
Proof. intro n. unfold Qle. cbn. lia. Qed.

Lemma tri_nonneg : forall n, 0 <= tri n.
Proof.
  induction n as [| n IH]; cbn [tri]; [lra |].
  assert (H := inject_nat_nonneg (S (S n))). lra.
Qed.

(** What is left of (x+h)^(n+2) after x^(n+2) and the linear part. *)
Definition remainder (x h : Q) (n : nat) : Q :=
  Qpow (x + h) (S (S n)) - Qpow x (S (S n)) - h * (inject_Z (Z.of_nat (S (S n))) * Qpow x (S n)).

Lemma remainder_step : forall x h n,
  remainder x h (S n) == (x + h) * remainder x h n
                         + inject_Z (Z.of_nat (S (S n))) * (h * h) * Qpow x (S n).
Proof.
  intros x h n. unfold remainder.
  replace (Z.of_nat (S (S (S n)))) with (Z.of_nat (S (S n)) + 1)%Z by lia.
  rewrite inject_Z_plus. change (inject_Z 1) with 1. cbn [Qpow]. ring.
Qed.

Lemma abs_pow_le : forall x rho n, Qabs x <= rho -> Qabs (Qpow x n) <= Qpow rho n.
Proof.
  intros x rho n Hx. assert (H0 := Qabs_nonneg x). rewrite Qabs_Qpow.
  induction n as [| n IH]; cbn [Qpow]; [lra |].
  apply Qle_trans with (rho * Qpow (Qabs x) n).
  - apply Qmult_le_compat_r; [exact Hx | apply Qpow_nonneg; exact H0].
  - apply Qmult_le_l_nonneg; [lra | exact IH].
Qed.

Lemma square_abs : forall h, h * h == Qabs h * Qabs h.
Proof.
  intro h. destruct (Qlt_le_dec h 0) as [H | H].
  - rewrite (Qabs_neg h) by lra. ring.
  - rewrite (Qabs_pos h) by lra. ring.
Qed.

Lemma square_nonneg : forall h, 0 <= h * h.
Proof. intro h. rewrite square_abs. apply Qmult_le_0_compat; apply Qabs_nonneg. Qed.

Lemma remainder_bound : forall x h rho n, Qabs x <= rho -> Qabs (x + h) <= rho ->
  Qabs (remainder x h n) <= tri n * Qpow rho n * (h * h).
Proof.
  intros x h rho n Hx Hy. assert (H0 := Qabs_nonneg x). assert (Hhh := square_nonneg h).
  induction n as [| n IH].
  - unfold remainder. cbn [Qpow tri].
    assert (HE : (x + h) * ((x + h) * 1) - x * (x * 1) - h * (inject_Z (Z.of_nat 2) * (x * 1)) == h * h).
    { change (inject_Z (Z.of_nat 2)) with 2. ring. }
    rewrite (Qabs_wd _ _ HE), (Qabs_pos _ Hhh). lra.
  - rewrite (Qabs_wd _ _ (remainder_step x h n)).
    eapply Qle_trans; [apply Qabs_triangle |].
    assert (H1 : Qabs ((x + h) * remainder x h n) <= rho * (tri n * Qpow rho n * (h * h))).
    { rewrite Qabs_Qmult. apply Qle_trans with (rho * Qabs (remainder x h n)).
      - apply Qmult_le_compat_r; [exact Hy | apply Qabs_nonneg].
      - apply Qmult_le_l_nonneg; [lra | exact IH]. }
    assert (Hc : 0 <= inject_Z (Z.of_nat (S (S n))) * (h * h))
      by (apply Qmult_le_0_compat; [apply inject_nat_nonneg | exact Hhh]).
    assert (H2 : Qabs (inject_Z (Z.of_nat (S (S n))) * (h * h) * Qpow x (S n))
                 <= inject_Z (Z.of_nat (S (S n))) * (h * h) * Qpow rho (S n)).
    { rewrite Qabs_Qmult, (Qabs_pos _ Hc).
      apply Qmult_le_l_nonneg; [exact Hc | apply abs_pow_le; exact Hx]. }
    assert (HE : tri (S n) * Qpow rho (S n) * (h * h)
                 == rho * (tri n * Qpow rho n * (h * h))
                    + inject_Z (Z.of_nat (S (S n))) * (h * h) * Qpow rho (S n))
      by (cbn [tri Qpow]; ring).
    rewrite HE. apply Qplus_le_compat; assumption.
Qed.

(** Summation by parts: c is the running sum of d. *)
Lemma running_sum_bound : forall (c d : nat -> Q) (q S0 : Q),
  (forall n, 0 <= c n) -> c 0%nat == d 0%nat -> (forall n, c (S n) == c n + d (S n)) ->
  0 <= q -> q < 1 -> (forall n, partial_sum (fun k => d k * Qpow q k) n <= S0) ->
  forall n, partial_sum (fun k => c k * Qpow q k) n <= S0 * / (1 - q).
Proof.
  intros c d q S0 Hc H0 HS Hq Hq1 Hd n.
  assert (HE : forall m, (1 - q) * partial_sum (fun k => c k * Qpow q k) m
               == partial_sum (fun k => d k * Qpow q k) m - c m * Qpow q (S m)).
  { induction m as [| m IH].
    - cbn [partial_sum Qpow]. rewrite H0. ring.
    - cbn [partial_sum]. rewrite Qmult_plus_distr_r, IH, (HS m). cbn [Qpow]. ring. }
  assert (H1q : 0 < 1 - q) by lra.
  apply (Qmult_le_l _ _ (1 - q) H1q). rewrite HE.
  assert (HF : (1 - q) * (S0 * / (1 - q)) == S0) by (field; lra). rewrite HF.
  assert (H1 := Hd n).
  assert (H2 : 0 <= c n * Qpow q (S n))
    by (apply Qmult_le_0_compat; [apply Hc | apply Qpow_nonneg; exact Hq]).
  lra.
Qed.

Lemma tri_sum_bound : forall q, 0 <= q -> q < 1 -> forall n,
  partial_sum (fun k => tri k * Qpow q k) n <= / (1 - q) * / (1 - q) * / (1 - q).
Proof.
  intros q Hq Hq1.
  apply (running_sum_bound tri (fun n => inject_Z (Z.of_nat (S n))) q (/ (1 - q) * / (1 - q)));
    [apply tri_nonneg | reflexivity | intro n; reflexivity | exact Hq | exact Hq1 |].
  apply (running_sum_bound (fun n => inject_Z (Z.of_nat (S n))) (fun _ => 1) q (/ (1 - q)));
    [intro n; apply inject_nat_nonneg | reflexivity | | exact Hq | exact Hq1 |].
  - intro n. replace (Z.of_nat (S (S n))) with (Z.of_nat (S n) + 1)%Z by lia.
    rewrite inject_Z_plus. reflexivity.
  - intro n. rewrite (partial_sum_ext_le _ (fun k => Qpow q k)) by (intros; ring).
    apply geometric_partial_sum_bound; assumption.
Qed.

(** At every stage the increment of the values differs from h times the value of the formal
    derivative by at most C h^2, and C does not depend on the stage. *)
Theorem stage_increment : forall a B R x rho, geom_bounded a B R ->
  Qabs x <= rho -> R * rho < 1 ->
  exists C, 0 <= C /\ forall h, Qabs (x + h) <= rho -> forall n,
    Qabs (stage a (x + h) (S (S n)) - stage a x (S (S n)) - h * stage (fps_deriv a) x (S n))
    <= C * (h * h).
Proof.
  intros a B R x rho [HB [HR Ha]] Hx Hq1.
  assert (Hrho : 0 <= rho) by (assert (H := Qabs_nonneg x); lra).
  assert (Hq : 0 <= R * rho) by (apply Qmult_le_0_compat; assumption).
  set (q := R * rho) in *.
  assert (HRR : 0 <= R * R) by (apply Qmult_le_0_compat; assumption).
  assert (HBR : 0 <= B * (R * R)) by (apply Qmult_le_0_compat; assumption).
  assert (Hi : 0 < / (1 - q)) by (apply Qinv_lt_0_compat; lra).
  assert (HT : 0 <= / (1 - q) * / (1 - q) * / (1 - q))
    by (apply Qmult_le_0_compat; [apply Qmult_le_0_compat |]; lra).
  exists (B * (R * R) * (/ (1 - q) * / (1 - q) * / (1 - q))).
  split; [apply Qmult_le_0_compat; assumption |].
  intros h Hy n. assert (Hhh := square_nonneg h).
  assert (Hterm : forall k, Qabs (a (S (S k)) * remainder x h k)
                  <= B * (R * R) * (h * h) * (tri k * Qpow q k)).
  { intro k. rewrite Qabs_Qmult.
    assert (H1 := Ha (S (S k))). assert (H2 := remainder_bound x h rho k Hx Hy).
    apply Qle_trans with ((B * Qpow R (S (S k))) * Qabs (remainder x h k)).
    { apply Qmult_le_compat_r; [exact H1 | apply Qabs_nonneg]. }
    apply Qle_trans with ((B * Qpow R (S (S k))) * (tri k * Qpow rho k * (h * h))).
    { apply Qmult_le_l_nonneg; [| exact H2].
      apply Qmult_le_0_compat; [exact HB | apply Qpow_nonneg; exact HR]. }
    apply Qle_lteq. right. unfold q. rewrite Qpow_mul_distr. cbn [Qpow]. ring. }
  assert (Hsum : forall m, stage a (x + h) (S (S m)) - stage a x (S (S m))
                           - h * stage (fps_deriv a) x (S m)
                 == partial_sum (fun k => a (S (S k)) * remainder x h k) m).
  { induction m as [| m IH].
    - rewrite !stage_S. unfold stage, eval_terms, fps_deriv, remainder. cbn [partial_sum Qpow].
      change (inject_Z (Z.of_nat 1)) with 1. ring.
    - rewrite (stage_S a (x + h) (S (S m))), (stage_S a x (S (S m))),
              (stage_S (fps_deriv a) x (S m)).
      cbn [partial_sum]. rewrite <- IH. unfold remainder, fps_deriv. ring. }
  rewrite (Qabs_wd _ _ (Hsum n)). eapply Qle_trans; [apply partial_sum_abs_le |].
  eapply Qle_trans; [apply (partial_sum_monotone _ _ Hterm) |].
  rewrite (partial_sum_scale (B * (R * R) * (h * h)) (fun k => tri k * Qpow q k) n).
  apply Qle_trans with (B * (R * R) * (h * h) * (/ (1 - q) * / (1 - q) * / (1 - q))).
  - apply Qmult_le_l_nonneg; [apply Qmult_le_0_compat; assumption | apply tri_sum_bound; assumption].
  - apply Qle_lteq. right. ring.
Qed.

(** The formal derivative is the derivative: for every eps there is delta, and for every
    nonzero h below delta the increment of the value differs from h times the value of the
    formal derivative by less than eps |h|, from some stage on. *)
Theorem formal_derivative_is_derivative : forall a B R x, geom_bounded a B R -> R * Qabs x < 1 ->
  is_cauchy (partial_sum (eval_terms (fps_deriv a) x)) ->
  forall eps, 0 < eps -> exists delta, 0 < delta /\
    forall h, ~ h == 0 -> Qabs h < delta ->
      is_cauchy (partial_sum (eval_terms a (x + h))) /\
      exists N, forall n, (N <= n)%nat ->
        Qabs (stage a (x + h) n - stage a x n - h * stage (fps_deriv a) x n) < eps * Qabs h.
Proof.
  intros a B R x HG Hx HD eps Heps. assert (HR : 0 <= R) by apply HG.
  assert (Hax := Qabs_nonneg x).
  (* a radius between |x| and 1/R *)
  assert (Hrho : exists g, 0 < g /\ R * (Qabs x + g) < 1).
  { assert (Hi : 0 < / (2 * (R + 1))) by (apply Qinv_lt_0_compat; lra).
    assert (Hg : 0 < (1 - R * Qabs x) * / (2 * (R + 1))) by (apply Qmult_lt_0_compat; lra).
    assert (HE : (1 - R * Qabs x) * / (2 * (R + 1)) * (2 * (R + 1)) == 1 - R * Qabs x)
      by (field; lra).
    set (g := (1 - R * Qabs x) * / (2 * (R + 1))) in *.
    assert (HRg : 0 <= R * g) by (apply Qmult_le_0_compat; lra).
    exists g. split; [exact Hg | lra]. }
  destruct Hrho as [g [Hg Hrho]].
  destruct (stage_increment a B R x (Qabs x + g) HG ltac:(lra) Hrho) as [C [HC Hinc]].
  assert (Hie : 0 < / eps) by (apply Qinv_lt_0_compat; exact Heps).
  assert (HCe : 0 <= 2 * C * / eps) by (apply Qmult_le_0_compat; lra).
  destruct (small_point g (2 * C * / eps) 0 Hg HCe ltac:(lra)) as [delta [Hd0 [Hdg [HdC _]]]].
  exists delta. split; [exact Hd0 |]. intros h Hh Hhd.
  assert (Hah := Qabs_pos_of_nonzero h Hh).
  assert (Hy : Qabs (x + h) <= Qabs x + g) by (assert (Ht := Qabs_triangle x h); lra).
  split.
  { apply (geom_bounded_converges a B R (x + h) HG).
    assert (R * Qabs (x + h) <= R * (Qabs x + g)) by (apply Qmult_le_l_nonneg; assumption). lra. }
  destruct (HD (eps * (1 # 2)) ltac:(lra)) as [N HN].
  exists (S (S N)). intros n Hn. destruct n as [| [| m]]; [lia | lia |].
  assert (H1 := Hinc h Hy m).
  assert (H2 := HN (S (S m)) (S m) ltac:(lia) ltac:(lia)).
  change (Qabs (stage (fps_deriv a) x (S (S m)) - stage (fps_deriv a) x (S m)) < eps * (1 # 2)) in H2.
  set (D := stage (fps_deriv a) x) in *.
  assert (HE : stage a (x + h) (S (S m)) - stage a x (S (S m)) - h * D (S (S m))
               == (stage a (x + h) (S (S m)) - stage a x (S (S m)) - h * D (S m))
                  + - (h * (D (S (S m)) - D (S m)))) by ring.
  rewrite (Qabs_wd _ _ HE). eapply Qle_lt_trans; [apply Qabs_triangle |].
  rewrite Qabs_opp, (Qabs_Qmult h).
  assert (H3 : Qabs h * Qabs (D (S (S m)) - D (S m)) < Qabs h * (eps * (1 # 2)))
    by (apply Qmult_lt_l; assumption).
  assert (H4 : C * (h * h) <= (eps * (1 # 2)) * Qabs h).
  { rewrite (square_abs h).
    apply Qle_trans with ((C * Qabs h) * Qabs h); [apply Qle_lteq; right; ring |].
    apply Qmult_le_compat_r; [| lra].
    apply Qle_trans with (C * delta); [apply Qmult_le_l_nonneg; lra |].
    assert (HE2 : C * delta == delta * (2 * C * / eps) * (eps * (1 # 2))) by (field; lra).
    rewrite HE2. apply Qle_trans with (1 * (eps * (1 # 2))); [| lra].
    apply Qmult_le_compat_r; lra. }
  lra.
Qed.

(* ================================================================== *)
(** ** 5. Summary                                                       *)
(* ================================================================== *)

Theorem evaluation_capstone :
  (forall a B R x, geom_bounded a B R -> R * Qabs x < 1 ->
     is_cauchy (partial_sum (eval_terms a x))) /\
  (forall x, ~ x == 0 -> ~ is_cauchy (partial_sum (eval_terms factorial_fps x))) /\
  (forall a B R r, geom_bounded a B R -> 0 < r -> vanishes_near_zero a r ->
     fps_eq a fps_zero).
Proof.
  split; [exact geom_bounded_converges |]. split; [exact factorial_series_diverges |].
  intros a B R r H Hr Hv n. exact (identity_theorem n a B R r H Hr Hv).
Qed.

Print Assumptions evaluation_capstone.
Print Assumptions product_of_values_is_convolution.
Print Assumptions formal_derivative_is_derivative.
