(** * FormalSeriesRing.v — Formal power series as ToS System: the ring, its one product,
      composition as a homomorphism, and the pair exp / log
       Elements: series of rational coefficients (nat -> Q), the powers of X
       Roles:    sum, product, derivative, composition
       Rules:    equality coefficient by coefficient; the laws of a commutative ring;
                 X^i * X^j = X^(i+j); g(0) = 0 for composition
       Status:   the ring laws are gathered as a [ring_theory]; the product is the only one
                 that is linear in each argument, reads only the coefficients up to n, and
                 multiplies the powers of X by adding exponents
       STATUS: 49 Qed, 0 Admitted, 0 axioms
       Author: Horsocrates | Date: December 2026
*)

From Stdlib Require Import QArith Qabs Lqa Lia ZArith Setoid Morphisms Ring.
From ToS Require Import CauchyReal.
From ToS Require Import SeriesConvergence.
From ToS Require Import PowerSeries.
From ToS Require Import CauchyProduct.
From ToS Require Import ExpFunctionalEquation.
From ToS Require Import FormalPowerSeries.

Open Scope Q_scope.

(* ================================================================== *)
(** ** 1. The laws of the ring                                          *)
(* ================================================================== *)

#[export] Instance fps_eq_equivalence : Equivalence fps_eq.
Proof.
  split.
  - intros f n. reflexivity.
  - intros f g H n. symmetry. apply H.
  - intros f g h H1 H2 n. rewrite (H1 n). apply H2.
Qed.

#[export] Instance fps_add_proper : Proper (fps_eq ==> fps_eq ==> fps_eq) fps_add.
Proof. intros f f' Hf g g' Hg n. unfold fps_add. rewrite (Hf n), (Hg n). reflexivity. Qed.

#[export] Instance fps_sub_proper : Proper (fps_eq ==> fps_eq ==> fps_eq) fps_sub.
Proof. intros f f' Hf g g' Hg n. unfold fps_sub. rewrite (Hf n), (Hg n). reflexivity. Qed.

#[export] Instance fps_neg_proper : Proper (fps_eq ==> fps_eq) fps_neg.
Proof. intros f f' Hf n. unfold fps_neg. rewrite (Hf n). reflexivity. Qed.

#[export] Instance fps_mul_proper : Proper (fps_eq ==> fps_eq ==> fps_eq) fps_mul.
Proof.
  intros f f' Hf g g' Hg n. unfold fps_mul.
  rewrite (conv_congr_l f f' g n Hf). apply conv_congr_r. exact Hg.
Qed.

#[export] Instance fps_deriv_proper : Proper (fps_eq ==> fps_eq) fps_deriv.
Proof. intros f f' Hf n. unfold fps_deriv. rewrite (Hf (S n)). reflexivity. Qed.

#[export] Instance fps_scale_proper : Proper (Qeq ==> fps_eq ==> fps_eq) fps_scale.
Proof. intros c c' Hc f f' Hf n. unfold fps_scale. rewrite Hc, (Hf n). reflexivity. Qed.

(** The product distributes over the sum. *)
Lemma fps_mul_add_distr_l : forall f g h,
  fps_eq (fps_mul (fps_add f g) h) (fps_add (fps_mul f h) (fps_mul g h)).
Proof.
  intros f g h n. unfold fps_mul, fps_add, conv. rewrite <- partial_sum_plus.
  apply partial_sum_ext_le. intros i _. ring.
Qed.

(** The formal series form a commutative ring. *)
Theorem fps_ring_theory :
  ring_theory fps_zero fps_one fps_add fps_mul fps_sub fps_neg fps_eq.
Proof.
  constructor.
  - intros f n. unfold fps_add, fps_zero. ring.
  - intros f g n. unfold fps_add. ring.
  - intros f g h n. unfold fps_add. ring.
  - apply fps_mul_one_l.
  - apply fps_mul_comm.
  - intros f g h. symmetry. apply fps_mul_assoc.
  - apply fps_mul_add_distr_l.
  - intros f g n. unfold fps_sub, fps_add, fps_neg. ring.
  - intros f n. unfold fps_add, fps_neg, fps_zero. ring.
Qed.

Lemma fps_ring_ext : ring_eq_ext fps_add fps_mul fps_neg fps_eq.
Proof.
  constructor; [exact fps_add_proper | exact fps_mul_proper | exact fps_neg_proper].
Qed.

Add Ring fps_ring : fps_ring_theory (setoid fps_eq_equivalence fps_ring_ext).

(* ================================================================== *)
(** ** 2. Scalars, finite sums and powers of X                          *)
(* ================================================================== *)

Definition fps_const (c : Q) : FPS := fun n => match n with O => c | S _ => 0 end.

Lemma fps_scale_const : forall c f, fps_eq (fps_scale c f) (fps_mul (fps_const c) f).
Proof.
  intros c f n. unfold fps_scale, fps_mul, conv. destruct n as [| n].
  - cbn [partial_sum fps_const Nat.sub]. reflexivity.
  - rewrite partial_sum_head.
    rewrite (partial_sum_ext_le _ (fun _ => 0)), partial_sum_zero.
    + cbn [fps_const Nat.sub]. ring.
    + intros i _. cbn [fps_const]. ring.
Qed.

Lemma fps_const_0 : fps_eq (fps_const 0) fps_zero.
Proof. intros [| n]; reflexivity. Qed.

Lemma fps_const_1 : fps_eq (fps_const 1) fps_one.
Proof. intros [| n]; reflexivity. Qed.

Lemma fps_const_add : forall a b, fps_eq (fps_const (a + b)) (fps_add (fps_const a) (fps_const b)).
Proof. intros a b [| n]; unfold fps_add; cbn [fps_const]; ring. Qed.

(** The sum F 0 + ... + F n of series. *)
Fixpoint fps_sum (F : nat -> FPS) (n : nat) : FPS :=
  match n with
  | O => F O
  | S m => fps_add (fps_sum F m) (F (S m))
  end.

Lemma fps_sum_coeff : forall F n m, fps_sum F n m == partial_sum (fun k => F k m) n.
Proof.
  intros F n m. induction n as [| n IH]; [reflexivity |].
  cbn [fps_sum partial_sum]. unfold fps_add. rewrite IH. reflexivity.
Qed.

Lemma fps_sum_ext : forall F G n,
  (forall k, (k <= n)%nat -> fps_eq (F k) (G k)) -> fps_eq (fps_sum F n) (fps_sum G n).
Proof.
  intros F G n H. induction n as [| n IH]; cbn [fps_sum]; [apply H; lia |].
  rewrite IH by (intros; apply H; lia). rewrite (H (S n) (le_n _)). reflexivity.
Qed.

(** Coefficients of the powers of X. *)
Lemma fps_X_mul : forall f n, fps_mul fps_X f (S n) == f n.
Proof.
  intros f n. unfold fps_mul, conv. rewrite partial_sum_head.
  destruct n as [| n].
  - cbn [partial_sum fps_X Nat.sub]. ring.
  - rewrite partial_sum_head.
    rewrite (partial_sum_ext_le _ (fun _ => 0)), partial_sum_zero.
    + cbn [fps_X Nat.sub]. ring.
    + intros i _. cbn [fps_X]. ring.
Qed.

Lemma fps_X_mul_0 : forall f, fps_mul fps_X f 0%nat == 0.
Proof. intro f. unfold fps_mul, conv. cbn [partial_sum fps_X]. ring. Qed.

Lemma fps_X_pow_coeff : forall k n, fps_pow fps_X k n == if (k =? n)%nat then 1 else 0.
Proof.
  induction k as [| k IH]; intro n; cbn [fps_pow].
  - destruct n; reflexivity.
  - destruct n as [| n]; [rewrite fps_X_mul_0; reflexivity |].
    rewrite fps_X_mul, IH. reflexivity.
Qed.

Lemma fps_pow_add : forall g i j, fps_eq (fps_pow g (i + j)) (fps_mul (fps_pow g i) (fps_pow g j)).
Proof.
  intros g i j. induction i as [| i IH]; cbn [fps_pow Nat.add].
  - ring.
  - rewrite IH. ring.
Qed.

(* ================================================================== *)
(** ** 3. The product is the only one with these properties             *)
(* ================================================================== *)

(** The part of a series up to the power n. *)
Definition fps_trunc (f : FPS) (n : nat) : FPS :=
  fps_sum (fun k => fps_scale (f k) (fps_pow fps_X k)) n.

Lemma fps_trunc_coeff : forall f n m, (m <= n)%nat -> fps_trunc f n m == f m.
Proof.
  intros f n m Hm. unfold fps_trunc. rewrite fps_sum_coeff.
  assert (H : forall N, partial_sum (fun k => fps_scale (f k) (fps_pow fps_X k) m) N
                        == if (m <=? N)%nat then f m else 0).
  { induction N as [| N IH].
    - cbn [partial_sum]. unfold fps_scale. rewrite fps_X_pow_coeff.
      destruct m; cbn; ring.
    - cbn [partial_sum]. rewrite IH. unfold fps_scale. rewrite fps_X_pow_coeff.
      destruct (Nat.leb_spec m N); destruct (Nat.leb_spec m (S N));
        destruct (Nat.eqb_spec (S N) m); try lia; subst; ring. }
  rewrite H. destruct (Nat.leb_spec m n); [reflexivity | lia].
Qed.

(** A product of series that (1) is linear in each argument, (2) finds its n-th coefficient
    from the coefficients up to n, and (3) adds the exponents of the powers of X. *)
Record SeriesProduct (m : FPS -> FPS -> FPS) : Prop := {
  sp_add_l   : forall f g h, fps_eq (m (fps_add f g) h) (fps_add (m f h) (m g h));
  sp_add_r   : forall f g h, fps_eq (m f (fps_add g h)) (fps_add (m f g) (m f h));
  sp_scale_l : forall c f g, fps_eq (m (fps_scale c f) g) (fps_scale c (m f g));
  sp_scale_r : forall c f g, fps_eq (m f (fps_scale c g)) (fps_scale c (m f g));
  sp_local   : forall f f' g g' n,
      (forall k, (k <= n)%nat -> f k == f' k) -> (forall k, (k <= n)%nat -> g k == g' k) ->
      m f g n == m f' g' n;
  sp_powers  : forall i j, fps_eq (m (fps_pow fps_X i) (fps_pow fps_X j)) (fps_pow fps_X (i + j))
}.

Lemma sp_sum_l : forall m, SeriesProduct m -> forall F h n,
  fps_eq (m (fps_sum F n) h) (fps_sum (fun k => m (F k) h) n).
Proof.
  intros m Hm F h n. induction n as [| n IH]; cbn [fps_sum]; [reflexivity |].
  rewrite (sp_add_l m Hm), IH. reflexivity.
Qed.

Lemma sp_sum_r : forall m, SeriesProduct m -> forall f G n,
  fps_eq (m f (fps_sum G n)) (fps_sum (fun k => m f (G k)) n).
Proof.
  intros m Hm f G n. induction n as [| n IH]; cbn [fps_sum]; [reflexivity |].
  rewrite (sp_add_r m Hm), IH. reflexivity.
Qed.

(** The value of such a product is fixed by the two series. *)
Lemma sp_value : forall m, SeriesProduct m -> forall f g n,
  m f g n == partial_sum (fun i => partial_sum (fun j =>
               f i * (g j * fps_pow fps_X (i + j) n)) n) n.
Proof.
  intros m Hm f g n.
  rewrite (sp_local m Hm f (fps_trunc f n) g (fps_trunc g n) n)
    by (intros; symmetry; apply fps_trunc_coeff; assumption).
  unfold fps_trunc at 1. rewrite (sp_sum_l m Hm _ _ n n), fps_sum_coeff.
  apply partial_sum_ext_le. intros i _.
  rewrite (sp_scale_l m Hm _ _ _ n). unfold fps_scale at 1. unfold fps_trunc.
  rewrite (sp_sum_r m Hm _ _ n n), fps_sum_coeff.
  rewrite <- partial_sum_scale. apply partial_sum_ext_le. intros j _.
  rewrite (sp_scale_r m Hm _ _ _ n). unfold fps_scale.
  rewrite (sp_powers m Hm i j n). reflexivity.
Qed.

(** The convolution is such a product. *)
Theorem conv_is_series_product : SeriesProduct fps_mul.
Proof.
  constructor.
  - intros. ring.
  - intros. ring.
  - intros c f g. rewrite !fps_scale_const. ring.
  - intros c f g. rewrite !fps_scale_const. ring.
  - intros f f' g g' n Hf Hg. unfold fps_mul, conv. apply partial_sum_ext_le.
    intros i Hi. rewrite (Hf i Hi), (Hg (n - i)%nat) by lia. reflexivity.
  - intros i j. symmetry. apply fps_pow_add.
Qed.

(** And it is the only one. *)
Theorem series_product_unique : forall m, SeriesProduct m ->
  forall f g, fps_eq (m f g) (fps_mul f g).
Proof.
  intros m Hm f g n. rewrite (sp_value m Hm f g n).
  symmetry. apply (sp_value fps_mul conv_is_series_product f g n).
Qed.

(* ================================================================== *)
(** ** 4. The derivative                                                *)
(* ================================================================== *)

Lemma fps_deriv_add : forall f g,
  fps_eq (fps_deriv (fps_add f g)) (fps_add (fps_deriv f) (fps_deriv g)).
Proof. intros f g n. unfold fps_deriv, fps_add. ring. Qed.

Lemma fps_deriv_sub : forall f g,
  fps_eq (fps_deriv (fps_sub f g)) (fps_sub (fps_deriv f) (fps_deriv g)).
Proof. intros f g n. unfold fps_deriv, fps_sub. ring. Qed.

Lemma fps_deriv_one : fps_eq (fps_deriv fps_one) fps_zero.
Proof. intro n. unfold fps_deriv, fps_zero. cbn [fps_one]. ring. Qed.

Lemma fps_deriv_X : fps_eq (fps_deriv fps_X) fps_one.
Proof. intros [| n]; unfold fps_deriv; cbn [fps_X fps_one]; [reflexivity | ring]. Qed.

(** The rule of Leibniz as an equality of series. *)
Lemma fps_leibniz : forall f g,
  fps_eq (fps_deriv (fps_mul f g))
         (fps_add (fps_mul (fps_deriv f) g) (fps_mul f (fps_deriv g))).
Proof. intros f g n. unfold fps_mul, fps_add. apply fps_deriv_mul. Qed.

Lemma inject_S_nonzero : forall n, ~ inject_Z (Z.of_nat (S n)) == 0.
Proof.
  intros n H. unfold Qeq in H. cbn [inject_Z Qnum Qden] in H. lia.
Qed.

(** A series is fixed by its constant term and its derivative. *)
Lemma fps_deriv_zero : forall f, fps_eq (fps_deriv f) fps_zero -> f 0%nat == 0 ->
  fps_eq f fps_zero.
Proof.
  intros f Hd H0 [| n]; [exact H0 |].
  specialize (Hd n). unfold fps_deriv, fps_zero in Hd. unfold fps_zero.
  destruct (Qmult_integral _ _ Hd) as [H | H]; [| exact H].
  exfalso. exact (inject_S_nonzero n H).
Qed.

Lemma fps_deriv_determines : forall f g,
  fps_eq (fps_deriv f) (fps_deriv g) -> f 0%nat == g 0%nat -> fps_eq f g.
Proof.
  intros f g Hd H0.
  assert (H : fps_eq (fps_sub f g) fps_zero).
  { apply fps_deriv_zero.
    - rewrite fps_deriv_sub, Hd. ring.
    - unfold fps_sub. rewrite H0. ring. }
  intro n. specialize (H n). unfold fps_sub, fps_zero in H. lra.
Qed.

(* ================================================================== *)
(** ** 5. Composition is a homomorphism                                 *)
(* ================================================================== *)

Lemma fps_compose_proper_l : forall g f f', fps_eq f f' ->
  fps_eq (fps_compose f g) (fps_compose f' g).
Proof. intros g f f' H n. apply fps_compose_congr_l. exact H. Qed.

Lemma fps_compose_add : forall f h g,
  fps_eq (fps_compose (fps_add f h) g) (fps_add (fps_compose f g) (fps_compose h g)).
Proof.
  intros f h g n. unfold fps_compose, fps_add. rewrite <- partial_sum_plus.
  apply partial_sum_ext_le. intros k _. ring.
Qed.

Lemma fps_compose_sub : forall f h g,
  fps_eq (fps_compose (fps_sub f h) g) (fps_sub (fps_compose f g) (fps_compose h g)).
Proof.
  intros f h g n. unfold fps_compose, fps_sub.
  assert (H : partial_sum (fun k => (f k - h k) * fps_pow g k n) n
              + partial_sum (fun k => h k * fps_pow g k n) n
              == partial_sum (fun k => f k * fps_pow g k n) n).
  { rewrite <- partial_sum_plus. apply partial_sum_ext_le. intros k _. ring. }
  lra.
Qed.

Lemma fps_compose_one : forall g, fps_eq (fps_compose fps_one g) fps_one.
Proof.
  intros g n. unfold fps_compose. destruct n as [| n].
  - cbn [partial_sum fps_pow fps_one]. ring.
  - rewrite partial_sum_head.
    rewrite (partial_sum_ext_le _ (fun _ => 0)), partial_sum_zero.
    + cbn [fps_pow fps_one]. ring.
    + intros i _. cbn [fps_one]. ring.
Qed.

Lemma fps_compose_X : forall g, g 0%nat == 0 -> fps_eq (fps_compose fps_X g) g.
Proof.
  intros g Hg n. unfold fps_compose. destruct n as [| n].
  - cbn [partial_sum fps_X]. rewrite Hg. ring.
  - rewrite partial_sum_head. destruct n as [| n].
    + cbn [partial_sum fps_X fps_pow]. rewrite (fps_mul_one_r g 1%nat). ring.
    + rewrite partial_sum_head.
      rewrite (partial_sum_ext_le _ (fun _ => 0)), partial_sum_zero.
      * cbn [fps_X fps_pow]. rewrite (fps_mul_one_r g (S (S n))). ring.
      * intros i _. cbn [fps_X]. ring.
Qed.

(** The chain rule as an equality of series. *)
Lemma fps_chain : forall f g, g 0%nat == 0 ->
  fps_eq (fps_deriv (fps_compose f g))
         (fps_mul (fps_compose (fps_deriv f) g) (fps_deriv g)).
Proof. intros f g Hg n. apply fps_chain_rule. exact Hg. Qed.

(** (f h) o g = (f o g) (h o g): both sides have the same constant term, and by the chain
    rule the coefficient n+1 of the difference is made of the coefficients up to n. *)
Theorem fps_compose_mul : forall g, g 0%nat == 0 -> forall f h,
  fps_eq (fps_compose (fps_mul f h) g) (fps_mul (fps_compose f g) (fps_compose h g)).
Proof.
  intros g Hg.
  assert (H : forall n f h m, (m <= n)%nat ->
    fps_sub (fps_compose (fps_mul f h) g) (fps_mul (fps_compose f g) (fps_compose h g)) m == 0).
  { induction n as [| n IH]; intros f h m Hm.
    - replace m with 0%nat by lia. unfold fps_sub, fps_mul.
      rewrite fps_compose_zero. unfold conv. cbn [partial_sum Nat.sub].
      rewrite !fps_compose_zero. ring.
    - destruct (Nat.eq_dec m (S n)) as [-> | Hne]; [| apply IH; lia].
      set (P := fun u v => fps_sub (fps_compose (fps_mul u v) g)
                                   (fps_mul (fps_compose u g) (fps_compose v g))).
      assert (HD : fps_eq (fps_deriv (P f h))
                (fps_mul (fps_add (P (fps_deriv f) h) (P f (fps_deriv h))) (fps_deriv g))).
      { unfold P. rewrite fps_deriv_sub, fps_chain by exact Hg.
        rewrite (fps_compose_proper_l g _ _ (fps_leibniz f h)), fps_compose_add.
        rewrite fps_leibniz, !fps_chain by exact Hg. ring. }
      specialize (HD n). unfold fps_deriv at 1 in HD.
      assert (HZ : fps_mul (fps_add (P (fps_deriv f) h) (P f (fps_deriv h))) (fps_deriv g) n == 0).
      { unfold fps_mul, conv.
        rewrite (partial_sum_ext_le _ (fun _ => 0)), partial_sum_zero; [reflexivity |].
        intros i Hi. unfold fps_add, P. rewrite !IH by lia. ring. }
      rewrite HZ in HD.
      destruct (Qmult_integral _ _ HD) as [H0 | H0]; [| exact H0].
      exfalso. exact (inject_S_nonzero n H0). }
  intros f h n. specialize (H n f h n (le_n n)). unfold fps_sub in H. lra.
Qed.

(* ================================================================== *)
(** ** 6. exp and log undo one another                                  *)
(* ================================================================== *)

(** exp(-x): the coefficients (-1)^n / n!. *)
Definition expneg_fps : FPS := fun n => Qpow (-(1)) n * / Qfact n.

(** 1 - exp(-x). *)
Definition one_minus_expneg : FPS := fps_sub fps_one expneg_fps.

Lemma expneg_deriv : fps_eq (fps_deriv expneg_fps) (fps_neg expneg_fps).
Proof.
  intro n. assert (H := exp_fps_deriv n). unfold fps_deriv, exp_fps in H.
  unfold fps_deriv, fps_neg, expneg_fps. cbn [Qpow].
  transitivity (- Qpow (-(1)) n * (inject_Z (Z.of_nat (S n)) * / Qfact (S n))); [ring |].
  rewrite H. ring.
Qed.

Lemma expneg_zero : expneg_fps 0%nat == 1.
Proof. reflexivity. Qed.

(** exp(x) exp(-x) = 1. *)
Theorem exp_expneg : fps_eq (fps_mul exp_fps expneg_fps) fps_one.
Proof.
  apply fps_deriv_determines.
  - rewrite fps_leibniz, exp_fps_deriv, expneg_deriv, fps_deriv_one. ring.
  - reflexivity.
Qed.

Lemma one_minus_expneg_zero : one_minus_expneg 0%nat == 0.
Proof. reflexivity. Qed.

Lemma geom_inverse : fps_eq (fps_mul (fps_sub fps_one fps_X) geom_fps) fps_one.
Proof. exact geom_inverse_fps. Qed.

(** -ln(1 - x) at x = 1 - exp(-t) is t. *)
Theorem log_of_exp : fps_eq (fps_compose log1m_fps one_minus_expneg) fps_X.
Proof.
  assert (H0 := one_minus_expneg_zero).
  apply fps_deriv_determines; [| rewrite fps_compose_zero; reflexivity].
  rewrite fps_chain by exact H0.
  rewrite (fps_compose_proper_l _ _ _ log1m_deriv), fps_deriv_X.
  assert (HU : fps_eq (fps_deriv one_minus_expneg) (fps_sub fps_one one_minus_expneg)).
  { unfold one_minus_expneg. rewrite fps_deriv_sub, fps_deriv_one, expneg_deriv. ring. }
  rewrite HU.
  assert (HC := fps_compose_proper_l one_minus_expneg _ _ geom_inverse).
  rewrite fps_compose_mul, fps_compose_sub, fps_compose_one, fps_compose_X in HC by exact H0.
  etransitivity; [| exact HC]. ring.
Qed.

(** 1 - exp(-t) at t = -ln(1 - x) is x. *)
Theorem exp_of_log : fps_eq (fps_compose one_minus_expneg log1m_fps) fps_X.
Proof.
  assert (H0 : log1m_fps 0%nat == 0) by reflexivity.
  assert (HP := fps_compose_proper_l log1m_fps _ _ exp_expneg).
  rewrite fps_compose_mul, fps_compose_one, compose_exp_log1m_is_geom in HP by exact H0.
  assert (HE : fps_eq (fps_compose expneg_fps log1m_fps) (fps_sub fps_one fps_X)).
  { transitivity (fps_mul (fps_mul (fps_sub fps_one fps_X) geom_fps)
                          (fps_compose expneg_fps log1m_fps)).
    - rewrite geom_inverse. ring.
    - transitivity (fps_mul (fps_sub fps_one fps_X)
                            (fps_mul geom_fps (fps_compose expneg_fps log1m_fps))); [ring |].
      rewrite HP. ring. }
  unfold one_minus_expneg. rewrite fps_compose_sub, fps_compose_one, HE. ring.
Qed.

(* ================================================================== *)
(** ** 7. Summary                                                       *)
(* ================================================================== *)

Theorem formal_series_capstone :
  ring_theory fps_zero fps_one fps_add fps_mul fps_sub fps_neg fps_eq /\
  (SeriesProduct fps_mul /\
   forall m, SeriesProduct m -> forall f g, fps_eq (m f g) (fps_mul f g)) /\
  (forall g, g 0%nat == 0 -> forall f h,
     fps_eq (fps_compose (fps_mul f h) g) (fps_mul (fps_compose f g) (fps_compose h g))) /\
  fps_eq (fps_compose log1m_fps one_minus_expneg) fps_X /\
  fps_eq (fps_compose one_minus_expneg log1m_fps) fps_X.
Proof.
  split; [exact fps_ring_theory |].
  split; [split; [exact conv_is_series_product | exact series_product_unique] |].
  split; [exact fps_compose_mul |].
  split; [exact log_of_exp | exact exp_of_log].
Qed.

Print Assumptions formal_series_capstone.
