(** * FormalSeriesLayers.v — The layers of formal series as ToS System:
      polynomial, rational, algebraic, and the series beyond them
       Elements: formal series with rational coefficients
       Roles:    polynomial (the coefficients end), rational (a polynomial multiple of the
                 series is a polynomial), algebraic (the series satisfies an equation with
                 polynomial coefficients)
       Rules:    polynomial -> rational -> algebraic; 1/(1-x) is rational and its
                 coefficients never end; exp and -ln(1-x) satisfy no algebraic equation
       Status:   a series is an Element of a layer by a finite witness; exp and the logarithm
                 are beyond all three layers
       STATUS: 42 Qed, 0 Admitted, 0 axioms
       Author: Horsocrates | Date: December 2026
*)

From Stdlib Require Import QArith Qabs Lqa Lia ZArith Setoid Morphisms Ring.
From ToS Require Import CauchyReal.
From ToS Require Import SeriesConvergence.
From ToS Require Import PowerSeries.
From ToS Require Import CauchyProduct.
From ToS Require Import ExpFunctionalEquation.
From ToS Require Import FormalPowerSeries.
From ToS Require Import algebra.FormalSeriesRing.

Open Scope Q_scope.

(* ================================================================== *)
(** ** 1. The layers                                                    *)
(* ================================================================== *)

Definition nonzero_series (f : FPS) : Prop := exists n, ~ f n == 0.

(** The coefficients never end: after every place there is a nonzero one. *)
Definition never_ends (f : FPS) : Prop := forall N, exists n, (N <= n)%nat /\ ~ f n == 0.

(** q f = p with polynomials p, q and q not zero. *)
Definition is_rational_series (f : FPS) : Prop :=
  exists p q, is_polynomial p /\ is_polynomial q /\ nonzero_series q /\ fps_eq (fps_mul q f) p.

(** P_0 + P_1 f + ... + P_K f^K, the coefficients are series. *)
Definition relation_value (P : nat -> FPS) (f : FPS) (K : nat) : FPS :=
  fps_sum (fun k => fps_mul (P k) (fps_pow f k)) K.

(** f is a root of an equation with polynomial coefficients that are not all zero. *)
Definition is_algebraic_series (f : FPS) : Prop :=
  exists K P, (forall k, (k <= K)%nat -> is_polynomial (P k)) /\
              (exists k, (k <= K)%nat /\ nonzero_series (P k)) /\
              fps_eq (relation_value P f K) fps_zero.

Lemma never_ends_not_polynomial : forall f, never_ends f -> ~ is_polynomial f.
Proof. intros f H [N HN]. destruct (H N) as [n [Hn Hz]]. apply Hz. apply HN. exact Hn. Qed.

Lemma geom_never_ends : never_ends geom_fps.
Proof. intro N. exists N. split; [lia |]. unfold geom_fps. lra. Qed.

Lemma exp_never_ends : never_ends exp_fps.
Proof.
  intro N. exists N. split; [lia |]. unfold exp_fps.
  assert (0 < / Qfact N) by (apply Qinv_lt_0_compat; apply Qfact_pos). lra.
Qed.

Lemma log1m_never_ends : never_ends log1m_fps.
Proof.
  intro N. exists (S N). split; [lia |]. cbn [log1m_fps]. intro H.
  apply (inject_S_nonzero N).
  transitivity (inject_Z (Z.of_nat (S N)) * (inject_Z (Z.of_nat (S N)) * / inject_Z (Z.of_nat (S N)))).
  - field. apply inject_S_nonzero.
  - rewrite H. ring.
Qed.

(* ================================================================== *)
(** ** 2. Polynomials                                                   *)
(* ================================================================== *)

Lemma is_polynomial_ext : forall f g, fps_eq f g -> is_polynomial f -> is_polynomial g.
Proof. intros f g H [N HN]. exists N. intros n Hn. rewrite <- (H n). apply HN. exact Hn. Qed.

Lemma is_polynomial_zero : is_polynomial fps_zero.
Proof. exists 0%nat. intros n _. reflexivity. Qed.

Lemma is_polynomial_add : forall f g, is_polynomial f -> is_polynomial g -> is_polynomial (fps_add f g).
Proof.
  intros f g [N HN] [M HM]. exists (N + M)%nat. intros n Hn. unfold fps_add.
  rewrite HN, HM by lia. ring.
Qed.

Lemma is_polynomial_scale : forall c f, is_polynomial f -> is_polynomial (fps_scale c f).
Proof.
  intros c f [N HN]. exists N. intros n Hn. unfold fps_scale. rewrite HN by lia. ring.
Qed.

Lemma is_polynomial_deriv : forall f, is_polynomial f -> is_polynomial (fps_deriv f).
Proof.
  intros f [N HN]. exists N. intros n Hn. unfold fps_deriv. rewrite HN by lia. ring.
Qed.

Lemma is_polynomial_neg : forall f, is_polynomial f -> is_polynomial (fps_neg f).
Proof. intros f [N HN]. exists N. intros n Hn. unfold fps_neg. rewrite HN by lia. ring. Qed.

Lemma is_polynomial_sum : forall F n,
  (forall k, (k <= n)%nat -> is_polynomial (F k)) -> is_polynomial (fps_sum F n).
Proof.
  intros F n H. induction n as [| n IH]; cbn [fps_sum]; [apply H; lia |].
  apply is_polynomial_add; [apply IH; intros; apply H; lia | apply H; lia].
Qed.

Lemma is_polynomial_X_pow : forall k, is_polynomial (fps_pow fps_X k).
Proof.
  intro k. exists (S k). intros n Hn. rewrite fps_X_pow_coeff.
  destruct (Nat.eqb_spec k n); [lia | reflexivity].
Qed.

(** polynomial -> rational -> algebraic. *)
Theorem polynomial_is_rational : forall f, is_polynomial f -> is_rational_series f.
Proof.
  intros f H. exists f, fps_one.
  split; [exact H | split; [exact fps_one_polynomial | split]].
  - exists 0%nat. cbn [fps_one]. lra.
  - ring.
Qed.

Theorem rational_is_algebraic : forall f, is_rational_series f -> is_algebraic_series f.
Proof.
  intros f [p [q [Hp [Hq [Hn H]]]]].
  exists 1%nat, (fun k => match k with O => fps_neg p | S _ => q end). split; [| split].
  - intros [| k] _; [apply is_polynomial_neg; exact Hp | exact Hq].
  - exists 1%nat. split; [lia | exact Hn].
  - unfold relation_value. cbn [fps_sum fps_pow]. rewrite <- H. ring.
Qed.

(** 1/(1-x) is rational, and it is not a polynomial. *)
Theorem geom_is_rational : is_rational_series geom_fps.
Proof.
  exists fps_one, (fps_sub fps_one fps_X). split; [exact fps_one_polynomial |].
  split; [| split; [| exact geom_inverse_fps]].
  - exists 2%nat. intros [| [| n]] Hn; [lia | lia |].
    unfold fps_sub. cbn [fps_one fps_X]. ring.
  - exists 0%nat. unfold fps_sub. cbn [fps_one fps_X]. lra.
Qed.

(* ================================================================== *)
(** ** 3. Sums of series                                                *)
(* ================================================================== *)

Lemma fps_sum_head : forall F n,
  fps_eq (fps_sum F (S n)) (fps_add (F 0%nat) (fps_sum (fun k => F (S k)) n)).
Proof.
  intros F n m. unfold fps_add. rewrite !fps_sum_coeff.
  apply (partial_sum_head (fun k => F k m) n).
Qed.

Lemma fps_sum_mul_l : forall c F n,
  fps_eq (fps_mul c (fps_sum F n)) (fps_sum (fun k => fps_mul c (F k)) n).
Proof.
  intros c F n. induction n as [| n IH]; cbn [fps_sum]; [reflexivity |].
  rewrite <- IH. ring.
Qed.

Lemma fps_sum_add : forall F G n,
  fps_eq (fps_sum (fun k => fps_add (F k) (G k)) n) (fps_add (fps_sum F n) (fps_sum G n)).
Proof.
  intros F G n. induction n as [| n IH]; cbn [fps_sum]; [reflexivity |]. rewrite IH. ring.
Qed.

Lemma fps_sum_zero : forall F n,
  (forall k, (k <= n)%nat -> fps_eq (F k) fps_zero) -> fps_eq (fps_sum F n) fps_zero.
Proof.
  intros F n H. induction n as [| n IH]; cbn [fps_sum]; [apply H; lia |].
  rewrite IH by (intros; apply H; lia). rewrite (H (S n) (le_n _)). ring.
Qed.

Lemma fps_sum_deriv : forall F n,
  fps_eq (fps_deriv (fps_sum F n)) (fps_sum (fun k => fps_deriv (F k)) n).
Proof.
  intros F n. induction n as [| n IH]; cbn [fps_sum]; [reflexivity |].
  rewrite fps_deriv_add, IH. reflexivity.
Qed.

Lemma fps_const_mul : forall a b, fps_eq (fps_const (a * b)) (fps_mul (fps_const a) (fps_const b)).
Proof.
  intros a b. rewrite <- fps_scale_const. intros [| n]; unfold fps_scale; cbn [fps_const]; ring.
Qed.

Lemma fps_const_wd : forall a b, a == b -> fps_eq (fps_const a) (fps_const b).
Proof. intros a b H [| n]; cbn [fps_const]; [exact H | reflexivity]. Qed.

(* ================================================================== *)
(** ** 4. A solution of f' = s f satisfies no algebraic equation        *)
(* ================================================================== *)

Definition qn (k : nat) : Q := inject_Z (Z.of_nat k).

Lemma qn_S : forall k, qn (S k) == qn k + 1.
Proof.
  intro k. unfold qn. replace (Z.of_nat (S k)) with (Z.of_nat k + 1)%Z by lia.
  rewrite inject_Z_plus. reflexivity.
Qed.

Lemma qn_lt : forall j k, (j < k)%nat -> qn j < qn k.
Proof. intros j k H. unfold qn. rewrite <- Zlt_Qlt. lia. Qed.

(** A polynomial with P' = c P, c <> 0, is zero. *)
Lemma polynomial_eigen_zero : forall P c, is_polynomial P -> ~ c == 0 ->
  fps_eq (fps_deriv P) (fps_scale c P) -> fps_eq P fps_zero.
Proof.
  intros P c [N HN] Hc HD.
  assert (H : forall j n, (N <= n + j)%nat -> P n == 0).
  { induction j as [| j IH]; intros n Hn; [apply HN; lia |].
    specialize (HD n). unfold fps_deriv, fps_scale in HD. rewrite (IH (S n)) in HD by lia.
    destruct (Qmult_integral c (P n)) as [H | H]; [lra | contradiction | exact H]. }
  intro n. apply (H N n). lia.
Qed.

Section Exponential.

Variable E : FPS.
Variable s : Q.
Hypothesis Hs : ~ s == 0.
Hypothesis HE0 : E 0%nat == 1.
Hypothesis HED : fps_eq (fps_deriv E) (fps_scale s E).

Lemma E_pow_zero : forall k, fps_pow E k 0%nat == 1.
Proof.
  induction k as [| k IH]; [reflexivity |].
  cbn [fps_pow]. unfold fps_mul, conv. cbn [partial_sum Nat.sub]. rewrite HE0, IH. ring.
Qed.

Lemma E_pow_deriv : forall k,
  fps_eq (fps_deriv (fps_pow E k)) (fps_scale (s * qn k) (fps_pow E k)).
Proof.
  induction k as [| k IH]; cbn [fps_pow].
  - rewrite fps_deriv_one. intro n. unfold fps_scale, fps_zero, qn. cbn. ring.
  - rewrite fps_leibniz, IH, HED, !fps_scale_const.
    rewrite (fps_const_wd (s * qn (S k)) (s + s * qn k)) by (rewrite qn_S; ring).
    rewrite fps_const_add. ring.
Qed.

(** The new coefficients: the relation is differentiated and K s times itself is taken off. *)
Definition step (K : nat) (P : nat -> FPS) : nat -> FPS :=
  fun k => fps_add (fps_deriv (P k)) (fps_scale (s * (qn k - qn K)) (P k)).

Lemma step_relation : forall K P n,
  fps_eq (relation_value (step K P) E n)
         (fps_sub (fps_deriv (relation_value P E n))
                  (fps_scale (s * qn K) (relation_value P E n))).
Proof.
  intros K P n. induction n as [| n IH].
  - unfold relation_value, step. cbn [fps_sum].
    rewrite fps_leibniz, E_pow_deriv, !fps_scale_const.
    rewrite (fps_const_wd (s * (qn 0 - qn K)) (s * qn 0 + - (s * qn K))) by ring.
    rewrite fps_const_add.
    assert (HN : fps_eq (fps_const (- (s * qn K))) (fps_neg (fps_const (s * qn K))))
      by (intros [| i]; unfold fps_neg; cbn [fps_const]; ring).
    rewrite HN. ring.
  - unfold relation_value in *. cbn [fps_sum]. rewrite IH. unfold step.
    rewrite !fps_deriv_add, fps_leibniz, E_pow_deriv, !fps_scale_const.
    rewrite (fps_const_wd (s * (qn (S n) - qn K)) (s * qn (S n) + - (s * qn K))) by ring.
    rewrite fps_const_add.
    assert (HN : fps_eq (fps_const (- (s * qn K))) (fps_neg (fps_const (s * qn K))))
      by (intros [| i]; unfold fps_neg; cbn [fps_const]; ring).
    rewrite HN. ring.
Qed.

Lemma relation_zero_drop : forall K P,
  fps_eq (P (S K)) fps_zero -> fps_eq (relation_value P E (S K)) fps_zero ->
  fps_eq (relation_value P E K) fps_zero.
Proof.
  intros K P H0 H. rewrite <- H. unfold relation_value. cbn [fps_sum]. rewrite H0. ring.
Qed.

(** A relation with polynomial coefficients has only zero coefficients. *)
Theorem exponential_relation_zero : forall K P,
  (forall k, (k <= K)%nat -> is_polynomial (P k)) ->
  fps_eq (relation_value P E K) fps_zero ->
  forall k, (k <= K)%nat -> fps_eq (P k) fps_zero.
Proof.
  induction K as [| K IHK]; intros P Hpoly Hrel.
  - intros k Hk. replace k with 0%nat by lia. rewrite <- Hrel.
    unfold relation_value. cbn [fps_sum fps_pow]. ring.
  - destruct (Hpoly (S K) (le_n _)) as [d Hd].
    revert P Hpoly Hrel Hd. induction d as [| d IHd]; intros P Hpoly Hrel Hd.
    + (* the top coefficient is zero: the relation is shorter *)
      assert (Htop : fps_eq (P (S K)) fps_zero) by (intro n; apply Hd; lia).
      assert (Hrel' := relation_zero_drop K P Htop Hrel).
      intros k Hk. destruct (Nat.eq_dec k (S K)) as [-> | Hne]; [exact Htop |].
      apply (IHK P); [intros; apply Hpoly; lia | exact Hrel' | lia].
    + (* the top coefficient loses its highest power *)
      assert (Hall : forall k, (k <= S K)%nat -> fps_eq (step (S K) P k) fps_zero).
      { apply IHd.
        - intros k Hk. apply is_polynomial_add.
          + apply is_polynomial_deriv. apply Hpoly. exact Hk.
          + apply is_polynomial_scale. apply Hpoly. exact Hk.
        - rewrite step_relation, Hrel. rewrite fps_scale_const.
          intro n. unfold fps_sub, fps_deriv, fps_zero.
          assert (HZ := fps_mul_comm (fps_const (s * qn (S K))) (fun _ => 0) n).
          assert (HZ' : fps_mul (fps_const (s * qn (S K))) (fun _ => 0) n == 0).
          { unfold fps_mul, conv. rewrite (partial_sum_ext_le _ (fun _ => 0)), partial_sum_zero;
              [reflexivity | intros; ring]. }
          rewrite HZ'. ring.
        - intros n Hn. unfold step, fps_add, fps_deriv, fps_scale.
          rewrite (Hd (S n)) by lia. ring. }
      assert (Hlow : forall k, (k <= K)%nat -> fps_eq (P k) fps_zero).
      { intros k Hk. apply (polynomial_eigen_zero (P k) (s * (qn (S K) - qn k))).
        - apply Hpoly. lia.
        - assert (Hlt := qn_lt k (S K) ltac:(lia)). intro Hz.
          destruct (Qmult_integral _ _ Hz); [contradiction | lra].
        - intro n. specialize (Hall k ltac:(lia) n).
          unfold step, fps_add, fps_scale, fps_zero in Hall. unfold fps_scale. lra. }
      assert (Htail : forall n, P (S K) (S n) == 0).
      { intro n. specialize (Hall (S K) (le_n _) n).
        unfold step, fps_add, fps_scale, fps_zero, fps_deriv in Hall.
        destruct (Qmult_integral (inject_Z (Z.of_nat (S n))) (P (S K) (S n))) as [H | H];
          [lra | exfalso; exact (inject_S_nonzero n H) | exact H]. }
      assert (Hhead : P (S K) 0%nat == 0).
      { assert (H := Hrel 0%nat). unfold relation_value in H. cbn [fps_sum] in H.
        unfold fps_add in H.
        assert (HS : fps_sum (fun k => fps_mul (P k) (fps_pow E k)) K 0%nat == 0).
        { apply (fps_sum_zero (fun k => fps_mul (P k) (fps_pow E k)) K).
          intros k Hk. rewrite (Hlow k Hk). ring. }
        rewrite HS in H. unfold fps_zero, fps_mul, conv in H. cbn [partial_sum Nat.sub] in H.
        rewrite E_pow_zero in H. lra. }
      intros k Hk. destruct (Nat.eq_dec k (S K)) as [-> | Hne]; [| apply Hlow; lia].
      intros [| n]; [exact Hhead | apply Htail].
Qed.

(* ---- the same for 1 - E ------------------------------------------- *)

(** A polynomial in 1 - E is a polynomial in E with the same top coefficient up to sign. *)
Lemma change_of_base : forall K A,
  (forall k, (k <= K)%nat -> is_polynomial (A k)) ->
  exists B, (forall k, (k <= K)%nat -> is_polynomial (B k)) /\
            fps_eq (relation_value A (fps_sub fps_one E) K) (relation_value B E K) /\
            fps_eq (B K) (fps_scale (Qpow (-(1)) K) (A K)).
Proof.
  induction K as [| K IH]; intros A HA.
  - exists A. split; [exact HA | split].
    + unfold relation_value. cbn [fps_sum fps_pow]. reflexivity.
    + intro n. unfold fps_scale. cbn [Qpow]. ring.
  - destruct (IH (fun k => A (S k))) as [B [HB [HBrel HBtop]]]; [intros; apply HA; lia |].
    set (B1 := fun k => if (k <=? K)%nat then B k else fps_zero).
    exists (fun k => match k with
                     | O => fps_add (A 0%nat) (B 0%nat)
                     | S j => fps_sub (B1 (S j)) (B j)
                     end).
    split; [| split].
    + intros [| j] Hk.
      * apply is_polynomial_add; [apply HA; lia | apply HB; lia].
      * apply (is_polynomial_ext (fps_add (B1 (S j)) (fps_neg (B j)))); [ring |].
        apply is_polynomial_add; [| apply is_polynomial_neg; apply HB; lia].
        unfold B1. destruct (Nat.leb_spec (S j) K); [apply HB; lia | apply is_polynomial_zero].
    + unfold relation_value. rewrite !fps_sum_head. cbn [fps_pow].
      assert (H1 : fps_eq (fps_sum (fun k => fps_mul (A (S k))
                     (fps_mul (fps_sub fps_one E) (fps_pow (fps_sub fps_one E) k))) K)
                   (fps_mul (fps_sub fps_one E) (relation_value B E K))).
      { rewrite <- HBrel. unfold relation_value. rewrite fps_sum_mul_l.
        apply fps_sum_ext. intros k _. ring. }
      assert (H2 : fps_eq (fps_sum (fun k => fps_mul (fps_sub (B1 (S k)) (B k))
                     (fps_mul E (fps_pow E k))) K)
                   (fps_sub (fps_sum (fun k => fps_mul (B1 (S k)) (fps_pow E (S k))) K)
                            (fps_mul E (relation_value B E K)))).
      { unfold relation_value. rewrite fps_sum_mul_l.
        assert (HA2 := fps_sum_add
          (fun k => fps_mul (fps_sub (B1 (S k)) (B k)) (fps_mul E (fps_pow E k)))
          (fun k => fps_mul E (fps_mul (B k) (fps_pow E k))) K).
        assert (HA3 : fps_eq (fps_sum (fun k => fps_add
             (fps_mul (fps_sub (B1 (S k)) (B k)) (fps_mul E (fps_pow E k)))
             (fps_mul E (fps_mul (B k) (fps_pow E k)))) K)
             (fps_sum (fun k => fps_mul (B1 (S k)) (fps_pow E (S k))) K)).
        { apply fps_sum_ext. intros k _. cbn [fps_pow]. ring. }
        rewrite HA3 in HA2. rewrite HA2. ring. }
      rewrite H1, H2.
      assert (H3 : fps_eq (relation_value B E K)
                     (fps_add (fps_mul (B 0%nat) fps_one)
                        (fps_sum (fun k => fps_mul (B1 (S k)) (fps_pow E (S k))) K))).
      { assert (HS : fps_eq (fps_sum (fun k => fps_mul (B1 k) (fps_pow E k)) (S K))
                            (relation_value B E K)).
        { cbn [fps_sum]. unfold relation_value.
          rewrite (fps_sum_ext _ (fun k => fps_mul (B k) (fps_pow E k)) K).
          - unfold B1. destruct (Nat.leb_spec (S K) K); [lia |]. ring.
          - intros k Hk. unfold B1. destruct (Nat.leb_spec k K); [reflexivity | lia]. }
        rewrite <- HS, fps_sum_head. cbn [fps_pow]. unfold B1 at 1.
        destruct (Nat.leb_spec 0 K); [reflexivity | lia]. }
      set (T := fps_sum (fun k => fps_mul (B1 (S k)) (fps_pow E (S k))) K) in *.
      rewrite H3. ring.
    + unfold B1. destruct (Nat.leb_spec (S K) K); [lia |].
      transitivity (fps_neg (B K)); [ring |]. rewrite HBtop.
      intro n. unfold fps_neg, fps_scale. cbn [Qpow]. ring.
Qed.

Lemma qpow_m1_nonzero : forall K, ~ Qpow (-(1)) K == 0.
Proof.
  induction K as [| K IH]; cbn [Qpow]; [lra |]. intro H. apply IH. lra.
Qed.

Theorem one_minus_relation_zero : forall K A,
  (forall k, (k <= K)%nat -> is_polynomial (A k)) ->
  fps_eq (relation_value A (fps_sub fps_one E) K) fps_zero ->
  forall k, (k <= K)%nat -> fps_eq (A k) fps_zero.
Proof.
  assert (Top : forall K A, (forall k, (k <= K)%nat -> is_polynomial (A k)) ->
            fps_eq (relation_value A (fps_sub fps_one E) K) fps_zero -> fps_eq (A K) fps_zero).
  { intros K A HA Hrel. destruct (change_of_base K A HA) as [B [HB [HBrel HBtop]]].
    rewrite HBrel in Hrel.
    assert (H0 := exponential_relation_zero K B HB Hrel K (le_n K)).
    intro n. specialize (HBtop n). rewrite (H0 n) in HBtop. unfold fps_scale, fps_zero in *.
    destruct (Qmult_integral (Qpow (-(1)) K) (A K n)) as [H | H];
      [lra | exfalso; exact (qpow_m1_nonzero K H) | exact H]. }
  induction K as [| K IH]; intros A HA Hrel k Hk.
  - replace k with 0%nat by lia. apply (Top 0%nat); assumption.
  - assert (HT := Top (S K) A HA Hrel).
    destruct (Nat.eq_dec k (S K)) as [-> | Hne]; [exact HT |].
    apply (IH A); [intros; apply HA; lia | | lia].
    rewrite <- Hrel. unfold relation_value. cbn [fps_sum]. rewrite HT. ring.
Qed.

End Exponential.

(* ================================================================== *)
(** ** 5. exp is beyond the algebraic layer                             *)
(* ================================================================== *)

Theorem exp_not_algebraic : ~ is_algebraic_series exp_fps.
Proof.
  intros [K [P [HP [[k [Hk [n Hn]]] Hrel]]]]. apply Hn.
  apply (exponential_relation_zero exp_fps 1 ltac:(lra) ltac:(reflexivity)) with (K := K);
    [| exact HP | exact Hrel | exact Hk].
  intro m. rewrite (exp_fps_deriv m). unfold fps_scale. ring.
Qed.

Corollary exp_not_rational : ~ is_rational_series exp_fps.
Proof. intro H. apply exp_not_algebraic. apply rational_is_algebraic. exact H. Qed.

(* ================================================================== *)
(** ** 6. The logarithm is beyond it too                                *)
(* ================================================================== *)

Lemma fps_compose_pow : forall g, g 0%nat == 0 -> forall f k,
  fps_eq (fps_compose (fps_pow f k) g) (fps_pow (fps_compose f g) k).
Proof.
  intros g Hg f k. induction k as [| k IH]; cbn [fps_pow]; [apply fps_compose_one |].
  rewrite fps_compose_mul, IH by exact Hg. reflexivity.
Qed.

Lemma fps_compose_sum : forall g F n,
  fps_eq (fps_compose (fps_sum F n) g) (fps_sum (fun k => fps_compose (F k) g) n).
Proof.
  intros g F n. induction n as [| n IH]; cbn [fps_sum]; [reflexivity |].
  rewrite fps_compose_add, IH. reflexivity.
Qed.

(** A polynomial composed with g is the finite sum of its terms. *)
Lemma polynomial_compose : forall g, g 0%nat == 0 -> forall p d,
  (forall n, (d < n)%nat -> p n == 0) ->
  fps_eq (fps_compose p g) (fps_sum (fun i => fps_scale (p i) (fps_pow g i)) d).
Proof.
  intros g Hg p d Hp n. rewrite fps_sum_coeff. unfold fps_compose, fps_scale.
  rewrite (partial_sum_extend_zero (fun k => p k * fps_pow g k n) (n + d) n ltac:(lia)).
  - symmetry. apply (partial_sum_extend_zero (fun k => p k * fps_pow g k n) (n + d) d ltac:(lia)).
    intros k Hk _. rewrite (Hp k Hk). ring.
  - intros k Hk _. rewrite (fps_pow_low_order g Hg k n Hk). ring.
Qed.

Lemma common_degree : forall P K, (forall k, (k <= K)%nat -> is_polynomial (P k)) ->
  exists d, forall k, (k <= K)%nat -> forall n, (d < n)%nat -> P k n == 0.
Proof.
  intros P K. induction K as [| K IH]; intro H.
  - destruct (H 0%nat (le_n _)) as [d Hd]. exists d. intros k Hk n Hn.
    replace k with 0%nat by lia. apply Hd. lia.
  - destruct IH as [d Hd]; [intros; apply H; lia |].
    destruct (H (S K) (le_n _)) as [d' Hd']. exists (d + d')%nat. intros k Hk n Hn.
    destruct (Nat.eq_dec k (S K)) as [-> | Hne]; [apply Hd'; lia | apply Hd; lia].
Qed.

Theorem log1m_not_algebraic : ~ is_algebraic_series log1m_fps.
Proof.
  intros [K [P [HP [[k0 [Hk0 [n0 Hn0]]] Hrel]]]].
  destruct (common_degree P K HP) as [d Hd].
  assert (HU := one_minus_expneg_zero).
  set (U := one_minus_expneg) in *.
  set (A := fun i => fps_sum (fun k => fps_scale (P k i) (fps_pow fps_X k)) K).
  (* the relation at x = 1 - exp(-t) is a relation between t and 1 - exp(-t) *)
  assert (Hrel' : fps_eq (relation_value A U d) fps_zero).
  { assert (HC := fps_compose_proper_l U _ _ Hrel). unfold relation_value in HC.
    rewrite fps_compose_sum in HC.
    assert (HZ : fps_eq (fps_compose fps_zero U) fps_zero).
    { intro n. unfold fps_compose. rewrite (partial_sum_ext_le _ (fun _ => 0)), partial_sum_zero;
        [reflexivity | intros; unfold fps_zero; ring]. }
    rewrite HZ in HC. rewrite <- HC.
    rewrite (fps_sum_ext _ (fun k => fps_sum (fun i =>
               fps_mul (fps_scale (P k i) (fps_pow U i)) (fps_pow fps_X k)) d) K).
    - intro n. unfold relation_value. rewrite !fps_sum_coeff.
      rewrite (partial_sum_ext_le _ (fun i => partial_sum (fun k =>
                 fps_mul (fps_scale (P k i) (fps_pow U i)) (fps_pow fps_X k) n) K) d).
      + rewrite partial_sum_swap. apply partial_sum_ext_le. intros k _.
        rewrite fps_sum_coeff. reflexivity.
      + intros i _. unfold A.
        rewrite <- (fps_sum_coeff (fun k =>
                      fps_mul (fps_scale (P k i) (fps_pow U i)) (fps_pow fps_X k)) K n).
        rewrite (fps_mul_comm _ _ n), (fps_sum_mul_l _ _ _ n).
        apply fps_sum_ext. intros k _. rewrite !fps_scale_const. ring.
    - intros k Hk. rewrite fps_compose_mul by exact HU.
      rewrite fps_compose_pow by exact HU.
      rewrite (polynomial_compose U HU (P k) d (Hd k Hk)).
      assert (HX : fps_eq (fps_pow (fps_compose log1m_fps U) k) (fps_pow fps_X k)).
      { clear. induction k as [| k IH]; cbn [fps_pow]; [reflexivity |].
        rewrite IH. unfold U. rewrite log_of_exp. reflexivity. }
      rewrite HX, fps_mul_comm, fps_sum_mul_l. apply fps_sum_ext. intros i _. ring. }
  (* so every A i is zero, and its coefficients are the coefficients of the P k *)
  assert (HAll : forall i, (i <= d)%nat -> fps_eq (A i) fps_zero).
  { apply (one_minus_relation_zero expneg_fps (-(1)) ltac:(lra) ltac:(reflexivity)).
    - intro n. rewrite (expneg_deriv n). unfold fps_neg, fps_scale. ring.
    - intros i _. unfold A. apply is_polynomial_sum. intros k _.
      apply is_polynomial_scale. apply is_polynomial_X_pow.
    - exact Hrel'. }
  apply Hn0. destruct (Nat.le_gt_cases n0 d) as [Hle | Hgt]; [| apply Hd; assumption].
  assert (H := HAll n0 Hle k0). unfold A in H.
  assert (HT := fps_trunc_coeff (fun k => P k n0) K k0 Hk0). unfold fps_trunc in HT.
  rewrite <- HT. exact H.
Qed.

Corollary log1m_not_rational : ~ is_rational_series log1m_fps.
Proof. intro H. apply log1m_not_algebraic. apply rational_is_algebraic. exact H. Qed.

(* ================================================================== *)
(** ** 7. Summary                                                       *)
(* ================================================================== *)

Theorem layers_capstone :
  (forall f, is_polynomial f -> is_rational_series f) /\
  (forall f, is_rational_series f -> is_algebraic_series f) /\
  (is_rational_series geom_fps /\ never_ends geom_fps /\ ~ is_polynomial geom_fps) /\
  (never_ends exp_fps /\ ~ is_algebraic_series exp_fps) /\
  (never_ends log1m_fps /\ ~ is_algebraic_series log1m_fps).
Proof.
  split; [exact polynomial_is_rational |]. split; [exact rational_is_algebraic |].
  split; [split; [exact geom_is_rational | split; [exact geom_never_ends | exact geom_not_polynomial]] |].
  split; split; [exact exp_never_ends | exact exp_not_algebraic |
                 exact log1m_never_ends | exact log1m_not_algebraic].
Qed.

Print Assumptions layers_capstone.
