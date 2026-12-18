(** * FormalSeriesStrictHierarchyAndInversion.v — Strict four-layer series hierarchy,
      unit & compositional inversion, and general formal Cauchy ODEs as ToS System
       Elements: formal power series over Q (nat -> Q), exact polynomial degrees, stagewise
                 approximants of multiplicative inverses, compositional inverses, and ODE flows
       Roles:    four strict layers Poly ⊂≠ Rat ⊂≠ Alg ⊂≠ FPS (with catalan_series in Alg \ Rat);
                 units {f : f 0 <> 0}; series invertible under substitution {g : g 0 = 0 /\ g 1 <> 0};
                 unique solution of causal formal Cauchy problems h' = Phi(h), h(0) = c0
       Rules:    degree-parity obstruction (q - 2Xp)^2 = (1 - 4X) q^2 => 2 deg R <> 2 deg q + 1;
                 associativity of series composition; inverse function derivative law
       STATUS: 57 Qed, 0 Admitted, 0 axioms
       Author: Horsocrates | Date: December 2026
*)

From Stdlib Require Import QArith Qabs Lqa Lia ZArith List Setoid Morphisms Ring.
From ToS Require Import SeriesConvergence.
From ToS Require Import PowerSeries.
From ToS Require Import CauchyProduct.
From ToS Require Import ExpFunctionalEquation.
From ToS Require Import FormalPowerSeries.
From ToS Require Import algebra.FormalSeriesRing.
From ToS Require Import algebra.FormalSeriesLayers.
From ToS Require Import Catalan.
From ToS Require Import Catalan_recurrence.
From ToS Require Import combinatorics.CatalanSeries.

Open Scope Q_scope.

(* ================================================================== *)
(** ** 1. Polynomial closure, exact degree, and Rat ⊂≠ Alg             *)
(* ================================================================== *)

(** Finite sum where at most one index k <= N can be nonzero. *)
Lemma partial_sum_single : forall (f : nat -> Q) (N k : nat),
  (k <= N)%nat ->
  (forall i, (i <= N)%nat -> i <> k -> f i == 0) ->
  partial_sum f N == f k.
Proof.
  intros f N. induction N as [| N IH]; intros k Hk Hz.
  - replace k with 0%nat by lia. reflexivity.
  - cbn [partial_sum]. destruct (Nat.eq_dec k (S N)) as [-> | Hne].
    + rewrite (partial_sum_ext_le f (fun _ => 0) N), partial_sum_zero.
      * ring.
      * intros i Hi. apply Hz; lia.
    + rewrite (IH k ltac:(lia)), (Hz (S N) (le_n _) (not_eq_sym Hne)).
      * ring.
      * intros i Hi Hne'. apply Hz; lia.
Qed.

Lemma is_polynomial_const : forall c, is_polynomial (fps_const c).
Proof.
  intro c. exists 1%nat. intros [| n] Hn; [lia | reflexivity].
Qed.

Lemma is_polynomial_sub : forall f g,
  is_polynomial f -> is_polynomial g -> is_polynomial (fps_sub f g).
Proof.
  intros f g Hf Hg.
  apply (is_polynomial_ext (fps_add f (fps_neg g))); [ring |].
  apply is_polynomial_add; [exact Hf | apply is_polynomial_neg; exact Hg].
Qed.

Lemma is_polynomial_mul : forall f g,
  is_polynomial f -> is_polynomial g -> is_polynomial (fps_mul f g).
Proof.
  intros f g [N HN] [M HM].
  exists (N + M)%nat. intros n Hn. unfold fps_mul, conv.
  rewrite (partial_sum_ext_le _ (fun _ => 0) n), partial_sum_zero; [reflexivity |].
  intros i Hi. destruct (Nat.le_gt_cases N i) as [HiN | HiN].
  - rewrite (HN i HiN). ring.
  - rewrite (HM (n - i)%nat) by lia. ring.
Qed.

Lemma is_polynomial_two : is_polynomial fps_two.
Proof.
  unfold fps_two. apply is_polynomial_add; exact fps_one_polynomial.
Qed.

(** Exact polynomial degree: coefficient d is nonzero and all coefficients above d vanish. *)
Definition has_exact_deg (p : FPS) (d : nat) : Prop :=
  ~ p d == 0 /\ forall n, (d < n)%nat -> p n == 0.

Lemma has_exact_deg_ext : forall p q d,
  fps_eq p q -> has_exact_deg p d -> has_exact_deg q d.
Proof.
  intros p q d Hpq [Hd Hhi]. split.
  - intro Hz. apply Hd. rewrite (Hpq d). exact Hz.
  - intros n Hn. rewrite <- (Hpq n). apply Hhi. exact Hn.
Qed.

Lemma exact_deg_unique : forall p d1 d2,
  has_exact_deg p d1 -> has_exact_deg p d2 -> d1 = d2.
Proof.
  intros p d1 d2 [Hd1 Hhi1] [Hd2 Hhi2].
  destruct (Nat.lt_trichotomy d1 d2) as [Hlt | [Heq | Hgt]].
  - exfalso. apply Hd2. apply Hhi1. exact Hlt.
  - exact Heq.
  - exfalso. apply Hd1. apply Hhi2. exact Hgt.
Qed.

Lemma poly_zero_or_exact_deg_below : forall p N,
  (forall n, (N <= n)%nat -> p n == 0) ->
  fps_eq p fps_zero \/ exists d, (d < N)%nat /\ has_exact_deg p d.
Proof.
  intros p N. induction N as [| N IH]; intro HN.
  - left. intro n. apply HN. lia.
  - destruct (Qeq_dec (p N) 0) as [Hz | Hnz].
    + destruct IH as [H0 | [d [Hd Hdeg]]].
      * intros n Hn. destruct (Nat.eq_dec n N) as [-> | Hne]; [exact Hz | apply HN; lia].
      * left. exact H0.
      * right. exists d. split; [lia | exact Hdeg].
    + right. exists N. split; [lia |]. split; [exact Hnz |].
      intros n Hn. apply HN. lia.
Qed.

(** Constructive exact degree extraction for any nonzero polynomial over Q. *)
Lemma nonzero_poly_exact_deg : forall p,
  is_polynomial p -> nonzero_series p -> exists d, has_exact_deg p d.
Proof.
  intros p [N HN] [k Hk].
  destruct (poly_zero_or_exact_deg_below p N HN) as [H0 | [d [_ Hdeg]]].
  - exfalso. apply Hk. exact (H0 k).
  - exists d. exact Hdeg.
Qed.

(** Squaring a polynomial doubles its exact degree: deg(p^2) = 2 * deg(p). *)
Lemma square_exact_deg : forall p d,
  has_exact_deg p d -> has_exact_deg (fps_mul p p) (2 * d)%nat.
Proof.
  intros p d [Hd Hhi]. split.
  - unfold fps_mul, conv.
    rewrite (partial_sum_single (fun i => p i * p (2 * d - i)%nat) (2 * d) d ltac:(lia)).
    + replace (2 * d - d)%nat with d by lia.
      intro Hz. destruct (Qmult_integral _ _ Hz) as [H | H]; exact (Hd H).
    + intros i Hi Hne.
      destruct (Nat.lt_ge_cases d i) as [Hgt | Hle].
      * rewrite (Hhi i Hgt). ring.
      * rewrite (Hhi (2 * d - i)%nat ltac:(lia)). ring.
  - intros n Hn. unfold fps_mul, conv.
    rewrite (partial_sum_ext_le _ (fun _ => 0) n), partial_sum_zero; [reflexivity |].
    intros i Hi. destruct (Nat.lt_ge_cases d i) as [Hgt | Hle].
    + rewrite (Hhi i Hgt). ring.
    + rewrite (Hhi (n - i)%nat ltac:(lia)). ring.
Qed.

Definition one_minus_4X : FPS :=
  fps_sub fps_one (fps_mul (fps_mul fps_two fps_two) fps_X).

Lemma one_minus_4X_eq :
  fps_eq one_minus_4X (fps_sub fps_one (fps_scale 4 fps_X)).
Proof.
  unfold one_minus_4X, fps_two.
  rewrite fps_scale_const.
  assert (H4 : fps_eq (fps_const 4) (fps_mul (fps_add fps_one fps_one) (fps_add fps_one fps_one))).
  { rewrite <- !fps_const_1, <- fps_const_add, <- fps_const_mul.
    apply fps_const_wd. ring. }
  rewrite H4. reflexivity.
Qed.

(** Multiplying by (1 - 4X) shifts the exact degree by +1: deg((1 - 4X) h) = deg(h) + 1. *)
Lemma one_minus_4X_mul_exact_deg : forall h m,
  has_exact_deg h m -> has_exact_deg (fps_mul one_minus_4X h) (S m).
Proof.
  intros h m [Hm Hhi].
  assert (HE : fps_eq (fps_mul one_minus_4X h)
                      (fps_sub h (fps_scale 4 (fps_mul fps_X h)))).
  { rewrite one_minus_4X_eq, !fps_scale_const. ring. }
  apply (has_exact_deg_ext (fps_sub h (fps_scale 4 (fps_mul fps_X h)))).
  - symmetry. exact HE.
  - split.
    + unfold fps_sub, fps_scale.
      rewrite (Hhi (S m) ltac:(lia)), (fps_X_mul h m).
      intro Hz. apply Hm. lra.
    + intros [| n] Hn; [lia |].
      unfold fps_sub, fps_scale.
      rewrite (Hhi (S n) ltac:(lia)), (fps_X_mul h n), (Hhi n ltac:(lia)). ring.
Qed.

(** Every Catalan coefficient is >= 1, so catalan_series never ends. *)
Lemma catalan_coeff_ge_one : forall n, 1 <= catalan_series n.
Proof.
  destruct (solution_coefficients catalan_series catalan_generating_equation) as [HC0 HCS].
  assert (H : forall n k, (k <= n)%nat -> 1 <= catalan_series k).
  { induction n as [| n IH]; intros k Hk.
    - replace k with 0%nat by lia. lra.
    - destruct (Nat.eq_dec k (S n)) as [-> | Hne]; [| apply IH; lia].
      rewrite (HCS n).
      assert (Hnn : forall i, 0 <= catalan_series i * catalan_series (n - i)%nat).
      { intro i. unfold catalan_series, q_of.
        apply Qmult_le_0_compat; unfold Qle, inject_Z; simpl; lia. }
      apply Qle_trans with (partial_sum (fun i => catalan_series i * catalan_series (n - i)%nat) 0).
      + cbn [partial_sum]. replace (n - 0)%nat with n by lia.
        rewrite HC0. pose proof (IH n (le_n n)). lra.
      + apply partial_sum_le_upper; [exact Hnn | lia]. }
  intro n. exact (H n n (le_n n)).
Qed.

Lemma catalan_never_ends : never_ends catalan_series.
Proof.
  intro N. exists N. split; [lia |].
  pose proof (catalan_coeff_ge_one N). lra.
Qed.

(** catalan_series satisfies 1 - C + X C^2 = 0, so it is algebraic over Q[X]. *)
Theorem catalan_is_algebraic : is_algebraic_series catalan_series.
Proof.
  exists 2%nat, (fun k => match k with
                          | 0%nat => fps_one
                          | 1%nat => fps_neg fps_one
                          | 2%nat => fps_X
                          | _ => fps_zero
                          end).
  split; [| split].
  - intros [| [| [| k]]] Hk;
      [exact fps_one_polynomial
      | apply is_polynomial_neg; exact fps_one_polynomial
      | exact fps_X_polynomial
      | lia].
  - exists 0%nat. split; [lia |]. exists 0%nat. cbn [fps_one]. lra.
  - unfold relation_value. cbn [fps_sum fps_pow].
    assert (HC := catalan_generating_equation).
    transitivity (fps_sub (fps_add fps_one
                    (fps_mul fps_X (fps_mul catalan_series catalan_series))) catalan_series).
    + ring.
    + rewrite <- HC. ring.
Qed.

(** ★ MIDDLE-LAYER SEPARATION: catalan_series is NOT a rational series.
      If q C = p with polynomials p, q and q <> 0, then R := q - 2 X p is a polynomial
      with R^2 = (1 - 4X) q^2, forcing even degree 2 * deg(R) = 2 * deg(q) + 1 (odd). *)
Theorem catalan_not_rational : ~ is_rational_series catalan_series.
Proof.
  intros [p [q [Hp [Hq [Hqn Hqc]]]]].
  set (D := fps_sub fps_one (fps_mul fps_two (fps_mul fps_X catalan_series))).
  assert (HD2 : fps_eq (fps_mul D D) one_minus_4X) by exact catalan_discriminant.
  set (R := fps_sub q (fps_mul fps_two (fps_mul fps_X p))).
  assert (HRpoly : is_polynomial R).
  { unfold R. apply is_polynomial_sub; [exact Hq |].
    apply is_polynomial_mul; [exact is_polynomial_two |].
    apply is_polynomial_mul; [exact fps_X_polynomial | exact Hp]. }
  assert (HRqD : fps_eq R (fps_mul q D)).
  { unfold R, D.
    transitivity (fps_sub q (fps_mul fps_two (fps_mul fps_X (fps_mul q catalan_series)))).
    - rewrite Hqc. reflexivity.
    - ring. }
  assert (HR2 : fps_eq (fps_mul R R) (fps_mul one_minus_4X (fps_mul q q))).
  { rewrite HRqD.
    transitivity (fps_mul (fps_mul D D) (fps_mul q q)); [ring |].
    rewrite HD2. reflexivity. }
  destruct (nonzero_poly_exact_deg q Hq Hqn) as [dq Hdq].
  assert (Hrhs_deg : has_exact_deg (fps_mul one_minus_4X (fps_mul q q)) (S (2 * dq))).
  { apply one_minus_4X_mul_exact_deg. apply square_exact_deg. exact Hdq. }
  assert (HR2_deg : has_exact_deg (fps_mul R R) (S (2 * dq))).
  { apply (has_exact_deg_ext (fps_mul one_minus_4X (fps_mul q q)));
      [symmetry; exact HR2 | exact Hrhs_deg]. }
  destruct HRpoly as [NR HNR].
  destruct (poly_zero_or_exact_deg_below R NR HNR) as [HR0 | [dR [_ HdR]]].
  - destruct HR2_deg as [Hnz _]. apply Hnz.
    assert (Hz : fps_eq (fps_mul R R) fps_zero) by (rewrite HR0; ring).
    exact (Hz (S (2 * dq))).
  - pose proof (square_exact_deg R dR HdR) as Hsq.
    pose proof (exact_deg_unique _ _ _ Hsq HR2_deg) as Hpar.
    lia.
Qed.

(** The completed-square series sqrt(1 - 4X) := 1 - 2 X C is also algebraic and non-rational. *)
Definition sqrt_1m4X_fps : FPS :=
  fps_sub fps_one (fps_mul fps_two (fps_mul fps_X catalan_series)).

Lemma sqrt_1m4X_is_algebraic : is_algebraic_series sqrt_1m4X_fps.
Proof.
  exists 2%nat, (fun k => match k with
                          | 0%nat => fps_neg one_minus_4X
                          | 1%nat => fps_zero
                          | 2%nat => fps_one
                          | _ => fps_zero
                          end).
  split; [| split].
  - intros [| [| [| k]]] Hk;
      [ apply is_polynomial_neg; unfold one_minus_4X;
        apply is_polynomial_sub; [exact fps_one_polynomial |];
        apply is_polynomial_mul; [apply is_polynomial_mul; exact is_polynomial_two | exact fps_X_polynomial]
      | exact is_polynomial_zero
      | exact fps_one_polynomial
      | lia ].
  - exists 2%nat. split; [lia |]. exists 0%nat. cbn [fps_one]. lra.
  - unfold relation_value. cbn [fps_sum fps_pow].
    assert (HD : fps_eq (fps_mul sqrt_1m4X_fps sqrt_1m4X_fps) one_minus_4X)
      by exact catalan_discriminant.
    transitivity (fps_sub (fps_mul sqrt_1m4X_fps sqrt_1m4X_fps) one_minus_4X); [ring |].
    rewrite HD. ring.
Qed.

Lemma sqrt_1m4X_not_rational : ~ is_rational_series sqrt_1m4X_fps.
Proof.
  intros [p [q [Hp [Hq [Hqn HqD]]]]].
  apply catalan_not_rational.
  exists (fps_sub q p), (fps_mul fps_two (fps_mul fps_X q)).
  split; [apply is_polynomial_sub; assumption |].
  split; [apply is_polynomial_mul; [exact is_polynomial_two | apply is_polynomial_mul; [exact fps_X_polynomial | exact Hq]] |].
  split.
  - destruct Hqn as [k Hk]. exists (S k).
    assert (HE : fps_eq (fps_mul fps_two (fps_mul fps_X q)) (fps_scale 2 (fps_mul fps_X q))).
    { unfold fps_two. rewrite fps_scale_const.
      assert (H2 : fps_eq (fps_const 2) (fps_add fps_one fps_one))
        by (intros [| n]; unfold fps_add; cbn [fps_const fps_one]; ring).
      rewrite H2. reflexivity. }
    intro Hz. rewrite (HE (S k)) in Hz. unfold fps_scale in Hz.
    rewrite (fps_X_mul q k) in Hz. apply Hk. lra.
  - assert (HE : fps_eq (fps_mul (fps_mul fps_two (fps_mul fps_X q)) catalan_series)
                        (fps_sub q (fps_mul q sqrt_1m4X_fps))).
    { unfold sqrt_1m4X_fps. ring. }
    rewrite HE, HqD. reflexivity.
Qed.

(** ★★ COMPLETE STRICT FOUR-LAYER HIERARCHY: Poly ⊂≠ Rat ⊂≠ Alg ⊂≠ FPS. *)
Theorem four_layers_strict_hierarchy :
  (forall f, is_polynomial f -> is_rational_series f) /\
  (forall f, is_rational_series f -> is_algebraic_series f) /\
  is_polynomial fps_X /\
  (is_rational_series geom_fps /\ ~ is_polynomial geom_fps) /\
  (is_algebraic_series catalan_series /\ ~ is_rational_series catalan_series) /\
  (~ is_algebraic_series exp_fps /\ ~ is_algebraic_series log1m_fps).
Proof.
  split; [exact polynomial_is_rational |].
  split; [exact rational_is_algebraic |].
  split; [exact fps_X_polynomial |].
  split; [split; [exact geom_is_rational | exact geom_not_polynomial] |].
  split; [split; [exact catalan_is_algebraic | exact catalan_not_rational] |].
  split; [exact exp_not_algebraic | exact log1m_not_algebraic].
Qed.

(* ================================================================== *)
(** ** 2. Multiplicative units of FPS: invertible <-> f(0) <> 0        *)
(* ================================================================== *)

Definition fps_invertible (f : FPS) : Prop :=
  exists g, fps_eq (fps_mul f g) fps_one.

Lemma fps_mul_X_pow_diag : forall f m,
  fps_mul f (fps_pow fps_X m) m == f 0%nat.
Proof.
  intros f m. unfold fps_mul, conv.
  rewrite (partial_sum_single (fun i => f i * fps_pow fps_X m (m - i)%nat) m 0%nat ltac:(lia)).
  - replace (m - 0)%nat with m by lia.
    rewrite fps_X_pow_coeff, Nat.eqb_refl. ring.
  - intros i Hi Hne. rewrite fps_X_pow_coeff.
    destruct (Nat.eqb_spec m (m - i)); [lia | ring].
Qed.

Fixpoint fps_inv_approx (f : FPS) (m : nat) : FPS :=
  match m with
  | O => fps_const (/ f 0%nat)
  | S k =>
      let g := fps_inv_approx f k in
      let c := - (/ f 0%nat) * fps_mul f g (S k) in
      fps_add g (fps_scale c (fps_pow fps_X (S k)))
  end.

Definition fps_inv (f : FPS) : FPS := fun n => fps_inv_approx f n n.

Lemma fps_inv_approx_stable : forall f m j,
  (j <= m)%nat -> fps_inv_approx f (S m) j == fps_inv_approx f m j.
Proof.
  intros f m j Hj. cbn [fps_inv_approx]. unfold fps_add, fps_scale.
  rewrite fps_X_pow_coeff. destruct (Nat.eqb_spec (S m) j); [lia | ring].
Qed.

Lemma fps_inv_approx_agree : forall f n j,
  (j <= n)%nat -> fps_inv f j == fps_inv_approx f n j.
Proof.
  intros f n. induction n as [| n IH]; intros j Hj.
  - replace j with 0%nat by lia. reflexivity.
  - destruct (Nat.eq_dec j (S n)) as [-> | Hne]; [reflexivity |].
    rewrite fps_inv_approx_stable by lia. apply IH. lia.
Qed.

Lemma fps_inv_zero : forall f, fps_inv f 0%nat == / f 0%nat.
Proof. intro f. reflexivity. Qed.

Theorem fps_mul_inv_r : forall f, ~ f 0%nat == 0 ->
  fps_eq (fps_mul f (fps_inv f)) fps_one.
Proof.
  intros f Hf0 n.
  rewrite (sp_local fps_mul conv_is_series_product f f (fps_inv f) (fps_inv_approx f n) n)
    by (intros; [reflexivity | apply fps_inv_approx_agree; assumption] || reflexivity || (apply fps_inv_approx_agree; assumption)).
  destruct n as [| k].
  - cbn [fps_inv_approx]. unfold fps_mul, conv.
    cbn [partial_sum fps_const fps_one Nat.sub]. field. exact Hf0.
  - cbn [fps_inv_approx].
    set (g := fps_inv_approx f k).
    set (c := - (/ f 0%nat) * fps_mul f g (S k)).
    rewrite (sp_add_r fps_mul conv_is_series_product f g _ (S k)). unfold fps_add.
    rewrite (sp_scale_r fps_mul conv_is_series_product c f _ (S k)). unfold fps_scale.
    rewrite fps_mul_X_pow_diag. unfold c. cbn [fps_one]. field. exact Hf0.
Qed.

Theorem fps_mul_inv_l : forall f, ~ f 0%nat == 0 ->
  fps_eq (fps_mul (fps_inv f) f) fps_one.
Proof.
  intros f Hf0. rewrite fps_mul_comm. apply fps_mul_inv_r. exact Hf0.
Qed.

Theorem fps_invertible_iff : forall f,
  fps_invertible f <-> ~ f 0%nat == 0.
Proof.
  intro f. split.
  - intros [g Hfg] Hz.
    specialize (Hfg 0%nat). unfold fps_mul, conv in Hfg.
    cbn [partial_sum fps_one Nat.sub] in Hfg. rewrite Hz in Hfg. lra.
  - intro Hf0. exists (fps_inv f). apply fps_mul_inv_r. exact Hf0.
Qed.

Lemma fps_inv_unique : forall f g1 g2,
  fps_eq (fps_mul f g1) fps_one ->
  fps_eq (fps_mul f g2) fps_one ->
  fps_eq g1 g2.
Proof.
  intros f g1 g2 H1 H2.
  transitivity (fps_mul (fps_mul f g2) g1); [rewrite H2; ring |].
  transitivity (fps_mul (fps_mul f g1) g2); [ring | rewrite H1; ring].
Qed.

Lemma fps_inv_proper : forall f1 f2,
  ~ f1 0%nat == 0 -> fps_eq f1 f2 -> fps_eq (fps_inv f1) (fps_inv f2).
Proof.
  intros f1 f2 Hf1 H12.
  assert (Hf2 : ~ f2 0%nat == 0) by (intro Hz; apply Hf1; rewrite (H12 0%nat); exact Hz).
  apply (fps_inv_unique f2).
  - rewrite <- H12. apply fps_mul_inv_r. exact Hf1.
  - apply fps_mul_inv_r. exact Hf2.
Qed.

(** Quotient derivative rule for inverse series: (1 / f)' = - f' / f^2. *)
Theorem fps_inv_deriv : forall f, ~ f 0%nat == 0 ->
  fps_eq (fps_deriv (fps_inv f))
         (fps_neg (fps_mul (fps_deriv f) (fps_mul (fps_inv f) (fps_inv f)))).
Proof.
  intros f Hf0.
  assert (Hprod : fps_eq (fps_deriv (fps_mul f (fps_inv f))) fps_zero).
  { rewrite (fps_mul_inv_r f Hf0). exact fps_deriv_one. }
  rewrite fps_leibniz in Hprod.
  transitivity (fps_mul (fps_mul f (fps_deriv (fps_inv f))) (fps_inv f)).
  - transitivity (fps_mul (fps_mul f (fps_inv f)) (fps_deriv (fps_inv f))); [| ring].
    rewrite (fps_mul_inv_r f Hf0). ring.
  - assert (Hsub : fps_eq (fps_mul f (fps_deriv (fps_inv f)))
                          (fps_neg (fps_mul (fps_deriv f) (fps_inv f)))).
    { transitivity (fps_sub (fps_add (fps_mul (fps_deriv f) (fps_inv f))
                                     (fps_mul f (fps_deriv (fps_inv f))))
                            (fps_mul (fps_deriv f) (fps_inv f))); [ring |].
      rewrite Hprod. ring. }
    rewrite Hsub. ring.
Qed.

(* ================================================================== *)
(** ** 3. Associativity of composition and compositional inversion     *)
(* ================================================================== *)

#[export] Instance fps_pow_proper : Proper (fps_eq ==> eq ==> fps_eq) fps_pow.
Proof.
  intros g1 g2 Hg k _ <-. induction k as [| k IH]; cbn [fps_pow].
  - reflexivity.
  - apply fps_mul_proper; [exact Hg | exact IH].
Qed.

Lemma fps_compose_proper_r : forall f g1 g2,
  fps_eq g1 g2 -> fps_eq (fps_compose f g1) (fps_compose f g2).
Proof.
  intros f g1 g2 Hg n. unfold fps_compose.
  apply partial_sum_ext_le. intros k _.
  rewrite (fps_pow_proper g1 g2 Hg k k eq_refl n). reflexivity.
Qed.

#[export] Instance fps_compose_proper : Proper (fps_eq ==> fps_eq ==> fps_eq) fps_compose.
Proof.
  intros f1 f2 Hf g1 g2 Hg.
  transitivity (fps_compose f2 g1).
  - apply fps_compose_proper_l. exact Hf.
  - apply fps_compose_proper_r. exact Hg.
Qed.

Lemma fps_compose_zero_l : forall g, fps_eq (fps_compose fps_zero g) fps_zero.
Proof.
  intros g n. unfold fps_compose.
  rewrite (partial_sum_ext_le _ (fun _ => 0) n), partial_sum_zero; [reflexivity |].
  intros i _. unfold fps_zero. ring.
Qed.

Lemma fps_compose_scale : forall c f g,
  fps_eq (fps_compose (fps_scale c f) g) (fps_scale c (fps_compose f g)).
Proof.
  intros c f g n. unfold fps_compose, fps_scale.
  rewrite <- partial_sum_scale. apply partial_sum_ext_le. intros k _. ring.
Qed.

Lemma fps_compose_X_r : forall f, fps_eq (fps_compose f fps_X) f.
Proof.
  intros f n. unfold fps_compose.
  rewrite (partial_sum_single (fun k => f k * fps_pow fps_X k n) n n (le_n n)).
  - rewrite fps_X_pow_coeff, Nat.eqb_refl. ring.
  - intros i Hi Hne. rewrite fps_X_pow_coeff.
    destruct (Nat.eqb_spec i n); [contradiction | ring].
Qed.

(** ★★ ASSOCIATIVITY OF FORMAL COMPOSITION: (f o g) o h == f o (g o h) for g(0) = h(0) = 0. *)
Theorem fps_compose_assoc : forall g h,
  g 0%nat == 0 -> h 0%nat == 0 ->
  forall f, fps_eq (fps_compose (fps_compose f g) h) (fps_compose f (fps_compose g h)).
Proof.
  intros g h Hg Hh.
  assert (Hgh : fps_compose g h 0%nat == 0) by (rewrite fps_compose_zero; exact Hg).
  set (P := fun u => fps_sub (fps_compose (fps_compose u g) h)
                             (fps_compose u (fps_compose g h))).
  assert (H : forall n f m, (m <= n)%nat -> P f m == 0).
  { induction n as [| n IH]; intros f m Hm.
    - replace m with 0%nat by lia. unfold P, fps_sub.
      rewrite !fps_compose_zero. ring.
    - destruct (Nat.eq_dec m (S n)) as [-> | Hne]; [| apply IH; lia].
      assert (HD : fps_eq (fps_deriv (P f))
                (fps_mul (P (fps_deriv f))
                         (fps_mul (fps_compose (fps_deriv g) h) (fps_deriv h)))).
      { unfold P. rewrite fps_deriv_sub.
        rewrite (fps_chain (fps_compose f g) h Hh).
        rewrite (fps_compose_proper_l h _ _ (fps_chain f g Hg)).
        rewrite (fps_compose_mul h Hh).
        rewrite (fps_chain f (fps_compose g h) Hgh).
        rewrite (fps_chain g h Hh).
        ring. }
      specialize (HD n). unfold fps_deriv at 1 in HD.
      assert (HZ : fps_mul (P (fps_deriv f))
                     (fps_mul (fps_compose (fps_deriv g) h) (fps_deriv h)) n == 0).
      { unfold fps_mul at 1, conv.
        rewrite (partial_sum_ext_le _ (fun _ => 0) n), partial_sum_zero; [reflexivity |].
        intros i Hi. rewrite (IH (fps_deriv f) i Hi). ring. }
      rewrite HZ in HD.
      destruct (Qmult_integral _ _ HD) as [H0 | H0]; [| exact H0].
      exfalso. exact (inject_S_nonzero n H0). }
  intros f n. specialize (H n f n (le_n n)). unfold P, fps_sub in H. lra.
Qed.

Lemma fps_pow_local : forall u v k n,
  (forall j, (j <= n)%nat -> u j == v j) ->
  forall m, (m <= n)%nat -> fps_pow u k m == fps_pow v k m.
Proof.
  intros u v k. induction k as [| k IH]; intros n Huv m Hm; cbn [fps_pow].
  - reflexivity.
  - apply (sp_local fps_mul conv_is_series_product); intros j Hj.
    + apply Huv. lia.
    + apply (IH n Huv); lia.
Qed.

Lemma fps_compose_local_r : forall f u v n,
  (forall j, (j <= n)%nat -> u j == v j) ->
  fps_compose f u n == fps_compose f v n.
Proof.
  intros f u v n Huv. unfold fps_compose.
  apply partial_sum_ext_le. intros k _.
  rewrite (fps_pow_local u v k n Huv n (le_n n)). reflexivity.
Qed.

(** Key strict locality: when u(0) = v(0) = 0 and k >= 2, (u^k)_{n+1} depends ONLY on u_1..u_n! *)
Lemma fps_pow_ge2_strict_local : forall u v k n,
  u 0%nat == 0 -> v 0%nat == 0 -> (2 <= k)%nat ->
  (forall j, (j <= n)%nat -> u j == v j) ->
  fps_pow u k (S n) == fps_pow v k (S n).
Proof.
  intros u v [| [| r]] n Hu0 Hv0 Hk Huv; [lia | lia |].
  change (fps_pow u (S (S r)) (S n)) with (fps_mul u (fps_pow u (S r)) (S n)).
  change (fps_pow v (S (S r)) (S n)) with (fps_mul v (fps_pow v (S r)) (S n)).
  unfold fps_mul, conv. apply partial_sum_ext_le. intros i Hi.
  destruct i as [| i'].
  - rewrite Hu0, Hv0. ring.
  - destruct (Nat.eq_dec (S i') (S n)) as [Heq | Hne].
    + rewrite Heq. replace (S n - S n)%nat with 0%nat by lia.
      rewrite (fps_pow_low_order u Hu0 (S r) 0 ltac:(lia)),
              (fps_pow_low_order v Hv0 (S r) 0 ltac:(lia)).
      ring.
    + rewrite (Huv (S i') ltac:(lia)).
      rewrite (fps_pow_local u v (S r) n Huv (S n - S i')%nat ltac:(lia)).
      reflexivity.
Qed.

Definition fps_comp_inv_step (g h : FPS) (n : nat) : FPS :=
  let c := - (/ g 1%nat) * fps_compose g h n in
  fps_add h (fps_scale c (fps_pow fps_X n)).

Fixpoint fps_comp_inv_approx (g : FPS) (m : nat) : FPS :=
  match m with
  | O => fps_zero
  | S m' =>
      match m' with
      | O => fps_scale (/ g 1%nat) fps_X
      | S r => fps_comp_inv_step g (fps_comp_inv_approx g m') (S (S r))
      end
  end.

Definition fps_comp_inv (g : FPS) : FPS :=
  fun n => fps_comp_inv_approx g n n.

Lemma fps_comp_inv_approx_stable : forall g m j,
  (j <= m)%nat -> fps_comp_inv_approx g (S m) j == fps_comp_inv_approx g m j.
Proof.
  intros g [| r] j Hj.
  - replace j with 0%nat by lia. cbn [fps_comp_inv_approx].
    unfold fps_scale, fps_zero. cbn [fps_X]. ring.
  - cbn [fps_comp_inv_approx]. unfold fps_comp_inv_step, fps_add, fps_scale.
    rewrite fps_X_pow_coeff. destruct (Nat.eqb_spec (S (S r)) j); [lia | ring].
Qed.

Lemma fps_comp_inv_approx_agree : forall g n j,
  (j <= n)%nat -> fps_comp_inv g j == fps_comp_inv_approx g n j.
Proof.
  intros g n. induction n as [| n IH]; intros j Hj.
  - replace j with 0%nat by lia. reflexivity.
  - destruct (Nat.eq_dec j (S n)) as [-> | Hne]; [reflexivity |].
    rewrite fps_comp_inv_approx_stable by lia. apply IH. lia.
Qed.

Lemma fps_comp_inv_zero : forall g, fps_comp_inv g 0%nat == 0.
Proof. intro g. reflexivity. Qed.

Lemma fps_comp_inv_one : forall g, fps_comp_inv g 1%nat == / g 1%nat.
Proof.
  intro g. unfold fps_comp_inv. cbn [fps_comp_inv_approx].
  unfold fps_scale. cbn [fps_X]. ring.
Qed.

Lemma fps_comp_inv_approx_zero : forall g m, fps_comp_inv_approx g m 0%nat == 0.
Proof.
  intros g m. rewrite <- (fps_comp_inv_approx_agree g m 0 ltac:(lia)). reflexivity.
Qed.

Lemma fps_comp_inv_step_cancel : forall g h r,
  ~ g 1%nat == 0 -> h 0%nat == 0 ->
  fps_compose g (fps_comp_inv_step g h (S (S r))) (S (S r)) == 0.
Proof.
  intros g h r Hg1 Hh0.
  set (n := S (S r)).
  set (c := - (/ g 1%nat) * fps_compose g h n).
  set (h' := fps_comp_inv_step g h n).
  assert (Hh'0 : h' 0%nat == 0).
  { unfold h', fps_comp_inv_step, fps_add, fps_scale, n.
    rewrite Hh0, fps_X_pow_coeff. cbn [Nat.eqb]. ring. }
  assert (Hagree : forall j, (j <= S r)%nat -> h' j == h j).
  { intros j Hj. unfold h', fps_comp_inv_step, fps_add, fps_scale, n.
    rewrite fps_X_pow_coeff. destruct (Nat.eqb_spec (S (S r)) j); [lia | ring]. }
  assert (Hdiff : fps_compose g h' n - fps_compose g h n == g 1%nat * c).
  { unfold fps_compose. rewrite <- partial_sum_minus.
    rewrite (partial_sum_single
              (fun k => g k * fps_pow h' k n - g k * fps_pow h k n) n 1%nat ltac:(unfold n; lia)).
    - cbn [fps_pow]. rewrite (fps_mul_one_r h' n), (fps_mul_one_r h n).
      unfold h', fps_comp_inv_step, fps_add, fps_scale.
      fold c. rewrite fps_X_pow_coeff, Nat.eqb_refl. ring.
    - intros i Hi Hne. destruct i as [| [| i']].
      + cbn [fps_pow]. ring.
      + contradiction.
      + unfold n. rewrite (fps_pow_ge2_strict_local h' h (S (S i')) (S r) Hh'0 Hh0 ltac:(lia) Hagree).
        ring. }
  assert (Hgc : g 1%nat * c == - fps_compose g h n).
  { unfold c. field. exact Hg1. }
  lra.
Qed.

(** ★★ RIGHT COMPOSITIONAL INVERSE: g o g^{<-1>} == X. *)
Theorem fps_comp_inv_right : forall g,
  g 0%nat == 0 -> ~ g 1%nat == 0 ->
  fps_eq (fps_compose g (fps_comp_inv g)) fps_X.
Proof.
  intros g Hg0 Hg1 n.
  rewrite (fps_compose_local_r g (fps_comp_inv g) (fps_comp_inv_approx g n) n)
    by (intros; apply fps_comp_inv_approx_agree; assumption).
  destruct n as [| [| r]].
  - rewrite fps_compose_zero. exact Hg0.
  - unfold fps_compose. cbn [partial_sum fps_pow fps_comp_inv_approx fps_one fps_X].
    rewrite (fps_mul_one_r (fps_scale (/ g 1%nat) fps_X) 1%nat).
    unfold fps_scale. cbn [fps_X]. field. exact Hg1.
  - change (fps_comp_inv_approx g (S (S r)))
      with (fps_comp_inv_step g (fps_comp_inv_approx g (S r)) (S (S r))).
    cbn [fps_X].
    apply fps_comp_inv_step_cancel; [exact Hg1 | apply fps_comp_inv_approx_zero].
Qed.

(** ★★ LEFT COMPOSITIONAL INVERSE: g^{<-1>} o g == X (derived algebraically via associativity!). *)
Theorem fps_comp_inv_left : forall g,
  g 0%nat == 0 -> ~ g 1%nat == 0 ->
  fps_eq (fps_compose (fps_comp_inv g) g) fps_X.
Proof.
  intros g Hg0 Hg1.
  set (h := fps_comp_inv g).
  assert (Hh0 : h 0%nat == 0) by reflexivity.
  assert (Hh1 : ~ h 1%nat == 0).
  { unfold h. rewrite fps_comp_inv_one. intro Hz.
    assert (H1 : g 1%nat * / g 1%nat == 1) by (field; exact Hg1).
    rewrite Hz in H1. lra. }
  set (u := fps_comp_inv h).
  assert (Hu0 : u 0%nat == 0) by reflexivity.
  assert (Hhu : fps_eq (fps_compose h u) fps_X) by (apply fps_comp_inv_right; assumption).
  assert (Hgh : fps_eq (fps_compose g h) fps_X) by (apply fps_comp_inv_right; assumption).
  assert (Hgu : fps_eq g u).
  { transitivity (fps_compose g fps_X); [symmetry; apply fps_compose_X_r |].
    transitivity (fps_compose g (fps_compose h u)); [rewrite Hhu; reflexivity |].
    transitivity (fps_compose (fps_compose g h) u); [symmetry; apply fps_compose_assoc; assumption |].
    rewrite Hgh. apply fps_compose_X. exact Hu0. }
  rewrite Hgu. exact Hhu.
Qed.

Definition fps_comp_invertible (g : FPS) : Prop :=
  g 0%nat == 0 /\
  exists h, h 0%nat == 0 /\
            fps_eq (fps_compose g h) fps_X /\
            fps_eq (fps_compose h g) fps_X.

(** ★★ FORMAL INVERSE FUNCTION CHARACTERIZATION:
      For g with g(0) = 0, g has a two-sided compositional inverse <-> g(1) <> 0. *)
Theorem fps_comp_invertible_iff : forall g,
  g 0%nat == 0 -> (fps_comp_invertible g <-> ~ g 1%nat == 0).
Proof.
  intros g Hg0. split.
  - intros [_ [h [Hh0 [Hgh _]]]] Hz.
    assert (HD := fps_compose_proper_l fps_X _ _ fps_deriv_X).
    assert (HC := fps_chain g h Hh0 0%nat).
    rewrite (fps_deriv_proper _ _ Hgh 0%nat), (fps_deriv_X 0%nat) in HC.
    unfold fps_mul, conv in HC. cbn [partial_sum fps_one Nat.sub] in HC.
    rewrite fps_compose_zero in HC. unfold fps_deriv in HC.
    change (inject_Z (Z.of_nat 1)) with 1 in HC. rewrite Hz in HC. lra.
  - intro Hg1. split; [exact Hg0 |].
    exists (fps_comp_inv g). split; [exact (fps_comp_inv_zero g) |].
    split; [apply fps_comp_inv_right | apply fps_comp_inv_left]; assumption.
Qed.

Lemma fps_comp_inv_unique : forall g h1 h2,
  g 0%nat == 0 -> h1 0%nat == 0 -> h2 0%nat == 0 ->
  fps_eq (fps_compose h1 g) fps_X ->
  fps_eq (fps_compose g h2) fps_X ->
  fps_eq h1 h2.
Proof.
  intros g h1 h2 Hg0 Hh1 Hh2 H1 H2.
  transitivity (fps_compose h1 fps_X); [symmetry; apply fps_compose_X_r |].
  transitivity (fps_compose h1 (fps_compose g h2)); [rewrite H2; reflexivity |].
  transitivity (fps_compose (fps_compose h1 g) h2); [symmetry; apply fps_compose_assoc; assumption |].
  rewrite H1. apply fps_compose_X. exact Hh2.
Qed.

(** Inverse function derivative formula: (g^{<-1>})' = 1 / (g' o g^{<-1>}). *)
Theorem fps_comp_inv_deriv : forall g,
  g 0%nat == 0 -> ~ g 1%nat == 0 ->
  fps_eq (fps_deriv (fps_comp_inv g))
         (fps_inv (fps_compose (fps_deriv g) (fps_comp_inv g))).
Proof.
  intros g Hg0 Hg1.
  assert (Hh0 : fps_comp_inv g 0%nat == 0) by reflexivity.
  assert (Hchain : fps_eq (fps_mul (fps_compose (fps_deriv g) (fps_comp_inv g))
                                   (fps_deriv (fps_comp_inv g)))
                          fps_one).
  { rewrite <- (fps_chain g (fps_comp_inv g) Hh0).
    rewrite (fps_comp_inv_right g Hg0 Hg1). exact fps_deriv_X. }
  assert (Hnz : ~ fps_compose (fps_deriv g) (fps_comp_inv g) 0%nat == 0).
  { rewrite fps_compose_zero. unfold fps_deriv.
    change (inject_Z (Z.of_nat 1)) with 1. intro Hz. apply Hg1. lra. }
  apply (fps_inv_unique (fps_compose (fps_deriv g) (fps_comp_inv g))).
  - exact Hchain.
  - apply fps_mul_inv_r. exact Hnz.
Qed.

(** Unification: log_of_exp and exp_of_log of Chapter 16.3 are instances of fps_comp_inv! *)
Corollary comp_inv_of_log1m_is_one_minus_expneg :
  fps_eq (fps_comp_inv log1m_fps) one_minus_expneg.
Proof.
  assert (HL0 : log1m_fps 0%nat == 0) by reflexivity.
  assert (HL1 : ~ log1m_fps 1%nat == 0) by (intro H; vm_compute in H; discriminate).
  apply (fps_comp_inv_unique log1m_fps _ _ HL0
           (fps_comp_inv_zero log1m_fps) one_minus_expneg_zero).
  - apply fps_comp_inv_left; assumption.
  - exact log_of_exp.
Qed.

(* ================================================================== *)
(** ** 4. General formal Cauchy problem h' = Phi(h), h(0) = c0         *)
(* ================================================================== *)

(** Non-anticipative (causal) operator on formal power series:
    coefficient n of Phi(u) depends only on coefficients 0..n of u. *)
Definition fps_causal (Phi : FPS -> FPS) : Prop :=
  forall u v n, (forall k, (k <= n)%nat -> u k == v k) -> Phi u n == Phi v n.

Fixpoint fps_ode_approx (Phi : FPS -> FPS) (c0 : Q) (m : nat) : FPS :=
  match m with
  | O => fps_const c0
  | S k =>
      let h := fps_ode_approx Phi c0 k in
      let c := / inject_Z (Z.of_nat (S k)) * Phi h k in
      fps_add h (fps_scale c (fps_pow fps_X (S k)))
  end.

Definition fps_ode_solve (Phi : FPS -> FPS) (c0 : Q) : FPS :=
  fun n => fps_ode_approx Phi c0 n n.

Lemma fps_ode_approx_stable : forall Phi c0 m j,
  (j <= m)%nat -> fps_ode_approx Phi c0 (S m) j == fps_ode_approx Phi c0 m j.
Proof.
  intros Phi c0 m j Hj. cbn [fps_ode_approx]. unfold fps_add, fps_scale.
  rewrite fps_X_pow_coeff. destruct (Nat.eqb_spec (S m) j); [lia | ring].
Qed.

Lemma fps_ode_approx_agree : forall Phi c0 n j,
  (j <= n)%nat -> fps_ode_solve Phi c0 j == fps_ode_approx Phi c0 n j.
Proof.
  intros Phi c0 n. induction n as [| n IH]; intros j Hj.
  - replace j with 0%nat by lia. reflexivity.
  - destruct (Nat.eq_dec j (S n)) as [-> | Hne]; [reflexivity |].
    rewrite fps_ode_approx_stable by lia. apply IH. lia.
Qed.

(** Existence: fps_ode_solve satisfies the formal Cauchy problem h' = Phi(h), h(0) = c0. *)
Theorem fps_ode_solve_spec : forall Phi c0,
  fps_causal Phi ->
  fps_ode_solve Phi c0 0%nat == c0 /\
  fps_eq (fps_deriv (fps_ode_solve Phi c0)) (Phi (fps_ode_solve Phi c0)).
Proof.
  intros Phi c0 Hcaus. split; [reflexivity |].
  intro k. unfold fps_deriv.
  change (fps_ode_solve Phi c0 (S k))
    with (fps_ode_approx Phi c0 (S k) (S k)).
  cbn [fps_ode_approx]. unfold fps_add, fps_scale.
  rewrite (fps_X_pow_coeff (S k) (S k)), Nat.eqb_refl.
  assert (Hhi : forall m n, (m < n)%nat -> fps_ode_approx Phi c0 m n == 0).
  { clear Hcaus k. induction m as [| m' IHm]; intros n Hn.
    - destruct n; [lia | reflexivity].
    - cbn [fps_ode_approx]. unfold fps_add, fps_scale.
      rewrite (IHm n ltac:(lia)), fps_X_pow_coeff.
      destruct (Nat.eqb_spec (S m') n); [lia | ring]. }
  rewrite (Hhi k (S k) ltac:(lia)).
  assert (Hphi : Phi (fps_ode_approx Phi c0 k) k == Phi (fps_ode_solve Phi c0) k).
  { apply Hcaus. intros j Hj. symmetry. apply fps_ode_approx_agree. exact Hj. }
  rewrite Hphi. field. apply inject_S_nonzero.
Qed.

(** Uniqueness: any two formal series solving h' = Phi(h), h(0) = c0 are equal. *)
Theorem fps_ode_unique : forall Phi h1 h2,
  fps_causal Phi ->
  h1 0%nat == h2 0%nat ->
  fps_eq (fps_deriv h1) (Phi h1) ->
  fps_eq (fps_deriv h2) (Phi h2) ->
  fps_eq h1 h2.
Proof.
  intros Phi h1 h2 Hcaus H0 Hd1 Hd2.
  assert (H : forall n k, (k <= n)%nat -> h1 k == h2 k).
  { induction n as [| n IH]; intros k Hk.
    - replace k with 0%nat by lia. exact H0.
    - destruct (Nat.eq_dec k (S n)) as [-> | Hne]; [| apply IH; lia].
      assert (Hphi : Phi h1 n == Phi h2 n) by (apply Hcaus; intros j Hj; apply IH; exact Hj).
      pose proof (Hd1 n) as E1. pose proof (Hd2 n) as E2.
      unfold fps_deriv in E1, E2.
      assert (Ediff : inject_Z (Z.of_nat (S n)) * (h1 (S n) - h2 (S n)) == 0) by lra.
      destruct (Qmult_integral _ _ Ediff) as [Hz | Hz].
      + exfalso. exact (inject_S_nonzero n Hz).
      + lra. }
  intro n. exact (H n n (le_n n)).
Qed.

(** Linear ODE operator Phi(h) = A * h + B is causal, unifying exp_fps and ode_geom_unique! *)
Lemma linear_ode_causal : forall A B : FPS,
  fps_causal (fun h => fps_add (fps_mul A h) B).
Proof.
  intros A B u v n Huv. unfold fps_add.
  rewrite (sp_local fps_mul conv_is_series_product A A u v n)
    by (intros; reflexivity || (apply Huv; assumption)).
  reflexivity.
Qed.

(** Polynomial/Riccati ODE operator Phi(h) = P_0 + P_1 h + ... + P_K h^K is causal! *)
Lemma polynomial_ode_causal : forall (P : nat -> FPS) (K : nat),
  fps_causal (fun h => relation_value P h K).
Proof.
  intros P K u v n Huv. unfold relation_value. rewrite !fps_sum_coeff.
  apply partial_sum_ext_le. intros k _.
  apply (sp_local fps_mul conv_is_series_product); intros j Hj.
  - reflexivity.
  - apply (fps_pow_local u v k n Huv j Hj).
Qed.

Print Assumptions four_layers_strict_hierarchy.
Print Assumptions fps_invertible_iff.
Print Assumptions fps_compose_assoc.
Print Assumptions fps_comp_invertible_iff.
Print Assumptions fps_comp_inv_deriv.
Print Assumptions fps_ode_solve_spec.
Print Assumptions fps_ode_unique.
