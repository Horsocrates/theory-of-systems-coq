(** * MertensDirichletSynthesis.v — Rational Cayley Unit Circle & Complex Log-Euler Mertens 3-4-1 Inequality
    Elements: rational unit-circle phases [cayley_unit tau : TComplex] on S^1(Q);
              complex prime-harmonic log sums [complex_log_prime r z M];
              real-part truncated complex log-Euler series [re_log_euler w u M B].
    Roles:    [cayley_unit]     -> exact rational parameterization ((1-t^2)/(1+t^2), 2t/(1+t^2)) of S^1(Q);
              [double_phase u]  -> height-doubling t |-> 2t via exact complex squaring u_p |-> u_p^2;
              [re_log_euler]    -> truncated Re log zeta(sigma + it) over primes p <= B, harmonics 1..M+1;
              [mertens_f]       -> nonnegative Mertens kernel 2*(1 + cos)^2 uniting 3 + 4*cos + cos(2*theta).
    Rules:    for every unit-norm phase u_p in TComplex and every m >= 1,
              Re((u_p^2)^m) == 2*(Re(u_p^m))^2 - 1 = double_angle_form(Re(u_p^m));
              hence 3*Re log E(sigma) + 4*Re log E(sigma + it) + Re log E(sigma + 2it)
              == sum_{p<=B} sum_{m=1}^{M+1} (w_p^m / m) * mertens_f(Re(u_p^m)) >= 0,
              even when Re log E(sigma + it) < 0; this yields the quantitative de la Vallee-Poussin
              dip-repulsion barrier 4*(- Re log E(sigma + it)) <= 3*Re log E(sigma) + Re log E(sigma + 2it).
    Status:   complete, constructive, 0 axioms, 0 Admitted. Unites TrigInequality.v,
              LogZeta.v, ZeroFreeRegion.v, TComplex.v, and DirichletEtaCriticalStrip.v.

    STATUS: 41 Qed, 0 Admitted, 0 axioms
    Author: Horsocrates | Date: December 2026
*)

From Stdlib Require Import QArith.
From Stdlib Require Import Qabs.
From Stdlib Require Import Lqa.
From Stdlib Require Import Lia.
From Stdlib Require Import ZArith.
From Stdlib Require Import PeanoNat.
From Stdlib Require Import List.
Import ListNotations.

From ToS Require Import SeriesConvergence.
From ToS Require Import stdlib.Primes.
From ToS Require Import stdlib.TComplex.
From ToS Require Import zeta.ZetaProcess.
From ToS Require Import zeta.EulerProduct.
From ToS Require Import zeta.TrigInequality.
From ToS Require Import zeta.LogZeta.
From ToS Require Import zeta.DirichletEtaCriticalStrip.
From ToS Require zeta.ZeroFreeRegion.

Open Scope Q_scope.

(* ========================================================================= *)
(*  PART I: RATIONAL CAYLEY UNIT CIRCLE S^1(Q) & EXACT DE MOIVRE DOUBLE ANGLE *)
(* ========================================================================= *)

Lemma cayley_denom_pos : forall tau : Q, 0 < 1 + tau * tau.
Proof.
  intro tau. pose proof (Qsq_nonneg tau). lra.
Qed.

(** Stereographic / Cayley unit-circle point e(tau) = ((1 - tau^2)/(1 + tau^2), 2*tau/(1 + tau^2)). *)
Definition cayley_unit (tau : Q) : TComplex :=
  mkComplex ((1 - tau * tau) / (1 + tau * tau))
            ((2 * tau) / (1 + tau * tau)).

Theorem cayley_unit_norm_sq : forall tau : Q,
  tc_norm_sq (cayley_unit tau) == 1.
Proof.
  intro tau. unfold tc_norm_sq, cayley_unit. cbn [tc_re tc_im].
  pose proof (cayley_denom_pos tau) as Hd.
  field. lra.
Qed.

Lemma cayley_unit_at_0 : tc_eq (cayley_unit 0) tc_one.
Proof.
  unfold tc_eq, cayley_unit, tc_one. cbn [tc_re tc_im].
  split; field.
Qed.

Lemma cayley_unit_at_1 : tc_eq (cayley_unit 1) tc_i.
Proof.
  unfold tc_eq, cayley_unit, tc_i. cbn [tc_re tc_im].
  split; field.
Qed.

(** Scalar multiplication and integer powers in TComplex. *)
Definition tc_scale (c : Q) (z : TComplex) : TComplex :=
  mkComplex (c * tc_re z) (c * tc_im z).

Fixpoint tc_pow (z : TComplex) (m : nat) : TComplex :=
  match m with
  | O => tc_one
  | S m' => tc_mul z (tc_pow z m')
  end.

Lemma tc_eq_trans : forall z1 z2 z3 : TComplex,
  tc_eq z1 z2 -> tc_eq z2 z3 -> tc_eq z1 z3.
Proof.
  intros z1 z2 z3 [Hr1 Hi1] [Hr2 Hi2]. split; lra.
Qed.

Lemma tc_mul_compat : forall a1 a2 b1 b2 : TComplex,
  tc_eq a1 a2 -> tc_eq b1 b2 -> tc_eq (tc_mul a1 b1) (tc_mul a2 b2).
Proof.
  intros a1 a2 b1 b2 [Hra Hia] [Hrb Hib].
  unfold tc_eq, tc_mul. cbn [tc_re tc_im].
  rewrite Hra, Hia, Hrb, Hib. split; reflexivity.
Qed.

Lemma tc_mul_assoc_eq : forall z1 z2 z3 : TComplex,
  tc_eq (tc_mul (tc_mul z1 z2) z3) (tc_mul z1 (tc_mul z2 z3)).
Proof.
  intros z1 z2 z3. unfold tc_eq, tc_mul. cbn [tc_re tc_im]. split; ring.
Qed.

Lemma tc_mul_comm_eq : forall z1 z2 : TComplex,
  tc_eq (tc_mul z1 z2) (tc_mul z2 z1).
Proof.
  intros z1 z2. unfold tc_eq, tc_mul. cbn [tc_re tc_im]. split; ring.
Qed.

Lemma tc_norm_sq_mul : forall z1 z2 : TComplex,
  tc_norm_sq (tc_mul z1 z2) == tc_norm_sq z1 * tc_norm_sq z2.
Proof.
  intros z1 z2. unfold tc_norm_sq, tc_mul. cbn [tc_re tc_im]. ring.
Qed.

Lemma tc_pow_norm_sq : forall (z : TComplex) (m : nat),
  tc_norm_sq (tc_pow z m) == Qpow (tc_norm_sq z) m.
Proof.
  intros z m. induction m as [|m IH]; simpl.
  - unfold tc_norm_sq, tc_one. cbn [tc_re tc_im]. ring.
  - rewrite tc_norm_sq_mul, IH. reflexivity.
Qed.

Lemma tc_pow_unit_norm : forall (z : TComplex) (m : nat),
  tc_norm_sq z == 1 -> tc_norm_sq (tc_pow z m) == 1.
Proof.
  intros z m Hz. rewrite tc_pow_norm_sq, (Qpow_wd _ 1 m Hz), Qpow_1.
  reflexivity.
Qed.

Lemma tc_pow_one : forall m : nat, tc_eq (tc_pow tc_one m) tc_one.
Proof.
  induction m as [|m IH]; simpl.
  - apply tc_eq_refl.
  - apply tc_eq_trans with (tc_mul tc_one tc_one).
    + apply tc_mul_compat; [apply tc_eq_refl | exact IH].
    + unfold tc_eq, tc_mul, tc_one. cbn [tc_re tc_im]. split; ring.
Qed.

(** Every point on the rational unit circle has real part in [-1, 1]. *)
Lemma unit_circle_in_cos_range : forall z : TComplex,
  tc_norm_sq z == 1 -> in_cos_range (tc_re z).
Proof.
  intros z Hz. unfold in_cos_range.
  unfold tc_norm_sq in Hz.
  pose proof (Qsq_nonneg (tc_im z)) as Him2.
  assert (Hre2 : tc_re z * tc_re z <= 1) by lra.
  split.
  - destruct (Qlt_le_dec (tc_re z) (-(1))) as [Hbad | Hok]; [|exact Hok].
    exfalso.
    assert (Hpos : 1 < - tc_re z) by lra.
    assert (Hgt1 : 1 * (- tc_re z) < (- tc_re z) * (- tc_re z))
      by (apply Qmult_lt_compat_r; lra).
    setoid_replace ((- tc_re z) * (- tc_re z)) with (tc_re z * tc_re z) in Hgt1 by ring.
    lra.
  - destruct (Qlt_le_dec 1 (tc_re z)) as [Hbad | Hok]; [|exact Hok].
    exfalso.
    assert (Hgt1 : 1 * tc_re z < tc_re z * tc_re z)
      by (apply Qmult_lt_compat_r; lra).
    lra.
Qed.

(** Exact complex double-angle identity: if |w|^2 == 1, then Re(w^2) == 2*(Re w)^2 - 1. *)
Theorem unit_circle_double_angle : forall w : TComplex,
  tc_norm_sq w == 1 ->
  tc_re (tc_mul w w) == double_angle_form (tc_re w).
Proof.
  intros w Hw.
  unfold tc_norm_sq in Hw.
  unfold tc_mul, double_angle_form. cbn [tc_re].
  assert (Him2 : tc_im w * tc_im w == 1 - tc_re w * tc_re w) by lra.
  rewrite Him2. ring.
Qed.

(** Power of a product commutes for identical factors: (z * z)^m = z^m * z^m. *)
Lemma tc_pow_mul_comm : forall (a b : TComplex) (m : nat),
  tc_eq (tc_mul a b) (tc_mul b a) ->
  tc_eq (tc_pow (tc_mul a b) m) (tc_mul (tc_pow a m) (tc_pow b m)).
Proof.
  intros a b m Hcomm. induction m as [|m IH]; simpl.
  - unfold tc_eq, tc_mul, tc_one; cbn [tc_re tc_im]; split; ring.
  - apply tc_eq_trans with (tc_mul (tc_mul a b) (tc_mul (tc_pow a m) (tc_pow b m))).
    + apply tc_mul_compat; [apply tc_eq_refl | exact IH].
    + (* Rearrange (a * b) * (a^m * b^m) == (a * a^m) * (b * b^m) by direct ring! *)
      unfold tc_eq, tc_mul; cbn [tc_re tc_im]; split; ring.
Qed.

Theorem tc_pow_square_double_angle : forall (z : TComplex) (m : nat),
  tc_norm_sq z == 1 ->
  tc_re (tc_pow (tc_mul z z) m) == double_angle_form (tc_re (tc_pow z m)).
Proof.
  intros z m Hz.
  destruct (tc_pow_mul_comm z z m (tc_mul_comm_eq z z)) as [Hre _].
  rewrite Hre.
  apply unit_circle_double_angle.
  apply tc_pow_unit_norm. exact Hz.
Qed.

(* ========================================================================= *)
(*  PART II: COMPLEX LOG-EULER DIRICHLET SERIES & BRIDGE TO LogZeta.v        *)
(* ========================================================================= *)

(** Prime phase assignments u : nat -> TComplex. *)
Definition trivial_phase : nat -> TComplex := fun _ => tc_one.

Definition cayley_phase (tau : nat -> Q) : nat -> TComplex :=
  fun p => cayley_unit (tau p).

Definition double_phase (u : nat -> TComplex) : nat -> TComplex :=
  fun p => tc_mul (u p) (u p).

Definition is_unit_phase_on (B : nat) (u : nat -> TComplex) : Prop :=
  forall p : nat, In p (sieve B) -> tc_norm_sq (u p) == 1.

Lemma trivial_phase_is_unit : forall B : nat, is_unit_phase_on B trivial_phase.
Proof.
  intros B p _. unfold trivial_phase, tc_norm_sq, tc_one. cbn [tc_re tc_im]. ring.
Qed.

Lemma cayley_phase_is_unit : forall (B : nat) (tau : nat -> Q),
  is_unit_phase_on B (cayley_phase tau).
Proof.
  intros B tau p _. unfold cayley_phase. apply cayley_unit_norm_sq.
Qed.

Lemma double_phase_is_unit : forall (B : nat) (u : nat -> TComplex),
  is_unit_phase_on B u -> is_unit_phase_on B (double_phase u).
Proof.
  intros B u Hu p Hp. unfold double_phase.
  rewrite tc_norm_sq_mul, (Hu p Hp). ring.
Qed.

(** Single-prime complex logarithmic series: sum_{j=0}^M (r^(j+1)/(j+1)) * z^(j+1). *)
Fixpoint complex_log_prime (r : Q) (z : TComplex) (M : nat) : TComplex :=
  match M with
  | O => tc_scale (log_series_term r 1) (tc_pow z 1)
  | S M' =>
      tc_add (complex_log_prime r z M')
             (tc_scale (log_series_term r (S (S M'))) (tc_pow z (S (S M'))))
  end.

Definition re_log_prime (r : Q) (z : TComplex) (M : nat) : Q :=
  tc_re (complex_log_prime r z M).

Lemma re_log_prime_partial_sum : forall (r : Q) (z : TComplex) (M : nat),
  re_log_prime r z M ==
  partial_sum (fun j => log_series_term r (S j) * tc_re (tc_pow z (S j))) M.
Proof.
  intros r z M. unfold re_log_prime.
  induction M as [|M IH]; simpl.
  - reflexivity.
  - unfold tc_add, tc_scale. cbn [tc_re]. rewrite IH. reflexivity.
Qed.

Lemma partial_sum_Qeq_ext : forall (f g : nat -> Q) (M : nat),
  (forall j, (j <= M)%nat -> f j == g j) ->
  partial_sum f M == partial_sum g M.
Proof.
  intros f g M. induction M as [|M IH]; intro Hext; cbn [partial_sum].
  - apply Hext. lia.
  - rewrite (IH (fun j Hj => Hext j ltac:(lia))), (Hext (S M) (le_n (S M))).
    reflexivity.
Qed.

Lemma partial_sum_linear_comb : forall (c1 c2 c3 : Q) (f1 f2 f3 : nat -> Q) (M : nat),
  c1 * partial_sum f1 M + c2 * partial_sum f2 M + c3 * partial_sum f3 M ==
  partial_sum (fun j => c1 * f1 j + c2 * f2 j + c3 * f3 j) M.
Proof.
  intros c1 c2 c3 f1 f2 f3 M. induction M as [|M IH]; cbn [partial_sum].
  - ring.
  - rewrite <- IH. ring.
Qed.

Lemma partial_sum_nonneg_in : forall (f : nat -> Q) (M : nat),
  (forall j, (j <= M)%nat -> 0 <= f j) -> 0 <= partial_sum f M.
Proof.
  intros f M. induction M as [|M IH]; intro Hnn; cbn [partial_sum].
  - apply Hnn. lia.
  - pose proof (IH (fun j Hj => Hnn j ltac:(lia))).
    pose proof (Hnn (S M) (le_n (S M))). lra.
Qed.

Lemma partial_sum_le_in : forall (f g : nat -> Q) (M : nat),
  (forall j, (j <= M)%nat -> f j <= g j) -> partial_sum f M <= partial_sum g M.
Proof.
  intros f g M. induction M as [|M IH]; intro Hle; cbn [partial_sum].
  - apply Hle. lia.
  - pose proof (IH (fun j Hj => Hle j ltac:(lia))).
    pose proof (Hle (S M) (le_n (S M))). lra.
Qed.

(** At z = 1 (t = 0), re_log_prime agrees identically with LogZeta.log_series_partial. *)
Lemma re_log_prime_at_one : forall (r : Q) (M : nat),
  re_log_prime r tc_one M == log_series_partial r M.
Proof.
  intros r M. rewrite re_log_prime_partial_sum.
  unfold log_series_partial.
  apply partial_sum_Qeq_ext. intros j _.
  destruct (tc_pow_one (S j)) as [Hre _].
  rewrite Hre. change (tc_re tc_one) with 1. ring.
Qed.

(** Fold-left sum helpers matching LogZeta.sum_over_primes. *)
Lemma fold_left_Qplus_init : forall {A : Type} (f : A -> Q) (l : list A) (init : Q),
  fold_left (fun acc x => acc + f x) l init ==
  init + fold_left (fun acc x => acc + f x) l 0.
Proof.
  intros A f l. induction l as [|x l IH]; intro init; simpl.
  - ring.
  - rewrite (IH (init + f x)), (IH (0 + f x)). ring.
Qed.

Lemma sum_over_primes_ext_in : forall (f g : nat -> Q) (B : nat),
  (forall p, In p (sieve B) -> f p == g p) ->
  sum_over_primes f B == sum_over_primes g B.
Proof.
  intros f g B. unfold sum_over_primes.
  induction (sieve B) as [|p ps IH]; intro Hext; simpl.
  - reflexivity.
  - rewrite (fold_left_Qplus_init f ps (0 + f p)).
    rewrite (fold_left_Qplus_init g ps (0 + g p)).
    rewrite (Hext p (or_introl eq_refl)).
    rewrite (IH (fun q Hq => Hext q (or_intror Hq))).
    ring.
Qed.

Lemma sum_over_primes_linear_comb : forall (c1 c2 c3 : Q) (f1 f2 f3 : nat -> Q) (B : nat),
  c1 * sum_over_primes f1 B + c2 * sum_over_primes f2 B + c3 * sum_over_primes f3 B ==
  sum_over_primes (fun p => c1 * f1 p + c2 * f2 p + c3 * f3 p) B.
Proof.
  intros c1 c2 c3 f1 f2 f3 B. unfold sum_over_primes.
  induction (sieve B) as [|p ps IH]; simpl.
  - ring.
  - rewrite (fold_left_Qplus_init f1 ps (0 + f1 p)).
    rewrite (fold_left_Qplus_init f2 ps (0 + f2 p)).
    rewrite (fold_left_Qplus_init f3 ps (0 + f3 p)).
    rewrite (fold_left_Qplus_init (fun q => c1 * f1 q + c2 * f2 q + c3 * f3 q)
                                  ps (0 + (c1 * f1 p + c2 * f2 p + c3 * f3 p))).
    rewrite <- IH. ring.
Qed.

Lemma sum_over_primes_nonneg_in : forall (f : nat -> Q) (B : nat),
  (forall p, In p (sieve B) -> 0 <= f p) -> 0 <= sum_over_primes f B.
Proof.
  intros f B. unfold sum_over_primes.
  induction (sieve B) as [|p ps IH]; intro Hnn; simpl.
  - lra.
  - rewrite (fold_left_Qplus_init f ps (0 + f p)).
    pose proof (Hnn p (or_introl eq_refl)).
    pose proof (IH (fun q Hq => Hnn q (or_intror Hq))).
    lra.
Qed.

Lemma sum_over_primes_le_in : forall (f g : nat -> Q) (B : nat),
  (forall p, In p (sieve B) -> f p <= g p) ->
  sum_over_primes f B <= sum_over_primes g B.
Proof.
  intros f g B. unfold sum_over_primes.
  induction (sieve B) as [|p ps IH]; intro Hle; simpl.
  - lra.
  - rewrite (fold_left_Qplus_init f ps (0 + f p)).
    rewrite (fold_left_Qplus_init g ps (0 + g p)).
    pose proof (Hle p (or_introl eq_refl)).
    pose proof (IH (fun q Hq => Hle q (or_intror Hq))).
    lra.
Qed.

(** Truncated Re log zeta(sigma + it) over primes p <= B and harmonics 1..M+1. *)
Definition re_log_euler (w : nat -> Q) (u : nat -> TComplex) (M B : nat) : Q :=
  sum_over_primes (fun p => re_log_prime (w p) (u p) M) B.

(** Standard integer weight w_int k p = 1 / p^k and rational weight w_rat ps qs prec p. *)
Definition int_prime_weight (k : nat) (p : nat) : Q :=
  1 / nat_power p k.

Definition rat_prime_weight (ps qs prec : nat) (p : nat) : Q :=
  eta_weight ps qs prec p.

(** Exact bridge to LogZeta.v: at trivial_phase (t = 0) and integer k,
    re_log_euler reproduces LogZeta.log_zeta_approx identically. *)
Theorem re_log_euler_at_zero_eq_log_zeta : forall k M B : nat,
  re_log_euler (int_prime_weight k) trivial_phase M B == log_zeta_approx k M B.
Proof.
  intros k M B. unfold re_log_euler, log_zeta_approx, int_prime_weight, trivial_phase.
  apply sum_over_primes_ext_in. intros p _.
  apply re_log_prime_at_one.
Qed.

(* ========================================================================= *)
(*  PART III: THE GENUINE MERTENS 3-4-1 INEQUALITY FOR LOG-EULER SERIES      *)
(* ========================================================================= *)

(** Single-prime 3-4-1 Mertens identity. *)
Lemma mertens_single_prime_identity : forall (r : Q) (z : TComplex) (M : nat),
  tc_norm_sq z == 1 ->
  3 * re_log_prime r tc_one M +
  4 * re_log_prime r z M +
  1 * re_log_prime r (tc_mul z z) M ==
  partial_sum (fun j => log_series_term r (S j) * mertens_f (tc_re (tc_pow z (S j)))) M.
Proof.
  intros r z M Hz.
  rewrite !re_log_prime_partial_sum.
  rewrite partial_sum_linear_comb.
  apply partial_sum_Qeq_ext. intros j _.
  destruct (tc_pow_one (S j)) as [H1 _].
  rewrite H1. change (tc_re tc_one) with 1.
  rewrite (tc_pow_square_double_angle z (S j) Hz).
  set (x := tc_re (tc_pow z (S j))).
  set (a := log_series_term r (S j)).
  setoid_replace (3 * (a * 1) + 4 * (a * x) + 1 * (a * double_angle_form x))
    with (a * (3 + 4 * x + (2 * x * x - 1)))
    by (unfold double_angle_form; ring).
  rewrite trig_form_eq_mertens. reflexivity.
Qed.

(** *** EXACT MERTENS 3-4-1 DIRICHLET-LOG-EULER IDENTITY *** *)
Theorem mertens_dirichlet_log_identity :
  forall (w : nat -> Q) (u : nat -> TComplex) (M B : nat),
    is_unit_phase_on B u ->
    ZeroFreeRegion.mertens_combination
      (re_log_euler w trivial_phase M B)
      (re_log_euler w u M B)
      (re_log_euler w (double_phase u) M B) ==
    sum_over_primes
      (fun p => partial_sum
        (fun j => log_series_term (w p) (S j) * mertens_f (tc_re (tc_pow (u p) (S j)))) M)
      B.
Proof.
  intros w u M B Hu.
  unfold ZeroFreeRegion.mertens_combination, re_log_euler.
  setoid_replace (3 * sum_over_primes (fun p => re_log_prime (w p) (trivial_phase p) M) B +
                  4 * sum_over_primes (fun p => re_log_prime (w p) (u p) M) B +
                  sum_over_primes (fun p => re_log_prime (w p) (double_phase u p) M) B)
    with (3 * sum_over_primes (fun p => re_log_prime (w p) (trivial_phase p) M) B +
          4 * sum_over_primes (fun p => re_log_prime (w p) (u p) M) B +
          1 * sum_over_primes (fun p => re_log_prime (w p) (double_phase u p) M) B)
    by ring.
  rewrite sum_over_primes_linear_comb.
  apply sum_over_primes_ext_in. intros p Hp.
  unfold trivial_phase, double_phase.
  apply mertens_single_prime_identity.
  exact (Hu p Hp).
Qed.

(** *** MAIN THEOREM: MERTENS 3-4-1 INEQUALITY FOR COMPLEX LOG-EULER SERIES *** *)
Theorem mertens_dirichlet_log_nonneg :
  forall (w : nat -> Q) (u : nat -> TComplex) (M B : nat),
    (forall p, In p (sieve B) -> 0 <= w p) ->
    is_unit_phase_on B u ->
    0 <= ZeroFreeRegion.mertens_combination
           (re_log_euler w trivial_phase M B)
           (re_log_euler w u M B)
           (re_log_euler w (double_phase u) M B).
Proof.
  intros w u M B Hw Hu.
  rewrite (mertens_dirichlet_log_identity w u M B Hu).
  apply sum_over_primes_nonneg_in. intros p Hp.
  apply partial_sum_nonneg_in. intros j _.
  apply Qmult_le_0_compat.
  - apply log_series_term_nonneg. exact (Hw p Hp).
  - apply mertens_f_nonneg.
Qed.

(** Concrete specialization to Cayley rational prime phases tau : nat -> Q and integer sigma = k. *)
Corollary mertens_cayley_integer_nonneg :
  forall (k : nat) (tau : nat -> Q) (M B : nat),
    0 <= ZeroFreeRegion.mertens_combination
           (log_zeta_approx k M B)
           (re_log_euler (int_prime_weight k) (cayley_phase tau) M B)
           (re_log_euler (int_prime_weight k) (double_phase (cayley_phase tau)) M B).
Proof.
  intros k tau M B.
  unfold ZeroFreeRegion.mertens_combination.
  rewrite <- re_log_euler_at_zero_eq_log_zeta.
  change (3 * re_log_euler (int_prime_weight k) trivial_phase M B +
          4 * re_log_euler (int_prime_weight k) (cayley_phase tau) M B +
          re_log_euler (int_prime_weight k) (double_phase (cayley_phase tau)) M B)
    with (ZeroFreeRegion.mertens_combination
            (re_log_euler (int_prime_weight k) trivial_phase M B)
            (re_log_euler (int_prime_weight k) (cayley_phase tau) M B)
            (re_log_euler (int_prime_weight k) (double_phase (cayley_phase tau)) M B)).
  apply mertens_dirichlet_log_nonneg.
  - intros p _. unfold int_prime_weight. apply inv_nat_power_nonneg.
  - apply cayley_phase_is_unit.
Qed.

(** Concrete specialization to rational real parts sigma = ps/qs (including sigma = 1 + 1/K -> 1^+). *)
Corollary mertens_cayley_rational_sigma_nonneg :
  forall (ps qs prec : nat) (tau : nat -> Q) (M B : nat),
    (1 <= qs)%nat ->
    0 <= ZeroFreeRegion.mertens_combination
           (re_log_euler (rat_prime_weight ps qs prec) trivial_phase M B)
           (re_log_euler (rat_prime_weight ps qs prec) (cayley_phase tau) M B)
           (re_log_euler (rat_prime_weight ps qs prec) (double_phase (cayley_phase tau)) M B).
Proof.
  intros ps qs prec tau M B Hqs.
  apply mertens_dirichlet_log_nonneg.
  - intros p Hp. unfold rat_prime_weight.
    pose proof (sieve_all_ge_2 B p Hp) as Hp2.
    apply Qlt_le_weak, eta_weight_pos; [exact Hqs | lia].
  - apply cayley_phase_is_unit.
Qed.

(* ========================================================================= *)
(*  PART IV: NEGATIVE DIP WITNESS & DE LA VALLEE-POUSSIN POLE-REPULSION      *)
(* ========================================================================= *)

(** Witness that re_log_euler CAN BE NEGATIVE (contrasting with ZeroFreeRegion.mertens_product_bound,
    which assumed 0 <= b), yet the Mertens 3-4-1 combination remains strictly positive! *)
Example re_log_euler_negative_yet_mertens_nonneg :
  let tau := fun _ : nat => (2 # 1) in
  re_log_euler (int_prime_weight 1) (cayley_phase tau) 0 2 < 0 /\
  0 <= ZeroFreeRegion.mertens_combination
         (log_zeta_approx 1 0 2)
         (re_log_euler (int_prime_weight 1) (cayley_phase tau) 0 2)
         (re_log_euler (int_prime_weight 1) (double_phase (cayley_phase tau)) 0 2).
Proof.
  cbv zeta. split.
  - (* At B = 2 (prime p = 2), M = 0 (first harmonic), tau = 2:
       cayley_unit 2 = (-3/5, 4/5), weight = 1/2, so re_log_euler = (1/2)*(-3/5) = -3/10 < 0 *)
    vm_compute. reflexivity.
  - apply mertens_cayley_integer_nonneg.
Qed.

(** Modulus bound: Re log E(sigma + it) <= Re log E(sigma) for all unit phases. *)
Theorem re_log_euler_le_real_axis :
  forall (w : nat -> Q) (u : nat -> TComplex) (M B : nat),
    (forall p, In p (sieve B) -> 0 <= w p) ->
    is_unit_phase_on B u ->
    re_log_euler w u M B <= re_log_euler w trivial_phase M B.
Proof.
  intros w u M B Hw Hu.
  unfold re_log_euler.
  apply sum_over_primes_le_in. intros p Hp.
  rewrite !re_log_prime_partial_sum.
  apply partial_sum_le_in. intros j _.
  destruct (tc_pow_one (S j)) as [H1 _].
  rewrite H1. change (tc_re tc_one) with 1.
  destruct (unit_circle_in_cos_range (tc_pow (u p) (S j))
              (tc_pow_unit_norm (u p) (S j) (Hu p Hp))) as [_ Hcos_hi].
  pose proof (log_series_term_nonneg (w p) (S j) (Hw p Hp)) as Hterm_nn.
  rewrite (Qmult_comm (log_series_term (w p) (S j)) (tc_re (tc_pow (u p) (S j)))).
  rewrite (Qmult_comm (log_series_term (w p) (S j)) 1).
  apply Qmult_le_compat_r; assumption.
Qed.

(** *** DE LA VALLEE-POUSSIN ZERO-REPULSION BARRIER ***
    For any unit phases u and nonnegative prime weights w:
      - Re log E(sigma + it) <= (3 * Re log E(sigma) + Re log E(sigma + 2it)) / 4.
    Equivalently: if Re log E(sigma + 2it) <= C and 3 * Re log E(sigma) + C < 4 * L,
    then Re log E(sigma + it) CANNOT dip to -L or below! *)
Theorem mertens_repels_deep_dip :
  forall (w : nat -> Q) (u : nat -> TComplex) (M B : nat) (C L : Q),
    (forall p, In p (sieve B) -> 0 <= w p) ->
    is_unit_phase_on B u ->
    re_log_euler w (double_phase u) M B <= C ->
    3 * re_log_euler w trivial_phase M B + C < 4 * L ->
    - L < re_log_euler w u M B.
Proof.
  intros w u M B C L Hw Hu Hc Hbound.
  pose proof (mertens_dirichlet_log_nonneg w u M B Hw Hu) as Hmert.
  unfold ZeroFreeRegion.mertens_combination in Hmert.
  lra.
Qed.

(** Unconditional stage lower bound: Re log E(sigma + it) >= - Re log E(sigma). *)
Corollary re_log_euler_lower_by_real_axis :
  forall (w : nat -> Q) (u : nat -> TComplex) (M B : nat),
    (forall p, In p (sieve B) -> 0 <= w p) ->
    is_unit_phase_on B u ->
    - re_log_euler w trivial_phase M B <= re_log_euler w u M B.
Proof.
  intros w u M B Hw Hu.
  pose proof (mertens_dirichlet_log_nonneg w u M B Hw Hu) as Hmert.
  pose proof (re_log_euler_le_real_axis w (double_phase u) M B Hw
                (double_phase_is_unit B u Hu)) as Hc_le.
  unfold ZeroFreeRegion.mertens_combination in Hmert.
  (* Wait: 3*a + 4*b + c >= 0 and c <= a gives 4*b >= -3*a - c >= -4*a, so b >= -a! *)
  lra.
Qed.

(** Capstone summary of MertensDirichletSynthesis. *)
Theorem mertens_dirichlet_synthesis_summary :
  (forall tau : Q, tc_norm_sq (cayley_unit tau) == 1) /\
  (forall z m, tc_norm_sq z == 1 ->
     tc_re (tc_pow (tc_mul z z) m) == double_angle_form (tc_re (tc_pow z m))) /\
  (forall k M B,
     re_log_euler (int_prime_weight k) trivial_phase M B == log_zeta_approx k M B) /\
  (forall w u M B,
     (forall p, In p (sieve B) -> 0 <= w p) ->
     is_unit_phase_on B u ->
     0 <= ZeroFreeRegion.mertens_combination
            (re_log_euler w trivial_phase M B)
            (re_log_euler w u M B)
            (re_log_euler w (double_phase u) M B)) /\
  (forall w u M B C L,
     (forall p, In p (sieve B) -> 0 <= w p) ->
     is_unit_phase_on B u ->
     re_log_euler w (double_phase u) M B <= C ->
     3 * re_log_euler w trivial_phase M B + C < 4 * L ->
     - L < re_log_euler w u M B).
Proof.
  split; [exact cayley_unit_norm_sq|].
  split; [exact tc_pow_square_double_angle|].
  split; [exact re_log_euler_at_zero_eq_log_zeta|].
  split; [exact mertens_dirichlet_log_nonneg|].
  exact mertens_repels_deep_dip.
Qed.
