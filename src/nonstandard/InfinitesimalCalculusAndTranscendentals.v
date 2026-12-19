(** * InfinitesimalCalculusAndTranscendentals.v — direct st-calculus, converse without omniscience premises under a secant modulus, LPO on a spike family, and shadows of exp and ln

    Elements: functions f : Q -> Q; infinitesimal nonzero steps h : GProc (step h);
              Taylor partial sums exp_partial n x and ln1p_partial n u; CauchySeq reals
    Roles:    one_shadow f x L = universal infinitesimal derivative;
              locally_lipschitz_secant & locally_convex_secant = regularity regimes needing NO LPO_omega;
              spike_fn g = Qeq-extensional Brouwerian spike family whose differentiability at 0 is equivalent to LPO;
              exp_real x = Part-IV CauchySeq shadow of the exponential difference quotient
    Rules:    sum, Leibniz product, reciprocal, quotient, and Caratheodory-perturbation chain rules hold
              directly on one_shadow; for functions with a locally Lipschitz secant EVEN ONE step delta
              gives has_derivative at 0 axioms without LPO_omega, and for functions with monotone secant
              slopes (as convex functions have) the two steps +delta and -delta suffice; for arbitrary
              f : Q -> Q the premise LPO_omega is replaced by MP_antitone_sigma1, which LPO_omega implies;
              that every Qeq-extensional spike_fn g has derivative 0 at 0 is equivalent to LPO; the
              stage-coupled difference quotients of exp at 0 and of ln at 1 have shadow 1, and the quotient
              of exp at any x in Q differs from the n-th term of exp_real x by a quantity tending to 0
    P4:       the premise LPO_omega of DerivativeEveryInfinitesimal.v is not needed where the secant
              has a modulus: polynomials, functions with a locally Lipschitz secant, functions with
              monotone secant slopes, and the series quotients of exp and ln treated here stay at 0 axioms.

    STATUS: 70 Qed, 0 Admitted, 0 axioms
    Author: Horsocrates | Date: December 2026
*)

From Stdlib Require Import QArith Qabs Lqa ZArith Lia Arith Bool List ConstructiveEpsilon.
Import ListNotations.
From ToS Require Import CauchyReal SeriesConvergence Differentiation.
From ToS Require Import foundation.RoleLimitLadder.
From ToS Require Import nonstandard.GermInfinitesimal nonstandard.GermRing.
From ToS Require Import nonstandard.DerivativeEveryInfinitesimal.
From ToS Require nonstandard.StandardPart nonstandard.UltrafilterMeasure nonstandard.GermFieldByMeasure.

Open Scope Q_scope.

(* ================================================================== *)
(** ** 1. Algebra of StandardPart.converges and direct one_shadow     *)
(* ================================================================== *)

Lemma qmult_le_l_nonneg : forall x y z : Q,
  x <= y -> 0 <= z -> z * x <= z * y.
Proof.
  intros x y z Hxy Hz. rewrite !(Qmult_comm z). apply Qmult_le_compat_r; assumption.
Qed.

Lemma converges_qabs_iff : forall (x : GProc) (L : Q),
  StandardPart.converges x L <->
  (forall eps, 0 < eps -> exists N, forall n, (N <= n)%nat -> Qabs (x n - L) < eps).
Proof.
  intros x L. split; intros H eps Heps; destruct (H eps Heps) as [N HN]; exists N; intros n Hn.
  - apply Qabs_Qlt_condition. exact (HN n Hn).
  - apply Qabs_Qlt_condition. exact (HN n Hn).
Qed.

Lemma converges_ext : forall (x y : GProc) (L : Q),
  (forall n, x n == y n) -> StandardPart.converges x L -> StandardPart.converges y L.
Proof.
  intros x y L Heq Hx eps Heps.
  destruct (Hx eps Heps) as [N HN]. exists N. intros n Hn.
  pose proof (HN n Hn) as [A B]. pose proof (Heq n). split; lra.
Qed.

Lemma converges_eq : forall (x : GProc) (L1 L2 : Q),
  L1 == L2 -> StandardPart.converges x L1 -> StandardPart.converges x L2.
Proof.
  intros x L1 L2 Heq Hx eps Heps.
  destruct (Hx eps Heps) as [N HN]. exists N. intros n Hn.
  pose proof (HN n Hn) as [A B]. split; lra.
Qed.

Lemma converges_to_zero_iff_infinitesimal : forall x : GProc,
  StandardPart.converges x 0 <-> g_infinitesimal x.
Proof.
  intro x. rewrite converges_qabs_iff. split; intros H eps Heps; destruct (H eps Heps) as [N HN];
    exists N; intros n Hn; specialize (HN n Hn).
  - assert (E : x n == x n - 0) by ring. rewrite (Qabs_wd _ _ E). exact HN.
  - assert (E : x n - 0 == x n) by ring. rewrite (Qabs_wd _ _ E). exact HN.
Qed.

Lemma converges_shift_zero : forall (x : GProc) (L : Q),
  StandardPart.converges x L <-> g_infinitesimal (fun n => x n - L).
Proof.
  intros x L. rewrite converges_qabs_iff. split; intros H eps Heps; exact (H eps Heps).
Qed.

Lemma converges_is_finite : forall (x : GProc) (L : Q),
  StandardPart.converges x L -> g_finite x.
Proof.
  intros x L H.
  destruct (proj1 (converges_qabs_iff x L) H 1 ltac:(lra)) as [N HN].
  exists (Qabs L + 1), N. intros n Hn. specialize (HN n Hn).
  assert (E : x n == (x n - L) + L) by ring.
  rewrite (Qabs_wd _ _ E).
  pose proof (Qabs_triangle (x n - L) L). lra.
Qed.

Lemma converges_add : forall (x y : GProc) (Lx Ly : Q),
  StandardPart.converges x Lx ->
  StandardPart.converges y Ly ->
  StandardPart.converges (gadd x y) (Lx + Ly).
Proof.
  intros x y Lx Ly Hx Hy eps Heps.
  assert (H2 : 0 < eps * (1 # 2)) by lra.
  destruct (Hx _ H2) as [N1 HN1]. destruct (Hy _ H2) as [N2 HN2].
  exists (Nat.max N1 N2). intros n Hn.
  destruct (HN1 n ltac:(lia)) as [A1 A2].
  destruct (HN2 n ltac:(lia)) as [B1 B2].
  unfold gadd. split; lra.
Qed.

Lemma converges_opp : forall (x : GProc) (L : Q),
  StandardPart.converges x L -> StandardPart.converges (gopp x) (- L).
Proof.
  intros x L Hx eps Heps. destruct (Hx eps Heps) as [N HN].
  exists N. intros n Hn. destruct (HN n Hn) as [A B]. unfold gopp. split; lra.
Qed.

Lemma converges_scale : forall (c : Q) (x : GProc) (L : Q),
  StandardPart.converges x L -> StandardPart.converges (fun n => c * x n) (c * L).
Proof.
  intros c x L Hx. apply converges_shift_zero.
  apply converges_shift_zero in Hx.
  pose proof (finite_times_infinitesimal (gconst c) (fun n => x n - L) (gconst_finite c) Hx) as Hmul.
  intros eps Heps. destruct (Hmul eps Heps) as [N HN]. exists N. intros n Hn.
  specialize (HN n Hn). unfold gmul, gconst in HN.
  assert (E : c * x n - c * L == c * (x n - L)) by ring.
  rewrite (Qabs_wd _ _ E). exact HN.
Qed.

Lemma converges_mul : forall (x y : GProc) (Lx Ly : Q),
  StandardPart.converges x Lx ->
  StandardPart.converges y Ly ->
  StandardPart.converges (gmul x y) (Lx * Ly).
Proof.
  intros x y Lx Ly Hx Hy. apply converges_shift_zero.
  pose proof (converges_is_finite x Lx Hx) as Hfx.
  apply converges_shift_zero in Hx.
  apply converges_shift_zero in Hy.
  pose proof (finite_times_infinitesimal x (fun n => y n - Ly) Hfx Hy) as I1.
  pose proof (finite_times_infinitesimal (gconst Ly) (fun n => x n - Lx) (gconst_finite Ly) Hx) as I2.
  pose proof (infinitesimal_add _ _ I1 I2) as Isum.
  intros eps Heps. destruct (Isum eps Heps) as [N HN]. exists N. intros n Hn.
  specialize (HN n Hn). unfold gadd, gmul, gconst in HN.
  assert (E : x n * y n - Lx * Ly == x n * (y n - Ly) + Ly * (x n - Lx)) by ring.
  unfold gmul. rewrite (Qabs_wd _ _ E). exact HN.
Qed.

Lemma converges_inv : forall (x : GProc) (L : Q),
  StandardPart.converges x L -> ~ L == 0 ->
  StandardPart.converges (fun n => / x n) (/ L).
Proof.
  intros x L Hx HL.
  pose proof (Qabs_pos_of_nonzero L HL) as HLpos.
  apply converges_qabs_iff. intros eps Heps.
  assert (Hhalf : 0 < Qabs L * (1 # 2)) by lra.
  destruct (proj1 (converges_qabs_iff x L) Hx _ Hhalf) as [N1 HN1].
  assert (Hscaled : 0 < eps * (Qabs L * (Qabs L * (1 # 2)))).
  { apply Qmult_lt_0_compat; [ exact Heps | apply Qmult_lt_0_compat; lra ]. }
  destruct (proj1 (converges_qabs_iff x L) Hx _ Hscaled) as [N2 HN2].
  exists (Nat.max N1 N2). intros n Hn.
  pose proof (HN1 n ltac:(lia)) as Hnear.
  pose proof (HN2 n ltac:(lia)) as Hsmall.
  assert (Hxpos : Qabs L * (1 # 2) < Qabs (x n)).
  { assert (E : L == (L - x n) + x n) by ring.
    pose proof (Qabs_triangle (L - x n) (x n)) as T.
    rewrite <- (Qabs_wd _ _ E) in T.
    assert (E2 : L - x n == - (x n - L)) by ring.
    rewrite (Qabs_wd _ _ E2), Qabs_opp in T. lra. }
  assert (Hxnz : ~ x n == 0) by (apply nonzero_of_Qabs_pos; lra).
  assert (E : / x n - / L == - (x n - L) / (x n * L)) by (field; split; assumption).
  rewrite (Qabs_wd _ _ E).
  unfold Qdiv. rewrite Qabs_Qmult, Qabs_opp, Qabs_Qinv, Qabs_Qmult.
  assert (Hden_pos : 0 < Qabs (x n) * Qabs L) by (apply Qmult_lt_0_compat; lra).
  assert (Hden_lb : Qabs L * (Qabs L * (1 # 2)) < Qabs (x n) * Qabs L).
  { rewrite (Qmult_comm (Qabs L) (Qabs L * (1 # 2))).
    apply Qmult_lt_compat_r; lra. }
  apply (Qmult_lt_r _ _ (Qabs (x n) * Qabs L) Hden_pos).
  assert (Ecancel : Qabs (x n - L) * / (Qabs (x n) * Qabs L) * (Qabs (x n) * Qabs L) == Qabs (x n - L))
    by (field; lra).
  rewrite Ecancel.
  assert (Hmon : eps * (Qabs L * (Qabs L * (1 # 2))) < eps * (Qabs (x n) * Qabs L)).
  { apply Qmult_lt_l; [ exact Heps | exact Hden_lb ]. }
  lra.
Qed.

(** Direct algebra of one_shadow (pure infinitesimal proofs, no epsilon-delta detour). *)
Lemma one_shadow_ext : forall (f g : Q -> Q) (x L : Q),
  (forall w, f w == g w) -> one_shadow f x L -> one_shadow g x L.
Proof.
  intros f g x L Hext Hf h Hh.
  apply (converges_ext (quotient f x h)).
  - intro n. unfold quotient. rewrite (Hext (x + h n)), (Hext x). reflexivity.
  - exact (Hf h Hh).
Qed.

Lemma one_shadow_eq : forall (f : Q -> Q) (x L1 L2 : Q),
  L1 == L2 -> one_shadow f x L1 -> one_shadow f x L2.
Proof.
  intros f x L1 L2 Heq Hf h Hh. exact (converges_eq _ L1 L2 Heq (Hf h Hh)).
Qed.

Lemma one_shadow_step_diff_infinitesimal : forall f x L h,
  one_shadow f x L -> step h -> g_infinitesimal (fun n => f (x + h n) - f x).
Proof.
  intros f x L h Hf Hh.
  pose proof (converges_is_finite (quotient f x h) L (Hf h Hh)) as Hfin.
  pose proof (finite_times_infinitesimal (quotient f x h) h Hfin (proj1 Hh)) as Hprod.
  intros eps Heps. destruct (Hprod eps Heps) as [N HN]. exists N. intros n Hn.
  specialize (HN n Hn). unfold gmul, quotient in HN.
  assert (E : f (x + h n) - f x == (f (x + h n) - f x) / h n * h n)
    by (field; exact (proj2 Hh n)).
  rewrite (Qabs_wd _ _ E). exact HN.
Qed.

Lemma one_shadow_step_continuity : forall f x L h,
  one_shadow f x L -> step h -> StandardPart.converges (fun n => f (x + h n)) (f x).
Proof.
  intros f x L h Hf Hh. apply converges_shift_zero.
  exact (one_shadow_step_diff_infinitesimal f x L h Hf Hh).
Qed.

Theorem one_shadow_const : forall c x : Q, one_shadow (fun _ => c) x 0.
Proof.
  intros c x. apply derivative_is_the_shadow_along_every_step. apply deriv_const.
Qed.

Theorem one_shadow_id : forall x : Q, one_shadow (fun w => w) x 1.
Proof.
  intro x. apply derivative_is_the_shadow_along_every_step. apply deriv_id.
Qed.

Theorem one_shadow_add : forall (f g : Q -> Q) (x Lf Lg : Q),
  one_shadow f x Lf -> one_shadow g x Lg ->
  one_shadow (fun w => f w + g w) x (Lf + Lg).
Proof.
  intros f g x Lf Lg Hf Hg h Hh.
  apply (converges_ext (gadd (quotient f x h) (quotient g x h))).
  - intro n. unfold gadd, quotient. field. exact (proj2 Hh n).
  - exact (converges_add _ _ Lf Lg (Hf h Hh) (Hg h Hh)).
Qed.

Theorem one_shadow_scale : forall (c : Q) (f : Q -> Q) (x L : Q),
  one_shadow f x L -> one_shadow (fun w => c * f w) x (c * L).
Proof.
  intros c f x L Hf h Hh.
  apply (converges_ext (fun n => c * quotient f x h n)).
  - intro n. unfold quotient. field. exact (proj2 Hh n).
  - exact (converges_scale c _ L (Hf h Hh)).
Qed.

Theorem one_shadow_opp : forall (f : Q -> Q) (x L : Q),
  one_shadow f x L -> one_shadow (fun w => - f w) x (- L).
Proof.
  intros f x L Hf.
  apply (one_shadow_eq _ x ((- (1)) * L)); [ ring | ].
  apply (one_shadow_ext (fun w => (- (1)) * f w)); [ intro w; ring | ].
  exact (one_shadow_scale (- (1)) f x L Hf).
Qed.

Theorem one_shadow_sub : forall (f g : Q -> Q) (x Lf Lg : Q),
  one_shadow f x Lf -> one_shadow g x Lg ->
  one_shadow (fun w => f w - g w) x (Lf - Lg).
Proof.
  intros f g x Lf Lg Hf Hg.
  exact (one_shadow_add f (fun w => - g w) x Lf (- Lg) Hf (one_shadow_opp g x Lg Hg)).
Qed.

Theorem one_shadow_mul : forall (f g : Q -> Q) (x Lf Lg : Q),
  one_shadow f x Lf -> one_shadow g x Lg ->
  one_shadow (fun w => f w * g w) x (Lf * g x + f x * Lg).
Proof.
  intros f g x Lf Lg Hf Hg h Hh.
  pose proof (one_shadow_step_continuity g x Lg h Hg Hh) as Hcg.
  pose proof (converges_mul _ _ Lf (g x) (Hf h Hh) Hcg) as H1.
  pose proof (converges_scale (f x) _ Lg (Hg h Hh)) as H2.
  apply (converges_ext (gadd (gmul (quotient f x h) (fun n => g (x + h n)))
                             (fun n => f x * quotient g x h n))).
  - intro n. unfold gadd, gmul, quotient. field. exact (proj2 Hh n).
  - exact (converges_add _ _ _ _ H1 H2).
Qed.

Theorem one_shadow_inv : forall (g : Q -> Q) (x Lg : Q),
  one_shadow g x Lg -> ~ g x == 0 ->
  one_shadow (fun w => / g w) x (- Lg / (g x * g x)).
Proof.
  intros g x Lg Hg Hnz h Hh.
  pose proof (one_shadow_step_continuity g x Lg h Hg Hh) as Hcg.
  pose proof (converges_inv _ (g x) Hcg Hnz) as Hinv_step.
  assert (Hnz2 : ~ (g x * g x) == 0) by (intro E; apply Qmult_integral in E; destruct E; congruence).
  assert (Hden_conv : StandardPart.converges (fun n => / (g (x + h n) * g x)) (/ (g x * g x))).
  { apply (converges_eq _ (/ g x * / g x)); [ field; exact Hnz | ].
    apply (converges_ext (fun n => / g x * / g (x + h n))).
    - intro n.
      (* Note: even if g(x + h n) == 0 at finitely many early stages, Qinv 0 = 0 in Coq QArith, so / a * / b == / (b * a)! *)
      rewrite Qinv_mult_distr. ring.
    - exact (converges_scale (/ g x) _ (/ g x) Hinv_step). }
  assert (Hprod : StandardPart.converges
                    (gmul (gopp (quotient g x h)) (fun n => / (g (x + h n) * g x)))
                    ((- Lg) * / (g x * g x))).
  { apply converges_mul; [ exact (converges_opp _ Lg (Hg h Hh)) | exact Hden_conv ]. }
  destruct (proj1 (converges_qabs_iff _ (g x)) Hcg (Qabs (g x) * (1 # 2))
    ltac:(pose proof (Qabs_pos_of_nonzero _ Hnz); lra)) as [N0 HN0].
  intros eps Heps.
  destruct (Hprod eps Heps) as [N1 HN1].
  exists (Nat.max N0 N1). intros n Hn.
  pose proof (HN0 n ltac:(lia)) as Hnear.
  assert (Hgnz : ~ g (x + h n) == 0).
  { intro Ez. rewrite Ez in Hnear.
    assert (E0 : 0 - g x == - g x) by ring.
    rewrite (Qabs_wd _ _ E0), Qabs_opp in Hnear.
    pose proof (Qabs_pos_of_nonzero _ Hnz). lra. }
  assert (Heq_n : gmul (gopp (quotient g x h)) (fun p => / (g (x + h p) * g x)) n ==
                  quotient (fun w => / g w) x h n).
  { unfold gmul, gopp, quotient. field. repeat split; [ exact Hnz | exact Hgnz | exact (proj2 Hh n) ]. }
  assert (HL : (- Lg) * / (g x * g x) == - Lg / (g x * g x)) by reflexivity.
  destruct (HN1 n ltac:(lia)) as [A B]. split; lra.
Qed.

Theorem one_shadow_div : forall (f g : Q -> Q) (x Lf Lg : Q),
  one_shadow f x Lf -> one_shadow g x Lg -> ~ g x == 0 ->
  one_shadow (fun w => f w / g w) x ((Lf * g x - f x * Lg) / (g x * g x)).
Proof.
  intros f g x Lf Lg Hf Hg Hnz.
  apply (one_shadow_eq _ x (Lf * / g x + f x * (- Lg / (g x * g x)))).
  - field. exact Hnz.
  - apply (one_shadow_ext (fun w => f w * (/ g w))).
    + intro w. reflexivity.
    + exact (one_shadow_mul f (fun w => / g w) x Lf (- Lg / (g x * g x)) Hf (one_shadow_inv g x Lg Hg Hnz)).
Qed.

(** ★ Pure infinitesimal Chain Rule via perturbed nonzero step (0 axioms, NO LPO_omega!): *)
Theorem one_shadow_chain : forall (f g : Q -> Q) (x Lf Lg : Q),
  (forall u v, u == v -> g u == g v) ->
  one_shadow f x Lf ->
  one_shadow g (f x) Lg ->
  one_shadow (fun w => g (f w)) x (Lg * Lf).
Proof.
  intros f g x Lf Lg Hg_wd Hf Hg h Hh.
  pose (df := fun n => f (x + h n) - f x).
  pose (k := fun n => if Qeq_bool (df n) 0 then h n else df n).
  assert (Hdf_inf : g_infinitesimal df) by exact (one_shadow_step_diff_infinitesimal f x Lf h Hf Hh).
  assert (Hk_step : step k).
  { split.
    - intros eps Heps.
      destruct (proj1 Hh eps Heps) as [N1 HN1].
      destruct (Hdf_inf eps Heps) as [N2 HN2].
      exists (Nat.max N1 N2). intros n Hn. unfold k.
      destruct (Qeq_bool (df n) 0); [ apply HN1; lia | apply HN2; lia ].
    - intro n. unfold k. destruct (Qeq_bool (df n) 0) eqn:E.
      + exact (proj2 Hh n).
      + intro Ez. apply Qeq_bool_iff in Ez. congruence. }
  pose proof (converges_mul _ _ Lg Lf (Hg k Hk_step) (Hf h Hh)) as Hprod.
  apply (converges_ext (gmul (quotient g (f x) k) (quotient f x h))).
  - intro n. unfold gmul, quotient, k, df.
    destruct (Qeq_bool (f (x + h n) - f x) 0) eqn:Ez.
    + apply Qeq_bool_iff in Ez.
      assert (Ef : f (x + h n) == f x) by lra.
      pose proof (Hg_wd _ _ Ef) as Eg.
      assert (E1 : (f (x + h n) - f x) / h n == 0) by (rewrite Ez; field; exact (proj2 Hh n)).
      assert (E2 : (g (f (x + h n)) - g (f x)) / h n == 0) by (rewrite Eg; field; exact (proj2 Hh n)).
      rewrite E1, E2. ring.
    + assert (Hdf_nz : ~ (f (x + h n) - f x) == 0) by (intro K; apply Qeq_bool_iff in K; congruence).
      assert (Ef : f x + (f (x + h n) - f x) == f (x + h n)) by ring.
      pose proof (Hg_wd _ _ Ef) as Eg. rewrite Eg.
      field. split; [ exact (proj2 Hh n) | exact Hdf_nz ].
  - exact Hprod.
Qed.

(* ================================================================== *)
(** ** 2. Converse without omniscience premises (0 axioms)            *)
(* ================================================================== *)

(** Locally Lipschitz secant slope around x (polynomials are proved to have it below). *)
Definition locally_lipschitz_secant (f : Q -> Q) (x : Q) : Prop :=
  exists r M : Q, 0 < r /\ 0 <= M /\
    forall h1 h2 : Q,
      0 < Qabs h1 -> Qabs h1 < r ->
      0 < Qabs h2 -> Qabs h2 < r ->
      Qabs ((f (x + h1) - f x) / h1 - (f (x + h2) - f x) / h2) <= M * Qabs (h1 - h2).

(** ★ Even ONE step delta gives has_derivative (and one_shadow) at 0 axioms with NO LPO_omega
      for every function with locally Lipschitz secant! *)
Theorem lipschitz_secant_single_step_gives_derivative_0ax : forall (f : Q -> Q) (x L : Q),
  locally_lipschitz_secant f x ->
  StandardPart.converges (quotient f x delta) L ->
  has_derivative f x L.
Proof.
  intros f x L [r [M [Hr [HM Hlip]]]] Hconv eps Heps.
  assert (Heps2 : 0 < eps * (1 # 2)) by lra.
  destruct (proj1 (converges_qabs_iff _ L) Hconv _ Heps2) as [N1 HN1].
  assert (Hrad : 0 < r) by exact Hr.
  destruct (delta_infinitesimal r Hrad) as [N2 HN2].
  assert (Hstep_bound : 0 < (eps * (1 # 4)) / (M + 1)).
  { apply Qlt_shift_div_l; lra. }
  destruct (delta_infinitesimal _ Hstep_bound) as [N3 HN3].
  pose (K := Nat.max N1 (Nat.max N2 N3)).
  pose proof (delta_positive K) as HdK_pos.
  pose proof (HN1 K ltac:(lia)) as HqK.
  pose proof (HN2 K ltac:(lia)) as HrK.
  pose proof (HN3 K ltac:(lia)) as HmK.
  rewrite (Qabs_pos (delta K)) in HrK, HmK by lra.
  exists (delta K). split; [ exact HdK_pos | ].
  intros h Hh_pos Hh_lt.
  assert (Hnz : ~ h == 0) by (apply nonzero_of_Qabs_pos; exact Hh_pos).
  rewrite <- (quotient_error (f (x + h) - f x) L h Hnz).
  apply (Qmult_lt_compat_r _ _ (Qabs h) Hh_pos).
  assert (Hh_r : Qabs h < r) by lra.
  assert (HdK_abs : 0 < Qabs (delta K)) by (rewrite (Qabs_pos (delta K)); lra).
  assert (HdK_r : Qabs (delta K) < r) by (rewrite (Qabs_pos (delta K)) by lra; exact HrK).
  pose proof (Hlip h (delta K) Hh_pos Hh_r HdK_abs HdK_r) as Hsec.
  assert (Hdiff_abs : Qabs (h - delta K) < 2 * delta K).
  { assert (E : h - delta K == h + (- delta K)) by ring.
    rewrite (Qabs_wd _ _ E).
    pose proof (Qabs_triangle h (- delta K)) as T.
    rewrite Qabs_opp, (Qabs_pos (delta K)) in T by lra. lra. }
  assert (HM_bound : M * Qabs (h - delta K) <= (M + 1) * (2 * delta K)).
  { apply Qle_trans with (M * (2 * delta K)).
    - apply qmult_le_l_nonneg; lra.
    - apply Qmult_le_compat_r; lra. }
  assert (HM_eps : (M + 1) * delta K < eps * (1 # 4)).
  { assert (Hmul : (M + 1) * delta K < (M + 1) * ((eps * (1 # 4)) / (M + 1))).
    { apply Qmult_lt_l; [ lra | exact HmK ]. }
    assert (Ec : (M + 1) * ((eps * (1 # 4)) / (M + 1)) == eps * (1 # 4)) by (field; lra).
    lra. }
  assert (H2d : (M + 1) * (2 * delta K) == 2 * ((M + 1) * delta K)) by ring.
  unfold quotient in HqK.
  assert (Esplit : (f (x + h) - f x) / h - L ==
                   ((f (x + h) - f x) / h - (f (x + delta K) - f x) / delta K) +
                   ((f (x + delta K) - f x) / delta K - L)) by ring.
  rewrite (Qabs_wd _ _ Esplit).
  pose proof (Qabs_triangle ((f (x + h) - f x) / h - (f (x + delta K) - f x) / delta K)
                            ((f (x + delta K) - f x) / delta K - L)) as T2.
  lra.
Qed.

Corollary lipschitz_secant_one_shadow_iff_derivative_0ax : forall (f : Q -> Q) (x L : Q),
  locally_lipschitz_secant f x ->
  (one_shadow f x L <-> has_derivative f x L).
Proof.
  intros f x L Hlip. split.
  - intro Ho. apply (lipschitz_secant_single_step_gives_derivative_0ax f x L Hlip).
    exact (Ho delta delta_step).
  - exact (derivative_is_the_shadow_along_every_step f x L).
Qed.

(** Every polynomial has locally Lipschitz secant around every point x in Q! *)
Fixpoint poly_secant (p : list Q) (x u : Q) : Q :=
  match p with
  | [] => 0
  | _ :: q => poly q (x + u) + x * poly_secant q x u
  end.

Lemma poly_secant_identity : forall (p : list Q) (x h : Q),
  poly p (x + h) - poly p x == h * poly_secant p x h.
Proof.
  induction p as [| a q IH]; intros x h; cbn [poly poly_secant].
  - ring.
  - assert (E : a + (x + h) * poly q (x + h) - (a + x * poly q x) ==
                h * poly q (x + h) + x * (poly q (x + h) - poly q x)) by ring.
    rewrite E, IH. ring.
Qed.

Fixpoint poly_bound (p : list Q) (B : Q) : Q :=
  match p with
  | [] => 0
  | a :: q => Qabs a + B * poly_bound q B
  end.

Lemma poly_bound_nonneg : forall p B, 0 <= B -> 0 <= poly_bound p B.
Proof.
  induction p as [| a q IH]; intros B HB; cbn [poly_bound]; [ lra | ].
  pose proof (Qabs_nonneg a). pose proof (IH B HB).
  assert (0 <= B * poly_bound q B) by (apply Qmult_le_0_compat; assumption).
  lra.
Qed.

Lemma poly_abs_le_bound : forall p w B,
  0 <= B -> Qabs w <= B -> Qabs (poly p w) <= poly_bound p B.
Proof.
  induction p as [| a q IH]; intros w B HB Hw; cbn [poly poly_bound].
  - rewrite Qabs_pos; lra.
  - apply Qle_trans with (Qabs a + Qabs (w * poly q w)); [ apply Qabs_triangle | ].
    rewrite Qabs_Qmult.
    pose proof (IH w B HB Hw) as Hq.
    pose proof (Qabs_nonneg (poly q w)).
    assert (Hmul : Qabs w * Qabs (poly q w) <= B * poly_bound q B).
    { apply Qle_trans with (B * Qabs (poly q w)).
      - apply Qmult_le_compat_r; lra.
      - apply qmult_le_l_nonneg; lra. }
    lra.
Qed.

Fixpoint poly_lip_const (p : list Q) (B : Q) : Q :=
  match p with
  | [] => 0
  | _ :: q => poly_bound q B + B * poly_lip_const q B
  end.

Lemma poly_lip_const_nonneg : forall p B, 0 <= B -> 0 <= poly_lip_const p B.
Proof.
  induction p as [| a q IH]; intros B HB; cbn [poly_lip_const]; [ lra | ].
  pose proof (poly_bound_nonneg q B HB). pose proof (IH B HB).
  assert (0 <= B * poly_lip_const q B) by (apply Qmult_le_0_compat; assumption).
  lra.
Qed.

Lemma poly_lipschitz_on_ball : forall p w1 w2 B,
  0 <= B -> Qabs w1 <= B -> Qabs w2 <= B ->
  Qabs (poly p w1 - poly p w2) <= poly_lip_const p B * Qabs (w1 - w2).
Proof.
  induction p as [| a q IH]; intros w1 w2 B HB H1 H2; cbn [poly poly_lip_const].
  - assert (E : 0 - 0 == 0) by ring. rewrite (Qabs_wd _ _ E), Qabs_pos; lra.
  - assert (E : a + w1 * poly q w1 - (a + w2 * poly q w2) ==
                (w1 - w2) * poly q w1 + w2 * (poly q w1 - poly q w2)) by ring.
    rewrite (Qabs_wd _ _ E).
    apply Qle_trans with (Qabs ((w1 - w2) * poly q w1) + Qabs (w2 * (poly q w1 - poly q w2)));
      [ apply Qabs_triangle | ].
    rewrite !Qabs_Qmult.
    pose proof (poly_abs_le_bound q w1 B HB H1) as Hb1.
    pose proof (IH w1 w2 B HB H1 H2) as Hlip_q.
    pose proof (Qabs_nonneg (w1 - w2)).
    pose proof (Qabs_nonneg (poly q w1 - poly q w2)).
    pose proof (poly_lip_const_nonneg q B HB).
    assert (T1 : Qabs (w1 - w2) * Qabs (poly q w1) <= poly_bound q B * Qabs (w1 - w2)).
    { rewrite (Qmult_comm (Qabs (w1 - w2))). apply Qmult_le_compat_r; lra. }
    assert (T2 : Qabs w2 * Qabs (poly q w1 - poly q w2) <= B * (poly_lip_const q B * Qabs (w1 - w2))).
    { apply Qle_trans with (B * Qabs (poly q w1 - poly q w2)).
      - apply Qmult_le_compat_r; lra.
      - apply qmult_le_l_nonneg; lra. }
    lra.
Qed.

Fixpoint poly_secant_lip (p : list Q) (B : Q) : Q :=
  match p with
  | [] => 0
  | _ :: q => poly_lip_const q B + B * poly_secant_lip q B
  end.

Lemma poly_secant_lip_nonneg : forall p B, 0 <= B -> 0 <= poly_secant_lip p B.
Proof.
  induction p as [| a q IH]; intros B HB; cbn [poly_secant_lip]; [ lra | ].
  pose proof (poly_lip_const_nonneg q B HB). pose proof (IH B HB).
  assert (0 <= B * poly_secant_lip q B) by (apply Qmult_le_0_compat; assumption).
  lra.
Qed.

Theorem polynomial_has_locally_lipschitz_secant : forall (p : list Q) (x : Q),
  locally_lipschitz_secant (poly p) x.
Proof.
  intros p x.
  pose (B := Qabs x + 1).
  assert (HB : 0 <= B) by (unfold B; pose proof (Qabs_nonneg x); lra).
  exists 1, (poly_secant_lip p B).
  split; [ lra | split; [ exact (poly_secant_lip_nonneg p B HB) | ] ].
  intros h1 h2 H1pos H1lt H2pos H2lt.
  assert (Hnz1 : ~ h1 == 0) by (apply nonzero_of_Qabs_pos; exact H1pos).
  assert (Hnz2 : ~ h2 == 0) by (apply nonzero_of_Qabs_pos; exact H2pos).
  assert (E1 : (poly p (x + h1) - poly p x) / h1 == poly_secant p x h1).
  { rewrite poly_secant_identity. field. exact Hnz1. }
  assert (E2 : (poly p (x + h2) - poly p x) / h2 == poly_secant p x h2).
  { rewrite poly_secant_identity. field. exact Hnz2. }
  assert (Ediff : (poly p (x + h1) - poly p x) / h1 - (poly p (x + h2) - poly p x) / h2 ==
                  poly_secant p x h1 - poly_secant p x h2) by lra.
  rewrite (Qabs_wd _ _ Ediff).
  assert (HBx : Qabs x <= B) by (unfold B; lra).
  assert (HB1 : Qabs (x + h1) <= B)
    by (pose proof (Qabs_triangle x h1); unfold B; lra).
  assert (HB2 : Qabs (x + h2) <= B)
    by (pose proof (Qabs_triangle x h2); unfold B; lra).
  clear E1 E2 Ediff Hnz1 Hnz2 H1pos H2pos H1lt H2lt.
  induction p as [| a q IH]; cbn [poly_secant poly_secant_lip].
  - assert (E0 : 0 - 0 == 0) by ring. rewrite (Qabs_wd _ _ E0), Qabs_pos; lra.
  - assert (E : poly q (x + h1) + x * poly_secant q x h1 - (poly q (x + h2) + x * poly_secant q x h2) ==
                (poly q (x + h1) - poly q (x + h2)) + x * (poly_secant q x h1 - poly_secant q x h2)) by ring.
    rewrite (Qabs_wd _ _ E).
    apply Qle_trans with (Qabs (poly q (x + h1) - poly q (x + h2)) +
                          Qabs (x * (poly_secant q x h1 - poly_secant q x h2)));
      [ apply Qabs_triangle | ].
    rewrite Qabs_Qmult.
    pose proof (poly_lipschitz_on_ball q (x + h1) (x + h2) B HB HB1 HB2) as Hq.
    assert (Eh : (x + h1) - (x + h2) == h1 - h2) by ring.
    rewrite (Qabs_wd _ _ Eh) in Hq.
    pose proof (Qabs_nonneg (poly_secant q x h1 - poly_secant q x h2)).
    pose proof (poly_secant_lip_nonneg q B HB).
    pose proof (Qabs_nonneg (h1 - h2)).
    assert (Tx : Qabs x * Qabs (poly_secant q x h1 - poly_secant q x h2) <=
                 B * (poly_secant_lip q B * Qabs (h1 - h2))).
    { apply Qle_trans with (B * Qabs (poly_secant q x h1 - poly_secant q x h2)).
      - apply Qmult_le_compat_r; lra.
      - apply qmult_le_l_nonneg; lra. }
    lra.
Qed.

(** Monotone secant slopes around x (the three-chord property that convex functions have):
    equal shadows along JUST +delta and -delta give has_derivative at 0 axioms with NO LPO_omega! *)
Definition locally_convex_secant (f : Q -> Q) (x : Q) : Prop :=
  exists r : Q, 0 < r /\
    forall h1 h2 : Q,
      - r < h1 -> h1 < h2 -> h2 < r ->
      ~ h1 == 0 -> ~ h2 == 0 ->
      (f (x + h1) - f x) / h1 <= (f (x + h2) - f x) / h2.

Theorem convex_two_steps_give_derivative_0ax : forall (f : Q -> Q) (x L : Q),
  locally_convex_secant f x ->
  StandardPart.converges (quotient f x delta) L ->
  StandardPart.converges (quotient f x (fun n => - delta n)) L ->
  has_derivative f x L.
Proof.
  intros f x L [r [Hr Hconvx]] Hpos Hneg eps Heps.
  destruct (Hpos eps Heps) as [N1 HN1].
  destruct (Hneg eps Heps) as [N2 HN2].
  destruct (delta_infinitesimal r Hr) as [N3 HN3].
  pose (K := Nat.max N1 (Nat.max N2 N3)).
  pose proof (delta_positive K) as HdK.
  pose proof (HN1 K ltac:(lia)) as [_ Hup].
  pose proof (HN2 K ltac:(lia)) as [Hlow _].
  pose proof (HN3 K ltac:(lia)) as HrK.
  rewrite (Qabs_pos (delta K)) in HrK by lra.
  exists (delta K). split; [ exact HdK | ].
  intros h Hh_pos Hh_lt.
  assert (Hnz : ~ h == 0) by (apply nonzero_of_Qabs_pos; exact Hh_pos).
  rewrite <- (quotient_error (f (x + h) - f x) L h Hnz).
  apply (Qmult_lt_compat_r _ _ (Qabs h) Hh_pos).
  apply Qabs_Qlt_condition in Hh_lt. destruct Hh_lt as [Hh_gt Hh_lt].
  assert (HdK_nz : ~ delta K == 0) by lra.
  assert (HmdK_nz : ~ (- delta K) == 0) by lra.
  pose proof (Hconvx (- delta K) h ltac:(lra) Hh_gt ltac:(lra) HmdK_nz Hnz) as Hleft.
  pose proof (Hconvx h (delta K) ltac:(lra) Hh_lt HrK Hnz HdK_nz) as Hright.
  unfold quotient in Hup, Hlow.
  apply Qabs_Qlt_condition. split; lra.
Qed.

(* ================================================================== *)
(** ** 3. Omniscience premises for f : Q -> Q without a modulus       *)
(* ================================================================== *)

(** A Markov-type principle for antitone families; LPO_omega implies it (the converse is not proved here). *)
Definition MP_antitone_sigma1 : Prop :=
  forall b : nat -> nat -> bool,
    (forall k n, b (S k) n = true -> b k n = true) ->
    ~ (forall k, exists n, b k n = true) ->
    exists N, forall n, b N n = false.

Lemma lpo_omega_implies_mp_antitone_sigma1 :
  LPO_omega -> MP_antitone_sigma1.
Proof.
  intros Hlpo b Hanti Hnot_all.
  destruct (Hlpo b) as [[N HN] | Hinf].
  - exists N. intro n. destruct (b N n) eqn:E; [ exfalso | reflexivity ].
    apply (HN N (le_n N)). exists n. exact E.
  - exfalso. apply Hnot_all. intro k.
    destruct (Hinf k) as [j [Hj [n Hjn]]].
    exists n.
    assert (Hback : forall d, b (k + d)%nat n = true -> b k n = true).
    { induction d as [| d IH]; [ rewrite Nat.add_0_r; intro H; exact H | ].
      rewrite Nat.add_succ_r. intro H. apply IH. apply Hanti. exact H. }
    apply (Hback (j - k)%nat). replace (k + (j - k))%nat with j by lia. exact Hjn.
Qed.

Lemma delta_antitone_succ : forall k, delta (S k) <= delta k.
Proof.
  intro k. unfold delta.
  apply Qle_shift_inv_l; [ apply Qsn_pos | ].
  apply Qle_trans with (/ Qsn (S k) * Qsn (S k)).
  - rewrite !(Qmult_comm (/ Qsn (S k))).
    apply Qmult_le_compat_r; [ unfold Qsn; rewrite <- Zle_Qle; lia | ].
    apply Qlt_le_weak, Qinv_lt_0_compat, Qsn_pos.
  - rewrite Qmult_comm, Qmult_inv_r; [ apply Qle_refl | pose proof (Qsn_pos (S k)); lra ].
Qed.

Theorem mp_antitone_sigma1_gives_the_derivative :
  MP_antitone_sigma1 ->
  forall (f : Q -> Q) (x L : Q), one_shadow f x L -> has_derivative f x L.
Proof.
  intros Hmp f x L Ho eps Heps.
  pose (b := fun k n => bad f x L eps k (fraction n)).
  assert (Hanti : forall k n, b (S k) n = true -> b k n = true).
  { intros k n Hsk. unfold b in *. apply bad_spec in Hsk. apply bad_spec.
    destruct Hsk as [A [B C]]. pose proof (delta_antitone_succ k).
    split; [ exact A | split; [ lra | exact C ] ]. }
  assert (Hnot : ~ (forall k, exists n, b k n = true)).
  { intro Hall. apply (bad_steps_break_the_shadow f x L eps Heps); [ | exact Ho ].
    intro k. destruct (Hall k) as [n Hn]. exists (fraction n). exact Hn. }
  destruct (Hmp b Hanti Hnot) as [N HN].
  exists (delta N). split; [ exact (delta_positive N) | ].
  intros h Hpos Hlt.
  destruct (Qlt_le_dec (Qabs (f (x + h) - f x - L * h)) (eps * Qabs h)) as [Hok | Hbad]; [ exact Hok | exfalso ].
  destruct (fraction_surjective h) as [n En].
  assert (Hb : b N n = true).
  { unfold b. rewrite En. apply bad_spec. split; [ exact Hpos | split; [ exact Hlt | exact Hbad ] ]. }
  rewrite (HN n) in Hb. discriminate.
Qed.

(** ★ Qeq-extensional Brouwerian spike family spike_fn g : Q -> Q:
      that every spike_fn g has derivative 0 at 0 is equivalent to LPO. *)
Definition first_hit (g : nat -> bool) (n : nat) : bool :=
  match n with
  | O => g 0%nat
  | S k => g (S k) && negb (UltrafilterMeasure.seen g k)
  end.

Lemma first_hit_true_gives_hit : forall g n,
  first_hit g n = true -> g n = true.
Proof.
  intros g [| k] H; cbn [first_hit] in H; [ exact H | ].
  apply andb_true_iff in H. exact (proj1 H).
Qed.

Lemma first_hit_unique : forall g i j,
  first_hit g i = true -> first_hit g j = true -> i = j.
Proof.
  intros g i j Hi Hj.
  destruct (Nat.lt_trichotomy i j) as [Hlt | [Heq | Hgt]]; [ exfalso | exact Heq | exfalso ].
  - destruct j as [| j']; [ lia | ].
    cbn [first_hit] in Hj. apply andb_true_iff in Hj. destruct Hj as [_ Hns].
    apply negb_true_iff in Hns.
    assert (Hs : UltrafilterMeasure.seen g j' = true).
    { apply UltrafilterMeasure.seen_spec. exists i. split; [ lia | exact (first_hit_true_gives_hit g i Hi) ]. }
    congruence.
  - destruct i as [| i']; [ lia | ].
    cbn [first_hit] in Hi. apply andb_true_iff in Hi. destruct Hi as [_ Hns].
    apply negb_true_iff in Hns.
    assert (Hs : UltrafilterMeasure.seen g i' = true).
    { apply UltrafilterMeasure.seen_spec. exists j. split; [ lia | exact (first_hit_true_gives_hit g j Hj) ]. }
    congruence.
Qed.

Lemma exists_hit_has_first_hit : forall g n,
  g n = true -> exists k, (k <= n)%nat /\ first_hit g k = true.
Proof.
  intros g n. induction n as [n IH] using lt_wf_ind.
  intro Hgn. destruct n as [| m].
  - exists 0%nat. split; [ lia | exact Hgn ].
  - destruct (UltrafilterMeasure.seen g m) eqn:Es.
    + apply UltrafilterMeasure.seen_spec in Es. destruct Es as [j [Hjm Hgj]].
      destruct (IH j ltac:(lia) Hgj) as [k [Hkj Hfk]].
      exists k. split; [ lia | exact Hfk ].
    + exists (S m). split; [ lia | ]. cbn [first_hit]. rewrite Hgn, Es. reflexivity.
Qed.

Definition candidate_delta_idx (q : Q) : nat :=
  let r := / q in
  Nat.pred (Z.to_nat (Z.div (Qnum r) (Z.pos (Qden r)))).

Lemma candidate_delta_idx_of_eq_delta : forall (q : Q) (k : nat),
  q == delta k -> candidate_delta_idx q = k.
Proof.
  intros q k Hq.
  assert (Hinv : / q == Qsn k).
  { rewrite Hq. unfold delta. rewrite Qinv_involutive. reflexivity. }
  unfold Qsn in Hinv.
  unfold Qeq in Hinv. cbn [Qnum Qden inject_Z] in Hinv.
  rewrite Z.mul_1_r in Hinv.
  unfold candidate_delta_idx.
  rewrite Hinv, Z.div_mul by lia.
  rewrite Nat2Z.id. reflexivity.
Qed.

Definition spike_fn (g : nat -> bool) (q : Q) : Q :=
  let k := candidate_delta_idx q in
  if Qeq_bool q (delta k) then (if first_hit g k then q else 0) else 0.

Theorem spike_fn_qeq_ext : forall g q1 q2,
  q1 == q2 -> spike_fn g q1 == spike_fn g q2.
Proof.
  intros g q1 q2 H12. unfold spike_fn.
  destruct (Qeq_bool q1 (delta (candidate_delta_idx q1))) eqn:E1.
  - apply Qeq_bool_iff in E1.
    assert (Eq2 : q2 == delta (candidate_delta_idx q1)) by lra.
    pose proof (candidate_delta_idx_of_eq_delta q2 (candidate_delta_idx q1) Eq2) as Hidx.
    rewrite Hidx.
    assert (E2 : Qeq_bool q2 (delta (candidate_delta_idx q1)) = true) by (apply Qeq_bool_iff; exact Eq2).
    rewrite E2. destruct (first_hit g (candidate_delta_idx q1)); [ exact H12 | reflexivity ].
  - destruct (Qeq_bool q2 (delta (candidate_delta_idx q2))) eqn:E2; [ exfalso | reflexivity ].
    apply Qeq_bool_iff in E2.
    assert (Eq1 : q1 == delta (candidate_delta_idx q2)) by lra.
    pose proof (candidate_delta_idx_of_eq_delta q1 (candidate_delta_idx q2) Eq1) as Hidx.
    rewrite Hidx in E1. apply Qeq_bool_iff in Eq1. congruence.
Qed.

Lemma spike_fn_zero : forall g, spike_fn g 0 = 0.
Proof.
  intro g. unfold spike_fn.
  destruct (Qeq_bool 0 (delta (candidate_delta_idx 0))) eqn:E; [ | reflexivity ].
  apply Qeq_bool_iff in E. pose proof (delta_positive (candidate_delta_idx 0)). exfalso; lra.
Qed.

Lemma delta_strict_antitone : forall j k, (j < k)%nat -> delta k < delta j.
Proof.
  intros j k Hjk. unfold delta.
  pose proof (Qsn_pos j) as Pj. pose proof (Qsn_pos k) as Pk.
  assert (Hlt : Qsn j < Qsn k) by (unfold Qsn; rewrite <- Zlt_Qlt; lia).
  apply (Qmult_lt_r _ _ (Qsn k) Pk).
  assert (Ek : / Qsn k * Qsn k == 1) by (field; lra). rewrite Ek.
  apply (Qmult_lt_l _ _ (Qsn j) Pj).
  assert (E : Qsn j * (/ Qsn j * Qsn k) == Qsn k) by (field; lra).
  lra.
Qed.

Theorem spike_derivative_iff_decided_stream : forall g : nat -> bool,
  has_derivative (spike_fn g) 0 0 <->
  ((exists n, g n = true) \/ (forall n, g n = false)).
Proof.
  intro g. split.
  - intro Hd.
    destruct (Hd (1 # 2) ltac:(lra)) as [d [Hd_pos Hbound]].
    destruct (delta_infinitesimal d Hd_pos) as [N HN].
    destruct (finite_search g N) as [[k [_ Hgk]] | Hnone_before].
    + left. exists k. exact Hgk.
    + right. intro n. destruct (Nat.lt_ge_cases n N) as [Hlt | Hge].
      * exact (Hnone_before n Hlt).
      * destruct (g n) eqn:Egn; [ exfalso | reflexivity ].
        destruct (exists_hit_has_first_hit g n Egn) as [k [Hkn Hfk]].
        assert (HkN : (N <= k)%nat).
        { destruct (Nat.lt_ge_cases k N) as [Hklt | Hkge]; [ | exact Hkge ].
          pose proof (first_hit_true_gives_hit g k Hfk) as Hgk.
          rewrite (Hnone_before k Hklt) in Hgk. discriminate. }
        pose proof (HN k HkN) as Hdk_lt.
        pose proof (delta_positive k) as Hdk_pos.
        assert (Hdk_abs_pos : 0 < Qabs (delta k)) by (rewrite Qabs_pos; lra).
        specialize (Hbound (delta k) Hdk_abs_pos Hdk_lt).
        rewrite spike_fn_zero in Hbound.
        assert (Eval : spike_fn g (0 + delta k) == delta k).
        { rewrite (spike_fn_qeq_ext g (0 + delta k) (delta k) ltac:(ring)).
          unfold spike_fn.
          rewrite (candidate_delta_idx_of_eq_delta (delta k) k ltac:(reflexivity)).
          assert (Eqk : Qeq_bool (delta k) (delta k) = true) by (apply Qeq_bool_iff; reflexivity).
          rewrite Eqk, Hfk. reflexivity. }
        assert (Eerr : spike_fn g (0 + delta k) - 0 - 0 * delta k == delta k) by lra.
        rewrite (Qabs_wd _ _ Eerr), (Qabs_pos (delta k)) in Hbound by lra.
        lra.
  - intros [[n0 Hgn0] | Hall].
    + destruct (exists_hit_has_first_hit g n0 Hgn0) as [k0 [_ Hfk0]].
      intros eps Heps.
      exists (delta (S k0)). split; [ exact (delta_positive (S k0)) | ].
      intros h Hh_pos Hh_lt.
      rewrite spike_fn_zero.
      assert (Hz : spike_fn g (0 + h) == 0).
      { rewrite (spike_fn_qeq_ext g (0 + h) h ltac:(ring)).
        unfold spike_fn.
        destruct (Qeq_bool h (delta (candidate_delta_idx h))) eqn:Eh; [ | reflexivity ].
        apply Qeq_bool_iff in Eh.
        destruct (first_hit g (candidate_delta_idx h)) eqn:Efh; [ exfalso | reflexivity ].
        pose proof (first_hit_unique g _ _ Efh Hfk0) as Heq_idx.
        rewrite Heq_idx in Eh.
        rewrite (Qabs_wd _ _ Eh), (Qabs_pos (delta k0)) in Hh_lt by (pose proof (delta_positive k0); lra).
        pose proof (delta_strict_antitone k0 (S k0) ltac:(lia)). lra. }
      assert (E0 : spike_fn g (0 + h) - 0 - 0 * h == 0) by lra.
      rewrite (Qabs_wd _ _ E0), Qabs_pos by lra.
      apply Qmult_lt_0_compat; lra.
    + intros eps Heps.
      exists 1. split; [ lra | ].
      intros h Hh_pos _.
      rewrite spike_fn_zero.
      assert (Hz : spike_fn g (0 + h) == 0).
      { unfold spike_fn.
        destruct (Qeq_bool (0 + h) (delta (candidate_delta_idx (0 + h)))); [ | reflexivity ].
        destruct (first_hit g (candidate_delta_idx (0 + h))) eqn:Efh; [ exfalso | reflexivity ].
        pose proof (first_hit_true_gives_hit g _ Efh) as Hgh.
        rewrite (Hall _) in Hgh. discriminate. }
      assert (E0 : spike_fn g (0 + h) - 0 - 0 * h == 0) by lra.
      rewrite (Qabs_wd _ _ E0), Qabs_pos by lra.
      apply Qmult_lt_0_compat; lra.
Qed.

Corollary every_spike_differentiable_iff_LPO :
  (forall g : nat -> bool, has_derivative (spike_fn g) 0 0) <-> LPO.
Proof.
  split.
  - intros H g. apply (spike_derivative_iff_decided_stream g). exact (H g).
  - intros Hlpo g. apply (spike_derivative_iff_decided_stream g). exact (Hlpo g).
Qed.

(* ================================================================== *)
(** ** 4. Transcendental infinitesimal shadows: exp and ln (0 axioms) *)
(* ================================================================== *)

Fixpoint fact_Q (k : nat) : Q :=
  match k with
  | O => 1
  | S j => inject_Z (Z.of_nat (S j)) * fact_Q j
  end.

Lemma fact_Q_pos : forall k, 0 < fact_Q k.
Proof.
  induction k as [| j IH]; cbn [fact_Q]; [ lra | ].
  apply Qmult_lt_0_compat; [ change 0 with (inject_Z 0); rewrite <- Zlt_Qlt; lia | exact IH ].
Qed.

Lemma fact_Q_ge_pow2 : forall j, Qpow 2 j <= fact_Q (S j).
Proof.
  induction j as [| j IH]; [ vm_compute; discriminate | ].
  change (Qpow 2 (S j)) with (2 * Qpow 2 j).
  change (fact_Q (S (S j))) with (inject_Z (Z.of_nat (S (S j))) * fact_Q (S j)).
  assert (H2 : 2 <= inject_Z (Z.of_nat (S (S j))))
    by (change 2 with (inject_Z 2); rewrite <- Zle_Qle; lia).
  pose proof (fact_Q_pos (S j)).
  apply Qle_trans with (2 * fact_Q (S j)).
  - apply qmult_le_l_nonneg; [ exact IH | lra ].
  - apply Qmult_le_compat_r; lra.
Qed.

Fixpoint exp_partial (N : nat) (x : Q) : Q :=
  match N with
  | O => 1
  | S k => exp_partial k x + Qpow x (S k) / fact_Q (S k)
  end.

Fixpoint geom_sum_pos (N : nat) (r : Q) : Q :=
  match N with
  | O => 0
  | S k => geom_sum_pos k r + Qpow r (S k)
  end.

Lemma qpow_nonneg : forall r k, 0 <= r -> 0 <= Qpow r k.
Proof.
  intros r k Hr. induction k as [| k IH]; cbn [Qpow]; [ lra | apply Qmult_le_0_compat; assumption ].
Qed.

Lemma qpow_pos : forall r k, 0 < r -> 0 < Qpow r k.
Proof.
  intros r k Hr. induction k as [| k IH]; cbn [Qpow]; [ lra | apply Qmult_lt_0_compat; assumption ].
Qed.

Lemma qabs_qpow : forall u k, Qabs (Qpow u k) == Qpow (Qabs u) k.
Proof.
  intros u k. induction k as [| k IH]; cbn [Qpow]; [ reflexivity | ].
  rewrite Qabs_Qmult, IH. reflexivity.
Qed.

Lemma geom_sum_pos_bound_half : forall N r,
  0 <= r -> r <= (1 # 2) -> geom_sum_pos N r <= 2 * r.
Proof.
  intros N r Hr Hhalf.
  assert (Hid : (1 - r) * geom_sum_pos N r == r - Qpow r (S N)).
  { induction N as [| k IH].
    - cbn [geom_sum_pos Qpow]. ring.
    - change (geom_sum_pos (S k) r) with (geom_sum_pos k r + Qpow r (S k)).
      change (Qpow r (S (S k))) with (r * Qpow r (S k)).
      assert (E : (1 - r) * (geom_sum_pos k r + Qpow r (S k)) ==
                  (1 - r) * geom_sum_pos k r + Qpow r (S k) - r * Qpow r (S k)) by ring.
      rewrite E, IH. ring. }
  pose proof (qpow_nonneg r (S N) Hr) as Hpow.
  assert (H1 : (1 - r) * geom_sum_pos N r <= r) by lra.
  assert (H2 : (1 # 2) * geom_sum_pos N r <= (1 - r) * geom_sum_pos N r).
  { assert (Hg : 0 <= geom_sum_pos N r).
    { clear Hid H1. induction N as [| k IH]; cbn [geom_sum_pos]; [ lra | ].
      pose proof (qpow_nonneg r (S k) Hr). lra. }
    apply Qmult_le_compat_r; lra. }
  lra.
Qed.

(** Stage-coupled hyperfinite difference quotient of exp at 0 along h. *)
Definition exp_zero_quotient (h : GProc) (n : nat) : Q :=
  (exp_partial (S n) (h n) - 1) / h n.

Lemma exp_zero_quotient_error_le : forall (N : nat) (u : Q),
  ~ u == 0 -> Qabs u <= 1 ->
  Qabs ((exp_partial (S N) u - 1) / u - 1) <= Qabs u.
Proof.
  intros N u Hnz Hu1.
  assert (Hle_geom : Qabs ((exp_partial (S N) u - 1) / u - 1) <= geom_sum_pos N (Qabs u * (1 # 2))).
  { induction N as [| k IH].
    - cbn [exp_partial Qpow fact_Q geom_sum_pos].
      assert (E : (1 + u * 1 / (inject_Z (Z.of_nat 1) * 1) - 1) / u - 1 == 0)
        by (change (inject_Z (Z.of_nat 1)) with 1; field; exact Hnz).
      rewrite (Qabs_wd _ _ E), Qabs_pos; lra.
    - cbn [geom_sum_pos].
      assert (Estep : (exp_partial (S (S k)) u - 1) / u - 1 ==
                      ((exp_partial (S k) u - 1) / u - 1) + Qpow u (S k) / fact_Q (S (S k))).
      { change (exp_partial (S (S k)) u) with (exp_partial (S k) u + Qpow u (S (S k)) / fact_Q (S (S k))).
        change (Qpow u (S (S k))) with (u * Qpow u (S k)).
        pose proof (fact_Q_pos (S (S k))). field. split; [ lra | exact Hnz ]. }
      rewrite (Qabs_wd _ _ Estep).
      apply Qle_trans with (Qabs ((exp_partial (S k) u - 1) / u - 1) +
                            Qabs (Qpow u (S k) / fact_Q (S (S k))));
        [ apply Qabs_triangle | ].
      assert (Hterm : Qabs (Qpow u (S k) / fact_Q (S (S k))) <= Qpow (Qabs u * (1 # 2)) (S k)).
      { unfold Qdiv. rewrite Qabs_Qmult, qabs_qpow, Qabs_Qinv.
        pose proof (fact_Q_pos (S (S k))) as Hf.
        rewrite (Qabs_pos (fact_Q (S (S k)))) by lra.
        pose proof (fact_Q_ge_pow2 (S k)) as Hfp.
        assert (Hp2 : 0 < Qpow 2 (S k)) by (apply qpow_pos; lra).
        assert (Hinv_le : / fact_Q (S (S k)) <= / Qpow 2 (S k)).
        { apply (Qmult_le_r _ _ (fact_Q (S (S k))) Hf).
          assert (Ef : / fact_Q (S (S k)) * fact_Q (S (S k)) == 1) by (field; lra). rewrite Ef.
          apply (Qmult_le_l _ _ (Qpow 2 (S k)) Hp2).
          assert (Ec : Qpow 2 (S k) * (/ Qpow 2 (S k) * fact_Q (S (S k))) == fact_Q (S (S k)))
            by (field; lra).
          lra. }
        assert (Hpow_eq : Qpow (Qabs u) (S k) * / Qpow 2 (S k) == Qpow (Qabs u * (1 # 2)) (S k)).
        { clear. induction k as [| j IHj].
          - cbn [Qpow]. field.
          - change (Qpow (Qabs u) (S (S j))) with (Qabs u * Qpow (Qabs u) (S j)).
            change (Qpow 2 (S (S j))) with (2 * Qpow 2 (S j)).
            change (Qpow (Qabs u * (1 # 2)) (S (S j))) with ((Qabs u * (1 # 2)) * Qpow (Qabs u * (1 # 2)) (S j)).
            rewrite <- IHj.
            pose proof (qpow_pos 2 (S j) ltac:(lra)).
            field. lra. }
        rewrite <- Hpow_eq.
        apply qmult_le_l_nonneg; [ exact Hinv_le | apply qpow_nonneg, Qabs_nonneg ]. }
      lra. }
  pose proof (Qabs_nonneg u).
  pose proof (geom_sum_pos_bound_half N (Qabs u * (1 # 2)) ltac:(lra) ltac:(lra)).
  lra.
Qed.

(** ★ Transcendental shadow 1: st((exp_{n+1}(h_n) - 1) / h_n) = 1 along EVERY infinitesimal step! *)
Theorem exp_zero_hyperfinite_shadow : forall h : GProc,
  step h -> StandardPart.converges (exp_zero_quotient h) 1.
Proof.
  intros h [Hinf Hnz]. apply converges_qabs_iff. intros eps Heps.
  destruct (Hinf 1 ltac:(lra)) as [N1 HN1].
  destruct (Hinf eps Heps) as [N2 HN2].
  exists (Nat.max N1 N2). intros n Hn.
  pose proof (HN1 n ltac:(lia)) as H1.
  pose proof (HN2 n ltac:(lia)) as He.
  unfold exp_zero_quotient.
  pose proof (exp_zero_quotient_error_le n (h n) (Hnz n) ltac:(lra)).
  lra.
Qed.

(** Alternating logarithm series ln(1 + u) = u - u^2/2 + u^3/3 - ... *)
Fixpoint alt_sign (k : nat) : Q :=
  match k with
  | O => 1
  | S j => - alt_sign j
  end.

Lemma qabs_alt_sign : forall k, Qabs (alt_sign k) == 1.
Proof.
  induction k as [| j IH]; cbn [alt_sign]; [ reflexivity | rewrite Qabs_opp; exact IH ].
Qed.

Fixpoint ln1p_partial (N : nat) (u : Q) : Q :=
  match N with
  | O => 0
  | S k => ln1p_partial k u + alt_sign k * Qpow u (S k) / inject_Z (Z.of_nat (S k))
  end.

Definition ln_one_quotient (h : GProc) (n : nat) : Q :=
  ln1p_partial (S n) (h n) / h n.

Lemma ln_one_quotient_error_le : forall (N : nat) (u : Q),
  ~ u == 0 -> Qabs u <= (1 # 2) ->
  Qabs (ln1p_partial (S N) u / u - 1) <= 2 * Qabs u.
Proof.
  intros N u Hnz Hu.
  assert (Hle_geom : Qabs (ln1p_partial (S N) u / u - 1) <= geom_sum_pos N (Qabs u)).
  { induction N as [| k IH].
    - cbn [ln1p_partial alt_sign Qpow geom_sum_pos].
      assert (E : (0 + 1 * (u * 1) / inject_Z (Z.of_nat 1)) / u - 1 == 0)
        by (change (inject_Z (Z.of_nat 1)) with 1; field; exact Hnz).
      rewrite (Qabs_wd _ _ E), Qabs_pos; lra.
    - cbn [geom_sum_pos].
      assert (Hden : 0 < inject_Z (Z.of_nat (S (S k))))
        by (change 0 with (inject_Z 0); rewrite <- Zlt_Qlt; lia).
      assert (Estep : ln1p_partial (S (S k)) u / u - 1 ==
                      (ln1p_partial (S k) u / u - 1) +
                      alt_sign (S k) * Qpow u (S k) / inject_Z (Z.of_nat (S (S k)))).
      { change (ln1p_partial (S (S k)) u) with
          (ln1p_partial (S k) u + alt_sign (S k) * Qpow u (S (S k)) / inject_Z (Z.of_nat (S (S k)))).
        change (Qpow u (S (S k))) with (u * Qpow u (S k)).
        field. split; [ lra | exact Hnz ]. }
      rewrite (Qabs_wd _ _ Estep).
      apply Qle_trans with (Qabs (ln1p_partial (S k) u / u - 1) +
                            Qabs (alt_sign (S k) * Qpow u (S k) / inject_Z (Z.of_nat (S (S k)))));
        [ apply Qabs_triangle | ].
      assert (Hterm : Qabs (alt_sign (S k) * Qpow u (S k) / inject_Z (Z.of_nat (S (S k)))) <=
                      Qpow (Qabs u) (S k)).
      { unfold Qdiv. rewrite !Qabs_Qmult, qabs_alt_sign, qabs_qpow, Qabs_Qinv, (Qabs_pos (inject_Z _)) by lra.
        assert (Hge1 : 1 <= inject_Z (Z.of_nat (S (S k))))
          by (change 1 with (inject_Z 1); rewrite <- Zle_Qle; lia).
        assert (Hinv1 : / inject_Z (Z.of_nat (S (S k))) <= 1).
        { apply (Qmult_le_r _ _ (inject_Z (Z.of_nat (S (S k)))) Hden).
          assert (Ed : / inject_Z (Z.of_nat (S (S k))) * inject_Z (Z.of_nat (S (S k))) == 1) by (field; lra).
          rewrite Ed. lra. }
        pose proof (qpow_nonneg (Qabs u) (S k) (Qabs_nonneg u)).
        assert (E1 : 1 * Qpow (Qabs u) (S k) * / inject_Z (Z.of_nat (S (S k))) ==
                     Qpow (Qabs u) (S k) * / inject_Z (Z.of_nat (S (S k)))) by ring.
        rewrite E1.
        apply Qle_trans with (Qpow (Qabs u) (S k) * 1); [ apply qmult_le_l_nonneg; lra | lra ]. }
      lra. }
  pose proof (geom_sum_pos_bound_half N (Qabs u) (Qabs_nonneg u) Hu).
  lra.
Qed.

(** ★ Transcendental shadow 2: st(ln_{n+1}(1 + h_n) / h_n) = 1 along EVERY infinitesimal step! *)
Theorem ln_one_hyperfinite_shadow : forall h : GProc,
  step h -> StandardPart.converges (ln_one_quotient h) 1.
Proof.
  intros h [Hinf Hnz]. apply converges_qabs_iff. intros eps Heps.
  destruct (Hinf (1 # 2) ltac:(lra)) as [N1 HN1].
  destruct (Hinf (eps * (1 # 2)) ltac:(lra)) as [N2 HN2].
  exists (Nat.max N1 N2). intros n Hn.
  pose proof (HN1 n ltac:(lia)) as H1.
  pose proof (HN2 n ltac:(lia)) as He.
  unfold ln_one_quotient.
  pose proof (ln_one_quotient_error_le n (h n) (Hnz n) ltac:(lra)).
  lra.
Qed.

(** ★ Transcendental shadow 3 (connecting st with Part-IV CauchySeq reals at arbitrary x in Q!):
      exp_partial n x forms a Part-IV CauchySeq exp_real x, and along EVERY infinitesimal step h
      the stage-n quotient differs from the n-th term of exp_real x by a quantity tending to 0. *)
Definition qceil_nat (q : Q) : nat :=
  S (Z.to_nat (Z.div (Z.abs (Qnum q)) (Z.pos (Qden q)))).

Lemma qabs_lt_qceil_nat : forall q : Q,
  Qabs q < inject_Z (Z.of_nat (qceil_nat q)).
Proof.
  intros [a b]. unfold qceil_nat, Qabs. cbn [Qnum Qden].
  unfold Qlt; cbn [Qnum Qden inject_Z]. rewrite Z.mul_1_r.
  pose proof (Z.div_mod (Z.abs a) (Z.pos b) ltac:(lia)) as Hdm.
  pose proof (Z.mod_pos_bound (Z.abs a) (Z.pos b) ltac:(lia)) as Hmod.
  assert (Hnn : (0 <= Z.abs a / Z.pos b)%Z) by (apply Z.div_pos; lia).
  rewrite Nat2Z.inj_succ, Z2Nat.id by exact Hnn.
  nia.
Qed.

Lemma exp_term_ratio_half : forall (x : Q) (k : nat),
  (2 * qceil_nat x <= k)%nat ->
  Qabs (Qpow x (S k) / fact_Q (S k)) <= (1 # 2) * Qabs (Qpow x k / fact_Q k).
Proof.
  intros x k Hk.
  pose proof (qabs_lt_qceil_nat x) as Hcx.
  assert (Hden : 2 * Qabs x <= inject_Z (Z.of_nat (S k))).
  { apply Qle_trans with (2 * inject_Z (Z.of_nat (qceil_nat x))); [ lra | ].
    change 2 with (inject_Z 2). rewrite <- inject_Z_mult, <- Zle_Qle. lia. }
  unfold Qdiv. rewrite !Qabs_Qmult, !Qabs_Qinv.
  pose proof (fact_Q_pos k) as Hfk.
  pose proof (fact_Q_pos (S k)) as Hfsk.
  rewrite (Qabs_pos (fact_Q k)) by lra.
  rewrite (Qabs_pos (fact_Q (S k))) by lra.
  cbn [Qpow fact_Q]. rewrite Qabs_Qmult.
  assert (Hsk_pos : 0 < inject_Z (Z.of_nat (S k)))
    by (change 0 with (inject_Z 0); rewrite <- Zlt_Qlt; lia).
  assert (Hinv_step : Qabs x * / (inject_Z (Z.of_nat (S k)) * fact_Q k) <= (1 # 2) * / fact_Q k).
  { apply (Qmult_le_r _ _ (inject_Z (Z.of_nat (S k)) * fact_Q k) Hfsk).
    assert (E1 : Qabs x * / (inject_Z (Z.of_nat (S k)) * fact_Q k) * (inject_Z (Z.of_nat (S k)) * fact_Q k) ==
                 Qabs x) by (field; lra).
    assert (E2 : (1 # 2) * / fact_Q k * (inject_Z (Z.of_nat (S k)) * fact_Q k) ==
                 (1 # 2) * inject_Z (Z.of_nat (S k))) by (field; lra).
    lra. }
  assert (Eassoc : (Qabs x * Qabs (Qpow x k)) * / (inject_Z (Z.of_nat (S k)) * fact_Q k) ==
                   Qabs (Qpow x k) * (Qabs x * / (inject_Z (Z.of_nat (S k)) * fact_Q k))) by ring.
  rewrite Eassoc.
  assert (Erhs : (1 # 2) * (Qabs (Qpow x k) * / fact_Q k) ==
                 Qabs (Qpow x k) * ((1 # 2) * / fact_Q k)) by ring.
  rewrite Erhs.
  apply qmult_le_l_nonneg; [ exact Hinv_step | apply Qabs_nonneg ].
Qed.

Lemma exp_term_geometric_decay : forall (x : Q) (K d : nat),
  (2 * qceil_nat x <= K)%nat ->
  Qabs (Qpow x (K + d)%nat / fact_Q (K + d)%nat) <=
  GermFieldByMeasure.half_power d * Qabs (Qpow x K / fact_Q K).
Proof.
  intros x K d HK. induction d as [| d IH].
  - rewrite Nat.add_0_r. cbn [GermFieldByMeasure.half_power]. lra.
  - rewrite Nat.add_succ_r. cbn [GermFieldByMeasure.half_power].
    apply Qle_trans with ((1 # 2) * Qabs (Qpow x (K + d)%nat / fact_Q (K + d)%nat)).
    + apply exp_term_ratio_half. lia.
    + assert (E : GermFieldByMeasure.half_power d * (1 # 2) * Qabs (Qpow x K / fact_Q K) ==
                  (1 # 2) * (GermFieldByMeasure.half_power d * Qabs (Qpow x K / fact_Q K))) by ring.
      rewrite E. apply qmult_le_l_nonneg; [ exact IH | lra ].
Qed.

Fixpoint half_power_sum (d : nat) : Q :=
  match d with
  | O => 0
  | S j => half_power_sum j + GermFieldByMeasure.half_power (S j)
  end.

Lemma half_power_sum_le_1 : forall d : nat,
  half_power_sum d <= 1.
Proof.
  assert (Hid : forall d, half_power_sum d + GermFieldByMeasure.half_power d == 1).
  { induction d as [| d IH].
    - cbn [half_power_sum GermFieldByMeasure.half_power]. lra.
    - change (half_power_sum (S d)) with (half_power_sum d + GermFieldByMeasure.half_power (S d)).
      change (GermFieldByMeasure.half_power (S d)) with (GermFieldByMeasure.half_power d * (1 # 2)).
      lra. }
  intro d. pose proof (Hid d). pose proof (GermFieldByMeasure.half_power_pos d). lra.
Qed.

Lemma exp_tail_bound : forall (x : Q) (m d : nat),
  (2 * qceil_nat x <= m)%nat ->
  Qabs (exp_partial (m + d)%nat x - exp_partial m x) <=
  Qabs (Qpow x m / fact_Q m).
Proof.
  intros x m d Hm.
  assert (Hstep : Qabs (exp_partial (m + d)%nat x - exp_partial m x) <=
                  half_power_sum d * Qabs (Qpow x m / fact_Q m)).
  { induction d as [| d IH].
    - rewrite Nat.add_0_r. cbn [half_power_sum].
      assert (E : exp_partial m x - exp_partial m x == 0) by ring.
      rewrite (Qabs_wd _ _ E), Qabs_pos; lra.
    - rewrite Nat.add_succ_r.
      change (exp_partial (S (m + d)) x) with
        (exp_partial (m + d)%nat x + Qpow x (S (m + d)) / fact_Q (S (m + d))).
      change (half_power_sum (S d)) with (half_power_sum d + GermFieldByMeasure.half_power (S d)).
      assert (E : exp_partial (m + d)%nat x + Qpow x (S (m + d)) / fact_Q (S (m + d)) - exp_partial m x ==
                  (exp_partial (m + d)%nat x - exp_partial m x) + Qpow x (S (m + d)) / fact_Q (S (m + d))) by ring.
      rewrite (Qabs_wd _ _ E).
      apply Qle_trans with (Qabs (exp_partial (m + d)%nat x - exp_partial m x) +
                            Qabs (Qpow x (S (m + d)) / fact_Q (S (m + d))));
        [ apply Qabs_triangle | ].
      replace (S (m + d))%nat with (m + S d)%nat by lia.
      pose proof (exp_term_geometric_decay x m (S d) Hm) as Hdec.
      assert (Edist : (half_power_sum d + GermFieldByMeasure.half_power (S d)) * Qabs (Qpow x m / fact_Q m) ==
                      half_power_sum d * Qabs (Qpow x m / fact_Q m) +
                      GermFieldByMeasure.half_power (S d) * Qabs (Qpow x m / fact_Q m)) by ring.
      lra. }
  pose proof (half_power_sum_le_1 d) as H1.
  pose proof (Qabs_nonneg (Qpow x m / fact_Q m)).
  apply Qle_trans with (1 * Qabs (Qpow x m / fact_Q m)); [ | lra ].
  apply Qle_trans with (half_power_sum d * Qabs (Qpow x m / fact_Q m)); [ exact Hstep | ].
  apply Qmult_le_compat_r; lra.
Qed.

Theorem exp_partial_is_cauchy : forall x : Q,
  CauchyReal.is_cauchy (fun n => exp_partial n x).
Proof.
  intros x eps Heps.
  pose (K := (2 * qceil_nat x)%nat).
  pose (C := Qabs (Qpow x K / fact_Q K) + 1).
  assert (HC_pos : 0 < C) by (unfold C; pose proof (Qabs_nonneg (Qpow x K / fact_Q K)); lra).
  destruct (delta_infinitesimal (eps / C) ltac:(apply Qlt_shift_div_l; lra)) as [D HD].
  exists (K + D)%nat. intros m n Hm Hn.
  assert (Hbound_from : forall p q, (K + D <= p)%nat -> (p <= q)%nat ->
    Qabs (exp_partial q x - exp_partial p x) < eps).
  { intros p q Hp Hpq.
    replace q with (p + (q - p))%nat by lia.
    apply Qle_lt_trans with (Qabs (Qpow x p / fact_Q p)).
    - apply exp_tail_bound. unfold K in Hp; lia.
    - replace p with (K + (p - K))%nat by lia.
      apply Qle_lt_trans with (GermFieldByMeasure.half_power (p - K)%nat * Qabs (Qpow x K / fact_Q K)).
      + apply exp_term_geometric_decay. unfold K; lia.
      + apply Qle_lt_trans with (delta (p - K)%nat * C).
        * apply Qle_trans with (delta (p - K)%nat * Qabs (Qpow x K / fact_Q K)).
          -- apply Qmult_le_compat_r; [ apply GermFieldByMeasure.half_power_delta | apply Qabs_nonneg ].
          -- apply qmult_le_l_nonneg; [ unfold C; lra | pose proof (delta_positive (p - K)%nat); lra ].
        * pose proof (HD (p - K)%nat ltac:(lia)) as Hd_lt.
          rewrite (Qabs_pos (delta (p - K)%nat)) in Hd_lt by (pose proof (delta_positive (p - K)%nat); lra).
          pose proof (proj2 (Qmult_lt_r (delta (p - K)%nat) (eps / C) C HC_pos) Hd_lt) as Hmul.
          assert (Ec : eps / C * C == eps) by (field; lra).
          lra. }
  destruct (Nat.le_gt_cases m n) as [Hmn | Hnm].
  - assert (E : exp_partial m x - exp_partial n x == - (exp_partial n x - exp_partial m x)) by ring.
    rewrite (Qabs_wd _ _ E), Qabs_opp.
    exact (Hbound_from m n Hm Hmn).
  - apply Hbound_from; lia.
Qed.

Definition exp_real (x : Q) : CauchySeq :=
  mkCauchy (fun n => exp_partial n x) (exp_partial_is_cauchy x).

(** Genuine binomial secant error bound for ((x + u)^m - x^m)/u - m x^(m-1). *)
Fixpoint pow_secant (m : nat) (x u : Q) : Q :=
  match m with
  | O => 0
  | S k => (x + u) * pow_secant k x u + Qpow x k
  end.

Lemma pow_secant_identity : forall (m : nat) (x u : Q),
  Qpow (x + u) m - Qpow x m == u * pow_secant m x u.
Proof.
  induction m as [| k IH]; intros x u; cbn [Qpow pow_secant].
  - ring.
  - assert (E : (x + u) * Qpow (x + u) k - x * Qpow x k ==
                (x + u) * (Qpow (x + u) k - Qpow x k) + u * Qpow x k) by ring.
    rewrite E, IH. ring.
Qed.

Lemma pow_secant_linear_error : forall (m : nat) (x u B : Q),
  1 <= B -> Qabs x <= B -> Qabs (x + u) <= B ->
  Qabs (pow_secant m x u - inject_Z (Z.of_nat m) * Qpow x (Nat.pred m)) <=
  Qabs u * Qpow (2 * B) m.
Proof.
  induction m as [| k IH]; intros x u B HB Hx Hxu.
  - cbn [pow_secant Qpow].
    assert (E : 0 - 0 * 1 == 0) by ring.
    rewrite (Qabs_wd _ _ E), Qabs_pos by lra.
    pose proof (Qabs_nonneg u). lra.
  - destruct k as [| j].
    + cbn [pow_secant Qpow Nat.pred].
      assert (E : (x + u) * 0 + 1 - 1 * 1 == 0) by ring.
      rewrite (Qabs_wd _ _ E), Qabs_pos by lra.
      pose proof (Qabs_nonneg u).
      assert (0 <= 2 * B * 1) by lra.
      apply Qmult_le_0_compat; lra.
    + cbn [Nat.pred] in *.
      assert (Erec : pow_secant (S (S j)) x u - inject_Z (Z.of_nat (S (S j))) * Qpow x (S j) ==
                     (x + u) * (pow_secant (S j) x u - inject_Z (Z.of_nat (S j)) * Qpow x j) +
                     u * (inject_Z (Z.of_nat (S j)) * Qpow x j)).
      { change (pow_secant (S (S j)) x u) with ((x + u) * pow_secant (S j) x u + Qpow x (S j)).
        change (Qpow x (S j)) with (x * Qpow x j).
        replace (Z.of_nat (S (S j))) with (Z.of_nat (S j) + 1)%Z by lia.
        rewrite inject_Z_plus. change (inject_Z 1) with 1. ring. }
      rewrite (Qabs_wd _ _ Erec).
      apply Qle_trans with (Qabs ((x + u) * (pow_secant (S j) x u - inject_Z (Z.of_nat (S j)) * Qpow x j)) +
                            Qabs (u * (inject_Z (Z.of_nat (S j)) * Qpow x j)));
        [ apply Qabs_triangle | ].
      rewrite !Qabs_Qmult.
      pose proof (IH x u B HB Hx Hxu) as Hih.
      assert (Hj_pow2 : inject_Z (Z.of_nat (S j)) <= Qpow 2 (S j)).
      { clear. induction j as [| j IHj]; [ vm_compute; discriminate | ].
        change (Qpow 2 (S (S j))) with (2 * Qpow 2 (S j)).
        replace (Z.of_nat (S (S j))) with (Z.of_nat (S j) + 1)%Z by lia.
        rewrite inject_Z_plus. change (inject_Z 1) with 1.
        assert (H1 : 1 <= Qpow 2 (S j)).
        { clear. induction j as [| j IH]; [ vm_compute; discriminate | ].
          change (Qpow 2 (S (S j))) with (2 * Qpow 2 (S j)). lra. }
        lra. }
      assert (Hxpow : Qabs (Qpow x j) <= Qpow B (S j)).
      { rewrite qabs_qpow.
        apply Qle_trans with (Qpow B j).
        - clear -HB Hx. pose proof (Qabs_nonneg x).
          induction j as [| j IHj]; cbn [Qpow]; [ lra | ].
          apply Qle_trans with (B * Qpow (Qabs x) j).
          + apply Qmult_le_compat_r; [ exact Hx | apply qpow_nonneg; lra ].
          + apply qmult_le_l_nonneg; [ exact IHj | lra ].
        - cbn [Qpow]. pose proof (qpow_nonneg B j ltac:(lra)).
          assert (1 * Qpow B j <= B * Qpow B j) by (apply Qmult_le_compat_r; lra). lra. }
      assert (H2B : Qpow 2 (S j) * Qpow B (S j) == Qpow (2 * B) (S j)).
      { clear. induction j as [| j IHj]; [ cbn [Qpow]; ring | ].
        change (Qpow 2 (S (S j))) with (2 * Qpow 2 (S j)).
        change (Qpow B (S (S j))) with (B * Qpow B (S j)).
        change (Qpow (2 * B) (S (S j))) with ((2 * B) * Qpow (2 * B) (S j)).
        rewrite <- IHj. ring. }
      assert (Hterm2 : Qabs (inject_Z (Z.of_nat (S j))) * Qabs (Qpow x j) <= Qpow (2 * B) (S j)).
      { rewrite (Qabs_pos (inject_Z (Z.of_nat (S j))))
          by (change 0 with (inject_Z 0); rewrite <- Zle_Qle; lia).
        rewrite <- H2B.
        apply Qle_trans with (Qpow 2 (S j) * Qabs (Qpow x j)).
        - apply Qmult_le_compat_r; [ exact Hj_pow2 | apply Qabs_nonneg ].
        - apply qmult_le_l_nonneg; [ exact Hxpow | apply qpow_nonneg; lra ]. }
      pose proof (Qabs_nonneg (pow_secant (S j) x u - inject_Z (Z.of_nat (S j)) * Qpow x j)).
      pose proof (Qabs_nonneg u).
      pose proof (qpow_nonneg (2 * B) (S j) ltac:(lra)).
      assert (T1 : Qabs (x + u) * Qabs (pow_secant (S j) x u - inject_Z (Z.of_nat (S j)) * Qpow x j) <=
                   B * (Qabs u * Qpow (2 * B) (S j))).
      { apply Qle_trans with (B * Qabs (pow_secant (S j) x u - inject_Z (Z.of_nat (S j)) * Qpow x j)).
        - apply Qmult_le_compat_r; lra.
        - apply qmult_le_l_nonneg; lra. }
      assert (T2 : Qabs u * (Qabs (inject_Z (Z.of_nat (S j))) * Qabs (Qpow x j)) <=
                   B * (Qabs u * Qpow (2 * B) (S j))).
      { apply Qle_trans with (1 * (Qabs u * Qpow (2 * B) (S j))).
        - assert (E1 : 1 * (Qabs u * Qpow (2 * B) (S j)) == Qabs u * Qpow (2 * B) (S j)) by ring.
          rewrite E1. apply qmult_le_l_nonneg; [ exact Hterm2 | lra ].
        - apply Qmult_le_compat_r; [ lra | apply Qmult_le_0_compat; lra ]. }
      change (Qpow (2 * B) (S (S j))) with ((2 * B) * Qpow (2 * B) (S j)).
      assert (Edist : Qabs u * ((2 * B) * Qpow (2 * B) (S j)) ==
                      B * (Qabs u * Qpow (2 * B) (S j)) + B * (Qabs u * Qpow (2 * B) (S j))) by ring.
      lra.
Qed.

Lemma exp_series_uniform_bound : forall (R : Q) (N : nat),
  0 <= R ->
  exp_partial N R <=
  exp_partial (2 * qceil_nat R)%nat R + Qpow R (2 * qceil_nat R)%nat / fact_Q (2 * qceil_nat R)%nat.
Proof.
  intros R N HR.
  pose (K := (2 * qceil_nat R)%nat). fold K.
  destruct (Nat.le_gt_cases N K) as [Hle | Hgt].
  - assert (Hmono : forall a b, (a <= b)%nat -> exp_partial a R <= exp_partial b R).
    { intros a b Hab. induction Hab as [| b _ IHb]; [ apply Qle_refl | ].
      cbn [exp_partial].
      assert (0 <= Qpow R (S b) / fact_Q (S b)).
      { unfold Qdiv. apply Qmult_le_0_compat; [ apply qpow_nonneg; exact HR | ].
        apply Qlt_le_weak, Qinv_lt_0_compat, fact_Q_pos. }
      lra. }
    pose proof (Hmono N K Hle).
    assert (0 <= Qpow R K / fact_Q K).
    { unfold Qdiv. apply Qmult_le_0_compat; [ apply qpow_nonneg; exact HR | ].
      apply Qlt_le_weak, Qinv_lt_0_compat, fact_Q_pos. }
    lra.
  - replace N with (K + (N - K))%nat by lia.
    pose proof (exp_tail_bound R K (N - K)%nat (le_n K)) as Htail.
    pose proof (Qle_Qabs (exp_partial (K + (N - K))%nat R - exp_partial K R)) as Hle_abs.
    assert (Hpos_K : 0 <= Qpow R K / fact_Q K).
    { unfold Qdiv. apply Qmult_le_0_compat; [ apply qpow_nonneg; exact HR | ].
      apply Qlt_le_weak, Qinv_lt_0_compat, fact_Q_pos. }
    rewrite (Qabs_pos (Qpow R K / fact_Q K)) in Htail by exact Hpos_K.
    lra.
Qed.

(** ★ The stage-coupled difference quotient of exp at ANY rational x along ANY infinitesimal step h
      approaches the terms of the Part-IV CauchySeq exp_real x (0 axioms). *)
Theorem exp_true_quotient_shadow_is_exp_real : forall (x : Q) (h : GProc),
  step h ->
  forall eps : Q, 0 < eps ->
    exists N : nat, forall n : nat, (N <= n)%nat ->
      Qabs ((exp_partial (S n) (x + h n) - exp_partial (S n) x) / h n - cs_seq (exp_real x) n) < eps.
Proof.
  intros x h [Hinf Hnz] eps Heps.
  pose (B := Qabs x + 1).
  assert (HB1 : 1 <= B) by (unfold B; pose proof (Qabs_nonneg x); lra).
  pose (R := 2 * B).
  assert (HR0 : 0 <= R) by (unfold R; lra).
  pose (KR := (2 * qceil_nat R)%nat).
  pose (M := exp_partial KR R + Qpow R KR / fact_Q KR + 1).
  assert (HM_pos : 0 < M).
  { unfold M.
    assert (H0 : 1 <= exp_partial KR R).
    { clear -HR0. induction KR as [| k IH]; cbn [exp_partial]; [ lra | ].
      assert (0 <= Qpow R (S k) / fact_Q (S k)).
      { unfold Qdiv. apply Qmult_le_0_compat; [ apply qpow_nonneg; exact HR0 | ].
        apply Qlt_le_weak, Qinv_lt_0_compat, fact_Q_pos. }
      lra. }
    assert (0 <= Qpow R KR / fact_Q KR).
    { unfold Qdiv. apply Qmult_le_0_compat; [ apply qpow_nonneg; exact HR0 | ].
      apply Qlt_le_weak, Qinv_lt_0_compat, fact_Q_pos. }
    lra. }
  destruct (Hinf 1 ltac:(lra)) as [N1 HN1].
  destruct (Hinf (eps / M) ltac:(apply Qlt_shift_div_l; lra)) as [N2 HN2].
  exists (Nat.max N1 N2). intros n Hn.
  pose proof (HN1 n ltac:(lia)) as Hh1.
  pose proof (HN2 n ltac:(lia)) as Hhe.
  assert (HxB : Qabs x <= B) by (unfold B; lra).
  assert (HxuB : Qabs (x + h n) <= B) by (pose proof (Qabs_triangle x (h n)); unfold B; lra).
  assert (Hsum_bound : forall k : nat,
    Qabs ((exp_partial (S k) (x + h n) - exp_partial (S k) x) / h n - exp_partial k x) <=
    Qabs (h n) * (exp_partial (S k) R - 1)).
  { induction k as [| k IH].
    - cbn [exp_partial Qpow fact_Q].
      change (inject_Z (Z.of_nat 1)) with 1.
      assert (E : (1 + (x + h n) * 1 / (1 * 1) - (1 + x * 1 / (1 * 1))) / h n - 1 == 0)
        by (field; exact (Hnz n)).
      rewrite (Qabs_wd _ _ E), Qabs_pos by lra.
      assert (0 <= Qabs (h n)) by apply Qabs_nonneg.
      assert (0 <= 1 + R * 1 / (1 * 1) - 1) by (assert (E2 : 1 + R * 1 / (1 * 1) - 1 == R) by field; lra).
      apply Qmult_le_0_compat; assumption.
    - assert (Estep :
        (exp_partial (S (S k)) (x + h n) - exp_partial (S (S k)) x) / h n - exp_partial (S k) x ==
        ((exp_partial (S k) (x + h n) - exp_partial (S k) x) / h n - exp_partial k x) +
        (pow_secant (S (S k)) x (h n) - inject_Z (Z.of_nat (S (S k))) * Qpow x (S k)) / fact_Q (S (S k))).
      { change (exp_partial (S (S k)) (x + h n)) with
          (exp_partial (S k) (x + h n) + Qpow (x + h n) (S (S k)) / fact_Q (S (S k))).
        change (exp_partial (S (S k)) x) with
          (exp_partial (S k) x + Qpow x (S (S k)) / fact_Q (S (S k))).
        change (exp_partial (S k) x) with
          (exp_partial k x + Qpow x (S k) / fact_Q (S k)) at 2.
        pose proof (pow_secant_identity (S (S k)) x (h n)) as Hps.
        assert (Hfk : 0 < fact_Q (S k)) by apply fact_Q_pos.
        assert (Hfsk : fact_Q (S (S k)) == inject_Z (Z.of_nat (S (S k))) * fact_Q (S k)) by reflexivity.
        assert (Hsk_pos : 0 < inject_Z (Z.of_nat (S (S k))))
          by (change 0 with (inject_Z 0); rewrite <- Zlt_Qlt; lia).
        assert (Eterm : (Qpow (x + h n) (S (S k)) / fact_Q (S (S k)) - Qpow x (S (S k)) / fact_Q (S (S k))) / h n -
                        Qpow x (S k) / fact_Q (S k) ==
                        (pow_secant (S (S k)) x (h n) - inject_Z (Z.of_nat (S (S k))) * Qpow x (S k)) / fact_Q (S (S k))).
        { assert (Ediff : Qpow (x + h n) (S (S k)) / fact_Q (S (S k)) - Qpow x (S (S k)) / fact_Q (S (S k)) ==
                          (Qpow (x + h n) (S (S k)) - Qpow x (S (S k))) / fact_Q (S (S k)))
            by (pose proof (fact_Q_pos (S (S k))); field; lra).
          rewrite Ediff, Hps, Hfsk. field. repeat split; [ lra | lra | exact (Hnz n) ]. }
        pose proof (Hnz n) as Hhnz.
        assert (Elhs : (exp_partial (S k) (x + h n) + Qpow (x + h n) (S (S k)) / fact_Q (S (S k)) -
                        (exp_partial (S k) x + Qpow x (S (S k)) / fact_Q (S (S k)))) / h n -
                       (exp_partial k x + Qpow x (S k) / fact_Q (S k)) ==
                       ((exp_partial (S k) (x + h n) - exp_partial (S k) x) / h n - exp_partial k x) +
                       ((Qpow (x + h n) (S (S k)) / fact_Q (S (S k)) - Qpow x (S (S k)) / fact_Q (S (S k))) / h n -
                        Qpow x (S k) / fact_Q (S k)))
          by (pose proof (fact_Q_pos (S (S k))); field; repeat split; [ lra | lra | exact Hhnz ]).
        lra. }
      rewrite (Qabs_wd _ _ Estep).
      apply Qle_trans with
        (Qabs ((exp_partial (S k) (x + h n) - exp_partial (S k) x) / h n - exp_partial k x) +
         Qabs ((pow_secant (S (S k)) x (h n) - inject_Z (Z.of_nat (S (S k))) * Qpow x (S k)) / fact_Q (S (S k))));
        [ apply Qabs_triangle | ].
      pose proof (pow_secant_linear_error (S (S k)) x (h n) B HB1 HxB HxuB) as Hperr.
      cbn [Nat.pred] in Hperr.
      pose proof (fact_Q_pos (S (S k))) as Hfsk.
      assert (Hdiv_le : Qabs ((pow_secant (S (S k)) x (h n) - inject_Z (Z.of_nat (S (S k))) * Qpow x (S k)) /
                              fact_Q (S (S k))) <=
                        Qabs (h n) * (Qpow R (S (S k)) / fact_Q (S (S k)))).
      { unfold Qdiv. rewrite Qabs_Qmult, Qabs_Qinv, (Qabs_pos (fact_Q (S (S k)))) by lra.
        unfold R.
        assert (E1 : Qabs (h n) * (Qpow (2 * B) (S (S k)) * / fact_Q (S (S k))) ==
                     (Qabs (h n) * Qpow (2 * B) (S (S k))) * / fact_Q (S (S k))) by ring.
        rewrite E1. apply Qmult_le_compat_r; [ exact Hperr | apply Qlt_le_weak, Qinv_lt_0_compat; exact Hfsk ]. }
      change (exp_partial (S (S k)) R) with (exp_partial (S k) R + Qpow R (S (S k)) / fact_Q (S (S k))).
      assert (Edist : Qabs (h n) * (exp_partial (S k) R + Qpow R (S (S k)) / fact_Q (S (S k)) - 1) ==
                      Qabs (h n) * (exp_partial (S k) R - 1) +
                      Qabs (h n) * (Qpow R (S (S k)) / fact_Q (S (S k)))) by ring.
      lra. }
  cbn [cs_seq exp_real].
  apply Qle_lt_trans with (Qabs (h n) * (exp_partial (S n) R - 1)); [ exact (Hsum_bound n) | ].
  pose proof (exp_series_uniform_bound R (S n) HR0) as Hub.
  fold KR in Hub.
  assert (Hle_M : exp_partial (S n) R - 1 <= M) by (unfold M; lra).
  apply Qle_lt_trans with (Qabs (h n) * M).
  - apply qmult_le_l_nonneg; [ exact Hle_M | apply Qabs_nonneg ].
  - pose proof (proj2 (Qmult_lt_r (Qabs (h n)) (eps / M) M HM_pos) Hhe) as Hmul.
    assert (Ec : eps / M * M == eps) by (field; lra).
    lra.
Qed.

(** ★ CAPSTONE. *)
Theorem infinitesimal_calculus_and_transcendentals_capstone :
  (forall f g x Lf Lg, one_shadow f x Lf -> one_shadow g x Lg ->
      one_shadow (fun w => f w * g w) x (Lf * g x + f x * Lg)) /\
  (forall f g x Lf Lg, (forall u v, u == v -> g u == g v) ->
      one_shadow f x Lf -> one_shadow g (f x) Lg ->
      one_shadow (fun w => g (f w)) x (Lg * Lf)) /\
  (forall f x L, locally_lipschitz_secant f x ->
      StandardPart.converges (quotient f x delta) L -> has_derivative f x L) /\
  ((forall g : nat -> bool, has_derivative (spike_fn g) 0 0) <-> LPO) /\
  (forall h, step h -> StandardPart.converges (exp_zero_quotient h) 1 /\
                       StandardPart.converges (ln_one_quotient h) 1).
Proof.
  split; [ exact one_shadow_mul | ].
  split; [ exact one_shadow_chain | ].
  split; [ exact lipschitz_secant_single_step_gives_derivative_0ax | ].
  split; [ exact every_spike_differentiable_iff_LPO | ].
  intros h Hh. split; [ exact (exp_zero_hyperfinite_shadow h Hh) | exact (ln_one_hyperfinite_shadow h Hh) ].
Qed.
