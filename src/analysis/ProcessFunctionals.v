(** * ProcessFunctionals.v — Third rung of the reification ladder: functionals as processes,
      Element vs role-limit boundary at Level 3, formal & termwise series integration,
      and calculus of bounded linear functionals on BishopFun 0 1 as ToS System
       Elements: finite weight lists w : list Q inducing finitary functionals sum w_k a_k;
                 polynomial Bernstein quadratures Phi(B_n(f))
       Roles:    Level-3 finitization boundary (Element = finite Taylor-jet functional vs
                 role-limit = point evaluation eval_{x0} and integration I_{[0,x0]} for x0 <> 0);
                 ProcessFunctional on BishopFun 0 1 (linearity + sup-Lipschitz modulus)
       Rules:    formal antiderivative fps_integ ((int f)' = f, int geom = log1m, int exp = exp - 1);
                 termwise integration bridge eval(fps_integ a, x) ~~ integral_process(f, 0, x) for a
                 rational-valued f : BishopFun 0 x that represents eval a on [0, x];
                 functional continuity under Bernstein approximation Phi(B_n(f)) -> Phi(f)
       STATUS: 40 Qed, 0 Admitted, 0 axioms
       Author: Horsocrates | Date: December 2026
*)

From Stdlib Require Import QArith Qabs Qminmax Lqa Lia ZArith List Setoid Morphisms Ring.
Import ListNotations.

From ToS Require Import CauchyReal.
From ToS Require Import RealField.
From ToS Require Import Completeness.
From ToS Require Import SeriesConvergence.
From ToS Require Import PowerSeries.
From ToS Require Import CauchyProduct.
From ToS Require Import ExpFunctionalEquation.
From ToS Require Import FormalPowerSeries.
From ToS Require Import ProcessExp.
From ToS Require Import Tannery.
From ToS Require Import FPSEval.
From ToS Require Import LnMulReduction.
From ToS Require Import algebra.FormalSeriesRing.
From ToS Require Import algebra.FormalSeriesLayers.
From ToS Require Import algebra.FormalSeriesStrictHierarchyAndInversion.
From ToS Require Import analysis.SeriesEvaluation.
From ToS Require Import analysis.StoneWeierstrass.
From ToS Require Import analysis.RealLogarithmAndExpSurjectivity.
From ToS Require Import analysis.BishopFunctionAndWeierstrass.
From ToS Require Import process.ProcessCore.
From ToS Require Import process.ProcessArithmetic.
From ToS Require Import process.ProcessDerivative.
From ToS Require Import process.ProcessIntegral.
From ToS Require Import process.ProcessMCT.
From ToS Require Import process.ProcessFubiniGeneral.
From ToS Require Import Differentiation.
From ToS Require Import MeanValueTheorem.
From ToS Require Import RiemannIntegration.
From ToS Require Import process.ProcessRiemannComplete.

Open Scope Q_scope.
Local Open Scope cauchy_scope.

(* ================================================================== *)
(** ** 1. Formal antiderivative fps_integ and formal FTC               *)
(* ================================================================== *)

Definition fps_integ (f : FPS) : FPS :=
  fun n => match n with
           | O => 0
           | S k => / inject_Z (Z.of_nat (S k)) * f k
           end.

Lemma fps_integ_at_0 : forall f : FPS, fps_integ f 0%nat == 0.
Proof. intro f. reflexivity. Qed.

#[export] Instance fps_integ_proper : Proper (fps_eq ==> fps_eq) fps_integ.
Proof.
  intros f g Hfg [| k]; cbn [fps_integ]; [reflexivity | rewrite (Hfg k); reflexivity].
Qed.

Lemma fps_integ_add : forall f g : FPS,
  fps_eq (fps_integ (fps_add f g)) (fps_add (fps_integ f) (fps_integ g)).
Proof.
  intros f g [| k]; unfold fps_add; cbn [fps_integ]; ring.
Qed.

Lemma fps_integ_scale : forall (c : Q) (f : FPS),
  fps_eq (fps_integ (fps_scale c f)) (fps_scale c (fps_integ f)).
Proof.
  intros c f [| k]; unfold fps_scale; cbn [fps_integ]; ring.
Qed.

Lemma fps_integ_is_polynomial : forall f : FPS,
  is_polynomial f -> is_polynomial (fps_integ f).
Proof.
  intros f [N HN]. exists (S N). intros [| k] Hk; [lia |].
  cbn [fps_integ]. rewrite (HN k ltac:(lia)). ring.
Qed.

(** Formal First Fundamental Theorem: (int f)' == f. *)
Theorem fps_deriv_integ : forall f : FPS,
  fps_eq (fps_deriv (fps_integ f)) f.
Proof.
  intros f k. unfold fps_deriv. cbn [fps_integ].
  field. apply inject_S_nonzero.
Qed.

(** Formal Second Fundamental Theorem: int (f') == f - f(0). *)
Theorem fps_integ_deriv : forall f : FPS,
  fps_eq (fps_integ (fps_deriv f)) (fps_sub f (fps_const (f 0%nat))).
Proof.
  intros f [| k]; unfold fps_sub; cbn [fps_integ fps_const].
  - ring.
  - unfold fps_deriv. field. apply inject_S_nonzero.
Qed.

(** Canonical formal antiderivatives of Chapter 16: int geom = log1m, int exp = exp - 1. *)
Theorem fps_integ_geom_is_log1m :
  fps_eq (fps_integ geom_fps) log1m_fps.
Proof.
  intros [| k]; cbn [fps_integ log1m_fps]; unfold geom_fps; ring.
Qed.

Theorem fps_integ_exp_is_expm1 :
  fps_eq (fps_integ exp_fps) (fps_sub exp_fps fps_one).
Proof.
  apply fps_deriv_determines.
  - rewrite fps_deriv_integ, fps_deriv_sub, exp_fps_deriv, fps_deriv_one. ring.
  - unfold fps_sub. vm_compute; reflexivity.
Qed.

Lemma fps_integ_coeff_le : forall (a : FPS) (n : nat),
  Qabs (fps_integ a n) <= match n with O => 0 | S k => Qabs (a k) end.
Proof.
  intros a [| k]; [vm_compute; discriminate |].
  cbn [fps_integ]. rewrite Qabs_Qmult.
  assert (Hpos : 0 < inject_Z (Z.of_nat (S k)))
    by (change (0:Q) with (inject_Z 0); rewrite <- Zlt_Qlt; lia).
  assert (Hge1 : 1 <= inject_Z (Z.of_nat (S k)))
    by (change (1:Q) with (inject_Z 1); rewrite <- Zle_Qle; lia).
  rewrite (Qabs_pos (/ inject_Z (Z.of_nat (S k))))
    by (apply Qlt_le_weak; apply Qinv_lt_0_compat; exact Hpos).
  assert (Hinv1 : / inject_Z (Z.of_nat (S k)) <= 1).
  { apply (Qmult_le_l _ _ (inject_Z (Z.of_nat (S k))) Hpos).
    rewrite Qmult_inv_r by lra. lra. }
  rewrite <- (Qmult_1_l (Qabs (a k))) at 2.
  apply Qmult_le_compat_r; [exact Hinv1 | apply Qabs_nonneg].
Qed.

Lemma fps_integ_coeff_le1 : forall a : FPS,
  (forall n, Qabs (a n) <= 1) -> forall n, Qabs (fps_integ a n) <= 1.
Proof.
  intros a Ha [| k]; [vm_compute; discriminate |].
  eapply Qle_trans; [apply fps_integ_coeff_le | apply Ha].
Qed.

(** Convergence preservation inside the disk R * |x| < 1! *)
Theorem geom_bounded_integ_converges : forall (a : FPS) (B R x : Q),
  geom_bounded a B R -> R * Qabs x < 1 ->
  is_cauchy (partial_sum (eval_terms (fps_integ a) x)).
Proof.
  intros a B R x Hga Hx.
  destruct Hga as [HB [HR Ha]].
  set (q := R * Qabs x).
  assert (Hq0 : 0 <= q) by (unfold q; apply Qmult_le_0_compat; [exact HR | apply Qabs_nonneg]).
  apply (absolute_convergence (eval_terms (fps_integ a) x)
           (fun n => match n with O => 0 | S k => (B * Qabs x) * Qpow q k end)).
  - intros [| k].
    + unfold eval_terms; cbn [fps_integ Qpow]; change (Qabs (0 * 1)) with 0; lra.
    + unfold eval_terms. rewrite Qabs_Qmult, Qabs_Qpow.
      eapply Qle_trans.
      * apply Qmult_le_compat_r; [apply fps_integ_coeff_le | apply Qpow_nonneg; apply Qabs_nonneg].
      * cbn [Qpow].
        apply Qle_trans with ((B * Qpow R k) * (Qabs x * Qpow (Qabs x) k)).
        -- apply Qmult_le_compat_r; [apply Ha | apply Qmult_le_0_compat; [apply Qabs_nonneg | apply Qpow_nonneg; apply Qabs_nonneg]].
        -- unfold q. rewrite Qpow_mul_distr. apply Qle_lteq; right; ring.
  - assert (Hg : is_cauchy (partial_sum (fun k => (B * Qabs x) * Qpow q k))).
    { apply scaled_geometric_cauchy;
        [apply Qmult_le_0_compat; [exact HB | apply Qabs_nonneg] | exact Hq0 | exact Hx]. }
    intros eps Heps.
    destruct (Hg eps Heps) as [N HN].
    exists (S N). intros [| m] [| n] Hm Hn; [lia | lia | lia |].
    assert (Hsh : forall p,
      partial_sum (fun j => match j with O => 0 | S k => (B * Qabs x) * Qpow q k end) (S p)
      == partial_sum (fun k => (B * Qabs x) * Qpow q k) p).
    { induction p as [| p IHp]; cbn [partial_sum]; [ring | rewrite IHp; reflexivity]. }
    rewrite (Hsh m), (Hsh n). apply HN; lia.
Qed.

(* ================================================================== *)
(** ** 2. Level-3 Finitization Boundary: Element vs role-limit         *)
(* ================================================================== *)

(** Finite weight list functional on FPS: w = [w_0; ...; w_{N-1}] maps a |-> sum_{k<N} w_k a_k. *)
Fixpoint eval_weight_list (w : list Q) (a : FPS) (idx : nat) : Q :=
  match w with
  | nil => 0
  | c :: rest => c * a idx + eval_weight_list rest a (S idx)
  end.

Definition finitary_fps_functional (w : list Q) (a : FPS) : CauchySeq :=
  cauchy_const (eval_weight_list w a 0%nat).

(** Functional on the unit-bounded formal series carrier {a : FPS | forall n, |a_n| <= 1}. *)
Definition BoundedFPSFunctional : Type :=
  forall (a : FPS), (forall n : nat, Qabs (a n) <= 1) -> CauchySeq.

(** Level-3 Element predicate ("equal to a finite datum", here a finite list of rational weights). *)
Definition is_element_functional (Phi : BoundedFPSFunctional) : Prop :=
  exists w : list Q,
    forall (a : FPS) (Ha : forall n : nat, Qabs (a n) <= 1),
      Phi a Ha ~~ finitary_fps_functional w a.

(** Element witness 1: Evaluation at 0 (delta_0(a) = a_0). *)
Definition delta0_functional : BoundedFPSFunctional :=
  fun a _ => cauchy_const (a 0%nat).

Lemma delta0_is_element_functional : is_element_functional delta0_functional.
Proof.
  exists [1]. intros a Ha. unfold delta0_functional, finitary_fps_functional.
  apply cauchy_const_wd. cbn [eval_weight_list]. ring.
Qed.

(** Element witness 2: k-th Taylor coefficient extraction a |-> a_k. *)
Fixpoint unit_weight_at (k : nat) : list Q :=
  match k with
  | O => [1]
  | S j => 0 :: unit_weight_at j
  end.

Lemma eval_unit_weight_at : forall (k : nat) (a : FPS) (idx : nat),
  eval_weight_list (unit_weight_at k) a idx == a (idx + k)%nat.
Proof.
  induction k as [| j IH]; intros a idx; cbn [unit_weight_at eval_weight_list].
  - replace (idx + 0)%nat with idx by lia. ring.
  - rewrite IH. replace (S idx + j)%nat with (idx + S j)%nat by lia. ring.
Qed.

Definition coeff_functional (k : nat) : BoundedFPSFunctional :=
  fun a _ => cauchy_const (a k).

Theorem coeff_functional_is_element : forall k : nat,
  is_element_functional (coeff_functional k).
Proof.
  intro k. exists (unit_weight_at k). intros a Ha.
  unfold coeff_functional, finitary_fps_functional.
  apply cauchy_const_wd. symmetry. exact (eval_unit_weight_at k a 0%nat).
Qed.

(** Key annihilation lemma: a weight list w vanishes on any series whose first |w| coefficients are 0! *)
Lemma eval_weight_list_high_order : forall (w : list Q) (a : FPS) (idx : nat),
  (forall j : nat, (j < idx + length w)%nat -> a j == 0) ->
  eval_weight_list w a idx == 0.
Proof.
  induction w as [| c rest IH]; intros a idx Hz; cbn [eval_weight_list length] in *.
  - reflexivity.
  - rewrite (Hz idx ltac:(lia)), (IH a (S idx) (fun j Hj => Hz j ltac:(lia))).
    ring.
Qed.

Lemma X_pow_coeff_le1 : forall (N n : nat), Qabs (fps_pow fps_X N n) <= 1.
Proof.
  intros N n. rewrite (Qabs_wd _ _ (fps_X_pow_coeff N n)).
  destruct (Nat.eqb N n); vm_compute; discriminate.
Qed.

Lemma cauchy_const_inj : forall p q : Q,
  cauchy_const p ~~ cauchy_const q -> p == q.
Proof.
  intros p q Hpq.
  destruct (Qeq_dec p q) as [Heq | Hne]; [exact Heq |].
  exfalso.
  assert (Hpos : 0 < Qabs (p - q)) by (apply Qabs_pos_of_nonzero; lra).
  destruct (Hpq (Qabs (p - q)) Hpos) as [N HN].
  specialize (HN N (le_n N)).
  change (Qabs (p - q) < Qabs (p - q)) in HN. lra.
Qed.

Lemma Qpow_nonzero : forall (x : Q) (N : nat),
  ~ x == 0 -> ~ Qpow x N == 0.
Proof.
  intros x N Hx. induction N as [| N IH]; cbn [Qpow].
  - lra.
  - intro Hz. destruct (Qmult_integral _ _ Hz) as [H | H]; [exact (Hx H) | exact (IH H)].
Qed.

(** Role-limit functional 1: point evaluation eval_{x0}(a) = sum_{n>=0} a_n x0^n for |x0| < 1. *)
Definition eval_functional (x0 : Q) (Hx0 : Qabs x0 < 1) : BoundedFPSFunctional :=
  fun a Ha => eval a x0 (eval_terms_cauchy_signed_le1 a x0 Hx0 Ha).

Lemma eval_X_pow_at : forall (N : nat) (x0 : Q)
    (Hc : is_cauchy (partial_sum (eval_terms (fps_pow fps_X N) x0))),
  eval (fps_pow fps_X N) x0 Hc ~~ cauchy_const (Qpow x0 N).
Proof.
  intros N x0 Hc eps Heps.
  exists N. intros n Hn.
  change (Qabs (partial_sum (eval_terms (fps_pow fps_X N) x0) n - Qpow x0 N) < eps).
  assert (HE : partial_sum (eval_terms (fps_pow fps_X N) x0) n == Qpow x0 N).
  { rewrite (partial_sum_single (eval_terms (fps_pow fps_X N) x0) n N Hn).
    - unfold eval_terms. rewrite fps_X_pow_coeff, Nat.eqb_refl. ring.
    - intros i Hi Hne. unfold eval_terms. rewrite fps_X_pow_coeff.
      destruct (Nat.eqb_spec N i); [ exfalso; apply Hne; symmetry; assumption | ring ]. }
  assert (Ez : partial_sum (eval_terms (fps_pow fps_X N) x0) n - Qpow x0 N == 0)
    by (rewrite HE; ring).
  rewrite (Qabs_wd _ _ Ez). exact Heps.
Qed.

(** ★★ LEVEL-3 FINITIZATION BOUNDARY FOR POINT EVALUATION:
      For |x0| < 1, eval_{x0} is an Element functional <-> x0 == 0! *)
Theorem eval_functional_element_iff_zero : forall (x0 : Q) (Hx0 : Qabs x0 < 1),
  is_element_functional (eval_functional x0 Hx0) <-> x0 == 0.
Proof.
  intros x0 Hx0. split.
  - intros [w Hw].
    destruct (Qeq_dec x0 0) as [Hz | Hnz]; [exact Hz | exfalso].
    set (N := length w).
    pose proof (Hw (fps_pow fps_X N) (X_pow_coeff_le1 N)) as Htest.
    unfold eval_functional, finitary_fps_functional in Htest.
    assert (Hw0 : eval_weight_list w (fps_pow fps_X N) 0%nat == 0).
    { apply eval_weight_list_high_order. intros j Hj.
      rewrite fps_X_pow_coeff. destruct (Nat.eqb_spec N j); [unfold N in *; lia | reflexivity]. }
    assert (Heq : cauchy_const (Qpow x0 N) ~~ cauchy_const 0).
    { eapply cauchy_equiv_trans; [apply cauchy_equiv_sym; apply eval_X_pow_at |].
      eapply cauchy_equiv_trans; [exact Htest |].
      apply cauchy_const_wd. exact Hw0. }
    exact (Qpow_nonzero x0 N Hnz (cauchy_const_inj _ _ Heq)).
  - intro Hz0. exists [1]. intros a Ha.
    unfold eval_functional, finitary_fps_functional.
    intros eps Heps. exists 0%nat. intros n _.
    change (Qabs (partial_sum (eval_terms a x0) n - (1 * a 0%nat + 0)) < eps).
    assert (Hps : partial_sum (eval_terms a x0) n == a 0%nat).
    { rewrite (partial_sum_single (eval_terms a x0) n 0%nat ltac:(lia)).
      - unfold eval_terms; cbn [Qpow]; ring.
      - intros [| i] Hi Hne; [contradiction |].
        unfold eval_terms. rewrite (Qpow_wd x0 0 (S i) Hz0). cbn [Qpow]; ring. }
    assert (Ez : partial_sum (eval_terms a x0) n - (1 * a 0%nat + 0) == 0)
      by (rewrite Hps; ring).
    rewrite (Qabs_wd _ _ Ez). exact Heps.
Qed.

(** Role-limit functional 2: definite series integration I_{[0, x0]}(a) = eval(fps_integ a, x0). *)
Definition integ_functional (x0 : Q) (Hx0 : Qabs x0 < 1) : BoundedFPSFunctional :=
  fun a Ha => eval (fps_integ a) x0
    (eval_terms_cauchy_signed_le1 (fps_integ a) x0 Hx0 (fps_integ_coeff_le1 a Ha)).

(** ★★ LEVEL-3 FINITIZATION BOUNDARY FOR DEFINITE INTEGRATION:
      For |x0| < 1, I_{[0, x0]} is an Element functional <-> x0 == 0! *)
Theorem integ_functional_element_iff_zero : forall (x0 : Q) (Hx0 : Qabs x0 < 1),
  is_element_functional (integ_functional x0 Hx0) <-> x0 == 0.
Proof.
  intros x0 Hx0. split.
  - intros [w Hw].
    destruct (Qeq_dec x0 0) as [Hz | Hnz]; [exact Hz | exfalso].
    set (N := length w).
    pose proof (Hw (fps_pow fps_X N) (X_pow_coeff_le1 N)) as Htest.
    unfold integ_functional, finitary_fps_functional in Htest.
    assert (Hw0 : eval_weight_list w (fps_pow fps_X N) 0%nat == 0).
    { apply eval_weight_list_high_order. intros j Hj.
      rewrite fps_X_pow_coeff. destruct (Nat.eqb_spec N j); [unfold N in *; lia | reflexivity]. }
    assert (Hint_eq : fps_eq (fps_integ (fps_pow fps_X N))
                             (fps_scale (/ inject_Z (Z.of_nat (S N))) (fps_pow fps_X (S N)))).
    { intros [| k]; unfold fps_scale; cbn [fps_integ].
      - rewrite fps_X_pow_coeff; cbn [Nat.eqb]; ring.
      - rewrite !fps_X_pow_coeff.
        destruct (Nat.eqb_spec N k); destruct (Nat.eqb_spec (S N) (S k)); try lia; subst; ring. }
    assert (Hint_val : eval (fps_integ (fps_pow fps_X N)) x0
                         (eval_terms_cauchy_signed_le1 _ x0 Hx0
                            (fps_integ_coeff_le1 _ (X_pow_coeff_le1 N)))
                       ~~ cauchy_const (/ inject_Z (Z.of_nat (S N)) * Qpow x0 (S N))).
    { intros eps Heps. exists (S N). intros n Hn.
      change (Qabs (partial_sum (eval_terms (fps_integ (fps_pow fps_X N)) x0) n
                    - / inject_Z (Z.of_nat (S N)) * Qpow x0 (S N)) < eps).
      assert (HE : partial_sum (eval_terms (fps_integ (fps_pow fps_X N)) x0) n
                   == / inject_Z (Z.of_nat (S N)) * Qpow x0 (S N)).
      { rewrite (partial_sum_single _ n (S N) Hn).
        - unfold eval_terms. rewrite (Hint_eq (S N)). unfold fps_scale.
          rewrite fps_X_pow_coeff, Nat.eqb_refl; ring.
        - intros i Hi Hne. unfold eval_terms. rewrite (Hint_eq i). unfold fps_scale.
          rewrite fps_X_pow_coeff.
          destruct (Nat.eqb_spec (S N) i); [exfalso; apply Hne; symmetry; assumption | ring]. }
      assert (Ez : partial_sum (eval_terms (fps_integ (fps_pow fps_X N)) x0) n
                   - / inject_Z (Z.of_nat (S N)) * Qpow x0 (S N) == 0)
        by (rewrite HE; ring).
      rewrite (Qabs_wd _ _ Ez). exact Heps. }
    assert (Heq : cauchy_const (/ inject_Z (Z.of_nat (S N)) * Qpow x0 (S N)) ~~ cauchy_const 0).
    { eapply cauchy_equiv_trans; [apply cauchy_equiv_sym; exact Hint_val |].
      eapply cauchy_equiv_trans; [exact Htest |].
      apply cauchy_const_wd. exact Hw0. }
    pose proof (cauchy_const_inj _ _ Heq) as Hprod0.
    destruct (Qmult_integral _ _ Hprod0) as [Hinv0 | Hpow0].
    + assert (HSN : 0 < / inject_Z (Z.of_nat (S N)))
        by (apply Qinv_lt_0_compat; change (0:Q) with (inject_Z 0); rewrite <- Zlt_Qlt; lia).
      lra.
    + exact (Qpow_nonzero x0 (S N) Hnz Hpow0).
  - intro Hz0. exists []. intros a Ha.
    unfold integ_functional, finitary_fps_functional.
    intros eps Heps. exists 0%nat. intros n _.
    change (Qabs (partial_sum (eval_terms (fps_integ a) x0) n - 0) < eps).
    assert (Hps : partial_sum (eval_terms (fps_integ a) x0) n == 0).
    { rewrite (partial_sum_ext_le _ (fun _ => 0) n), partial_sum_zero; [reflexivity |].
      intros [| i] _; unfold eval_terms;
        [cbn [fps_integ Qpow]; ring | rewrite (Qpow_wd x0 0 (S i) Hz0); cbn [Qpow]; ring]. }
    assert (Ez : partial_sum (eval_terms (fps_integ a) x0) n - 0 == 0)
      by (rewrite Hps; ring).
    rewrite (Qabs_wd _ _ Ez). exact Heps.
Qed.

(* ================================================================== *)
(** ** 3. Analytic bridge: termwise power-series Riemann integration    *)
(* ================================================================== *)

(** Exact first-order Taylor remainder bound for monomials:
    0 <= (u + h)^{k+1} - u^{k+1} - (k + 1) h u^k <= (k + 1)^2 B^k h^2 on 0 <= u, h with u + h <= B (B >= 1). *)
Lemma monomial_taylor1_remainder_bound : forall (k : nat) (u h B : Q),
  1 <= B -> 0 <= u -> 0 <= h -> u + h <= B ->
  0 <= Qpow (u + h) (S k) - Qpow u (S k) - inject_Z (Z.of_nat (S k)) * h * Qpow u k /\
  Qpow (u + h) (S k) - Qpow u (S k) - inject_Z (Z.of_nat (S k)) * h * Qpow u k
  <= inject_Z (Z.of_nat (S k)) * inject_Z (Z.of_nat (S k)) * Qpow B k * (h * h).
Proof.
  induction k as [| k IH]; intros u h B HB1 Hu0 Hh0 HuhB.
  - cbn [Qpow]. change (inject_Z (Z.of_nat 1)) with 1.
    split; [lra |].
    assert (0 <= h * h) by (apply Qmult_le_0_compat; lra). lra.
  - destruct (IH u h B HB1 Hu0 Hh0 HuhB) as [IH0 IHhi].
    assert (Halg :
      Qpow (u + h) (S (S k)) - Qpow u (S (S k)) - inject_Z (Z.of_nat (S (S k))) * h * Qpow u (S k)
      == u * (Qpow (u + h) (S k) - Qpow u (S k) - inject_Z (Z.of_nat (S k)) * h * Qpow u k)
         + h * (Qpow (u + h) (S k) - Qpow u (S k))).
    { replace (Z.of_nat (S (S k))) with (Z.of_nat (S k) + 1)%Z by lia.
      rewrite inject_Z_plus. cbn [Qpow]. ring. }
    assert (Hdiff_nn : 0 <= Qpow (u + h) (S k) - Qpow u (S k)).
    { assert (Qpow u (S k) <= Qpow (u + h) (S k)) by (apply Qpow_le_mono_base; lra). lra. }
    assert (Huh_abs : Qabs (u + h) <= B) by (rewrite Qabs_pos by lra; exact HuhB).
    assert (Hu_abs : Qabs u <= B) by (rewrite Qabs_pos by lra; lra).
    pose proof (Qpow_diff_bound (u + h) u B k Huh_abs Hu_abs) as Hdb.
    assert (Eh : (u + h) - u == h) by ring.
    rewrite (Qabs_wd _ _ Eh), (Qabs_pos h Hh0), (Qabs_pos _ Hdiff_nn) in Hdb.
    split.
    + rewrite Halg.
      assert (0 <= u * (Qpow (u + h) (S k) - Qpow u (S k) - inject_Z (Z.of_nat (S k)) * h * Qpow u k))
        by (apply Qmult_le_0_compat; assumption).
      assert (0 <= h * (Qpow (u + h) (S k) - Qpow u (S k)))
        by (apply Qmult_le_0_compat; assumption).
      lra.
    + rewrite Halg.
      set (c := inject_Z (Z.of_nat (S k))) in *.
      assert (Hc0 : 0 <= c) by (unfold c, Qle, inject_Z; simpl; lia).
      assert (HB0 : 0 <= B) by lra.
      assert (HBk0 : 0 <= Qpow B k) by (apply Qpow_nonneg; lra).
      assert (Hhh0 : 0 <= h * h) by (apply Qmult_le_0_compat; lra).
      assert (T1 : u * (Qpow (u + h) (S k) - Qpow u (S k) - c * h * Qpow u k)
                   <= B * (c * c * Qpow B k * (h * h))).
      { apply Qle_trans with (u * (c * c * Qpow B k * (h * h))).
        - apply Qmult_le_l_nonneg; [exact Hu0 | exact IHhi].
        - apply Qmult_le_compat_r; [lra |].
          apply Qmult_le_0_compat; [apply Qmult_le_0_compat; [apply Qmult_le_0_compat; exact Hc0 | exact HBk0] | exact Hhh0]. }
      assert (T2 : h * (Qpow (u + h) (S k) - Qpow u (S k))
                   <= B * (c * Qpow B k * (h * h))).
      { apply Qle_trans with (h * (c * Qpow B k * h)).
        - apply Qmult_le_l_nonneg; [exact Hh0 | exact Hdb].
        - assert (E1 : h * (c * Qpow B k * h) == 1 * (c * Qpow B k * (h * h))) by ring.
          rewrite E1. apply Qmult_le_compat_r; [exact HB1 |].
          apply Qmult_le_0_compat; [apply Qmult_le_0_compat; [exact Hc0 | exact HBk0] | exact Hhh0]. }
      eapply Qle_trans; [apply Qplus_le_compat; [exact T1 | exact T2] |].
      assert (HS : inject_Z (Z.of_nat (S (S k))) == c + 1).
      { unfold c. replace (Z.of_nat (S (S k))) with (Z.of_nat (S k) + 1)%Z by lia.
        rewrite inject_Z_plus; reflexivity. }
      rewrite HS. cbn [Qpow].
      assert (Egap : (c + 1) * (c + 1) * (B * Qpow B k) * (h * h)
                     - (B * (c * c * Qpow B k * (h * h)) + B * (c * Qpow B k * (h * h)))
                     == (c + 1) * B * Qpow B k * (h * h)) by ring.
      assert (Hgap0 : 0 <= (c + 1) * B * Qpow B k * (h * h)).
      { apply Qmult_le_0_compat; [| exact Hhh0].
        apply Qmult_le_0_compat; [| exact HBk0].
        apply Qmult_le_0_compat; lra. }
      lra.
Qed.

(** Quantitative Riemann quadrature rate for x^k on [0, x] (0 < x):
    |integral_process (t^k) 0 x n - x^{k+1}/(k+1)| <= (k+1) (x+1)^k x^2 / (n+1). *)
Lemma riemann_monomial_rate_0_x : forall (k : nat) (x : Q) (n : nat),
  0 < x ->
  Qabs (integral_process (fun t => Qpow t k) 0 x n
        - / inject_Z (Z.of_nat (S k)) * Qpow x (S k))
  <= inject_Z (Z.of_nat (S k)) * Qpow (x + 1) k * (x * x)
     * / inject_Z (Z.of_nat (S n)).
Proof.
  intros k x n Hx.
  set (M := S n).
  set (h := (x - 0) / inject_Z (Z.of_nat M)).
  assert (HMpos : 0 < inject_Z (Z.of_nat M)) by apply inject_Z_Sn_pos.
  assert (HSk_pos : 0 < inject_Z (Z.of_nat (S k))) by apply inject_Z_Sn_pos.
  assert (Hh_pos : 0 < h) by (unfold h, Qdiv; apply Qmult_lt_0_compat; [lra | apply Qinv_lt_0_compat; exact HMpos]).
  assert (Hucont : ucont_on (fun t => Qpow t k) 0 x).
  { split; [lra |]. intros eps Heps.
    set (p := fps_pow fps_X k).
    exists (bf_mod (fps_stage_to_bf p k 0 x) eps).
    split; [apply bf_mod_pos; exact Heps |].
    intros u v Hu0 Hux Hv0 Hvx Huv.
    pose proof (bf_uc (fps_stage_to_bf p k 0 x) eps u v Heps Hu0 Hux Hv0 Hvx Huv) as Hst.
    cbn [bf_q fps_stage_to_bf mkLipschitzBishopFun] in Hst.
    assert (Est : forall w, stage p w k == Qpow w k).
    { intro w. unfold p, stage.
      rewrite (partial_sum_single (eval_terms (fps_pow fps_X k) w) k k (le_n k)).
      - unfold eval_terms; rewrite fps_X_pow_coeff, Nat.eqb_refl; ring.
      - intros i Hi Hne; unfold eval_terms; rewrite fps_X_pow_coeff;
          destruct (Nat.eqb_spec k i); [exfalso; apply Hne; symmetry; assumption | ring]. }
    assert (E : stage p u k - stage p v k == Qpow u k - Qpow v k)
      by (rewrite !Est; reflexivity).
    rewrite (Qabs_wd _ _ E) in Hst. exact Hst. }
  unfold integral_process, integral_step.
  pose proof (riemann_sum_grid_pt_eq (fun t => Qpow t k) 0 x M Hucont ltac:(unfold M; lia)) as Hrs.
  cbn zeta in Hrs. fold h in Hrs.
  (* Telescope F(t) := t^{k+1} / (k+1) across grid_pt 0 h i for i = 0..M *)
  set (F := fun t : Q => / inject_Z (Z.of_nat (S k)) * Qpow t (S k)).
  assert (Htele : q_sum (fun i => F (grid_pt 0 h (S i)) - F (grid_pt 0 h i)) M
                  == F x - F 0).
  { assert (Hgen : forall m : nat,
              q_sum (fun i => F (grid_pt 0 h (S i)) - F (grid_pt 0 h i)) m
              == F (grid_pt 0 h m) - F (grid_pt 0 h 0)).
    { induction m as [| m IHm]; cbn [q_sum]; [ring | rewrite IHm; ring]. }
    rewrite (Hgen M).
    assert (E0 : grid_pt 0 h 0 == 0) by (unfold grid_pt; cbn; ring).
    assert (EM : grid_pt 0 h M == x) by (unfold grid_pt, h; field; lra).
    unfold F. rewrite (Qpow_wd _ _ (S k) E0), (Qpow_wd _ _ (S k) EM). reflexivity. }
  assert (EF0 : F 0 == 0) by (unfold F; cbn [Qpow]; ring).
  assert (Hdiff : F x - riemann_sum (fun t => Qpow t k) 0 h M
                  == q_sum (fun i => F (grid_pt 0 h (S i)) - F (grid_pt 0 h i)
                                     - h * Qpow (grid_pt 0 h i) k) M).
  { rewrite Hrs.
    assert (E1 : F x == q_sum (fun i => F (grid_pt 0 h (S i)) - F (grid_pt 0 h i)) M)
      by (rewrite Htele, EF0; ring).
    rewrite E1.
    assert (E2 : h * q_sum (fun i => Qpow (grid_pt 0 h i) k) M
                 == q_sum (fun i => h * Qpow (grid_pt 0 h i) k) M).
    { generalize h M; clear; intros h0 m.
      induction m as [| m IH]; cbn [q_sum]; [ring | rewrite <- IH; ring]. }
    rewrite E2, <- q_sum_minus. reflexivity. }
  assert (Eopp : riemann_sum (fun t => Qpow t k) 0 h M - F x
                 == - (F x - riemann_sum (fun t => Qpow t k) 0 h M)) by ring.
  fold M h. fold (F x).
  rewrite (Qabs_wd _ _ Eopp), Qabs_opp, (Qabs_wd _ _ Hdiff).
  (* Bound each summand by (k+1) (x+1)^k h^2 *)
  set (cell_bd := inject_Z (Z.of_nat (S k)) * Qpow (x + 1) k * (h * h)).
  assert (Hcell : forall i : nat, (i < M)%nat ->
    0 <= F (grid_pt 0 h (S i)) - F (grid_pt 0 h i) - h * Qpow (grid_pt 0 h i) k /\
    F (grid_pt 0 h (S i)) - F (grid_pt 0 h i) - h * Qpow (grid_pt 0 h i) k <= cell_bd).
  { intros i Hi.
    set (u := grid_pt 0 h i).
    assert (Estep : grid_pt 0 h (S i) == u + h).
    { unfold u, grid_pt.
      replace (Z.of_nat (S i)) with (Z.of_nat i + 1)%Z by lia.
      rewrite inject_Z_plus; ring. }
    destruct (grid_pt_in_interval 0 x M i ltac:(lra) ltac:(unfold M; lia) ltac:(lia)) as [Hu0 _].
    destruct (grid_pt_in_interval 0 x M (S i) ltac:(lra) ltac:(unfold M; lia) ltac:(lia)) as [_ Huh_x].
    fold h in Hu0, Huh_x. fold u in Hu0.
    assert (HuhB : u + h <= x + 1) by lra.
    destruct (monomial_taylor1_remainder_bound k u h (x + 1) ltac:(lra) Hu0 ltac:(lra) HuhB)
      as [Hr0 Hrhi].
    assert (Ecell : F (grid_pt 0 h (S i)) - F u - h * Qpow u k
                    == / inject_Z (Z.of_nat (S k)) *
                       (Qpow (u + h) (S k) - Qpow u (S k) - inject_Z (Z.of_nat (S k)) * h * Qpow u k)).
    { unfold F. rewrite (Qpow_wd _ _ (S k) Estep). field; lra. }
    fold u. rewrite Ecell.
    assert (Hinv_pos : 0 < / inject_Z (Z.of_nat (S k))) by (apply Qinv_lt_0_compat; exact HSk_pos).
    split.
    - apply Qmult_le_0_compat; lra.
    - eapply Qle_trans.
      + apply Qmult_le_l_nonneg; [lra | exact Hrhi].
      + unfold cell_bd. apply Qle_lteq; right. field; lra. }
  apply Qle_trans with (inject_Z (Z.of_nat M) * cell_bd).
  - apply q_sum_abs_bound.
    + unfold cell_bd.
      apply Qmult_le_0_compat; [| apply Qmult_le_0_compat; lra].
      apply Qmult_le_0_compat; [lra | apply Qpow_nonneg; lra].
    + intros i Hi. destruct (Hcell i Hi) as [Hc1 Hc2].
      rewrite (Qabs_pos _ Hc1). exact Hc2.
  - unfold cell_bd, h. unfold M in *. apply Qle_lteq; right. field; lra.
Qed.

(** Polynomial FTC on [0, x]: the Riemann integral of stage a (- ) N equals stage (fps_integ a) x (S N)! *)
Theorem riemann_stage_fps_integ : forall (a : FPS) (N : nat) (x : Q),
  0 < x ->
  forall (Hc : is_cauchy (integral_process (fun t => stage a t N) 0 x)),
    mkCauchy (integral_process (fun t => stage a t N) 0 x) Hc
    ~~ cauchy_const (stage (fps_integ a) x (S N)).
Proof.
  intros a N x Hx Hc.
  (* Sum the monomial rate bounds for k = 0..N *)
  set (Cpoly := partial_sum (fun k => Qabs (a k) * inject_Z (Z.of_nat (S k))
                                      * Qpow (x + 1) k * (x * x)) N + 1).
  assert (HCpoly : 0 < Cpoly).
  { unfold Cpoly.
    assert (0 <= partial_sum (fun k => Qabs (a k) * inject_Z (Z.of_nat (S k))
                                       * Qpow (x + 1) k * (x * x)) N).
    { apply partial_sum_nonneg. intro k.
      apply Qmult_le_0_compat; [| apply Qmult_le_0_compat; lra].
      apply Qmult_le_0_compat; [| apply Qpow_nonneg; lra].
      apply Qmult_le_0_compat; [apply Qabs_nonneg | unfold Qle, inject_Z; simpl; lia]. }
    lra. }
  intros eps Heps.
  destruct (archimedean_pos_nat Cpoly eps Heps) as [K0 [HK0_1 HK0]].
  exists K0. intros n Hn.
  change (Qabs (integral_process (fun t => stage a t N) 0 x n
                - stage (fps_integ a) x (S N)) < eps).
  assert (Hlin : forall M : nat,
    integral_process (fun t => stage a t M) 0 x n - stage (fps_integ a) x (S M)
    == partial_sum (fun k => a k * (integral_process (fun t => Qpow t k) 0 x n
                                    - / inject_Z (Z.of_nat (S k)) * Qpow x (S k))) M).
  { induction M as [| M IH].
    - unfold stage, eval_terms. cbn [partial_sum fps_integ Qpow].
      unfold integral_process.
      assert (Hrs : riemann_sum (fun t => a 0%nat * 1) 0 (integral_step 0 x n) (S n)
                    == a 0%nat * riemann_sum (fun _ => 1) 0 (integral_step 0 x n) (S n)).
      { generalize (S n) (integral_step 0 x n). clear.
        intro n0. induction n0 as [| n0 IHn]; intro st; cbn [riemann_sum]; [ring | rewrite IHn; ring]. }
      rewrite Hrs; ring.
    - assert (Hadd : integral_process (fun t => stage a t (S M)) 0 x n
                     == integral_process (fun t => stage a t M) 0 x n
                        + a (S M) * integral_process (fun t => Qpow t (S M)) 0 x n).
      { unfold integral_process.
        generalize (S n) (integral_step 0 x n). clear.
        intro n0. induction n0 as [| n0 IHn]; intro st; cbn [riemann_sum]; [ring |].
        rewrite !stage_S, IHn. ring. }
      rewrite Hadd, (stage_S (fps_integ a) x (S M)).
      cbn [partial_sum]. cbn [fps_integ]. rewrite <- IH. ring. }
  rewrite (Qabs_wd _ _ (Hlin N)).
  eapply Qle_lt_trans; [apply partial_sum_abs_le |].
  eapply Qle_lt_trans with
    (partial_sum (fun k => (Qabs (a k) * inject_Z (Z.of_nat (S k)) * Qpow (x + 1) k * (x * x))
                           * / inject_Z (Z.of_nat (S n))) N).
  - apply partial_sum_mono_le. intros k _.
    rewrite Qabs_Qmult.
    eapply Qle_trans.
    + apply Qmult_le_l_nonneg; [apply Qabs_nonneg | exact (riemann_monomial_rate_0_x k x n Hx)].
    + apply Qle_lteq; right; ring.
  - rewrite partial_sum_scale_r.
    assert (HSn_pos : 0 < inject_Z (Z.of_nat (S n))) by apply inject_Z_Sn_pos.
    apply Qle_lt_trans with (Cpoly * / inject_Z (Z.of_nat (S n))).
    + unfold Cpoly. apply Qmult_le_compat_r; [lra | apply Qlt_le_weak; apply Qinv_lt_0_compat; exact HSn_pos].
    + apply (Qmult_lt_r _ _ (inject_Z (Z.of_nat (S n))) HSn_pos).
      assert (E : Cpoly * / inject_Z (Z.of_nat (S n)) * inject_Z (Z.of_nat (S n)) == Cpoly)
        by (field; lra).
      rewrite E.
      eapply Qlt_le_trans; [exact HK0 |].
      assert (HKn : inject_Z (Z.of_nat K0) <= inject_Z (Z.of_nat (S n)))
        by (rewrite <- Zle_Qle; lia).
      rewrite (Qmult_comm eps (inject_Z (Z.of_nat (S n)))).
      apply Qmult_le_compat_r; [exact HKn | lra].
Qed.

(* ================================================================== *)
(** ** 4. Calculus of ProcessFunctionals on BishopFun 0 1              *)
(* ================================================================== *)

Record ProcessFunctional := mkProcessFunctional {
  pf_apply : BishopFun 0 1 -> CauchySeq;
  pf_norm_bound : Q;
  pf_norm_nonneg : 0 <= pf_norm_bound;
  pf_add : forall f g : BishopFun 0 1,
    pf_apply (bf_add f g) ~~ cauchy_add (pf_apply f) (pf_apply g);
  pf_scale : forall (c : Q) (f : BishopFun 0 1),
    pf_apply (bf_scale c f) ~~ cauchy_mul (cauchy_const c) (pf_apply f);
  pf_lip : forall (f g : BishopFun 0 1) (M : Q),
    0 <= M ->
    (forall x : Q, 0 <= x -> x <= 1 -> Qabs (bf_q f x - bf_q g x) <= M) ->
    forall eps : Q, 0 < eps ->
      exists N : nat, forall n : nat, (N <= n)%nat ->
        Qabs (cs_seq (pf_apply f) n - cs_seq (pf_apply g) n) <= pf_norm_bound * M + eps
}.

(** Extensionality of every ProcessFunctional with respect to bf_eq. *)
Lemma pf_wd : forall (Phi : ProcessFunctional) (f g : BishopFun 0 1),
  bf_eq f g -> pf_apply Phi f ~~ pf_apply Phi g.
Proof.
  intros Phi f g Hfg eps Heps.
  destruct (pf_lip Phi f g 0 ltac:(lra)) with (eps := eps * (1 # 2)) as [N HN]; [| lra |].
  - intros x Hx0 Hx1.
    assert (Ez : bf_q f x - bf_q g x == 0) by (rewrite (Hfg x Hx0 Hx1); ring).
    rewrite (Qabs_wd _ _ Ez); change (Qabs 0) with 0; lra.
  - exists N. intros n Hn.
    pose proof (HN n Hn); lra.
Qed.

(** Vector-space operations on ProcessFunctional (0 Defined). *)
Lemma pf_plus_norm_nonneg : forall Phi Psi : ProcessFunctional,
  0 <= pf_norm_bound Phi + pf_norm_bound Psi.
Proof.
  intros Phi Psi. pose proof (pf_norm_nonneg Phi); pose proof (pf_norm_nonneg Psi); lra.
Qed.

Lemma pf_plus_add : forall (Phi Psi : ProcessFunctional) (f g : BishopFun 0 1),
  cauchy_add (pf_apply Phi (bf_add f g)) (pf_apply Psi (bf_add f g))
  ~~ cauchy_add (cauchy_add (pf_apply Phi f) (pf_apply Psi f))
                (cauchy_add (pf_apply Phi g) (pf_apply Psi g)).
Proof.
  intros Phi Psi f g.
  eapply cauchy_equiv_trans.
  - apply cauchy_add_compat; [apply pf_add | apply pf_add].
  - apply cs_eq_equiv. intro n; cbn; ring.
Qed.

Lemma pf_plus_scale : forall (Phi Psi : ProcessFunctional) (c : Q) (f : BishopFun 0 1),
  cauchy_add (pf_apply Phi (bf_scale c f)) (pf_apply Psi (bf_scale c f))
  ~~ cauchy_mul (cauchy_const c) (cauchy_add (pf_apply Phi f) (pf_apply Psi f)).
Proof.
  intros Phi Psi c f.
  eapply cauchy_equiv_trans.
  - apply cauchy_add_compat; [apply pf_scale | apply pf_scale].
  - apply cs_eq_equiv. intro n; cbn; ring.
Qed.

Lemma pf_plus_lip : forall (Phi Psi : ProcessFunctional) (f g : BishopFun 0 1) (M : Q),
  0 <= M ->
  (forall x : Q, 0 <= x -> x <= 1 -> Qabs (bf_q f x - bf_q g x) <= M) ->
  forall eps : Q, 0 < eps ->
    exists N : nat, forall n : nat, (N <= n)%nat ->
      Qabs (cs_seq (cauchy_add (pf_apply Phi f) (pf_apply Psi f)) n
            - cs_seq (cauchy_add (pf_apply Phi g) (pf_apply Psi g)) n)
      <= (pf_norm_bound Phi + pf_norm_bound Psi) * M + eps.
Proof.
  intros Phi Psi f g M HM Hbd eps Heps.
  destruct (pf_lip Phi f g M HM Hbd (eps * (1 # 2)) ltac:(lra)) as [N1 HN1].
  destruct (pf_lip Psi f g M HM Hbd (eps * (1 # 2)) ltac:(lra)) as [N2 HN2].
  exists (Nat.max N1 N2). intros n Hn.
  pose proof (HN1 n ltac:(lia)) as H1.
  pose proof (HN2 n ltac:(lia)) as H2.
  change (Qabs ((cs_seq (pf_apply Phi f) n + cs_seq (pf_apply Psi f) n)
                - (cs_seq (pf_apply Phi g) n + cs_seq (pf_apply Psi g) n))
          <= (pf_norm_bound Phi + pf_norm_bound Psi) * M + eps).
  assert (E : (cs_seq (pf_apply Phi f) n + cs_seq (pf_apply Psi f) n)
              - (cs_seq (pf_apply Phi g) n + cs_seq (pf_apply Psi g) n)
              == (cs_seq (pf_apply Phi f) n - cs_seq (pf_apply Phi g) n)
                 + (cs_seq (pf_apply Psi f) n - cs_seq (pf_apply Psi g) n)) by ring.
  rewrite (Qabs_wd _ _ E).
  eapply Qle_trans; [apply Qabs_triangle | lra].
Qed.

Definition pf_plus (Phi Psi : ProcessFunctional) : ProcessFunctional :=
  mkProcessFunctional
    (fun f => cauchy_add (pf_apply Phi f) (pf_apply Psi f))
    (pf_norm_bound Phi + pf_norm_bound Psi)
    (pf_plus_norm_nonneg Phi Psi)
    (pf_plus_add Phi Psi)
    (pf_plus_scale Phi Psi)
    (pf_plus_lip Phi Psi).

(** ★★ MASTER FUNCTIONAL APPROXIMATION THEOREM (0 axioms):
      Every ProcessFunctional Phi converges on the Element-polynomials B_n(f) to Phi(f)! *)
Theorem pf_bernstein_convergence_0ax :
  forall (Phi : ProcessFunctional) (f : BishopFun 0 1) (eps : Q),
    0 < eps ->
    exists N : nat, (1 <= N)%nat /\
      forall n : nat, (N <= n)%nat ->
        cauchy_close
          (pf_apply Phi (fps_stage_to_bf (bernstein_fps (bf_q f) n) n 0 1))
          (pf_apply Phi f)
          eps.
Proof.
  intros Phi f eps Heps.
  pose proof (pf_norm_nonneg Phi) as HC0.
  set (eta := eps * / (3 * (pf_norm_bound Phi + 1))).
  assert (Heta : 0 < eta)
    by (unfold eta; apply Qmult_lt_0_compat; [exact Heps | apply Qinv_lt_0_compat; lra]).
  destruct (bernstein_weierstrass_uniform_0ax f eta Heta) as [N0 [HN0_1 HN0]].
  exists N0. split; [exact HN0_1 |].
  intros n Hn.
  set (Bn := fps_stage_to_bf (bernstein_fps (bf_q f) n) n 0 1).
  assert (Hsup : forall x : Q, 0 <= x -> x <= 1 -> Qabs (bf_q Bn x - bf_q f x) <= eta).
  { intros x Hx0 Hx1.
    apply Qlt_le_weak.
    exact (proj2 (proj2 (HN0 n Hn) x Hx0 Hx1)). }
  destruct (pf_lip Phi Bn f eta ltac:(lra) Hsup (eps * (1 # 3)) ltac:(lra)) as [K HK].
  exists K. intros m Hm.
  eapply Qle_lt_trans; [exact (HK m Hm) |].
  assert (Hbound : pf_norm_bound Phi * eta <= eps * (1 # 3)).
  { apply Qle_trans with ((pf_norm_bound Phi + 1) * eta).
    - apply Qmult_le_compat_r; lra.
    - unfold eta. apply Qle_lteq; right. field; lra. }
  lra.
Qed.

(** Instance 1: Point evaluation functional delta_{x0} : ProcessFunctional for x0 in [0, 1]. *)
Lemma pf_eval_at_add : forall (x0 : Q) (f g : BishopFun 0 1),
  cauchy_const (bf_q (bf_add f g) x0)
  ~~ cauchy_add (cauchy_const (bf_q f x0)) (cauchy_const (bf_q g x0)).
Proof. intros; apply cs_eq_equiv; intro; reflexivity. Qed.

Lemma pf_eval_at_scale : forall (x0 c : Q) (f : BishopFun 0 1),
  cauchy_const (bf_q (bf_scale c f) x0)
  ~~ cauchy_mul (cauchy_const c) (cauchy_const (bf_q f x0)).
Proof. intros; apply cs_eq_equiv; intro; reflexivity. Qed.

Lemma pf_eval_at_lip : forall (x0 : Q),
  0 <= x0 -> x0 <= 1 ->
  forall (f g : BishopFun 0 1) (M : Q),
    0 <= M ->
    (forall x : Q, 0 <= x -> x <= 1 -> Qabs (bf_q f x - bf_q g x) <= M) ->
    forall eps : Q, 0 < eps ->
      exists N : nat, forall n : nat, (N <= n)%nat ->
        Qabs (cs_seq (cauchy_const (bf_q f x0)) n - cs_seq (cauchy_const (bf_q g x0)) n)
        <= 1 * M + eps.
Proof.
  intros x0 Hx00 Hx01 f g M HM Hbd eps Heps.
  exists 0%nat. intros n _.
  change (Qabs (bf_q f x0 - bf_q g x0) <= 1 * M + eps).
  pose proof (Hbd x0 Hx00 Hx01). lra.
Qed.

Definition pf_eval_at (x0 : Q) (Hx00 : 0 <= x0) (Hx01 : x0 <= 1) : ProcessFunctional :=
  mkProcessFunctional
    (fun f => cauchy_const (bf_q f x0))
    1
    ltac:(lra)
    (pf_eval_at_add x0)
    (pf_eval_at_scale x0)
    (pf_eval_at_lip x0 Hx00 Hx01).

(** Instance 2: Constructive Riemann Integral Functional I_{[0,1]} on ALL of BishopFun 0 1! *)
Lemma bf_ucont_on : forall {a b : Q} (f : BishopFun a b),
  a <= b -> ucont_on (bf_q f) a b.
Proof.
  intros a b f Hab. split; [exact Hab |].
  intros eps Heps. exists (bf_mod f eps).
  split; [apply bf_mod_pos; exact Heps | intros x y; apply (bf_uc f eps x y Heps)].
Qed.

Definition bf_riemann_01 (f : BishopFun 0 1) : CauchySeq :=
  mkCauchy (integral_process (bf_q f) 0 1)
           (ucont_riemann_integrable (bf_q f) 0 1 ltac:(lra) (bf_ucont_on f ltac:(lra))).

Lemma bf_riemann_01_add : forall f g : BishopFun 0 1,
  bf_riemann_01 (bf_add f g) ~~ cauchy_add (bf_riemann_01 f) (bf_riemann_01 g).
Proof.
  intros f g. apply cs_eq_equiv. intro n.
  change (riemann_sum (fun x => bf_q f x + bf_q g x) 0 (integral_step 0 1 n) (S n)
          == riemann_sum (bf_q f) 0 (integral_step 0 1 n) (S n)
             + riemann_sum (bf_q g) 0 (integral_step 0 1 n) (S n)).
  apply riemann_sum_add.
Qed.

Lemma bf_riemann_01_scale : forall (c : Q) (f : BishopFun 0 1),
  bf_riemann_01 (bf_scale c f) ~~ cauchy_mul (cauchy_const c) (bf_riemann_01 f).
Proof.
  intros c f. apply cs_eq_equiv. intro n.
  change (riemann_sum (fun x => c * bf_q f x) 0 (integral_step 0 1 n) (S n)
          == c * riemann_sum (bf_q f) 0 (integral_step 0 1 n) (S n)).
  generalize (S n) (integral_step 0 1 n). clear.
  intro n0. induction n0 as [| n0 IH]; intro st; cbn [riemann_sum]; [ring | rewrite IH; ring].
Qed.

Lemma bf_riemann_01_lip : forall (f g : BishopFun 0 1) (M : Q),
  0 <= M ->
  (forall x : Q, 0 <= x -> x <= 1 -> Qabs (bf_q f x - bf_q g x) <= M) ->
  forall eps : Q, 0 < eps ->
    exists N : nat, forall n : nat, (N <= n)%nat ->
      Qabs (cs_seq (bf_riemann_01 f) n - cs_seq (bf_riemann_01 g) n) <= 1 * M + eps.
Proof.
  intros f g M HM Hbd eps Heps.
  exists 0%nat. intros n _.
  change (Qabs (integral_process (bf_q f) 0 1 n - integral_process (bf_q g) 0 1 n)
          <= 1 * M + eps).
  unfold integral_process, integral_step.
  set (step := (1 - 0) / inject_Z (Z.of_nat (S n))).
  pose proof (riemann_sum_grid_pt_eq (bf_q f) 0 1 (S n) (bf_ucont_on f ltac:(lra)) ltac:(lia)) as Hf.
  pose proof (riemann_sum_grid_pt_eq (bf_q g) 0 1 (S n) (bf_ucont_on g ltac:(lra)) ltac:(lia)) as Hg.
  cbn zeta in Hf, Hg; fold step in Hf, Hg.
  assert (Ed : riemann_sum (bf_q f) 0 step (S n) - riemann_sum (bf_q g) 0 step (S n)
               == step * q_sum (fun i => bf_q f (grid_pt 0 step i) - bf_q g (grid_pt 0 step i)) (S n))
    by (rewrite Hf, Hg, q_sum_minus; ring).
  rewrite (Qabs_wd _ _ Ed), Qabs_Qmult.
  assert (HSn : 0 < inject_Z (Z.of_nat (S n))) by apply inject_Z_Sn_pos.
  assert (Hst0 : 0 < step)
    by (unfold step, Qdiv; apply Qmult_lt_0_compat; [lra | apply Qinv_lt_0_compat; exact HSn]).
  rewrite (Qabs_pos step) by lra.
  assert (Hq : Qabs (q_sum (fun i => bf_q f (grid_pt 0 step i) - bf_q g (grid_pt 0 step i)) (S n))
               <= inject_Z (Z.of_nat (S n)) * M).
  { apply q_sum_abs_bound; [exact HM |].
    intros i Hi.
    destruct (grid_pt_in_interval 0 1 (S n) i ltac:(lra) ltac:(lia) ltac:(lia)) as [H0 H1].
    fold step in H0, H1. apply Hbd; assumption. }
  assert (Hmul : step * Qabs (q_sum (fun i => bf_q f (grid_pt 0 step i) - bf_q g (grid_pt 0 step i)) (S n))
                 <= step * (inject_Z (Z.of_nat (S n)) * M))
    by (apply Qmult_le_l_nonneg; [lra | exact Hq]).
  assert (Est : step * (inject_Z (Z.of_nat (S n)) * M) == 1 * M)
    by (unfold step; field; lra).
  lra.
Qed.

Definition pf_riemann_01 : ProcessFunctional :=
  mkProcessFunctional
    bf_riemann_01
    1
    ltac:(lra)
    bf_riemann_01_add
    bf_riemann_01_scale
    bf_riemann_01_lip.

(** ★★ BERNSTEIN QUADRATURE CONVERGENCE ON [0, 1] (0 axioms):
      For EVERY BishopFun f on [0, 1], the integrals of the Element-polynomials B_n(f)
      converge to the Riemann integral I_{[0,1]}(f), and each integral I_{[0,1]}(B_n(f))
      equals the exact formal antiderivative stage(fps_integ(bernstein_fps f n), 1, S n)! *)
Theorem riemann_bernstein_quadrature_convergence_0ax :
  forall (f : BishopFun 0 1) (eps : Q),
    0 < eps ->
    exists N : nat, (1 <= N)%nat /\
      forall n : nat, (N <= n)%nat ->
        bf_riemann_01 (fps_stage_to_bf (bernstein_fps (bf_q f) n) n 0 1)
        ~~ cauchy_const (stage (fps_integ (bernstein_fps (bf_q f) n)) 1 (S n)) /\
        cauchy_close
          (cauchy_const (stage (fps_integ (bernstein_fps (bf_q f) n)) 1 (S n)))
          (bf_riemann_01 f)
          eps.
Proof.
  intros f eps Heps.
  destruct (pf_bernstein_convergence_0ax pf_riemann_01 f (eps * (1 # 2)) ltac:(lra))
    as [N [HN1 HN]].
  exists N. split; [exact HN1 |].
  intros n Hn.
  assert (Hftc : bf_riemann_01 (fps_stage_to_bf (bernstein_fps (bf_q f) n) n 0 1)
                 ~~ cauchy_const (stage (fps_integ (bernstein_fps (bf_q f) n)) 1 (S n))).
  { apply (riemann_stage_fps_integ (bernstein_fps (bf_q f) n) n 1 ltac:(lra)). }
  split; [exact Hftc |].
  destruct (HN n Hn) as [K1 HK1].
  destruct (Hftc (eps * (1 # 2)) ltac:(lra)) as [K2 HK2].
  exists (Nat.max K1 K2). intros m Hm.
  pose proof (HK1 m ltac:(lia)) as H1.
  pose proof (HK2 m ltac:(lia)) as H2.
  cbn [pf_apply pf_riemann_01] in H1.
  set (u := cs_seq (bf_riemann_01 (fps_stage_to_bf (bernstein_fps (bf_q f) n) n 0 1)) m) in *.
  set (c := cs_seq (cauchy_const (stage (fps_integ (bernstein_fps (bf_q f) n)) 1 (S n))) m) in *.
  set (v := cs_seq (bf_riemann_01 f) m) in *.
  assert (Ed : c - v == - (u - c) + (u - v)) by ring.
  rewrite (Qabs_wd _ _ Ed).
  eapply Qle_lt_trans; [apply Qabs_triangle |].
  rewrite Qabs_opp; lra.
Qed.

(** ★★ TERMWISE INTEGRATION OF A CONVERGENT POWER SERIES ON [0, x] (0 axioms), for a series whose
      sum on [0, x] is rational-valued at rational points (so exp is outside; geom_fps is inside):
      If a : FPS has geom_bounded a B R with 0 < x and R * x < 1, and f : BishopFun 0 x
      represents eval a on [0, x], then integral_process (bf_q f) 0 x ~~ eval (fps_integ a) x! *)
Theorem termwise_integration_power_series_0ax :
  forall (a : FPS) (B R x : Q) (f : BishopFun 0 x)
         (Hint : is_cauchy (partial_sum (eval_terms (fps_integ a) x)))
         (Hriem : is_cauchy (integral_process (bf_q f) 0 x)),
    geom_bounded a B R -> 0 < x -> R * x < 1 ->
    (forall (t : Q) (Ht : is_cauchy (partial_sum (eval_terms a t))),
       0 <= t -> t <= x -> eval a t Ht ~~ cauchy_const (bf_q f t)) ->
    mkCauchy (integral_process (bf_q f) 0 x) Hriem ~~ eval (fps_integ a) x Hint.
Proof.
  intros a B R x f Hint Hriem Hga Hx HRx Hrep eps Heps.
  assert (HB0 : 0 <= B) by apply Hga.
  assert (HR0 : 0 <= R) by apply Hga.
  set (q := R * x).
  assert (Hq0 : 0 <= q) by (unfold q; apply Qmult_le_0_compat; lra).
  assert (H1mq : 0 < 1 - q) by (unfold q; lra).
  (* Pick truncation degree N so small that BOTH the uniform series tail on [0,x] * x < eps/3
     AND the integrated series tail at x < eps/3! *)
  assert (Heps3 : 0 < eps * (1 # 3)) by lra.
  assert (Hsc : is_cauchy (partial_sum (fun n => B * Qpow q n)))
    by (apply scaled_geometric_cauchy; [exact HB0 | exact Hq0 | exact HRx]).
  set (eta := eps * (1 # 3) * / (x + 1)).
  assert (Heta : 0 < eta)
    by (unfold eta; apply Qmult_lt_0_compat; [exact Heps3 | apply Qinv_lt_0_compat; lra]).
  destruct (Hsc (eta * (1 # 2)) ltac:(lra)) as [N1 HN1].
  destruct (Hint (eps * (1 # 3)) Heps3) as [N2 HN2].
  set (N := Nat.max N1 N2).
  (* Uniform bound |bf_q f t - stage a t N| <= eta on [0, x] *)
  assert (Htail_t : forall t : Q, 0 <= t -> t <= x -> Qabs (bf_q f t - stage a t N) <= eta).
  { intros t Ht0 Htx.
    assert (HRt : R * Qabs t < 1).
    { rewrite (Qabs_pos t Ht0).
      assert (R * t <= R * x) by (apply Qmult_le_l_nonneg; [exact HR0 | exact Htx]). lra. }
    pose (Ht := geom_bounded_converges a B R t Hga HRt).
    destruct (Hrep t Ht Ht0 Htx (eta * (1 # 2)) ltac:(lra)) as [M0 HM0].
    set (M := Nat.max (S N) M0).
    pose proof (HM0 M ltac:(lia)) as H1.
    change (Qabs (stage a t M - bf_q f t) < eta * (1 # 2)) in H1.
    (* |stage a t M - stage a t N| <= partial_sum (B * q^k) M - partial_sum (B * q^k) N < eta / 2 *)
    assert (Hst_diff : Qabs (stage a t M - stage a t N)
                       <= partial_sum (fun k => B * Qpow q k) M
                          - partial_sum (fun k => B * Qpow q k) N).
    { assert (Hrec : forall d : nat,
                Qabs (stage a t (N + d) - stage a t N)
                <= partial_sum (fun k => B * Qpow q k) (N + d)
                   - partial_sum (fun k => B * Qpow q k) N).
      { induction d as [| d IHd].
        - replace (N + 0)%nat with N by lia.
          assert (Ez : stage a t N - stage a t N == 0) by ring.
          rewrite (Qabs_wd _ _ Ez); change (Qabs 0) with 0; lra.
        - replace (N + S d)%nat with (S (N + d)) by lia.
          rewrite (stage_S a t (N + d)).
          change (partial_sum (fun k => B * Qpow q k) (S (N + d)))
            with (partial_sum (fun k => B * Qpow q k) (N + d) + B * Qpow q (S (N + d))).
          assert (Ed : stage a t (N + d) + a (S (N + d)) * Qpow t (S (N + d)) - stage a t N
                       == (stage a t (N + d) - stage a t N) + a (S (N + d)) * Qpow t (S (N + d))) by ring.
          rewrite (Qabs_wd _ _ Ed).
          eapply Qle_trans; [apply Qabs_triangle |].
          assert (Htm : Qabs (a (S (N + d)) * Qpow t (S (N + d))) <= B * Qpow q (S (N + d))).
          { eapply Qle_trans; [apply (term_bound a B R t (S (N + d)) Hga) |].
            apply Qmult_le_l_nonneg; [exact HB0 |].
            apply Qpow_le_mono_base; [apply ratio_nonneg; exact HR0 |].
            rewrite (Qabs_pos t Ht0). unfold q.
            apply Qmult_le_l_nonneg; [exact HR0 | exact Htx]. }
          lra. }
      replace M with (N + (M - N))%nat by lia.
      apply Hrec. }
    pose proof (HN1 M N ltac:(unfold M, N; lia) ltac:(unfold N; lia)) as H2.
    apply Qabs_Qlt_condition in H2.
    assert (Ed : bf_q f t - stage a t N == - (stage a t M - bf_q f t) + (stage a t M - stage a t N))
      by ring.
    rewrite (Qabs_wd _ _ Ed).
    eapply Qle_trans; [apply Qabs_triangle |].
    rewrite Qabs_opp; lra. }
  (* Compare Riemann sum of f with Riemann sum of stage a (- ) N on [0, x] *)
  set (pbf := fps_stage_to_bf a N 0 x).
  assert (HCp : is_cauchy (integral_process (fun t => stage a t N) 0 x))
    by (exact (ucont_riemann_integrable (bf_q pbf) 0 x Hx (bf_ucont_on pbf ltac:(lra)))).
  destruct (riemann_stage_fps_integ a N x Hx HCp (eps * (1 # 3)) Heps3) as [K1 HK1].
  exists (Nat.max (S N) K1). intros n Hn.
  change (Qabs (integral_process (bf_q f) 0 x n - stage (fps_integ a) x n) < eps).
  (* Term 1: |RS(f, n) - RS(S_N, n)| <= x * eta < eps / 3 *)
  assert (HT1 : Qabs (integral_process (bf_q f) 0 x n
                      - integral_process (fun t => stage a t N) 0 x n) < eps * (1 # 3)).
  { unfold integral_process, integral_step.
    set (step := (x - 0) / inject_Z (Z.of_nat (S n))).
    pose proof (riemann_sum_grid_pt_eq (bf_q f) 0 x (S n) (bf_ucont_on f ltac:(lra)) ltac:(lia)) as Hf.
    pose proof (riemann_sum_grid_pt_eq (bf_q pbf) 0 x (S n) (bf_ucont_on pbf ltac:(lra)) ltac:(lia)) as Hp.
    cbn zeta in Hf, Hp; fold step in Hf, Hp.
    cbn [bf_q pbf fps_stage_to_bf mkLipschitzBishopFun] in Hp.
    assert (Ed : riemann_sum (bf_q f) 0 step (S n) - riemann_sum (fun t => stage a t N) 0 step (S n)
                 == step * q_sum (fun i => bf_q f (grid_pt 0 step i) - stage a (grid_pt 0 step i) N) (S n))
      by (rewrite Hf, Hp, q_sum_minus; ring).
    rewrite (Qabs_wd _ _ Ed), Qabs_Qmult.
    assert (HSn : 0 < inject_Z (Z.of_nat (S n))) by apply inject_Z_Sn_pos.
    assert (Hst0 : 0 < step)
      by (unfold step, Qdiv; apply Qmult_lt_0_compat; [lra | apply Qinv_lt_0_compat; exact HSn]).
    rewrite (Qabs_pos step) by lra.
    assert (Hq : Qabs (q_sum (fun i => bf_q f (grid_pt 0 step i) - stage a (grid_pt 0 step i) N) (S n))
                 <= inject_Z (Z.of_nat (S n)) * eta).
    { apply q_sum_abs_bound; [lra |].
      intros i Hi.
      destruct (grid_pt_in_interval 0 x (S n) i ltac:(lra) ltac:(lia) ltac:(lia)) as [H0 H1].
      fold step in H0, H1. apply Htail_t; assumption. }
    eapply Qle_lt_trans.
    - apply Qmult_le_l_nonneg; [lra | exact Hq].
    - assert (Est : step * (inject_Z (Z.of_nat (S n)) * eta) == x * eta)
        by (unfold step; field; lra).
      rewrite Est.
      apply Qlt_le_trans with ((x + 1) * eta).
      + apply Qmult_lt_compat_r; [exact Heta | lra].
      + unfold eta; apply Qle_lteq; right; field; lra. }
  (* Term 2: |RS(S_N, n) - stage (fps_integ a) x (S N)| < eps / 3 *)
  pose proof (HK1 n ltac:(lia)) as HT2.
  change (Qabs (integral_process (fun t => stage a t N) 0 x n
                - stage (fps_integ a) x (S N)) < eps * (1 # 3)) in HT2.
  (* Term 3: |stage (fps_integ a) x (S N) - stage (fps_integ a) x n| < eps / 3 *)
  pose proof (HN2 (S N) n ltac:(unfold N; lia) ltac:(unfold N in Hn; lia)) as HT3.
  change (Qabs (stage (fps_integ a) x (S N) - stage (fps_integ a) x n) < eps * (1 # 3)) in HT3.
  assert (Edec : integral_process (bf_q f) 0 x n - stage (fps_integ a) x n
                 == (integral_process (bf_q f) 0 x n - integral_process (fun t => stage a t N) 0 x n)
                    + ((integral_process (fun t => stage a t N) 0 x n - stage (fps_integ a) x (S N))
                       + (stage (fps_integ a) x (S N) - stage (fps_integ a) x n))) by ring.
  rewrite (Qabs_wd _ _ Edec).
  eapply Qle_lt_trans; [apply Qabs_triangle |].
  pose proof (Qabs_triangle
    (integral_process (fun t => stage a t N) 0 x n - stage (fps_integ a) x (S N))
    (stage (fps_integ a) x (S N) - stage (fps_integ a) x n)).
  lra.
Qed.

Print Assumptions fps_deriv_integ.
Print Assumptions fps_integ_deriv.
Print Assumptions fps_integ_geom_is_log1m.
Print Assumptions fps_integ_exp_is_expm1.
Print Assumptions geom_bounded_integ_converges.
Print Assumptions coeff_functional_is_element.
Print Assumptions eval_functional_element_iff_zero.
Print Assumptions integ_functional_element_iff_zero.
Print Assumptions riemann_stage_fps_integ.
Print Assumptions pf_bernstein_convergence_0ax.
Print Assumptions riemann_bernstein_quadrature_convergence_0ax.
Print Assumptions termwise_integration_power_series_0ax.
