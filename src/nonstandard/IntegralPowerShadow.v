(** * IntegralPowerShadow.v — the integral of every polynomial as the shadow of a sum of thin slices

    Elements: the polynomial (coefficients from the constant term up); the sum of n+1 slices over [a, b]
    Roles:    the integral = the shadow of the process of these sums; a polynomial whose derivative is the
              given one
    Rules:    the sum of slices differs from F(b) - F(a) by an infinitely small germ, and F is found
              coefficient by coefficient: a_k goes to a_k/(k+1)
    P4:       for a polynomial the shadow is a rational number, that is, a finitely given one.  For every
              uniformly continuous function the sums draw together, so the integral is a number of Part IV
              (process/ProcessRiemannComplete.v); whether it has a rational value is a separate question.

    STATUS: 18 Qed, 0 Admitted, 0 axioms
    Author: Horsocrates | Date: December 2026
*)

From Stdlib Require Import QArith Qabs Qminmax Lqa ZArith Lia Arith List.
Import ListNotations.
From ToS Require Import CauchyReal RealField EVT_idx SeriesConvergence Differentiation MeanValueTheorem RiemannIntegration.
From ToS Require Import process.ProcessCore process.ProcessIntegral process.ProcessRiemannComplete.
From ToS Require Import nonstandard.DerivativeEveryInfinitesimal.
From ToS Require nonstandard.StandardPart.
Open Scope Q_scope.

Definition over (k : nat) : Q := / inject_Z (Z.of_nat (S k)).

Lemma over_inv : forall k, inject_Z (Z.of_nat (S k)) * over k == 1.
Proof.
  intro k. unfold over. apply Qmult_inv_r. intro E. unfold Qeq in E. cbn in E. lia.
Qed.

Lemma next_int : forall k, inject_Z (Z.of_nat (S (S k))) == inject_Z (Z.of_nat (S k)) + 1.
Proof. intro k. rewrite (Nat2Z.inj_succ (S k)), <- Z.add_1_r, inject_Z_plus. reflexivity. Qed.

(** The coefficients of the integral: a_i, the coefficient of x^(k+i), is divided by k+i+1. *)
Fixpoint shifted (k : nat) (p : list Q) : list Q :=
  match p with [] => [] | a :: p => a * over k :: shifted (S k) p end.

Definition prim (p : list Q) : list Q := 0 :: shifted 0 p.

Lemma shifted_law : forall p k x,
  inject_Z (Z.of_nat (S k)) * poly (shifted k p) x + x * poly (dpoly (shifted k p)) x == poly p x.
Proof.
  induction p as [ | a p IH ]; intros k x; cbn [shifted poly dpoly]; [ ring | ].
  rewrite poly_padd. cbn [poly]. specialize (IH (S k) x). rewrite next_int in IH. rewrite <- IH.
  setoid_replace a with (a * (inject_Z (Z.of_nat (S k)) * over k)) at 2 by (rewrite over_inv; ring). ring.
Qed.

(** The derivative of the found polynomial is the given one. *)
Theorem derivative_of_prim : forall p x, poly (dpoly (prim p)) x == poly p x.
Proof.
  intros p x. unfold prim. cbn [dpoly]. rewrite poly_padd. cbn [poly]. rewrite <- (shifted_law p 0 x).
  change (inject_Z (Z.of_nat 1)) with 1. ring.
Qed.

(* ================================================================== *)
(** ** 1. Polynomials are differentiable uniformly on a segment         *)
(* ================================================================== *)

Lemma between_abs : forall a b x, a <= x -> x <= b -> Qabs x <= Qabs a + Qabs b.
Proof.
  intros a b x A B. apply Qabs_Qle_condition. pose proof (Qle_Qabs b). pose proof (Qle_Qabs (- a)).
  rewrite Qabs_opp in *. pose proof (Qabs_nonneg a). pose proof (Qabs_nonneg b). split; lra.
Qed.

Lemma Qabs_mult_le : forall a b A B, Qabs a <= A -> Qabs b <= B -> Qabs (a * b) <= A * B.
Proof.
  intros a b A B HA HB. rewrite Qabs_Qmult. pose proof (Qabs_nonneg a). pose proof (Qabs_nonneg b).
  apply Qle_trans with (A * Qabs b); [ apply Qmult_le_compat_r; assumption | ].
  rewrite (Qmult_comm A (Qabs b)), (Qmult_comm A B). apply Qmult_le_compat_r; [ assumption | lra ].
Qed.

(** On a bounded set a polynomial is bounded. *)
Lemma poly_bounded : forall p M, 0 <= M -> exists K, 0 <= K /\ forall x, Qabs x <= M -> Qabs (poly p x) <= K.
Proof.
  intros p M HM. induction p as [ | a p [K [HK IH]] ].
  - exists 0. split; [ lra | intros x _; cbn [poly]; rewrite Qabs_pos; lra ].
  - exists (Qabs a + M * K). split.
    + pose proof (Qabs_nonneg a). assert (0 <= M * K) by (apply Qmult_le_0_compat; assumption). lra.
    + intros x Hx. cbn [poly]. eapply Qle_trans; [ apply Qabs_triangle | ].
      pose proof (Qabs_mult_le _ _ _ _ Hx (IH x Hx)). lra.
Qed.

(** The increment of a polynomial: f(x+h) = f(x) + f'(x) h with an error of order h^2 on a bounded set. *)
Lemma poly_increment : forall p M, 0 <= M -> exists C, 0 <= C /\ forall x h, Qabs x <= M -> Qabs h <= 1 ->
  Qabs (poly p (x + h) - poly p x - poly (dpoly p) x * h) <= C * (Qabs h * Qabs h).
Proof.
  intros p M HM. induction p as [ | a p [C [HC IH]] ].
  - exists 0. split; [ lra | ]. intros x h _ _. cbn [poly dpoly].
    rewrite (Qabs_wd _ 0) by ring. rewrite Qabs_pos; lra.
  - destruct (poly_bounded (dpoly p) M HM) as [D [HD B]].
    exists (M * C + (C + D)). split.
    + assert (0 <= M * C) by (apply Qmult_le_0_compat; assumption). lra.
    + intros x h Hx Hh. specialize (IH x h Hx Hh). cbn [poly dpoly].
      set (r := poly p (x + h) - poly p x - poly (dpoly p) x * h) in *.
      assert (E : a + (x + h) * poly p (x + h) - (a + x * poly p x) - poly (padd p (0 :: dpoly p)) x * h
                  == x * r + h * (r + poly (dpoly p) x * h)).
      { rewrite poly_padd. cbn [poly]. unfold r. ring. }
      rewrite (Qabs_wd _ _ E). pose proof (Qabs_nonneg h) as Ph. pose proof (Qabs_nonneg r) as Pr.
      eapply Qle_trans; [ apply Qabs_triangle | ].
      pose proof (Qabs_mult_le _ _ _ _ Hx IH) as A1.
      assert (A2 : Qabs (r + poly (dpoly p) x * h) <= C * Qabs h + D * Qabs h).
      { eapply Qle_trans; [ apply Qabs_triangle | ].
        pose proof (Qabs_mult_le _ _ _ _ (B x Hx) (Qle_refl (Qabs h))) as A3.
        assert (A4 : C * (Qabs h * Qabs h) <= C * Qabs h).
        { rewrite (Qmult_comm C (Qabs h * Qabs h)), (Qmult_comm C (Qabs h)). apply Qmult_le_compat_r; [ | exact HC ].
          apply Qle_trans with (1 * Qabs h); [ apply Qmult_le_compat_r; assumption | lra ]. }
        lra. }
      pose proof (Qabs_mult_le _ _ _ _ (Qle_refl (Qabs h)) A2) as A5.
      assert (E2 : Qabs h * (C * Qabs h + D * Qabs h) == (C + D) * (Qabs h * Qabs h)) by ring. rewrite E2 in A5.
      assert (E3 : (M * C + (C + D)) * (Qabs h * Qabs h) == M * (C * (Qabs h * Qabs h)) + (C + D) * (Qabs h * Qabs h)) by ring.
      rewrite E3. lra.
Qed.

Theorem polynomial_is_differentiable_uniformly : forall p a b, a < b -> udiff_on (poly p) (poly (dpoly p)) a b.
Proof.
  intros p a b Hab. split; [ exact Hab | ]. intros eps Heps.
  assert (HM : 0 <= Qabs a + Qabs b) by (pose proof (Qabs_nonneg a); pose proof (Qabs_nonneg b); lra).
  destruct (poly_increment p _ HM) as [C [HC H]].
  exists (Qmin 1 (eps / (C + 1))). assert (PC : 0 < C + 1) by lra. split.
  - apply Q.min_glb_lt; [ lra | apply Qlt_shift_div_l; lra ].
  - intros x h Ha Hb P D. apply Q.min_glb_lt_iff in D. destruct D as [D1 D2].
    specialize (H x h (between_abs _ _ _ Ha Hb) (Qlt_le_weak _ _ D1)). eapply Qle_lt_trans; [ exact H | ].
    assert (E : C * (Qabs h * Qabs h) == (C * Qabs h) * Qabs h) by ring. rewrite E.
    apply Qmult_lt_compat_r; [ exact P | ].
    assert (K : Qabs h * (C + 1) < eps).
    { apply Qlt_le_trans with (eps / (C + 1) * (C + 1)); [ apply Qmult_lt_compat_r; assumption | ].
      unfold Qdiv. rewrite <- Qmult_assoc, (Qmult_comm (/ (C + 1))), Qmult_inv_r; [ lra | lra ]. }
    lra.
Qed.

Lemma udiff_ext : forall f g g' a b, (forall x, g x == g' x) -> udiff_on f g a b -> udiff_on f g' a b.
Proof.
  intros f g g' a b E [Hab H]. split; [ exact Hab | ]. intros eps Heps. destruct (H eps Heps) as [d [Hd K]].
  exists d. split; [ exact Hd | ]. intros x h Ha Hb P D. specialize (K x h Ha Hb P D).
  rewrite (Qabs_wd _ (f (x + h) - f x - g x * h)); [ exact K | rewrite (E x); reflexivity ].
Qed.

Lemma poly_proper : forall p x y, x == y -> poly p x == poly p y.
Proof. induction p as [ | a p IH ]; intros x y E; cbn [poly]; [ reflexivity | rewrite (IH x y E), E; reflexivity ]. Qed.

(* ================================================================== *)
(** ** 2. The integral                                                  *)
(* ================================================================== *)

(** ★ The sum of slices of any polynomial over any segment has the shadow F(b) - F(a). *)
Theorem integral_of_a_polynomial : forall p a b, a < b ->
  StandardPart.converges (integral_process (poly p) a b) (poly (prim p) b - poly (prim p) a).
Proof.
  intros p a b Hab eps Heps.
  assert (U : udiff_on (poly (prim p)) (poly p) a b).
  { apply (udiff_ext _ (poly (dpoly (prim p)))); [ exact (derivative_of_prim p) | ].
    apply polynomial_is_differentiable_uniformly. exact Hab. }
  assert (P : 0 < eps / (2 * (b - a))) by (apply Qlt_shift_div_l; lra).
  destruct (ftc_grid_eventually _ _ a b _ U P) as [N HN]. exists N. intros n Hn. specialize (HN n Hn).
  rewrite (poly_proper _ _ _ (walk_endpoint_qeq a b n Hab)) in HN.
  apply Qabs_Qlt_condition. eapply Qle_lt_trans; [ exact HN | ].
  assert (E : eps / (2 * (b - a)) * (b - a) == eps * (1 # 2)) by (field; lra). rewrite E. lra.
Qed.

Fixpoint zeros_then_one (k : nat) : list Q := match k with O => [1] | S k => 0 :: zeros_then_one k end.

Lemma poly_power : forall k x, poly (zeros_then_one k) x == Qpow x k.
Proof.
  induction k as [ | k IH ]; intro x; cbn [zeros_then_one poly Qpow]; [ ring | rewrite IH; ring ].
Qed.

Lemma shifted_power : forall k j x, poly (shifted j (zeros_then_one k)) x == Qpow x k * over (j + k).
Proof.
  induction k as [ | k IH ]; intros j x; cbn [zeros_then_one shifted poly Qpow].
  - rewrite Nat.add_0_r. ring.
  - rewrite IH. replace (S j + k)%nat with (j + S k)%nat by lia. ring.
Qed.

(** The power x^k over [0, b]: b^(k+1)/(k+1). *)
Theorem integral_of_a_power : forall k b, 0 < b ->
  StandardPart.converges (integral_process (poly (zeros_then_one k)) 0 b) (Qpow b (S k) * over k).
Proof.
  intros k b Hb eps Heps. destruct (integral_of_a_polynomial (zeros_then_one k) 0 b Hb eps Heps) as [N HN].
  exists N. intros n Hn. specialize (HN n Hn).
  assert (E : poly (prim (zeros_then_one k)) b - poly (prim (zeros_then_one k)) 0 == Qpow b (S k) * over k).
  { unfold prim. cbn [poly]. rewrite (shifted_power k 0 b). cbn [Nat.add Qpow]. ring. }
  rewrite E in HN. exact HN.
Qed.

(** ★ The two shadows undo each other: the derivative of the integral, as a function of the upper end, is the
    polynomial itself along every infinitely small step. *)
Theorem the_integral_and_the_derivative : forall p a b, a < b ->
  StandardPart.converges (integral_process (poly p) a b) (poly (prim p) b - poly (prim p) a) /\
  one_shadow (fun t => poly (prim p) t - poly (prim p) a) b (poly p b).
Proof.
  intros p a b Hab. split; [ exact (integral_of_a_polynomial p a b Hab) | ].
  apply derivative_is_the_shadow_along_every_step.
  apply (has_derivative_eq _ _ (poly (dpoly (prim p)) b - 0)); [ rewrite derivative_of_prim; ring | ].
  apply deriv_sub; [ apply polynomial_has_a_derivative | apply deriv_const ].
Qed.

(** For every uniformly continuous function the sums of slices draw together: the integral is a number of
    Part IV.  (The theorem of process/ProcessRiemannComplete.v in the language of shadows.) *)
Theorem the_integral_is_a_number : forall f a b, a < b -> ucont_on f a b ->
  StandardPart.is_cauchy (integral_process f a b).
Proof.
  intros f a b Hab U eps Heps. destruct (ucont_riemann_integrable f a b Hab U eps Heps) as [N HN].
  exists N. intros m n Hm Hn. apply Qabs_Qlt_condition. exact (HN m n Hm Hn).
Qed.

(** ★ CAPSTONE. *)
Theorem the_integral_as_a_shadow :
  (forall p a b, a < b -> StandardPart.converges (integral_process (poly p) a b) (poly (prim p) b - poly (prim p) a)) /\
  (forall p x, poly (dpoly (prim p)) x == poly p x) /\
  (forall k b, 0 < b -> StandardPart.converges (integral_process (poly (zeros_then_one k)) 0 b) (Qpow b (S k) * over k)) /\
  (forall f a b, a < b -> ucont_on f a b -> StandardPart.is_cauchy (integral_process f a b)).
Proof.
  split; [ exact integral_of_a_polynomial | split; [ exact derivative_of_prim
    | split; [ exact integral_of_a_power | exact the_integral_is_a_number ] ] ].
Qed.
