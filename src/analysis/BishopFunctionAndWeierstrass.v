(** * BishopFunctionAndWeierstrass.v — Reified Bishop continuous functions on [a,b],
      separation from analytic power series, and constructive Bernstein-Weierstrass
      uniform polynomial approximation for ALL degrees n as ToS System
       Elements: rational modulus-equipped functions BishopFun a b; Element-polynomials
                 bernstein_fps f n in FPS (vanishing above degree n)
       Roles:    BishopFun as a uniformly continuous function-process Q -> Q with a modulus
                 (rational values at rational points), beyond analytic FPS;
                 |x - 1/2| as a non-analytic BishopFun on [0,1]; Bernstein polynomials B_n(f)
                 as finite Element approximants converging uniformly to any BishopFun 0 1
       Rules:    Pascal master recurrence for all n => partition of unity, 1st moment, and
                 variance identity sum (k - nx)^2 B_{n,k}(x) = n x(1-x) <= n/4;
                 Chebyshev-modulus bound |B_n(f)(x) - f(x)| < eps for all n >= N(eps)
       Scope:    bf_q : Q -> Q, so functions with irrational values at rational points (exp, sqrt)
                 are outside this record; the approximation is stated at the rational points of [0,1]
       STATUS: 57 Qed, 0 Admitted, 0 axioms
       Author: Horsocrates | Date: December 2026
*)

From Stdlib Require Import QArith Qabs Qminmax Lqa Lia ZArith List Setoid.
From ToS Require Import CauchyReal.
From ToS Require Import RealField.
From ToS Require Import SeriesConvergence.
From ToS Require Import PowerSeries.
From ToS Require Import CauchyProduct.
From ToS Require Import ExpFunctionalEquation.
From ToS Require Import FormalPowerSeries.
From ToS Require Import ProcessExp.
From ToS Require Import Tannery.
From ToS Require Import FPSEval.
From ToS Require Import algebra.FormalSeriesRing.
From ToS Require Import algebra.FormalSeriesLayers.
From ToS Require Import analysis.SeriesEvaluation.
From ToS Require Import analysis.StoneWeierstrass.

Open Scope Q_scope.
Local Open Scope cauchy_scope.

(* ================================================================== *)
(** ** 1. Reified Bishop continuous functions on [a, b]                *)
(* ================================================================== *)

Record BishopFun (a b : Q) := mkBishopFun {
  bf_q : Q -> Q;
  bf_mod : Q -> Q;
  bf_q_wd : forall x y : Q, x == y -> bf_q x == bf_q y;
  bf_mod_pos : forall eps : Q, 0 < eps -> 0 < bf_mod eps;
  bf_uc : forall eps x y : Q,
    0 < eps ->
    a <= x -> x <= b ->
    a <= y -> y <= b ->
    Qabs (x - y) < bf_mod eps ->
    Qabs (bf_q x - bf_q y) < eps
}.

Arguments bf_q {a b} _ _.
Arguments bf_mod {a b} _ _.
Arguments bf_q_wd {a b} _ _ _ _.
Arguments bf_mod_pos {a b} _ _ _.
Arguments bf_uc {a b} _ _ _ _ _ _ _ _ _ _.

Definition bf_eq {a b : Q} (f g : BishopFun a b) : Prop :=
  forall x : Q, a <= x -> x <= b -> bf_q f x == bf_q g x.

(** 1-Lipschitz projection of Q onto [a, b]. *)
Definition clamp_seg (a b x : Q) : Q :=
  if Qlt_le_dec x a then a else if Qlt_le_dec b x then b else x.

Lemma clamp_seg_in_range : forall a b x : Q,
  a <= b -> a <= clamp_seg a b x /\ clamp_seg a b x <= b.
Proof.
  intros a b x Hab. unfold clamp_seg.
  destruct (Qlt_le_dec x a); [split; lra |].
  destruct (Qlt_le_dec b x); split; lra.
Qed.

Lemma clamp_seg_id : forall a b x : Q,
  a <= x -> x <= b -> clamp_seg a b x == x.
Proof.
  intros a b x Hax Hxb. unfold clamp_seg.
  destruct (Qlt_le_dec x a); [lra |].
  destruct (Qlt_le_dec b x); lra.
Qed.

Lemma clamp_seg_lipschitz : forall a b x y : Q,
  a <= b -> Qabs (clamp_seg a b x - clamp_seg a b y) <= Qabs (x - y).
Proof.
  intros a b x y Hab. unfold clamp_seg.
  destruct (Qlt_le_dec x a); destruct (Qlt_le_dec y a);
    try (destruct (Qlt_le_dec b x)); try (destruct (Qlt_le_dec b y));
    apply Qabs_Qle_condition;
    pose proof (Qle_Qabs (x - y)); pose proof (Qle_Qabs (y - x));
    assert (Eopp : Qabs (y - x) == Qabs (x - y))
      by (assert (E : y - x == - (x - y)) by ring; rewrite (Qabs_wd _ _ E), Qabs_opp; reflexivity);
    lra.
Qed.

Lemma bf_eval_is_cauchy : forall {a b : Q} (f : BishopFun a b),
  a <= b -> forall X : CauchySeq,
  is_cauchy (fun n => bf_q f (clamp_seg a b (cs_seq X n))).
Proof.
  intros a b f Hab X eps Heps.
  destruct (cs_cauchy X (bf_mod f eps) (bf_mod_pos f eps Heps)) as [N HN].
  exists N. intros m n Hm Hn.
  destruct (clamp_seg_in_range a b (cs_seq X m) Hab) as [Hma Hmb].
  destruct (clamp_seg_in_range a b (cs_seq X n) Hab) as [Hna Hnb].
  apply (bf_uc f eps _ _ Heps Hma Hmb Hna Hnb).
  eapply Qle_lt_trans; [apply clamp_seg_lipschitz; exact Hab | apply HN; assumption].
Qed.

Definition bf_eval {a b : Q} (f : BishopFun a b) (Hab : a <= b) (X : CauchySeq) : CauchySeq :=
  mkCauchy (fun n => bf_q f (clamp_seg a b (cs_seq X n))) (bf_eval_is_cauchy f Hab X).

Theorem bf_eval_wd : forall {a b : Q} (f : BishopFun a b) (Hab : a <= b) (X Y : CauchySeq),
  X ~~ Y -> bf_eval f Hab X ~~ bf_eval f Hab Y.
Proof.
  intros a b f Hab X Y HXY eps Heps.
  destruct (HXY (bf_mod f eps) (bf_mod_pos f eps Heps)) as [N HN].
  exists N. intros n Hn.
  change (Qabs (bf_q f (clamp_seg a b (cs_seq X n))
                - bf_q f (clamp_seg a b (cs_seq Y n))) < eps).
  destruct (clamp_seg_in_range a b (cs_seq X n) Hab) as [Hxa Hxb].
  destruct (clamp_seg_in_range a b (cs_seq Y n) Hab) as [Hya Hyb].
  apply (bf_uc f eps _ _ Heps Hxa Hxb Hya Hyb).
  eapply Qle_lt_trans; [apply clamp_seg_lipschitz; exact Hab | apply HN; exact Hn].
Qed.

Lemma bf_eval_on_rational : forall {a b : Q} (f : BishopFun a b) (Hab : a <= b) (q : Q),
  a <= q -> q <= b ->
  bf_eval f Hab (cauchy_const q) ~~ cauchy_const (bf_q f q).
Proof.
  intros a b f Hab q Haq Hqb eps Heps.
  exists 0%nat. intros n _.
  change (Qabs (bf_q f (clamp_seg a b q) - bf_q f q) < eps).
  assert (HE : bf_q f (clamp_seg a b q) - bf_q f q == 0).
  { rewrite (bf_q_wd f _ _ (clamp_seg_id a b q Haq Hqb)). ring. }
  rewrite (Qabs_wd _ _ HE). exact Heps.
Qed.

Lemma archimedean_pos_nat : forall (W d : Q),
  0 < d -> exists K : nat, (1 <= K)%nat /\ W < inject_Z (Z.of_nat K) * d.
Proof.
  intros [wn wd] [dn dd] Hd.
  unfold Qlt in Hd; simpl in Hd.
  set (denom := (dn * Z.pos wd)%Z).
  assert (Hden : (0 < denom)%Z) by (unfold denom; lia).
  set (numer := (wn * Z.pos dd)%Z).
  set (KZ := (Z.max 0 (numer / denom) + 1)%Z).
  assert (HKZ : (1 <= KZ)%Z) by (unfold KZ; lia).
  exists (Z.to_nat KZ). split; [lia |].
  unfold Qlt, Qmult, inject_Z; simpl.
  rewrite Z2Nat.id by lia.
  assert (Hdiv := Z.div_mod numer denom ltac:(lia)).
  assert (Hrem := Z.mod_pos_bound numer denom ltac:(lia)).
  unfold numer, denom in *. nia.
Qed.

(** Constructive uniform boundedness of every BishopFun on [a, b] (0 axioms). *)
Theorem bf_bounded : forall {a b : Q} (f : BishopFun a b),
  a <= b -> exists M : Q, 0 < M /\ forall x : Q, a <= x -> x <= b -> Qabs (bf_q f x) <= M.
Proof.
  intros a b f Hab.
  pose proof (bf_mod_pos f 1 ltac:(lra)) as Hdel.
  destruct (archimedean_pos_nat (b - a) (bf_mod f 1) Hdel) as [K [HK1 HK]].
  assert (HKpos : 0 < inject_Z (Z.of_nat K))
    by (change (0:Q) with (inject_Z 0); rewrite <- Zlt_Qlt; lia).
  exists (Qabs (bf_q f a) + inject_Z (Z.of_nat K) + 1).
  split.
  - pose proof (Qabs_nonneg (bf_q f a)); lra.
  - intros x Hax Hxb.
    set (h := (x - a) / inject_Z (Z.of_nat K)).
    assert (Hh0 : 0 <= h) by (unfold h; apply Qle_shift_div_l; [exact HKpos | lra]).
    assert (Hh_lt : h < bf_mod f 1).
    { unfold h. apply Qlt_shift_div_r; [exact HKpos |].
      assert (E : bf_mod f 1 * inject_Z (Z.of_nat K) == inject_Z (Z.of_nat K) * bf_mod f 1) by ring.
      lra. }
    assert (Htele : forall j : nat, (j <= K)%nat ->
              Qabs (bf_q f (a + inject_Z (Z.of_nat j) * h) - bf_q f a)
              <= inject_Z (Z.of_nat j)).
    { induction j as [| j IH]; intro Hj.
      - assert (E0 : a + inject_Z (Z.of_nat 0) * h == a) by (cbn; ring).
        rewrite (bf_q_wd f _ _ E0).
        assert (Ez : bf_q f a - bf_q f a == 0) by ring.
        rewrite (Qabs_wd _ _ Ez).
        change (Qabs 0) with 0; change (inject_Z (Z.of_nat 0)) with 0; lra.
      - set (tj := a + inject_Z (Z.of_nat j) * h).
        set (tj1 := a + inject_Z (Z.of_nat (S j)) * h).
        assert (HSj : inject_Z (Z.of_nat (S j)) == inject_Z (Z.of_nat j) + 1)
          by (replace (Z.of_nat (S j)) with (Z.of_nat j + 1)%Z by lia;
              rewrite inject_Z_plus; reflexivity).
        assert (HjK : inject_Z (Z.of_nat (S j)) <= inject_Z (Z.of_nat K))
          by (rewrite <- Zle_Qle; lia).
        assert (Htj_a : a <= tj).
        { unfold tj. assert (0 <= inject_Z (Z.of_nat j) * h)
            by (apply Qmult_le_0_compat; [unfold Qle, inject_Z; simpl; lia | exact Hh0]). lra. }
        assert (Htj1_b : tj1 <= b).
        { unfold tj1.
          assert (Hle : inject_Z (Z.of_nat (S j)) * h <= inject_Z (Z.of_nat K) * h)
            by (apply Qmult_le_compat_r; [exact HjK | exact Hh0]).
          assert (EK : inject_Z (Z.of_nat K) * h == x - a)
            by (unfold h; field; lra).
          lra. }
        assert (Htj_le : tj <= tj1) by (unfold tj, tj1; rewrite HSj; lra).
        assert (Hstep : Qabs (bf_q f tj1 - bf_q f tj) < 1).
        { apply (bf_uc f 1 tj1 tj ltac:(lra) ltac:(lra) Htj1_b Htj_a ltac:(lra)).
          assert (Ed : tj1 - tj == h) by (unfold tj1, tj; rewrite HSj; ring).
          rewrite (Qabs_wd _ _ Ed), (Qabs_pos h Hh0). exact Hh_lt. }
        assert (Edec : bf_q f tj1 - bf_q f a == (bf_q f tj1 - bf_q f tj) + (bf_q f tj - bf_q f a))
          by ring.
        rewrite (Qabs_wd _ _ Edec).
        eapply Qle_trans; [apply Qabs_triangle |].
        pose proof (IH ltac:(lia)) as Hih. fold tj in Hih. rewrite HSj. lra. }
    pose proof (Htele K (le_n K)) as Htop.
    assert (Ex : a + inject_Z (Z.of_nat K) * h == x) by (unfold h; field; lra).
    rewrite (bf_q_wd f _ _ Ex) in Htop.
    assert (Efx : bf_q f x == (bf_q f x - bf_q f a) + bf_q f a) by ring.
    rewrite (Qabs_wd _ _ Efx).
    eapply Qle_trans; [apply Qabs_triangle | lra].
Qed.

(** Algebra of BishopFun a b (0 Defined). *)
Lemma bf_const_wd : forall (c x y : Q), x == y -> c == c.
Proof. intros; reflexivity. Qed.

Lemma bf_const_mod_pos : forall eps : Q, 0 < eps -> 0 < 1.
Proof. intros; lra. Qed.

Lemma bf_const_uc : forall (a b c eps x y : Q),
  0 < eps -> a <= x -> x <= b -> a <= y -> y <= b -> Qabs (x - y) < 1 ->
  Qabs (c - c) < eps.
Proof.
  intros a b c eps x y Heps _ _ _ _ _.
  assert (E : c - c == 0) by ring. rewrite (Qabs_wd _ _ E). exact Heps.
Qed.

Definition bf_const (a b c : Q) : BishopFun a b :=
  mkBishopFun a b (fun _ => c) (fun _ => 1)
    (bf_const_wd c) bf_const_mod_pos (bf_const_uc a b c).

Lemma bf_id_wd : forall x y : Q, x == y -> x == y.
Proof. intros x y H; exact H. Qed.

Lemma bf_id_mod_pos : forall eps : Q, 0 < eps -> 0 < eps.
Proof. intros eps H; exact H. Qed.

Lemma bf_id_uc : forall (a b eps x y : Q),
  0 < eps -> a <= x -> x <= b -> a <= y -> y <= b -> Qabs (x - y) < eps ->
  Qabs (x - y) < eps.
Proof. intros; assumption. Qed.

Definition bf_id (a b : Q) : BishopFun a b :=
  mkBishopFun a b (fun x => x) (fun eps => eps)
    bf_id_wd bf_id_mod_pos (bf_id_uc a b).

Lemma bf_add_wd : forall {a b} (f g : BishopFun a b) (x y : Q),
  x == y -> bf_q f x + bf_q g x == bf_q f y + bf_q g y.
Proof.
  intros a b f g x y H. rewrite (bf_q_wd f x y H), (bf_q_wd g x y H). reflexivity.
Qed.

Lemma bf_add_mod_pos : forall {a b} (f g : BishopFun a b) (eps : Q),
  0 < eps -> 0 < Qmin (bf_mod f (eps * (1 # 2))) (bf_mod g (eps * (1 # 2))).
Proof.
  intros a b f g eps Heps.
  apply Q.min_glb_lt; [apply bf_mod_pos | apply bf_mod_pos]; lra.
Qed.

Lemma bf_add_uc : forall {a b} (f g : BishopFun a b) (eps x y : Q),
  0 < eps -> a <= x -> x <= b -> a <= y -> y <= b ->
  Qabs (x - y) < Qmin (bf_mod f (eps * (1 # 2))) (bf_mod g (eps * (1 # 2))) ->
  Qabs ((bf_q f x + bf_q g x) - (bf_q f y + bf_q g y)) < eps.
Proof.
  intros a b f g eps x y Heps Hxa Hxb Hya Hyb Hxy.
  pose proof (Q.le_min_l (bf_mod f (eps * (1 # 2))) (bf_mod g (eps * (1 # 2)))) as Hml.
  pose proof (Q.le_min_r (bf_mod f (eps * (1 # 2))) (bf_mod g (eps * (1 # 2)))) as Hmr.
  assert (Hf : Qabs (bf_q f x - bf_q f y) < eps * (1 # 2))
    by (apply (bf_uc f (eps * (1 # 2))); lra).
  assert (Hg : Qabs (bf_q g x - bf_q g y) < eps * (1 # 2))
    by (apply (bf_uc g (eps * (1 # 2))); lra).
  assert (E : (bf_q f x + bf_q g x) - (bf_q f y + bf_q g y)
              == (bf_q f x - bf_q f y) + (bf_q g x - bf_q g y)) by ring.
  rewrite (Qabs_wd _ _ E).
  eapply Qle_lt_trans; [apply Qabs_triangle | lra].
Qed.

Definition bf_add {a b : Q} (f g : BishopFun a b) : BishopFun a b :=
  mkBishopFun a b (fun x => bf_q f x + bf_q g x)
    (fun eps => Qmin (bf_mod f (eps * (1 # 2))) (bf_mod g (eps * (1 # 2))))
    (bf_add_wd f g) (bf_add_mod_pos f g) (bf_add_uc f g).

Lemma bf_scale_wd : forall {a b} (c : Q) (f : BishopFun a b) (x y : Q),
  x == y -> c * bf_q f x == c * bf_q f y.
Proof. intros a b c f x y H. rewrite (bf_q_wd f x y H). reflexivity. Qed.

Lemma bf_scale_mod_pos : forall {a b} (c : Q) (f : BishopFun a b) (eps : Q),
  0 < eps -> 0 < bf_mod f (eps * / (Qabs c + 1)).
Proof.
  intros a b c f eps Heps. apply bf_mod_pos.
  apply Qmult_lt_0_compat; [exact Heps | apply Qinv_lt_0_compat; pose proof (Qabs_nonneg c); lra].
Qed.

Lemma bf_scale_uc : forall {a b} (c : Q) (f : BishopFun a b) (eps x y : Q),
  0 < eps -> a <= x -> x <= b -> a <= y -> y <= b ->
  Qabs (x - y) < bf_mod f (eps * / (Qabs c + 1)) ->
  Qabs (c * bf_q f x - c * bf_q f y) < eps.
Proof.
  intros a b c f eps x y Heps Hxa Hxb Hya Hyb Hxy.
  pose proof (Qabs_nonneg c) as Hc0.
  assert (Heps' : 0 < eps * / (Qabs c + 1))
    by (apply Qmult_lt_0_compat; [exact Heps | apply Qinv_lt_0_compat; lra]).
  pose proof (bf_uc f _ x y Heps' Hxa Hxb Hya Hyb Hxy) as Hf.
  assert (E : c * bf_q f x - c * bf_q f y == c * (bf_q f x - bf_q f y)) by ring.
  rewrite (Qabs_wd _ _ E), Qabs_Qmult.
  apply Qle_lt_trans with ((Qabs c + 1) * Qabs (bf_q f x - bf_q f y)).
  - apply Qmult_le_compat_r; [lra | apply Qabs_nonneg].
  - apply Qlt_le_trans with ((Qabs c + 1) * (eps * / (Qabs c + 1))).
    + apply Qmult_lt_l; [lra | exact Hf].
    + apply Qle_lteq; right. field; lra.
Qed.

Definition bf_scale {a b : Q} (c : Q) (f : BishopFun a b) : BishopFun a b :=
  mkBishopFun a b (fun x => c * bf_q f x)
    (fun eps => bf_mod f (eps * / (Qabs c + 1)))
    (bf_scale_wd c f) (bf_scale_mod_pos c f) (bf_scale_uc c f).

Definition bf_neg {a b : Q} (f : BishopFun a b) : BishopFun a b :=
  bf_scale (- (1)) f.

Definition bf_sub {a b : Q} (f g : BishopFun a b) : BishopFun a b :=
  bf_add f (bf_neg g).

Lemma lipschitz_bf_mod_pos : forall L eps : Q,
  0 < L -> 0 < eps -> 0 < eps * / L.
Proof.
  intros L eps HL Heps. apply Qmult_lt_0_compat; [exact Heps | apply Qinv_lt_0_compat; exact HL].
Qed.

Lemma lipschitz_bf_uc : forall (a b L : Q) (fn : Q -> Q),
  0 < L ->
  (forall x y : Q, a <= x -> x <= b -> a <= y -> y <= b ->
     Qabs (fn x - fn y) <= L * Qabs (x - y)) ->
  forall eps x y : Q,
    0 < eps -> a <= x -> x <= b -> a <= y -> y <= b ->
    Qabs (x - y) < eps * / L -> Qabs (fn x - fn y) < eps.
Proof.
  intros a b L fn HL Hlip eps x y Heps Hxa Hxb Hya Hyb Hxy.
  eapply Qle_lt_trans; [apply Hlip; assumption |].
  apply Qlt_le_trans with (L * (eps * / L)).
  - apply Qmult_lt_l; [exact HL | exact Hxy].
  - apply Qle_lteq; right. field; lra.
Qed.

Definition mkLipschitzBishopFun (a b L : Q) (fn : Q -> Q)
  (HL : 0 < L)
  (Hwd : forall x y : Q, x == y -> fn x == fn y)
  (Hlip : forall x y : Q, a <= x -> x <= b -> a <= y -> y <= b ->
            Qabs (fn x - fn y) <= L * Qabs (x - y)) : BishopFun a b :=
  mkBishopFun a b fn (fun eps => eps * / L)
    Hwd (fun eps Heps => lipschitz_bf_mod_pos L eps HL Heps)
    (lipschitz_bf_uc a b L fn HL Hlip).

(* ================================================================== *)
(** ** 2. Embedding FPS truncations vs non-analytic kink |x - 1/2|     *)
(* ================================================================== *)

Definition poly_lip_term (p : FPS) (B : Q) (k : nat) : Q :=
  match k with
  | O => 0
  | S j => Qabs (p (S j)) * inject_Z (Z.of_nat (S j)) * Qpow B j
  end.

Definition poly_lip_const (p : FPS) (N : nat) (a b : Q) : Q :=
  partial_sum (poly_lip_term p (Qabs a + Qabs b + 1)) N + 1.

Lemma poly_lip_term_nonneg : forall p B k,
  0 <= B -> 0 <= poly_lip_term p B k.
Proof.
  intros p B [| j] HB; [cbn; lra |].
  cbn [poly_lip_term].
  apply Qmult_le_0_compat; [| apply Qpow_nonneg; exact HB].
  apply Qmult_le_0_compat; [apply Qabs_nonneg | unfold Qle, inject_Z; simpl; lia].
Qed.

Lemma poly_lip_const_pos : forall p N a b, 0 < poly_lip_const p N a b.
Proof.
  intros p N a b. unfold poly_lip_const.
  assert (HB : 0 <= Qabs a + Qabs b + 1)
    by (pose proof (Qabs_nonneg a); pose proof (Qabs_nonneg b); lra).
  assert (Hnn : 0 <= partial_sum (poly_lip_term p (Qabs a + Qabs b + 1)) N)
    by (apply partial_sum_nonneg; intro k; apply poly_lip_term_nonneg; exact HB).
  lra.
Qed.

Lemma stage_wd_x : forall (p : FPS) (N : nat) (x y : Q),
  x == y -> stage p x N == stage p y N.
Proof.
  intros p N x y Hxy. unfold stage.
  apply partial_sum_ext_le. intros k _. unfold eval_terms.
  rewrite (Qpow_wd x y k Hxy). reflexivity.
Qed.

Lemma stage_lipschitz_on_seg : forall (p : FPS) (N : nat) (a b x y : Q),
  a <= x -> x <= b -> a <= y -> y <= b ->
  Qabs (stage p x N - stage p y N) <= poly_lip_const p N a b * Qabs (x - y).
Proof.
  intros p N a b x y Hxa Hxb Hya Hyb.
  set (B := Qabs a + Qabs b + 1).
  assert (HxB : Qabs x <= B).
  { unfold B. apply Qabs_Qle_condition.
    pose proof (Qle_Qabs a); pose proof (Qle_Qabs (- a));
    pose proof (Qle_Qabs b); pose proof (Qle_Qabs (- b));
    rewrite !Qabs_opp in *; lra. }
  assert (HyB : Qabs y <= B).
  { unfold B. apply Qabs_Qle_condition.
    pose proof (Qle_Qabs a); pose proof (Qle_Qabs (- a));
    pose proof (Qle_Qabs b); pose proof (Qle_Qabs (- b));
    rewrite !Qabs_opp in *; lra. }
  assert (Hrec : forall M : nat,
    Qabs (stage p x M - stage p y M)
    <= partial_sum (poly_lip_term p B) M * Qabs (x - y)).
  { induction M as [| M IH].
    - unfold stage, eval_terms. cbn [partial_sum Qpow poly_lip_term].
      assert (Ez : p 0%nat * 1 - p 0%nat * 1 == 0) by ring.
      rewrite (Qabs_wd _ _ Ez).
      change (Qabs 0) with 0; rewrite Qmult_0_l; lra.
    - rewrite !stage_S.
      assert (Edec : (stage p x M + p (S M) * Qpow x (S M))
                     - (stage p y M + p (S M) * Qpow y (S M))
                     == (stage p x M - stage p y M)
                        + p (S M) * (Qpow x (S M) - Qpow y (S M))) by ring.
      rewrite (Qabs_wd _ _ Edec).
      eapply Qle_trans; [apply Qabs_triangle |].
      rewrite Qabs_Qmult.
      assert (Hterm : Qabs (p (S M)) * Qabs (Qpow x (S M) - Qpow y (S M))
                      <= Qabs (p (S M)) * (inject_Z (Z.of_nat (S M)) * Qpow B M * Qabs (x - y))).
      { rewrite (Qmult_comm (Qabs (p (S M))) (Qabs _)),
                (Qmult_comm (Qabs (p (S M))) _).
        apply Qmult_le_compat_r; [exact (Qpow_diff_bound x y B M HxB HyB) | apply Qabs_nonneg]. }
      change (partial_sum (poly_lip_term p B) (S M))
        with (partial_sum (poly_lip_term p B) M + poly_lip_term p B (S M)).
      cbn [poly_lip_term].
      eapply Qle_trans; [apply Qplus_le_compat; [exact IH | exact Hterm] |].
      apply Qle_lteq; right; ring. }
  eapply Qle_trans; [exact (Hrec N) |].
  unfold poly_lip_const; fold B.
  pose proof (Qabs_nonneg (x - y)). lra.
Qed.

(** Every polynomial truncation of an FPS embeds into BishopFun a b. *)
Definition fps_stage_to_bf (p : FPS) (N : nat) (a b : Q) : BishopFun a b :=
  mkLipschitzBishopFun a b (poly_lip_const p N a b) (fun x => stage p x N)
    (poly_lip_const_pos p N a b) (stage_wd_x p N) (stage_lipschitz_on_seg p N a b).

(** Non-analytic continuous function on [0, 1]: f(x) = |x - 1/2|. *)
Definition abs_half_q (x : Q) : Q := Qabs (x - (1 # 2)).

Lemma abs_half_wd : forall x y : Q, x == y -> abs_half_q x == abs_half_q y.
Proof.
  intros x y H. unfold abs_half_q. apply Qabs_wd. lra.
Qed.

Lemma abs_half_lipschitz : forall x y : Q,
  0 <= x -> x <= 1 -> 0 <= y -> y <= 1 ->
  Qabs (abs_half_q x - abs_half_q y) <= 1 * Qabs (x - y).
Proof.
  intros x y _ _ _ _. unfold abs_half_q.
  rewrite Qmult_1_l.
  assert (H1 : Qabs (x - (1 # 2)) - Qabs (y - (1 # 2)) <= Qabs (x - y)).
  { assert (E : x - (1 # 2) == (x - y) + (y - (1 # 2))) by ring.
    rewrite (Qabs_wd _ _ E). pose proof (Qabs_triangle (x - y) (y - (1 # 2))). lra. }
  assert (H2 : Qabs (y - (1 # 2)) - Qabs (x - (1 # 2)) <= Qabs (x - y)).
  { assert (E : y - (1 # 2) == - (x - y) + (x - (1 # 2))) by ring.
    rewrite (Qabs_wd _ _ E).
    pose proof (Qabs_triangle (- (x - y)) (x - (1 # 2))).
    rewrite Qabs_opp in H. lra. }
  apply Qabs_Qle_condition; lra.
Qed.

Definition abs_half_bf : BishopFun 0 1 :=
  mkLipschitzBishopFun 0 1 1 abs_half_q ltac:(lra) abs_half_wd abs_half_lipschitz.

(** Pointwise differentiability at x0 with real derivative process L. *)
Definition has_derivative_at (fn : Q -> Q) (x0 : Q) (L : CauchySeq) : Prop :=
  forall eps : Q, 0 < eps ->
    exists delta : Q, 0 < delta /\
      forall h : Q, ~ h == 0 -> Qabs h < delta ->
        exists N : nat, forall n : nat, (N <= n)%nat ->
          Qabs ((fn (x0 + h) - fn x0) / h - cs_seq L n) < eps.

(** abs_half_bf has NO derivative at x = 1/2 (right slope +1 vs left slope -1). *)
Theorem abs_half_not_differentiable_at_half : forall L : CauchySeq,
  ~ has_derivative_at abs_half_q (1 # 2) L.
Proof.
  intros L Hder.
  destruct (Hder (1 # 2) ltac:(lra)) as [delta [Hdel Hq]].
  set (h := delta * (1 # 2)).
  assert (Hh_pos : 0 < h) by (unfold h; lra).
  assert (Hh_nz : ~ h == 0) by lra.
  assert (Hm_nz : ~ (- h) == 0) by lra.
  assert (Hh_lt : Qabs h < delta) by (rewrite (Qabs_pos h) by lra; unfold h; lra).
  assert (Hm_lt : Qabs (- h) < delta) by (rewrite Qabs_opp; exact Hh_lt).
  destruct (Hq h Hh_nz Hh_lt) as [N1 HN1].
  destruct (Hq (- h) Hm_nz Hm_lt) as [N2 HN2].
  set (K := Nat.max N1 N2).
  pose proof (HN1 K ltac:(lia)) as Hpos.
  pose proof (HN2 K ltac:(lia)) as Hneg.
  assert (E0 : abs_half_q (1 # 2) == 0)
    by (unfold abs_half_q; assert (E : (1 # 2) - (1 # 2) == 0) by ring;
        rewrite (Qabs_wd _ _ E); reflexivity).
  assert (Ep : (abs_half_q ((1 # 2) + h) - abs_half_q (1 # 2)) / h == 1).
  { rewrite E0. unfold abs_half_q.
    assert (E : ((1 # 2) + h) - (1 # 2) == h) by ring.
    rewrite (Qabs_wd _ _ E), (Qabs_pos h) by lra. field; lra. }
  assert (Em : (abs_half_q ((1 # 2) + - h) - abs_half_q (1 # 2)) / (- h) == - (1)).
  { rewrite E0. unfold abs_half_q.
    assert (E : ((1 # 2) + - h) - (1 # 2) == - h) by ring.
    rewrite (Qabs_wd _ _ E), Qabs_opp, (Qabs_pos h) by lra. field; lra. }
  assert (Epos' : ((abs_half_q ((1 # 2) + h) - abs_half_q (1 # 2)) / h - cs_seq L K)
                  == 1 - cs_seq L K) by (rewrite Ep; ring).
  assert (Eneg' : ((abs_half_q ((1 # 2) + - h) - abs_half_q (1 # 2)) / (- h) - cs_seq L K)
                  == - (1) - cs_seq L K) by (rewrite Em; ring).
  rewrite (Qabs_wd _ _ Epos') in Hpos.
  rewrite (Qabs_wd _ _ Eneg') in Hneg.
  apply Qabs_Qlt_condition in Hpos.
  apply Qabs_Qlt_condition in Hneg.
  lra.
Qed.

(** ★★ SEPARATION OF BISHOP FUNCTIONS FROM ANALYTIC FPS ON [0, 1]:
      No power series a : FPS with geom_bounded a B R and R < 1 (converging on all of [0,1])
      can represent |x - 1/2| on [0, 1] (by the analytic identity theorem near 0!). *)
Theorem abs_half_not_power_series_on_unit_interval : forall (a : FPS) (B R : Q),
  geom_bounded a B R -> R < 1 ->
  ~ (forall (x : Q) (Hx : is_cauchy (partial_sum (eval_terms a x))),
       0 <= x -> x <= 1 -> eval a x Hx ~~ cauchy_const (abs_half_q x)).
Proof.
  intros a B R Hga HR1 Hrep.
  set (p := fps_sub (fps_const (1 # 2)) fps_X).
  assert (Hgp : geom_bounded p 1 1).
  { split; [lra | split; [lra |]].
    intros [| [| n]]; unfold p, fps_sub; cbn [fps_const fps_X];
      rewrite !Qpow_1; vm_compute; discriminate. }
  assert (Hstage_p : forall x n, (1 <= n)%nat -> stage p x n == (1 # 2) - x).
  { intros x [| m] Hn; [lia |].
    induction m as [| m IH].
    - unfold stage, eval_terms, p, fps_sub; cbn [partial_sum fps_const fps_X Qpow]; ring.
    - rewrite stage_S, (IH ltac:(lia)).
      unfold p, fps_sub; cbn [fps_const fps_X]; ring. }
  assert (Heq_ap : fps_eq a p).
  { apply (function_fixes_coefficients a p B 1 R 1 (1 # 2) Hga Hgp ltac:(lra)).
    intros x Hx0 Hxhalf Ha Hb.
    eapply cauchy_equiv_trans; [apply (Hrep x Ha ltac:(lra) ltac:(lra)) |].
    assert (Eabs : abs_half_q x == (1 # 2) - x).
    { unfold abs_half_q.
      assert (E : x - (1 # 2) == - ((1 # 2) - x)) by ring.
      rewrite (Qabs_wd _ _ E), Qabs_opp, Qabs_pos by lra. reflexivity. }
    intros eps Heps. exists 1%nat. intros n Hn.
    change (Qabs ((abs_half_q x) - stage p x n) < eps).
    rewrite Eabs, (Hstage_p x n Hn).
    assert (Ez : ((1 # 2) - x) - ((1 # 2) - x) == 0) by ring.
    rewrite (Qabs_wd _ _ Ez). exact Heps. }
  (* Now evaluate at x = 1: a agrees with p(1) = -1/2, contradicting |1 - 1/2| = +1/2! *)
  assert (HR_nonneg : 0 <= R) by apply Hga.
  assert (Ha1 : is_cauchy (partial_sum (eval_terms a 1))).
  { apply (geom_bounded_converges a B R 1 Hga).
    change (Qabs 1) with 1. lra. }
  assert (Hp1 : is_cauchy (partial_sum (eval_terms p 1))).
  { apply (is_cauchy_ext (partial_sum (eval_terms a 1))); [| exact Ha1].
    intro n. apply partial_sum_ext_le. intros k _. unfold eval_terms.
    rewrite (Heq_ap k). reflexivity. }
  assert (Hval1 : cauchy_const (abs_half_q 1) ~~ cauchy_const (- (1 # 2))).
  { eapply cauchy_equiv_trans; [apply cauchy_equiv_sym; apply (Hrep 1 Ha1 ltac:(lra) ltac:(lra)) |].
    eapply cauchy_equiv_trans; [apply (eval_congr a p 1 Ha1 Hp1 Heq_ap) |].
    intros eps Heps. exists 1%nat. intros n Hn.
    change (Qabs (stage p 1 n - (- (1 # 2))) < eps).
    rewrite (Hstage_p 1 n Hn).
    assert (Ez : ((1 # 2) - 1) - (- (1 # 2)) == 0) by ring.
    rewrite (Qabs_wd _ _ Ez). exact Heps. }
  destruct (Hval1 (1 # 2) ltac:(lra)) as [N HN].
  specialize (HN N (le_n N)).
  change (Qabs (abs_half_q 1 - (- (1 # 2))) < 1 # 2) in HN.
  assert (E1 : abs_half_q 1 - (- (1 # 2)) == 1)
    by (unfold abs_half_q; vm_compute; reflexivity).
  rewrite (Qabs_wd _ _ E1) in HN. vm_compute in HN. discriminate.
Qed.

(* ================================================================== *)
(** ** 3. Pascal master recurrence and Bernstein moments for ALL n    *)
(* ================================================================== *)

Lemma qpower_eq_Qpow : forall (x : Q) (k : nat), qpower x k == Qpow x k.
Proof.
  intros x k. induction k as [| k IH]; cbn [qpower Qpow]; [reflexivity | rewrite IH; reflexivity].
Qed.

Lemma bernstein_basis_0_0 : forall x : Q, bernstein_basis 0 0 x == 1.
Proof. intro x. unfold bernstein_basis; cbn; ring. Qed.

Lemma bernstein_basis_Sn_0 : forall (n : nat) (x : Q),
  bernstein_basis (S n) 0 x == (1 - x) * bernstein_basis n 0 x.
Proof.
  intros n x. unfold bernstein_basis.
  replace (S n - 0)%nat with (S (n - 0))%nat by lia.
  rewrite !binom_0_r. cbn [qpower]. ring.
Qed.

Lemma bernstein_basis_Sn_Sn : forall (n : nat) (x : Q),
  bernstein_basis (S n) (S n) x == x * bernstein_basis n n x.
Proof.
  intros n x. unfold bernstein_basis.
  replace (S n - S n)%nat with 0%nat by lia.
  replace (n - n)%nat with 0%nat by lia.
  rewrite !binom_n_n. cbn [qpower]. ring.
Qed.

Lemma bernstein_basis_pascal : forall (n k : nat) (x : Q),
  (k < n)%nat ->
  bernstein_basis (S n) (S k) x ==
  x * bernstein_basis n k x + (1 - x) * bernstein_basis n (S k) x.
Proof.
  intros n k x Hkn. unfold bernstein_basis.
  change (binom (S n) (S k)) with (binom n k + binom n (S k))%nat.
  rewrite Nat2Z.inj_add, inject_Z_plus.
  replace (S n - S k)%nat with (n - k)%nat by lia.
  assert (Hsub : (n - k = S (n - S k))%nat) by lia.
  cbn [qpower].
  set (a := inject_Z (Z.of_nat (binom n k))).
  set (b := inject_Z (Z.of_nat (binom n (S k)))).
  transitivity (a * (x * qpower x k) * qpower (1 - x) (n - k)
                + b * (x * qpower x k) * qpower (1 - x) (n - k)); [ring |].
  apply Qplus_comp; [ring |].
  rewrite Hsub at 1. cbn [qpower]. ring.
Qed.

Lemma bernstein_basis_nonneg : forall (n k : nat) (x : Q),
  0 <= x -> x <= 1 -> 0 <= bernstein_basis n k x.
Proof.
  intros n k x Hx0 Hx1. unfold bernstein_basis.
  rewrite !qpower_eq_Qpow.
  apply Qmult_le_0_compat; [| apply Qpow_nonneg; lra].
  apply Qmult_le_0_compat; [unfold Qle, inject_Z; simpl; lia | apply Qpow_nonneg; exact Hx0].
Qed.

Definition bernstein_weighted (w : nat -> Q) (n : nat) (x : Q) : Q :=
  partial_sum (fun k => w k * bernstein_basis n k x) n.

Lemma bernstein_weighted_ext : forall (w1 w2 : nat -> Q) (n : nat) (x : Q),
  (forall k, (k <= n)%nat -> w1 k == w2 k) ->
  bernstein_weighted w1 n x == bernstein_weighted w2 n x.
Proof.
  intros w1 w2 n x Hw. unfold bernstein_weighted.
  apply partial_sum_ext_le. intros k Hk. rewrite (Hw k Hk). reflexivity.
Qed.

Lemma bernstein_weighted_add : forall (w1 w2 : nat -> Q) (n : nat) (x : Q),
  bernstein_weighted (fun k => w1 k + w2 k) n x
  == bernstein_weighted w1 n x + bernstein_weighted w2 n x.
Proof.
  intros w1 w2 n x. unfold bernstein_weighted.
  rewrite <- partial_sum_plus. apply partial_sum_ext_le. intros k _; ring.
Qed.

Lemma bernstein_weighted_scale : forall (c : Q) (w : nat -> Q) (n : nat) (x : Q),
  bernstein_weighted (fun k => c * w k) n x == c * bernstein_weighted w n x.
Proof.
  intros c w n x. unfold bernstein_weighted.
  rewrite <- partial_sum_scale. apply partial_sum_ext_le. intros k _; ring.
Qed.

Lemma bernstein_weighted_mono : forall (w1 w2 : nat -> Q) (n : nat) (x : Q),
  0 <= x -> x <= 1 ->
  (forall k, (k <= n)%nat -> w1 k <= w2 k) ->
  bernstein_weighted w1 n x <= bernstein_weighted w2 n x.
Proof.
  intros w1 w2 n x Hx0 Hx1 Hw. unfold bernstein_weighted.
  apply partial_sum_mono_le. intros k Hk.
  apply Qmult_le_compat_r; [apply Hw; exact Hk | apply bernstein_basis_nonneg; assumption].
Qed.

Lemma bernstein_sum_eq_weighted : forall (n : nat) (x : Q),
  bernstein_sum n n x == bernstein_weighted (fun _ => 1) n x.
Proof.
  intros n x. unfold bernstein_weighted.
  assert (H : forall k, (k <= n)%nat ->
    bernstein_sum n k x == partial_sum (fun j => 1 * bernstein_basis n j x) k).
  { induction k as [| k IH]; intro Hk; cbn [bernstein_sum partial_sum].
    - ring.
    - rewrite (IH ltac:(lia)). ring. }
  exact (H n (le_n n)).
Qed.

Lemma bernstein_poly_eq_weighted : forall (fn : Q -> Q) (n : nat) (x : Q),
  (forall u v, u == v -> fn u == fn v) ->
  (1 <= n)%nat ->
  bernstein_poly fn n x ==
  bernstein_weighted (fun k => fn (qn k / qn n)) n x.
Proof.
  intros fn n x Hwd Hn1. unfold bernstein_poly, bernstein_weighted.
  assert (Hqn : ~ qn n == 0).
  { unfold qn. intro Hz. unfold Qeq, inject_Z in Hz; simpl in Hz; lia. }
  assert (H : forall k, (k <= n)%nat ->
    bernstein_poly_aux fn n k x ==
    partial_sum (fun j => fn (qn j / qn n) * bernstein_basis n j x) k).
  { induction k as [| k IH]; intro Hk; cbn [bernstein_poly_aux partial_sum].
    - assert (E0 : 0 == qn 0 / qn n) by (unfold qn; cbn; field; exact Hqn).
      rewrite (Hwd _ _ E0). reflexivity.
    - rewrite (IH ltac:(lia)). unfold qn. reflexivity. }
  exact (H n (le_n n)).
Qed.

(** ★★ PASCAL MASTER RECURRENCE FOR WEIGHTED BERNSTEIN SUMS (ALL n):
      sum_{k=0}^{n+1} w(k) B_{n+1, k}(x) = sum_{k=0}^n (x w(k+1) + (1 - x) w(k)) B_{n, k}(x). *)
Theorem bernstein_master_step : forall (w : nat -> Q) (n : nat) (x : Q),
  bernstein_weighted w (S n) x ==
  bernstein_weighted (fun k => x * w (S k) + (1 - x) * w k) n x.
Proof.
  intros w [| m] x.
  - unfold bernstein_weighted. cbn [partial_sum].
    rewrite bernstein_basis_Sn_0, bernstein_basis_Sn_Sn, bernstein_basis_0_0. ring.
  - unfold bernstein_weighted.
    change (partial_sum (fun k => w k * bernstein_basis (S (S m)) k x) (S (S m)))
      with (partial_sum (fun k => w k * bernstein_basis (S (S m)) k x) (S m)
            + w (S (S m)) * bernstein_basis (S (S m)) (S (S m)) x).
    rewrite (partial_sum_head (fun k => w k * bernstein_basis (S (S m)) k x) m).
    rewrite (bernstein_basis_Sn_0 (S m) x), (bernstein_basis_Sn_Sn (S m) x).
    rewrite (partial_sum_ext_le
              (fun i => w (S i) * bernstein_basis (S (S m)) (S i) x)
              (fun i => x * w (S i) * bernstein_basis (S m) i x
                        + (1 - x) * w (S i) * bernstein_basis (S m) (S i) x) m).
    2:{ intros i Hi. rewrite (bernstein_basis_pascal (S m) i x ltac:(lia)). ring. }
    rewrite partial_sum_plus.
    set (S1 := partial_sum (fun i => x * w (S i) * bernstein_basis (S m) i x) m).
    set (S2 := partial_sum (fun i => (1 - x) * w (S i) * bernstein_basis (S m) (S i) x) m).
    assert (H1 : S1 + w (S (S m)) * (x * bernstein_basis (S m) (S m) x)
                 == partial_sum (fun k => x * w (S k) * bernstein_basis (S m) k x) (S m)).
    { cbn [partial_sum]. unfold S1. ring. }
    assert (H2 : w 0%nat * ((1 - x) * bernstein_basis (S m) 0 x) + S2
                 == partial_sum (fun k => (1 - x) * w k * bernstein_basis (S m) k x) (S m)).
    { rewrite (partial_sum_head (fun k => (1 - x) * w k * bernstein_basis (S m) k x) m).
      unfold S2. ring. }
    transitivity ((S1 + w (S (S m)) * (x * bernstein_basis (S m) (S m) x))
                  + (w 0%nat * ((1 - x) * bernstein_basis (S m) 0 x) + S2)); [ring |].
    rewrite H1, H2, <- partial_sum_plus.
    apply partial_sum_ext_le. intros k _; ring.
Qed.

(** Moment 0 (Partition of Unity for ALL n): sum_{k=0}^n B_{n,k}(x) == 1. *)
Theorem bernstein_partition_of_unity_all : forall (n : nat) (x : Q),
  bernstein_weighted (fun _ => 1) n x == 1.
Proof.
  induction n as [| n IH]; intro x.
  - unfold bernstein_weighted; cbn [partial_sum]. rewrite bernstein_basis_0_0; ring.
  - rewrite bernstein_master_step.
    rewrite (bernstein_weighted_ext _ (fun _ => 1) n x) by (intros; ring).
    apply IH.
Qed.

Corollary bernstein_sum_partition_of_unity_all : forall (n : nat) (x : Q),
  bernstein_sum n n x == 1.
Proof.
  intros n x. rewrite bernstein_sum_eq_weighted. apply bernstein_partition_of_unity_all.
Qed.

(** Moment 1 (Linear Reproduction for ALL n): sum_{k=0}^n k B_{n,k}(x) == n * x. *)
Theorem bernstein_first_moment_all : forall (n : nat) (x : Q),
  bernstein_weighted qn n x == qn n * x.
Proof.
  induction n as [| n IH]; intro x.
  - unfold bernstein_weighted, qn; cbn [partial_sum]. rewrite bernstein_basis_0_0; ring.
  - rewrite bernstein_master_step.
    rewrite (bernstein_weighted_ext _ (fun k => qn k + x * 1) n x)
      by (intros k _; rewrite qn_S; ring).
    rewrite bernstein_weighted_add, bernstein_weighted_scale.
    rewrite IH, bernstein_partition_of_unity_all, qn_S. ring.
Qed.

Corollary bernstein_reproduces_linear_all : forall (c1 c0 x : Q) (n : nat),
  (1 <= n)%nat ->
  bernstein_poly (fun t => c1 * t + c0) n x == c1 * x + c0.
Proof.
  intros c1 c0 x n Hn1.
  assert (Hqn : ~ qn n == 0)
    by (unfold qn; intro Hz; unfold Qeq, inject_Z in Hz; simpl in Hz; lia).
  rewrite (bernstein_poly_eq_weighted (fun t => c1 * t + c0) n x).
  2:{ intros u v Huv; rewrite Huv; reflexivity. }
  2:{ exact Hn1. }
  rewrite (bernstein_weighted_ext _ (fun k => (c1 * / qn n) * qn k + c0 * 1) n x)
    by (intros k _; unfold Qdiv; ring).
  rewrite bernstein_weighted_add, !bernstein_weighted_scale.
  rewrite bernstein_first_moment_all, bernstein_partition_of_unity_all.
  field; exact Hqn.
Qed.

(** Moment 2 (Central Variance Identity for ALL n):
    sum_{k=0}^n (k - n x)^2 B_{n,k}(x) == n x (1 - x). *)
Theorem bernstein_variance_identity_all : forall (n : nat) (x : Q),
  bernstein_weighted (fun k => (qn k - qn n * x) * (qn k - qn n * x)) n x
  == qn n * x * (1 - x).
Proof.
  induction n as [| n IH]; intro x.
  - unfold bernstein_weighted, qn; cbn [partial_sum]. rewrite bernstein_basis_0_0; ring.
  - rewrite bernstein_master_step.
    rewrite (bernstein_weighted_ext _
               (fun k => (qn k - qn n * x) * (qn k - qn n * x) + (x * (1 - x)) * 1) n x).
    + rewrite bernstein_weighted_add, bernstein_weighted_scale.
      rewrite IH, bernstein_partition_of_unity_all, qn_S. ring.
    + intros k _. rewrite !qn_S. ring.
Qed.

Corollary bernstein_variance_bound_all : forall (n : nat) (x : Q),
  0 <= x -> x <= 1 ->
  4 * bernstein_weighted (fun k => (qn k - qn n * x) * (qn k - qn n * x)) n x <= qn n.
Proof.
  intros n x Hx0 Hx1.
  rewrite bernstein_variance_identity_all.
  pose proof (unit_interval_variance_bound x Hx0 Hx1) as Hvar.
  assert (Hqn0 : 0 <= qn n) by (unfold qn, Qle, inject_Z; simpl; lia).
  assert (HE : 4 * (qn n * x * (1 - x)) == qn n * (4 * (x * (1 - x)))) by ring.
  rewrite HE.
  rewrite <- (Qmult_1_r (qn n)) at 2.
  rewrite (Qmult_comm (qn n) (4 * (x * (1 - x)))), (Qmult_comm (qn n) 1).
  apply Qmult_le_compat_r; [exact Hvar | exact Hqn0].
Qed.

(* ================================================================== *)
(** ** 4. Bernstein FPS Elements & Constructive Weierstrass Theorem    *)
(* ================================================================== *)

(** Reifying each Bernstein polynomial B_n(f) directly as an Element of FPS! *)
Definition bernstein_basis_fps (n k : nat) : FPS :=
  fps_scale (inject_Z (Z.of_nat (binom n k)))
    (fps_mul (fps_pow fps_X k) (fps_pow (fps_sub fps_one fps_X) (n - k))).

Definition bernstein_node_val (fn : Q -> Q) (n k : nat) : Q :=
  match k with
  | O => fn 0
  | S k' => fn (inject_Z (Z.of_nat (S k')) / inject_Z (Z.of_nat n))
  end.

Definition bernstein_fps (fn : Q -> Q) (n : nat) : FPS :=
  fps_sum (fun k => fps_scale (bernstein_node_val fn n k) (bernstein_basis_fps n k)) n.

(** Exact degree-bound & polynomial stage evaluation homomorphism on FPS. *)
Lemma stage_extend_zero : forall (p : FPS) (x : Q) (d N : nat),
  (d <= N)%nat -> (forall m, (d < m)%nat -> p m == 0) ->
  stage p x d == stage p x N.
Proof.
  intros p x d N HdN Hhi. unfold stage.
  apply (partial_sum_extend_zero (eval_terms p x) N d HdN).
  intros m Hdm _. unfold eval_terms. rewrite (Hhi m Hdm). ring.
Qed.

Lemma fps_mul_deg_and_stage : forall (u v : FPS) (du dv : nat),
  (forall m, (du < m)%nat -> u m == 0) ->
  (forall m, (dv < m)%nat -> v m == 0) ->
  (forall m, (du + dv < m)%nat -> fps_mul u v m == 0) /\
  (forall x : Q, stage (fps_mul u v) x (du + dv) == stage u x du * stage v x dv).
Proof.
  intros u v du dv Hu Hv. split.
  - intros m Hm. unfold fps_mul, conv.
    rewrite (partial_sum_ext_le _ (fun _ => 0) m), partial_sum_zero; [reflexivity |].
    intros i Hi. destruct (Nat.lt_ge_cases du i) as [Hgt | Hle].
    + rewrite (Hu i Hgt); ring.
    + rewrite (Hv (m - i)%nat ltac:(lia)); ring.
  - intro x. unfold stage.
    rewrite (partial_sum_ext_le (eval_terms (fps_mul u v) x)
               (conv (eval_terms u x) (eval_terms v x)) (du + dv))
      by (intros m _; apply eval_terms_mul).
    rewrite partial_sum_conv_swap.
    rewrite <- (partial_sum_extend_zero
                 (fun i => eval_terms u x i * partial_sum (eval_terms v x) (du + dv - i)%nat)
                 (du + dv) du ltac:(lia)).
    + rewrite (partial_sum_ext_le _
                 (fun i => eval_terms u x i * partial_sum (eval_terms v x) dv) du).
      * apply partial_sum_scale_r.
      * intros i Hi. apply Qmult_comp; [reflexivity |].
        symmetry. apply (partial_sum_extend_zero (eval_terms v x) (du + dv - i)%nat dv ltac:(lia)).
        intros j Hjv _. unfold eval_terms. rewrite (Hv j Hjv); ring.
    + intros i Hiu _. unfold eval_terms at 1. rewrite (Hu i Hiu); ring.
Qed.

Lemma linear_pow_deg_and_stage : forall (u : FPS) (k : nat),
  (forall m, (1 < m)%nat -> u m == 0) ->
  (forall m, (k < m)%nat -> fps_pow u k m == 0) /\
  (forall x : Q, stage (fps_pow u k) x k == Qpow (stage u x 1) k).
Proof.
  intros u k Hu. induction k as [| k [IHdeg IHst]].
  - split.
    + intros [| m] Hm; [lia | reflexivity].
    + intro x. unfold stage, eval_terms. cbn [fps_pow partial_sum fps_one Qpow]. ring.
  - destruct (fps_mul_deg_and_stage u (fps_pow u k) 1 k Hu IHdeg) as [Hdeg Hst].
    split.
    + intros m Hm. cbn [fps_pow]. apply Hdeg. lia.
    + intro x. cbn [fps_pow Qpow].
      replace (S k) with (1 + k)%nat by lia.
      rewrite Hst, IHst. reflexivity.
Qed.

Lemma bernstein_basis_fps_deg_and_stage : forall (n k : nat),
  (k <= n)%nat ->
  (forall m, (n < m)%nat -> bernstein_basis_fps n k m == 0) /\
  (forall x : Q, stage (bernstein_basis_fps n k) x n == bernstein_basis n k x).
Proof.
  intros n k Hkn.
  assert (HX_hi : forall m, (1 < m)%nat -> fps_X m == 0)
    by (intros [| [| m]] Hm; [lia | lia | reflexivity]).
  assert (H1mX_hi : forall m, (1 < m)%nat -> fps_sub fps_one fps_X m == 0)
    by (intros [| [| m]] Hm; [lia | lia | unfold fps_sub; cbn; ring]).
  destruct (linear_pow_deg_and_stage fps_X k HX_hi) as [Hk_hi Hk_st].
  destruct (linear_pow_deg_and_stage (fps_sub fps_one fps_X) (n - k) H1mX_hi) as [Hnk_hi Hnk_st].
  destruct (fps_mul_deg_and_stage (fps_pow fps_X k) (fps_pow (fps_sub fps_one fps_X) (n - k))
              k (n - k) Hk_hi Hnk_hi) as [Hmul_hi Hmul_st].
  split.
  - intros m Hm. unfold bernstein_basis_fps, fps_scale.
    rewrite (Hmul_hi m ltac:(lia)); ring.
  - intro x. unfold bernstein_basis_fps, bernstein_basis.
    assert (Hsc : forall f c N, stage (fps_scale c f) x N == c * stage f x N).
    { intros f c N. unfold stage. rewrite <- partial_sum_scale.
      apply partial_sum_ext_le. intros i _; unfold eval_terms, fps_scale; ring. }
    rewrite Hsc.
    assert (Hmul_n :
      stage (fps_mul (fps_pow fps_X k) (fps_pow (fps_sub fps_one fps_X) (n - k))) x n
      == stage (fps_pow fps_X k) x k * stage (fps_pow (fps_sub fps_one fps_X) (n - k)) x (n - k)).
    { replace (stage (fps_mul (fps_pow fps_X k) (fps_pow (fps_sub fps_one fps_X) (n - k))) x n)
        with (stage (fps_mul (fps_pow fps_X k) (fps_pow (fps_sub fps_one fps_X) (n - k))) x (k + (n - k))%nat)
        by (f_equal; lia).
      apply Hmul_st. }
    rewrite Hmul_n, Hk_st, Hnk_st, !qpower_eq_Qpow.
    assert (EX : stage fps_X x 1 == x)
      by (unfold stage, eval_terms; cbn [partial_sum fps_X Qpow]; ring).
    assert (E1mX : stage (fps_sub fps_one fps_X) x 1 == 1 - x)
      by (unfold stage, eval_terms, fps_sub; cbn [partial_sum fps_one fps_X Qpow]; ring).
    rewrite (Qpow_wd _ _ k EX), (Qpow_wd _ _ (n - k)%nat E1mX). ring.
Qed.

(** Every Bernstein approximant bernstein_fps fn n is an Element-polynomial of FPS! *)
Theorem bernstein_fps_is_polynomial : forall (fn : Q -> Q) (n : nat),
  is_polynomial (bernstein_fps fn n).
Proof.
  intros fn n. exists (S n). intros m Hm.
  unfold bernstein_fps. rewrite fps_sum_coeff.
  rewrite (partial_sum_ext_le _ (fun _ => 0) n), partial_sum_zero; [reflexivity |].
  intros k Hk. unfold fps_scale.
  destruct (bernstein_basis_fps_deg_and_stage n k Hk) as [Hdeg _].
  rewrite (Hdeg m ltac:(lia)). ring.
Qed.

(** Exact evaluation match: evaluating the FPS Element bernstein_fps fn n equals bernstein_poly fn n! *)
Theorem bernstein_fps_stage_eq : forall (fn : Q -> Q) (n : nat) (x : Q),
  stage (bernstein_fps fn n) x n == bernstein_poly fn n x.
Proof.
  intros fn n x. unfold bernstein_fps, bernstein_poly.
  assert (Hsum_stage : forall (F : nat -> FPS) (k N : nat),
    stage (fps_sum F k) x N == partial_sum (fun j => stage (F j) x N) k).
  { intros F k N. induction k as [| k IH]; cbn [fps_sum partial_sum]; [reflexivity |].
    rewrite <- IH. clear IH. unfold stage. rewrite <- partial_sum_plus.
    apply partial_sum_ext_le. intros i _; unfold eval_terms, fps_add; ring. }
  rewrite Hsum_stage.
  assert (H : forall k, (k <= n)%nat ->
    partial_sum (fun j => stage (fps_scale (bernstein_node_val fn n j) (bernstein_basis_fps n j)) x n) k
    == bernstein_poly_aux fn n k x).
  { induction k as [| k IH]; intro Hk; cbn [partial_sum bernstein_poly_aux].
    - destruct (bernstein_basis_fps_deg_and_stage n 0 Hk) as [_ Hst].
      assert (Hsc : stage (fps_scale (fn 0) (bernstein_basis_fps n 0)) x n
                    == fn 0 * stage (bernstein_basis_fps n 0) x n).
      { unfold stage. rewrite <- partial_sum_scale.
        apply partial_sum_ext_le. intros i _; unfold eval_terms, fps_scale; ring. }
      cbn [bernstein_node_val]. rewrite Hsc, Hst. reflexivity.
    - rewrite (IH ltac:(lia)). apply Qplus_comp; [reflexivity |].
      destruct (bernstein_basis_fps_deg_and_stage n (S k) Hk) as [_ Hst].
      cbn [bernstein_node_val].
      assert (Hsc : forall c, stage (fps_scale c (bernstein_basis_fps n (S k))) x n
                              == c * stage (bernstein_basis_fps n (S k)) x n).
      { intro c. unfold stage. rewrite <- partial_sum_scale.
        apply partial_sum_ext_le. intros i _; unfold eval_terms, fps_scale; ring. }
      rewrite Hsc, Hst. reflexivity. }
  exact (H n (le_n n)).
Qed.

(** ★★★ CONSTRUCTIVE BERNSTEIN-WEIERSTRASS UNIFORM APPROXIMATION THEOREM (0 axioms):
      Every f : BishopFun 0 1 (uniformly continuous, rational-valued at rational points) is
      uniformly approximated at the rational points of [0, 1]
      by the sequence of Element-polynomials bernstein_fps (bf_q f) n in FPS! *)
Theorem bernstein_weierstrass_uniform_0ax : forall (f : BishopFun 0 1) (eps : Q),
  0 < eps ->
  exists N : nat, (1 <= N)%nat /\
    forall n : nat, (N <= n)%nat ->
      is_polynomial (bernstein_fps (bf_q f) n) /\
      forall x : Q, 0 <= x -> x <= 1 ->
        Qabs (bernstein_poly (bf_q f) n x - bf_q f x) < eps /\
        Qabs (stage (bernstein_fps (bf_q f) n) x n - bf_q f x) < eps.
Proof.
  intros f eps Heps.
  destruct (bf_bounded f ltac:(lra)) as [M [HMpos HM]].
  assert (Heps2 : 0 < eps * (1 # 2)) by lra.
  set (delta := bf_mod f (eps * (1 # 2))).
  assert (Hdel : 0 < delta) by (apply bf_mod_pos; exact Heps2).
  assert (Hdd : 0 < delta * delta) by (apply Qmult_lt_0_compat; exact Hdel).
  assert (Hed : 0 < eps * (delta * delta)) by (apply Qmult_lt_0_compat; [exact Heps | exact Hdd]).
  destruct (archimedean_pos_nat M (eps * (delta * delta)) Hed) as [N0 [HN0_1 HN0]].
  exists N0. split; [exact HN0_1 |].
  intros n Hn. split; [apply bernstein_fps_is_polynomial |].
  intros x Hx0 Hx1.
  assert (Hn1 : (1 <= n)%nat) by lia.
  assert (Hqn_pos : 0 < qn n)
    by (unfold qn; change (0:Q) with (inject_Z 0); rewrite <- Zlt_Qlt; lia).
  assert (Hqn_ge : qn N0 <= qn n)
    by (unfold qn; rewrite <- Zle_Qle; lia).
  assert (HM_lt : M < qn n * (eps * (delta * delta))).
  { eapply Qlt_le_trans; [exact HN0 |].
    unfold qn. apply Qmult_le_compat_r; [exact Hqn_ge | lra]. }
  assert (Hnd_pos : 0 < (qn n * delta) * (qn n * delta)).
  { apply Qmult_lt_0_compat; apply Qmult_lt_0_compat; assumption. }
  (* Express B_n(f, x) - f(x) as a single weighted Bernstein sum *)
  assert (Hdiff_eq :
    bernstein_poly (bf_q f) n x - bf_q f x ==
    bernstein_weighted (fun k => bf_q f (qn k / qn n) - bf_q f x) n x).
  { rewrite (bernstein_poly_eq_weighted (bf_q f) n x (bf_q_wd f) Hn1).
    assert (Hconst : bf_q f x == bernstein_weighted (fun _ => bf_q f x * 1) n x).
    { rewrite bernstein_weighted_scale, bernstein_partition_of_unity_all; ring. }
    rewrite Hconst at 1. unfold bernstein_weighted.
    rewrite <- partial_sum_minus.
    apply partial_sum_ext_le. intros k _; ring. }
  (* Pointwise Chebyshev-modulus majorant for every k <= n *)
  set (C := 2 * M * / ((qn n * delta) * (qn n * delta))).
  assert (HC0 : 0 <= C)
    by (unfold C; apply Qmult_le_0_compat; [lra | apply Qlt_le_weak; apply Qinv_lt_0_compat; exact Hnd_pos]).
  assert (Hpt : forall k : nat, (k <= n)%nat ->
    Qabs (bf_q f (qn k / qn n) - bf_q f x)
    <= eps * (1 # 2) + C * ((qn k - qn n * x) * (qn k - qn n * x))).
  { intros k Hk.
    assert (Hk0 : 0 <= qn k / qn n).
    { apply Qle_shift_div_l; [exact Hqn_pos | unfold qn, Qle, inject_Z; simpl; lia]. }
    assert (Hk1 : qn k / qn n <= 1).
    { apply Qle_shift_div_r; [exact Hqn_pos | unfold qn; rewrite Qmult_1_l, <- Zle_Qle; lia]. }
    assert (Hsq_nn := Qsquare_nonneg (qn k - qn n * x)).
    destruct (Qlt_le_dec (Qabs (qn k / qn n - x)) delta) as [Hclose | Hfar].
    - pose proof (bf_uc f (eps * (1 # 2)) (qn k / qn n) x Heps2 Hk0 Hk1 Hx0 Hx1 Hclose) as Huc.
      assert (0 <= C * ((qn k - qn n * x) * (qn k - qn n * x)))
        by (apply Qmult_le_0_compat; assumption).
      lra.
    - (* Far nodes: |k - n x| >= n * delta, so (k - n x)^2 / (n * delta)^2 >= 1 *)
      assert (Hkn_ge : qn n * delta <= Qabs (qn k - qn n * x)).
      { assert (E : qn k - qn n * x == qn n * (qn k / qn n - x)) by (field; lra).
        rewrite (Qabs_wd _ _ E), Qabs_Qmult, (Qabs_pos (qn n)) by lra.
        apply Qmult_le_l_nonneg; [lra | exact Hfar]. }
      assert (Hsq_ge : (qn n * delta) * (qn n * delta)
                       <= (qn k - qn n * x) * (qn k - qn n * x)).
      { assert (Eabs : (qn k - qn n * x) * (qn k - qn n * x)
                       == Qabs (qn k - qn n * x) * Qabs (qn k - qn n * x)).
        { destruct (Qlt_le_dec (qn k - qn n * x) 0);
            [rewrite (Qabs_neg (qn k - qn n * x)) by lra
            |rewrite (Qabs_pos (qn k - qn n * x)) by lra]; ring. }
        rewrite Eabs.
        apply Qle_trans with ((qn n * delta) * Qabs (qn k - qn n * x)).
        - apply Qmult_le_l_nonneg; [apply Qmult_le_0_compat; lra | exact Hkn_ge].
        - apply Qmult_le_compat_r; [exact Hkn_ge | apply Qabs_nonneg]. }
      assert (H2M : Qabs (bf_q f (qn k / qn n) - bf_q f x) <= 2 * M).
      { assert (Esub : bf_q f (qn k / qn n) - bf_q f x == bf_q f (qn k / qn n) + - bf_q f x) by ring.
        rewrite (Qabs_wd _ _ Esub).
        eapply Qle_trans; [apply Qabs_triangle |].
        rewrite Qabs_opp.
        pose proof (HM (qn k / qn n) Hk0 Hk1); pose proof (HM x Hx0 Hx1); lra. }
      assert (HC_ge : 2 * M <= C * ((qn k - qn n * x) * (qn k - qn n * x))).
      { unfold C.
        assert (H1 : 1 <= / ((qn n * delta) * (qn n * delta))
                          * ((qn k - qn n * x) * (qn k - qn n * x))).
        { apply (Qmult_le_l _ _ ((qn n * delta) * (qn n * delta)) Hnd_pos).
          assert (E : ((qn n * delta) * (qn n * delta)) *
                      (/ ((qn n * delta) * (qn n * delta)) *
                       ((qn k - qn n * x) * (qn k - qn n * x)))
                      == (qn k - qn n * x) * (qn k - qn n * x)) by (field; lra).
          rewrite E. lra. }
        assert (E2 : 2 * M * (/ ((qn n * delta) * (qn n * delta)) *
                              ((qn k - qn n * x) * (qn k - qn n * x)))
                     == (2 * M * / ((qn n * delta) * (qn n * delta))) *
                        ((qn k - qn n * x) * (qn k - qn n * x))) by ring.
        rewrite <- E2.
        rewrite <- (Qmult_1_r (2 * M)) at 1.
        apply Qmult_le_l_nonneg; [lra | exact H1]. }
      lra. }
  (* Sum the pointwise bound against B_{n,k}(x) >= 0 *)
  assert (Hmain : Qabs (bernstein_poly (bf_q f) n x - bf_q f x) < eps).
  { rewrite (Qabs_wd _ _ Hdiff_eq).
    unfold bernstein_weighted at 1.
    eapply Qle_lt_trans; [apply partial_sum_abs_le |].
    eapply Qle_lt_trans with
      (bernstein_weighted (fun k => Qabs (bf_q f (qn k / qn n) - bf_q f x)) n x).
    - unfold bernstein_weighted. apply partial_sum_mono_le. intros k _.
      rewrite Qabs_Qmult, (Qabs_pos (bernstein_basis n k x) (bernstein_basis_nonneg n k x Hx0 Hx1)).
      apply Qle_refl.
    - eapply Qle_lt_trans.
      + apply (bernstein_weighted_mono _ _ n x Hx0 Hx1 Hpt).
      + rewrite bernstein_weighted_add.
        assert (E1 : bernstein_weighted (fun _ => eps * (1 # 2)) n x == eps * (1 # 2)).
        { rewrite (bernstein_weighted_ext _ (fun k => (eps * (1 # 2)) * 1) n x) by (intros; ring).
          rewrite bernstein_weighted_scale, bernstein_partition_of_unity_all; ring. }
        rewrite E1, bernstein_weighted_scale.
        pose proof (bernstein_variance_bound_all n x Hx0 Hx1) as Hvb.
        set (V := bernstein_weighted (fun k => (qn k - qn n * x) * (qn k - qn n * x)) n x) in *.
        assert (HCV : C * V < eps * (1 # 2)).
        { apply (Qmult_lt_l _ _ 4 ltac:(lra)).
          assert (E4 : 4 * (C * V) == C * (4 * V)) by ring.
          rewrite E4.
          eapply Qle_lt_trans.
          - apply Qmult_le_l_nonneg; [exact HC0 | exact Hvb].
          - unfold C.
            apply (Qmult_lt_r _ _ ((qn n * delta) * (qn n * delta)) Hnd_pos).
            assert (EL : 2 * M * / ((qn n * delta) * (qn n * delta)) * qn n
                         * ((qn n * delta) * (qn n * delta))
                         == 2 * M * qn n) by (field; lra).
            assert (ER : 4 * (eps * (1 # 2)) * ((qn n * delta) * (qn n * delta))
                         == 2 * qn n * (qn n * (eps * (delta * delta)))) by ring.
            rewrite EL, ER.
            assert (H2qn : 0 < 2 * qn n) by lra.
            assert (E2M : 2 * M * qn n == (2 * qn n) * M) by ring.
            rewrite E2M. apply Qmult_lt_l; [exact H2qn | exact HM_lt]. }
        lra. }
  split; [exact Hmain |].
  assert (Est : stage (bernstein_fps (bf_q f) n) x n - bf_q f x
                == bernstein_poly (bf_q f) n x - bf_q f x)
    by (rewrite bernstein_fps_stage_eq; reflexivity).
  rewrite (Qabs_wd _ _ Est). exact Hmain.
Qed.

Corollary bernstein_is_polynomial_approx_all : forall (f : BishopFun 0 1) (eps : Q),
  0 < eps ->
  exists N : nat, (1 <= N)%nat /\
    forall n : nat, (N <= n)%nat ->
      is_polynomial_approx (bernstein_poly (bf_q f) n) (bf_q f) eps.
Proof.
  intros f eps Heps.
  destruct (bernstein_weierstrass_uniform_0ax f eps Heps) as [N [HN1 HN]].
  exists N. split; [exact HN1 |].
  intros n Hn x Hx0 Hx1.
  apply Qlt_le_weak. exact (proj1 (proj2 (HN n Hn) x Hx0 Hx1)).
Qed.

Print Assumptions bf_eval_wd.
Print Assumptions bf_bounded.
Print Assumptions abs_half_not_differentiable_at_half.
Print Assumptions abs_half_not_power_series_on_unit_interval.
Print Assumptions bernstein_master_step.
Print Assumptions bernstein_partition_of_unity_all.
Print Assumptions bernstein_first_moment_all.
Print Assumptions bernstein_variance_identity_all.
Print Assumptions bernstein_fps_is_polynomial.
Print Assumptions bernstein_fps_stage_eq.
Print Assumptions bernstein_weierstrass_uniform_0ax.
