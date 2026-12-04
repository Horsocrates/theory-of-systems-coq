(** * ProcessTunnelingConnectedness.v — Three-Tier Process Connectedness
      and the Irrational Path-Tunneling Theorem over Q (Part V, Direction V-Б)

    Elements: rational parameters t in [0,1]; clamped quadratic path 2*(clamp01 t)^2;
              bisection Cauchy sequences t* : CauchySeq
    Roles:    Tier 1 (PathIn) = unguarded jump reachability;
              Tier 2 (LipPathIn over Q) = metric step reachability (tunnels across
                point punctures via irrational gaps like t = 1/sqrt(2), blocked only
                by positive-width rational gaps (u, v));
              Tier 3 (CauchySeq / RealPoint) = process-continuum connectedness
                (seals all irrational tunnels via ivt_cauchy_real!)
    Rules:    (1) Irrational tunneling: ([0,2] \cap Q) \setminus {1} IS globally
                  Lipschitz path-connected (is_lip_path_connected) because
                  2*t^2 = 1 has no solution in Q (no_rational_sqrt2);
              (2) Positive-width gap obstruction: any gap (u, v) with u < v blocks
                  every Lipschitz path from x <= u to y >= v;
              (3) Continuum sealing: for EVERY uniformly continuous gamma on [0,1]
                  with gamma(0) < p0 < gamma(1), there exists t* : CauchySeq in [0,1]
                  whose image gamma(t*_n) converges to p0!

    STATUS: 18 Qed, 0 Admitted, 0 axioms
    Author: Horsocrates | Date: December 2026
*)

From Stdlib Require Import QArith Qabs Qminmax ZArith Lia Lqa.
From ToS Require Import analysis.Sqrt2Irrational.
From ToS Require Import CauchyReal.
From ToS Require Import IVT_ERR.
From ToS Require Import IVT_CauchyReal.
From ToS Require Import process.ProcessCore.
From ToS Require Import process.ProcessTopConnected.

Open Scope Q_scope.

(* ===================================================================== *)
(*  Part I: Clamping to [0, 1] and Concatenation/Reversal of LipPathIn    *)
(* ===================================================================== *)

Definition clamp01 (t : Q) : Q :=
  Qmax 0 (Qmin 1 t).

Lemma clamp01_bounds : forall t : Q,
  0 <= clamp01 t /\ clamp01 t <= 1.
Proof.
  intro t. unfold clamp01.
  destruct (Q.min_spec 1 t) as [[H1 Hm] | [H1 Hm]]; rewrite Hm;
  destruct (Q.max_spec 0 1) as [[H2 Hx] | [H2 Hx]];
  destruct (Q.max_spec 0 t) as [[H3 Hy] | [H3 Hy]]; lra.
Qed.

Lemma clamp01_id : forall t : Q,
  0 <= t -> t <= 1 -> clamp01 t == t.
Proof.
  intros t Ht0 Ht1. unfold clamp01.
  destruct (Q.min_spec 1 t) as [[H1 Hm] | [H1 Hm]]; rewrite Hm.
  - assert (Ht1_eq : t == 1) by lra.
    destruct (Q.max_spec 0 1) as [[H2 Hx] | [H2 Hx]]; lra.
  - destruct (Q.max_spec 0 t) as [[H2 Hx] | [H2 Hx]]; lra.
Qed.

Lemma clamp01_nonexpansive : forall s t : Q,
  Qabs (clamp01 s - clamp01 t) <= Qabs (s - t).
Proof.
  intros s t. unfold clamp01.
  destruct (Q.min_spec 1 s) as [[Hs1 Ems] | [Hs1 Ems]]; rewrite Ems;
  destruct (Q.min_spec 1 t) as [[Ht1 Emt] | [Ht1 Emt]]; rewrite Emt;
  destruct (Q.max_spec 0 1) as [[_ Em01] | [Hbad _]]; try lra;
  try rewrite Em01;
  try (destruct (Q.max_spec 0 s) as [[Hs0 E0s] | [Hs0 E0s]]; rewrite E0s);
  try (destruct (Q.max_spec 0 t) as [[Ht0 E0t] | [Ht0 E0t]]; rewrite E0t);
  apply Qabs_Qle_condition; split;
  try (pose proof (Qle_Qabs (s - t)); pose proof (Qle_Qabs (- (s - t)));
       rewrite Qabs_opp in *; lra).
Qed.

Lemma lip_path_qeq_compat : forall gamma K s t,
  0 <= K ->
  (forall u v, Qabs (gamma u - gamma v) <= K * Qabs (u - v)) ->
  s == t -> gamma s == gamma t.
Proof.
  intros gamma K s t HK Hlip Hst.
  pose proof (Hlip s t) as HL.
  assert (Ez : s - t == 0) by lra.
  rewrite (Qabs_wd _ _ Ez) in HL.
  assert (Qabs 0 == 0) by (vm_compute; reflexivity).
  pose proof (Qabs_nonneg (gamma s - gamma t)).
  assert (Qabs (gamma s - gamma t) == 0) by nra.
  pose proof (Qle_Qabs (gamma s - gamma t)).
  pose proof (Qle_Qabs (- (gamma s - gamma t))).
  rewrite Qabs_opp in *. lra.
Qed.

(** Reversal of a Lipschitz path preserves LipPathIn! *)
Lemma reverse_lip_path : forall (S : Q -> Prop) gamma a b,
  LipPathIn S gamma a b ->
  LipPathIn S (fun t => gamma (1 - t)) b a.
Proof.
  intros S gamma a b [[Hg0 [Hg1 Hgin]] [K [HK Hlip]]].
  split.
  - unfold PathIn. split; [ | split ].
    + transitivity (gamma 1); [ apply (lip_path_qeq_compat gamma K _ _ HK Hlip); ring | exact Hg1 ].
    + transitivity (gamma 0); [ apply (lip_path_qeq_compat gamma K _ _ HK Hlip); ring | exact Hg0 ].
    + intros t Ht0 Ht1. apply Hgin; lra.
  - exists K. split; [ exact HK | ].
    intros s t.
    apply Qle_trans with (K * Qabs ((1 - s) - (1 - t))).
    + apply Hlip.
    + assert (Ed : (1 - s) - (1 - t) == - (s - t)) by ring.
      rewrite (Qabs_wd _ _ Ed), Qabs_opp. lra.
Qed.

(** Concatenation of two Lipschitz paths preserves LipPathIn (with constant 2*(K1+K2))! *)
Lemma concat_lip_paths : forall (S : Q -> Prop) g1 g2 a b c,
  LipPathIn S g1 a b ->
  LipPathIn S g2 b c ->
  exists g, LipPathIn S g a c.
Proof.
  intros S g1 g2 a b c
    [[Hg10 [Hg11 Hg1in]] [K1 [HK1 Hlip1]]]
    [[Hg20 [Hg21 Hg2in]] [K2 [HK2 Hlip2]]].
  set (g := fun t =>
    if Qlt_le_dec (clamp01 t) (1 # 2)
    then g1 (2 * clamp01 t)
    else g2 (2 * clamp01 t - 1)).
  exists g. split.
  - unfold PathIn, g. split; [ | split ].
    + assert (Hc0 : clamp01 0 == 0) by (apply clamp01_id; lra).
      destruct (Qlt_le_dec (clamp01 0) (1 # 2)) as [Hlt | Hge]; [ | lra ].
      transitivity (g1 0); [ | exact Hg10 ].
      apply (lip_path_qeq_compat g1 K1 _ _ HK1 Hlip1). lra.
    + assert (Hc1 : clamp01 1 == 1) by (apply clamp01_id; lra).
      destruct (Qlt_le_dec (clamp01 1) (1 # 2)) as [Hlt | Hge]; [ lra | ].
      transitivity (g2 1); [ | exact Hg21 ].
      apply (lip_path_qeq_compat g2 K2 _ _ HK2 Hlip2). lra.
    + intros t Ht0 Ht1.
      destruct (clamp01_bounds t) as [Hb0 Hb1].
      destruct (Qlt_le_dec (clamp01 t) (1 # 2)) as [Hlt | Hge].
      * apply Hg1in; lra.
      * apply Hg2in; lra.
  - set (K := 2 * (K1 + K2)).
    exists K. split; [ unfold K; lra | ].
    assert (Hhalf_match : g1 1 == g2 0) by lra.
    assert (Hunit : forall u v : Q,
      0 <= u -> u <= 1 -> 0 <= v -> v <= 1 ->
      Qabs ((if Qlt_le_dec u (1 # 2) then g1 (2 * u) else g2 (2 * u - 1)) -
            (if Qlt_le_dec v (1 # 2) then g1 (2 * v) else g2 (2 * v - 1)))
      <= K * Qabs (u - v)).
    { intros u v Hu0 Hu1 Hv0 Hv1.
      destruct (Qlt_le_dec u (1 # 2)) as [Hu | Hu];
      destruct (Qlt_le_dec v (1 # 2)) as [Hv | Hv].
      - apply Qle_trans with (K1 * Qabs (2 * u - 2 * v)); [ apply Hlip1 | ].
        assert (E : 2 * u - 2 * v == 2 * (u - v)) by ring.
        rewrite (Qabs_wd _ _ E), Qabs_Qmult.
        assert (Qabs 2 == 2) by (vm_compute; reflexivity).
        pose proof (Qabs_nonneg (u - v)). unfold K; nra.
      - (* u < 1/2 <= v: bridge through midpoint 1/2 where g1(1) == g2(0)! *)
        assert (Hbr : g1 (2 * u) - g2 (2 * v - 1) ==
                      (g1 (2 * u) - g1 1) + (g2 0 - g2 (2 * v - 1))) by lra.
        rewrite (Qabs_wd _ _ Hbr).
        apply Qle_trans with (Qabs (g1 (2 * u) - g1 1) + Qabs (g2 0 - g2 (2 * v - 1)));
          [ apply Qabs_triangle | ].
        pose proof (Hlip1 (2 * u) 1) as H1.
        pose proof (Hlip2 0 (2 * v - 1)) as H2.
        assert (Eu : Qabs (2 * u - 1) == 1 - 2 * u)
          by (rewrite Qabs_neg by lra; ring).
        assert (Ev : Qabs (0 - (2 * v - 1)) == 2 * v - 1)
          by (rewrite Qabs_neg by lra; ring).
        assert (Euv : Qabs (u - v) == v - u)
          by (rewrite Qabs_neg by lra; ring).
        unfold K; nra.
      - (* v < 1/2 <= u: symmetric bridge through 1/2 *)
        assert (Hbr : g2 (2 * u - 1) - g1 (2 * v) ==
                      (g2 (2 * u - 1) - g2 0) + (g1 1 - g1 (2 * v))) by lra.
        rewrite (Qabs_wd _ _ Hbr).
        apply Qle_trans with (Qabs (g2 (2 * u - 1) - g2 0) + Qabs (g1 1 - g1 (2 * v)));
          [ apply Qabs_triangle | ].
        pose proof (Hlip2 (2 * u - 1) 0) as H1.
        pose proof (Hlip1 1 (2 * v)) as H2.
        assert (Eu : Qabs ((2 * u - 1) - 0) == 2 * u - 1)
          by (rewrite Qabs_pos by lra; ring).
        assert (Ev : Qabs (1 - 2 * v) == 1 - 2 * v)
          by (rewrite Qabs_pos by lra; ring).
        assert (Euv : Qabs (u - v) == u - v)
          by (rewrite Qabs_pos by lra; ring).
        unfold K; nra.
      - apply Qle_trans with (K2 * Qabs ((2 * u - 1) - (2 * v - 1))); [ apply Hlip2 | ].
        assert (E : (2 * u - 1) - (2 * v - 1) == 2 * (u - v)) by ring.
        rewrite (Qabs_wd _ _ E), Qabs_Qmult.
        assert (Qabs 2 == 2) by (vm_compute; reflexivity).
        pose proof (Qabs_nonneg (u - v)). unfold K; nra. }
    intros s t. unfold g.
    destruct (clamp01_bounds s) as [Hs0 Hs1].
    destruct (clamp01_bounds t) as [Ht0 Ht1].
    apply Qle_trans with (K * Qabs (clamp01 s - clamp01 t)).
    + apply Hunit; assumption.
    + pose proof (clamp01_nonexpansive s t). unfold K; nra.
Qed.

(* ===================================================================== *)
(*  Part II: Irrational Tunneling Across ([0, 2] \cap Q) \setminus {1}   *)
(* ===================================================================== *)

Definition punctured_02 (x : Q) : Prop :=
  0 <= x /\ x <= 2 /\ ~ (x == 1).

(** Clamped quadratic path gamma(t) = 2 * (clamp01 t)^2:
    globally 4-Lipschitz on Q, goes from 0 to 2, and NEVER hits 1 in Q! *)
Definition tunnel_path (t : Q) : Q :=
  2 * clamp01 t * clamp01 t.

Lemma tunnel_path_never_one : forall t : Q,
  ~ (tunnel_path t == 1).
Proof.
  intros t H1. unfold tunnel_path in H1.
  destruct (Qeq_dec (clamp01 t) 0) as [Hz | Hnz].
  - assert (2 * clamp01 t * clamp01 t == 0) by (rewrite Hz; ring). lra.
  - apply (no_rational_sqrt2 (1 / clamp01 t)).
    assert (Hsq : (1 / clamp01 t) * (1 / clamp01 t) == 1 / (clamp01 t * clamp01 t))
      by (field; exact Hnz).
    rewrite Hsq.
    assert (Hc2 : clamp01 t * clamp01 t == 1 # 2) by lra.
    rewrite Hc2. vm_compute. reflexivity.
Qed.

Lemma tunnel_path_lipschitz_4 : forall s t : Q,
  Qabs (tunnel_path s - tunnel_path t) <= 4 * Qabs (s - t).
Proof.
  intros s t. unfold tunnel_path.
  destruct (clamp01_bounds s) as [Hs0 Hs1].
  destruct (clamp01_bounds t) as [Ht0 Ht1].
  assert (Hfac : 2 * clamp01 s * clamp01 s - 2 * clamp01 t * clamp01 t ==
                 2 * (clamp01 s + clamp01 t) * (clamp01 s - clamp01 t)) by ring.
  rewrite (Qabs_wd _ _ Hfac), Qabs_Qmult.
  assert (Hsum_le : Qabs (2 * (clamp01 s + clamp01 t)) <= 4).
  { rewrite Qabs_pos by lra. lra. }
  pose proof (clamp01_nonexpansive s t).
  pose proof (Qabs_nonneg (clamp01 s - clamp01 t)).
  nra.
Qed.

(** ★ IRRATIONAL TUNNELING CORE: 0 and 2 are Lipschitz-path-connected in ([0,2]\cap Q)\{1}! *)
Theorem lipschitz_irrational_tunneling_0_to_2 :
  LipPathIn punctured_02 tunnel_path 0 2.
Proof.
  split.
  - unfold PathIn, punctured_02. split; [ | split ].
    + unfold tunnel_path. rewrite (clamp01_id 0 ltac:(lra) ltac:(lra)). ring.
    + unfold tunnel_path. rewrite (clamp01_id 1 ltac:(lra) ltac:(lra)). ring.
    + intros t Ht0 Ht1.
      destruct (clamp01_bounds t) as [Hc0 Hc1].
      split; [ unfold tunnel_path; nra | split; [ unfold tunnel_path; nra | ] ].
      apply tunnel_path_never_one.
  - exists 4. split; [ lra | apply tunnel_path_lipschitz_4 ].
Qed.

Lemma linear_lip_in_punctured_left : forall a b,
  0 <= a -> a < 1 -> 0 <= b -> b < 1 ->
  LipPathIn punctured_02 (fun t => linear_path a b (clamp01 t)) a b.
Proof.
  intros a b Ha0 Ha1 Hb0 Hb1.
  split.
  - unfold PathIn, punctured_02, linear_path. split; [ | split ].
    + rewrite (clamp01_id 0 ltac:(lra) ltac:(lra)). ring.
    + rewrite (clamp01_id 1 ltac:(lra) ltac:(lra)). ring.
    + intros t Ht0 Ht1.
      destruct (clamp01_bounds t) as [Hc0 Hc1].
      assert (0 <= (1 - clamp01 t) * a + clamp01 t * b) by nra.
      assert (Hlt1 : a + clamp01 t * (b - a) < 1).
      { destruct (Qlt_le_dec (clamp01 t) (1 # 2)); nra. }
      split; [ lra | split; [ lra | lra ] ].
  - exists (Qabs (b - a)). split; [ apply Qabs_nonneg | ].
    intros s t. rewrite linear_path_lipschitz.
    pose proof (clamp01_nonexpansive s t).
    pose proof (Qabs_nonneg (b - a)). nra.
Qed.

Lemma linear_lip_in_punctured_right : forall a b,
  1 < a -> a <= 2 -> 1 < b -> b <= 2 ->
  LipPathIn punctured_02 (fun t => linear_path a b (clamp01 t)) a b.
Proof.
  intros a b Ha1 Ha2 Hb1 Hb2.
  split.
  - unfold PathIn, punctured_02, linear_path. split; [ | split ].
    + rewrite (clamp01_id 0 ltac:(lra) ltac:(lra)). ring.
    + rewrite (clamp01_id 1 ltac:(lra) ltac:(lra)). ring.
    + intros t Ht0 Ht1.
      destruct (clamp01_bounds t) as [Hc0 Hc1].
      assert (Hgt1 : 1 < a + clamp01 t * (b - a)).
      { destruct (Qlt_le_dec (clamp01 t) (1 # 2)); nra. }
      assert ((1 - clamp01 t) * a + clamp01 t * b <= 2 * (1 - clamp01 t) + 2 * clamp01 t) by nra.
      split; [ lra | split; [ lra | lra ] ].
  - exists (Qabs (b - a)). split; [ apply Qabs_nonneg | ].
    intros s t. rewrite linear_path_lipschitz.
    pose proof (clamp01_nonexpansive s t).
    pose proof (Qabs_nonneg (b - a)). nra.
Qed.

(** ★★ THEOREM 1: GLOBAL LIPSCHITZ PATH-CONNECTEDNESS OF PUNCTURED [0,2] OVER Q!
    Every pair of points in ([0, 2] \cap Q) \setminus {1} is joined by a global
    Lipschitz path inside ([0, 2] \cap Q) \setminus {1}! *)
Theorem punctured_interval_lip_connected :
  is_lip_path_connected punctured_02.
Proof.
  intros a b [Ha0 [Ha2 Ha1]] [Hb0 [Hb2 Hb1]].
  assert (a < 1 \/ 1 < a) as [Hal | Har] by lra;
  assert (b < 1 \/ 1 < b) as [Hbl | Hbr] by lra.
  - exists (fun t => linear_path a b (clamp01 t)).
    apply linear_lip_in_punctured_left; assumption.
  - (* a in [0, 1), b in (1, 2]: route a -> 0 -> 2 -> b! *)
    pose proof (linear_lip_in_punctured_left a 0 Ha0 Hal ltac:(lra) ltac:(lra)) as Hp1.
    pose proof lipschitz_irrational_tunneling_0_to_2 as Hp2.
    pose proof (linear_lip_in_punctured_right 2 b ltac:(lra) ltac:(lra) Hbr Hb2) as Hp3.
    destruct (concat_lip_paths punctured_02 _ _ a 0 2 Hp1 Hp2) as [g12 Hg12].
    exact (concat_lip_paths punctured_02 _ _ a 2 b Hg12 Hp3).
  - (* a in (1, 2], b in [0, 1): route a -> 2 -> 0 -> b via reversed tunnel! *)
    pose proof (linear_lip_in_punctured_right a 2 Har Ha2 ltac:(lra) ltac:(lra)) as Hp1.
    pose proof (reverse_lip_path punctured_02 tunnel_path 0 2
                  lipschitz_irrational_tunneling_0_to_2) as Hp2.
    pose proof (linear_lip_in_punctured_left 0 b ltac:(lra) ltac:(lra) Hb0 Hbl) as Hp3.
    destruct (concat_lip_paths punctured_02 _ _ a 2 0 Hp1 Hp2) as [g12 Hg12].
    exact (concat_lip_paths punctured_02 _ _ a 0 b Hg12 Hp3).
  - exists (fun t => linear_path a b (clamp01 t)).
    apply linear_lip_in_punctured_right; assumption.
Qed.

(* ===================================================================== *)
(*  Part III: Positive-Width Rational Gap Obstruction                    *)
(* ===================================================================== *)

Lemma lip_trapped_below_gap : forall (g : Q -> Q) (u v K : Q) (n : nat),
  u < v -> 0 <= K ->
  K < (v - u) * inject_Z (Z.of_nat (S n)) ->
  (forall s t : Q, Qabs (g s - g t) <= K * Qabs (s - t)) ->
  (forall t, 0 <= t -> t <= 1 -> g t <= u \/ v <= g t) ->
  g 0 <= u ->
  forall k : nat, (k <= S n)%nat ->
    g (inject_Z (Z.of_nat k) / inject_Z (Z.of_nat (S n))) <= u.
Proof.
  intros g u v K n Huv HK HKn Hlip Hsep Hg0 k.
  assert (HN : 0 < inject_Z (Z.of_nat (S n))) by (unfold Qlt, inject_Z; simpl; lia).
  induction k as [| k' IH]; intro Hk.
  - assert (Ez : inject_Z (Z.of_nat 0) / inject_Z (Z.of_nat (S n)) == 0).
    { change (inject_Z (Z.of_nat 0)) with 0. unfold Qdiv; ring. }
    pose proof (lip_path_qeq_compat g K _ _ HK Hlip Ez). lra.
  - specialize (IH ltac:(lia)).
    set (tk := inject_Z (Z.of_nat k') / inject_Z (Z.of_nat (S n))) in *.
    set (tk1 := inject_Z (Z.of_nat (S k')) / inject_Z (Z.of_nat (S n))).
    assert (Hstep : tk1 - tk == 1 / inject_Z (Z.of_nat (S n))).
    { unfold tk1, tk. replace (Z.of_nat (S k')) with (Z.of_nat k' + 1)%Z by lia.
      rewrite inject_Z_plus. field; lra. }
    assert (Hpos1 : 0 < 1 / inject_Z (Z.of_nat (S n))).
    { unfold Qdiv. apply Qmult_lt_0_compat; [ lra | apply Qinv_lt_0_compat; lra ]. }
    assert (Htk1_bounds : 0 <= tk1 /\ tk1 <= 1).
    { unfold tk1. split.
      - unfold Qdiv. apply Qmult_le_0_compat;
          [ unfold Qle, inject_Z; simpl; lia | apply Qlt_le_weak, Qinv_lt_0_compat; exact HN ].
      - apply Qmult_le_l with (z := inject_Z (Z.of_nat (S n))); [ exact HN | ].
        assert (inject_Z (Z.of_nat (S n)) * (inject_Z (Z.of_nat (S k')) / inject_Z (Z.of_nat (S n))) ==
                inject_Z (Z.of_nat (S k'))) by (field; lra).
        assert (inject_Z (Z.of_nat (S k')) <= inject_Z (Z.of_nat (S n))).
        { assert (Hz : (Z.of_nat (S k') <= Z.of_nat (S n))%Z) by lia.
          revert Hz. generalize (Z.of_nat (S k')) (Z.of_nat (S n)); intros x0 y0 Hxy;
            unfold Qle, inject_Z; simpl; lia. }
        lra. }
    destruct (Hsep tk1 (proj1 Htk1_bounds) (proj2 Htk1_bounds)) as [Hle_u | Hge_v];
      [ exact Hle_u | exfalso ].
    pose proof (Hlip tk1 tk) as HL.
    rewrite (Qabs_wd _ _ Hstep), (Qabs_pos (1 / inject_Z (Z.of_nat (S n)))) in HL by lra.
    assert (Hjump : v - u <= Qabs (g tk1 - g tk)).
    { rewrite Qabs_pos by lra. lra. }
    assert (Hsmall : K * (1 / inject_Z (Z.of_nat (S n))) < v - u).
    { apply Qmult_lt_l with (z := inject_Z (Z.of_nat (S n))); [ exact HN | ].
      assert (inject_Z (Z.of_nat (S n)) * (K * (1 / inject_Z (Z.of_nat (S n)))) == K)
        by (field; lra).
      assert (inject_Z (Z.of_nat (S n)) * (v - u) == (v - u) * inject_Z (Z.of_nat (S n)))
        by ring.
      lra. }
    lra.
Qed.

(** ★★ THEOREM 2: POSITIVE-WIDTH RATIONAL GAPS BLOCK ALL LIPSCHITZ PATHS!
    Whenever u < v, NO Lipschitz path can travel from a <= u to b >= v inside
    {x : Q | x <= u \/ v <= x}! *)
Theorem interval_gap_blocks_lip_path : forall (u v a b : Q) (gamma : Q -> Q),
  u < v -> a <= u -> v <= b ->
  ~ LipPathIn (fun x => x <= u \/ v <= x) gamma a b.
Proof.
  intros u v a b gamma Huv Hau Hvb [[Hg0 [Hg1 Hsep]] [K [HK Hlip]]].
  assert (Hpos_gap : 0 < v - u) by lra.
  destruct (archimedean_witness (K + 1) (v - u) ltac:(lra) Hpos_gap) as [N HN].
  specialize (HN N ltac:(lia)).
  assert (HN1 : 0 < inject_Z (Z.of_nat (S N))) by (unfold Qlt, inject_Z; simpl; lia).
  assert (Heq_SN : inject_Z (Z.of_nat N) + 1 == inject_Z (Z.of_nat (S N))).
  { replace (Z.of_nat (S N)) with (Z.of_nat N + 1)%Z by lia.
    rewrite inject_Z_plus. reflexivity. }
  assert (HK_lt : K < (v - u) * inject_Z (Z.of_nat (S N))).
  { apply Qmult_lt_l with (z := / (inject_Z (Z.of_nat N) + 1)).
    - apply Qinv_lt_0_compat; lra.
    - assert (/ (inject_Z (Z.of_nat N) + 1) * ((v - u) * inject_Z (Z.of_nat (S N))) == v - u)
        by (rewrite <- Heq_SN; field; lra).
      assert (/ (inject_Z (Z.of_nat N) + 1) * K < / (inject_Z (Z.of_nat N) + 1) * (K + 1)).
      { apply Qmult_lt_l with (z := inject_Z (Z.of_nat N) + 1); [ lra | ].
        assert ((inject_Z (Z.of_nat N) + 1) * (/ (inject_Z (Z.of_nat N) + 1) * K) == K)
          by (field; lra).
        assert ((inject_Z (Z.of_nat N) + 1) * (/ (inject_Z (Z.of_nat N) + 1) * (K + 1)) == K + 1)
          by (field; lra).
        lra. }
      assert (/ (inject_Z (Z.of_nat N) + 1) * (K + 1) == (K + 1) * / (inject_Z (Z.of_nat N) + 1))
        by ring.
      lra. }
  pose proof (lip_trapped_below_gap gamma u v K N Huv HK HK_lt Hlip Hsep ltac:(lra) (S N) ltac:(lia))
    as Hend.
  assert (E1 : inject_Z (Z.of_nat (S N)) / inject_Z (Z.of_nat (S N)) == 1) by (field; lra).
  pose proof (lip_path_qeq_compat gamma K _ _ HK Hlip E1) as Hg_end.
  lra.
Qed.

(* ===================================================================== *)
(*  Part IV: CauchyReal Completion Seals Point Punctures (Tier 3)         *)
(* ===================================================================== *)

(** ★★ THEOREM 3: CAUCHY-REAL CONTINUUM SEALS EVERY POINT PUNCTURE!
    If gamma : Q -> Q is uniformly continuous on [0, 1] and gamma(0) < p0 < gamma(1),
    then there exists a Cauchy real parameter t* : CauchySeq in [0, 1] along which
    gamma(t*_n) converges to the puncture p0! *)
Theorem cauchy_real_puncture_seals_path : forall (gamma : Q -> Q) (p0 : Q),
  uniformly_continuous_on gamma 0 1 ->
  gamma 0 < p0 -> p0 < gamma 1 ->
  exists t_star : CauchySeq,
    (forall n : nat, 0 <= cs_seq t_star n /\ cs_seq t_star n <= 1) /\
    (forall eps : Q, 0 < eps ->
      exists N : nat, forall n : nat, (N <= n)%nat ->
        Qabs (gamma (cs_seq t_star n) - p0) < eps).
Proof.
  intros gamma p0 Huc Hg0 Hg1.
  set (shifted := fun t : Q => gamma t - p0).
  assert (Huc_sh : uniformly_continuous_on shifted 0 1).
  { intros eps Heps.
    destruct (Huc eps Heps) as [delta [Hd Hmod]].
    exists delta. split; [ exact Hd | ].
    intros x y Hx Hy Hxy. unfold shifted.
    assert (Ed : (gamma x - p0) - (gamma y - p0) == gamma x - gamma y) by ring.
    rewrite (Qabs_wd _ _ Ed).
    apply Hmod; assumption. }
  assert (H0 : shifted 0 < 0) by (unfold shifted; lra).
  assert (H1 : shifted 1 > 0) by (unfold shifted; lra).
  destruct (ivt_cauchy_real shifted 0 1 ltac:(lra) Huc_sh H0 H1)
    as [t_star [Hbounds Hconv]].
  exists t_star. split; [ exact Hbounds | exact Hconv ].
Qed.

Lemma lip_implies_ivt_ucont : forall (gamma : Q -> Q) (K : Q),
  0 <= K ->
  (forall s t : Q, Qabs (gamma s - gamma t) <= K * Qabs (s - t)) ->
  uniformly_continuous_on gamma 0 1.
Proof.
  intros gamma K HK Hlip eps Heps.
  exists (eps / (K + 1)).
  assert (Hd : 0 < eps / (K + 1)).
  { unfold Qdiv. apply Qmult_lt_0_compat; [ lra | apply Qinv_lt_0_compat; lra ]. }
  split; [ exact Hd | ].
  intros x y _ _ Hxy.
  pose proof (Hlip x y).
  pose proof (Qabs_nonneg (x - y)).
  assert ((K + 1) * (eps / (K + 1)) == eps) by (field; lra).
  nra.
Qed.

(** Explicit witness on tunnel_path: over Q it never hits 1, yet over CauchySeq
    there exists t* in [0, 1] where tunnel_path(t*_n) -> 1! *)
Corollary tunnel_path_sealed_in_cauchy_reals :
  (forall t : Q, ~ (tunnel_path t == 1)) /\
  exists t_star : CauchySeq,
    (forall n : nat, 0 <= cs_seq t_star n /\ cs_seq t_star n <= 1) /\
    (forall eps : Q, 0 < eps ->
      exists N : nat, forall n : nat, (N <= n)%nat ->
        Qabs (tunnel_path (cs_seq t_star n) - 1) < eps).
Proof.
  split; [ exact tunnel_path_never_one | ].
  apply cauchy_real_puncture_seals_path.
  - apply (lip_implies_ivt_ucont tunnel_path 4 ltac:(lra) tunnel_path_lipschitz_4).
  - assert (tunnel_path 0 == 0) by (vm_compute; reflexivity). lra.
  - assert (tunnel_path 1 == 2) by (vm_compute; reflexivity). lra.
Qed.

(** ★★ THREE-TIER PROCESS CONNECTEDNESS CLASSIFICATION CAPSTONE (0 axioms): *)
Theorem three_tier_process_connectedness :
  (* Tier 1: Unguarded PathIn connects even {0, 1} *)
  is_path_connected (fun x => x == 0 \/ x == 1) /\
  (* Tier 2a: Global Lipschitz paths over Q connect punctured [0, 2] \setminus {1} *)
  is_lip_path_connected punctured_02 /\
  (* Tier 2b: Positive-width gaps (u, v) block ALL Lipschitz paths *)
  (forall u v a b gamma, u < v -> a <= u -> v <= b ->
     ~ LipPathIn (fun x => x <= u \/ v <= x) gamma a b) /\
  (* Tier 3: CauchyReal continuum seals even single-point punctures *)
  (forall gamma p0, uniformly_continuous_on gamma 0 1 ->
     gamma 0 < p0 -> p0 < gamma 1 ->
     exists t_star : CauchySeq,
       (forall n, 0 <= cs_seq t_star n /\ cs_seq t_star n <= 1) /\
       forall eps, 0 < eps -> exists N, forall n, (N <= n)%nat ->
         Qabs (gamma (cs_seq t_star n) - p0) < eps).
Proof.
  split; [ apply any_set_path_connected | ].
  split; [ exact punctured_interval_lip_connected | ].
  split; [ exact interval_gap_blocks_lip_path | ].
  exact cauchy_real_puncture_seals_path.
Qed.

