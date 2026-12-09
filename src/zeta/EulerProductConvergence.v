(** * EulerProductConvergence.v — Two-Sided Stage Error & Cauchy-Real Equality zeta(k) == prod_p (1 - p^-k)^-1
    Elements: truncated geometric prime factors [geom_factor k p D];
              D-bounded ps-smooth numbers [smooth_numbers ps D];
              [zeta_partial k N], [euler_partial k B], [zeta_real k Hk], [euler_real k Hk].
    Roles:    [smooth_numbers] -> multiplicative expansion of truncated Euler products;
              [euclid_lemma]   -> guarantees NoDup of smooth numbers (unique factorization);
              [euler_modulus]  -> explicit stage witness for co-Cauchy convergence.
    Rules:    wsum(smooth_numbers ps D) == prod_{p in ps} sum_{j=0}^D p^{-jk};
              NoDup(smooth_numbers ps D) forces prod_geom <= zeta_partial k M < zeta_partial k N + 1/(N+1);
              Bernoulli defect bound with D = N + 2 yields the two-sided explicit stage inequality
              0 <= euler_partial k (N + 1) - zeta_partial k N < 2 / (N + 1) for all k >= 2;
              hence cauchy_equiv (zeta_real k Hk) (euler_real k Hk) with 0 axioms.
    Status:   complete, constructive, 0 axioms, 0 Admitted. Closes the opposite-direction
              Euler-zeta horizon documented in EulerSumProduct.v and Chapter 13.3.

    STATUS: 34 Qed, 0 Admitted, 0 axioms
    Author: Horsocrates | Date: December 2026
*)

From Stdlib Require Import QArith.
From Stdlib Require Import Qabs.
From Stdlib Require Import Lqa.
From Stdlib Require Import Lia.
From Stdlib Require Import ZArith.
From Stdlib Require Import PeanoNat.
From Stdlib Require Import Arith.
From Stdlib Require Import List.
Import ListNotations.

From ToS Require Import CauchyReal.
From ToS Require Import SeriesConvergence.
From ToS Require Import stdlib.Primes.
From ToS Require Import numbertheory.PrimeFactorization.
From ToS Require Import numbertheory.PrimeCounting.
From ToS Require Import numbertheory.PrimesAsAlgorithm.
From ToS Require Import numbertheory.MangoldtIdentity.
From ToS Require Import zeta.ZetaProcess.
From ToS Require Import zeta.EulerProduct.
From ToS Require Import zeta.EulerExtension.
From ToS Require Import zeta.EulerSumProduct.

Open Scope Q_scope.

(* ========================================================================= *)
(*  PART I: COMBINATORICS OF DISJOINT FLAT_MAP & SMOOTH NUMBERS              *)
(* ========================================================================= *)

Lemma NoDup_app_disjoint {A : Type} : forall (l1 l2 : list A),
  NoDup l1 -> NoDup l2 ->
  (forall z, In z l1 -> In z l2 -> False) ->
  NoDup (l1 ++ l2).
Proof.
  intros l1 l2 H1 H2 Hdisj.
  induction H1 as [|x l1 Hnin H1 IH]; simpl; [exact H2|].
  constructor.
  - intro Hin. apply in_app_or in Hin.
    destruct Hin as [Hin | Hin]; [exact (Hnin Hin) | exact (Hdisj x (or_introl eq_refl) Hin)].
  - apply IH. intros z Hz1 Hz2. exact (Hdisj z (or_intror Hz1) Hz2).
Qed.

Lemma NoDup_flat_map_disjoint {A B : Type} :
  forall (f : A -> list B) (xs : list A),
    NoDup xs ->
    (forall x, In x xs -> NoDup (f x)) ->
    (forall x y z, In x xs -> In y xs -> x <> y -> In z (f x) -> In z (f y) -> False) ->
    NoDup (flat_map f xs).
Proof.
  intros f xs Hnd.
  induction Hnd as [|x xs Hnin Hnd IH]; intros Hfib Hdisj; simpl.
  - constructor.
  - apply NoDup_app_disjoint.
    + apply Hfib. left. reflexivity.
    + apply IH.
      * intros y Hy. apply Hfib. right. exact Hy.
      * intros y1 y2 z Hy1 Hy2 Hne Hz1 Hz2.
        exact (Hdisj y1 y2 z (or_intror Hy1) (or_intror Hy2) Hne Hz1 Hz2).
    + intros z Hzx Hzrest.
      apply in_flat_map in Hzrest. destruct Hzrest as [y [Hy Hzy]].
      assert (Hne : x <> y) by (intro Heq; subst y; exact (Hnin Hy)).
      exact (Hdisj x y z (or_introl eq_refl) (or_intror Hy) Hne Hzx Hzy).
Qed.

Lemma NoDup_map_mul_pos : forall (c : nat) (l : list nat),
  (1 <= c)%nat -> NoDup l -> NoDup (map (Nat.mul c) l).
Proof.
  intros c l Hc Hnd. induction Hnd as [|x l Hnin Hnd IH]; simpl.
  - constructor.
  - constructor.
    + intro Hin. apply in_map_iff in Hin. destruct Hin as [y [Heq Hy]].
      assert (x = y) by nia. subst y. exact (Hnin Hy).
    + exact IH.
Qed.

(** D-bounded ps-smooth numbers: products prod_{i} p_i^{e_i} with 0 <= e_i <= D. *)
Fixpoint smooth_numbers (ps : list nat) (D : nat) : list nat :=
  match ps with
  | [] => [1%nat]
  | p :: ps' =>
      flat_map (fun j => map (Nat.mul (p ^ j)%nat) (smooth_numbers ps' D))
               (seq 0 (S D))
  end.

Lemma smooth_numbers_pos : forall (ps : list nat) (D m : nat),
  (forall p, In p ps -> (1 <= p)%nat) ->
  In m (smooth_numbers ps D) -> (1 <= m)%nat.
Proof.
  induction ps as [|p ps IH]; intros D m Hall Hin.
  - simpl in Hin. destruct Hin as [<- | []]; lia.
  - change (smooth_numbers (p :: ps) D)
      with (flat_map (fun j => map (Nat.mul (p ^ j)%nat) (smooth_numbers ps D)) (seq 0 (S D))) in Hin.
    apply in_flat_map in Hin. destruct Hin as [j [Hj Hmap]].
    apply in_map_iff in Hmap. destruct Hmap as [m' [<- Hm']].
    assert (Hp1 : (1 <= p)%nat) by (apply Hall; left; reflexivity).
    assert (Hpj : (1 <= p ^ j)%nat) by (apply pow_ge_1; exact Hp1).
    assert (Hm'1 : (1 <= m')%nat)
      by (apply (IH D m'); [intros q Hq; apply Hall; right; exact Hq | exact Hm']).
    remember (p ^ j)%nat as pj. nia.
Qed.

Lemma smooth_numbers_upper : forall (ps : list nat) (B D m : nat),
  (1 <= B)%nat ->
  (forall p, In p ps -> (p <= B)%nat) ->
  In m (smooth_numbers ps D) ->
  (m <= (B ^ D) ^ length ps)%nat.
Proof.
  induction ps as [|p ps IH]; intros B D m HB Hall Hin.
  - simpl in Hin. destruct Hin as [<- | []]. simpl. lia.
  - simpl length. rewrite Nat.pow_succ_r'.
    change (smooth_numbers (p :: ps) D)
      with (flat_map (fun j => map (Nat.mul (p ^ j)%nat) (smooth_numbers ps D)) (seq 0 (S D))) in Hin.
    apply in_flat_map in Hin. destruct Hin as [j [Hj Hmap]].
    apply in_seq in Hj.
    apply in_map_iff in Hmap. destruct Hmap as [m' [<- Hm']].
    apply Nat.mul_le_mono.
    + assert (HpB : (p <= B)%nat) by (apply Hall; left; reflexivity).
      apply Nat.le_trans with (B ^ j)%nat.
      * apply Nat.pow_le_mono_l. exact HpB.
      * apply Nat.pow_le_mono_r; lia.
    + apply IH; [exact HB | intros q Hq; apply Hall; right; exact Hq | exact Hm'].
Qed.

(** Euclid's lemma excludes foreign prime divisors from smooth_numbers. *)
Lemma smooth_numbers_not_div : forall (ps : list nat) (D q m : nat),
  Forall is_prime ps ->
  is_prime q ->
  ~ In q ps ->
  In m (smooth_numbers ps D) ->
  ~ divides q m.
Proof.
  intros ps D q m Hall. revert m.
  induction Hall as [|p ps Hp Hall IH]; intros m Hq Hnin Hin Hdiv.
  - simpl in Hin. destruct Hin as [<- | []].
    apply divides_le in Hdiv; [destruct Hq; lia | lia].
  - change (smooth_numbers (p :: ps) D)
      with (flat_map (fun j => map (Nat.mul (p ^ j)%nat) (smooth_numbers ps D)) (seq 0 (S D))) in Hin.
    apply in_flat_map in Hin. destruct Hin as [j [_ Hmap]].
    apply in_map_iff in Hmap. destruct Hmap as [m' [<- Hm']].
    assert (Hqp : q <> p) by (intro Heq; apply Hnin; left; symmetry; exact Heq).
    assert (Hnin' : ~ In q ps) by (intro Hqps; apply Hnin; right; exact Hqps).
    destruct (euclid_lemma q (p ^ j)%nat m' Hq Hdiv) as [H1 | H2].
    + apply (prime_divides_pow p q j Hp Hq) in H1. exact (Hqp H1).
    + exact (IH m' Hq Hnin' Hm' H2).
Qed.

(** Unique prime factorization makes smooth_numbers repetition-free. *)
Theorem smooth_numbers_NoDup : forall (ps : list nat) (D : nat),
  NoDup ps -> Forall is_prime ps -> NoDup (smooth_numbers ps D).
Proof.
  intros ps D Hnd. induction Hnd as [|p ps Hnin Hnd IH]; intro Hall.
  - simpl. constructor; [intros [] | constructor].
  - inversion Hall as [|p0 ps0 Hp Hall']; subst.
    change (smooth_numbers (p :: ps) D)
      with (flat_map (fun j => map (Nat.mul (p ^ j)%nat) (smooth_numbers ps D)) (seq 0 (S D))).
    apply NoDup_flat_map_disjoint.
    + apply seq_NoDup.
    + intros j _. apply NoDup_map_mul_pos.
      * apply pow_ge_1. destruct Hp; lia.
      * apply IH. exact Hall'.
    + intros j1 j2 z _ _ Hne Hz1 Hz2.
      apply in_map_iff in Hz1. destruct Hz1 as [m1 [Ez1 Hm1]].
      apply in_map_iff in Hz2. destruct Hz2 as [m2 [Ez2 Hm2]].
      assert (Heq : (p ^ j1 * m1 = p ^ j2 * m2)%nat) by (rewrite Ez1, Ez2; reflexivity).
      assert (Hp2 : (2 <= p)%nat) by (destruct Hp; assumption).
      assert (Hdisj_lt : forall a b u v,
                (a < b)%nat -> In u (smooth_numbers ps D) ->
                (p ^ a * u = p ^ b * v)%nat -> False).
      { intros a b u v Hab Hu Euv.
        assert (Hdiv : divides p u).
        { exists (p ^ (b - a - 1) * v)%nat.
          apply (proj1 (Nat.mul_cancel_l u (p * (p ^ (b - a - 1) * v)) (p ^ a)
                          (Nat.pow_nonzero p a ltac:(lia)))).
          rewrite Euv.
          replace (p ^ a * (p * (p ^ (b - a - 1) * v)))%nat
            with ((p ^ a * (p ^ 1 * p ^ (b - a - 1))) * v)%nat
            by (rewrite Nat.pow_1_r; ring).
          rewrite <- !Nat.pow_add_r.
          replace (a + (1 + (b - a - 1)))%nat with b by lia.
          reflexivity. }
        exact (smooth_numbers_not_div ps D p u Hall' Hp Hnin Hu Hdiv). }
      destruct (Nat.lt_trichotomy j1 j2) as [Hlt | [Heq' | Hgt]].
      * exact (Hdisj_lt j1 j2 m1 m2 Hlt Hm1 Heq).
      * exact (Hne Heq').
      * exact (Hdisj_lt j2 j1 m2 m1 Hgt Hm2 (eq_sym Heq)).
Qed.

(* ========================================================================= *)
(*  PART II: TRUNCATED GEOMETRIC EULER FACTORS & EXPANSION IDENTITY          *)
(* ========================================================================= *)

Definition geom_factor (k p D : nat) : Q :=
  wsum k (map (fun j => (p ^ j)%nat) (seq 0 (S D))).

Lemma wsum_map_mul : forall (k c : nat) (l : list nat),
  wsum k (map (Nat.mul c) l) == weight k c * wsum k l.
Proof.
  intros k c l. induction l as [|m l IH]; simpl.
  - ring.
  - rewrite weight_mult, IH. ring.
Qed.

Lemma wsum_flat_map_mul : forall (k : nat) (cs l : list nat),
  wsum k (flat_map (fun c => map (Nat.mul c) l) cs) == wsum k cs * wsum k l.
Proof.
  intros k cs l. induction cs as [|c cs IH]; simpl.
  - ring.
  - rewrite wsum_app, wsum_map_mul, IH. ring.
Qed.

Lemma flat_map_map {A B C : Type} : forall (f : B -> list C) (g : A -> B) (xs : list A),
  flat_map f (map g xs) = flat_map (fun x => f (g x)) xs.
Proof.
  intros f g xs. induction xs as [|x xs IH]; simpl; [reflexivity|].
  rewrite IH. reflexivity.
Qed.

(** Product of truncated geometric sums equals wsum over smooth_numbers. *)
Theorem wsum_smooth_eq_prod_geom : forall (k : nat) (ps : list nat) (D : nat),
  wsum k (smooth_numbers ps D) == Qprod (map (fun p => geom_factor k p D) ps).
Proof.
  intros k ps D. induction ps as [|p ps IH].
  - simpl. rewrite weight_1, Qprod_nil. ring.
  - change (map (fun p0 => geom_factor k p0 D) (p :: ps))
      with (geom_factor k p D :: map (fun p0 => geom_factor k p0 D) ps).
    rewrite Qprod_cons, <- IH.
    change (smooth_numbers (p :: ps) D)
      with (flat_map (fun j => map (Nat.mul (p ^ j)%nat) (smooth_numbers ps D)) (seq 0 (S D))).
    unfold geom_factor.
    rewrite <- (flat_map_map (fun c => map (Nat.mul c) (smooth_numbers ps D))
                             (fun j => (p ^ j)%nat) (seq 0 (S D))).
    apply wsum_flat_map_mul.
Qed.

Lemma weight_pow : forall k p j : nat,
  weight k (p ^ j)%nat == Qpow (weight k p) j.
Proof.
  intros k p j. induction j as [|j IH].
  - simpl. apply weight_1.
  - rewrite Nat.pow_succ_r', weight_mult, IH. simpl. reflexivity.
Qed.

Lemma geom_factor_closed : forall k p D : nat,
  (2 <= p)%nat -> (1 <= k)%nat ->
  geom_factor k p D * (1 - weight k p) == 1 - Qpow (weight k p) (S D).
Proof.
  intros k p D Hp Hk. unfold geom_factor.
  induction D as [|D IH].
  - simpl. rewrite weight_1. ring.
  - rewrite (seq_S (S D) 0). simpl (0 + S D)%nat.
    rewrite map_app, wsum_app. cbn [map wsum].
    rewrite Qmult_plus_distr_l, IH.
    rewrite weight_pow.
    set (r := weight k p).
    change (Qpow r (S (S D))) with (r * Qpow r (S D)).
    ring.
Qed.

Lemma geom_factor_euler_identity : forall k p D : nat,
  (2 <= p)%nat -> (1 <= k)%nat ->
  geom_factor k p D == euler_factor p k * (1 - Qpow (weight k p) (S D)).
Proof.
  intros k p D Hp Hk.
  pose proof (geom_factor_closed k p D Hp Hk) as Hcl.
  pose proof (euler_factor_defect p k Hp Hk) as Hdef.
  setoid_replace (geom_factor k p D)
    with (geom_factor k p D * ((1 - weight k p) * euler_factor p k))
    by (rewrite Hdef; ring).
  setoid_replace (geom_factor k p D * ((1 - weight k p) * euler_factor p k))
    with ((geom_factor k p D * (1 - weight k p)) * euler_factor p k)
    by ring.
  rewrite Hcl. ring.
Qed.

Lemma weight_le_half : forall k p : nat,
  (2 <= p)%nat -> (1 <= k)%nat -> weight k p <= (1 # 2).
Proof.
  intros k p Hp Hk. unfold weight.
  pose proof (nat_power_ge_2 p k Hp Hk) as Hge2.
  setoid_replace (1 # 2) with (/ 2) by (unfold Qeq; simpl; lia).
  apply Qinv_le_compat; lra.
Qed.

Lemma Qpow_monotone_nonneg : forall (a b : Q) (m : nat),
  0 <= a -> a <= b -> Qpow a m <= Qpow b m.
Proof.
  intros a b m Ha Hab. induction m as [|m IH]; simpl; [lra|].
  assert (Hbm : 0 <= Qpow b m) by (apply Qpow_nonneg; lra).
  assert (Ham : 0 <= Qpow a m) by (apply Qpow_nonneg; exact Ha).
  apply Qle_trans with (a * Qpow b m).
  - rewrite (Qmult_comm a (Qpow a m)), (Qmult_comm a (Qpow b m)).
    apply Qmult_le_compat_r; [exact IH | exact Ha].
  - apply Qmult_le_compat_r; [exact Hab | exact Hbm].
Qed.

Lemma Qpow_half_pos : forall m : nat, 0 < Qpow (1 # 2) m.
Proof.
  intro m. apply Qpow_pos. lra.
Qed.

Lemma Qpow_half_le_half : forall D : nat, Qpow (1 # 2) (S D) <= (1 # 2).
Proof.
  induction D as [|D IH].
  - simpl. lra.
  - change (Qpow (1 # 2) (S (S D))) with ((1 # 2) * Qpow (1 # 2) (S D)).
    lra.
Qed.

Lemma geom_factor_lower : forall k p D : nat,
  (2 <= p)%nat -> (1 <= k)%nat ->
  euler_factor p k * (1 - Qpow (1 # 2) (S D)) <= geom_factor k p D.
Proof.
  intros k p D Hp Hk.
  rewrite (geom_factor_euler_identity k p D Hp Hk).
  assert (Hef : 0 <= euler_factor p k)
    by (apply Qlt_le_weak, euler_factor_pos; assumption).
  assert (Hpow : Qpow (weight k p) (S D) <= Qpow (1 # 2) (S D)).
  { apply Qpow_monotone_nonneg; [apply weight_nonneg | apply weight_le_half; assumption]. }
  rewrite (Qmult_comm (euler_factor p k) (1 - Qpow (1 # 2) (S D))).
  rewrite (Qmult_comm (euler_factor p k) (1 - Qpow (weight k p) (S D))).
  apply Qmult_le_compat_r; lra.
Qed.

(* ========================================================================= *)
(*  PART III: BERNOULLI DEFECT BOUND & TWO-SIDED EXPLICIT STAGE INEQUALITY   *)
(* ========================================================================= *)

Lemma Qprod_map_mul_const : forall {A : Type} (f : A -> Q) (c : Q) (xs : list A),
  Qprod (map (fun x => f x * c) xs) == Qprod (map f xs) * Qpow c (length xs).
Proof.
  intros A f c xs. induction xs as [|x xs IH]; simpl.
  - rewrite Qprod_nil. ring.
  - rewrite !Qprod_cons, IH. ring.
Qed.

Lemma Qprod_le_map_nonneg : forall {A : Type} (f g : A -> Q) (xs : list A),
  (forall x, In x xs -> 0 <= f x /\ f x <= g x) ->
  Qprod (map f xs) <= Qprod (map g xs).
Proof.
  intros A f g xs. induction xs as [|x xs IH]; intro Hall; simpl.
  - lra.
  - rewrite !Qprod_cons.
    destruct (Hall x (or_introl eq_refl)) as [Hfx0 Hfgx].
    assert (Hall' : forall y, In y xs -> 0 <= f y /\ f y <= g y)
      by (intros y Hy; apply Hall; right; exact Hy).
    assert (Hprod_f : 0 <= Qprod (map f xs)).
    { clear Hall Hfx0 Hfgx IH. induction xs as [|y ys IHy]; simpl.
      - rewrite Qprod_nil. lra.
      - rewrite Qprod_cons.
        destruct (Hall' y (or_introl eq_refl)) as [Hfy _].
        apply Qmult_le_0_compat; [exact Hfy|].
        apply IHy. intros z Hz. apply Hall'. right. exact Hz. }
    assert (Hgx0 : 0 <= g x) by lra.
    pose proof (IH Hall') as Hih.
    apply Qle_trans with (g x * Qprod (map f xs)).
    + apply Qmult_le_compat_r; [exact Hfgx | exact Hprod_f].
    + rewrite (Qmult_comm (g x) (Qprod (map f xs))).
      rewrite (Qmult_comm (g x) (Qprod (map g xs))).
      apply Qmult_le_compat_r; [exact Hih | exact Hgx0].
Qed.

(** Bernoulli's inequality over Q: 1 - L * d <= (1 - d)^L for 0 <= d <= 1. *)
Lemma bernoulli_Q : forall (d : Q) (L : nat),
  0 <= d -> d <= 1 ->
  1 - inject_Z (Z.of_nat L) * d <= Qpow (1 - d) L.
Proof.
  intros d L Hd0 Hd1. induction L as [|L IH].
  - simpl. unfold inject_Z. simpl. lra.
  - simpl Qpow.
    rewrite inject_Z_S.
    assert (Hmul : (1 - d) * (1 - inject_Z (Z.of_nat L) * d) <= (1 - d) * Qpow (1 - d) L).
    { rewrite (Qmult_comm (1 - d) (1 - inject_Z (Z.of_nat L) * d)).
      rewrite (Qmult_comm (1 - d) (Qpow (1 - d) L)).
      apply Qmult_le_compat_r; [exact IH | lra]. }
    assert (Hsq : 0 <= inject_Z (Z.of_nat L) * (d * d)).
    { apply Qmult_le_0_compat.
      - unfold Qle, inject_Z. simpl. lia.
      - apply Qmult_le_0_compat; exact Hd0. }
    setoid_replace ((1 - d) * (1 - inject_Z (Z.of_nat L) * d))
      with (1 - (inject_Z (Z.of_nat L) + 1) * d + inject_Z (Z.of_nat L) * (d * d))
      in Hmul by ring.
    lra.
Qed.

Lemma sq_le_pow2_succ : forall B : nat,
  (1 <= B)%nat -> (B * B <= 2 ^ (B + 1))%nat.
Proof.
  intros B HB. induction B as [|B IH]; [lia|].
  destruct B as [|[|[|B']]].
  - simpl. lia.
  - simpl. lia.
  - simpl. lia.
  - assert (IH' : (S (S (S B')) * S (S (S B')) <= 2 ^ (S (S (S B')) + 1))%nat) by (apply IH; lia).
    replace (S (S (S (S B'))) + 1)%nat with (S (S (S (S B')) + 1))%nat by lia.
    rewrite Nat.pow_succ_r'.
    remember (2 ^ (S (S (S B')) + 1))%nat as p2.
    nia.
Qed.

Lemma Qpow_half_inv_pow2 : forall m : nat,
  Qpow (1 # 2) m == / inject_Z (Z.of_nat (2 ^ m)).
Proof.
  induction m as [|m IH].
  - simpl. unfold Qeq, inject_Z. simpl. lia.
  - simpl Qpow. rewrite Nat.pow_succ_r', Nat2Z.inj_mul, inject_Z_mult.
    rewrite Qinv_mult_distr, <- IH.
    change (inject_Z (Z.of_nat 2)) with (2 # 1).
    unfold Qeq; simpl; lia.
Qed.

Lemma defect_tail_le_inv_succ : forall N : nat,
  2 * inject_Z (Z.of_nat (S N)) * Qpow (1 # 2) (S (S (S N))) <= inv_succ N.
Proof.
  intro N.
  set (B := S N).
  unfold inv_succ. fold B.
  replace (S (S B))%nat with (1 + (B + 1))%nat by lia.
  rewrite Qpow_half_inv_pow2.
  pose proof (sq_le_pow2_succ B ltac:(unfold B; lia)) as Hsq.
  change (2 ^ (1 + (B + 1)))%nat with (2 * 2 ^ (B + 1))%nat.
  assert (Hle_nat : (2 * (B * B) <= 2 * 2 ^ (B + 1))%nat)
    by (remember (2 ^ (B + 1))%nat as p2; lia).
  assert (HB_pos : 0 < inject_Z (Z.of_nat B)) by (unfold B; apply inject_Z_Sn_pos).
  assert (HP_pos : 0 < inject_Z (Z.of_nat (2 * 2 ^ (B + 1)))).
  { assert (HP1 : (1 <= 2 * 2 ^ (B + 1))%nat)
      by (pose proof (pow_ge_1 2 (B + 1) ltac:(lia)); remember (2 ^ (B + 1))%nat as p2; lia).
    remember (2 * 2 ^ (B + 1))%nat as P.
    unfold Qlt, inject_Z. simpl. lia. }
  assert (Hle_Q : 2 * inject_Z (Z.of_nat B) * inject_Z (Z.of_nat B) <=
                  inject_Z (Z.of_nat (2 * 2 ^ (B + 1)))).
  { setoid_replace (2 * inject_Z (Z.of_nat B) * inject_Z (Z.of_nat B))
      with (inject_Z (Z.of_nat (2 * (B * B)))).
    - rewrite <- Zle_Qle. apply Nat2Z.inj_le. exact Hle_nat.
    - rewrite !Nat2Z.inj_mul, !inject_Z_mult.
      change (inject_Z (Z.of_nat 2)) with 2. ring. }
  apply (proj1 (Qmult_le_r _ _ (inject_Z (Z.of_nat B) * inject_Z (Z.of_nat (2 * 2 ^ (B + 1))))
                  (Qmult_lt_0_compat _ _ HB_pos HP_pos))).
  setoid_replace (2 * inject_Z (Z.of_nat B) * / inject_Z (Z.of_nat (2 * 2 ^ (B + 1))) *
                  (inject_Z (Z.of_nat B) * inject_Z (Z.of_nat (2 * 2 ^ (B + 1)))))
    with (2 * inject_Z (Z.of_nat B) * inject_Z (Z.of_nat B))
    by (field; lra).
  setoid_replace (/ inject_Z (Z.of_nat B) *
                  (inject_Z (Z.of_nat B) * inject_Z (Z.of_nat (2 * 2 ^ (B + 1)))))
    with (inject_Z (Z.of_nat (2 * 2 ^ (B + 1))))
    by (field; lra).
  exact Hle_Q.
Qed.

(** Truncated smooth sum sits strictly below zeta_partial k N + 1/(N+1). *)
Lemma wsum_smooth_lt_zeta_plus_tail : forall k B D N : nat,
  (2 <= k)%nat -> (1 <= B)%nat ->
  wsum k (smooth_numbers (sieve B) D) < zeta_partial k N + inv_succ N.
Proof.
  intros k B D N Hk HB.
  set (ps := sieve B).
  set (M := ((B ^ D) ^ length ps)%nat).
  assert (HM1 : (1 <= M)%nat).
  { unfold M. apply pow_ge_1, pow_ge_1. exact HB. }
  assert (Hnd : NoDup (smooth_numbers ps D)).
  { apply smooth_numbers_NoDup.
    - unfold ps, sieve. apply NoDup_filter, seq_NoDup.
    - unfold ps. apply Forall_forall. intros p Hp.
      apply in_sieve_iff in Hp. apply is_prime_bool_iff. apply Hp. }
  assert (Hincl : incl (smooth_numbers ps D) (seq 1 (S M))).
  { intros m Hm. apply in_seq.
    assert (Hm1 : (1 <= m)%nat).
    { apply (smooth_numbers_pos ps D m); [|exact Hm].
      intros p Hp. pose proof (sieve_all_ge_2 B p Hp). lia. }
    assert (HmM : (m <= M)%nat).
    { unfold M. apply smooth_numbers_upper; [exact HB | | exact Hm].
      intros p Hp. apply in_sieve_iff in Hp. lia. }
    lia. }
  pose proof (wsum_incl_le k (smooth_numbers ps D) (seq 1 (S M)) Hnd Hincl) as Hwle.
  rewrite <- zeta_partial_wsum in Hwle.
  destruct (Nat.le_ge_cases N M) as [HNM | HMN].
  - replace M with (N + (M - N))%nat in Hwle by lia.
    pose proof (zeta_tail_tele k N (M - N) Hk) as Htele.
    pose proof (inv_succ_pos (N + (M - N))) as Hpos.
    lra.
  - replace N with (M + (N - M))%nat by lia.
    pose proof (zeta_tail_nonneg k M (N - M)) as Hnn.
    pose proof (inv_succ_pos (M + (N - M))) as Hpos.
    lra.
Qed.

(** *** TWO-SIDED EXPLICIT STAGE BOUND: 0 <= E_{N+1}(k) - zeta_N(k) < 2 / (N + 1) *** *)
Theorem euler_zeta_gap_explicit : forall k N : nat,
  (2 <= k)%nat ->
  0 <= euler_partial k (S N) - zeta_partial k N /\
  euler_partial k (S N) - zeta_partial k N < 2 * inv_succ N.
Proof.
  intros k N Hk.
  split.
  - pose proof (zeta_partial_le_euler_partial k N ltac:(lia)). lra.
  - set (B := S N).
    set (D := S (S N)).
    set (ps := sieve B).
    set (d := Qpow (1 # 2) (S D)).
    assert (Hd0 : 0 <= d) by (unfold d; apply Qlt_le_weak, Qpow_half_pos).
    assert (Hd1 : d <= (1 # 2)) by (unfold d; apply Qpow_half_le_half).
    (* 1. Compare prod_geom with euler_partial * (1 - d)^(length ps) *)
    assert (Hprod_lb : euler_partial k B * Qpow (1 - d) (length ps) <=
                       wsum k (smooth_numbers ps D)).
    { rewrite wsum_smooth_eq_prod_geom.
      unfold euler_partial. fold ps.
      rewrite <- Qprod_map_mul_const.
      apply Qprod_le_map_nonneg.
      intros p Hp.
      assert (Hp2 : (2 <= p)%nat) by (apply sieve_all_ge_2 with B; exact Hp).
      split.
      - apply Qmult_le_0_compat; [apply Qlt_le_weak, euler_factor_pos; lia | lra].
      - unfold d. apply geom_factor_lower; [exact Hp2 | lia]. }
    (* 2. Apply Bernoulli's inequality *)
    assert (Hbern : 1 - inject_Z (Z.of_nat (length ps)) * d <= Qpow (1 - d) (length ps))
      by (apply bernoulli_Q; lra).
    assert (HE_pos : 0 < euler_partial k B) by (apply euler_partial_pos; lia).
    assert (HE_lt2 : euler_partial k B < 2) by (apply euler_partial_lt_2; exact Hk).
    assert (Hbern_E : euler_partial k B * (1 - inject_Z (Z.of_nat (length ps)) * d) <=
                      euler_partial k B * Qpow (1 - d) (length ps)).
    { rewrite (Qmult_comm (euler_partial k B) (1 - inject_Z (Z.of_nat (length ps)) * d)).
      rewrite (Qmult_comm (euler_partial k B) (Qpow (1 - d) (length ps))).
      apply Qmult_le_compat_r; [exact Hbern | lra]. }
    (* 3. Bound length ps <= B and euler_partial < 2 *)
    assert (Hlen_B : (length ps <= B)%nat).
    { unfold ps, sieve.
      assert (Hflen : (length (filter is_prime_bool (seq 2 (B - 1))) <= length (seq 2 (B - 1)))%nat).
      { clear. induction (seq 2 (B - 1)) as [|x l IH]; simpl; [lia | destruct (is_prime_bool x); simpl; lia]. }
      rewrite length_seq in Hflen. unfold B in *. lia. }
    assert (Hdef_ub : euler_partial k B * (inject_Z (Z.of_nat (length ps)) * d) <=
                      2 * inject_Z (Z.of_nat B) * d).
    { assert (Hlen_Q : inject_Z (Z.of_nat (length ps)) <= inject_Z (Z.of_nat B))
        by (rewrite <- Zle_Qle; lia).
      assert (Hld_nn : 0 <= inject_Z (Z.of_nat (length ps)) * d)
        by (apply Qmult_le_0_compat; [unfold Qle, inject_Z; simpl; lia | exact Hd0]).
      apply Qle_trans with (2 * (inject_Z (Z.of_nat (length ps)) * d)).
      - apply Qmult_le_compat_r; [lra | exact Hld_nn].
      - setoid_replace (2 * inject_Z (Z.of_nat B) * d)
          with ((inject_Z (Z.of_nat B) * d) * 2) by ring.
        setoid_replace (2 * (inject_Z (Z.of_nat (length ps)) * d))
          with ((inject_Z (Z.of_nat (length ps)) * d) * 2) by ring.
        apply Qmult_le_compat_r; [|lra].
        apply Qmult_le_compat_r; [exact Hlen_Q | exact Hd0]. }
    assert (Htail_inv : 2 * inject_Z (Z.of_nat B) * d <= inv_succ N)
      by (unfold B, D, d; apply defect_tail_le_inv_succ).
    (* 4. Combine with wsum_smooth < zeta_partial + inv_succ *)
    pose proof (wsum_smooth_lt_zeta_plus_tail k B D N Hk ltac:(unfold B; lia)) as Hsm_lt.
    fold ps in Hsm_lt.
    setoid_replace (euler_partial k B * (1 - inject_Z (Z.of_nat (length ps)) * d))
      with (euler_partial k B - euler_partial k B * (inject_Z (Z.of_nat (length ps)) * d))
      in Hbern_E by ring.
    unfold B in *. lra.
Qed.

(* ========================================================================= *)
(*  PART IV: CAUCHY REAL EQUIVALENCE zeta_real ~~ euler_real                 *)
(* ========================================================================= *)

(** Unshifted euler_process is directly Cauchy for k >= 2 (closing XIII-P5). *)
Theorem euler_unshifted_cauchy_explicit : forall k : nat,
  (2 <= k)%nat ->
  forall eps : Q, 0 < eps ->
    forall m n : nat,
      (euler_modulus eps <= m)%nat -> (euler_modulus eps <= n)%nat ->
      Qabs (euler_process k m - euler_process k n) < eps.
Proof.
  intros k Hk eps Heps m n Hm Hn. unfold euler_process.
  assert (Hmod_pos : (2 <= euler_modulus eps)%nat).
  { unfold euler_modulus. pose proof (Pos2Nat.is_pos (Qden eps)). lia. }
  destruct (Nat.le_ge_cases m n) as [Hle | Hle].
  - replace n with (m + (n - m))%nat by lia.
    rewrite Qabs_Qminus.
    apply euler_gap_lt; [exact Hk | exact Heps | lia | exact Hm].
  - replace m with (n + (m - n))%nat by lia.
    apply euler_gap_lt; [exact Hk | exact Heps | lia | exact Hn].
Qed.

Theorem euler_unshifted_cauchy : forall k : nat,
  (2 <= k)%nat -> is_cauchy (euler_process k).
Proof.
  intros k Hk eps Heps. exists (euler_modulus eps).
  intros m n Hm Hn. apply euler_unshifted_cauchy_explicit; assumption.
Qed.

(** Cauchy real constructed from the unshifted Euler product process. *)
Definition euler_real (k : nat) (Hk : (2 <= k)%nat) : CauchySeq :=
  mkCauchy (euler_process k) (euler_unshifted_cauchy k Hk).

(** Cauchy real constructed from EulerExtension's shifted euler_process_at. *)
Definition euler_at_real (k : nat) (Hk : (2 <= k)%nat) : CauchySeq :=
  mkCauchy (euler_process_at k) (euler_convergent_k2 k Hk).

Lemma two_inv_succ_lt_of_euler_modulus : forall (eps : Q) (n : nat),
  0 < eps -> (euler_modulus eps <= n)%nat -> 2 * inv_succ n < eps.
Proof.
  intros eps n Heps Hn.
  pose proof (euler_modulus_spec eps n Heps Hn) as Hspec.
  assert (Hpos_Sn : 0 < inject_Z (Z.of_nat (S n))) by apply inject_Z_Sn_pos.
  assert (Hn_lt_Sn : inject_Z (Z.of_nat n) < inject_Z (Z.of_nat (S n)))
    by (rewrite inject_Z_S; lra).
  assert (Hlt : 2 < eps * inject_Z (Z.of_nat (S n))).
  { apply Qle_lt_trans with (eps * inject_Z (Z.of_nat n)); [exact Hspec|].
    rewrite (Qmult_comm eps (inject_Z (Z.of_nat n))).
    rewrite (Qmult_comm eps (inject_Z (Z.of_nat (S n)))).
    apply Qmult_lt_compat_r; [exact Heps | exact Hn_lt_Sn]. }
  unfold inv_succ.
  apply (proj1 (Qmult_lt_r _ _ (inject_Z (Z.of_nat (S n))) Hpos_Sn)).
  setoid_replace (2 * / inject_Z (Z.of_nat (S n)) * inject_Z (Z.of_nat (S n)))
    with 2 by (field; lra).
  exact Hlt.
Qed.

(** Explicit modulus for |zeta_partial k n - euler_partial k n| < eps. *)
Theorem zeta_euler_stage_diff_lt : forall (k : nat) (eps : Q) (n : nat),
  (2 <= k)%nat -> 0 < eps ->
  (euler_modulus (eps * (1 # 2)) <= n)%nat ->
  Qabs (zeta_partial k n - euler_partial k n) < eps.
Proof.
  intros k eps n Hk Heps Hn.
  assert (Heps2 : 0 < eps * (1 # 2)) by lra.
  assert (Hn1 : (1 <= n)%nat).
  { unfold euler_modulus in Hn. pose proof (Pos2Nat.is_pos (Qden (eps * (1 # 2)))). lia. }
  destruct (euler_zeta_gap_explicit k n Hk) as [Hge Hlt].
  assert (Habs1 : Qabs (zeta_partial k n - euler_partial k (S n)) < eps * (1 # 2)).
  { rewrite Qabs_Qminus, Qabs_pos by exact Hge.
    apply Qlt_trans with (2 * inv_succ n); [exact Hlt|].
    apply two_inv_succ_lt_of_euler_modulus; [exact Heps2 | exact Hn]. }
  assert (Habs2 : Qabs (euler_partial k (S n) - euler_partial k n) < eps * (1 # 2)).
  { replace (S n) with (n + 1)%nat by lia.
    apply euler_gap_lt; [exact Hk | exact Heps2 | exact Hn1 | exact Hn]. }
  assert (Hdecomp : zeta_partial k n - euler_partial k n ==
                    (zeta_partial k n - euler_partial k (S n)) +
                    (euler_partial k (S n) - euler_partial k n)) by ring.
  rewrite (Qabs_wd _ _ Hdecomp).
  apply Qle_lt_trans with (Qabs (zeta_partial k n - euler_partial k (S n)) +
                           Qabs (euler_partial k (S n) - euler_partial k n)).
  - apply Qabs_triangle.
  - lra.
Qed.

(** *** MAIN THEOREM: EULER PRODUCT EQUALS ZETA AS CAUCHY REALS (0 AXIOMS) *** *)
Theorem zeta_euler_cauchy_equiv : forall (k : nat) (Hk : (2 <= k)%nat),
  cauchy_equiv (zeta_real k Hk) (euler_real k Hk).
Proof.
  intros k Hk eps Heps.
  exists (euler_modulus (eps * (1 # 2))).
  intros n Hn. simpl.
  unfold zeta_process, euler_process.
  apply zeta_euler_stage_diff_lt; assumption.
Qed.

(** Agreement with the shifted euler_process_at real of EulerExtension.v. *)
Theorem zeta_euler_at_cauchy_equiv : forall (k : nat) (Hk : (2 <= k)%nat),
  cauchy_equiv (zeta_real k Hk) (euler_at_real k Hk).
Proof.
  intros k Hk eps Heps.
  assert (Heps2 : 0 < eps * (1 # 2)) by lra.
  exists (euler_modulus (eps * (1 # 2))).
  intros n Hn. simpl.
  unfold zeta_process, euler_process_at.
  destruct (euler_zeta_gap_explicit k n Hk) as [Hge Hlt].
  assert (Habs1 : Qabs (zeta_partial k n - euler_partial k (S n)) < eps * (1 # 2)).
  { rewrite Qabs_Qminus, Qabs_pos by exact Hge.
    apply Qlt_trans with (2 * inv_succ n); [exact Hlt|].
    apply two_inv_succ_lt_of_euler_modulus; [exact Heps2 | exact Hn]. }
  assert (Habs2 : Qabs (euler_partial k (S n) - euler_partial k (n + 2)) < eps * (1 # 2)).
  { rewrite Qabs_Qminus.
    replace (n + 2)%nat with (S n + 1)%nat by lia.
    apply euler_gap_lt; [exact Hk | exact Heps2 | lia | lia]. }
  assert (Hdecomp : zeta_partial k n - euler_partial k (n + 2) ==
                    (zeta_partial k n - euler_partial k (S n)) +
                    (euler_partial k (S n) - euler_partial k (n + 2))) by ring.
  rewrite (Qabs_wd _ _ Hdecomp).
  apply Qle_lt_trans with (Qabs (zeta_partial k n - euler_partial k (S n)) +
                           Qabs (euler_partial k (S n) - euler_partial k (n + 2))).
  - apply Qabs_triangle.
  - lra.
Qed.

(** Capstone summary of EulerProductConvergence. *)
Theorem euler_product_convergence_summary :
  (forall ps D, NoDup ps -> Forall is_prime ps -> NoDup (smooth_numbers ps D)) /\
  (forall k ps D, wsum k (smooth_numbers ps D) == Qprod (map (fun p => geom_factor k p D) ps)) /\
  (forall k N, (2 <= k)%nat ->
     0 <= euler_partial k (S N) - zeta_partial k N /\
     euler_partial k (S N) - zeta_partial k N < 2 * inv_succ N) /\
  (forall k (Hk : (2 <= k)%nat), cauchy_equiv (zeta_real k Hk) (euler_real k Hk)) /\
  (forall k (Hk : (2 <= k)%nat), cauchy_equiv (zeta_real k Hk) (euler_at_real k Hk)).
Proof.
  split; [exact smooth_numbers_NoDup|].
  split; [exact wsum_smooth_eq_prod_geom|].
  split; [exact euler_zeta_gap_explicit|].
  split; [exact zeta_euler_cauchy_equiv|].
  exact zeta_euler_at_cauchy_equiv.
Qed.
