(** * DirichletMobiusComplete.v — Extended Euclidean Bezout, Multiplicative Dirichlet Ring & General Mobius Inversion
    Elements: pairs of naturals (a, b) with integer Bezout witnesses (u, v);
              divisor lists [divisors n]; arithmetic functions f : nat -> Z.
    Roles:    [ext_gcd] -> constructive Bezout coefficient extractor over Z;
              [dconv] -> associative, commutative ring multiplication with unit [arith_eps];
              [mu] -> multiplicative Dirichlet inverse of [arith_one].
    Rules:    u * a + v * b = gcd(a, b); (f * g) * h = f * (g * h);
              for coprime m, n, divisors(m * n) <-> divisors(m) x divisors(n);
              sum_{d|n} mu(d) = [n = 1], sum_{d|n} phi(d) = n, and
              g = f * 1 <-> f = g * mu for ALL n >= 1.
    Status:   complete, constructive, 0 axioms. Closes the deferred Bezout/uniqueness/
              commutativity items of numbertheory/Bezout.v and lifts the finite-range
              Mobius/Gauss examples of numbertheory/MobiusDirichlet.v to all n >= 1.

    STATUS: 51 Qed, 0 Admitted, 0 axioms
    Author: Horsocrates | Date: December 2026
*)

From Stdlib Require Import List.
From Stdlib Require Import PeanoNat.
From Stdlib Require Import Bool.
From Stdlib Require Import Lia.
From Stdlib Require Import Arith.
From Stdlib Require Import ZArith.
From Stdlib Require Import Permutation.
Import ListNotations.

From ToS Require Import stdlib.Primes.
From ToS Require Import stdlib.GCD.
From ToS Require Import numbertheory.PrimeFactorization.
From ToS Require Import numbertheory.PrimesAsAlgorithm.
From ToS Require Import numbertheory.ArithmeticFunctions.
From ToS Require Import numbertheory.EulerFermat.
From ToS Require Import numbertheory.EulerTheorem.
From ToS Require Import numbertheory.ChineseRemainder.
From ToS Require Import numbertheory.MobiusDirichlet.
From ToS Require Import numbertheory.MangoldtIdentity.
From ToS Require numbertheory.Bezout.
From ToS Require zeta.MobiusSpin.

Open Scope nat_scope.

(* ========================================================================= *)
(*  PART I: EXTENDED EUCLIDEAN ALGORITHM & CLOSING DEFERRED Bezout.v ITEMS   *)
(* ========================================================================= *)

(** Antisymmetry of divisibility on nat. *)
Lemma divides_antisym : forall a b : nat,
  divides a b -> divides b a -> a = b.
Proof.
  intros a b [k1 H1] [k2 H2].
  destruct a as [|a'].
  - simpl in H1. exact (eq_sym H1).
  - destruct b as [|b'].
    + simpl in H2. exact H2.
    + destruct k1 as [|k1']; [lia|].
      destruct k2 as [|k2']; [lia|].
      assert (k1' = 0 /\ k2' = 0) by nia. lia.
Qed.

(** Bridge between Primes.divides and FTA.divides (identical existentials). *)
Lemma fta_divides_iff : forall d n : nat,
  FTA.divides d n <-> divides d n.
Proof.
  intros d n. unfold FTA.divides, divides. tauto.
Qed.

(** Uniqueness of greatest common divisor (deferred in Bezout.v). *)
Theorem bezout_gcd_unique : forall a b g1 g2 : nat,
  divides g1 a -> divides g1 b ->
  (forall d, divides d a -> divides d b -> divides d g1) ->
  divides g2 a -> divides g2 b ->
  (forall d, divides d a -> divides d b -> divides d g2) ->
  g1 = g2.
Proof.
  intros a b g1 g2 H1a H1b H1max H2a H2b H2max.
  apply divides_antisym.
  - apply H2max; assumption.
  - apply H1max; assumption.
Qed.

(** Commutativity of Bezout.gcd (deferred in Bezout.v). *)
Theorem bezout_gcd_comm : forall a b : nat,
  Bezout.gcd a b = Bezout.gcd b a.
Proof.
  intros a b.
  apply (bezout_gcd_unique a b).
  - apply fta_divides_iff, Bezout.gcd_divides_a.
  - apply fta_divides_iff, Bezout.gcd_divides_b.
  - intros d Hda Hdb. apply fta_divides_iff, Bezout.gcd_largest;
      apply fta_divides_iff; assumption.
  - apply fta_divides_iff, Bezout.gcd_divides_b.
  - apply fta_divides_iff, Bezout.gcd_divides_a.
  - intros d Hda Hdb. apply fta_divides_iff, Bezout.gcd_largest;
      apply fta_divides_iff; assumption.
Qed.

(** Bezout.gcd agrees with Stdlib Nat.gcd for all naturals. *)
Theorem bezout_gcd_eq_nat_gcd : forall a b : nat,
  Bezout.gcd a b = Nat.gcd a b.
Proof.
  intros a b.
  apply (bezout_gcd_unique a b).
  - apply fta_divides_iff, Bezout.gcd_divides_a.
  - apply fta_divides_iff, Bezout.gcd_divides_b.
  - intros d Hda Hdb. apply fta_divides_iff, Bezout.gcd_largest;
      apply fta_divides_iff; assumption.
  - apply divides_iff_Ndivide, Nat.gcd_divide_l.
  - apply divides_iff_Ndivide, Nat.gcd_divide_r.
  - intros d Hda Hdb. apply divides_iff_Ndivide, Nat.gcd_greatest;
      apply divides_iff_Ndivide; assumption.
Qed.

(** Fuel-bounded extended Euclidean algorithm returning (u, v) : Z * Z. *)
Fixpoint ext_gcd_fuel (fuel a b : nat) : Z * Z :=
  match fuel with
  | O => (0%Z, 1%Z)
  | S k =>
      match a with
      | O => (0%Z, 1%Z)
      | S _ =>
          let '(u', v') := ext_gcd_fuel k (b mod a) a in
          ((v' - Z.of_nat (b / a) * u')%Z, u')
      end
  end.

Definition ext_gcd (a b : nat) : Z * Z := ext_gcd_fuel (S a) a b.

Lemma ext_gcd_fuel_correct : forall fuel a b : nat,
  S a <= fuel ->
  let '(u, v) := ext_gcd_fuel fuel a b in
  (u * Z.of_nat a + v * Z.of_nat b = Z.of_nat (Bezout.gcd_fuel fuel a b))%Z.
Proof.
  induction fuel as [|k IH]; intros a b Hf.
  - lia.
  - cbn [ext_gcd_fuel Bezout.gcd_fuel].
    destruct a as [|a'].
    + lia.
    + set (r := b mod S a').
      assert (Hr_lt : r < S a') by (unfold r; apply Nat.mod_upper_bound; lia).
      assert (Hfk : S r <= k) by lia.
      specialize (IH r (S a') Hfk).
      fold r.
      destruct (ext_gcd_fuel k r (S a')) as [u' v'].
      pose proof (Nat.div_mod b (S a') ltac:(lia)) as Hdm.
      fold r in Hdm.
      assert (HdmZ : (Z.of_nat r = Z.of_nat b - Z.of_nat (S a') * Z.of_nat (b / S a'))%Z).
      { apply (f_equal Z.of_nat) in Hdm.
        rewrite Nat2Z.inj_add, Nat2Z.inj_mul in Hdm. lia. }
      rewrite <- IH, HdmZ.
      ring.
Qed.

(** Constructive Bezout identity for all natural numbers a, b. *)
Theorem ext_gcd_bezout : forall a b : nat,
  let '(u, v) := ext_gcd a b in
  (u * Z.of_nat a + v * Z.of_nat b = Z.of_nat (Nat.gcd a b))%Z.
Proof.
  intros a b.
  rewrite <- bezout_gcd_eq_nat_gcd.
  unfold ext_gcd, Bezout.gcd.
  apply ext_gcd_fuel_correct. lia.
Qed.

(** Coprime naturals admit integer Bezout coefficients u*a + v*b = 1. *)
Corollary bezout_coprime : forall a b : nat,
  Nat.gcd a b = 1 ->
  exists u v : Z, (u * Z.of_nat a + v * Z.of_nat b = 1)%Z.
Proof.
  intros a b Hcop.
  pose proof (ext_gcd_bezout a b) as Hb.
  destruct (ext_gcd a b) as [u v].
  rewrite Hcop in Hb. simpl in Hb.
  exists u, v. exact Hb.
Qed.

(* ========================================================================= *)
(*  PART II: GENERAL ASSOCIATIVITY & UNITS OF DIRICHLET CONVOLUTION          *)
(* ========================================================================= *)

Lemma Zsum_app : forall l1 l2 : list Z,
  fold_right Z.add 0%Z (l1 ++ l2) =
  (fold_right Z.add 0%Z l1 + fold_right Z.add 0%Z l2)%Z.
Proof.
  induction l1 as [|x l1 IH]; intro l2; simpl.
  - lia.
  - rewrite IH. lia.
Qed.

Lemma Zsum_mul_r : forall (c : Z) (l : list Z),
  (fold_right Z.add 0%Z l * c)%Z =
  fold_right Z.add 0%Z (map (fun x => (x * c)%Z) l).
Proof.
  intros c l. induction l as [|x l IH]; simpl.
  - lia.
  - rewrite <- IH. ring.
Qed.

Lemma Zsum_mul_l : forall (c : Z) (l : list Z),
  (c * fold_right Z.add 0%Z l)%Z =
  fold_right Z.add 0%Z (map (fun x => (c * x)%Z) l).
Proof.
  intros c l. induction l as [|x l IH]; simpl.
  - lia.
  - rewrite <- IH. ring.
Qed.

Lemma Zsum_zero : forall (A : Type) (g : A -> Z) (l : list A),
  (forall x, In x l -> g x = 0%Z) ->
  fold_right Z.add 0%Z (map g l) = 0%Z.
Proof.
  intros A g l. induction l as [|x l IH]; intro H; simpl.
  - reflexivity.
  - rewrite (H x (or_introl eq_refl)).
    rewrite IH; [lia | intros y Hy; apply H; right; exact Hy].
Qed.

(** [arith_eps] is the right identity of Dirichlet convolution for n >= 1. *)
Theorem dconv_eps_r : forall (f : nat -> Z) (n : nat),
  1 <= n -> dconv f arith_eps n = f n.
Proof.
  intros f n Hn. unfold dconv.
  assert (Hperm : Permutation (divisors n) (n :: filter (fun d => negb (Nat.eqb d n)) (divisors n))).
  { apply NoDup_Permutation.
    - unfold divisors. apply NoDup_filter, seq_NoDup.
    - constructor.
      + rewrite filter_In. intros [_ Hneg]. rewrite Nat.eqb_refl in Hneg. discriminate.
      + apply NoDup_filter. unfold divisors. apply NoDup_filter, seq_NoDup.
    - intro d. split; intro Hd.
      + destruct (Nat.eq_dec d n) as [->|Hne].
        * left. reflexivity.
        * right. rewrite filter_In. split; [exact Hd|].
          apply Nat.eqb_neq in Hne. rewrite Hne. reflexivity.
      + destruct Hd as [->|Hd].
        * apply self_in_divisors. exact Hn.
        * rewrite filter_In in Hd. exact (proj1 Hd). }
  pose proof (Permutation_map (fun d => (f d * arith_eps (n / d))%Z) Hperm) as Hmp.
  apply Zsum_perm in Hmp. rewrite Hmp. simpl.
  rewrite Nat.div_same by lia. unfold arith_eps at 1. simpl.
  rewrite Z.mul_1_r.
  rewrite (Zsum_zero nat (fun d => (f d * arith_eps (n / d))%Z)).
  - lia.
  - intros d Hd. rewrite filter_In in Hd. destruct Hd as [Hdiv Hne].
    apply divisors_spec in Hdiv. destruct Hdiv as [[k Hk] [Hd1 Hdn]].
    assert (Hk_ne1 : n / d <> 1).
    { intro H1.
      assert (Heq : n / d = k) by (rewrite Hk, Nat.mul_comm; apply Nat.div_mul; lia).
      assert (Hd_eq : d = n) by lia.
      rewrite Hd_eq, Nat.eqb_refl in Hne. discriminate. }
    unfold arith_eps. apply Nat.eqb_neq in Hk_ne1. rewrite Hk_ne1. lia.
Qed.

(** [arith_eps] is the left identity of Dirichlet convolution for n >= 1. *)
Corollary dconv_eps_l : forall (f : nat -> Z) (n : nat),
  1 <= n -> dconv arith_eps f n = f n.
Proof.
  intros f n Hn. rewrite dconv_comm by exact Hn. apply dconv_eps_r. exact Hn.
Qed.

Lemma NoDup_flat_map_disjoint {A B : Type} : forall (f : A -> list B) (l : list A),
  NoDup l ->
  (forall x, In x l -> NoDup (f x)) ->
  (forall x y z, In x l -> In y l -> In z (f x) -> In z (f y) -> x = y) ->
  NoDup (flat_map f l).
Proof.
  intros f l Hnd. induction Hnd as [|x l Hnotin Hndl IH]; intros Hfn Hdisj; simpl.
  - constructor.
  - apply NoDup_app.
    + apply Hfn. left. reflexivity.
    + apply IH.
      * intros y Hy. apply Hfn. right. exact Hy.
      * intros y1 y2 z Hy1 Hy2 Hz1 Hz2.
        apply (Hdisj y1 y2 z (or_intror Hy1) (or_intror Hy2) Hz1 Hz2).
    + intros z Hzx Hzl. apply in_flat_map in Hzl. destruct Hzl as [y [Hyl Hzy]].
      assert (Hxy : x = y)
        by (apply (Hdisj x y z (or_introl eq_refl) (or_intror Hyl) Hzx Hzy)).
      subst y. exact (Hnotin Hyl).
Qed.

Definition dconv_pairs_L (n : nat) : list (nat * nat) :=
  flat_map (fun d => map (fun a => (a, d / a)) (divisors d)) (divisors n).

Definition dconv_pairs_R (n : nat) : list (nat * nat) :=
  flat_map (fun a => map (fun b => (a, b)) (divisors (n / a))) (divisors n).

Lemma dconv_pairs_perm : forall n : nat,
  1 <= n -> Permutation (dconv_pairs_L n) (dconv_pairs_R n).
Proof.
  intros n Hn. apply NoDup_Permutation.
  - unfold dconv_pairs_L. apply NoDup_flat_map_disjoint.
    + unfold divisors. apply NoDup_filter, seq_NoDup.
    + intros d _. apply NoDup_map_inj.
      * intros x y _ _ Heq. injection Heq. auto.
      * unfold divisors. apply NoDup_filter, seq_NoDup.
    + intros d1 d2 [a b] Hd1 Hd2 Hz1 Hz2.
      apply in_map_iff in Hz1. destruct Hz1 as [a1 [E1 Ha1]]. injection E1 as Ea1 Eb1. subst a1.
      apply in_map_iff in Hz2. destruct Hz2 as [a2 [E2 Ha2]]. injection E2 as Ea2 Eb2. subst a2.
      apply divisors_spec in Ha1. destruct Ha1 as [[k1 Hk1] [Ha_pos _]].
      apply divisors_spec in Ha2. destruct Ha2 as [[k2 Hk2] _].
      assert (Ed1 : d1 / a = k1) by (rewrite Hk1, Nat.mul_comm; apply Nat.div_mul; lia).
      assert (Ed2 : d2 / a = k2) by (rewrite Hk2, Nat.mul_comm; apply Nat.div_mul; lia).
      lia.
  - unfold dconv_pairs_R. apply NoDup_flat_map_disjoint.
    + unfold divisors. apply NoDup_filter, seq_NoDup.
    + intros a _. apply NoDup_map_inj.
      * intros x y _ _ Heq. injection Heq. auto.
      * unfold divisors. apply NoDup_filter, seq_NoDup.
    + intros a1 a2 [u v] _ _ Hz1 Hz2.
      apply in_map_iff in Hz1. destruct Hz1 as [b1 [E1 _]].
      apply in_map_iff in Hz2. destruct Hz2 as [b2 [E2 _]].
      congruence.
  - intros [a b]. unfold dconv_pairs_L, dconv_pairs_R.
    rewrite !in_flat_map. split.
    + intros [d [Hdn Hmap]].
      apply in_map_iff in Hmap. destruct Hmap as [a' [E Ha']].
      injection E as Ea Eb. subst a' b.
      apply divisors_spec in Hdn. destruct Hdn as [[c Hc] [Hd1 Hdn_le]].
      apply divisors_spec in Ha'. destruct Ha' as [[b' Hb'] [Ha1 Had_le]].
      assert (Hb_eq : d / a = b') by (rewrite Hb', Nat.mul_comm; apply Nat.div_mul; lia).
      rewrite Hb_eq.
      exists a. split.
      * apply divisors_spec. split; [exists (b' * c); lia | lia].
      * apply in_map_iff. exists b'. split; [reflexivity|].
        apply divisors_spec.
        assert (Hna : n / a = b' * c).
        { assert (Hn_eq : n = (b' * c) * a) by lia.
          rewrite Hn_eq. apply Nat.div_mul. lia. }
        rewrite Hna. split; [exists c; lia | nia].
    + intros [a' [Han Hmap]].
      apply in_map_iff in Hmap. destruct Hmap as [b' [E Hb']].
      injection E as Ea Eb. subst a' b'.
      apply divisors_spec in Han. destruct Han as [[q Hq] [Ha1 Han_le]].
      assert (Hna : n / a = q) by (rewrite Hq, Nat.mul_comm; apply Nat.div_mul; lia).
      rewrite Hna in Hb'.
      apply divisors_spec in Hb'. destruct Hb' as [[c Hc] [Hb1 Hbq_le]].
      exists (a * b). split.
      * apply divisors_spec. split; [exists c; lia | nia].
      * apply in_map_iff. exists a. split.
        -- f_equal. rewrite Nat.mul_comm. apply Nat.div_mul. lia.
        -- apply divisors_spec. split; [exists b; reflexivity | nia].
Qed.

Lemma Zsum_flat_map {A B : Type} : forall (g : B -> Z) (h : A -> list B) (l : list A),
  fold_right Z.add 0%Z (map g (flat_map h l)) =
  fold_right Z.add 0%Z (map (fun x => fold_right Z.add 0%Z (map g (h x))) l).
Proof.
  intros g h l. induction l as [|x l IH]; simpl.
  - reflexivity.
  - rewrite map_app, Zsum_app, IH. reflexivity.
Qed.

(** General associativity of Dirichlet convolution for all n >= 1. *)
Theorem dconv_assoc : forall (f g h : nat -> Z) (n : nat),
  1 <= n -> dconv (dconv f g) h n = dconv f (dconv g h) n.
Proof.
  intros f g h n Hn.
  set (term := fun p : nat * nat =>
    let '(a, b) := p in (f a * g b * h ((n / (a * b))%nat))%Z).
  pose proof (Permutation_map term (dconv_pairs_perm n Hn)) as Hmp.
  apply Zsum_perm in Hmp.
  assert (HL : fold_right Z.add 0%Z (map term (dconv_pairs_L n)) = dconv (dconv f g) h n).
  { unfold dconv_pairs_L. rewrite Zsum_flat_map. unfold dconv at 1.
    f_equal. apply map_ext_in. intros d Hd.
    apply divisors_spec in Hd. destruct Hd as [_ [Hd1 _]].
    unfold dconv. rewrite Zsum_mul_r, !map_map.
    f_equal. apply map_ext_in. intros a Ha.
    apply divisors_spec in Ha. destruct Ha as [[b Hb] [Ha1 _]].
    assert (Hda : d / a = b) by (rewrite Hb, Nat.mul_comm; apply Nat.div_mul; lia).
    unfold term. rewrite Hda, <- Hb. reflexivity. }
  assert (HR : fold_right Z.add 0%Z (map term (dconv_pairs_R n)) = dconv f (dconv g h) n).
  { unfold dconv_pairs_R. rewrite Zsum_flat_map. unfold dconv at 1.
    f_equal. apply map_ext_in. intros a Ha.
    apply divisors_spec in Ha. destruct Ha as [_ [Ha1 _]].
    unfold dconv. rewrite Zsum_mul_l, !map_map.
    f_equal. apply map_ext_in. intros b Hb.
    unfold term. rewrite Nat.Div0.div_div. ring. }
  rewrite <- HL, <- HR. exact Hmp.
Qed.

(* ========================================================================= *)
(*  PART III: MULTIPLICATIVE FUNCTIONS & DIVISOR PRODUCT BIJECTION           *)
(* ========================================================================= *)

Definition is_multiplicative_Z (f : nat -> Z) : Prop :=
  f 1 = 1%Z /\
  forall m n : nat, 1 <= m -> 1 <= n -> Nat.gcd m n = 1 ->
    f (m * n) = (f m * f n)%Z.

Lemma coprime_divisors_remain_coprime : forall m n d1 d2 : nat,
  Nat.gcd m n = 1 -> divides d1 m -> divides d2 n -> Nat.gcd d1 d2 = 1.
Proof.
  intros m n d1 d2 Hcop Hd1 Hd2.
  apply divides_iff_Ndivide in Hd1.
  apply divides_iff_Ndivide in Hd2.
  assert (Hg : Nat.divide (Nat.gcd d1 d2) (Nat.gcd m n)).
  { apply Nat.gcd_greatest.
    - apply Nat.divide_trans with d1; [apply Nat.gcd_divide_l | exact Hd1].
    - apply Nat.divide_trans with d2; [apply Nat.gcd_divide_r | exact Hd2]. }
  rewrite Hcop in Hg. apply Nat.divide_1_r in Hg. exact Hg.
Qed.

Lemma divisor_of_coprime_mul_splits : forall m n d : nat,
  1 <= m -> 1 <= n -> Nat.gcd m n = 1 -> divides d (m * n) ->
  d = Nat.gcd d m * Nat.gcd d n.
Proof.
  intros m n d Hm Hn Hcop Hdmn.
  apply divides_antisym.
  - apply divides_iff_Ndivide.
    destruct (Nat.eq_dec d 0) as [->|Hd0].
    + destruct Hdmn as [k Hk]. simpl in Hk. nia.
    + set (g1 := Nat.gcd d m).
      assert (Hg1_d : Nat.divide g1 d) by apply Nat.gcd_divide_l.
      assert (Hg1_m : Nat.divide g1 m) by apply Nat.gcd_divide_r.
      assert (Hg1_pos : g1 <> 0).
      { intro Hz. unfold g1 in Hz. apply Nat.gcd_eq_0_l in Hz. lia. }
      destruct Hg1_d as [d' Hd'].
      destruct Hg1_m as [m' Hm'].
      fold g1 in Hd', Hm'.
      assert (Hcop' : Nat.gcd d' m' = 1).
      { remember (Nat.gcd d' m') as c eqn:Hc.
        assert (Hcg1 : Nat.divide (c * g1) g1).
        { unfold g1. apply Nat.gcd_greatest.
          - destruct (Nat.gcd_divide_l d' m') as [u Hu]. rewrite <- Hc in Hu.
            exists u. unfold g1 in Hd'. nia.
          - destruct (Nat.gcd_divide_r d' m') as [v Hv]. rewrite <- Hc in Hv.
            exists v. unfold g1 in Hm'. nia. }
        destruct Hcg1 as [w Hw].
        destruct w as [|w']; [simpl in Hw; lia|].
        destruct c as [|[|c']]; nia. }
      assert (Hd'_mn : Nat.divide d' (m' * n)).
      { destruct Hdmn as [k Hk]. exists k.
        assert (Heq : g1 * (m' * n) = g1 * (k * d')) by nia.
        apply (proj1 (Nat.mul_cancel_l (m' * n) (k * d') g1 Hg1_pos)) in Heq.
        exact Heq. }
      assert (Hd'_n : Nat.divide d' n).
      { apply (Nat.gauss d' m' n).
        - exact Hd'_mn.
        - exact Hcop'. }
      assert (Hd'_g2 : Nat.divide d' (Nat.gcd d n)).
      { apply Nat.gcd_greatest.
        - exists g1. nia.
        - exact Hd'_n. }
      destruct Hd'_g2 as [t Ht].
      exists t. unfold g1 in Hd'. nia.
  - apply coprime_divides_mul.
    + apply (coprime_divisors_remain_coprime m n); [exact Hcop | | ];
        apply divides_iff_Ndivide, Nat.gcd_divide_r.
    + apply divides_iff_Ndivide, Nat.gcd_divide_l.
    + apply divides_iff_Ndivide, Nat.gcd_divide_l.
Qed.

(** Divisors of m*n for coprime m, n correspond bijectively to pairs of divisors. *)
Theorem divisors_coprime_bijection : forall m n : nat,
  1 <= m -> 1 <= n -> Nat.gcd m n = 1 ->
  Permutation (divisors (m * n))
              (map (fun p : nat * nat => fst p * snd p)
                   (list_prod (divisors m) (divisors n))).
Proof.
  intros m n Hm Hn Hcop.
  apply NoDup_Permutation.
  - unfold divisors. apply NoDup_filter, seq_NoDup.
  - apply NoDup_map_inj.
    + intros [d1 d2] [e1 e2] Hp1 Hp2 Heq. simpl in Heq.
      apply in_prod_iff in Hp1. destruct Hp1 as [Hd1 Hd2].
      apply in_prod_iff in Hp2. destruct Hp2 as [He1 He2].
      apply divisors_spec in Hd1. apply divisors_spec in Hd2.
      apply divisors_spec in He1. apply divisors_spec in He2.
      assert (H1 : divides d1 e1).
      { apply divides_iff_Ndivide.
        apply (Nat.gauss d1 e2 e1).
        - exists d2. nia.
        - apply (coprime_divisors_remain_coprime m n); tauto. }
      assert (H2 : divides e1 d1).
      { apply divides_iff_Ndivide.
        apply (Nat.gauss e1 d2 d1).
        - exists e2. nia.
        - apply (coprime_divisors_remain_coprime m n); tauto. }
      assert (Ed : d1 = e1) by (apply divides_antisym; assumption).
      subst e1. f_equal. nia.
    + apply NoDup_list_prod; unfold divisors; apply NoDup_filter, seq_NoDup.
  - intro d. split; intro Hd.
    + apply divisors_spec in Hd. destruct Hd as [Hdmn [Hd1 _]].
      apply in_map_iff. exists (Nat.gcd d m, Nat.gcd d n). split.
      * simpl. symmetry. apply (divisor_of_coprime_mul_splits m n d Hm Hn Hcop Hdmn).
      * apply in_prod_iff. split; apply divisors_spec.
        -- assert (Hgm : divides (Nat.gcd d m) m) by (apply divides_iff_Ndivide, Nat.gcd_divide_r).
           split; [exact Hgm|].
           assert (Hpos : Nat.gcd d m <> 0) by (intro Hz; apply Nat.gcd_eq_0_l in Hz; lia).
           destruct Hgm as [km Hkm].
           remember (Nat.gcd d m) as gm. destruct km; nia.
        -- assert (Hgn : divides (Nat.gcd d n) n) by (apply divides_iff_Ndivide, Nat.gcd_divide_r).
           split; [exact Hgn|].
           assert (Hpos : Nat.gcd d n <> 0) by (intro Hz; apply Nat.gcd_eq_0_l in Hz; lia).
           destruct Hgn as [kn Hkn].
           remember (Nat.gcd d n) as gn. destruct kn; nia.
    + apply in_map_iff in Hd. destruct Hd as [[d1 d2] [<- Hprod]]. simpl.
      apply in_prod_iff in Hprod. destruct Hprod as [Hd1 Hd2].
      apply divisors_spec in Hd1. destruct Hd1 as [[k1 Hk1] [H1a H1b]].
      apply divisors_spec in Hd2. destruct Hd2 as [[k2 Hk2] [H2a H2b]].
      apply divisors_spec. split; [exists (k1 * k2); nia | nia].
Qed.

Lemma Zsum_list_prod : forall (f1 f2 : nat -> Z) (l1 l2 : list nat),
  fold_right Z.add 0%Z (map (fun p : nat * nat => (f1 (fst p) * f2 (snd p))%Z)
                            (list_prod l1 l2)) =
  (fold_right Z.add 0%Z (map f1 l1) * fold_right Z.add 0%Z (map f2 l2))%Z.
Proof.
  intros f1 f2 l1 l2. induction l1 as [|a l1 IH]; simpl.
  - lia.
  - rewrite map_app, Zsum_app, IH, map_map. simpl.
    rewrite Z.mul_add_distr_r, (Zsum_mul_l (f1 a)), map_map. reflexivity.
Qed.

(** Convolution with [arith_one] preserves multiplicativity. *)
Theorem dconv_one_multiplicative : forall f : nat -> Z,
  is_multiplicative_Z f -> is_multiplicative_Z (fun n => dconv f arith_one n).
Proof.
  intros f [Hf1 Hfmul]. split.
  - unfold dconv, divisors, arith_one. simpl. rewrite Hf1. lia.
  - intros m n Hm Hn Hcop.
    rewrite !dconv_one_r.
    pose proof (Permutation_map f (divisors_coprime_bijection m n Hm Hn Hcop)) as Hmp.
    apply Zsum_perm in Hmp. rewrite Hmp, map_map.
    transitivity (fold_right Z.add 0%Z
      (map (fun p : nat * nat => (f (fst p) * f (snd p))%Z)
           (list_prod (divisors m) (divisors n)))).
    + f_equal. apply map_ext_in. intros [d1 d2] Hp. simpl.
      apply in_prod_iff in Hp. destruct Hp as [Hd1 Hd2].
      apply divisors_spec in Hd1. apply divisors_spec in Hd2.
      apply Hfmul; [tauto | tauto | ].
      apply (coprime_divisors_remain_coprime m n); tauto.
    + apply Zsum_list_prod.
Qed.

Lemma coprime_pow_of_not_divides : forall p a m : nat,
  is_prime p -> ~ divides p m -> Nat.gcd (p ^ a) m = 1.
Proof.
  intros p a m Hp Hnd.
  remember (Nat.gcd (p ^ a) m) as g eqn:Hg.
  destruct (Nat.le_gt_cases 2 g) as [Hg2 | Hg1].
  - exfalso.
    assert (Hq_p : is_prime (smallest_factor g)) by (apply smallest_factor_prime; exact Hg2).
    assert (Hq_g : divides (smallest_factor g) g) by (apply smallest_factor_divides; exact Hg2).
    assert (Hg_pa : divides g (p ^ a)) by (rewrite Hg; apply divides_iff_Ndivide, Nat.gcd_divide_l).
    assert (Hg_m : divides g m) by (rewrite Hg; apply divides_iff_Ndivide, Nat.gcd_divide_r).
    assert (Hq_eq : smallest_factor g = p).
    { apply (prime_divides_pow p (smallest_factor g) a Hp Hq_p).
      apply divides_trans with g; assumption. }
    apply Hnd. rewrite <- Hq_eq. apply divides_trans with g; assumption.
  - assert (Hp2 : 2 <= p) by (destruct Hp; assumption).
    assert (Hpa0 : p ^ a <> 0) by (apply Nat.pow_nonzero; lia).
    assert (Hg0 : g <> 0) by (intro Hz; rewrite Hz in Hg; symmetry in Hg; apply Nat.gcd_eq_0_l in Hg; lia).
    lia.
Qed.

(** Two multiplicative functions agreeing on all prime powers p^k (k >= 1) agree on all n >= 1. *)
Theorem multiplicative_eq_from_prime_powers : forall F G : nat -> Z,
  is_multiplicative_Z F ->
  is_multiplicative_Z G ->
  (forall p k : nat, is_prime p -> 1 <= k -> F (p ^ k) = G (p ^ k)) ->
  forall n : nat, 1 <= n -> F n = G n.
Proof.
  intros F G [HF1 HFmul] [HG1 HGmul] Hpp n.
  induction n as [n IH] using lt_wf_ind. intro Hn1.
  destruct (Nat.eq_dec n 1) as [->|Hne1]; [lia|].
  assert (Hn2 : 2 <= n) by lia.
  set (p := smallest_factor n).
  assert (Hp : is_prime p) by (apply smallest_factor_prime; exact Hn2).
  assert (Hp2 : 2 <= p) by (destruct Hp; assumption).
  assert (Hpn : divides p n) by (apply smallest_factor_divides; exact Hn2).
  destruct (max_pow_exists p n Hp2 Hn1) as [a [Hpa Hnpa]].
  assert (Ha1 : 1 <= a).
  { destruct a as [|a']; [|lia].
    exfalso. apply Hnpa. simpl. rewrite Nat.mul_1_r. exact Hpn. }
  destruct Hpa as [m Hm].
  assert (Hm1 : 1 <= m) by (destruct m; simpl in Hm; lia).
  assert (Hnd_pm : ~ divides p m).
  { intros [t Ht]. apply Hnpa. exists t.
    rewrite Hm, Ht, Nat.pow_succ_r'. ring. }
  assert (Hcop : Nat.gcd (p ^ a) m = 1)
    by (apply coprime_pow_of_not_divides; assumption).
  assert (Hpa_ge2 : 2 <= p ^ a) by (apply pow_ge_2; assumption).
  assert (Hm_lt : m < n) by nia.
  rewrite Hm.
  rewrite HFmul by (try lia; exact Hcop).
  rewrite HGmul by (try lia; exact Hcop).
  rewrite (Hpp p a Hp Ha1).
  rewrite (IH m Hm_lt Hm1).
  reflexivity.
Qed.

(* ========================================================================= *)
(*  PART IV: DIVISORS OF A PRIME POWER & SPECIFICATION OF MOBIUS mu          *)
(* ========================================================================= *)

Lemma divides_prime_pow_iff : forall p k d : nat,
  is_prime p ->
  (divides d (p ^ k) <-> exists j, j <= k /\ d = p ^ j).
Proof.
  intros p k. induction k as [|k IH]; intros d Hp.
  - simpl. split.
    + intro Hd. assert (d <= 1) by (apply divides_le; [lia | exact Hd]).
      destruct Hd as [c Hc]. exists 0. simpl. nia.
    + intros [j [Hj ->]]. assert (j = 0) by lia. subst j. simpl. apply divides_1.
  - split.
    + intro Hd. destruct (Nat.eq_dec d 1) as [->|Hne1].
      * exists 0. split; [lia | reflexivity].
      * assert (Hd0 : d <> 0).
        { intro Hz. subst d. destruct Hd as [c Hc]. simpl in Hc.
          assert (Hp2 : 2 <= p) by (destruct Hp; assumption).
          pose proof (Nat.pow_nonzero p (S k) ltac:(lia)) as Hnz. exact (Hnz Hc). }
        assert (Hd2 : 2 <= d) by lia.
        set (q := smallest_factor d).
        assert (Hq : is_prime q) by (apply smallest_factor_prime; exact Hd2).
        assert (Hqd : divides q d) by (apply smallest_factor_divides; exact Hd2).
        assert (Hqp : q = p).
        { apply (prime_divides_pow p q (S k) Hp Hq).
          apply divides_trans with d; assumption. }
        rewrite Hqp in Hqd.
        destruct Hqd as [d' Hd'].
        assert (Hd'_pk : divides d' (p ^ k)).
        { apply (divides_mul_cancel_l p); [destruct Hp; lia|].
          rewrite <- Hd', <- Nat.pow_succ_r'. exact Hd. }
        apply (IH d' Hp) in Hd'_pk.
        destruct Hd'_pk as [j [Hj ->]].
        exists (S j). split; [lia|]. rewrite Hd', Nat.pow_succ_r'. reflexivity.
    + intros [j [Hj ->]]. apply divides_pow_le. exact Hj.
Qed.

Lemma divisors_prime_pow : forall p k : nat,
  is_prime p ->
  Permutation (divisors (p ^ k)) (map (Nat.pow p) (seq 0 (S k))).
Proof.
  intros p k Hp.
  assert (Hp2 : 2 <= p) by (destruct Hp; assumption).
  assert (Hpk1 : 1 <= p ^ k) by (pose proof (Nat.pow_nonzero p k ltac:(lia)); lia).
  apply NoDup_Permutation.
  - unfold divisors. apply NoDup_filter, seq_NoDup.
  - apply NoDup_map_inj.
    + intros i j _ _ Heq.
      destruct (Nat.lt_trichotomy i j) as [Hlt | [He | Hgt]]; [|exact He|].
      * exfalso. assert (p ^ i < p ^ j) by (apply Nat.pow_lt_mono_r; lia). lia.
      * exfalso. assert (p ^ j < p ^ i) by (apply Nat.pow_lt_mono_r; lia). lia.
    + apply seq_NoDup.
  - intro d. split; intro Hd.
    + apply divisors_spec in Hd. destruct Hd as [Hdiv _].
      apply (divides_prime_pow_iff p k d Hp) in Hdiv.
      destruct Hdiv as [j [Hj ->]].
      apply in_map_iff. exists j. split; [reflexivity | apply in_seq; lia].
    + apply in_map_iff in Hd. destruct Hd as [j [<- Hj]].
      apply in_seq in Hj. apply divisors_spec.
      assert (Hdiv : divides (p ^ j) (p ^ k)) by (apply divides_pow_le; lia).
      split; [exact Hdiv|].
      split; [pose proof (Nat.pow_nonzero p j ltac:(lia)); remember (p ^ j) as pj; lia |
              destruct Hdiv as [kd Hkd];
              pose proof (Nat.pow_nonzero p k ltac:(lia)) as Hpk0;
              remember (p ^ j) as pj; remember (p ^ k) as pk;
              destruct kd; nia].
Qed.

Lemma factorize_mobius_eq_algo : forall n : nat,
  MobiusDirichlet.factorize n = PrimesAsAlgorithm.factorize n.
Proof.
  unfold MobiusDirichlet.factorize, PrimesAsAlgorithm.factorize.
  assert (Haux : forall fuel m,
    MobiusDirichlet.factorize_aux fuel m = PrimesAsAlgorithm.factorize_aux fuel m).
  { induction fuel as [|f IH]; intro m; simpl; [reflexivity|].
    destruct m as [|[|m']]; [reflexivity | reflexivity | simpl; f_equal; apply IH]. }
  intro n. apply Haux.
Qed.

Lemma no_dup_bool_iff : forall l : list nat,
  no_dup_bool l = true <-> NoDup l.
Proof.
  induction l as [|x l IH]; simpl.
  - split; [intro; constructor | reflexivity].
  - rewrite andb_true_iff, negb_true_iff, IH.
    split.
    + intros [Hex Hnd]. constructor; [|exact Hnd].
      intro Hin. assert (Ht : existsb (Nat.eqb x) l = true).
      { apply existsb_exists. exists x. split; [exact Hin | apply Nat.eqb_refl]. }
      congruence.
    + intro Hnd. inversion Hnd as [|y l' Hnotin Hndl]; subst.
      split; [|exact Hndl].
      destruct (existsb (Nat.eqb x) l) eqn:E; [|reflexivity].
      exfalso. apply existsb_exists in E. destruct E as [z [Hz Heq]].
      apply Nat.eqb_eq in Heq. subst z. exact (Hnotin Hz).
Qed.

Lemma repeat_prod : forall p k : nat,
  prod_list (repeat p k) = p ^ k.
Proof.
  intros p k. induction k as [|k IH]; simpl; [reflexivity | rewrite IH; reflexivity].
Qed.

Lemma repeat_primes : forall p k : nat,
  is_prime p -> Forall is_prime (repeat p k).
Proof.
  intros p k Hp. induction k as [|k IH]; simpl; constructor; assumption.
Qed.

(** [mu] at a prime equals -1. *)
Theorem mu_prime : forall p : nat,
  is_prime p -> mu p = (-1)%Z.
Proof.
  intros p Hp.
  assert (Hp2 : 2 <= p) by (destruct Hp; assumption).
  assert (Hperm : Permutation [p] (PrimesAsAlgorithm.factorize p)).
  { apply factorize_canonical; [lia | constructor; [exact Hp | constructor] | simpl; lia]. }
  assert (Hlen : length (PrimesAsAlgorithm.factorize p) = 1).
  { rewrite <- (Permutation_length Hperm). reflexivity. }
  assert (Hnd : NoDup (PrimesAsAlgorithm.factorize p)).
  { apply (Permutation_NoDup Hperm). constructor; [simpl; tauto | constructor]. }
  unfold mu. rewrite factorize_mobius_eq_algo.
  destruct (Nat.eqb p 0) eqn:E0; [apply Nat.eqb_eq in E0; lia|].
  assert (Hndb : no_dup_bool (PrimesAsAlgorithm.factorize p) = true)
    by (apply no_dup_bool_iff; exact Hnd).
  rewrite Hndb, Hlen. reflexivity.
Qed.

(** [mu] vanishes on every prime power p^k with k >= 2. *)
Theorem mu_prime_power_gt1 : forall p k : nat,
  is_prime p -> 2 <= k -> mu (p ^ k) = 0%Z.
Proof.
  intros p k Hp Hk.
  assert (Hp2 : 2 <= p) by (destruct Hp; assumption).
  assert (Hpk2 : 2 <= p ^ k) by (apply pow_ge_2; lia).
  assert (Hperm : Permutation (repeat p k) (PrimesAsAlgorithm.factorize (p ^ k))).
  { apply factorize_canonical; [lia | apply repeat_primes; exact Hp | apply repeat_prod]. }
  assert (Hnnd : ~ NoDup (PrimesAsAlgorithm.factorize (p ^ k))).
  { intro Hnd. apply (Permutation_NoDup (Permutation_sym Hperm)) in Hnd.
    destruct k as [|[|k']]; [lia | lia | ].
    simpl in Hnd. inversion Hnd as [|x l Hnotin _]; subst.
    apply Hnotin. left. reflexivity. }
  unfold mu. rewrite factorize_mobius_eq_algo.
  destruct (Nat.eqb (p ^ k) 0) eqn:E0; [apply Nat.eqb_eq in E0; lia|].
  destruct (no_dup_bool (PrimesAsAlgorithm.factorize (p ^ k))) eqn:End; [|reflexivity].
  exfalso. apply Hnnd, no_dup_bool_iff, End.
Qed.

Lemma prod_list_in_divides : forall (x : nat) (l : list nat),
  In x l -> divides x (prod_list l).
Proof.
  intros x l. induction l as [|a l IH]; simpl; intro Hin.
  - contradiction.
  - destruct Hin as [->|Hin].
    + exists (prod_list l). reflexivity.
    + destruct (IH Hin) as [k Hk]. exists (a * k). rewrite Hk. ring.
Qed.

Lemma NoDup_app_iff {A : Type} : forall l1 l2 : list A,
  (forall x, In x l1 -> ~ In x l2) ->
  (NoDup (l1 ++ l2) <-> NoDup l1 /\ NoDup l2).
Proof.
  intros l1 l2 Hdisj. induction l1 as [|a l1 IH]; simpl.
  - split; [intro H; split; [constructor | exact H] | intros [_ H]; exact H].
  - split.
    + intro H. inversion H as [|x l Hnotin Hnd]; subst.
      rewrite in_app_iff in Hnotin.
      assert (Hsub : forall x, In x l1 -> ~ In x l2)
        by (intros x Hx; apply Hdisj; right; exact Hx).
      apply IH in Hnd; [|exact Hsub]. destruct Hnd as [H1 H2].
      split; [constructor; [tauto | exact H1] | exact H2].
    + intros [H1 H2]. inversion H1 as [|x l Hnotin Hnd1]; subst.
      constructor.
      * rewrite in_app_iff. intros [Hin | Hin]; [exact (Hnotin Hin)|].
        exact (Hdisj a (or_introl eq_refl) Hin).
      * apply IH; [intros x Hx; apply Hdisj; right; exact Hx | split; assumption].
Qed.

Lemma even_sign_add : forall a b : nat,
  (if Nat.even (a + b) then 1%Z else (-1)%Z) =
  ((if Nat.even a then 1%Z else (-1)%Z) *
   (if Nat.even b then 1%Z else (-1)%Z))%Z.
Proof.
  intros a b. rewrite Nat.even_add.
  destruct (Nat.even a), (Nat.even b); reflexivity.
Qed.

(** [mu] is multiplicative on all coprime m, n >= 1. *)
Theorem mu_multiplicative : is_multiplicative_Z mu.
Proof.
  split; [vm_compute; reflexivity|].
  intros m n Hm Hn Hcop.
  destruct (factorize_spec m Hm) as [Hpm Hprodm].
  destruct (factorize_spec n Hn) as [Hpn Hprodn].
  assert (Hprod_app : prod_list (PrimesAsAlgorithm.factorize m ++ PrimesAsAlgorithm.factorize n) = m * n).
  { assert (Hgen : forall l1 l2, prod_list (l1 ++ l2) = prod_list l1 * prod_list l2).
    { induction l1 as [|x l1 IH]; intro l2; simpl; [lia | rewrite IH; ring]. }
    rewrite Hgen, Hprodm, Hprodn. reflexivity. }
  assert (Hperm : Permutation (PrimesAsAlgorithm.factorize m ++ PrimesAsAlgorithm.factorize n)
                              (PrimesAsAlgorithm.factorize (m * n))).
  { apply factorize_canonical.
    - nia.
    - apply Forall_app. split; assumption.
    - exact Hprod_app. }
  assert (Hdisj : forall x, In x (PrimesAsAlgorithm.factorize m) -> ~ In x (PrimesAsAlgorithm.factorize n)).
  { intros x Hxm Hxn.
    assert (Hpx : is_prime x) by (rewrite Forall_forall in Hpm; apply Hpm, Hxm).
    assert (Hdm : divides x m) by (rewrite <- Hprodm; apply prod_list_in_divides, Hxm).
    assert (Hdn : divides x n) by (rewrite <- Hprodn; apply prod_list_in_divides, Hxn).
    assert (Hdg : Nat.divide x (Nat.gcd m n)).
    { apply Nat.gcd_greatest; apply divides_iff_Ndivide; assumption. }
    rewrite Hcop in Hdg. apply Nat.divide_1_r in Hdg.
    destruct Hpx as [Hx2 _]. lia. }
  assert (Hlen : length (PrimesAsAlgorithm.factorize (m * n)) =
                 length (PrimesAsAlgorithm.factorize m) + length (PrimesAsAlgorithm.factorize n)).
  { rewrite <- (Permutation_length Hperm), length_app. reflexivity. }
  assert (Hnd_eq : no_dup_bool (PrimesAsAlgorithm.factorize (m * n)) =
                   andb (no_dup_bool (PrimesAsAlgorithm.factorize m))
                        (no_dup_bool (PrimesAsAlgorithm.factorize n))).
  { destruct (andb (no_dup_bool (PrimesAsAlgorithm.factorize m))
                   (no_dup_bool (PrimesAsAlgorithm.factorize n))) eqn:E.
    - apply andb_true_iff in E. destruct E as [E1 E2].
      apply no_dup_bool_iff in E1. apply no_dup_bool_iff in E2.
      apply no_dup_bool_iff.
      apply (Permutation_NoDup Hperm).
      apply (proj2 (NoDup_app_iff _ _ Hdisj)). split; assumption.
    - destruct (no_dup_bool (PrimesAsAlgorithm.factorize (m * n))) eqn:Emn; [|reflexivity].
      apply no_dup_bool_iff in Emn.
      apply (Permutation_NoDup (Permutation_sym Hperm)) in Emn.
      apply (proj1 (NoDup_app_iff _ _ Hdisj)) in Emn.
      destruct Emn as [N1 N2].
      apply no_dup_bool_iff in N1. apply no_dup_bool_iff in N2.
      rewrite N1, N2 in E. discriminate. }
  unfold mu.
  rewrite (factorize_mobius_eq_algo (m * n)),
          (factorize_mobius_eq_algo m),
          (factorize_mobius_eq_algo n).
  assert (Em : Nat.eqb m 0 = false) by (apply Nat.eqb_neq; lia).
  assert (En : Nat.eqb n 0 = false) by (apply Nat.eqb_neq; lia).
  assert (Emn : Nat.eqb (m * n) 0 = false) by (apply Nat.eqb_neq; nia).
  rewrite Em, En, Emn, Hnd_eq, Hlen.
  destruct (no_dup_bool (PrimesAsAlgorithm.factorize m)),
           (no_dup_bool (PrimesAsAlgorithm.factorize n)); simpl; try lia.
  apply even_sign_add.
Qed.

(** Agreement of computable [MobiusDirichlet.mu] with the 1..30 table [MobiusSpin.mobius_val]. *)
Example mu_agrees_with_spin_table :
  forall n : nat, In n (seq 1 30) -> mu n = MobiusSpin.mobius_val n.
Proof.
  intros n H. simpl in H.
  repeat (destruct H as [<- | H]; [vm_compute; reflexivity | ]).
  contradiction.
Qed.

(* ========================================================================= *)
(*  PART V: GENERAL MOBIUS IDENTITY, MOBIUS INVERSION & GAUSS TOTIENT SUM    *)
(* ========================================================================= *)

Lemma arith_eps_multiplicative : is_multiplicative_Z arith_eps.
Proof.
  split; [reflexivity|].
  intros m n Hm Hn _. unfold arith_eps.
  destruct (Nat.eq_dec m 1) as [->|Hm1]; destruct (Nat.eq_dec n 1) as [->|Hn1].
  - reflexivity.
  - rewrite Nat.mul_1_l. change (Nat.eqb 1 1) with true.
    apply Nat.eqb_neq in Hn1. rewrite Hn1. lia.
  - rewrite Nat.mul_1_r. change (Nat.eqb 1 1) with true.
    apply Nat.eqb_neq in Hm1. rewrite Hm1. lia.
  - assert (Hmn1 : m * n <> 1) by nia.
    apply Nat.eqb_neq in Hm1. apply Nat.eqb_neq in Hn1. apply Nat.eqb_neq in Hmn1.
    rewrite Hm1, Hn1, Hmn1. lia.
Qed.

Lemma arith_id_multiplicative : is_multiplicative_Z arith_id.
Proof.
  split; [reflexivity|].
  intros m n _ _ _. unfold arith_id. apply Nat2Z.inj_mul.
Qed.

Lemma phi_Z_multiplicative : is_multiplicative_Z phi_Z.
Proof.
  split; [vm_compute; reflexivity|].
  intros m n Hm Hn Hcop. unfold phi_Z.
  destruct (Nat.eq_dec m 1) as [->|Hm1].
  - rewrite Nat.mul_1_l. change (phi 1) with 1. lia.
  - destruct (Nat.eq_dec n 1) as [->|Hn1].
    + rewrite Nat.mul_1_r. change (phi 1) with 1. lia.
    + rewrite phi_mult by (try lia; exact Hcop). apply Nat2Z.inj_mul.
Qed.

(** *** FUNDAMENTAL MOBIUS IDENTITY FOR ALL n >= 1 *** *)
Theorem mobius_sum_general : forall n : nat,
  1 <= n -> dconv mu arith_one n = arith_eps n.
Proof.
  apply multiplicative_eq_from_prime_powers.
  - apply dconv_one_multiplicative, mu_multiplicative.
  - exact arith_eps_multiplicative.
  - intros p k Hp Hk.
    assert (Hp2 : 2 <= p) by (destruct Hp; assumption).
    assert (Hpk2 : 2 <= p ^ k) by (apply pow_ge_2; assumption).
    unfold arith_eps.
    assert (Hne1 : Nat.eqb (p ^ k) 1 = false) by (apply Nat.eqb_neq; lia).
    rewrite Hne1.
    rewrite dconv_one_r.
    pose proof (Permutation_map mu (divisors_prime_pow p k Hp)) as Hmp.
    apply Zsum_perm in Hmp. rewrite Hmp, map_map.
    destruct k as [|m]; [lia|].
    change (seq 0 (S (S m))) with (0 :: 1 :: seq 2 m).
    cbn [map fold_right]. change (p ^ 0) with 1. rewrite Nat.pow_1_r.
    assert (Hmu1 : mu 1 = 1%Z) by (vm_compute; reflexivity).
    rewrite Hmu1, (mu_prime p Hp).
    rewrite (Zsum_zero nat (fun x => mu (p ^ x)) (seq 2 m)).
    + lia.
    + intros j Hj. apply in_seq in Hj. apply mu_prime_power_gt1; [exact Hp | lia].
Qed.

Lemma dconv_ext_l : forall (f1 f2 g : nat -> Z) (n : nat),
  (forall d, 1 <= d -> f1 d = f2 d) -> dconv f1 g n = dconv f2 g n.
Proof.
  intros f1 f2 g n Hext. unfold dconv. f_equal. apply map_ext_in.
  intros d Hd. apply divisors_spec in Hd. rewrite (Hext d (proj1 (proj2 Hd))). reflexivity.
Qed.

Lemma dconv_ext_r : forall (f g1 g2 : nat -> Z) (n : nat),
  1 <= n ->
  (forall d, 1 <= d -> g1 d = g2 d) -> dconv f g1 n = dconv f g2 n.
Proof.
  intros f g1 g2 n Hn Hext. unfold dconv. f_equal. apply map_ext_in.
  intros d Hd. apply divisors_spec in Hd. destruct Hd as [Hdd [Hd1 _]].
  destruct (divisor_complement n d Hdd Hd1 Hn) as [_ [Hnd1 _]].
  rewrite (Hext (n / d) Hnd1). reflexivity.
Qed.

(** *** GENERAL MOBIUS INVERSION THEOREM FOR ALL ARITHMETIC FUNCTIONS *** *)
Theorem mobius_inversion_iff : forall f g : nat -> Z,
  (forall n : nat, 1 <= n -> g n = dconv f arith_one n) <->
  (forall n : nat, 1 <= n -> f n = dconv g mu n).
Proof.
  intros f g. split; intros H n Hn.
  - rewrite (dconv_ext_l g (dconv f arith_one) mu n H).
    rewrite (dconv_assoc f arith_one mu n Hn).
    rewrite (dconv_ext_r f (dconv arith_one mu) arith_eps n Hn).
    + symmetry. apply dconv_eps_r. exact Hn.
    + intros d Hd. rewrite (dconv_comm arith_one mu d Hd). apply mobius_sum_general. exact Hd.
  - rewrite (dconv_ext_l f (dconv g mu) arith_one n H).
    rewrite (dconv_assoc g mu arith_one n Hn).
    rewrite (dconv_ext_r g (dconv mu arith_one) arith_eps n Hn).
    + symmetry. apply dconv_eps_r. exact Hn.
    + intros d Hd. apply mobius_sum_general. exact Hd.
Qed.

Lemma filter_negb_length {A : Type} : forall (P : A -> bool) (l : list A),
  length (filter (fun x => negb (P x)) l) + length (filter P l) = length l.
Proof.
  intros P l. induction l as [|x l IH]; simpl; [reflexivity|].
  destruct (P x); simpl; lia.
Qed.

(** Euler's totient on a prime power: phi(p^(m+1)) = p^(m+1) - p^m. *)
Theorem phi_prime_power : forall p m : nat,
  is_prime p -> phi (p ^ S m) = p ^ S m - p ^ m.
Proof.
  intros p m Hp.
  assert (Hp2 : 2 <= p) by (destruct Hp; assumption).
  assert (Hpm1 : 1 <= p ^ m)
    by (pose proof (Nat.pow_nonzero p m ltac:(lia)) as Hnz; remember (p ^ m) as pm; lia).
  unfold phi.
  assert (Hext : filter (fun k => coprime_bool (p ^ S m) k) (seq 1 (p ^ S m)) =
                 filter (fun k => negb (divides_bool p k)) (seq 1 (p ^ S m))).
  { apply filter_ext_in. intros k Hk.
    destruct (divides_bool p k) eqn:Ed; cbn [negb].
    - destruct (coprime_bool (p ^ S m) k) eqn:Ec; [|reflexivity].
      exfalso. apply coprime_bool_correct in Ec. unfold coprime, gcd in Ec.
      apply divides_bool_true_inv in Ed; [|lia].
      assert (Hdp : divides p (p ^ S m)) by (rewrite Nat.pow_succ_r'; apply divides_mul_l).
      assert (Hg : Nat.divide p (Nat.gcd (p ^ S m) k))
        by (apply Nat.gcd_greatest; apply divides_iff_Ndivide; assumption).
      rewrite Ec in Hg. apply Nat.divide_1_r in Hg. lia.
    - apply coprime_bool_correct. unfold coprime, gcd.
      apply coprime_pow_of_not_divides; [exact Hp|].
      intro Hd. apply divides_bool_true in Hd; [congruence | lia]. }
  rewrite Hext.
  assert (Hmults : Permutation (filter (divides_bool p) (seq 1 (p ^ S m)))
                               (map (Nat.mul p) (seq 1 (p ^ m)))).
  { apply NoDup_Permutation.
    - apply NoDup_filter, seq_NoDup.
    - apply NoDup_map_inj; [intros x y _ _ Heq; nia | apply seq_NoDup].
    - intro k. rewrite filter_In, in_seq, in_map_iff. split.
      + intros [Hk Hd]. apply divides_bool_true_inv in Hd; [|lia].
        destruct Hd as [t ->]. exists t. split; [reflexivity | apply in_seq].
        rewrite Nat.pow_succ_r' in Hk. remember (p ^ m) as pm. nia.
      + intros [t [<- Ht]]. apply in_seq in Ht. split.
        * rewrite Nat.pow_succ_r'. remember (p ^ m) as pm. nia.
        * apply divides_bool_true; [lia | exists t; reflexivity]. }
  pose proof (Permutation_length Hmults) as HlenM.
  rewrite length_map, length_seq in HlenM.
  pose proof (filter_negb_length (divides_bool p) (seq 1 (p ^ S m))) as Hsum.
  rewrite HlenM, length_seq in Hsum.
  lia.
Qed.

Lemma sum_phi_prime_powers : forall p k : nat,
  is_prime p ->
  fold_right Z.add 0%Z (map (fun j => phi_Z (p ^ j)) (seq 0 (S k))) = Z.of_nat (p ^ k).
Proof.
  intros p k Hp.
  assert (Hp2 : 2 <= p) by (destruct Hp; assumption).
  induction k as [|k IH].
  - vm_compute. reflexivity.
  - replace (seq 0 (S (S k))) with (seq 0 (S k) ++ [S k])
      by (replace (S (S k)) with (S k + 1) by lia; rewrite seq_app; reflexivity).
    rewrite map_app, Zsum_app, IH. cbn [map fold_right].
    unfold phi_Z. rewrite (phi_prime_power p k Hp).
    assert (Hle : p ^ k <= p ^ S k) by (apply Nat.pow_le_mono_r; lia).
    rewrite Nat2Z.inj_sub by exact Hle. lia.
Qed.

(** *** GAUSS TOTIENT SUM FOR ALL n >= 1: sum_{d|n} phi(d) = n *** *)
Theorem gauss_totient_sum_general : forall n : nat,
  1 <= n -> dconv phi_Z arith_one n = arith_id n.
Proof.
  apply multiplicative_eq_from_prime_powers.
  - apply dconv_one_multiplicative, phi_Z_multiplicative.
  - exact arith_id_multiplicative.
  - intros p k Hp Hk.
    rewrite dconv_one_r.
    pose proof (Permutation_map phi_Z (divisors_prime_pow p k Hp)) as Hmp.
    apply Zsum_perm in Hmp. rewrite Hmp, map_map.
    apply (sum_phi_prime_powers p k Hp).
Qed.

(** *** MOBIUS FORMULA FOR EULER'S TOTIENT FOR ALL n >= 1: phi(n) = sum_{d|n} (n/d)*mu(d) *** *)
Corollary mobius_inversion_phi_general : forall n : nat,
  1 <= n -> phi_Z n = dconv arith_id mu n.
Proof.
  intros n Hn.
  apply (proj1 (mobius_inversion_iff phi_Z arith_id)); [|exact Hn].
  intros m Hm. symmetry. apply gauss_totient_sum_general. exact Hm.
Qed.

(** Capstone summary of the completed Bezout-Dirichlet-Mobius layer. *)
Theorem dirichlet_mobius_complete_summary :
  (forall a b : nat,
     let '(u, v) := ext_gcd a b in
     (u * Z.of_nat a + v * Z.of_nat b = Z.of_nat (Nat.gcd a b))%Z) /\
  (forall a b : nat, Bezout.gcd a b = Bezout.gcd b a) /\
  (forall f g h n, 1 <= n -> dconv (dconv f g) h n = dconv f (dconv g h) n) /\
  (forall n, 1 <= n -> dconv mu arith_one n = arith_eps n) /\
  (forall f g : nat -> Z,
     (forall n, 1 <= n -> g n = dconv f arith_one n) <->
     (forall n, 1 <= n -> f n = dconv g mu n)) /\
  (forall n, 1 <= n -> dconv phi_Z arith_one n = arith_id n) /\
  (forall n, 1 <= n -> phi_Z n = dconv arith_id mu n).
Proof.
  split; [exact ext_gcd_bezout|].
  split; [exact bezout_gcd_comm|].
  split; [exact dconv_assoc|].
  split; [exact mobius_sum_general|].
  split; [exact mobius_inversion_iff|].
  split; [exact gauss_totient_sum_general|].
  exact mobius_inversion_phi_general.
Qed.
