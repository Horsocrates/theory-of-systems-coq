(** * ChebyshevPsiBounds.v — Legendre Valuations, Chebyshev Bounds on psi_exp & pi(x), and Bertrand's Postulate
    Elements: p-adic valuations [vp p n]; binomial coefficients [binom n k];
              primorials [primorial x]; [psi_exp x = lcm_upto x]; [pi x]; [next_prime n].
    Roles:    [vp p]        -> exact p-adic exponent extractor on naturals;
              [binom (2n) n]-> central binomial carrier linking factorials to prime powers;
              [primorial x] -> product of all primes p <= x (exponentiated Chebyshev theta);
              [psi_exp x]   -> exponentiated Chebyshev psi = lcm(1..x).
    Rules:    Legendre's formula vp_p(n!) = sum_{j>=1} floor(n / p^j);
              (2n+1) * C(2n, n) divides psi_exp(2n+1), hence 4^n <= psi_exp(2n+1);
              primorial(x) <= 4^x for all x;
              two-sided quantitative Chebyshev bounds on pi(x) in O(x / log2 x);
              Erdos's prime-power decomposition of C(2n, n) + Landau's 12-prime chain
              yield full constructive Bertrand's Postulate (forall n >= 1, exists prime p
              with n < p <= 2n) and linear next-prime bound next_prime n <= 2n.
    Status:   complete, constructive, 0 axioms, 0 Admitted (pure Peano arithmetic, no Reals).

    STATUS: 75 Qed, 0 Admitted, 0 axioms
    Author: Horsocrates | Date: December 2026
*)

From Stdlib Require Import List.
From Stdlib Require Import PeanoNat.
From Stdlib Require Import Bool.
From Stdlib Require Import Lia.
From Stdlib Require Import Arith.
From Stdlib Require Import Factorial.
Import ListNotations.

From ToS Require Import stdlib.Primes.
From ToS Require Import numbertheory.PrimeFactorization.
From ToS Require Import numbertheory.EuclidInfinitude.
From ToS Require Import numbertheory.PrimeCounting.
From ToS Require Import numbertheory.PrimesAsAlgorithm.
From ToS Require Import numbertheory.VonMangoldt.
From ToS Require Import numbertheory.MangoldtIdentity.
From ToS Require Import numbertheory.PsiExpLcm.

Open Scope nat_scope.

(* ========================================================================= *)
(*  PART I: FINITE SUMS, PRODUCTS & LIST BOUNDS                              *)
(* ========================================================================= *)

Definition sum_list (l : list nat) : nat := fold_right Nat.add 0 l.

Lemma sum_list_app : forall l1 l2 : list nat,
  sum_list (l1 ++ l2) = sum_list l1 + sum_list l2.
Proof.
  intros l1 l2. induction l1 as [|x l1 IH]; simpl; [reflexivity | lia].
Qed.

Lemma sum_list_le_map : forall {A : Type} (f g : A -> nat) (l : list A),
  (forall x, In x l -> f x <= g x) ->
  sum_list (map f l) <= sum_list (map g l).
Proof.
  intros A f g l H. induction l as [|x l IH]; simpl; [lia|].
  assert (Hx : f x <= g x) by (apply H; left; reflexivity).
  assert (Hl : sum_list (map f l) <= sum_list (map g l))
    by (apply IH; intros y Hy; apply H; right; exact Hy).
  lia.
Qed.

Lemma sum_list_ext_in : forall {A : Type} (f g : A -> nat) (l : list A),
  (forall x, In x l -> f x = g x) ->
  sum_list (map f l) = sum_list (map g l).
Proof.
  intros A f g l H. induction l as [|x l IH]; simpl; [reflexivity|].
  rewrite (H x (or_introl eq_refl)).
  f_equal. apply IH. intros y Hy. apply H. right. exact Hy.
Qed.

Lemma sum_list_map_add : forall {A : Type} (f g : A -> nat) (l : list A),
  sum_list (map (fun x => f x + g x) l) = sum_list (map f l) + sum_list (map g l).
Proof.
  intros A f g l. induction l as [|x l IH]; simpl; [reflexivity | lia].
Qed.

Lemma sum_list_map_mul_l : forall {A : Type} (c : nat) (f : A -> nat) (l : list A),
  sum_list (map (fun x => c * f x) l) = c * sum_list (map f l).
Proof.
  intros A c f l. induction l as [|x l IH]; [simpl; lia|].
  change (sum_list (map (fun y => c * f y) (x :: l)))
    with (c * f x + sum_list (map (fun y => c * f y) l)).
  change (sum_list (map f (x :: l))) with (f x + sum_list (map f l)).
  rewrite IH. ring.
Qed.

Lemma sum_list_const_0 : forall {A : Type} (l : list A),
  sum_list (map (fun _ => 0) l) = 0.
Proof.
  intros A l. induction l as [|x l IH]; simpl; [reflexivity | exact IH].
Qed.

Lemma prod_list_pos : forall l : list nat,
  (forall x, In x l -> 1 <= x) -> 1 <= prod_list l.
Proof.
  intros l H. induction l as [|x l IH]; [simpl; lia|].
  rewrite prod_cons.
  assert (Hx : 1 <= x) by (apply H; left; reflexivity).
  assert (Hl : 1 <= prod_list l) by (apply IH; intros y Hy; apply H; right; exact Hy).
  nia.
Qed.

Lemma prod_list_le_map : forall {A : Type} (f g : A -> nat) (l : list A),
  (forall x, In x l -> f x <= g x) ->
  prod_list (map f l) <= prod_list (map g l).
Proof.
  intros A f g l H. induction l as [|x l IH]; [simpl; lia|].
  simpl map. rewrite !prod_cons.
  apply Nat.mul_le_mono.
  - apply H. left. reflexivity.
  - apply IH. intros y Hy. apply H. right. exact Hy.
Qed.

Lemma prod_list_map_mul : forall {A : Type} (f g : A -> nat) (l : list A),
  prod_list (map (fun x => f x * g x) l) =
  prod_list (map f l) * prod_list (map g l).
Proof.
  intros A f g l. induction l as [|x l IH]; [simpl; lia|].
  simpl map. rewrite !prod_cons, IH. nia.
Qed.

Lemma prod_list_map_filter : forall {A : Type} (P : A -> bool) (f : A -> nat) (l : list A),
  prod_list (map f (filter P l)) =
  prod_list (map (fun x => if P x then f x else 1) l).
Proof.
  intros A P f l. induction l as [|x l IH]; [simpl; reflexivity|].
  simpl filter. destruct (P x) eqn:EP.
  - cbn [map]. rewrite EP, !prod_cons, IH. reflexivity.
  - cbn [map]. rewrite EP, prod_cons, IH. lia.
Qed.

Lemma prod_list_ub_pow : forall (B : nat) (l : list nat),
  (forall x, In x l -> x <= B) ->
  prod_list l <= B ^ length l.
Proof.
  intros B l H. induction l as [|x l IH]; [simpl; lia|].
  simpl length. rewrite prod_cons, Nat.pow_succ_r'.
  apply Nat.mul_le_mono.
  - apply H. left. reflexivity.
  - apply IH. intros y Hy. apply H. right. exact Hy.
Qed.

Lemma prod_list_lb_pow : forall (B : nat) (l : list nat),
  (forall x, In x l -> B <= x) ->
  B ^ length l <= prod_list l.
Proof.
  intros B l H. induction l as [|x l IH]; [simpl; lia|].
  simpl length. rewrite prod_cons, Nat.pow_succ_r'.
  apply Nat.mul_le_mono.
  - apply H. left. reflexivity.
  - apply IH. intros y Hy. apply H. right. exact Hy.
Qed.

Lemma filter_length_le : forall {A : Type} (P : A -> bool) (l : list A),
  length (filter P l) <= length l.
Proof.
  intros A P l. induction l as [|x l IH]; simpl; [lia|].
  destruct (P x); simpl; lia.
Qed.

Lemma pi_le_pred : forall x : nat, 1 <= x -> 1 + pi x <= x.
Proof.
  intros x Hx. unfold pi, sieve.
  pose proof (filter_length_le is_prime_bool (seq 2 (x - 1))) as Hle.
  rewrite length_seq in Hle. lia.
Qed.

(* ========================================================================= *)
(*  PART II: COMPUTABLE p-ADIC VALUATION & CANONICAL PRIME-POWER PRODUCT     *)
(* ========================================================================= *)

Fixpoint vp_aux (fuel p n : nat) : nat :=
  match fuel with
  | O => O
  | S f => if divides_bool p n then S (vp_aux f p (n / p)) else O
  end.

Definition vp (p n : nat) : nat := vp_aux n p n.

Lemma vp_aux_spec : forall fuel p n : nat,
  2 <= p -> 1 <= n -> n <= fuel ->
  divides (p ^ vp_aux fuel p n) n /\ ~ divides (p ^ S (vp_aux fuel p n)) n.
Proof.
  induction fuel as [|f IH]; intros p n Hp Hn Hfuel; [lia|].
  cbn [vp_aux]. destruct (divides_bool p n) eqn:Ed.
  - apply divides_bool_true_inv in Ed; [|lia].
    destruct Ed as [k Hk].
    assert (Hk1 : 1 <= k) by nia.
    assert (Hkn : k < n) by nia.
    assert (Hq : n / p = k) by (rewrite Hk, Nat.mul_comm; apply Nat.div_mul; lia).
    rewrite Hq.
    destruct (IH p k Hp Hk1 ltac:(lia)) as [Hd Hnd].
    split.
    + rewrite Hk, Nat.pow_succ_r'. apply divides_mul_mono_l. exact Hd.
    + intro Hbad. apply Hnd.
      apply (divides_mul_cancel_l p); [lia|].
      rewrite <- Nat.pow_succ_r', <- Hk. exact Hbad.
  - split.
    + simpl. apply divides_1.
    + rewrite Nat.pow_1_r. intro Hbad.
      apply divides_bool_true in Hbad; [congruence | lia].
Qed.

Theorem vp_spec : forall p n : nat,
  2 <= p -> 1 <= n ->
  divides (p ^ vp p n) n /\ ~ divides (p ^ S (vp p n)) n.
Proof.
  intros p n Hp Hn. unfold vp. apply vp_aux_spec; [exact Hp | exact Hn | lia].
Qed.

Lemma vp_unique : forall p n a : nat,
  2 <= p -> 1 <= n ->
  divides (p ^ a) n -> ~ divides (p ^ S a) n ->
  vp p n = a.
Proof.
  intros p n a Hp Hn Hda Hnda.
  destruct (vp_spec p n Hp Hn) as [Hdv Hndv].
  destruct (Nat.lt_trichotomy (vp p n) a) as [Hlt | [Heq | Hgt]].
  - exfalso. apply Hndv. apply divides_trans with (p ^ a); [|exact Hda].
    apply divides_pow_le. lia.
  - exact Heq.
  - exfalso. apply Hnda. apply divides_trans with (p ^ vp p n); [|exact Hdv].
    apply divides_pow_le. lia.
Qed.

Lemma vp_le_iff_divides : forall p n j : nat,
  2 <= p -> 1 <= n ->
  (j <= vp p n <-> divides (p ^ j) n).
Proof.
  intros p n j Hp Hn.
  destruct (vp_spec p n Hp Hn) as [Hdv Hndv].
  split.
  - intro Hle. apply divides_trans with (p ^ vp p n); [apply divides_pow_le; exact Hle | exact Hdv].
  - intro Hdj. destruct (Nat.le_gt_cases j (vp p n)) as [Hle | Hgt]; [exact Hle|].
    exfalso. apply Hndv. apply divides_trans with (p ^ j); [apply divides_pow_le; lia | exact Hdj].
Qed.

Lemma vp_upper_n : forall p n : nat,
  2 <= p -> 1 <= n -> vp p n <= n.
Proof.
  intros p n Hp Hn.
  destruct (vp_spec p n Hp Hn) as [Hd _].
  apply divides_le in Hd; [|lia].
  pose proof (Nat.pow_gt_lin_r p (vp p n) Hp) as Hlin.
  lia.
Qed.

Lemma vp_1 : forall p : nat, 2 <= p -> vp p 1 = 0.
Proof.
  intros p Hp. apply vp_unique; [exact Hp | lia | simpl; apply divides_1 |].
  rewrite Nat.pow_1_r. intro Hd. apply divides_le in Hd; lia.
Qed.

Lemma vp_zero_of_not_divides : forall p n : nat,
  2 <= p -> 1 <= n -> ~ divides p n -> vp p n = 0.
Proof.
  intros p n Hp Hn Hnd.
  apply vp_unique; [exact Hp | exact Hn | simpl; apply divides_1 |].
  rewrite Nat.pow_1_r. exact Hnd.
Qed.

Lemma vp_cofactor : forall p n : nat,
  2 <= p -> 1 <= n ->
  exists m : nat, n = p ^ vp p n * m /\ ~ divides p m /\ 1 <= m.
Proof.
  intros p n Hp Hn.
  destruct (vp_spec p n Hp Hn) as [[m Hm] Hnd].
  set (v := vp p n) in *.
  exists m. split; [exact Hm|]. split.
  - intros [t Ht]. apply Hnd. exists t.
    rewrite Hm, Ht, Nat.pow_succ_r'. ring.
  - destruct m; [rewrite Nat.mul_0_r in Hm; lia | lia].
Qed.

Theorem vp_mul : forall p a b : nat,
  is_prime p -> 1 <= a -> 1 <= b ->
  vp p (a * b) = vp p a + vp p b.
Proof.
  intros p a b Hp Ha Hb.
  assert (Hp2 : 2 <= p) by (destruct Hp; assumption).
  destruct (vp_cofactor p a Hp2 Ha) as [a' [Ea [Hna Ha1]]].
  destruct (vp_cofactor p b Hp2 Hb) as [b' [Eb [Hnb Hb1]]].
  set (va := vp p a) in *.
  set (vb := vp p b) in *.
  apply vp_unique; [exact Hp2 | nia | |].
  - exists (a' * b'). rewrite Ea, Eb, Nat.pow_add_r. ring.
  - intro Hbad.
    assert (Heq : a * b = p ^ (va + vb) * (a' * b'))
      by (rewrite Ea, Eb, Nat.pow_add_r; ring).
    rewrite Heq in Hbad.
    assert (Hpd : divides p (a' * b')).
    { apply (divides_mul_cancel_l (p ^ (va + vb)));
        [apply Nat.pow_nonzero; lia|].
      replace (p ^ (va + vb) * p) with (p ^ S (va + vb))
        by (rewrite Nat.pow_succ_r'; apply Nat.mul_comm).
      exact Hbad. }
    destruct (euclid_lemma p a' b' Hp Hpd) as [H | H]; [exact (Hna H) | exact (Hnb H)].
Qed.

Lemma vp_prime_pow_same : forall p k : nat,
  is_prime p -> vp p (p ^ k) = k.
Proof.
  intros p k Hp.
  assert (Hp2 : 2 <= p) by (destruct Hp; assumption).
  assert (Hpk : 1 <= p ^ k) by (apply pow_ge_1; lia).
  apply vp_unique; [exact Hp2 | exact Hpk | apply divides_refl; lia |].
  intro Hbad. apply divides_le in Hbad; [|lia].
  rewrite Nat.pow_succ_r' in Hbad. remember (p ^ k) as pk. nia.
Qed.

Lemma vp_prime_pow_other : forall q p k : nat,
  is_prime q -> is_prime p -> q <> p -> vp q (p ^ k) = 0.
Proof.
  intros q p k Hq Hp Hne.
  assert (Hq2 : 2 <= q) by (destruct Hq; assumption).
  assert (Hp2 : 2 <= p) by (destruct Hp; assumption).
  apply vp_zero_of_not_divides; [exact Hq2 | apply pow_ge_1; lia |].
  intro Hd. apply (prime_divides_pow p q k Hp Hq) in Hd. exact (Hne Hd).
Qed.

(** Divisibility criterion via p-adic valuations across all primes. *)
Theorem divides_from_vp : forall a b : nat,
  1 <= a -> 1 <= b ->
  (forall p : nat, is_prime p -> divides (p ^ vp p a) b) ->
  divides a b.
Proof.
  intros a0 b0 Ha0 Hb0 Hvp0.
  cut (forall fuel a b,
         a <= fuel -> 1 <= a -> 1 <= b ->
         (forall p : nat, is_prime p -> divides (p ^ vp p a) b) ->
         divides a b).
  { intro Hgen. exact (Hgen a0 a0 b0 (le_n a0) Ha0 Hb0 Hvp0). }
  induction fuel as [|fuel IH]; intros a b Hle Ha Hb Hvp; [lia|].
  destruct (Nat.eq_dec a 1) as [-> | Ha2]; [apply divides_1|].
  assert (Hge2 : 2 <= a) by lia.
  pose (p := smallest_factor a).
  assert (Hp : is_prime p) by (unfold p; apply smallest_factor_prime; exact Hge2).
  assert (Hp2 : 2 <= p) by (destruct Hp; assumption).
  assert (Hpa : divides p a) by (unfold p; apply smallest_factor_divides; exact Hge2).
  destruct (vp_cofactor p a Hp2 Ha) as [m [Em [Hnm Hm1]]].
  set (va := vp p a) in *.
  assert (Hv1 : 1 <= va).
  { destruct va as [|v]; [|lia].
    simpl in Em. exfalso. apply Hnm. replace m with a by lia. exact Hpa. }
  assert (Hpk2 : 2 <= p ^ va) by (apply pow_ge_2; assumption).
  assert (Hma : m < a) by (remember (p ^ va) as pv; nia).
  destruct (Hvp p Hp) as [b' Hb'].
  fold va in Hb'.
  assert (Hb'1 : 1 <= b') by (destruct b'; [rewrite Nat.mul_0_r in Hb'; lia | lia]).
  assert (Hdiv_m : divides m b').
  { apply (IH m b' ltac:(lia) Hm1 Hb'1).
    intros q Hq.
    destruct (Nat.eq_dec q p) as [-> | Hqp].
    - rewrite (vp_zero_of_not_divides p m Hp2 Hm1 Hnm). simpl. apply divides_1.
    - assert (Hvq : vp q a = vp q m).
      { rewrite Em, (vp_mul q (p ^ va) m Hq ltac:(lia) Hm1).
        rewrite (vp_prime_pow_other q p va Hq Hp Hqp). lia. }
      pose proof (Hvp q Hq) as Hqb.
      rewrite Hvq, Hb' in Hqb.
      apply (coprime_pow_divides q (vp q m) (p ^ va) b' Hq); [|exact Hqb].
      intro Hqd. apply (prime_divides_pow p q va Hp Hq) in Hqd. exact (Hqp Hqd). }
  destruct Hdiv_m as [c Hc].
  exists c. rewrite Hb', Hc, Em. ring.
Qed.

Lemma vp_prod_list : forall p (l : list nat),
  is_prime p ->
  (forall x, In x l -> 1 <= x) ->
  vp p (prod_list l) = sum_list (map (vp p) l).
Proof.
  intros p l Hp Hall.
  assert (Hp2 : 2 <= p) by (destruct Hp; assumption).
  induction l as [|x l IH].
  - simpl. apply vp_1. exact Hp2.
  - simpl map. simpl sum_list. rewrite prod_cons.
    assert (Hx : 1 <= x) by (apply Hall; left; reflexivity).
    assert (Hl : forall y, In y l -> 1 <= y)
      by (intros y Hy; apply Hall; right; exact Hy).
    rewrite (vp_mul p x (prod_list l) Hp Hx (prod_list_pos l Hl)).
    rewrite (IH Hl). reflexivity.
Qed.

Lemma sieve_NoDup : forall N : nat, NoDup (sieve N).
Proof.
  intro N. unfold sieve. apply NoDup_filter, seq_NoDup.
Qed.

Lemma in_sieve_prime : forall N p : nat,
  In p (sieve N) -> is_prime p /\ p <= N.
Proof.
  intros N p Hin. apply in_sieve_iff in Hin.
  destruct Hin as [[H2 Hle] Hpb].
  split; [apply is_prime_bool_iff; exact Hpb | exact Hle].
Qed.

Lemma sum_list_indicator_nodup : forall (q : nat) (k : nat) (l : list nat),
  NoDup l ->
  sum_list (map (fun p => if Nat.eq_dec q p then k else 0) l) =
  (if in_dec Nat.eq_dec q l then k else 0).
Proof.
  intros q k l Hnd. induction Hnd as [|x l Hnin Hnd IH].
  - reflexivity.
  - change (sum_list (map (fun p => if Nat.eq_dec q p then k else 0) (x :: l)))
      with ((if Nat.eq_dec q x then k else 0) +
            sum_list (map (fun p => if Nat.eq_dec q p then k else 0) l)).
    rewrite IH.
    destruct (Nat.eq_dec q x) as [Heq | Hne].
    + subst x.
      destruct (in_dec Nat.eq_dec q l) as [Hin | _]; [exfalso; exact (Hnin Hin) |].
      destruct (in_dec Nat.eq_dec q (q :: l)) as [_ | Hout]; [lia | exfalso; apply Hout; left; reflexivity].
    + destruct (in_dec Nat.eq_dec q l) as [Hin | Hout].
      * destruct (in_dec Nat.eq_dec q (x :: l)) as [_ | Hbad]; [lia | exfalso; apply Hbad; right; exact Hin].
      * destruct (in_dec Nat.eq_dec q (x :: l)) as [[Hx | Hl] | _];
          [exfalso; exact (Hne (eq_sym Hx)) | exfalso; exact (Hout Hl) | lia].
Qed.

(** Canonical representation of any positive natural over the prime sieve up to N. *)
Theorem prod_prime_powers_sieve : forall n N : nat,
  1 <= n ->
  (forall p : nat, is_prime p -> divides p n -> p <= N) ->
  n = prod_list (map (fun p => p ^ vp p n) (sieve N)).
Proof.
  intros n N Hn Hbound.
  set (P := prod_list (map (fun p => p ^ vp p n) (sieve N))).
  assert (HP1 : 1 <= P).
  { unfold P. apply prod_list_pos. intros x Hx.
    apply in_map_iff in Hx. destruct Hx as [p [<- Hp]].
    apply in_sieve_prime in Hp. destruct Hp as [[Hp2 _] _].
    apply pow_ge_1. lia. }
  assert (Hvp_eq : forall q : nat, is_prime q -> vp q P = vp q n).
  { intros q Hq.
    assert (Hq2 : 2 <= q) by (destruct Hq; assumption).
    unfold P. rewrite vp_prod_list; [|exact Hq |].
    2: { intros x Hx. apply in_map_iff in Hx. destruct Hx as [p [<- Hp]].
         apply in_sieve_prime in Hp. destruct Hp as [[Hp2 _] _].
         apply pow_ge_1; lia. }
    rewrite map_map.
    rewrite (sum_list_ext_in _ (fun p => if Nat.eq_dec q p then vp q n else 0)).
    2: { intros p Hp. apply in_sieve_prime in Hp. destruct Hp as [Hpr _].
         destruct (Nat.eq_dec q p) as [-> | Hne].
         - apply vp_prime_pow_same. exact Hpr.
         - apply vp_prime_pow_other; assumption. }
    rewrite sum_list_indicator_nodup by apply sieve_NoDup.
    destruct (in_dec Nat.eq_dec q (sieve N)) as [Hin | Hnin].
    - reflexivity.
    - symmetry. apply vp_zero_of_not_divides; [exact Hq2 | exact Hn |].
      intro Hdiv. apply Hnin. apply in_sieve_iff.
      split; [split; [exact Hq2 | apply (Hbound q Hq Hdiv)] |].
      apply is_prime_bool_iff. exact Hq. }
  apply divides_antisym.
  - apply divides_from_vp; [exact Hn | exact HP1 |].
    intros q Hq. rewrite <- (Hvp_eq q Hq).
    apply (vp_spec q P); [destruct Hq; assumption | exact HP1].
  - apply divides_from_vp; [exact HP1 | exact Hn |].
    intros q Hq. rewrite (Hvp_eq q Hq).
    apply (vp_spec q n); [destruct Hq; assumption | exact Hn].
Qed.

(* ========================================================================= *)
(*  PART III: LEGENDRE'S FORMULA FOR vp p (fact n)                           *)
(* ========================================================================= *)

Lemma div_succ_step : forall D n : nat,
  1 <= D ->
  (S n) / D = n / D + (if divides_bool D (S n) then 1 else 0).
Proof.
  intros D n HD.
  pose proof (Nat.div_mod n D ltac:(lia)) as Hdm.
  pose proof (Nat.mod_upper_bound n D ltac:(lia)) as Hrem.
  remember (n / D) as q eqn:Eq.
  remember (n mod D) as r eqn:Er.
  destruct (Nat.eq_dec (S r) D) as [HrD | HrD].
  - assert (HSn : S n = D * (q + 1)) by nia.
    assert (Hdb : divides_bool D (S n) = true)
      by (apply divides_bool_true; [lia | exists (q + 1); exact HSn]).
    rewrite Hdb, HSn, Nat.mul_comm, Nat.div_mul by lia. lia.
  - assert (Hnd : ~ divides D (S n)).
    { intros [k Hk].
      destruct (Nat.le_gt_cases k q) as [Hle | Hgt].
      - assert (D * k <= D * q) by (apply Nat.mul_le_mono_l; exact Hle). lia.
      - assert (D * (q + 1) <= D * k) by (apply Nat.mul_le_mono_l; lia). nia. }
    assert (Hdb : divides_bool D (S n) = false)
      by (apply divides_bool_false; [lia | exact Hnd]).
    rewrite Hdb.
    assert (HSn : S n = D * q + S r) by lia.
    rewrite (Nat.div_unique (S n) D q (S r) ltac:(lia) HSn). lia.
Qed.

Lemma sum_prefix_ones : forall a K : nat,
  a <= K ->
  sum_list (map (fun j => if j <=? a then 1 else 0) (seq 1 K)) = a.
Proof.
  intros a K. revert a. induction K as [|K IH]; intros a Ha.
  - assert (a = 0) by lia. subst a. reflexivity.
  - rewrite seq_S. simpl (1 + K).
    rewrite map_app, sum_list_app. cbn [map sum_list fold_right].
    destruct (Nat.eq_dec a (S K)) as [-> | Hne].
    + assert (Hle : (S K <=? S K) = true) by (apply Nat.leb_le; lia).
      rewrite Hle.
      rewrite (sum_list_ext_in _ (fun j => if j <=? K then 1 else 0)).
      * rewrite (IH K (le_n K)). lia.
      * intros j Hj. apply in_seq in Hj.
        assert (H1 : (j <=? S K) = true) by (apply Nat.leb_le; lia).
        assert (H2 : (j <=? K) = true) by (apply Nat.leb_le; lia).
        rewrite H1, H2. reflexivity.
    + assert (HaK : a <= K) by lia.
      assert (Hgt : (S K <=? a) = false) by (apply Nat.leb_gt; lia).
      rewrite Hgt, (IH a HaK). lia.
Qed.

(** *** LEGENDRE'S FORMULA: vp_p(n!) = sum_{j=1}^K floor(n / p^j) for any K >= n *** *)
Theorem legendre_vp_fact : forall p n K : nat,
  is_prime p -> n <= K ->
  vp p (fact n) = sum_list (map (fun j => n / p ^ j) (seq 1 K)).
Proof.
  intros p n K Hp. revert n.
  assert (Hp2 : 2 <= p) by (destruct Hp; assumption).
  induction n as [|n IH]; intro HnK.
  - simpl fact. rewrite (vp_1 p Hp2).
    rewrite (sum_list_ext_in _ (fun _ => 0)).
    + rewrite sum_list_const_0. reflexivity.
    + intros j _. apply Nat.div_small, pow_ge_1; lia.
  - replace (fact (S n)) with (S n * fact n) by reflexivity.
    assert (Hf1 : 1 <= fact n) by (pose proof (fact_neq_0 n); lia).
    rewrite (vp_mul p (S n) (fact n) Hp ltac:(lia) Hf1).
    rewrite (IH ltac:(lia)).
    rewrite (sum_list_ext_in (fun j => S n / p ^ j)
               (fun j => n / p ^ j + (if divides_bool (p ^ j) (S n) then 1 else 0))).
    2: { intros j _. apply div_succ_step. apply pow_ge_1; lia. }
    rewrite sum_list_map_add.
    assert (Hind : sum_list (map (fun j => if divides_bool (p ^ j) (S n) then 1 else 0) (seq 1 K)) =
                   vp p (S n)).
    { rewrite (sum_list_ext_in _ (fun j => if j <=? vp p (S n) then 1 else 0)).
      - apply sum_prefix_ones.
        pose proof (vp_upper_n p (S n) Hp2 ltac:(lia)). lia.
      - intros j Hj.
        assert (Hpjn : p ^ j <> 0) by (apply Nat.pow_nonzero; lia).
        destruct (j <=? vp p (S n)) eqn:Ej.
        + apply Nat.leb_le in Ej.
          apply (proj1 (vp_le_iff_divides p (S n) j Hp2 ltac:(lia))) in Ej.
          rewrite (divides_bool_true (p ^ j) (S n) Hpjn Ej). reflexivity.
        + apply Nat.leb_gt in Ej.
          assert (Hnd : ~ divides (p ^ j) (S n)).
          { intro Hd. apply (proj2 (vp_le_iff_divides p (S n) j Hp2 ltac:(lia))) in Hd. lia. }
          rewrite (divides_bool_false (p ^ j) (S n) Hpjn Hnd). reflexivity. }
    rewrite Hind. lia.
Qed.

(* ========================================================================= *)
(*  PART IV: BINOMIAL COEFFICIENTS, NAIR-CHEBYSHEV & PRIMORIAL <= 4^x        *)
(* ========================================================================= *)

Fixpoint binom (n k : nat) : nat :=
  match n, k with
  | _, O => 1
  | O, S _ => 0
  | S n', S k' => binom n' k' + binom n' (S k')
  end.

Lemma binom_0_r : forall n : nat, binom n 0 = 1.
Proof. destruct n; reflexivity. Qed.

Lemma binom_gt : forall n k : nat, n < k -> binom n k = 0.
Proof.
  induction n as [|n IH]; intros [|k] Hlt; simpl; try lia.
  rewrite (IH k ltac:(lia)), (IH (S k) ltac:(lia)). reflexivity.
Qed.

Lemma binom_diag : forall n : nat, binom n n = 1.
Proof.
  induction n as [|n IH]; simpl; [reflexivity|].
  rewrite IH, (binom_gt n (S n) ltac:(lia)). lia.
Qed.

Lemma binom_1_r : forall n : nat, binom n 1 = n.
Proof.
  induction n as [|n IH]; simpl; [reflexivity|].
  rewrite binom_0_r, IH. lia.
Qed.

Lemma binom_fact : forall n k : nat,
  k <= n -> binom n k * (fact k * fact (n - k)) = fact n.
Proof.
  induction n as [|n IH]; intros k Hk.
  - assert (k = 0) by lia. subst k. reflexivity.
  - destruct k as [|k].
    + rewrite binom_0_r, Nat.sub_0_r. simpl fact. lia.
    + destruct (Nat.eq_dec (S k) (S n)) as [Heq | Hne].
      * inversion Heq. subst k.
        rewrite binom_diag, Nat.sub_diag. simpl (fact 0). lia.
      * assert (Hklt : k < n) by lia.
        cbn [binom].
        rewrite Nat.mul_add_distr_r.
        replace (S n - S k) with (n - k) by lia.
        assert (H1 : binom n k * (fact (S k) * fact (n - k)) = (S k) * fact n).
        { change (fact (S k)) with (S k * fact k).
          rewrite <- (IH k ltac:(lia)). ring. }
        assert (H2 : binom n (S k) * (fact (S k) * fact (n - k)) = (n - k) * fact n).
        { replace (n - k) with (S (n - S k)) at 1 by lia.
          change (fact (S (n - S k))) with (S (n - S k) * fact (n - S k)).
          rewrite <- (IH (S k) ltac:(lia)).
          replace (S (n - S k)) with (n - k) by lia. ring. }
        rewrite H1, H2.
        rewrite <- Nat.mul_add_distr_r.
        change (fact (S n)) with (S n * fact n).
        f_equal. lia.
Qed.

Lemma binom_pos : forall n k : nat, k <= n -> 1 <= binom n k.
Proof.
  intros n k Hk.
  pose proof (binom_fact n k Hk) as Hf.
  pose proof (fact_neq_0 n) as Hfn.
  destruct (binom n k); [simpl in Hf; lia | lia].
Qed.

Lemma binom_sym : forall n k : nat, k <= n -> binom n k = binom n (n - k).
Proof.
  intros n k Hk.
  pose proof (binom_fact n k Hk) as H1.
  pose proof (binom_fact n (n - k) ltac:(lia)) as H2.
  replace (n - (n - k)) with k in H2 by lia.
  pose proof (fact_neq_0 k) as Hfk.
  pose proof (fact_neq_0 (n - k)) as Hfnk.
  assert (Hpos : fact k * fact (n - k) <> 0)
    by (remember (fact k); remember (fact (n - k)); nia).
  apply (proj1 (Nat.mul_cancel_r _ _ (fact k * fact (n - k)) Hpos)).
  rewrite H1, (Nat.mul_comm (fact k) (fact (n - k))), H2. reflexivity.
Qed.

Lemma binom_mul_step : forall n k : nat,
  (S k) * binom (S n) (S k) = (S n) * binom n k.
Proof.
  intros n k. destruct (Nat.le_gt_cases (S k) (S n)) as [Hle | Hgt].
  - pose proof (binom_fact (S n) (S k) Hle) as H1.
    pose proof (binom_fact n k ltac:(lia)) as H2.
    replace (S n - S k) with (n - k) in H1 by lia.
    change (fact (S n)) with (S n * fact n) in H1.
    change (fact (S k)) with (S k * fact k) in H1.
    rewrite <- H2 in H1.
    pose proof (fact_neq_0 k) as Hfk.
    pose proof (fact_neq_0 (n - k)) as Hfnk.
    assert (Hpos : fact k * fact (n - k) <> 0) by (remember (fact k); remember (fact (n - k)); nia).
    apply (proj1 (Nat.mul_cancel_r _ _ (fact k * fact (n - k)) Hpos)).
    assert (Heq : S k * binom (S n) (S k) * (fact k * fact (n - k)) =
                  binom (S n) (S k) * (S k * fact k * fact (n - k))) by ring.
    rewrite Heq, H1. ring.
  - rewrite (binom_gt (S n) (S k) Hgt), (binom_gt n k ltac:(lia)). lia.
Qed.

Lemma central_binom_step : forall n : nat,
  (S n) * binom (2 * S n) (S n) = 2 * (2 * n + 1) * binom (2 * n) n.
Proof.
  intro n.
  pose proof (binom_fact (2 * S n) (S n) ltac:(lia)) as H1.
  pose proof (binom_fact (2 * n) n ltac:(lia)) as H2.
  replace (2 * S n - S n) with (S n) in H1 by lia.
  replace (2 * n - n) with n in H2 by lia.
  replace (2 * S n) with (S (S (2 * n))) in H1 at 2 by lia.
  change (fact (S (S (2 * n)))) with (S (S (2 * n)) * (S (2 * n) * fact (2 * n))) in H1.
  change (fact (S n)) with (S n * fact n) in H1.
  rewrite <- H2 in H1.
  pose proof (fact_neq_0 n) as Hfn.
  assert (Hpos : S n * (fact n * fact n) <> 0) by (remember (fact n); nia).
  apply (proj1 (Nat.mul_cancel_r _ _ (S n * (fact n * fact n)) Hpos)).
  assert (Heq : S n * binom (2 * S n) (S n) * (S n * (fact n * fact n)) =
                binom (2 * S n) (S n) * (S n * fact n * (S n * fact n))) by ring.
  rewrite Heq, H1. ring.
Qed.

Theorem central_binom_lower_even : forall n : nat,
  1 <= n -> 4 ^ n <= (2 * n) * binom (2 * n) n.
Proof.
  intros n Hn. induction n as [|n IH]; [lia|].
  destruct (Nat.eq_dec n 0) as [-> | Hn0].
  - vm_compute. lia.
  - assert (IH' : 4 ^ n <= (2 * n) * binom (2 * n) n) by (apply IH; lia).
    pose proof (central_binom_step n) as Hstep.
    rewrite Nat.pow_succ_r'.
    remember (4 ^ n) as p4. remember (binom (2 * S n) (S n)) as b1.
    remember (binom (2 * n) n) as b0. nia.
Qed.

Theorem central_binom_scaled_ge_4_pow : forall n : nat,
  4 ^ n <= (2 * n + 1) * binom (2 * n) n.
Proof.
  intro n. destruct n as [|m].
  - vm_compute. lia.
  - pose proof (central_binom_lower_even (S m) ltac:(lia)) as H.
    remember (4 ^ S m) as p4. remember (binom (2 * S m) (S m)) as b1. nia.
Qed.

Lemma binom_row_sum : forall n : nat,
  sum_list (map (binom n) (seq 0 (S n))) = 2 ^ n.
Proof.
  induction n as [|n IH].
  - vm_compute. reflexivity.
  - change (seq 0 (S (S n))) with (0 :: seq 1 (S n)).
    rewrite <- (seq_shift (S n) 0).
    change (sum_list (map (binom (S n)) (0 :: map S (seq 0 (S n)))))
      with (1 + sum_list (map (binom (S n)) (map S (seq 0 (S n))))).
    rewrite map_map.
    change (fun x => binom (S n) (S x)) with (fun x => binom n x + binom n (S x)).
    rewrite sum_list_map_add.
    change (fun x => binom n x) with (binom n).
    rewrite IH.
    replace (map (fun x => binom n (S x)) (seq 0 (S n)))
      with (map (binom n) (seq 1 (S n)))
      by (rewrite <- (seq_shift (S n) 0), map_map; reflexivity).
    rewrite (seq_S n 1). simpl (1 + n).
    rewrite map_app, sum_list_app.
    change (sum_list (map (binom n) [S n])) with (binom n (S n) + 0).
    rewrite (binom_gt n (S n) ltac:(lia)).
    assert (Hrow := IH).
    replace (seq 0 (S n)) with (0 :: seq 1 n) in Hrow by reflexivity.
    change (sum_list (map (binom n) (0 :: seq 1 n)))
      with (binom n 0 + sum_list (map (binom n) (seq 1 n))) in Hrow.
    rewrite binom_0_r in Hrow.
    rewrite Nat.pow_succ_r'. lia.
Qed.

Lemma sum_list_two_entries : forall (f : nat -> nat) (a b : nat) (l : list nat),
  NoDup l -> In a l -> In b l -> a <> b ->
  f a + f b <= sum_list (map f l).
Proof.
  intros f a b l Hnd. revert a b.
  induction Hnd as [|x l Hnin Hnd IH]; intros a b Ha Hb Hab; [ contradiction |].
  simpl.
  destruct Ha as [-> | Ha]; destruct Hb as [-> | Hb].
  - exfalso. exact (Hab eq_refl).
  - assert (Hbin : f b <= sum_list (map f l)).
    { clear Hnin Hnd IH Hab. induction l as [|y l IHl]; [contradiction|].
      simpl in Hb |- *. destruct Hb as [-> | Hb]; [lia | specialize (IHl Hb); lia]. }
    lia.
  - assert (Hain : f a <= sum_list (map f l)).
    { clear Hnin Hnd IH Hab. induction l as [|y l IHl]; [contradiction|].
      simpl in Ha |- *. destruct Ha as [-> | Ha]; [lia | specialize (IHl Ha); lia]. }
    lia.
  - specialize (IH a b Ha Hb Hab). lia.
Qed.

Theorem odd_central_binom_le_4_pow : forall m : nat,
  binom (2 * m + 1) (m + 1) <= 4 ^ m.
Proof.
  intro m.
  pose proof (binom_row_sum (2 * m + 1)) as Hrow.
  assert (Htwo : binom (2 * m + 1) m + binom (2 * m + 1) (m + 1) <=
                 sum_list (map (binom (2 * m + 1)) (seq 0 (S (2 * m + 1))))).
  { apply sum_list_two_entries; [apply seq_NoDup | apply in_seq; lia | apply in_seq; lia | lia]. }
  assert (Hsym : binom (2 * m + 1) m = binom (2 * m + 1) (m + 1)).
  { rewrite (binom_sym (2 * m + 1) m ltac:(lia)). f_equal. lia. }
  rewrite Hrow, <- Hsym in Htwo.
  replace (2 ^ (2 * m + 1)) with (2 * 4 ^ m) in Htwo.
  - lia.
  - replace (2 * m + 1) with (1 + 2 * m) by lia.
    rewrite Nat.pow_add_r. simpl (2 ^ 1).
    replace (4 ^ m) with ((2 ^ 2) ^ m) by reflexivity.
    rewrite <- Nat.pow_mul_r. reflexivity.
Qed.

(** Division step inequalities for Legendre differences. *)
Lemma double_odd_div_le : forall n D : nat,
  1 <= D -> (2 * n + 1) / D <= 2 * (n / D) + 1.
Proof.
  intros n D HD.
  pose proof (Nat.div_mod n D ltac:(lia)) as Hdm1.
  pose proof (Nat.mod_upper_bound n D ltac:(lia)) as Hr1.
  pose proof (Nat.div_mod (2 * n + 1) D ltac:(lia)) as Hdm2.
  pose proof (Nat.mod_upper_bound (2 * n + 1) D ltac:(lia)) as Hr2.
  remember (n / D) as q1. remember (n mod D) as r1.
  remember ((2 * n + 1) / D) as q2. remember ((2 * n + 1) mod D) as r2.
  destruct (Nat.le_gt_cases q2 (2 * q1 + 1)) as [Hok | Hgt]; [exact Hok|].
  assert (D * (2 * q1 + 2) <= D * q2) by (apply Nat.mul_le_mono_l; lia).
  nia.
Qed.

Lemma double_even_div_le : forall n D : nat,
  1 <= D -> (2 * n) / D <= 2 * (n / D) + 1.
Proof.
  intros n D HD.
  pose proof (Nat.div_mod n D ltac:(lia)) as Hdm1.
  pose proof (Nat.mod_upper_bound n D ltac:(lia)) as Hr1.
  pose proof (Nat.div_mod (2 * n) D ltac:(lia)) as Hdm2.
  pose proof (Nat.mod_upper_bound (2 * n) D ltac:(lia)) as Hr2.
  remember (n / D) as q1. remember (n mod D) as r1.
  remember ((2 * n) / D) as q2. remember ((2 * n) mod D) as r2.
  destruct (Nat.le_gt_cases q2 (2 * q1 + 1)) as [Hok | Hgt]; [exact Hok|].
  assert (D * (2 * q1 + 2) <= D * q2) by (apply Nat.mul_le_mono_l; lia).
  nia.
Qed.

Lemma max_pow_le_exists : forall p x : nat,
  2 <= p -> 1 <= x -> exists L : nat, p ^ L <= x /\ x < p ^ S L.
Proof.
  intros p x Hp Hx. induction x as [|x IH]; [lia|].
  destruct x as [|x'].
  - exists 0. simpl. lia.
  - destruct (IH ltac:(lia)) as [L [Hle Hlt]].
    destruct (Nat.eq_dec (S (S x')) (p ^ S L)) as [Heq | Hne].
    + exists (S L). split; [lia|].
      rewrite (Nat.pow_succ_r' p (S L)). remember (p ^ S L) as pSL. nia.
    + exists L. split; lia.
Qed.

Lemma vp_scaled_central_binom_pow_le : forall p n : nat,
  is_prime p -> p ^ vp p ((2 * n + 1) * binom (2 * n) n) <= 2 * n + 1.
Proof.
  intros p n Hp.
  assert (Hp2 : 2 <= p) by (destruct Hp; assumption).
  set (M := (2 * n + 1) * binom (2 * n) n).
  assert (HM1 : 1 <= M)
    by (unfold M; pose proof (binom_pos (2 * n) n ltac:(lia));
        remember (binom (2 * n) n) as b0; nia).
  assert (Hfact_eq : M * (fact n * fact n) = fact (2 * n + 1)).
  { unfold M.
    replace (2 * n + 1) with (S (2 * n)) by lia.
    change (fact (S (2 * n))) with (S (2 * n) * fact (2 * n)).
    pose proof (binom_fact (2 * n) n ltac:(lia)) as Hbf.
    replace (2 * n - n) with n in Hbf by lia.
    rewrite <- Hbf. ring. }
  assert (Hfn1 : 1 <= fact n) by (pose proof (fact_neq_0 n); lia).
  assert (Hvp_eq : vp p M + 2 * vp p (fact n) = vp p (fact (2 * n + 1))).
  { pose proof (f_equal (vp p) Hfact_eq) as Ev.
    rewrite (vp_mul p M (fact n * fact n) Hp HM1 ltac:(remember (fact n); nia)) in Ev.
    rewrite (vp_mul p (fact n) (fact n) Hp Hfn1 Hfn1) in Ev.
    lia. }
  rewrite (legendre_vp_fact p n (2 * n + 1) Hp ltac:(lia)) in Hvp_eq.
  rewrite (legendre_vp_fact p (2 * n + 1) (2 * n + 1) Hp ltac:(lia)) in Hvp_eq.
  destruct (max_pow_le_exists p (2 * n + 1) Hp2 ltac:(lia)) as [L [HL_le HL_gt]].
  assert (HvL : vp p M <= L).
  { assert (Hsum : sum_list (map (fun j => (2 * n + 1) / p ^ j) (seq 1 (2 * n + 1))) <=
                   sum_list (map (fun j => 2 * (n / p ^ j) + (if j <=? L then 1 else 0))
                                 (seq 1 (2 * n + 1)))).
    { apply sum_list_le_map. intros j Hj.
      destruct (j <=? L) eqn:Ej.
      - apply double_odd_div_le. apply pow_ge_1; lia.
      - apply Nat.leb_gt in Ej.
        assert (Hgt : 2 * n + 1 < p ^ j).
        { apply Nat.lt_le_trans with (p ^ S L); [exact HL_gt|].
          apply Nat.pow_le_mono_r; lia. }
        rewrite (Nat.div_small (2 * n + 1) (p ^ j) Hgt). lia. }
    rewrite sum_list_map_add in Hsum.
    rewrite (sum_list_map_mul_l 2 (fun j => n / p ^ j)) in Hsum.
    assert (HL_top : L <= 2 * n + 1).
    { pose proof (Nat.pow_gt_lin_r p L Hp2). lia. }
    rewrite (sum_prefix_ones L (2 * n + 1) HL_top) in Hsum.
    lia. }
  apply Nat.le_trans with (p ^ L); [apply Nat.pow_le_mono_r; [lia | exact HvL] | exact HL_le].
Qed.

(** *** NAIR-CHEBYSHEV DIVISIBILITY: (2n+1) * C(2n, n) divides psi_exp(2n+1) *** *)
Theorem central_binom_scaled_divides_psi_exp : forall n : nat,
  divides ((2 * n + 1) * binom (2 * n) n) (psi_exp (2 * n + 1)).
Proof.
  intro n.
  assert (Ha1 : 1 <= (2 * n + 1) * binom (2 * n) n)
    by (pose proof (binom_pos (2 * n) n ltac:(lia));
        remember (binom (2 * n) n) as b0; nia).
  assert (Hb1 : 1 <= psi_exp (2 * n + 1))
    by (rewrite psi_exp_is_lcm; apply lcm_upto_pos).
  apply divides_from_vp; [exact Ha1 | exact Hb1 |].
  intros p Hp.
  apply psi_exp_divisible.
  - apply pow_ge_1. destruct Hp; lia.
  - apply vp_scaled_central_binom_pow_le. exact Hp.
Qed.

(** *** CHEBYSHEV LOWER BOUND ON psi_exp: 4^n <= psi_exp(2n+1) *** *)
Theorem psi_exp_lower_4_pow : forall n : nat,
  4 ^ n <= psi_exp (2 * n + 1).
Proof.
  intro n.
  apply Nat.le_trans with ((2 * n + 1) * binom (2 * n) n).
  - apply central_binom_scaled_ge_4_pow.
  - apply divides_le.
    + rewrite psi_exp_is_lcm. pose proof (lcm_upto_pos (2 * n + 1)). lia.
    + apply central_binom_scaled_divides_psi_exp.
Qed.

(** Primorial = product of all primes up to x (exponentiated Chebyshev theta). *)
Definition primorial (x : nat) : nat := prod_list (sieve x).

Lemma prime_divides_fact_le : forall p k : nat,
  is_prime p -> divides p (fact k) -> p <= k.
Proof.
  intros p k Hp. induction k as [|k IH]; intro Hd.
  - simpl in Hd. apply divides_le in Hd; [destruct Hp; lia | lia].
  - cbn [fact] in Hd.
    change (k * fact k + fact k) with (S k * fact k) in Hd.
    destruct (euclid_lemma p (S k) (fact k) Hp Hd) as [H1 | H2].
    + apply divides_le in H1; lia.
    + specialize (IH H2). lia.
Qed.

Lemma nodup_primes_prod_divides : forall (l : list nat) (M : nat),
  NoDup l ->
  Forall is_prime l ->
  (forall p, In p l -> divides p M) ->
  divides (prod_list l) M.
Proof.
  intros l M Hnd. revert M.
  induction Hnd as [|p l Hnin Hnd IH]; intros M Hall Hdiv.
  - simpl. apply divides_1.
  - inversion Hall as [|p' l' Hp Hall']; subst.
    rewrite prod_cons.
    destruct (Hdiv p (or_introl eq_refl)) as [M' HM'].
    assert (Hdiv' : forall q, In q l -> divides q M').
    { intros q Hq.
      assert (Hqp : q <> p) by (intro Heq; subst q; exact (Hnin Hq)).
      assert (Hqm : divides q (p * M')) by (rewrite <- HM'; apply Hdiv; right; exact Hq).
      assert (Hqpr : is_prime q) by (rewrite Forall_forall in Hall'; apply Hall'; exact Hq).
      destruct (euclid_lemma q p M' Hqpr Hqm) as [Hbad | Hok]; [|exact Hok].
      exfalso. apply Hqp. apply prime_eq_of_divides; assumption. }
    destruct (IH M' Hall' Hdiv') as [c Hc].
    exists c. rewrite HM', Hc. nia.
Qed.

Lemma even_gt2_not_prime_bool : forall m : nat,
  2 <= m -> is_prime_bool (2 * m) = false.
Proof.
  intros m Hm.
  destruct (is_prime_bool (2 * m)) eqn:E; [|reflexivity].
  exfalso. apply is_prime_bool_iff in E.
  destruct E as [_ Hnd].
  apply (Hnd 2 ltac:(lia) ltac:(lia)).
  exists m. reflexivity.
Qed.

(** *** ERDOS-CHEBYSHEV PRIMORIAL UPPER BOUND: primorial x <= 4^x FOR ALL x *** *)
Theorem primorial_le_4_pow : forall x : nat,
  primorial x <= 4 ^ x.
Proof.
  intro x0.
  cut (forall fuel x, x <= fuel -> primorial x <= 4 ^ x).
  { intro Hgen. exact (Hgen x0 x0 (le_n x0)). }
  induction fuel as [|fuel IH]; intros x Hle.
  - assert (x = 0) by lia. subst x. vm_compute. lia.
  - destruct x as [|[|[|y]]].
    + vm_compute. lia.
    + vm_compute. lia.
    + vm_compute. lia.
    + (* x = S (S (S y)) >= 3 *)
      destruct (Nat.Even_or_Odd (S (S (S y)))) as [[m Hm] | [m Hm]].
      * (* Even: x = 2 * m with m >= 2 *)
        assert (Hm2 : 2 <= m) by lia.
        rewrite Hm.
        unfold primorial, sieve.
        replace (2 * m - 1) with ((2 * m - 2) + 1) by lia.
        rewrite seq_app, filter_app.
        replace (2 + (2 * m - 2)) with (2 * m) by lia.
        change (filter is_prime_bool (seq (2 * m) 1))
          with (if is_prime_bool (2 * m) then [2 * m] else []).
        rewrite (even_gt2_not_prime_bool m Hm2), app_nil_r.
        replace (2 * m - 2) with ((2 * m - 1) - 1) by lia.
        fold (sieve (2 * m - 1)). fold (primorial (2 * m - 1)).
        apply Nat.le_trans with (4 ^ (2 * m - 1)).
        -- apply IH. lia.
        -- apply Nat.pow_le_mono_r; lia.
      * (* Odd: x = 2 * m + 1 with m >= 1 *)
        assert (Hm1 : 1 <= m) by lia.
        rewrite Hm.
        unfold primorial, sieve.
        replace (2 * m + 1 - 1) with (m + m) by lia.
        rewrite seq_app, filter_app, prod_app.
        assert (Hlo : prod_list (filter is_prime_bool (seq 2 m)) <= 4 ^ (m + 1)).
        { replace m with ((m + 1) - 1) at 1 by lia.
          fold (sieve (m + 1)). fold (primorial (m + 1)).
          apply IH. lia. }
        set (upper := filter is_prime_bool (seq (2 + m) m)).
        assert (Hup_div : divides (prod_list upper) (binom (2 * m + 1) (m + 1))).
        { apply nodup_primes_prod_divides.
          - unfold upper. apply NoDup_filter, seq_NoDup.
          - unfold upper. apply Forall_forall. intros p Hp.
            apply filter_In in Hp. apply is_prime_bool_iff. apply Hp.
          - intros p Hp. unfold upper in Hp.
            apply filter_In in Hp. destruct Hp as [Hseq Hpb].
            apply in_seq in Hseq. apply is_prime_bool_iff in Hpb.
            pose proof (binom_fact (2 * m + 1) (m + 1) ltac:(lia)) as Hbf.
            replace (2 * m + 1 - (m + 1)) with m in Hbf by lia.
            assert (Hpf : divides p (fact (2 * m + 1)))
              by (apply divides_fact; [destruct Hpb; lia | lia]).
            rewrite <- Hbf in Hpf.
            destruct (euclid_lemma p (binom (2 * m + 1) (m + 1))
                        (fact (m + 1) * fact m) Hpb Hpf) as [Hok | Hbad]; [exact Hok|].
            exfalso.
            destruct (euclid_lemma p (fact (m + 1)) (fact m) Hpb Hbad) as [H1 | H2].
            + apply (prime_divides_fact_le p (m + 1) Hpb) in H1. lia.
            + apply (prime_divides_fact_le p m Hpb) in H2. lia. }
        assert (Hup_le : prod_list upper <= 4 ^ m).
        { apply Nat.le_trans with (binom (2 * m + 1) (m + 1)).
          - apply divides_le; [pose proof (binom_pos (2 * m + 1) (m + 1) ltac:(lia)); lia | exact Hup_div].
          - apply odd_central_binom_le_4_pow. }
        replace (4 ^ (2 * m + 1)) with (4 ^ (m + 1) * 4 ^ m)
          by (rewrite <- Nat.pow_add_r; f_equal; lia).
        apply Nat.mul_le_mono; assumption.
Qed.

(* ========================================================================= *)
(*  PART V: QUANTITATIVE TWO-SIDED CHEBYSHEV BOUNDS ON pi(x)                 *)
(* ========================================================================= *)

(** *** psi_exp(x) <= x ^ pi(x) FOR ALL x >= 1 *** *)
Theorem psi_exp_le_x_pow_pi : forall x : nat,
  1 <= x -> psi_exp x <= x ^ pi x.
Proof.
  intros x Hx.
  assert (Hpsi1 : 1 <= psi_exp x) by (rewrite psi_exp_is_lcm; apply lcm_upto_pos).
  rewrite (prod_prime_powers_sieve (psi_exp x) x Hpsi1).
  2: { intros p Hp Hdiv.
       rewrite psi_exp_is_lcm in Hdiv.
       replace p with (p ^ 1) in Hdiv by apply Nat.pow_1_r.
       pose proof (prime_pow_in_lcm_upto p 1 x Hp ltac:(lia) Hdiv) as Hle.
       rewrite Nat.pow_1_r in Hle. exact Hle. }
  unfold pi. rewrite <- (length_map (fun p => p ^ vp p (psi_exp x)) (sieve x)).
  apply prod_list_ub_pow.
  intros y Hy. apply in_map_iff in Hy. destruct Hy as [p [<- Hp]].
  apply in_sieve_prime in Hp. destruct Hp as [Hpr _].
  destruct (Nat.eq_dec (vp p (psi_exp x)) 0) as [E0 | Enz].
  - rewrite E0. simpl. exact Hx.
  - apply (prime_pow_in_lcm_upto p (vp p (psi_exp x)) x Hpr ltac:(lia)).
    rewrite <- psi_exp_is_lcm.
    apply (vp_spec p (psi_exp x)); [destruct Hpr; assumption | exact Hpsi1].
Qed.

(** *** CHEBYSHEV LOWER BOUND ON pi(x): x - 2 <= pi(x) * (log2(x) + 1) *** *)
Theorem chebyshev_pi_lower_odd : forall n : nat,
  2 * n <= pi (2 * n + 1) * (Nat.log2 (2 * n + 1) + 1).
Proof.
  intro n.
  assert (H1 : 2 ^ (2 * n) <= (2 * n + 1) ^ pi (2 * n + 1)).
  { replace (2 ^ (2 * n)) with (4 ^ n)
      by (change (4 ^ n) with ((2 ^ 2) ^ n); symmetry; apply Nat.pow_mul_r).
    apply Nat.le_trans with (psi_exp (2 * n + 1)).
    - apply psi_exp_lower_4_pow.
    - apply psi_exp_le_x_pow_pi. lia. }
  assert (Hlog : 2 * n + 1 <= 2 ^ (Nat.log2 (2 * n + 1) + 1)).
  { replace (Nat.log2 (2 * n + 1) + 1) with (S (Nat.log2 (2 * n + 1))) by lia.
    pose proof (proj2 (Nat.log2_spec (2 * n + 1) ltac:(lia))). lia. }
  assert (H2 : (2 * n + 1) ^ pi (2 * n + 1) <= 2 ^ (pi (2 * n + 1) * (Nat.log2 (2 * n + 1) + 1))).
  { rewrite (Nat.mul_comm (pi (2 * n + 1))), Nat.pow_mul_r.
    apply Nat.pow_le_mono_l. exact Hlog. }
  assert (Hpow : 2 ^ (2 * n) <= 2 ^ (pi (2 * n + 1) * (Nat.log2 (2 * n + 1) + 1)))
    by (apply Nat.le_trans with ((2 * n + 1) ^ pi (2 * n + 1)); assumption).
  destruct (Nat.le_gt_cases (2 * n) (pi (2 * n + 1) * (Nat.log2 (2 * n + 1) + 1))) as [Hok | Hgt];
    [exact Hok|].
  exfalso.
  assert (Hlt : 2 ^ (pi (2 * n + 1) * (Nat.log2 (2 * n + 1) + 1)) < 2 ^ (2 * n))
    by (apply Nat.pow_lt_mono_r; lia).
  lia.
Qed.

Theorem chebyshev_pi_lower_log2 : forall x : nat,
  2 <= x -> x - 2 <= pi x * (Nat.log2 x + 1).
Proof.
  intros x Hx.
  pose (n := (x - 1) / 2).
  assert (Hn1 : 2 * n + 1 <= x)
    by (unfold n; pose proof (Nat.div_mod (x - 1) 2 ltac:(lia));
        pose proof (Nat.mod_upper_bound (x - 1) 2 ltac:(lia)); lia).
  assert (Hn2 : x - 2 <= 2 * n)
    by (unfold n; pose proof (Nat.div_mod (x - 1) 2 ltac:(lia));
        pose proof (Nat.mod_upper_bound (x - 1) 2 ltac:(lia)); lia).
  apply Nat.le_trans with (2 * n); [exact Hn2|].
  apply Nat.le_trans with (pi (2 * n + 1) * (Nat.log2 (2 * n + 1) + 1)).
  - apply chebyshev_pi_lower_odd.
  - apply Nat.mul_le_mono.
    + apply pi_monotone. exact Hn1.
    + apply Nat.add_le_mono_r, Nat.log2_le_mono. exact Hn1.
Qed.

Lemma sieve_split_at : forall m x : nat,
  m <= x ->
  sieve x = sieve m ++ filter is_prime_bool (seq (Nat.max 2 (S m)) (x - (Nat.max 2 (S m) - 1))).
Proof.
  intros m x Hmx.
  destruct m as [|[|m']].
  - simpl. unfold sieve. simpl. reflexivity.
  - simpl. unfold sieve. simpl. reflexivity.
  - unfold sieve.
    replace (Nat.max 2 (S (S (S m')))) with (S (S (S m'))) by lia.
    replace (S (S (S m')) - 1) with (S (S m')) by lia.
    replace (x - 1) with (S m' + (x - S (S m'))) by lia.
    rewrite seq_app, filter_app.
    replace (2 + S m') with (S (S (S m'))) by lia.
    reflexivity.
Qed.

(** *** CHEBYSHEV UPPER BOUND ON pi(x): (pi(x) - sqrt(x)) * log2(sqrt(x)) <= 2 * x *** *)
Theorem chebyshev_pi_upper_log2 : forall x : nat,
  4 <= x ->
  (pi x - Nat.sqrt x) * Nat.log2 (Nat.sqrt x) <= 2 * x.
Proof.
  intros x Hx.
  pose (m := Nat.sqrt x).
  assert (Hm2 : 2 <= m).
  { unfold m. change 2 with (Nat.sqrt 4). apply Nat.sqrt_le_mono. exact Hx. }
  assert (Hmx : m <= x) by (unfold m; pose proof (Nat.sqrt_le_lin x); lia).
  pose proof (sieve_split_at m x Hmx) as Hsplit.
  set (hi := filter is_prime_bool (seq (Nat.max 2 (S m)) (x - (Nat.max 2 (S m) - 1)))) in *.
  assert (Hlen : pi x = pi m + length hi).
  { unfold pi. rewrite Hsplit, length_app. reflexivity. }
  assert (Hpim : pi m <= m) by (pose proof (pi_le_pred m ltac:(lia)); lia).
  assert (Hhi_len : pi x - m <= length hi) by lia.
  assert (Hhi_lb : m ^ (pi x - m) <= prod_list hi).
  { apply Nat.le_trans with (m ^ length hi).
    - apply Nat.pow_le_mono_r; [lia | exact Hhi_len].
    - apply prod_list_lb_pow. intros p Hp.
      unfold hi in Hp. apply filter_In in Hp. destruct Hp as [Hseq _].
      apply in_seq in Hseq. lia. }
  assert (Hprim : prod_list hi <= primorial x).
  { unfold primorial. rewrite Hsplit, prod_app.
    assert (Hlo_pos : 1 <= prod_list (sieve m)).
    { apply prod_list_pos. intros p Hp. apply in_sieve_prime in Hp. destruct Hp as [[Hp2 _] _]. lia. }
    remember (prod_list (sieve m)) as pl. remember (prod_list hi) as ph. nia. }
  assert (Hlogm : 2 ^ Nat.log2 m <= m)
    by (apply (proj1 (Nat.log2_spec m ltac:(lia)))).
  assert (Hpow : 2 ^ ((pi x - m) * Nat.log2 m) <= 2 ^ (2 * x)).
  { rewrite (Nat.mul_comm (pi x - m)), Nat.pow_mul_r.
    apply Nat.le_trans with (m ^ (pi x - m)); [apply Nat.pow_le_mono_l; exact Hlogm|].
    apply Nat.le_trans with (primorial x); [apply Nat.le_trans with (prod_list hi); assumption|].
    replace (2 ^ (2 * x)) with (4 ^ x)
      by (change (4 ^ x) with ((2 ^ 2) ^ x); symmetry; apply Nat.pow_mul_r).
    apply primorial_le_4_pow. }
  destruct (Nat.le_gt_cases ((pi x - m) * Nat.log2 m) (2 * x)) as [Hok | Hgt]; [exact Hok|].
  exfalso.
  assert (Hlt : 2 ^ (2 * x) < 2 ^ ((pi x - m) * Nat.log2 m))
    by (apply Nat.pow_lt_mono_r; lia).
  lia.
Qed.

(* ========================================================================= *)
(*  PART VI: ERDOS VALUATION BOUNDS & FULL CONSTRUCTIVE BERTRAND POSTULATE   *)
(* ========================================================================= *)

Lemma vp_central_binom_pow_le_2n : forall p n : nat,
  is_prime p -> 1 <= n -> p ^ vp p (binom (2 * n) n) <= 2 * n.
Proof.
  intros p n Hp Hn.
  assert (Hp2 : 2 <= p) by (destruct Hp; assumption).
  set (B := binom (2 * n) n).
  assert (HB1 : 1 <= B) by (unfold B; apply binom_pos; lia).
  assert (Hbf : B * (fact n * fact n) = fact (2 * n))
    by (unfold B; pose proof (binom_fact (2 * n) n ltac:(lia)) as H;
        replace (2 * n - n) with n in H by lia; exact H).
  assert (Hfn1 : 1 <= fact n) by (pose proof (fact_neq_0 n); lia).
  assert (Hvp_eq : vp p B + 2 * vp p (fact n) = vp p (fact (2 * n))).
  { pose proof (f_equal (vp p) Hbf) as Ev.
    rewrite (vp_mul p B (fact n * fact n) Hp HB1 ltac:(remember (fact n); nia)) in Ev.
    rewrite (vp_mul p (fact n) (fact n) Hp Hfn1 Hfn1) in Ev.
    lia. }
  rewrite (legendre_vp_fact p n (2 * n) Hp ltac:(lia)) in Hvp_eq.
  rewrite (legendre_vp_fact p (2 * n) (2 * n) Hp ltac:(lia)) in Hvp_eq.
  destruct (max_pow_le_exists p (2 * n) Hp2 ltac:(lia)) as [L [HL_le HL_gt]].
  assert (HvL : vp p B <= L).
  { assert (Hsum : sum_list (map (fun j => (2 * n) / p ^ j) (seq 1 (2 * n))) <=
                   sum_list (map (fun j => 2 * (n / p ^ j) + (if j <=? L then 1 else 0))
                                 (seq 1 (2 * n)))).
    { apply sum_list_le_map. intros j Hj.
      destruct (j <=? L) eqn:Ej.
      - apply double_even_div_le. apply pow_ge_1; lia.
      - apply Nat.leb_gt in Ej.
        assert (Hgt : 2 * n < p ^ j).
        { apply Nat.lt_le_trans with (p ^ S L); [exact HL_gt|].
          apply Nat.pow_le_mono_r; lia. }
        rewrite (Nat.div_small (2 * n) (p ^ j) Hgt). lia. }
    rewrite sum_list_map_add in Hsum.
    rewrite (sum_list_map_mul_l 2 (fun j => n / p ^ j)) in Hsum.
    assert (HL_top : L <= 2 * n) by (pose proof (Nat.pow_gt_lin_r p L Hp2); lia).
    rewrite (sum_prefix_ones L (2 * n) HL_top) in Hsum.
    lia. }
  apply Nat.le_trans with (p ^ L); [apply Nat.pow_le_mono_r; [lia | exact HvL] | exact HL_le].
Qed.

Lemma vp_central_binom_large_prime : forall p n : nat,
  is_prime p -> 1 <= n -> 2 * n < p * p ->
  vp p (binom (2 * n) n) = (2 * n) / p - 2 * (n / p).
Proof.
  intros p n Hp Hn Hsq.
  assert (Hp2 : 2 <= p) by (destruct Hp; assumption).
  set (B := binom (2 * n) n).
  assert (HB1 : 1 <= B) by (unfold B; apply binom_pos; lia).
  assert (Hbf : B * (fact n * fact n) = fact (2 * n))
    by (unfold B; pose proof (binom_fact (2 * n) n ltac:(lia)) as H;
        replace (2 * n - n) with n in H by lia; exact H).
  assert (Hfn1 : 1 <= fact n) by (pose proof (fact_neq_0 n); lia).
  assert (Hvp_eq : vp p B + 2 * vp p (fact n) = vp p (fact (2 * n))).
  { pose proof (f_equal (vp p) Hbf) as Ev.
    rewrite (vp_mul p B (fact n * fact n) Hp HB1 ltac:(remember (fact n); nia)) in Ev.
    rewrite (vp_mul p (fact n) (fact n) Hp Hfn1 Hfn1) in Ev.
    lia. }
  rewrite (legendre_vp_fact p n (2 * n) Hp ltac:(lia)) in Hvp_eq.
  rewrite (legendre_vp_fact p (2 * n) (2 * n) Hp ltac:(lia)) in Hvp_eq.
  replace (seq 1 (2 * n)) with (1 :: seq 2 (2 * n - 1)) in Hvp_eq
    by (destruct (2 * n) as [|k] eqn:E2n; [lia | simpl; f_equal; f_equal; lia]).
  change (sum_list (map (fun j => n / p ^ j) (1 :: seq 2 (2 * n - 1))))
    with (n / p ^ 1 + sum_list (map (fun j => n / p ^ j) (seq 2 (2 * n - 1)))) in Hvp_eq.
  change (sum_list (map (fun j => (2 * n) / p ^ j) (1 :: seq 2 (2 * n - 1))))
    with ((2 * n) / p ^ 1 + sum_list (map (fun j => (2 * n) / p ^ j) (seq 2 (2 * n - 1)))) in Hvp_eq.
  rewrite Nat.pow_1_r in Hvp_eq.
  assert (Hz1 : sum_list (map (fun j => n / p ^ j) (seq 2 (2 * n - 1))) = 0).
  { rewrite (sum_list_ext_in _ (fun _ => 0)); [apply sum_list_const_0|].
    intros j Hj. apply in_seq in Hj. apply Nat.div_small.
    apply Nat.le_lt_trans with (2 * n); [lia|].
    apply Nat.lt_le_trans with (p ^ 2); [simpl; nia|].
    apply Nat.pow_le_mono_r; lia. }
  assert (Hz2 : sum_list (map (fun j => (2 * n) / p ^ j) (seq 2 (2 * n - 1))) = 0).
  { rewrite (sum_list_ext_in _ (fun _ => 0)); [apply sum_list_const_0|].
    intros j Hj. apply in_seq in Hj. apply Nat.div_small.
    apply Nat.lt_le_trans with (p ^ 2); [simpl; nia|].
    apply Nat.pow_le_mono_r; lia. }
  rewrite Hz1, Hz2 in Hvp_eq. lia.
Qed.

Lemma filter_sieve_le : forall M N : nat,
  M <= N -> filter (fun p => p <=? M) (sieve N) = sieve M.
Proof.
  intros M N HMN.
  assert (Hfilt_all : forall (P : nat -> bool) l,
            (forall x, In x l -> P x = true) -> filter P l = l).
  { intros P l H. induction l as [|x l IH]; simpl; [reflexivity|].
    rewrite (H x (or_introl eq_refl)), IH; [reflexivity|].
    intros y Hy. apply H. right. exact Hy. }
  assert (Hfilt_none : forall (P : nat -> bool) l,
            (forall x, In x l -> P x = false) -> filter P l = []).
  { intros P l H. induction l as [|x l IH]; simpl; [reflexivity|].
    rewrite (H x (or_introl eq_refl)). apply IH.
    intros y Hy. apply H. right. exact Hy. }
  destruct M as [|[|m]].
  - change (sieve 0) with (@nil nat).
    apply Hfilt_none. intros x Hx. apply in_sieve_prime in Hx.
    destruct Hx as [[Hx2 _] _]. apply Nat.leb_gt. lia.
  - change (sieve 1) with (@nil nat).
    apply Hfilt_none. intros x Hx. apply in_sieve_prime in Hx.
    destruct Hx as [[Hx2 _] _]. apply Nat.leb_gt. lia.
  - rewrite (sieve_split_at (S (S m)) N HMN), filter_app.
    rewrite (Hfilt_all (fun p => p <=? S (S m)) (sieve (S (S m)))).
    2: { intros x Hx. apply in_sieve_prime in Hx. apply Nat.leb_le. lia. }
    rewrite (Hfilt_none (fun p => p <=? S (S m))
               (filter is_prime_bool (seq (Nat.max 2 (S (S (S m))))
                                         (N - (Nat.max 2 (S (S (S m))) - 1))))).
    + apply app_nil_r.
    + intros x Hx. apply filter_In in Hx. destruct Hx as [Hseq _].
      apply in_seq in Hseq. apply Nat.leb_gt. lia.
Qed.

Lemma quad_le_4_pow : forall m : nat,
  6 <= m -> 49 * (m + 1) * (m + 1) <= 4 ^ m.
Proof.
  intros m Hm. induction m as [|m IH]; [lia|].
  destruct (Nat.eq_dec m 5) as [-> | Hm5].
  - vm_compute. lia.
  - assert (IH' : 49 * (m + 1) * (m + 1) <= 4 ^ m) by (apply IH; lia).
    rewrite Nat.pow_succ_r'.
    assert (Hstep : 49 * (S m + 1) * (S m + 1) <= 4 * (49 * (m + 1) * (m + 1))) by nia.
    lia.
Qed.

(** Exponential-vs-quadratic contradiction for Erdos's bound when n >= 900. *)
Lemma erdos_asymptotic_contradiction : forall n : nat,
  900 <= n ->
  ~ (4 ^ n <= (2 * n) ^ Nat.sqrt (2 * n) * 4 ^ ((2 * n) / 3)).
Proof.
  intros n Hn Hbad.
  pose (s := Nat.sqrt (2 * n)).
  assert (Hs42 : 42 <= s).
  { unfold s. change 42 with (Nat.sqrt 1764). apply Nat.sqrt_le_mono. lia. }
  pose proof (Nat.sqrt_spec (2 * n) ltac:(lia)) as [Hs_lo Hs_hi].
  fold s in Hs_lo, Hs_hi.
  pose (m := s / 7).
  assert (Hm6 : 6 <= m).
  { unfold m.
    pose proof (Nat.div_mod s 7 ltac:(lia)) as Hdm.
    pose proof (Nat.mod_upper_bound s 7 ltac:(lia)) as Hr.
    lia. }
  assert (Hs_ub : s + 1 <= 7 * (m + 1)).
  { unfold m.
    pose proof (Nat.div_mod s 7 ltac:(lia)) as Hdm.
    pose proof (Nat.mod_upper_bound s 7 ltac:(lia)) as Hr.
    lia. }
  assert (H2n_lt : 2 * n < 4 ^ m).
  { apply Nat.lt_le_trans with (S s * S s); [exact Hs_hi|].
    apply Nat.le_trans with (49 * (m + 1) * (m + 1)); [nia|].
    apply quad_le_4_pow. exact Hm6. }
  assert (Hpow_lt : (2 * n) ^ s < 4 ^ (m * s)).
  { rewrite Nat.pow_mul_r.
    apply Nat.pow_lt_mono_l; [lia | exact H2n_lt]. }
  assert (Hms_le : m * s <= n - (2 * n) / 3).
  { assert (H7m : 7 * m <= s)
      by (unfold m; pose proof (Nat.div_mod s 7 ltac:(lia)); lia).
    pose proof (Nat.div_mod (2 * n) 3 ltac:(lia)) as Hdm3.
    pose proof (Nat.mod_upper_bound (2 * n) 3 ltac:(lia)) as Hr3.
    remember ((2 * n) / 3) as q3. remember ((2 * n) mod 3) as r3.
    nia. }
  assert (Hpow_le : 4 ^ (m * s) <= 4 ^ (n - (2 * n) / 3))
    by (apply Nat.pow_le_mono_r; [lia | exact Hms_le]).
  assert (Hq3_le : (2 * n) / 3 <= n)
    by (pose proof (Nat.div_mod (2 * n) 3 ltac:(lia)); lia).
  assert (Hmul_lt : (2 * n) ^ s * 4 ^ ((2 * n) / 3) < 4 ^ n).
  { replace n with ((n - (2 * n) / 3) + (2 * n) / 3) at 3 by lia.
    rewrite Nat.pow_add_r.
    assert (Hp4 : 1 <= 4 ^ ((2 * n) / 3)) by (apply pow_ge_1; lia).
    apply Nat.mul_lt_mono_pos_r; [lia | lia]. }
  fold s in Hbad. lia.
Qed.

(** Erdos's proof of Bertrand's Postulate for all n >= 900. *)
Lemma bertrand_large : forall n : nat,
  900 <= n -> exists p : nat, is_prime p /\ n < p /\ p <= 2 * n.
Proof.
  intros n Hn.
  destruct (next_prime_bool_spec n) as [Hnp_b [Hnp_gt [_ Hnp_min]]].
  destruct (Nat.le_gt_cases (next_prime n) (2 * n)) as [Hle | Hgt].
  - exists (next_prime n).
    split; [apply is_prime_bool_iff; exact Hnp_b | split; [exact Hnp_gt | exact Hle]].
  - exfalso.
    set (B := binom (2 * n) n).
    assert (HB1 : 1 <= B) by (unfold B; apply binom_pos; lia).
    pose (s := Nat.sqrt (2 * n)).
    assert (Hs42 : 42 <= s)
      by (unfold s; change 42 with (Nat.sqrt 1764); apply Nat.sqrt_le_mono; lia).
    pose proof (Nat.sqrt_spec (2 * n) ltac:(lia)) as [Hs_lo Hs_hi].
    fold s in Hs_lo, Hs_hi.
    assert (Hs_lt_2n3 : s <= (2 * n) / 3).
    { pose proof (Nat.div_mod (2 * n) 3 ltac:(lia)) as Hdm3.
      pose proof (Nat.mod_upper_bound (2 * n) 3 ltac:(lia)) as Hr3.
      remember ((2 * n) / 3) as q3. remember ((2 * n) mod 3) as r3.
      nia. }
    assert (HB_prod : B = prod_list (map (fun p => p ^ vp p B) (sieve (2 * n)))).
    { apply prod_prime_powers_sieve; [exact HB1|].
      intros p Hp Hdiv.
      pose proof (binom_fact (2 * n) n ltac:(lia)) as Hbf.
      replace (2 * n - n) with n in Hbf by lia.
      assert (Hpf : divides p (fact (2 * n))).
      { rewrite <- Hbf. destruct Hdiv as [k Hk]. exists (k * (fact n * fact n)).
        unfold B in Hk. rewrite Hk. ring. }
      apply (prime_divides_fact_le p (2 * n) Hp Hpf). }
    (* Factor-by-factor upper bound over sieve (2*n) *)
    set (g1 := fun p : nat => if p <=? s then p ^ vp p B else 1).
    set (g2 := fun p : nat => if p <=? (2 * n) / 3 then p else 1).
    assert (Hpt : forall p, In p (sieve (2 * n)) -> p ^ vp p B <= g1 p * g2 p).
    { intros p Hp_in.
      destruct (in_sieve_prime (2 * n) p Hp_in) as [Hp Hp_le].
      assert (Hp2 : 2 <= p) by (destruct Hp; assumption).
      unfold g1, g2.
      destruct (p <=? s) eqn:Eps.
      - apply Nat.leb_le in Eps.
        assert (Ep3 : (p <=? (2 * n) / 3) = true) by (apply Nat.leb_le; lia).
        rewrite Ep3.
        assert (Hv1 : 1 <= p ^ vp p B) by (apply pow_ge_1; lia).
        remember (p ^ vp p B) as pv. nia.
      - apply Nat.leb_gt in Eps.
        assert (Hsq : 2 * n < p * p) by nia.
        destruct (p <=? (2 * n) / 3) eqn:Ep3.
        + unfold B. rewrite (vp_central_binom_large_prime p n Hp ltac:(lia) Hsq).
          pose proof (double_even_div_le n p ltac:(lia)) as Hle1.
          assert (Hv_le1 : (2 * n) / p - 2 * (n / p) <= 1) by lia.
          replace (1 * p) with (p ^ 1) by (rewrite Nat.pow_1_r; lia).
          apply Nat.pow_le_mono_r; [lia | exact Hv_le1].
        + apply Nat.leb_gt in Ep3.
          destruct (Nat.le_gt_cases p n) as [Hpn | Hpn].
          * (* (2*n)/3 < p <= n: (2*n)/p = 2 and n/p = 1, so vp p B = 0 *)
            unfold B. rewrite (vp_central_binom_large_prime p n Hp ltac:(lia) Hsq).
            assert (H3p : 2 * n < 3 * p).
            { pose proof (Nat.div_mod (2 * n) 3 ltac:(lia)).
              pose proof (Nat.mod_upper_bound (2 * n) 3 ltac:(lia)).
              remember ((2 * n) / 3) as q3. remember ((2 * n) mod 3) as r3.
              nia. }
            assert (Hdiv2 : (2 * n) / p = 2).
            { symmetry. apply (Nat.div_unique (2 * n) p 2 (2 * n - 2 * p)); lia. }
            assert (Hdiv1 : n / p = 1).
            { symmetry. apply (Nat.div_unique n p 1 (n - p)); lia. }
            rewrite Hdiv2, Hdiv1. simpl. lia.
          * (* n < p <= 2*n: contradicts next_prime n > 2*n! *)
            exfalso.
            assert (Hfalse : is_prime_bool p = false)
              by (apply Hnp_min; lia).
            apply is_prime_bool_iff in Hp. congruence. }
    assert (HB_ub1 : B <= prod_list (map g1 (sieve (2 * n))) *
                          prod_list (map g2 (sieve (2 * n)))).
    { rewrite HB_prod, <- prod_list_map_mul.
      apply prod_list_le_map. exact Hpt. }
    assert (Hg1_ub : prod_list (map g1 (sieve (2 * n))) <= (2 * n) ^ pi s).
    { unfold g1.
      rewrite <- (prod_list_map_filter (fun p => p <=? s) (fun p => p ^ vp p B) (sieve (2 * n))).
      rewrite (filter_sieve_le s (2 * n) ltac:(nia)).
      unfold pi. rewrite <- (length_map (fun p => p ^ vp p B) (sieve s)).
      apply prod_list_ub_pow.
      intros y Hy. apply in_map_iff in Hy. destruct Hy as [p [<- Hp_in]].
      apply in_sieve_prime in Hp_in. destruct Hp_in as [Hp _].
      apply vp_central_binom_pow_le_2n; [exact Hp | lia]. }
    assert (Hg2_ub : prod_list (map g2 (sieve (2 * n))) <= 4 ^ ((2 * n) / 3)).
    { unfold g2.
      rewrite <- (prod_list_map_filter (fun p => p <=? (2 * n) / 3) (fun p => p) (sieve (2 * n))).
      rewrite (filter_sieve_le ((2 * n) / 3) (2 * n))
        by (pose proof (Nat.div_mod (2 * n) 3 ltac:(lia)); lia).
      rewrite map_id.
      change (prod_list (sieve ((2 * n) / 3))) with (primorial ((2 * n) / 3)).
      apply primorial_le_4_pow. }
    assert (H4n : 4 ^ n <= (2 * n) * B)
      by (apply central_binom_lower_even; lia).
    assert (Hpis : 1 + pi s <= s) by (apply pi_le_pred; lia).
    assert (Hpow_pis : (2 * n) * (2 * n) ^ pi s <= (2 * n) ^ s).
    { replace ((2 * n) * (2 * n) ^ pi s) with ((2 * n) ^ (1 + pi s))
        by (simpl; reflexivity).
      apply Nat.pow_le_mono_r; [lia | exact Hpis]. }
    assert (Hfinal : 4 ^ n <= (2 * n) ^ s * 4 ^ ((2 * n) / 3)).
    { apply Nat.le_trans with ((2 * n) * B); [exact H4n|].
      apply Nat.le_trans with ((2 * n) * (prod_list (map g1 (sieve (2 * n))) *
                                           prod_list (map g2 (sieve (2 * n)))));
        [apply Nat.mul_le_mono_l; exact HB_ub1|].
      rewrite Nat.mul_assoc.
      apply Nat.mul_le_mono; [|exact Hg2_ub].
      apply Nat.le_trans with ((2 * n) * (2 * n) ^ pi s);
        [apply Nat.mul_le_mono_l; exact Hg1_ub | exact Hpow_pis]. }
    exact (erdos_asymptotic_contradiction n Hn Hfinal).
Qed.

(** Landau's 12-prime chain covering 1 <= n < 900. *)
Definition landau_chain : list nat :=
  [2; 3; 5; 7; 13; 23; 43; 83; 163; 317; 631; 1259].

Lemma landau_chain_all_prime : Forall is_prime landau_chain.
Proof.
  assert (Hbool : forallb is_prime_bool landau_chain = true)
    by (vm_compute; reflexivity).
  rewrite forallb_forall in Hbool.
  apply Forall_forall. intros p Hp.
  apply is_prime_bool_iff. apply Hbool. exact Hp.
Qed.

Lemma bertrand_small : forall n : nat,
  1 <= n -> n < 900 -> exists p : nat, is_prime p /\ n < p /\ p <= 2 * n.
Proof.
  intros n Hn1 Hn900.
  pose proof landau_chain_all_prime as Hall.
  unfold landau_chain in Hall.
  repeat match goal with
  | H : Forall is_prime (_ :: _) |- _ =>
      let Hp := fresh "Hp" in
      let H' := fresh "Hall" in
      inversion H as [|? ? Hp H']; subst; clear H
  end.
  destruct (Nat.lt_ge_cases n 2) as [H2 | H2]; [exists 2; split; [assumption | split; lia]|].
  destruct (Nat.lt_ge_cases n 3) as [H3 | H3]; [exists 3; split; [assumption | split; lia]|].
  destruct (Nat.lt_ge_cases n 5) as [H5 | H5]; [exists 5; split; [assumption | split; lia]|].
  destruct (Nat.lt_ge_cases n 7) as [H7 | H7]; [exists 7; split; [assumption | split; lia]|].
  destruct (Nat.lt_ge_cases n 13) as [H13 | H13]; [exists 13; split; [assumption | split; lia]|].
  destruct (Nat.lt_ge_cases n 23) as [H23 | H23]; [exists 23; split; [assumption | split; lia]|].
  destruct (Nat.lt_ge_cases n 43) as [H43 | H43]; [exists 43; split; [assumption | split; lia]|].
  destruct (Nat.lt_ge_cases n 83) as [H83 | H83]; [exists 83; split; [assumption | split; lia]|].
  destruct (Nat.lt_ge_cases n 163) as [H163 | H163]; [exists 163; split; [assumption | split; lia]|].
  destruct (Nat.lt_ge_cases n 317) as [H317 | H317]; [exists 317; split; [assumption | split; lia]|].
  destruct (Nat.lt_ge_cases n 631) as [H631 | H631]; [exists 631; split; [assumption | split; lia]|].
  exists 1259; split; [assumption | split; lia].
Qed.

(** *** FULL CONSTRUCTIVE BERTRAND'S POSTULATE *** *)
Theorem bertrand_postulate : forall n : nat,
  1 <= n -> exists p : nat, is_prime p /\ n < p /\ p <= 2 * n.
Proof.
  intros n Hn.
  destruct (Nat.lt_ge_cases n 900) as [Hsm | Hlg].
  - apply bertrand_small; assumption.
  - apply bertrand_large; exact Hlg.
Qed.

(** *** LINEAR BOUND ON THE ALGORITHMIC NEXT PRIME: next_prime n <= 2 * n *** *)
Theorem next_prime_le_2n : forall n : nat,
  1 <= n -> next_prime n <= 2 * n.
Proof.
  intros n Hn.
  destruct (bertrand_postulate n Hn) as [p [Hp [Hgt Hle]]].
  destruct (Nat.le_gt_cases (next_prime n) (2 * n)) as [Hok | Hbad]; [exact Hok|].
  exfalso.
  apply (next_prime_least n p Hgt ltac:(lia) Hp).
Qed.

Corollary pi_2n_gt_pi_n : forall n : nat,
  1 <= n -> pi n < pi (2 * n).
Proof.
  intros n Hn.
  pose proof (next_prime_le_2n n Hn) as Hle.
  pose proof (pi_monotone (next_prime n) (2 * n) Hle) as Hmono.
  rewrite pi_next_prime in Hmono. lia.
Qed.

(** Capstone summary of ChebyshevPsiBounds. *)
Theorem chebyshev_bertrand_summary :
  (forall n, divides ((2 * n + 1) * binom (2 * n) n) (psi_exp (2 * n + 1))) /\
  (forall n, 4 ^ n <= psi_exp (2 * n + 1)) /\
  (forall x, primorial x <= 4 ^ x) /\
  (forall x, 2 <= x -> x - 2 <= pi x * (Nat.log2 x + 1)) /\
  (forall x, 4 <= x -> (pi x - Nat.sqrt x) * Nat.log2 (Nat.sqrt x) <= 2 * x) /\
  (forall n, 1 <= n -> exists p, is_prime p /\ n < p /\ p <= 2 * n) /\
  (forall n, 1 <= n -> next_prime n <= 2 * n).
Proof.
  split; [exact central_binom_scaled_divides_psi_exp|].
  split; [exact psi_exp_lower_4_pow|].
  split; [exact primorial_le_4_pow|].
  split; [exact chebyshev_pi_lower_log2|].
  split; [exact chebyshev_pi_upper_log2|].
  split; [exact bertrand_postulate|].
  exact next_prime_le_2n.
Qed.
