(** * MangoldtIdentity.v — The von Mangoldt identity for every n as ToS System

    E/R/R:
      Elements: natural numbers n >= 1, their divisors d, prime powers p^j.
      Roles:    [Lambda_exp]     — the selector of the prime-power skeleton:
                                   it returns p on p^j (j >= 1) and 1 elsewhere;
                [mangoldt_prod]  — the product of the selector over the
                                   divisors of n;
                "new prime power" — the one divisor of p * n that is not a
                                   divisor of n and on which the selector is
                                   not 1: p^(a+1), where p^a is the largest
                                   power of p dividing n.
      Rules:    mangoldt_prod (p * n) = p * mangoldt_prod n  for a prime p;
                mangoldt_prod 1 = 1;
                hence, descending by the least factor,
                mangoldt_prod n = n  for every n >= 1.

    P4 diagnostic (could it be otherwise?): passing from n to p * n adds
    exactly one prime-power divisor.  This is forced by Euclid's lemma: a
    power of another prime that divides p * n already divides n
    ([other_prime_pow_divides]).  Nothing here is a choice.

    VonMangoldt.v checks the identity by computation for n <= 20
    ([mangoldt_identity_upto_20]).  This file proves it for every n and gives
    [Lambda_exp] its specification: [Lambda_exp_pow], [Lambda_exp_cases],
    [Lambda_exp_not_pow].  The classical form  sum_{d|n} Lambda(d) = log n
    is the logarithm of this identity; the logarithm itself stays beyond the
    formalization.

    Written during the audit of the tome, Part XIII, step 6 (2026-12-05).

    STATUS: 34 Qed, 0 Admitted, 0 axioms
    Author: Horsocrates | Date: December 2026
*)

From Stdlib Require Import List.
From Stdlib Require Import PeanoNat.
From Stdlib Require Import Bool.
From Stdlib Require Import Lia.
From Stdlib Require Import Arith.
Import ListNotations.

From ToS Require Import stdlib.Primes.
From ToS Require Import numbertheory.ArithmeticFunctions.
From ToS Require Import numbertheory.PrimeFactorization.
From ToS Require Import numbertheory.PrimesAsAlgorithm.
From ToS Require Import numbertheory.VonMangoldt.

(* ================================================================= *)
(*  PART I: powers of a prime                                         *)
(* ================================================================= *)

Lemma pow_ge_1 : forall p j, 1 <= p -> 1 <= p ^ j.
Proof.
  intros p j Hp. assert (H : p ^ j <> 0) by (apply Nat.pow_nonzero; lia). lia.
Qed.

Lemma pow_ge_2 : forall p j, 2 <= p -> 1 <= j -> 2 <= p ^ j.
Proof.
  intros p j Hp Hj. destruct j as [|j]; [lia|].
  rewrite Nat.pow_succ_r'. assert (H := pow_ge_1 p j ltac:(lia)). nia.
Qed.

Lemma divides_pow_le : forall p i j, i <= j -> divides (p ^ i) (p ^ j).
Proof.
  intros p i j Hij. exists (p ^ (j - i)). rewrite <- Nat.pow_add_r.
  f_equal. lia.
Qed.

(** A prime dividing a power of a prime is that prime *)
Lemma prime_divides_pow : forall p q j,
  is_prime p -> is_prime q -> divides q (p ^ j) -> q = p.
Proof.
  intros p q j Hp Hq. induction j as [|j IH]; intro Hd.
  - simpl in Hd. assert (Hle : q <= 1) by (apply divides_le; [lia | exact Hd]).
    destruct Hq as [Hq2 _]. lia.
  - rewrite Nat.pow_succ_r' in Hd.
    destruct (euclid_lemma q p (p ^ j) Hq Hd) as [H | H].
    + apply prime_eq_of_divides; assumption.
    + apply IH. exact H.
Qed.

(** The least factor of p^j is p *)
Lemma smallest_factor_pow : forall p j,
  is_prime p -> 1 <= j -> smallest_factor (p ^ j) = p.
Proof.
  intros p j Hp Hj.
  assert (Hp2 : 2 <= p) by (destruct Hp; assumption).
  assert (Hn : 2 <= p ^ j) by (apply pow_ge_2; assumption).
  apply (prime_divides_pow p (smallest_factor (p ^ j)) j).
  - exact Hp.
  - apply smallest_factor_prime. exact Hn.
  - apply smallest_factor_divides. exact Hn.
Qed.

(** The boolean divisibility test, in both directions *)
Lemma divides_bool_true : forall d n,
  d <> 0 -> divides d n -> divides_bool d n = true.
Proof.
  intros d n Hd H. apply (proj2 (divides_bool_correct d n Hd)). exact H.
Qed.

Lemma divides_bool_true_inv : forall d n,
  d <> 0 -> divides_bool d n = true -> divides d n.
Proof.
  intros d n Hd H. apply (proj1 (divides_bool_correct d n Hd)). exact H.
Qed.

Lemma divides_bool_false : forall d n,
  d <> 0 -> ~ divides d n -> divides_bool d n = false.
Proof.
  intros d n Hd H. destruct (divides_bool d n) eqn:E; [|reflexivity].
  exfalso. apply H. apply (divides_bool_true_inv d n Hd E).
Qed.

(* ================================================================= *)
(*  PART II: the specification of Lambda_exp                          *)
(* ================================================================= *)

(** [is_pow_aux] answers true only on powers of p *)
Lemma is_pow_aux_sound : forall fuel p n,
  2 <= p -> is_pow_aux fuel p n = true -> exists j, n = p ^ j.
Proof.
  induction fuel as [|f IH]; intros p n Hp H.
  - cbn [is_pow_aux] in H. discriminate.
  - cbn [is_pow_aux] in H. destruct (Nat.eqb n 1) eqn:E1.
    + apply Nat.eqb_eq in E1. exists 0. simpl. exact E1.
    + destruct (divides_bool p n) eqn:Ed; [|discriminate].
      apply divides_bool_true_inv in Ed; [|lia].
      destruct Ed as [k Hk].
      assert (Hdiv : n / p = k).
      { rewrite Hk. rewrite Nat.mul_comm. apply Nat.div_mul. lia. }
      rewrite Hdiv in H. destruct (IH p k Hp H) as [j Hj].
      exists (S j). rewrite Nat.pow_succ_r'. rewrite <- Hj. exact Hk.
Qed.

(** ... and answers true on every power of p, given fuel above the exponent *)
Lemma is_pow_aux_complete : forall j fuel p,
  2 <= p -> j < fuel -> is_pow_aux fuel p (p ^ j) = true.
Proof.
  induction j as [|j IH]; intros fuel p Hp Hf.
  - destruct fuel as [|f]; [lia|]. reflexivity.
  - destruct fuel as [|f]; [lia|].
    cbn [is_pow_aux].
    assert (H2 : 2 <= p ^ S j) by (apply pow_ge_2; lia).
    destruct (Nat.eqb (p ^ S j) 1) eqn:E1.
    + apply Nat.eqb_eq in E1. lia.
    + assert (Hd : divides_bool p (p ^ S j) = true).
      { apply divides_bool_true; [lia|]. rewrite Nat.pow_succ_r'.
        apply divides_mul_l. }
      rewrite Hd.
      assert (Hq : p ^ S j / p = p ^ j).
      { rewrite Nat.pow_succ_r'. rewrite Nat.mul_comm. apply Nat.div_mul. lia. }
      rewrite Hq. apply IH; [exact Hp | lia].
Qed.

(** *** Lambda_exp on a prime power is the prime *)
Theorem Lambda_exp_pow : forall p j,
  is_prime p -> 1 <= j -> Lambda_exp (p ^ j) = p.
Proof.
  intros p j Hp Hj.
  assert (Hp2 : 2 <= p) by (destruct Hp; assumption).
  assert (Hn : 2 <= p ^ j) by (apply pow_ge_2; assumption).
  unfold Lambda_exp, is_prime_power_bool.
  rewrite (smallest_factor_pow p j Hp Hj).
  assert (H1 : (2 <=? p ^ j) = true) by (apply Nat.leb_le; exact Hn).
  assert (H2 : is_pow_aux (p ^ j) p (p ^ j) = true).
  { apply is_pow_aux_complete; [exact Hp2|]. apply Nat.pow_gt_lin_r. lia. }
  rewrite H1, H2. reflexivity.
Qed.

Corollary Lambda_exp_prime : forall p, is_prime p -> Lambda_exp p = p.
Proof.
  intros p Hp. assert (H := Lambda_exp_pow p 1 Hp (le_n 1)).
  rewrite Nat.pow_1_r in H. exact H.
Qed.

(** *** Every number is either sent to 1 or is a prime power sent to its prime *)
Theorem Lambda_exp_cases : forall d,
  Lambda_exp d = 1 \/
  exists p j, is_prime p /\ 1 <= j /\ d = p ^ j /\ Lambda_exp d = p.
Proof.
  intro d. destruct (is_prime_power_bool d) eqn:E.
  - right. unfold is_prime_power_bool in E. apply andb_true_iff in E.
    destruct E as [E1 E2]. apply Nat.leb_le in E1.
    assert (Hsp : is_prime (smallest_factor d))
      by (apply smallest_factor_prime; exact E1).
    assert (Hs2 : 2 <= smallest_factor d) by (destruct Hsp; assumption).
    destruct (is_pow_aux_sound d (smallest_factor d) d Hs2 E2) as [j Hj].
    assert (Hj1 : 1 <= j).
    { destruct j as [|j]; [|lia]. simpl in Hj. lia. }
    exists (smallest_factor d), j.
    split; [exact Hsp|]. split; [exact Hj1|]. split; [exact Hj|].
    transitivity (Lambda_exp (smallest_factor d ^ j)).
    + f_equal. exact Hj.
    + apply Lambda_exp_pow; assumption.
  - left. unfold Lambda_exp. rewrite E. reflexivity.
Qed.

Corollary Lambda_exp_not_pow : forall d,
  (forall p j, is_prime p -> 1 <= j -> d <> p ^ j) -> Lambda_exp d = 1.
Proof.
  intros d H. destruct (Lambda_exp_cases d) as [H1 | [p [j [Hp [Hj [Hd _]]]]]].
  - exact H1.
  - exfalso. exact (H p j Hp Hj Hd).
Qed.

(* ================================================================= *)
(*  PART III: the one new prime-power divisor of p * n                *)
(* ================================================================= *)

Lemma max_pow_below : forall p n b,
  2 <= p -> ~ divides (p ^ b) n ->
  exists a, a < b /\ divides (p ^ a) n /\ ~ divides (p ^ S a) n.
Proof.
  intros p n b Hp. induction b as [|b IH]; intro Hnd.
  - exfalso. apply Hnd. simpl. apply divides_1.
  - destruct (divides_bool (p ^ b) n) eqn:E.
    + apply divides_bool_true_inv in E; [|apply Nat.pow_nonzero; lia].
      exists b. split; [lia|]. split; [exact E | exact Hnd].
    + assert (Hnb : ~ divides (p ^ b) n).
      { intro Hd.
        assert (Hb : divides_bool (p ^ b) n = true)
          by (apply divides_bool_true; [apply Nat.pow_nonzero; lia | exact Hd]).
        congruence. }
      destruct (IH Hnb) as [a [Ha [H1 H2]]].
      exists a. split; [lia|]. split; assumption.
Qed.

(** The largest power of p dividing n >= 1 *)
Lemma max_pow_exists : forall p n, 2 <= p -> 1 <= n ->
  exists a, divides (p ^ a) n /\ ~ divides (p ^ S a) n.
Proof.
  intros p n Hp Hn.
  assert (Hnd : ~ divides (p ^ n) n).
  { intro Hd. apply divides_le in Hd; [|lia].
    assert (Hlt := Nat.pow_gt_lin_r p n ltac:(lia)). lia. }
  destruct (max_pow_below p n n Hp Hnd) as [a [_ [H1 H2]]].
  exists a. split; assumption.
Qed.

Lemma divides_mul_cancel_l : forall p a b,
  p <> 0 -> divides (p * a) (p * b) -> divides a b.
Proof.
  intros p a b Hp [k Hk]. exists k.
  apply (proj1 (Nat.mul_cancel_l b (a * k) p Hp)).
  rewrite Hk. rewrite Nat.mul_assoc. reflexivity.
Qed.

Lemma divides_mul_mono_l : forall p a b,
  divides a b -> divides (p * a) (p * b).
Proof.
  intros p a b [k Hk]. exists k. rewrite Hk. rewrite Nat.mul_assoc. reflexivity.
Qed.

(** Euclid's lemma for powers: a power of another prime dividing p * n
    divides n *)
Lemma other_prime_pow_divides : forall p q j n,
  is_prime p -> is_prime q -> q <> p ->
  divides (q ^ j) (p * n) -> divides (q ^ j) n.
Proof.
  intros p q j n Hp Hq Hne. induction j as [|j IH]; intro Hd.
  - simpl. apply divides_1.
  - assert (Hq2 : 2 <= q) by (destruct Hq; assumption).
    assert (Hj : divides (q ^ j) n).
    { apply IH. apply divides_trans with (q ^ S j); [|exact Hd].
      apply divides_pow_le. lia. }
    destruct Hj as [m Hm].
    assert (Hqm : divides q (p * m)).
    { apply (divides_mul_cancel_l (q ^ j)); [apply Nat.pow_nonzero; lia|].
      replace (q ^ j * q) with (q ^ S j)
        by (rewrite Nat.pow_succ_r'; apply Nat.mul_comm).
      replace (q ^ j * (p * m)) with (p * (q ^ j * m))
        by (apply Nat.mul_shuffle3).
      rewrite <- Hm. exact Hd. }
    destruct (euclid_lemma q p m Hq Hqm) as [H | H].
    + exfalso. apply Hne. apply prime_eq_of_divides; assumption.
    + rewrite Hm. rewrite Nat.pow_succ_r'. rewrite (Nat.mul_comm q (q ^ j)).
      apply divides_mul_mono_l. exact H.
Qed.

(** *** Among the divisors of p * n that do not divide n, the only prime
    power is p^(a+1) *)
Theorem new_prime_power_unique : forall p n a d,
  is_prime p -> 1 <= n ->
  divides (p ^ a) n -> ~ divides (p ^ S a) n ->
  divides d (p * n) -> ~ divides d n ->
  (exists q j, is_prime q /\ 1 <= j /\ d = q ^ j) ->
  d = p ^ S a.
Proof.
  intros p n a d Hp Hn Ha Hna Hd Hnd [q [j [Hq [Hj Hdq]]]].
  assert (Hp2 : 2 <= p) by (destruct Hp; assumption).
  rewrite Hdq in Hd, Hnd. rewrite Hdq.
  destruct (Nat.eq_dec q p) as [Heq | Hne].
  - rewrite Heq in Hd, Hnd. rewrite Heq. f_equal.
    destruct (Nat.lt_trichotomy j (S a)) as [Hlt | [He | Hgt]].
    + exfalso. apply Hnd. apply divides_trans with (p ^ a); [|exact Ha].
      apply divides_pow_le. lia.
    + exact He.
    + exfalso. apply Hna.
      apply (divides_mul_cancel_l p); [lia|].
      rewrite <- Nat.pow_succ_r'.
      apply divides_trans with (p ^ j); [|exact Hd].
      apply divides_pow_le. lia.
  - exfalso. apply Hnd. apply (other_prime_pow_divides p q j n); assumption.
Qed.

(* ================================================================= *)
(*  PART IV: products over lists                                      *)
(* ================================================================= *)

Definition mprod (f : nat -> nat) (l : list nat) : nat :=
  fold_right Nat.mul 1 (map f l).

Lemma mangoldt_prod_mprod : forall n,
  mangoldt_prod n = mprod Lambda_exp (divisors n).
Proof. reflexivity. Qed.

Lemma mprod_filter : forall (f : nat -> nat) (b : nat -> bool) (l : list nat),
  mprod f (filter b l) = mprod (fun d => if b d then f d else 1) l.
Proof.
  intros f b l. unfold mprod. induction l as [|x l IH]; [reflexivity|].
  cbn [filter map fold_right]. destruct (b x).
  - cbn [map fold_right]. rewrite IH. reflexivity.
  - rewrite IH. rewrite Nat.mul_1_l. reflexivity.
Qed.

Lemma mprod_ones : forall (f : nat -> nat) (l : list nat),
  (forall x, In x l -> f x = 1) -> mprod f l = 1.
Proof.
  intros f l H. unfold mprod. induction l as [|x l IH]; [reflexivity|].
  cbn [map fold_right]. rewrite (H x (or_introl eq_refl)).
  rewrite IH; [reflexivity|].
  intros y Hy. apply H. right. exact Hy.
Qed.

Lemma mprod_app : forall (f : nat -> nat) (l1 l2 : list nat),
  mprod f (l1 ++ l2) = mprod f l1 * mprod f l2.
Proof.
  intros f l1 l2. unfold mprod. induction l1 as [|x l IH].
  - cbn [app map fold_right]. rewrite Nat.mul_1_l. reflexivity.
  - cbn [app map fold_right]. rewrite IH. apply Nat.mul_assoc.
Qed.

(** Two functions that agree on a list without repetitions except at one
    point, where the first is c times the second *)
Lemma mprod_one_point : forall (f g : nat -> nat) (x c : nat) (l : list nat),
  NoDup l -> In x l -> f x = c * g x ->
  (forall y, In y l -> y <> x -> f y = g y) ->
  mprod f l = c * mprod g l.
Proof.
  intros f g x c l. unfold mprod.
  induction l as [|a l IH]; intros Hnd Hin Hx Hy.
  - destruct Hin.
  - assert (Hnotin : ~ In a l) by (inversion Hnd; assumption).
    assert (Hnd' : NoDup l) by (inversion Hnd; assumption).
    cbn [map fold_right]. destruct Hin as [Hax | Hin].
    + rewrite Hax. rewrite Hx.
      assert (E : map f l = map g l).
      { apply map_ext_in. intros y Hyl. apply Hy; [right; exact Hyl|].
        intro Heq. apply Hnotin. rewrite Hax. rewrite <- Heq. exact Hyl. }
      rewrite E. symmetry. apply Nat.mul_assoc.
    + assert (Hne : a <> x).
      { intro Heq. apply Hnotin. rewrite Heq. exact Hin. }
      rewrite (Hy a (or_introl eq_refl) Hne).
      assert (IH' : fold_right Nat.mul 1 (map f l) =
                    c * fold_right Nat.mul 1 (map g l)).
      { apply IH; [exact Hnd' | exact Hin | exact Hx |].
        intros y Hyl Hyx. apply Hy; [right; exact Hyl | exact Hyx]. }
      rewrite IH'. apply Nat.mul_shuffle3.
Qed.

(* ================================================================= *)
(*  PART V: the identity                                              *)
(* ================================================================= *)

(** The selector restricted to the divisors of n *)
Definition mangoldt_sel (n d : nat) : nat :=
  if divides_bool d n then Lambda_exp d else 1.

(** The product over the divisors of n, written over any range 1..B, B >= n *)
Lemma mangoldt_prod_range : forall n B, 1 <= n -> n <= B ->
  mangoldt_prod n = mprod (mangoldt_sel n) (seq 1 B).
Proof.
  intros n B Hn HB.
  rewrite mangoldt_prod_mprod. unfold divisors. rewrite mprod_filter.
  replace B with (n + (B - n)) by lia.
  rewrite seq_app, mprod_app.
  rewrite (mprod_ones (mangoldt_sel n) (seq (1 + n) (B - n))).
  - rewrite Nat.mul_1_r. reflexivity.
  - intros d Hd. apply in_seq in Hd. unfold mangoldt_sel.
    rewrite divides_bool_false; [reflexivity | lia |].
    intro H. apply divides_le in H; lia.
Qed.

(** *** THE STEP: multiplying n by a prime multiplies the product by it *)
Theorem mangoldt_prod_prime_step : forall p n,
  is_prime p -> 1 <= n -> mangoldt_prod (p * n) = p * mangoldt_prod n.
Proof.
  intros p n Hp Hn.
  assert (Hp2 : 2 <= p) by (destruct Hp; assumption).
  destruct (max_pow_exists p n Hp2 Hn) as [a [Ha Hna]].
  assert (Hpn : 1 <= p * n) by nia.
  assert (Hnpn : n <= p * n) by nia.
  assert (Hd0 : divides (p ^ S a) (p * n)).
  { rewrite Nat.pow_succ_r'. apply divides_mul_mono_l. exact Ha. }
  assert (Hpow0 : p ^ S a <> 0) by (apply Nat.pow_nonzero; lia).
  rewrite (mangoldt_prod_range (p * n) (p * n) Hpn (le_n _)).
  rewrite (mangoldt_prod_range n (p * n) Hn Hnpn).
  apply mprod_one_point with (x := p ^ S a).
  - apply seq_NoDup.
  - apply in_seq. split.
    + lia.
    + assert (H : p ^ S a <= p * n) by (apply divides_le; [lia | exact Hd0]).
      lia.
  - unfold mangoldt_sel.
    rewrite (divides_bool_true (p ^ S a) (p * n) Hpow0 Hd0).
    rewrite (divides_bool_false (p ^ S a) n Hpow0 Hna).
    rewrite (Lambda_exp_pow p (S a) Hp ltac:(lia)). lia.
  - intros y Hy Hne. apply in_seq in Hy. unfold mangoldt_sel.
    assert (Hy0 : y <> 0) by lia.
    destruct (divides_bool y n) eqn:E1.
    + assert (H1 : divides y n) by (apply divides_bool_true_inv; assumption).
      rewrite divides_bool_true; [reflexivity | exact Hy0 |].
      apply divides_trans with n; [exact H1|]. exists p. apply Nat.mul_comm.
    + destruct (divides_bool y (p * n)) eqn:E2; [|reflexivity].
      assert (H2 : divides y (p * n))
        by (apply divides_bool_true_inv; assumption).
      assert (H1 : ~ divides y n).
      { intro H. assert (Hb := divides_bool_true y n Hy0 H). congruence. }
      destruct (Lambda_exp_cases y) as [HL | [q [j [Hq [Hj [Hyq _]]]]]];
        [exact HL|].
      exfalso. apply Hne.
      apply (new_prime_power_unique p n a y Hp Hn Ha Hna H2 H1).
      exists q, j. split; [exact Hq|]. split; [exact Hj | exact Hyq].
Qed.

(** *** THE VON MANGOLDT IDENTITY, for every n >= 1:
        prod_{d | n} Lambda_exp(d) = n *)
Theorem mangoldt_identity : forall n, 1 <= n -> mangoldt_prod n = n.
Proof.
  induction n as [n IH] using lt_wf_ind. intro Hn.
  destruct (Nat.eq_dec n 1) as [E | E].
  - rewrite E. reflexivity.
  - assert (Hn2 : 2 <= n) by lia.
    destruct (smallest_factor_quotient n Hn2) as [Hq [Hm1 Hm2]].
    assert (Hp : is_prime (smallest_factor n))
      by (apply smallest_factor_prime; exact Hn2).
    assert (Hstep := mangoldt_prod_prime_step (smallest_factor n)
                       (n / smallest_factor n) Hp Hm1).
    rewrite (IH (n / smallest_factor n) Hm2 Hm1) in Hstep.
    rewrite <- Hq in Hstep. exact Hstep.
Qed.

(** Instances taken from the theorem, without computing divisors *)
Example mangoldt_prod_360 : mangoldt_prod 360 = 360.
Proof. apply mangoldt_identity. lia. Qed.

Example mangoldt_prod_2310 : mangoldt_prod 2310 = 2310.
Proof. apply mangoldt_identity. lia. Qed.

(* ================================================================= *)
(*  PART VI: the step of the summatory product psi_exp                *)
(* ================================================================= *)

Lemma psi_exp_step : forall x,
  psi_exp (S x) = psi_exp x * Lambda_exp (S x).
Proof.
  intro x.
  change (mprod Lambda_exp (seq 1 (S x)) =
          mprod Lambda_exp (seq 1 x) * Lambda_exp (S x)).
  rewrite seq_S, mprod_app. f_equal.
  unfold mprod. cbn [map fold_right]. apply Nat.mul_1_r.
Qed.

(** psi_exp grows exactly at prime powers, and there by the prime *)
Corollary psi_exp_at_prime_power : forall x p j,
  is_prime p -> 1 <= j -> S x = p ^ j -> psi_exp (S x) = psi_exp x * p.
Proof.
  intros x p j Hp Hj E. rewrite psi_exp_step. f_equal.
  rewrite E. apply Lambda_exp_pow; assumption.
Qed.

Corollary psi_exp_at_other : forall x,
  (forall p j, is_prime p -> 1 <= j -> S x <> p ^ j) ->
  psi_exp (S x) = psi_exp x.
Proof.
  intros x H. rewrite psi_exp_step. rewrite (Lambda_exp_not_pow (S x) H).
  apply Nat.mul_1_r.
Qed.

(* ================================================================= *)
(*  PART VII: summary                                                 *)
(* ================================================================= *)

Theorem mangoldt_summary :
  (forall p j, is_prime p -> 1 <= j -> Lambda_exp (p ^ j) = p) /\
  (forall d, (forall p j, is_prime p -> 1 <= j -> d <> p ^ j) ->
     Lambda_exp d = 1) /\
  (forall p n, is_prime p -> 1 <= n ->
     mangoldt_prod (p * n) = p * mangoldt_prod n) /\
  (forall n, 1 <= n -> mangoldt_prod n = n).
Proof.
  split; [exact Lambda_exp_pow|].
  split; [exact Lambda_exp_not_pow|].
  split; [exact mangoldt_prod_prime_step | exact mangoldt_identity].
Qed.
