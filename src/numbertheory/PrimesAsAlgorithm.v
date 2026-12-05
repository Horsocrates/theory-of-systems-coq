(** * PrimesAsAlgorithm.v — Primes as an Algorithm: every existence carries its element

    E/R/R:
      Elements: for a concrete n — the number [smallest_factor n], the finite
                list [factorize n], the number [next_prime n], the number
                [nth_prime k], the value [pi x].  Each is computed at a finite
                stage; nothing here is a completed infinite collection.
      Roles:    "atom of n"      — the least divisor above 1 (it is prime);
                "decomposition"  — the list of atoms whose product is n;
                "next atom"      — the least prime above a given bound;
                "counter"        — pi, the number of primes up to x.
      Rules:    trial division (search upward from 2, stop at d*d > n);
                "divide by the least factor and repeat";
                bounded search above N, the bound N! + 1 given by Euclid;
                iteration of "next atom" from 0.

    P4 diagnostic (could it be otherwise?): the statements
      [factor_exists]        : exists l, Forall is_prime l /\ prod_list l = n
      [exists_larger_prime]  : exists p, is_prime p /\ N < p
    name a rule and leave the element unnamed.  Here the element is written
    out as a function, and the specification is proved about the function:
      [factorize_spec], [next_prime_spec], [pi_nth_prime].
    The infinitude of primes is read as a property of the process
    k |-> nth_prime k: the counter takes the value k at the stage nth_prime k.

    Status:   general lemmas about [smallest_factor] (divides, prime, least);
              [factorize] with specification and canonicity (any prime
              factorization is a permutation of it); [next_prime] with
              specification, minimality and Euclid's bound; [nth_prime];
              exact value of the counter on the k-th prime; unboundedness
              of the counter with the stage written out.

    STATUS: 39 Qed, 0 Admitted, 0 axioms
    Author: Horsocrates | Date: December 2026
*)

From Stdlib Require Import List.
From Stdlib Require Import PeanoNat.
From Stdlib Require Import Bool.
From Stdlib Require Import Lia.
From Stdlib Require Import Arith.
From Stdlib Require Import Factorial.
From Stdlib Require Import Permutation.
Import ListNotations.

From ToS Require Import stdlib.Primes.
From ToS Require Import numbertheory.PrimeFactorization.
From ToS Require Import numbertheory.EuclidInfinitude.
From ToS Require Import numbertheory.PrimeCounting.

(* ================================================================= *)
(*  1. Reflection in both directions                                  *)
(* ================================================================= *)

(** 1. propositional primality gives the boolean test *)
Lemma is_prime_is_prime_bool : forall n, is_prime n -> is_prime_bool n = true.
Proof.
  intros n [Hn Hnd].
  destruct (is_prime_bool n) eqn:Hb; [reflexivity|].
  destruct (composite_has_small_factor n Hn Hb) as [d [Hd2 [Hdn Hdb]]].
  apply (proj1 (divides_bool_correct d n ltac:(lia))) in Hdb.
  exfalso. exact (Hnd d Hd2 Hdn Hdb).
Qed.

(** 2. the boolean test decides primality *)
Lemma is_prime_bool_iff : forall n, is_prime_bool n = true <-> is_prime n.
Proof.
  intro n. split.
  - apply is_prime_bool_true_is_prime.
  - apply is_prime_is_prime_bool.
Qed.

(** 3. a false test refutes primality *)
Lemma is_prime_bool_false_not_prime : forall n,
  is_prime_bool n = false -> ~ is_prime n.
Proof.
  intros n Hb Hp. apply is_prime_is_prime_bool in Hp. congruence.
Qed.

(* ================================================================= *)
(*  2. The least factor: general lemmas                               *)
(* ================================================================= *)

(** 4. invariant of trial division.  If no number in [2, d) divides n and
       the fuel covers the remaining range, the result divides n, lies in
       [2, n], and no number in [2, result) divides n. *)
Lemma smallest_factor_aux_spec : forall fuel n d,
  2 <= n -> 2 <= d -> n + 2 <= fuel + d ->
  (forall e, 2 <= e -> e < d -> ~ divides e n) ->
  let r := smallest_factor_aux fuel n d in
  divides r n /\ 2 <= r /\ r <= n /\
  (forall e, 2 <= e -> e < r -> ~ divides e n).
Proof.
  induction fuel as [|f IH]; intros n d Hn Hd Hfuel Hinv; cbv zeta.
  - simpl. split; [apply divides_refl; lia|].
    split; [lia|]. split; [lia|].
    intros e He2 Hen. apply Hinv; lia.
  - simpl. destruct (n <? d * d) eqn:Hsq.
    + apply Nat.ltb_lt in Hsq.
      split; [apply divides_refl; lia|].
      split; [lia|]. split; [lia|].
      intros e He2 Hen [k Hk].
      destruct (Nat.lt_ge_cases e d) as [Hed | Hde].
      * apply (Hinv e He2 Hed). exists k. exact Hk.
      * (* d <= e < n, n = e * k: the cofactor k lies in [2, d) *)
        assert (Hk2 : 2 <= k) by nia.
        assert (Hkd : k < d) by nia.
        apply (Hinv k Hk2 Hkd). exists e. lia.
    + apply Nat.ltb_ge in Hsq.
      destruct (divides_bool d n) eqn:Hdb.
      * apply (proj1 (divides_bool_correct d n ltac:(lia))) in Hdb.
        split; [exact Hdb|]. split; [lia|].
        split; [apply divides_le; [lia | exact Hdb]|].
        exact Hinv.
      * apply (IH n (S d)); [lia | lia | lia |].
        intros e He2 Hed Hdiv.
        destruct (Nat.eq_dec e d) as [-> | Hne].
        -- apply (proj2 (divides_bool_correct d n ltac:(lia))) in Hdiv.
           congruence.
        -- apply (Hinv e He2 ltac:(lia) Hdiv).
Qed.

(** 5. specification of [smallest_factor] *)
Lemma smallest_factor_spec : forall n, 2 <= n ->
  divides (smallest_factor n) n /\ 2 <= smallest_factor n /\
  smallest_factor n <= n /\
  (forall e, 2 <= e -> e < smallest_factor n -> ~ divides e n).
Proof.
  intros n Hn. unfold smallest_factor.
  apply (smallest_factor_aux_spec n n 2); [exact Hn | lia | lia |].
  intros e He2 He. lia.
Qed.

(** 6. the least factor divides n *)
Lemma smallest_factor_divides : forall n, 2 <= n ->
  divides (smallest_factor n) n.
Proof. intros n Hn. apply (smallest_factor_spec n Hn). Qed.

(** 7. the least factor is at least 2 *)
Lemma smallest_factor_ge_2 : forall n, 2 <= n -> 2 <= smallest_factor n.
Proof. intros n Hn. apply (smallest_factor_spec n Hn). Qed.

(** 8. the least factor does not exceed n *)
Lemma smallest_factor_le : forall n, 2 <= n -> smallest_factor n <= n.
Proof. intros n Hn. apply (smallest_factor_spec n Hn). Qed.

(** 9. the least factor is the least divisor above 1 *)
Lemma smallest_factor_least : forall n e, 2 <= n ->
  2 <= e -> divides e n -> smallest_factor n <= e.
Proof.
  intros n e Hn He Hdiv.
  destruct (Nat.le_gt_cases (smallest_factor n) e) as [Hle | Hgt]; [exact Hle|].
  exfalso.
  destruct (smallest_factor_spec n Hn) as [_ [_ [_ Hmin]]].
  exact (Hmin e He Hgt Hdiv).
Qed.

(** 10. the least factor is prime *)
Theorem smallest_factor_prime : forall n, 2 <= n ->
  is_prime (smallest_factor n).
Proof.
  intros n Hn.
  destruct (smallest_factor_spec n Hn) as [Hdiv [H2 [_ Hmin]]].
  split; [exact H2|].
  intros e He2 Her Hde.
  apply (Hmin e He2 Her).
  apply divides_trans with (b := smallest_factor n); assumption.
Qed.

(** 11. a number is prime exactly when it is its own least factor *)
Theorem prime_iff_smallest_factor_self : forall n, 2 <= n ->
  (is_prime n <-> smallest_factor n = n).
Proof.
  intros n Hn. split.
  - intros [_ Hnd].
    destruct (smallest_factor_spec n Hn) as [Hdiv [H2 [Hle _]]].
    destruct (Nat.eq_dec (smallest_factor n) n) as [Heq | Hne]; [exact Heq|].
    exfalso. apply (Hnd (smallest_factor n) H2 ltac:(lia) Hdiv).
  - intro Heq. rewrite <- Heq. apply smallest_factor_prime. exact Hn.
Qed.

(* ================================================================= *)
(*  3. Factorization as a function                                    *)
(* ================================================================= *)

(** Rule: take the least factor, divide, repeat.  The fuel bounds the number
    of steps; n steps always suffice, since every step at least halves n. *)
Fixpoint factorize_aux (fuel n : nat) : list nat :=
  match fuel with
  | O => []
  | S f =>
    if n <? 2 then []
    else smallest_factor n :: factorize_aux f (n / smallest_factor n)
  end.

Definition factorize (n : nat) : list nat := factorize_aux n n.

(** 12. dividing by the least factor: exact quotient, strictly smaller, positive *)
Lemma smallest_factor_quotient : forall n, 2 <= n ->
  n = smallest_factor n * (n / smallest_factor n) /\
  1 <= n / smallest_factor n /\ n / smallest_factor n < n.
Proof.
  intros n Hn.
  destruct (smallest_factor_spec n Hn) as [[k Hk] [H2 [Hle _]]].
  set (p := smallest_factor n) in *.
  assert (Hq : n / p = k).
  { rewrite Hk at 1. rewrite Nat.mul_comm. apply Nat.div_mul. lia. }
  rewrite Hq. split; [exact Hk|]. split; nia.
Qed.

(** 13. invariant of the factorization loop *)
Lemma factorize_aux_spec : forall fuel n, 1 <= n -> n <= fuel ->
  Forall is_prime (factorize_aux fuel n) /\
  prod_list (factorize_aux fuel n) = n.
Proof.
  induction fuel as [|f IH]; intros n Hn Hfuel; [lia|].
  simpl. destruct (n <? 2) eqn:Hlt.
  - apply Nat.ltb_lt in Hlt. split; [constructor|]. simpl. lia.
  - apply Nat.ltb_ge in Hlt.
    destruct (smallest_factor_quotient n Hlt) as [Heq [Hq1 Hqn]].
    destruct (IH (n / smallest_factor n) Hq1 ltac:(lia)) as [Hall Hprod].
    split.
    + constructor; [apply smallest_factor_prime; exact Hlt | exact Hall].
    + rewrite prod_cons, Hprod. symmetry. exact Heq.
Qed.

(** 14. SPECIFICATION: [factorize n] is a list of primes with product n *)
Theorem factorize_spec : forall n, 1 <= n ->
  Forall is_prime (factorize n) /\ prod_list (factorize n) = n.
Proof.
  intros n Hn. unfold factorize. apply factorize_aux_spec; [exact Hn | lia].
Qed.

(** 15. every member of the computed list is prime *)
Corollary factorize_primes : forall n, 1 <= n -> Forall is_prime (factorize n).
Proof. intros n Hn. apply (factorize_spec n Hn). Qed.

(** 16. the product of the computed list is n *)
Corollary factorize_prod : forall n, 1 <= n -> prod_list (factorize n) = n.
Proof. intros n Hn. apply (factorize_spec n Hn). Qed.

(** 17. the computed list starts with the least factor *)
Lemma factorize_head : forall n, 2 <= n ->
  exists l, factorize n = smallest_factor n :: l.
Proof.
  intros n Hn. unfold factorize.
  destruct n as [|m]; [lia|]. simpl.
  destruct (S m <? 2) eqn:Hlt.
  - apply Nat.ltb_lt in Hlt. lia.
  - eexists. reflexivity.
Qed.

(** 18. CANONICITY: any prime factorization of n is a permutation of the
        computed one (uniqueness, with the representative written out) *)
Theorem factorize_canonical : forall n l, 1 <= n ->
  Forall is_prime l -> prod_list l = n -> Permutation l (factorize n).
Proof.
  intros n l Hn Hl Hprod.
  destruct (factorize_spec n Hn) as [Hall Hp].
  apply prime_factorization_unique; [exact Hl | exact Hall |].
  rewrite Hprod, Hp. reflexivity.
Qed.

(** 19. [factor_exists] with the witness written out *)
Corollary factor_exists_explicit : forall n, 1 <= n ->
  exists l, l = factorize n /\ Forall is_prime l /\ prod_list l = n.
Proof.
  intros n Hn. exists (factorize n).
  split; [reflexivity | apply factorize_spec; exact Hn].
Qed.

(** 20-22. computed values *)
Example factorize_1 : factorize 1 = [].
Proof. vm_compute. reflexivity. Qed.

Example factorize_12 : factorize 12 = [2; 2; 3].
Proof. vm_compute. reflexivity. Qed.

Example factorize_360 : factorize 360 = [2; 2; 2; 3; 3; 5].
Proof. vm_compute. reflexivity. Qed.

(* ================================================================= *)
(*  4. The next prime as a function                                   *)
(* ================================================================= *)

(** Rule: test c, c+1, c+2, ... and return the first number that passes the
    primality test.  The fuel bounds the search. *)
Fixpoint next_prime_aux (fuel c : nat) : nat :=
  match fuel with
  | O => c
  | S f => if is_prime_bool c then c else next_prime_aux f (S c)
  end.

(** Search above N; the bound N! + 1 is Euclid's. *)
Definition next_prime (N : nat) : nat := next_prime_aux (fact N) (S N).

(** 23. invariant of the search: if a prime lies in [c, c + fuel], the search
        returns the least prime that is at least c *)
Lemma next_prime_aux_spec : forall fuel c q,
  is_prime_bool q = true -> c <= q -> q <= c + fuel ->
  is_prime_bool (next_prime_aux fuel c) = true /\
  c <= next_prime_aux fuel c /\ next_prime_aux fuel c <= q /\
  (forall m, c <= m -> m < next_prime_aux fuel c -> is_prime_bool m = false).
Proof.
  induction fuel as [|f IH]; intros c q Hq Hcq Hqf.
  - simpl. assert (q = c) by lia. subst q.
    split; [exact Hq|]. split; [lia|]. split; [lia|]. intros m H1 H2. lia.
  - simpl. destruct (is_prime_bool c) eqn:Hc.
    + split; [exact Hc|]. split; [lia|]. split; [lia|]. intros m H1 H2. lia.
    + assert (Hne : q <> c) by (intro Heq; subst q; congruence).
      destruct (IH (S c) q Hq ltac:(lia) ltac:(lia)) as [Hp [Hge [Hle Hmin]]].
      split; [exact Hp|]. split; [lia|]. split; [exact Hle|].
      intros m H1 H2.
      destruct (Nat.eq_dec m c) as [-> | Hmc]; [exact Hc|].
      apply Hmin; lia.
Qed.

(** 24. Euclid with the bound: a prime lies in (N, N! + 1] *)
Lemma prime_in_euclid_range : forall N,
  exists q, is_prime q /\ N < q /\ q <= fact N + 1.
Proof.
  intro N.
  assert (HM : 2 <= fact N + 1) by (pose proof (fact_neq_0 N); lia).
  destruct (exists_prime_divisor (fact N + 1) HM) as [p [Hp Hpd]].
  exists p. split; [exact Hp|]. split.
  - destruct (Nat.le_gt_cases p N) as [Hle | Hgt]; [|exact Hgt].
    exfalso.
    assert (Hpf : divides p (fact N))
      by (apply divides_fact; [destruct Hp; lia | exact Hle]).
    destruct Hpd as [k Hk]. destruct Hpf as [j Hj].
    destruct Hp as [Hp2 _].
    assert (Heq : p * j + 1 = p * k) by lia.
    assert (Hkj : j < k).
    { destruct (Nat.le_gt_cases k j) as [Hkle | Hkgt]; [|exact Hkgt].
      assert (p * k <= p * j) by (apply Nat.mul_le_mono_l; exact Hkle). lia. }
    assert (Hge : p * (j + 1) <= p * k) by (apply Nat.mul_le_mono_l; lia).
    rewrite Nat.mul_add_distr_l in Hge. lia.
  - apply divides_le; [lia | exact Hpd].
Qed.

(** 25. full specification of [next_prime] in boolean form *)
Lemma next_prime_bool_spec : forall N,
  is_prime_bool (next_prime N) = true /\ N < next_prime N /\
  next_prime N <= fact N + 1 /\
  (forall m, N < m -> m < next_prime N -> is_prime_bool m = false).
Proof.
  intro N. unfold next_prime.
  destruct (prime_in_euclid_range N) as [q [Hq [HNq Hqb]]].
  apply is_prime_is_prime_bool in Hq.
  destruct (next_prime_aux_spec (fact N) (S N) q Hq ltac:(lia) ltac:(lia))
    as [Hp [Hge [Hle Hmin]]].
  split; [exact Hp|]. split; [lia|]. split; [lia|].
  intros m H1 H2. apply Hmin; lia.
Qed.

(** 26. SPECIFICATION: [next_prime N] is a prime above N *)
Theorem next_prime_spec : forall N, is_prime (next_prime N) /\ N < next_prime N.
Proof.
  intro N. destruct (next_prime_bool_spec N) as [Hp [Hgt _]].
  split; [apply is_prime_bool_true_is_prime; exact Hp | exact Hgt].
Qed.

(** 27. MINIMALITY: no prime lies strictly between N and [next_prime N] *)
Theorem next_prime_least : forall N m,
  N < m -> m < next_prime N -> ~ is_prime m.
Proof.
  intros N m H1 H2. apply is_prime_bool_false_not_prime.
  destruct (next_prime_bool_spec N) as [_ [_ [_ Hmin]]]. apply Hmin; assumption.
Qed.

(** 28. the search stays inside Euclid's bound *)
Lemma next_prime_le_euclid : forall N, next_prime N <= fact N + 1.
Proof. intro N. apply (next_prime_bool_spec N). Qed.

(** 29. [exists_larger_prime] with the witness written out *)
Corollary exists_larger_prime_explicit : forall N,
  exists p, p = next_prime N /\ is_prime p /\ N < p.
Proof.
  intro N. exists (next_prime N). split; [reflexivity | apply next_prime_spec].
Qed.

(** 30. computed values *)
Example next_prime_values :
  next_prime 0 = 2 /\ next_prime 2 = 3 /\ next_prime 3 = 5 /\
  next_prime 5 = 7 /\ next_prime 7 = 11.
Proof. vm_compute. repeat split; reflexivity. Qed.

(* ================================================================= *)
(*  5. The k-th prime and the counter                                 *)
(* ================================================================= *)

(** The k-th prime: k steps of "next prime" from 0.
    nth_prime 0 = 0 (no prime yet), nth_prime 1 = 2, nth_prime 2 = 3, ... *)
Fixpoint nth_prime (k : nat) : nat :=
  match k with
  | O => O
  | S j => next_prime (nth_prime j)
  end.

(** 31. every stage after the zeroth is a prime *)
Lemma nth_prime_is_prime : forall k, is_prime (nth_prime (S k)).
Proof. intro k. simpl. apply next_prime_spec. Qed.

(** 32. the process is strictly increasing *)
Lemma nth_prime_increasing : forall k, nth_prime k < nth_prime (S k).
Proof. intro k. simpl. apply next_prime_spec. Qed.

(** 33. one step of the counter *)
Lemma pi_succ : forall x,
  pi (S x) = pi x + (if is_prime_bool (S x) then 1 else 0).
Proof.
  intro x. unfold pi, sieve.
  destruct x as [|y].
  - vm_compute. reflexivity.
  - replace (S (S y) - 1) with (S y) by lia.
    replace (S y - 1) with y by lia.
    rewrite seq_S, filter_app, length_app. simpl.
    destruct (is_prime_bool (S (S y))); reflexivity.
Qed.

(** 34. the counter stands still on a stretch without primes *)
Lemma pi_const_on_gap : forall N d,
  (forall m, N < m -> m <= N + d -> is_prime_bool m = false) ->
  pi (N + d) = pi N.
Proof.
  intros N d. induction d as [|e IH]; intro Hgap.
  - rewrite Nat.add_0_r. reflexivity.
  - replace (N + S e) with (S (N + e)) by lia.
    rewrite pi_succ.
    rewrite (Hgap (S (N + e)) ltac:(lia) ltac:(lia)).
    rewrite Nat.add_0_r. apply IH.
    intros m H1 H2. apply Hgap; lia.
Qed.

(** 35. the counter grows by exactly one at the next prime *)
Theorem pi_next_prime : forall N, pi (next_prime N) = S (pi N).
Proof.
  intro N.
  destruct (next_prime_bool_spec N) as [Hp [Hgt [_ Hmin]]].
  set (y := next_prime N) in *.
  destruct y as [|z]; [lia|].
  rewrite pi_succ, Hp.
  replace z with (N + (z - N)) by lia.
  rewrite pi_const_on_gap; [lia|].
  intros m H1 H2. apply Hmin; lia.
Qed.

(** 36. EXACT VALUE: the counter equals k at the k-th prime *)
Theorem pi_nth_prime : forall k, pi (nth_prime k) = k.
Proof.
  induction k as [|j IH].
  - vm_compute. reflexivity.
  - simpl. rewrite pi_next_prime, IH. reflexivity.
Qed.

(** 37. UNBOUNDEDNESS of the counter, the stage written out *)
Theorem pi_unbounded : forall M, exists x, x = nth_prime M /\ M <= pi x.
Proof.
  intro M. exists (nth_prime M). split; [reflexivity|].
  rewrite pi_nth_prime. lia.
Qed.

(** 38. computed values of the process of primes *)
Example nth_prime_values :
  nth_prime 1 = 2 /\ nth_prime 2 = 3 /\ nth_prime 3 = 5 /\
  nth_prime 4 = 7 /\ nth_prime 5 = 11.
Proof. vm_compute. repeat split; reflexivity. Qed.

(* ================================================================= *)
(*  6. Summary                                                        *)
(* ================================================================= *)

(** 39. Primes as an algorithm: four elements written out, each with its
        specification. *)
Theorem primes_as_algorithm :
  (forall n, 2 <= n ->
     is_prime (smallest_factor n) /\ divides (smallest_factor n) n /\
     (forall e, 2 <= e -> divides e n -> smallest_factor n <= e)) /\
  (forall n, 1 <= n ->
     Forall is_prime (factorize n) /\ prod_list (factorize n) = n) /\
  (forall N, is_prime (next_prime N) /\ N < next_prime N /\
     (forall m, N < m -> m < next_prime N -> ~ is_prime m)) /\
  (forall k, pi (nth_prime k) = k).
Proof.
  split; [|split; [|split]].
  - intros n Hn. split; [apply smallest_factor_prime; exact Hn|].
    split; [apply smallest_factor_divides; exact Hn|].
    intros e He Hdiv. apply smallest_factor_least; assumption.
  - apply factorize_spec.
  - intro N. destruct (next_prime_spec N) as [Hp Hgt].
    split; [exact Hp|]. split; [exact Hgt|].
    intros m H1 H2. apply next_prime_least with (N := N); assumption.
  - apply pi_nth_prime.
Qed.
