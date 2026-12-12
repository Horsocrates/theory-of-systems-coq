(** * PsiExpLcm.v — The exponentiated Chebyshev psi is lcm(1..x) as ToS System

    E/R/R:
      Elements: natural numbers; the finite range 1..x; the number
                [psi_exp x] — the product of [Lambda_exp n] over n <= x.
      Roles:    [psi_exp]  — the counter of the prime-power skeleton up to x
                             (the exponentiated Chebyshev function e^psi(x));
                [lcm_upto] — the least common multiple of 1, ..., x;
                a prime power p^k = x + 1 — the one event at which both grow.
      Rules:    lcm_upto (x + 1) = lcm_upto x * Lambda_exp (x + 1):
                at a prime power p^k the least common multiple gains exactly
                one factor p; at any other number it does not change.
                Hence psi_exp x = lcm_upto x for every x.

    P4 diagnostic (could it be otherwise?): a number that is not a prime
    power splits into two coprime factors, both smaller, both already
    dividing lcm(1..x) — so it adds nothing; a prime power p^k adds one p,
    because p^(k-1) is already there and p^k is not.  Both facts are forced
    by Euclid's lemma.

    Classically: e^psi(x) = lcm(1, ..., x).  The logarithm of this equality
    (psi itself) stays beyond the formalization.

    Written during the audit of the tome, Part XIII, step 6 (2026-12-05).

    STATUS: 19 Qed, 0 Admitted, 0 axioms
    Author: Horsocrates | Date: December 2026
*)

From Stdlib Require Import List.
From Stdlib Require Import PeanoNat.
From Stdlib Require Import Bool.
From Stdlib Require Import Lia.
From Stdlib Require Import Arith.
Import ListNotations.

From ToS Require Import stdlib.Primes.
From ToS Require Import numbertheory.PrimeFactorization.
From ToS Require Import numbertheory.PrimesAsAlgorithm.
From ToS Require Import numbertheory.VonMangoldt.
From ToS Require Import numbertheory.MangoldtIdentity.

(* ================================================================= *)
(*  PART I: the least common multiple, in the project's divisibility  *)
(* ================================================================= *)

Lemma lcm_divides_l : forall a b, divides a (Nat.lcm a b).
Proof.
  intros a b. apply (proj2 (divides_iff_Ndivide _ _)). apply Nat.divide_lcm_l.
Qed.

Lemma lcm_divides_r : forall a b, divides b (Nat.lcm a b).
Proof.
  intros a b. apply (proj2 (divides_iff_Ndivide _ _)). apply Nat.divide_lcm_r.
Qed.

Lemma lcm_divides_least : forall a b c,
  divides a c -> divides b c -> divides (Nat.lcm a b) c.
Proof.
  intros a b c Ha Hb. apply (proj2 (divides_iff_Ndivide _ _)).
  apply Nat.lcm_least; apply (proj1 (divides_iff_Ndivide _ _)); assumption.
Qed.

Lemma divides_antisym : forall a b, divides a b -> divides b a -> a = b.
Proof.
  intros a b Ha Hb.
  apply Nat.divide_antisym; apply (proj1 (divides_iff_Ndivide _ _)); assumption.
Qed.

(** lcm(1, ..., x) *)
Fixpoint lcm_upto (x : nat) : nat :=
  match x with
  | O => 1
  | S y => Nat.lcm (lcm_upto y) (S y)
  end.

Lemma lcm_upto_pos : forall x, 1 <= lcm_upto x.
Proof.
  induction x as [|x IH]; [cbn [lcm_upto]; lia|].
  cbn [lcm_upto].
  destruct (Nat.eq_dec (Nat.lcm (lcm_upto x) (S x)) 0) as [E | E]; [|lia].
  apply Nat.lcm_eq_0 in E. lia.
Qed.

(** Every number of the range divides it ... *)
Lemma lcm_upto_divisible : forall x m,
  1 <= m -> m <= x -> divides m (lcm_upto x).
Proof.
  induction x as [|x IH]; intros m Hm Hx; [lia|].
  cbn [lcm_upto]. destruct (Nat.eq_dec m (S x)) as [E | E].
  - rewrite E. apply lcm_divides_r.
  - apply divides_trans with (lcm_upto x); [apply IH; lia | apply lcm_divides_l].
Qed.

(** ... and it divides every common multiple of the range *)
Lemma lcm_upto_least : forall x c,
  (forall m, 1 <= m -> m <= x -> divides m c) -> divides (lcm_upto x) c.
Proof.
  induction x as [|x IH]; intros c H.
  - cbn [lcm_upto]. apply divides_1.
  - cbn [lcm_upto]. apply lcm_divides_least.
    + apply IH. intros m Hm Hx. apply H; lia.
    + apply H; lia.
Qed.

(* ================================================================= *)
(*  PART II: prime powers and the least common multiple               *)
(* ================================================================= *)

(** n = p^a * m with p not dividing m *)
Lemma pow_cofactor : forall p n, is_prime p -> 1 <= n ->
  exists a m, n = p ^ a * m /\ ~ divides p m /\ 1 <= m.
Proof.
  intros p n Hp Hn. assert (Hp2 : 2 <= p) by (destruct Hp; assumption).
  destruct (max_pow_exists p n Hp2 Hn) as [a [[m Hm] Hna]].
  exists a, m. split; [exact Hm|]. split.
  - intros [k Hk]. apply Hna. exists k. rewrite Hm, Hk.
    rewrite Nat.pow_succ_r'. rewrite Nat.mul_assoc.
    rewrite (Nat.mul_comm (p ^ a) p). reflexivity.
  - destruct m as [|m]; [|lia]. rewrite Nat.mul_0_r in Hm. lia.
Qed.

(** Euclid's lemma for a power: q^j dividing m * n, q not dividing m,
    divides n *)
Lemma coprime_pow_divides : forall q j m n,
  is_prime q -> ~ divides q m ->
  divides (q ^ j) (m * n) -> divides (q ^ j) n.
Proof.
  intros q j m n Hq Hnm. induction j as [|j IH]; intro Hd.
  - simpl. apply divides_1.
  - assert (Hq2 : 2 <= q) by (destruct Hq; assumption).
    assert (Hj : divides (q ^ j) n).
    { apply IH. apply divides_trans with (q ^ S j); [|exact Hd].
      apply divides_pow_le. lia. }
    destruct Hj as [c Hc].
    assert (Hqc : divides q (m * c)).
    { apply (divides_mul_cancel_l (q ^ j)); [apply Nat.pow_nonzero; lia|].
      replace (q ^ j * q) with (q ^ S j)
        by (rewrite Nat.pow_succ_r'; apply Nat.mul_comm).
      replace (q ^ j * (m * c)) with (m * (q ^ j * c))
        by (apply Nat.mul_shuffle3).
      rewrite <- Hc. exact Hd. }
    destruct (euclid_lemma q m c Hq Hqc) as [H | H].
    + exfalso. exact (Hnm H).
    + rewrite Hc. rewrite Nat.pow_succ_r'. rewrite (Nat.mul_comm q (q ^ j)).
      apply divides_mul_mono_l. exact H.
Qed.

(** A prime power dividing lcm(a, b) divides a or divides b *)
Lemma prime_pow_divides_lcm : forall p j a b,
  is_prime p -> 1 <= a -> 1 <= b ->
  divides (p ^ j) (Nat.lcm a b) ->
  divides (p ^ j) a \/ divides (p ^ j) b.
Proof.
  intros p j a b Hp Ha Hb Hd.
  assert (Hp2 : 2 <= p) by (destruct Hp; assumption).
  destruct (pow_cofactor p a Hp Ha) as [al [a' [Ea [Hna' _]]]].
  destruct (pow_cofactor p b Hp Hb) as [be [b' [Eb [Hnb' _]]]].
  destruct (Nat.le_gt_cases j al) as [Hja | Hja].
  - left. rewrite Ea. apply divides_trans with (p ^ al);
      [apply divides_pow_le; exact Hja | apply divides_mul_l].
  - destruct (Nat.le_gt_cases j be) as [Hjb | Hjb].
    + right. rewrite Eb. apply divides_trans with (p ^ be);
        [apply divides_pow_le; exact Hjb | apply divides_mul_l].
    + exfalso.
      pose (M := Nat.max al be).
      assert (HMa : al <= M) by apply Nat.le_max_l.
      assert (HMb : be <= M) by apply Nat.le_max_r.
      assert (HMj : M < j) by (unfold M; apply Nat.max_lub_lt; assumption).
      clearbody M.
      assert (Hc1 : divides a (p ^ M * (a' * b'))).
      { exists (p ^ (M - al) * b'). rewrite Ea.
        replace (p ^ M) with (p ^ al * p ^ (M - al))
          by (rewrite <- Nat.pow_add_r; f_equal; lia).
        first [ring | lia | nia]. }
      assert (Hc2 : divides b (p ^ M * (a' * b'))).
      { exists (p ^ (M - be) * a'). rewrite Eb.
        replace (p ^ M) with (p ^ be * p ^ (M - be))
          by (rewrite <- Nat.pow_add_r; f_equal; lia).
        first [ring | lia | nia]. }
      assert (Hl : divides (Nat.lcm a b) (p ^ M * (a' * b')))
        by (apply lcm_divides_least; assumption).
      assert (H1 : divides (p ^ S M) (p ^ M * (a' * b'))).
      { apply divides_trans with (p ^ j); [apply divides_pow_le; lia|].
        apply divides_trans with (Nat.lcm a b); assumption. }
      assert (H2 : divides p (a' * b')).
      { apply (divides_mul_cancel_l (p ^ M)); [apply Nat.pow_nonzero; lia|].
        replace (p ^ M * p) with (p ^ S M)
          by (rewrite Nat.pow_succ_r'; apply Nat.mul_comm).
        exact H1. }
      destruct (euclid_lemma p a' b' Hp H2) as [H | H];
        [exact (Hna' H) | exact (Hnb' H)].
Qed.

(** A prime power dividing lcm(1..x) is at most x *)
Lemma prime_pow_in_lcm_upto : forall p j x,
  is_prime p -> 1 <= j -> divides (p ^ j) (lcm_upto x) -> p ^ j <= x.
Proof.
  intros p j x Hp Hj. assert (Hp2 : 2 <= p) by (destruct Hp; assumption).
  assert (H2 : 2 <= p ^ j) by (apply pow_ge_2; assumption).
  induction x as [|x IH]; intro Hd.
  - cbn [lcm_upto] in Hd. apply divides_le in Hd; lia.
  - cbn [lcm_upto] in Hd.
    destruct (prime_pow_divides_lcm p j (lcm_upto x) (S x) Hp
                (lcm_upto_pos x) ltac:(lia) Hd) as [H | H].
    + assert (H' := IH H). lia.
    + apply divides_le in H; lia.
Qed.

(* ================================================================= *)
(*  PART III: the step of the least common multiple                   *)
(* ================================================================= *)

(** A number that is not a prime power already divides lcm(1..x) *)
Lemma not_pow_divides_lcm_upto : forall x,
  2 <= S x -> Lambda_exp (S x) = 1 -> divides (S x) (lcm_upto x).
Proof.
  intros x Hx HL. remember (S x) as n eqn:En.
  assert (Hp : is_prime (smallest_factor n))
    by (apply smallest_factor_prime; exact Hx).
  assert (Hpn : divides (smallest_factor n) n)
    by (apply smallest_factor_divides; exact Hx).
  remember (smallest_factor n) as p eqn:Ep.
  assert (Hp2 : 2 <= p) by (destruct Hp; assumption).
  destruct (pow_cofactor p n Hp ltac:(lia)) as [a [m [Em [Hnm Hm1]]]].
  assert (Ha : 1 <= a).
  { destruct a as [|a]; [|lia]. exfalso. apply Hnm.
    assert (E0 : n = m) by (rewrite Em; simpl; lia).
    rewrite <- E0. exact Hpn. }
  assert (Hm2 : 2 <= m).
  { destruct (Nat.eq_dec m 1) as [E1 | E1]; [|lia]. exfalso.
    rewrite E1, Nat.mul_1_r in Em.
    assert (HLp := Lambda_exp_pow p a Hp Ha). rewrite <- Em in HLp. lia. }
  assert (Hpa1 : 1 <= p ^ a) by (apply pow_ge_1; lia).
  assert (Hpa2 : 2 <= p ^ a) by (apply pow_ge_2; assumption).
  assert (Hpax : p ^ a <= x) by nia.
  assert (Hmx : m <= x) by nia.
  assert (D1 : divides (p ^ a) (lcm_upto x))
    by (apply lcm_upto_divisible; assumption).
  assert (D2 : divides m (lcm_upto x)) by (apply lcm_upto_divisible; lia).
  destruct D2 as [c Hc].
  assert (D3 : divides (p ^ a) c).
  { apply (coprime_pow_divides p a m c Hp Hnm). rewrite <- Hc. exact D1. }
  destruct D3 as [c' Hc'].
  exists c'. rewrite Hc, Hc', Em.
  rewrite Nat.mul_assoc. rewrite (Nat.mul_comm m (p ^ a)). reflexivity.
Qed.

(** *** THE STEP: lcm(1..x+1) = lcm(1..x) * Lambda_exp (x+1) *)
Theorem lcm_upto_step : forall x,
  lcm_upto (S x) = lcm_upto x * Lambda_exp (S x).
Proof.
  intro x. cbn [lcm_upto].
  destruct (Lambda_exp_cases (S x)) as [H1 | [p [k [Hp [Hk [En HL]]]]]].
  - rewrite H1, Nat.mul_1_r.
    assert (Hd : divides (S x) (lcm_upto x)).
    { destruct x as [|x].
      - apply divides_1.
      - apply not_pow_divides_lcm_upto; [lia | exact H1]. }
    apply divides_antisym.
    + apply lcm_divides_least; [apply divides_refl | exact Hd].
      assert (H := lcm_upto_pos x). lia.
    + apply lcm_divides_l.
  - rewrite HL.
    assert (Hp2 : 2 <= p) by (destruct Hp; assumption).
    destruct k as [|k']; [lia|].
    assert (HP1 : 1 <= p ^ k') by (apply pow_ge_1; lia).
    assert (En' : S x = p * p ^ k') by (rewrite En; apply Nat.pow_succ_r').
    assert (HPx : p ^ k' <= x) by nia.
    assert (Da : divides (p ^ k') (lcm_upto x))
      by (apply lcm_upto_divisible; assumption).
    assert (Db : ~ divides (p ^ S k') (lcm_upto x)).
    { intro H.
      apply (prime_pow_in_lcm_upto p (S k') x Hp ltac:(lia)) in H. lia. }
    destruct Da as [t Ht].
    assert (Hnt : ~ divides p t).
    { intros [t' Ht']. apply Db. exists t'. rewrite Ht, Ht'.
      rewrite Nat.pow_succ_r'. rewrite Nat.mul_assoc.
      rewrite (Nat.mul_comm (p ^ k') p). reflexivity. }
    apply divides_antisym.
    + apply lcm_divides_least.
      * apply divides_mul_l.
      * exists t. rewrite En', Ht.
        rewrite (Nat.mul_comm (p ^ k' * t) p). apply Nat.mul_assoc.
    + destruct (lcm_divides_l (lcm_upto x) (S x)) as [c Hc].
      assert (Hs : divides (S x) (Nat.lcm (lcm_upto x) (S x)))
        by apply lcm_divides_r.
      assert (Hpc : divides p (t * c)).
      { apply (divides_mul_cancel_l (p ^ k')); [apply Nat.pow_nonzero; lia|].
        replace (p ^ k' * p) with (S x) by (rewrite En'; apply Nat.mul_comm).
        replace (p ^ k' * (t * c)) with (Nat.lcm (lcm_upto x) (S x))
          by (rewrite Hc, Ht; symmetry; apply Nat.mul_assoc).
        exact Hs. }
      destruct (euclid_lemma p t c Hp Hpc) as [H | H];
        [exfalso; exact (Hnt H)|].
      destruct H as [c' Hc'].
      exists c'. rewrite Hc, Hc'. apply Nat.mul_assoc.
Qed.

(* ================================================================= *)
(*  PART IV: psi_exp is the least common multiple of 1..x             *)
(* ================================================================= *)

(** *** e^psi(x) = lcm(1, ..., x) *)
Theorem psi_exp_is_lcm : forall x, psi_exp x = lcm_upto x.
Proof.
  induction x as [|x IH]; [reflexivity|].
  rewrite psi_exp_step, IH. symmetry. apply lcm_upto_step.
Qed.

(** Every number up to x divides psi_exp x ... *)
Corollary psi_exp_divisible : forall x m,
  1 <= m -> m <= x -> divides m (psi_exp x).
Proof.
  intros x m Hm Hx. rewrite psi_exp_is_lcm.
  apply lcm_upto_divisible; assumption.
Qed.

(** ... and psi_exp x divides every common multiple of 1..x *)
Corollary psi_exp_least : forall x c,
  (forall m, 1 <= m -> m <= x -> divides m c) -> divides (psi_exp x) c.
Proof.
  intros x c H. rewrite psi_exp_is_lcm. apply lcm_upto_least. exact H.
Qed.

Example lcm_upto_10 : lcm_upto 10 = 2520.
Proof. vm_compute. reflexivity. Qed.

Example psi_exp_10_value : psi_exp 10 = 2520.
Proof. rewrite psi_exp_is_lcm. vm_compute. reflexivity. Qed.

(** Summary: psi_exp x is the least common multiple of 1, ..., x — by its
    value and by its two defining properties *)
Theorem psi_exp_lcm_summary :
  (forall x, psi_exp x = lcm_upto x) /\
  (forall x m, 1 <= m -> m <= x -> divides m (psi_exp x)) /\
  (forall x c, (forall m, 1 <= m -> m <= x -> divides m c) ->
     divides (psi_exp x) c).
Proof.
  split; [exact psi_exp_is_lcm|].
  split; [exact psi_exp_divisible | exact psi_exp_least].
Qed.
