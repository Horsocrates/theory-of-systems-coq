(** * EulerSumProduct.v — The Euler bridge: partial sum <= partial product

    E/R/R:
      Elements: rational numbers at a finite stage — the partial sum
                [zeta_partial k N] (terms 1, 1/2^k, ..., 1/(N+1)^k), the
                partial product [euler_partial k B] (primes up to B), the
                finite list [seq 1 B] and what is left of it after striking
                out multiples.
      Roles:    "sum"      — the additive reading of the zeta process;
                "product"  — the multiplicative reading (one factor per atom);
                "sieve"    — the bridge: multiplying the sum by (1 - 1/p^k)
                             strikes out the multiples of p;
                "modulus"  — the written-out stage N(eps) of the product.
      Rules:    one sieve step:  S(A) * (1 - 1/p^k) <= S(A without multiples
                of p), for a list A closed under taking cofactors;
                after all primes up to B only the number 1 is left;
                the product of the defects (1 - 1/p^k) is the inverse of the
                Euler product.

    P4 diagnostic (could it be otherwise?): the inequality "sum <= product"
    at a finite stage needs one fact about atoms — every n >= 2 has a prime
    divisor ([smallest_factor_prime]).  Uniqueness of factorization is not
    used here; it is what the opposite inequality in the limit would need.
    That opposite inequality and the equality of the two limits stay beyond
    this file.

    Second part: the Euler process for k >= 2 is Cauchy with the stage
    written out, [euler_modulus eps = 2 * denominator of eps]; no excluded
    middle.  ([euler_convergent_k2] in EulerExtension.v takes the same
    statement from the monotone-bounded principle, i.e. from [classic].)

    STATUS: 45 Qed, 0 Admitted, 0 axioms
    Author: Horsocrates | Date: December 2026
*)

From Stdlib Require Import QArith.
From Stdlib Require Import Qabs.
From Stdlib Require Import Lqa.
From Stdlib Require Import Lia.
From Stdlib Require Import ZArith.
From Stdlib Require Import PeanoNat.
From Stdlib Require Import List.
Import ListNotations.

From ToS Require Import CauchyReal.
From ToS Require Import SeriesConvergence.
From ToS Require Import stdlib.Primes.
From ToS Require Import numbertheory.PrimeCounting.
From ToS Require Import numbertheory.PrimesAsAlgorithm.
From ToS Require Import zeta.ZetaProcess.
From ToS Require Import zeta.EulerProduct.
From ToS Require Import zeta.EulerExtension.

Open Scope Q_scope.

(* ========================================================================= *)
(*  PART I: WEIGHTS 1/n^k AND FINITE SUMS OVER LISTS                         *)
(* ========================================================================= *)

(** The weight of n: 1/n^k *)
Definition weight (k n : nat) : Q := / nat_power n k.

(** The term of the zeta process is the weight of n + 1 *)
Lemma weight_zeta_term : forall k n : nat, weight k (S n) = zeta_term k n.
Proof. reflexivity. Qed.

Lemma weight_nonneg : forall k n : nat, 0 <= weight k n.
Proof.
  intros k n. unfold weight, nat_power.
  apply Qinv_le_0_compat. apply Qpow_nonneg.
  unfold Qle, inject_Z. simpl. lia.
Qed.

Lemma weight_1 : forall k : nat, weight k 1 == 1.
Proof.
  intro k. unfold weight, nat_power.
  change (inject_Z (Z.of_nat 1)) with 1.
  rewrite Qpow_1. reflexivity.
Qed.

(** The weight is multiplicative *)
Lemma weight_mult : forall k a b : nat,
  weight k (a * b) == weight k a * weight k b.
Proof.
  intros k a b. unfold weight, nat_power.
  assert (H : inject_Z (Z.of_nat (a * b)) ==
              inject_Z (Z.of_nat a) * inject_Z (Z.of_nat b)).
  { rewrite Nat2Z.inj_mul, inject_Z_mult. reflexivity. }
  rewrite (Qpow_wd _ _ k H). rewrite Qpow_mul_distr.
  apply Qinv_mult_distr.
Qed.

(** The defect 1 - 1/p^k is positive for p >= 2, k >= 1 *)
Lemma defect_factor_pos : forall p k : nat,
  (2 <= p)%nat -> (1 <= k)%nat -> 0 < 1 - weight k p.
Proof.
  intros p k Hp Hk. unfold weight.
  assert (Hx : 2 <= nat_power p k) by (apply nat_power_ge_2; assumption).
  assert (E : 1 - / nat_power p k == (nat_power p k - 1) * / nat_power p k).
  { field. lra. }
  rewrite E. apply Qmult_lt_0_compat; [lra|].
  apply Qinv_lt_0_compat. lra.
Qed.

(** The defect is the inverse of the Euler factor *)
Lemma euler_factor_defect : forall p k : nat,
  (2 <= p)%nat -> (1 <= k)%nat ->
  (1 - weight k p) * euler_factor p k == 1.
Proof.
  intros p k Hp Hk. unfold weight, euler_factor.
  assert (Hx : 2 <= nat_power p k) by (apply nat_power_ge_2; assumption).
  field. split; lra.
Qed.

(** Sum of the weights over a list of numbers *)
Fixpoint wsum (k : nat) (l : list nat) : Q :=
  match l with
  | [] => 0
  | n :: l' => weight k n + wsum k l'
  end.

Lemma wsum_nonneg : forall (k : nat) (l : list nat), 0 <= wsum k l.
Proof.
  intros k l. induction l as [|a l IH]; cbn [wsum].
  - lra.
  - assert (H := weight_nonneg k a). lra.
Qed.

Lemma wsum_app : forall (k : nat) (l1 l2 : list nat),
  wsum k (l1 ++ l2) == wsum k l1 + wsum k l2.
Proof.
  intros k l1 l2. induction l1 as [|a l1 IH]; cbn [wsum app].
  - lra.
  - lra.
Qed.

(** A sum splits along any boolean test *)
Lemma wsum_filter_split : forall (k : nat) (b : nat -> bool) (l : list nat),
  wsum k l == wsum k (filter b l) + wsum k (filter (fun n => negb (b n)) l).
Proof.
  intros k b l. induction l as [|a l IH]; cbn [wsum filter].
  - lra.
  - destruct (b a); cbn [negb wsum]; lra.
Qed.

(** A list without repetitions inside another list has a smaller sum *)
Lemma wsum_incl_le : forall (k : nat) (l1 l2 : list nat),
  NoDup l1 -> incl l1 l2 -> wsum k l1 <= wsum k l2.
Proof.
  intros k l1. induction l1 as [|a l1 IH]; intros l2 Hnd Hincl.
  - cbn [wsum]. apply wsum_nonneg.
  - assert (Ha : In a l2) by (apply Hincl; left; reflexivity).
    apply in_split in Ha. destruct Ha as [la [lb ->]].
    apply NoDup_cons_iff in Hnd. destruct Hnd as [Hna Hnd].
    assert (Hincl' : incl l1 (la ++ lb)).
    { intros x Hx.
      assert (Hx2 : In x (la ++ a :: lb)) by (apply Hincl; right; exact Hx).
      apply in_app_or in Hx2. apply in_or_app.
      destruct Hx2 as [Hx2 | [Hx2 | Hx2]].
      - left. exact Hx2.
      - subst x. contradiction.
      - right. exact Hx2. }
    assert (H := IH (la ++ lb) Hnd Hincl').
    assert (E1 := wsum_app k la (a :: lb)).
    assert (E2 := wsum_app k la lb).
    cbn [wsum] in *. lra.
Qed.

(** A sum over multiples of p: take the weight of p out *)
Lemma wsum_scale_div : forall (k p : nat) (l : list nat),
  (1 <= p)%nat ->
  (forall n, In n l -> divides p n) ->
  wsum k l == weight k p * wsum k (map (fun n => (n / p)%nat) l).
Proof.
  intros k p l Hp. induction l as [|a l IH]; intro Hall; cbn [wsum map].
  - lra.
  - destruct (Hall a (or_introl eq_refl)) as [m Hm].
    assert (Hq : (a / p)%nat = m).
    { rewrite Hm. rewrite Nat.mul_comm. apply Nat.div_mul. lia. }
    rewrite Hq.
    assert (Hw : weight k a == weight k p * weight k m).
    { rewrite Hm. apply weight_mult. }
    assert (Hl : wsum k l == weight k p * wsum k (map (fun n => (n / p)%nat) l)).
    { apply IH. intros n Hn. apply Hall. right. exact Hn. }
    rewrite Hw, Hl. ring.
Qed.

(** Division by p is injective on multiples of p *)
Lemma NoDup_map_div : forall (p : nat) (l : list nat),
  (1 <= p)%nat -> NoDup l ->
  (forall n, In n l -> divides p n) ->
  NoDup (map (fun n => (n / p)%nat) l).
Proof.
  intros p l Hp. induction l as [|a l IH]; intros Hnd Hall; cbn [map].
  - constructor.
  - apply NoDup_cons_iff in Hnd. destruct Hnd as [Hna Hnd].
    constructor.
    + intro Hin. apply in_map_iff in Hin. destruct Hin as [x [Hx Hxl]].
      destruct (Hall a (or_introl eq_refl)) as [ma Hma].
      destruct (Hall x (or_intror Hxl)) as [mx Hmx].
      assert (H1 : (a / p)%nat = ma).
      { rewrite Hma. rewrite Nat.mul_comm. apply Nat.div_mul. lia. }
      assert (H2 : (x / p)%nat = mx).
      { rewrite Hmx. rewrite Nat.mul_comm. apply Nat.div_mul. lia. }
      apply Hna. assert (Hax : a = x) by congruence. rewrite Hax. exact Hxl.
    + apply IH; [exact Hnd|]. intros n Hn. apply Hall. right. exact Hn.
Qed.

(* ========================================================================= *)
(*  PART II: ONE STEP OF THE SIEVE                                           *)
(* ========================================================================= *)

(** A list closed under taking cofactors: with n = d * m it contains m *)
Definition div_closed (A : list nat) : Prop :=
  forall n d m : nat, In n A -> n = (d * m)%nat -> In m A.

(** Strike out the multiples of p *)
Definition strike (p : nat) (A : list nat) : list nat :=
  filter (fun n => negb (divides_bool p n)) A.

Lemma strike_In : forall (p n : nat) (A : list nat),
  In n (strike p A) <-> In n A /\ divides_bool p n = false.
Proof.
  intros p n A. unfold strike. rewrite filter_In.
  split; intros [H1 H2]; (split; [exact H1|]).
  - destruct (divides_bool p n); [discriminate | reflexivity].
  - rewrite H2. reflexivity.
Qed.

Lemma strike_NoDup : forall (p : nat) (A : list nat),
  NoDup A -> NoDup (strike p A).
Proof. intros p A H. unfold strike. apply NoDup_filter. exact H. Qed.

Lemma strike_div_closed : forall (p : nat) (A : list nat),
  (1 <= p)%nat -> div_closed A -> div_closed (strike p A).
Proof.
  intros p A Hp Hc n d m Hn Hnm.
  apply strike_In in Hn. destruct Hn as [HnA Hnp].
  apply strike_In. split.
  - exact (Hc n d m HnA Hnm).
  - destruct (divides_bool p m) eqn:Hpm; [|reflexivity].
    exfalso.
    apply (proj1 (divides_bool_correct p m ltac:(lia))) in Hpm.
    destruct Hpm as [j Hj].
    assert (Hdiv : divides p n).
    { exists (d * j)%nat. rewrite Hnm, Hj. apply Nat.mul_shuffle3. }
    apply (proj2 (divides_bool_correct p n ltac:(lia))) in Hdiv.
    congruence.
Qed.

(** ONE SIEVE STEP: multiplying the sum by the defect of p leaves at most
    the sum over the numbers not divisible by p *)
Theorem sieve_step_ineq : forall (k p : nat) (A : list nat),
  (2 <= p)%nat -> (1 <= k)%nat -> NoDup A -> div_closed A ->
  wsum k A * (1 - weight k p) <= wsum k (strike p A).
Proof.
  intros k p A Hp Hk Hnd Hc.
  set (M := filter (divides_bool p) A).
  assert (Hsplit : wsum k A == wsum k M + wsum k (strike p A)).
  { unfold M, strike. apply wsum_filter_split. }
  assert (HM : forall n, In n M -> divides p n).
  { intros n Hn. unfold M in Hn. apply filter_In in Hn. destruct Hn as [_ Hn].
    apply (proj1 (divides_bool_correct p n ltac:(lia))). exact Hn. }
  assert (HMnd : NoDup M) by (unfold M; apply NoDup_filter; exact Hnd).
  assert (Hscale := wsum_scale_div k p M ltac:(lia) HM).
  assert (Hquot : wsum k (map (fun n => (n / p)%nat) M) <= wsum k A).
  { apply wsum_incl_le.
    - apply NoDup_map_div; [lia | exact HMnd | exact HM].
    - intros y Hy. apply in_map_iff in Hy. destruct Hy as [n [Hny HnM]].
      destruct (HM n HnM) as [m Hm].
      assert (Hq : (n / p)%nat = m).
      { rewrite Hm. rewrite Nat.mul_comm. apply Nat.div_mul. lia. }
      rewrite <- Hny, Hq.
      unfold M in HnM. apply filter_In in HnM. destruct HnM as [HnA _].
      exact (Hc n p m HnA Hm). }
  assert (Hw := weight_nonneg k p).
  assert (Hprod : weight k p * wsum k (map (fun n => (n / p)%nat) M) <=
                  weight k p * wsum k A).
  { rewrite (Qmult_comm (weight k p) (wsum k (map (fun n => (n / p)%nat) M))).
    rewrite (Qmult_comm (weight k p) (wsum k A)).
    apply Qmult_le_compat_r; assumption. }
  setoid_replace (wsum k A * (1 - weight k p))
    with (wsum k A - weight k p * wsum k A) by ring.
  lra.
Qed.

(* ========================================================================= *)
(*  PART III: THE WHOLE SIEVE                                                *)
(* ========================================================================= *)

(** Strike out the multiples of every member of ps *)
Fixpoint strike_all (ps A : list nat) : list nat :=
  match ps with
  | [] => A
  | p :: ps' => strike_all ps' (strike p A)
  end.

(** The product of the defects *)
Fixpoint defect (k : nat) (ps : list nat) : Q :=
  match ps with
  | [] => 1
  | p :: ps' => (1 - weight k p) * defect k ps'
  end.

Lemma defect_nonneg : forall (k : nat) (ps : list nat),
  (1 <= k)%nat -> (forall p, In p ps -> (2 <= p)%nat) -> 0 <= defect k ps.
Proof.
  intros k ps Hk. induction ps as [|p ps IH]; intro Hall; cbn [defect].
  - lra.
  - apply Qmult_le_0_compat.
    + apply Qlt_le_weak. apply defect_factor_pos; [|exact Hk].
      apply Hall. left. reflexivity.
    + apply IH. intros q Hq. apply Hall. right. exact Hq.
Qed.

Lemma strike_all_In : forall (ps A : list nat) (n : nat),
  In n (strike_all ps A) ->
  In n A /\ forall p, In p ps -> divides_bool p n = false.
Proof.
  induction ps as [|p ps IH]; intros A n Hn; cbn [strike_all] in Hn.
  - split; [exact Hn|]. intros q [].
  - apply IH in Hn. destruct Hn as [Hn Hrest].
    apply strike_In in Hn. destruct Hn as [HnA Hnp].
    split; [exact HnA|].
    intros q [Hq | Hq]; [subst q; exact Hnp | apply Hrest; exact Hq].
Qed.

Lemma strike_all_NoDup : forall (ps A : list nat),
  NoDup A -> NoDup (strike_all ps A).
Proof.
  induction ps as [|p ps IH]; intros A H; cbn [strike_all].
  - exact H.
  - apply IH. apply strike_NoDup. exact H.
Qed.

(** THE SIEVE INEQUALITY: the sum times the product of the defects is at
    most the sum over what the sieve leaves *)
Theorem sieve_ineq : forall (k : nat) (ps A : list nat),
  (1 <= k)%nat -> (forall p, In p ps -> (2 <= p)%nat) ->
  NoDup A -> div_closed A ->
  wsum k A * defect k ps <= wsum k (strike_all ps A).
Proof.
  intros k ps. induction ps as [|p ps IH]; intros A Hk Hall Hnd Hc;
    cbn [defect strike_all].
  - lra.
  - assert (Hp : (2 <= p)%nat) by (apply Hall; left; reflexivity).
    assert (Hall' : forall q, In q ps -> (2 <= q)%nat)
      by (intros q Hq; apply Hall; right; exact Hq).
    assert (Hstep := sieve_step_ineq k p A Hp Hk Hnd Hc).
    assert (HD := defect_nonneg k ps Hk Hall').
    assert (Hrest := IH (strike p A) Hk Hall'
                        (strike_NoDup p A Hnd)
                        (strike_div_closed p A ltac:(lia) Hc)).
    apply Qle_trans with (wsum k (strike p A) * defect k ps); [|exact Hrest].
    setoid_replace (wsum k A * ((1 - weight k p) * defect k ps))
      with (wsum k A * (1 - weight k p) * defect k ps) by ring.
    apply Qmult_le_compat_r; assumption.
Qed.

(** The numbers 1..B are closed under taking cofactors *)
Lemma seq_div_closed : forall B : nat, div_closed (seq 1 B).
Proof.
  intros B n d m Hn Hnm. apply in_seq in Hn. apply in_seq.
  destruct m as [|m']; [rewrite Nat.mul_0_r in Hnm; lia|].
  destruct d as [|d']; [simpl in Hnm; lia|].
  split; [lia|]. nia.
Qed.

(** After striking out the multiples of all primes up to B, only 1 is left *)
Lemma sieve_leaves_one : forall (B n : nat),
  In n (strike_all (sieve B) (seq 1 B)) -> n = 1%nat.
Proof.
  intros B n Hn. apply strike_all_In in Hn. destruct Hn as [HnA Hnp].
  apply in_seq in HnA.
  destruct (Nat.eq_dec n 1) as [E | NE]; [exact E|].
  exfalso.
  assert (Hn2 : (2 <= n)%nat) by lia.
  set (q := smallest_factor n).
  assert (Hq := smallest_factor_prime n Hn2).
  assert (Hqd := smallest_factor_divides n Hn2).
  assert (Hqle := smallest_factor_le n Hn2).
  assert (Hq2 := smallest_factor_ge_2 n Hn2).
  fold q in Hq, Hqd, Hqle, Hq2.
  assert (Hin : In q (sieve B)).
  { apply in_sieve_iff. split; [lia|]. apply is_prime_is_prime_bool. exact Hq. }
  assert (Hfalse := Hnp q Hin).
  apply (proj2 (divides_bool_correct q n ltac:(lia))) in Hqd.
  congruence.
Qed.

(** The sum 1 + 1/2^k + ... + 1/B^k times the defects of the primes up to B
    is at most 1 *)
Theorem sum_times_defect_le_1 : forall k B : nat,
  (1 <= k)%nat -> wsum k (seq 1 B) * defect k (sieve B) <= 1.
Proof.
  intros k B Hk.
  assert (Hall : forall p, In p (sieve B) -> (2 <= p)%nat)
    by (intros p Hp; apply sieve_all_ge_2 with B; exact Hp).
  assert (H := sieve_ineq k (sieve B) (seq 1 B) Hk Hall
                 (seq_NoDup B 1) (seq_div_closed B)).
  assert (Hone : wsum k (strike_all (sieve B) (seq 1 B)) <= wsum k [1%nat]).
  { apply wsum_incl_le.
    - apply strike_all_NoDup. apply seq_NoDup.
    - intros n Hn. apply sieve_leaves_one in Hn. subst n. left. reflexivity. }
  cbn [wsum] in Hone. assert (H1 := weight_1 k). lra.
Qed.

(* ========================================================================= *)
(*  PART IV: THE DEFECTS AND THE EULER PRODUCT                               *)
(* ========================================================================= *)

Lemma fold_left_Qmult_acc : forall (l : list Q) (acc : Q),
  fold_left Qmult l acc == acc * fold_left Qmult l 1.
Proof.
  induction l as [|a l IH]; intro acc; cbn [fold_left].
  - ring.
  - rewrite (IH (acc * a)), (IH (1 * a)). ring.
Qed.

Lemma Qprod_cons : forall (x : Q) (l : list Q), Qprod (x :: l) == x * Qprod l.
Proof.
  intros x l. unfold Qprod. cbn [fold_left].
  rewrite fold_left_Qmult_acc. ring.
Qed.

(** The product of the defects times the Euler product is 1 *)
Lemma defect_euler : forall (k : nat) (ps : list nat),
  (1 <= k)%nat -> (forall p, In p ps -> (2 <= p)%nat) ->
  defect k ps * Qprod (map (fun p => euler_factor p k) ps) == 1.
Proof.
  intros k ps Hk. induction ps as [|p ps IH]; intro Hall; cbn [defect map].
  - unfold Qprod. cbn [fold_left]. ring.
  - rewrite Qprod_cons.
    assert (H1 : (1 - weight k p) * euler_factor p k == 1).
    { apply euler_factor_defect; [|exact Hk]. apply Hall. left. reflexivity. }
    assert (H2 : defect k ps * Qprod (map (fun p0 => euler_factor p0 k) ps) == 1).
    { apply IH. intros q Hq. apply Hall. right. exact Hq. }
    setoid_replace ((1 - weight k p) * defect k ps *
                    (euler_factor p k * Qprod (map (fun p0 => euler_factor p0 k) ps)))
      with (((1 - weight k p) * euler_factor p k) *
            (defect k ps * Qprod (map (fun p0 => euler_factor p0 k) ps))) by ring.
    rewrite H1, H2. ring.
Qed.

(** The sum over 1..B is at most the Euler product over the primes up to B *)
Theorem wsum_le_euler_partial : forall k B : nat,
  (1 <= k)%nat -> wsum k (seq 1 B) <= euler_partial k B.
Proof.
  intros k B Hk.
  assert (Hall : forall p, In p (sieve B) -> (2 <= p)%nat)
    by (intros p Hp; apply sieve_all_ge_2 with B; exact Hp).
  assert (H1 := sum_times_defect_le_1 k B Hk).
  assert (H2 := defect_euler k (sieve B) Hk Hall).
  assert (HP := euler_partial_pos k B Hk).
  unfold euler_partial in *.
  set (S := wsum k (seq 1 B)) in *.
  set (D := defect k (sieve B)) in *.
  set (P := Qprod (map (fun p => euler_factor p k) (sieve B))) in *.
  assert (H3 : S * D * P <= 1 * P).
  { apply Qmult_le_compat_r; [exact H1 | lra]. }
  setoid_replace (S * D * P) with (S * (D * P)) in H3 by ring.
  rewrite H2 in H3. lra.
Qed.

(** The partial sum of the zeta process is a sum of weights over 1..N+1 *)
Lemma zeta_partial_wsum : forall k N : nat,
  zeta_partial k N == wsum k (seq 1 (S N)).
Proof.
  intros k N. unfold zeta_partial. induction N as [|N IH].
  - cbn [partial_sum seq wsum]. unfold zeta_term, weight. ring.
  - cbn [partial_sum]. rewrite seq_S. rewrite wsum_app. cbn [wsum].
    change (weight k (1 + S N)%nat) with (zeta_term k (S N)).
    rewrite IH. ring.
Qed.

(** *** THE EULER BRIDGE, ONE DIRECTION ***
    Every partial sum of the zeta process is at most the partial Euler
    product over the primes up to N + 1. *)
Theorem zeta_partial_le_euler_partial : forall k N : nat,
  (1 <= k)%nat -> zeta_partial k N <= euler_partial k (S N).
Proof.
  intros k N Hk. rewrite zeta_partial_wsum.
  apply wsum_le_euler_partial. exact Hk.
Qed.

(** The bridge at k = 1: the harmonic sum is below the Euler product *)
Corollary harmonic_le_euler_partial : forall N : nat,
  zeta_partial 1 N <= euler_partial 1 (S N).
Proof. intro N. apply zeta_partial_le_euler_partial. lia. Qed.

(** For k >= 2 the bound 2 of the sums follows from the bound of the product *)
Corollary zeta_partial_lt_2_via_euler : forall k N : nat,
  (2 <= k)%nat -> zeta_partial k N < 2.
Proof.
  intros k N Hk.
  assert (H1 := zeta_partial_le_euler_partial k N ltac:(lia)).
  assert (H2 := euler_partial_lt_2 k (S N) Hk). lra.
Qed.

(** Computed instance: 1 + 1/4 + 1/9 = 49/36 and (4/3)(9/8) = 3/2 *)
Example euler_bridge_instance :
  zeta_partial 2 2 == 49 # 36 /\ euler_partial 2 3 == 3 # 2 /\
  zeta_partial 2 2 <= euler_partial 2 3.
Proof.
  split; [vm_compute; reflexivity|].
  split; [vm_compute; reflexivity|].
  apply zeta_partial_le_euler_partial. lia.
Qed.

(* ========================================================================= *)
(*  PART V: THE EULER PROCESS IS CAUCHY, THE STAGE WRITTEN OUT (k >= 2)      *)
(* ========================================================================= *)

Lemma full_factor_pos : forall b : nat, 0 < full_factor_product b.
Proof.
  induction b as [|b IH].
  - simpl. lra.
  - destruct b as [|b'].
    + simpl. lra.
    + cbn [full_factor_product]. apply Qmult_lt_0_compat; [exact IH|].
      apply euler_factor_pos; lia.
Qed.

Lemma full_factor_step : forall b : nat,
  (1 <= b)%nat ->
  full_factor_product (S b) = full_factor_product b * euler_factor (S b) 2.
Proof. intros b Hb. destruct b as [|b']; [lia | reflexivity]. Qed.

(** Algebra of one step of the comparison *)
Lemma cross_step : forall E Eb Fm Fb e f : Q,
  0 <= E -> 0 <= Fb -> 0 <= e -> e <= f ->
  Eb * Fm <= E * Fb ->
  Eb * e * Fm <= E * (Fb * f).
Proof.
  intros E Eb Fm Fb e f HE HFb He Hef H.
  assert (H5 : Eb * Fm * e <= E * Fb * e) by (apply Qmult_le_compat_r; assumption).
  assert (H6 : 0 <= E * Fb * (f - e)).
  { apply Qmult_le_0_compat; [apply Qmult_le_0_compat; assumption | lra]. }
  setoid_replace (Eb * e * Fm) with (Eb * Fm * e) by ring.
  setoid_replace (E * (Fb * f)) with (E * Fb * e + E * Fb * (f - e)) by ring.
  lra.
Qed.

(** The Euler product grows from stage m to stage m + d no faster than the
    product over all integers (cross-multiplied) *)
Lemma euler_ratio_le_full : forall k m d : nat,
  (2 <= k)%nat -> (1 <= m)%nat ->
  euler_partial k (m + d) * full_factor_product m <=
  euler_partial k m * full_factor_product (m + d).
Proof.
  intros k m d Hk Hm. induction d as [|d IH].
  - rewrite Nat.add_0_r. apply Qle_refl.
  - rewrite Nat.add_succ_r.
    rewrite full_factor_step by lia.
    rewrite euler_partial_step by lia.
    assert (HE : 0 <= euler_partial k m).
    { apply Qlt_le_weak. apply euler_partial_pos. lia. }
    assert (HF : 0 <= full_factor_product (m + d)).
    { apply Qlt_le_weak. apply full_factor_pos. }
    destruct (is_prime_bool (S (m + d))) eqn:Hprime.
    + apply cross_step; [exact HE | exact HF | | | exact IH].
      * apply Qlt_le_weak. apply euler_factor_pos; lia.
      * apply euler_factor_k_monotone; lia.
    + apply cross_step; [exact HE | exact HF | lra | | exact IH].
      apply euler_factor_ge_1; lia.
Qed.

Lemma euler_partial_nondecreasing : forall k m d : nat,
  (1 <= k)%nat -> (1 <= m)%nat ->
  euler_partial k m <= euler_partial k (m + d).
Proof.
  intros k m d Hk Hm. induction d as [|d IH].
  - rewrite Nat.add_0_r. apply Qle_refl.
  - rewrite Nat.add_succ_r.
    apply Qle_trans with (euler_partial k (m + d)); [exact IH|].
    apply euler_partial_mono; lia.
Qed.

(** Algebra of the stage error *)
Lemma stage_gap_algebra : forall E E' F F' M : Q,
  0 < E -> E < 2 -> 0 < F -> F < 2 -> F' < 2 -> 0 < M ->
  E' * F <= E * F' -> F * (M + 1) == 2 * M ->
  (E' - E) * M < 2.
Proof.
  intros E E' F F' M HE0 HE2 HF0 HF2 HF'2 HM HR Hcross.
  assert (Ha : E * F' < E * 2).
  { apply (proj2 (Qmult_lt_l F' 2 E HE0)). exact HF'2. }
  assert (Hb : E * (2 - F) <= 2 * (2 - F)).
  { apply Qmult_le_compat_r; lra. }
  assert (H1 : (E' - E) * F < 4 - 2 * F).
  { setoid_replace ((E' - E) * F) with (E' * F - E * F) by ring.
    setoid_replace (E * (2 - F)) with (E * 2 - E * F) in Hb by ring.
    lra. }
  assert (H2 : (E' - E) * F * (M + 1) < (4 - 2 * F) * (M + 1)).
  { apply Qmult_lt_compat_r; [lra | exact H1]. }
  setoid_replace ((E' - E) * F * (M + 1)) with ((E' - E) * (F * (M + 1))) in H2 by ring.
  setoid_replace ((4 - 2 * F) * (M + 1)) with (4 * (M + 1) - 2 * (F * (M + 1))) in H2 by ring.
  rewrite Hcross in H2.
  setoid_replace ((E' - E) * (2 * M)) with (2 * ((E' - E) * M)) in H2 by ring.
  lra.
Qed.

(** THE ERROR OF STAGE m: every later stage is closer than 2/m *)
Theorem euler_stage_error : forall k m d : nat,
  (2 <= k)%nat -> (1 <= m)%nat ->
  (euler_partial k (m + d) - euler_partial k m) * inject_Z (Z.of_nat m) < 2.
Proof.
  intros k m d Hk Hm.
  apply stage_gap_algebra with (F := full_factor_product m)
                               (F' := full_factor_product (m + d)).
  - apply euler_partial_pos. lia.
  - apply euler_partial_lt_2. exact Hk.
  - apply full_factor_pos.
  - apply full_factor_lt_2. exact Hm.
  - apply full_factor_lt_2. lia.
  - unfold Qlt, inject_Z. simpl. lia.
  - apply euler_ratio_le_full; assumption.
  - apply full_factor_formula_cross. exact Hm.
Qed.

(** The stage for accuracy eps: twice the denominator of eps *)
Definition euler_modulus (eps : Q) : nat := (2 * Pos.to_nat (Qden eps))%nat.

Lemma euler_modulus_spec : forall (eps : Q) (m : nat),
  0 < eps -> (euler_modulus eps <= m)%nat ->
  2 <= eps * inject_Z (Z.of_nat m).
Proof.
  intros [p q] m Hp Hm. unfold euler_modulus in Hm. cbn [Qden] in Hm.
  assert (Hp' : (0 < p)%Z).
  { unfold Qlt in Hp. cbn [Qnum Qden] in Hp. lia. }
  assert (Hm' : (2 * Z.pos q <= Z.of_nat m)%Z).
  { apply Nat2Z.inj_le in Hm. rewrite Nat2Z.inj_mul, positive_nat_Z in Hm.
    exact Hm. }
  unfold Qle, Qmult, inject_Z. cbn [Qnum Qden].
  rewrite Pos.mul_1_r, Z.mul_1_r.
  assert (H : (1 * Z.of_nat m <= p * Z.of_nat m)%Z).
  { apply Z.mul_le_mono_nonneg_r; lia. }
  lia.
Qed.

(** The gap between two stages beyond the modulus is below eps *)
Lemma euler_gap_lt : forall (k : nat) (eps : Q) (a d : nat),
  (2 <= k)%nat -> 0 < eps -> (1 <= a)%nat -> (euler_modulus eps <= a)%nat ->
  Qabs (euler_partial k (a + d) - euler_partial k a) < eps.
Proof.
  intros k eps a d Hk Heps Ha Hmod.
  assert (Hge := euler_partial_nondecreasing k a d ltac:(lia) Ha).
  rewrite Qabs_pos by lra.
  assert (H1 := euler_stage_error k a d Hk Ha).
  assert (H2 := euler_modulus_spec eps a Heps Hmod).
  assert (HM : 0 < inject_Z (Z.of_nat a)).
  { unfold Qlt, inject_Z. simpl. lia. }
  apply (proj1 (Qmult_lt_r _ _ (inject_Z (Z.of_nat a)) HM)).
  apply Qlt_le_trans with 2; [exact H1 | exact H2].
Qed.

(** The Cauchy property of the Euler process with the stage written out *)
Theorem euler_process_cauchy_explicit : forall k : nat,
  (2 <= k)%nat ->
  forall eps : Q, 0 < eps ->
    forall m n : nat,
      (euler_modulus eps <= m)%nat -> (euler_modulus eps <= n)%nat ->
      Qabs (euler_process_at k m - euler_process_at k n) < eps.
Proof.
  intros k Hk eps Heps m n Hm Hn. unfold euler_process_at.
  destruct (Nat.le_ge_cases m n) as [Hle | Hle].
  - assert (E : (n + 2 = (m + 2) + (n - m))%nat) by lia.
    rewrite E. rewrite Qabs_Qminus.
    apply euler_gap_lt; [exact Hk | exact Heps | lia | lia].
  - assert (E : (m + 2 = (n + 2) + (m - n))%nat) by lia.
    rewrite E.
    apply euler_gap_lt; [exact Hk | exact Heps | lia | lia].
Qed.

(** The Euler process is Cauchy for k >= 2 — no excluded middle *)
Theorem euler_convergent_k2_explicit : forall k : nat,
  (2 <= k)%nat -> is_cauchy (euler_process_at k).
Proof.
  intros k Hk eps Heps. exists (euler_modulus eps). intros m n Hm Hn.
  exact (euler_process_cauchy_explicit k Hk eps Heps m n Hm Hn).
Qed.

(** Example of the modulus: accuracy 1/1000 is reached from stage 2000 *)
Example euler_modulus_example : euler_modulus (1 # 1000) = 2000%nat.
Proof. reflexivity. Qed.

(* ========================================================================= *)
(*  PART VI: SUMMARY                                                         *)
(* ========================================================================= *)

(** The Euler bridge at finite stages: sum <= product for every k >= 1; for
    k >= 2 both processes stay below 2 and the product process is Cauchy
    with the stage written out. *)
Theorem euler_bridge_summary :
  (forall k N : nat, (1 <= k)%nat ->
     zeta_partial k N <= euler_partial k (S N)) /\
  (forall k N : nat, (2 <= k)%nat ->
     zeta_partial k N <= euler_partial k (S N) /\ euler_partial k (S N) < 2) /\
  (forall k : nat, (2 <= k)%nat ->
     forall eps : Q, 0 < eps ->
       forall m n : nat,
         (euler_modulus eps <= m)%nat -> (euler_modulus eps <= n)%nat ->
         Qabs (euler_process_at k m - euler_process_at k n) < eps).
Proof.
  split; [|split].
  - apply zeta_partial_le_euler_partial.
  - intros k N Hk. split.
    + apply zeta_partial_le_euler_partial. lia.
    + apply euler_partial_lt_2. exact Hk.
  - apply euler_process_cauchy_explicit.
Qed.
