(** * LogarithmProcess.v — the measure of information on all numbers: a process, and the only one

    WHAT IS PROVED
      ShannonUniqueness.v asks of a measure f on "n equally possible outcomes" that f(mn) = f(m)+f(n)
      and f(2) = 1, and, to reach the numbers that are not powers of two, that f grows with n.
        (1) With rational values there is no such f at all                [no_rational_measure]
            f(3) would be a/b with 2^a = 3^b.  So the statements of that file that take the growth as a
            premise (mono_traps_three, mono_narrows_three) speak of no rational measure; they are read
            here of the process below.
        (2) Without growth the two rules leave f(3) free: two measures with different values at 3 are
            given                                                         [additivity_leaves_three_free]
        (3) The measure exists as a process: at the stage k
                  lg n k = (the number of binary digits of n^(2^k), less one) / 2^k,
            it moves by at most 1/2^k after the stage k                   [lg_settles]
            it is exact on the powers of two                              [lg_power_of_two]
            in the limit it is additive, and it grows: for m < n a positive gap opens at a computed
            stage                                                         [lg_additive, lg_gap]
        (4) IT IS THE ONLY ONE on all numbers: any process with the three rules in the limit has the
            same limit as lg                                              [measure_is_unique]
        (5) Its comparison with any rational a/b is a comparison of two whole numbers, 2^a and n^b
                                                                          [lg_compared_with_a_fraction]

    E/R/R
      Rules    the product of numbers of outcomes goes to the sum of measures; two outcomes have measure 1
      Roles    "measure of information": filled on 2^k by the number k, elsewhere by a process
      Elements the whole numbers 2^a, n^b and the rational values of the stages
      P4       log of 3 is a role-limit: the rule gives every stage and no rational number fills it

    STATUS: 25 Qed, 0 Admitted, 0 axioms
    Author: Horsocrates (audit of the tome, Part XVII) | Date: December 2026 *)

From Stdlib Require Import PeanoNat ZArith QArith Qabs Qround Lqa Lia List Bool Setoid Morphisms.
From ToS Require Import information.ShannonUniqueness.
From ToS Require stdlib.DyadicBits.
From ToS Require numbertheory.PrimeFactorization.
From ToS Require numbertheory.ChebyshevPsiBounds.
Open Scope Q_scope.

Definition qn (n : nat) : Q := inject_Z (Z.of_nat n).

Lemma qn_le : forall a b, (a <= b)%nat -> qn a <= qn b.
Proof. intros a b H. unfold qn. rewrite <- Zle_Qle. lia. Qed.
Lemma qn_lt : forall a b, (a < b)%nat -> qn a < qn b.
Proof. intros a b H. unfold qn. rewrite <- Zlt_Qlt. lia. Qed.
Lemma qn_plus : forall a b, qn (a + b) == qn a + qn b.
Proof. intros a b. unfold qn. rewrite Nat2Z.inj_add, inject_Z_plus. reflexivity. Qed.
Lemma qn_mult : forall a b, qn (a * b) == qn a * qn b.
Proof. intros a b. unfold qn. rewrite Nat2Z.inj_mul, inject_Z_mult. reflexivity. Qed.

(* ===================================================================== *)
(*  No rational measure                                                    *)
(* ===================================================================== *)

(** THREE RULES HAVE NO RATIONAL SOLUTION. *)
Theorem no_rational_measure : ~ exists f : nat -> Q, additive f /\ normalized f /\ monotone f.
Proof.
  intros [f [Ha [Hn Hm]]].
  destruct (mono_traps_three f Ha Hn Hm) as [H3 _].
  (* f 3 = p / q with p, q positive *)
  destruct (f 3%nat) as [p q] eqn:E.
  assert (Hp : (0 < p)%Z) by (unfold Qlt in H3; simpl in H3; lia).
  set (a := Z.to_nat p). set (b := Pos.to_nat q).
  assert (Hb : (1 <= b)%nat) by (unfold b; lia).
  assert (E1 : f (3 ^ b)%nat == qn a).
  { rewrite (f_pow_self f Ha 3 b) by lia. rewrite E. unfold qn, a, b.
    rewrite positive_nat_Z, Z2Nat.id by lia. rewrite (Qmake_Qdiv p q). field.
    intro K. unfold Qeq in K. simpl in K. discriminate. }
  assert (E2 : f (2 ^ a)%nat == qn a) by (apply (f_two_pow f Ha Hn)).
  destruct (Nat.lt_trichotomy (3 ^ b) (2 ^ a)) as [L | [L | L]].
  - pose proof (Hm _ _ L). lra.
  - apply DyadicBits.log2_3_irrational. exists a, b. split; [ exact Hb | symmetry; exact L ].
  - pose proof (Hm _ _ L). lra.
Qed.

(** WITHOUT GROWTH the value at 3 is free: the number of twos in n, and the number of twos together
    with the number of threes, obey both rules. *)
Theorem additivity_leaves_three_free : exists f g : nat -> Q,
  additive f /\ normalized f /\ additive g /\ normalized g /\ f 3%nat == 0 /\ g 3%nat == 1.
Proof.
  exists (fun n => qn (ChebyshevPsiBounds.vp 2 n)),
         (fun n => qn (ChebyshevPsiBounds.vp 2 n + ChebyshevPsiBounds.vp 3 n)).
  split; [ | split; [ reflexivity | split; [ | split; [ reflexivity | split; reflexivity ] ] ] ].
  - intros m n Hm Hn. rewrite (ChebyshevPsiBounds.vp_mul 2 m n PrimeFactorization.is_prime_2) by lia. apply qn_plus.
  - intros m n Hm Hn. rewrite (ChebyshevPsiBounds.vp_mul 2 m n PrimeFactorization.is_prime_2) by lia.
    rewrite (ChebyshevPsiBounds.vp_mul 3 m n PrimeFactorization.is_prime_3) by lia. rewrite <- !qn_plus. unfold qn.
    apply inject_Z_injective. lia.
Qed.

(* ===================================================================== *)
(*  The process                                                            *)
(* ===================================================================== *)

Definition width (k : nat) : nat := (2 ^ k)%nat.

Lemma width_pos : forall k, (0 < width k)%nat.
Proof. intro k. unfold width. apply nat_pow_pos. lia. Qed.

(** THE STAGE k of the measure of n. *)
Definition lg (n k : nat) : Q := qn (Nat.log2 (n ^ width k)) / qn (width k).

Lemma qn_width_pos : forall k, 0 < qn (width k).
Proof. intro k. change 0 with (qn 0). apply qn_lt, width_pos. Qed.

(** Two numbers of digits are compared as whole numbers. *)
Lemma digits_between : forall n, (0 < n)%nat -> (2 ^ Nat.log2 n <= n < 2 ^ S (Nat.log2 n))%nat.
Proof. intros n H. apply Nat.log2_spec. exact H. Qed.

(** THE KEY: the b-fold measure of n stands between log2(n^b) and log2(n^b) + 1, at every stage and for
    every b; here b is any positive number, not a power of two only. *)
Lemma digits_of_power : forall n b c, (0 < n)%nat -> (0 < c)%nat ->
  (c * Nat.log2 (n ^ b) <= Nat.log2 (n ^ (b * c)) < c * S (Nat.log2 (n ^ b)))%nat.
Proof.
  intros n b c Hn Hc. rewrite Nat.pow_mul_r.
  assert (Hb : (0 < n ^ b)%nat) by (apply nat_pow_pos; exact Hn).
  destruct (digits_between (n ^ b) Hb) as [L U]. split.
  - apply Nat.log2_le_pow2; [ apply nat_pow_pos; exact Hb | ].
    rewrite (Nat.mul_comm c), Nat.pow_mul_r. apply Nat.pow_le_mono_l. exact L.
  - apply Nat.log2_lt_pow2; [ apply nat_pow_pos; exact Hb | ].
    rewrite (Nat.mul_comm c), Nat.pow_mul_r. apply Nat.pow_lt_mono_l; [ lia | exact U ].
Qed.

(** One stage against a later one: they differ by less than 1/2^k. *)
Theorem lg_settles : forall n k j, (0 < n)%nat -> lg n k <= lg n (k + j) /\ lg n (k + j) < lg n k + 1 / qn (width k).
Proof.
  intros n k j Hn. unfold lg.
  assert (W : width (k + j) = (width k * width j)%nat) by (unfold width; apply Nat.pow_add_r). rewrite W. clear W.
  destruct (digits_of_power n (width k) (width j) Hn (width_pos j)) as [L U].
  pose proof (qn_width_pos k) as Pk. pose proof (qn_width_pos j) as Pj.
  assert (Pkj : 0 < qn (width k) * qn (width j)) by (apply Qmult_lt_0_compat; assumption).
  apply qn_le in L. apply qn_lt in U. rewrite !qn_mult in L, U. rewrite !(qn_mult (width k) (width j)).
  assert (S1 : qn (S (Nat.log2 (n ^ width k))) == qn (Nat.log2 (n ^ width k)) + 1).
  { rewrite <- Nat.add_1_r, qn_plus. reflexivity. }
  rewrite S1 in U. split.
  - apply Qle_shift_div_l; [ exact Pkj | ].
    setoid_replace (qn (Nat.log2 (n ^ width k)) / qn (width k) * (qn (width k) * qn (width j)))
      with (qn (width j) * qn (Nat.log2 (n ^ width k))) by (field; lra). exact L.
  - apply Qlt_shift_div_r; [ exact Pkj | ].
    setoid_replace ((qn (Nat.log2 (n ^ width k)) / qn (width k) + 1 / qn (width k)) * (qn (width k) * qn (width j)))
      with (qn (width j) * (qn (Nat.log2 (n ^ width k)) + 1)) by (field; lra). exact U.
Qed.

(** On the powers of two every stage is the number itself. *)
Theorem lg_power_of_two : forall j k, lg (2 ^ j) k == qn j.
Proof.
  intros j k. unfold lg. rewrite <- Nat.pow_mul_r, Nat.log2_pow2, qn_mult by lia.
  field. pose proof (qn_width_pos k). lra.
Qed.

Lemma lg_le : forall m n k, (m <= n)%nat -> lg m k <= lg n k.
Proof.
  intros m n k H. unfold lg, Qdiv. apply Qmult_le_compat_r.
  - apply qn_le, Nat.log2_le_mono, Nat.pow_le_mono_l. exact H.
  - apply Qlt_le_weak, Qinv_lt_0_compat, qn_width_pos.
Qed.

(** Additive up to one last digit at every stage. *)
Theorem lg_additive : forall m n k, (0 < m)%nat -> (0 < n)%nat ->
  lg m k + lg n k <= lg (m * n) k /\ lg (m * n) k <= lg m k + lg n k + 1 / qn (width k).
Proof.
  intros m n k Hm Hn. unfold lg. rewrite Nat.pow_mul_l.
  set (a := (m ^ width k)%nat). set (b := (n ^ width k)%nat).
  assert (Ha : (0 < a)%nat) by (apply nat_pow_pos; exact Hm).
  assert (Hb : (0 < b)%nat) by (apply nat_pow_pos; exact Hn).
  pose proof (qn_width_pos k) as Pk.
  pose proof (Nat.log2_mul_below a b Ha Hb) as L. pose proof (Nat.log2_mul_above a b ltac:(lia) ltac:(lia)) as U.
  apply qn_le in L. apply qn_le in U. rewrite !qn_plus in *. change (qn 1) with 1 in U.
  split.
  - apply Qle_shift_div_l; [ exact Pk | ].
    setoid_replace ((qn (Nat.log2 a) / qn (width k) + qn (Nat.log2 b) / qn (width k)) * qn (width k))
      with (qn (Nat.log2 a) + qn (Nat.log2 b)) by (field; lra). exact L.
  - apply Qle_shift_div_r; [ exact Pk | ].
    setoid_replace ((qn (Nat.log2 a) / qn (width k) + qn (Nat.log2 b) / qn (width k) + 1 / qn (width k)) * qn (width k))
      with (qn (Nat.log2 a) + qn (Nat.log2 b) + 1) by (field; lra). exact U.
Qed.

(** THE COMPARISON WITH A FRACTION is a comparison of two whole numbers. *)
Definition below (a b n : nat) : bool := (2 ^ a <=? n ^ b)%nat.

Theorem lg_compared_with_a_fraction : forall n a b, (0 < n)%nat -> (0 < b)%nat ->
  (below a b n = true -> forall k, qn a / qn b <= lg n k + 1 / qn (width k)) /\
  (below a b n = false -> forall k, lg n k <= qn a / qn b).
Proof.
  intros n a b Hn Hb. unfold below.
  assert (Pb : 0 < qn b) by (change 0 with (qn 0); apply qn_lt; exact Hb).
  split; intros H k; pose proof (qn_width_pos k) as Pk; pose proof (width_pos k) as Wk.
  - apply Nat.leb_le in H.
    (* 2^(a*w) <= n^(b*w), so a*w <= log2 (n^(w*b)) < b * (log2 (n^w) + 1) *)
    destruct (digits_of_power n (width k) b Hn Hb) as [_ U].
    assert (L : (a * width k <= Nat.log2 (n ^ (width k * b)))%nat).
    { apply Nat.log2_le_pow2; [ apply nat_pow_pos; exact Hn | ].
      rewrite (Nat.mul_comm (width k) b), !Nat.pow_mul_r. apply Nat.pow_le_mono_l. exact H. }
    assert (K : qn (a * width k) <= qn (b * S (Nat.log2 (n ^ width k)))) by (apply qn_le; lia).
    rewrite !qn_mult, <- Nat.add_1_r, qn_plus in K. change (qn 1) with 1 in K.
    unfold lg. apply Qle_shift_div_r; [ exact Pb | ].
    setoid_replace ((qn (Nat.log2 (n ^ width k)) / qn (width k) + 1 / qn (width k)) * qn b)
      with (qn b * (qn (Nat.log2 (n ^ width k)) + 1) / qn (width k)) by (field; lra).
    apply Qle_shift_div_l; [ exact Pk | exact K ].
  - apply Nat.leb_gt in H.
    destruct (digits_of_power n (width k) b Hn Hb) as [L _].
    assert (U : (Nat.log2 (n ^ (width k * b)) < a * width k)%nat).
    { apply Nat.log2_lt_pow2; [ apply nat_pow_pos; exact Hn | ].
      rewrite (Nat.mul_comm (width k) b), !Nat.pow_mul_r. apply Nat.pow_lt_mono_l; [ lia | exact H ]. }
    assert (K : qn (b * Nat.log2 (n ^ width k)) <= qn (a * width k)) by (apply qn_le; lia).
    rewrite !qn_mult in K. unfold lg. apply Qle_shift_div_l; [ exact Pb | ].
    setoid_replace (qn (Nat.log2 (n ^ width k)) / qn (width k) * qn b)
      with (qn b * qn (Nat.log2 (n ^ width k)) / qn (width k)) by (field; lra).
    apply Qle_shift_div_r; [ exact Pk | exact K ].
Qed.

(* ===================================================================== *)
(*  Growth in the limit                                                    *)
(* ===================================================================== *)

Lemma bernoulli_nat : forall m b, (m ^ b + b * m ^ (b - 1) <= (m + 1) ^ b)%nat.
Proof.
  intros m b. induction b as [| b IH]; [ simpl; lia | ].
  destruct b as [| b]; [ simpl; lia | ].
  replace (S (S b) - 1)%nat with (S b) by lia. replace (S b - 1)%nat with b in IH by lia.
  rewrite !(Nat.pow_succ_r' _ (S b)). rewrite (Nat.pow_succ_r' m b) in *.
  set (x := (m ^ b)%nat) in *. set (y := ((m + 1) ^ S b)%nat) in *. nia.
Qed.

(** THE GAP: for m < n, from the stage k with 2^k >= 3m on, lg n stands above lg m by at least 1/2^k. *)
Theorem lg_gap : forall m n k, (0 < m)%nat -> (m < n)%nat -> (3 * m <= width k)%nat ->
  forall j, lg m (k + j) + 1 / qn (width k) <= lg n (k + j).
Proof.
  intros m n k Hm Hmn Hk j.
  assert (Hn : (0 < n)%nat) by lia.
  assert (A : (4 * m ^ width k <= n ^ width k)%nat).
  { apply Nat.le_trans with ((m + 1) ^ width k)%nat; [ | apply Nat.pow_le_mono_l; lia ].
    eapply Nat.le_trans; [ | apply bernoulli_nat ].
    pose proof (width_pos k) as Wk. destruct (width k) as [| b]; [ lia | ].
    replace (S b - 1)%nat with b by lia. rewrite Nat.pow_succ_r'.
    set (x := (m ^ b)%nat). nia. }
  assert (B : (Nat.log2 (m ^ width k) + 2 <= Nat.log2 (n ^ width k))%nat).
  { assert (Hp : (0 < m ^ width k)%nat) by (apply nat_pow_pos; exact Hm).
    apply Nat.log2_le_pow2; [ apply nat_pow_pos; exact Hn | ].
    rewrite Nat.pow_add_r. destruct (digits_between _ Hp) as [L _]. simpl (2 ^ 2)%nat. lia. }
  apply qn_le in B. rewrite qn_plus in B. change (qn 2) with 2 in B.
  pose proof (qn_width_pos k) as Pk.
  destruct (lg_settles m k j Hm) as [_ U]. destruct (lg_settles n k j Hn) as [L _].
  assert (C : lg m k + 2 / qn (width k) <= lg n k).
  { unfold lg. apply Qle_shift_div_l; [ exact Pk | ].
    setoid_replace ((qn (Nat.log2 (m ^ width k)) / qn (width k) + 2 / qn (width k)) * qn (width k))
      with (qn (Nat.log2 (m ^ width k)) + 2) by (field; lra). exact B. }
  assert (D : 2 / qn (width k) == 1 / qn (width k) + 1 / qn (width k)) by (field; lra).
  rewrite D in C. lra.
Qed.

(* ===================================================================== *)
(*  The only measure                                                       *)
(* ===================================================================== *)

(** Two processes with one limit: from some stage on they differ by less than any given number. *)
Definition same_limit (x y : nat -> Q) : Prop :=
  forall eps, 0 < eps -> exists K, forall k, (K <= k)%nat -> Qabs (x k - y k) < eps.

(** The three rules of a measure whose values are processes, each rule in the limit. *)
Record Measure (F : nat -> nat -> Q) : Prop := {
  ms_additive : forall m n, (0 < m)%nat -> (0 < n)%nat -> same_limit (F (m * n)%nat) (fun k => F m k + F n k);
  ms_normalized : same_limit (F 2%nat) (fun _ => 1);
  ms_grows : forall m n, (0 < m)%nat -> (m <= n)%nat ->
             forall eps, 0 < eps -> exists K, forall k, (K <= k)%nat -> F m k <= F n k + eps }.

Lemma width_grows : forall k, (k < width k)%nat.
Proof. intro k. unfold width. apply Nat.pow_gt_lin_r. lia. Qed.

Lemma one_over_width : forall eps, 0 < eps -> exists K, forall k, (K <= k)%nat -> 1 / qn (width k) < eps.
Proof.
  intros eps He. exists (Z.to_nat (Qceiling (1 / eps))). intros k Hk.
  pose proof (qn_width_pos k) as Pk. apply Qlt_shift_div_r; [ exact Pk | ].
  assert (A : 1 / eps < qn (width k)).
  { apply Qle_lt_trans with (inject_Z (Qceiling (1 / eps))); [ apply Qle_ceiling | ].
    unfold qn. rewrite <- Zlt_Qlt. pose proof (width_grows k). lia. }
  apply (Qmult_lt_l _ _ eps He) in A. setoid_replace (eps * (1 / eps)) with 1 in A by (field; lra). exact A.
Qed.

(** lg IS A MEASURE. *)
Theorem lg_is_a_measure : Measure lg.
Proof.
  split.
  - intros m n Hm Hn eps He. destruct (one_over_width eps He) as [K HK]. exists K. intros k Hk.
    specialize (HK k Hk). destruct (lg_additive m n k Hm Hn). apply Qabs_case; intros; lra.
  - intros eps He. exists O. intros k _. rewrite (lg_power_of_two 1 k). change (qn 1) with 1.
    setoid_replace (1 - 1) with 0 by ring. exact He.
  - intros m n _ Hmn eps He. exists O. intros k _. pose proof (lg_le m n k Hmn). lra.
Qed.

(** A measure of a power. *)
Lemma measure_of_power : forall F, Measure F -> forall n b, (0 < n)%nat ->
  same_limit (F (n ^ b)%nat) (fun k => qn b * F n k).
Proof.
  intros F HF n b Hn. induction b as [| b IH].
  - (* F 1 -> 0 *)
    intros eps He. destruct (ms_additive F HF 1 1 ltac:(lia) ltac:(lia) eps He) as [K HK].
    exists K. intros k Hk. specialize (HK k Hk). change (1 * 1)%nat with 1%nat in HK. change (n ^ 0)%nat with 1%nat. change (qn 0) with 0.
    cbv beta in *. apply Qabs_Qlt_condition in HK. destruct HK. apply Qabs_Qlt_condition. split; lra.
  - intros eps He. assert (He2 : 0 < (1#2) * eps) by lra.
    destruct (IH _ He2) as [K1 H1].
    destruct (ms_additive F HF n (n ^ b)%nat Hn ltac:(apply nat_pow_pos; exact Hn) _ He2) as [K2 H2].
    exists (K1 + K2)%nat. intros k Hk. specialize (H1 k ltac:(lia)). specialize (H2 k ltac:(lia)). cbv beta in *.
    rewrite Nat.pow_succ_r'. rewrite <- (Nat.add_1_r b), qn_plus. change (qn 1) with 1.
    apply Qabs_Qlt_condition in H1. apply Qabs_Qlt_condition in H2. destruct H1, H2.
    apply Qabs_Qlt_condition. split; lra.
Qed.

(** Every measure stands between log2(n^b)/b and (log2(n^b)+1)/b in the limit, for each b. *)
Lemma measure_is_trapped : forall F, Measure F -> forall n b, (0 < n)%nat -> (0 < b)%nat ->
  forall eps, 0 < eps -> exists K, forall k, (K <= k)%nat ->
  qn (Nat.log2 (n ^ b)) - eps < qn b * F n k /\ qn b * F n k < qn (Nat.log2 (n ^ b)) + 1 + eps.
Proof.
  intros F HF n b Hn Hb eps He. set (a := Nat.log2 (n ^ b)).
  assert (Hp : (0 < n ^ b)%nat) by (apply nat_pow_pos; exact Hn).
  destruct (digits_between (n ^ b) Hp) as [L U]. fold a in L, U.
  assert (E4 : 0 < (1#8) * eps) by lra.
  destruct (measure_of_power F HF n b Hn _ E4) as [K1 H1].
  (* the measure of a power of two *)
  assert (T : forall c, exists K, forall k, (K <= k)%nat -> Qabs (F (2 ^ c)%nat k - qn c) < (1#4) * eps).
  { intro c. destruct (measure_of_power F HF 2 c ltac:(lia) _ E4) as [K HK].
    assert (E5 : 0 < eps / (8 * (qn c + 1))).
    { assert (0 <= qn c) by (change 0 with (qn 0); apply qn_le; lia). apply Qlt_shift_div_l; lra. }
    destruct (ms_normalized F HF _ E5) as [K' HK']. exists (K + K')%nat. intros k Hk.
    specialize (HK k ltac:(lia)). specialize (HK' k ltac:(lia)).
    assert (Hc : 0 <= qn c) by (change 0 with (qn 0); apply qn_le; lia).
    assert (D : Qabs (qn c * F 2%nat k - qn c) <= (1#8) * eps).
    { setoid_replace (qn c * F 2%nat k - qn c) with (qn c * (F 2%nat k - 1)) by ring.
      rewrite Qabs_Qmult, (Qabs_pos (qn c) Hc).
      apply Qle_trans with (qn c * (eps / (8 * (qn c + 1)))).
      - rewrite !(Qmult_comm (qn c)). apply Qmult_le_compat_r; [ lra | exact Hc ].
      - setoid_replace ((1#8) * eps) with ((qn c + 1) * (eps / (8 * (qn c + 1)))) by (field; lra).
        apply Qmult_le_compat_r; lra. }
    apply Qabs_Qlt_condition in HK. apply Qabs_Qle_condition in D. destruct HK, D.
    apply Qabs_Qlt_condition. split; lra. }
  destruct (T a) as [K2 H2]. destruct (T (S a)) as [K3 H3].
  assert (P2 : (0 < 2 ^ a)%nat) by (apply nat_pow_pos; lia).
  destruct (ms_grows F HF (2 ^ a)%nat (n ^ b)%nat P2 L _ E4) as [K4 H4].
  destruct (ms_grows F HF (n ^ b)%nat (2 ^ S a)%nat Hp ltac:(lia) _ E4) as [K5 H5].
  exists (K1 + K2 + K3 + K4 + K5)%nat. intros k Hk.
  specialize (H1 k ltac:(lia)). specialize (H2 k ltac:(lia)). specialize (H3 k ltac:(lia)).
  specialize (H4 k ltac:(lia)). specialize (H5 k ltac:(lia)).
  rewrite <- (Nat.add_1_r a), qn_plus in H3. change (qn 1) with 1 in H3. rewrite (Nat.add_1_r a) in H3.
  cbv beta in H1. apply Qabs_Qlt_condition in H1. apply Qabs_Qlt_condition in H2. apply Qabs_Qlt_condition in H3.
  destruct H1, H2, H3. split; lra.
Qed.

(** THE MEASURE OF INFORMATION IS THE ONLY ONE, on every number and not on the powers of two alone. *)
Theorem measure_is_unique : forall F G, Measure F -> Measure G -> forall n, (0 < n)%nat -> same_limit (F n) (G n).
Proof.
  intros F G HF HG n Hn eps He.
  (* b with 2/b <= eps/2 *)
  set (b := S (Z.to_nat (Qceiling (4 / eps)))).
  assert (Hb : (0 < b)%nat) by (unfold b; lia).
  assert (Pb : 0 < qn b) by (change 0 with (qn 0); apply qn_lt; exact Hb).
  assert (Hbig : 4 < eps * qn b).
  { assert (A : 4 / eps < qn b).
    { apply Qle_lt_trans with (inject_Z (Qceiling (4 / eps))); [ apply Qle_ceiling | ].
      unfold qn, b. rewrite <- Zlt_Qlt. lia. }
    apply (Qmult_lt_l _ _ eps He) in A. setoid_replace (eps * (4 / eps)) with 4 in A by (field; lra). exact A. }
  destruct (measure_is_trapped F HF n b Hn Hb 1 ltac:(lra)) as [K1 H1].
  destruct (measure_is_trapped G HG n b Hn Hb 1 ltac:(lra)) as [K2 H2].
  exists (K1 + K2)%nat. intros k Hk. destruct (H1 k ltac:(lia)) as [A1 B1]. destruct (H2 k ltac:(lia)) as [A2 B2].
  apply Qabs_Qlt_condition. split.
  - apply (Qmult_lt_l _ _ (qn b) Pb). setoid_replace (qn b * (F n k - G n k)) with (qn b * F n k - qn b * G n k) by ring.
    setoid_replace (qn b * - eps) with (- (eps * qn b)) by ring. lra.
  - apply (Qmult_lt_l _ _ (qn b) Pb). setoid_replace (qn b * (F n k - G n k)) with (qn b * F n k - qn b * G n k) by ring.
    setoid_replace (qn b * eps) with (eps * qn b) by ring. lra.
Qed.

Corollary every_measure_is_lg : forall F, Measure F -> forall n, (0 < n)%nat -> same_limit (F n) (lg n).
Proof. intros F HF. exact (measure_is_unique F lg HF lg_is_a_measure). Qed.

(** No rational number fills the measure of 3: from some stage on lg 3 keeps away from each a/b. *)
Theorem no_rational_fills_log_three : forall a b, (0 < b)%nat -> ~ same_limit (lg 3) (fun _ => qn a / qn b).
Proof.
  intros a b Hb H.
  assert (Pb : 0 < qn b) by (change 0 with (qn 0); apply qn_lt; exact Hb).
  assert (Hp : (0 < 3 ^ b)%nat) by (apply nat_pow_pos; lia).
  assert (P2 : (0 < 2 ^ a)%nat) by (apply nat_pow_pos; lia).
  destruct (Nat.lt_trichotomy (3 ^ b) (2 ^ a)) as [L | [L | L]].
  - destruct (Nat.le_exists_sub 0 (3 * 3 ^ b)%nat ltac:(lia)) as [k [Ek _]].
    pose proof (width_grows k) as Wk.
    set (d := 1 / qn (width k)).
    assert (Hd : 0 < d) by (unfold d; apply Qlt_shift_div_l; [ apply qn_width_pos | lra ]).
    destruct (H (d / (4 * qn b)) ltac:(apply Qlt_shift_div_l; lra)) as [K HK].
    destruct (measure_of_power lg lg_is_a_measure 3 b ltac:(lia) ((1#4) * d) ltac:(lra)) as [K' HK'].
    specialize (HK (k + (K + K'))%nat ltac:(lia)). specialize (HK' (k + (K + K'))%nat ltac:(lia)).
    pose proof (lg_gap _ _ k Hp L ltac:(lia) (K + K')%nat) as G. rewrite lg_power_of_two in G. fold d in G.
    apply Qabs_Qlt_condition in HK. apply Qabs_Qlt_condition in HK'. destruct HK as [X1 X2]. destruct HK' as [Y1 Y2].
    set (z := lg 3 (k + (K + K'))) in *.
    assert (Z1 : qn b * - (d / (4 * qn b)) < qn b * (z - qn a / qn b)) by (apply Qmult_lt_l; assumption).
    setoid_replace (qn b * - (d / (4 * qn b))) with (- ((1#4) * d)) in Z1 by (field; lra).
    setoid_replace (qn b * (z - qn a / qn b)) with (qn b * z - qn a) in Z1 by (field; lra). lra.
  - apply DyadicBits.log2_3_irrational. exists a, b. split; [ lia | symmetry; exact L ].
  - destruct (Nat.le_exists_sub 0 (3 * 2 ^ a)%nat ltac:(lia)) as [k [Ek _]].
    pose proof (width_grows k) as Wk.
    set (d := 1 / qn (width k)).
    assert (Hd : 0 < d) by (unfold d; apply Qlt_shift_div_l; [ apply qn_width_pos | lra ]).
    destruct (H (d / (4 * qn b)) ltac:(apply Qlt_shift_div_l; lra)) as [K HK].
    destruct (measure_of_power lg lg_is_a_measure 3 b ltac:(lia) ((1#4) * d) ltac:(lra)) as [K' HK'].
    specialize (HK (k + (K + K'))%nat ltac:(lia)). specialize (HK' (k + (K + K'))%nat ltac:(lia)).
    pose proof (lg_gap _ _ k P2 L ltac:(lia) (K + K')%nat) as G. rewrite lg_power_of_two in G. fold d in G.
    apply Qabs_Qlt_condition in HK. apply Qabs_Qlt_condition in HK'. destruct HK as [X1 X2]. destruct HK' as [Y1 Y2].
    set (z := lg 3 (k + (K + K'))) in *.
    assert (Z1 : qn b * (z - qn a / qn b) < qn b * (d / (4 * qn b))) by (apply Qmult_lt_l; assumption).
    setoid_replace (qn b * (d / (4 * qn b))) with ((1#4) * d) in Z1 by (field; lra).
    setoid_replace (qn b * (z - qn a / qn b)) with (qn b * z - qn a) in Z1 by (field; lra). lra.
Qed.
