(** * EntropyExactness.v — when the entropy of a rational distribution is an Element: one terminating criterion

    WHAT IS PROVED
      A distribution is given by counts n_i with the sum N.  N * H is the logarithm of the fraction
      N^N / prod n_i^n_i (EntropyInequalities.v), so the question "is H a rational number" becomes a
      question about whole numbers:
        entropy_is_an_element_iff   H equals a rational number exactly when N^N = 2^t * prod n_i^n_i
                                    for some t; then H = t / N                        [entropy_value]
        exactness_is_decided        one computation answers it: is_exact
        dyadic_is_exact             counts that are powers of two with a sum that is a power of two
        entropy_of_9_8_6_1          but not only they: the counts 9, 8, 6, 1 of 24 have H = 7/4
        entropy_of_three_is_no_element   three even outcomes have no such number: a role-limit
      So "not dyadic" does not mean "role-limit".  The cut is the equality to a finite given, and here
      a terminating criterion tells on which side a distribution stands.

    E/R/R
      Rules    the comparison of N^N with prod n_i^n_i up to a power of two
      Roles    "the value of the entropy": an Element or a role-limit
      Elements the counts; the number t / N when there is one
      P4       the process of stages is always given; whether a rational number fills it is decided in
               finitely many steps

    STATUS: 12 Qed, 0 Admitted, 0 axioms
    Author: Horsocrates (audit of the tome, Part XVII) | Date: December 2026 *)

From Stdlib Require Import PeanoNat List Lia Bool ZArith QArith Qabs Lqa Setoid.
From ToS Require Import information.ShannonUniqueness.
From ToS Require Import information.LogarithmProcess.
From ToS Require Import information.EntropyUniqueness.
From ToS Require Import information.EntropyInequalities.
From ToS Require Import stdlib.FiniteSums.
Import ListNotations.

(* ===================================================================== *)
(*  Whole numbers: the odd part                                            *)
(* ===================================================================== *)
Open Scope nat_scope.

Lemma odd_part : forall n, 0 < n -> exists m u, n = 2 ^ m * u /\ Nat.odd u = true.
Proof.
  intro n. induction n as [n IH] using (well_founded_induction lt_wf). intro Hn.
  destruct (Nat.odd n) eqn:E.
  - exists 0, n. split; [ cbn; lia | exact E ].
  - rewrite <- Nat.negb_even in E. apply negb_false_iff in E. apply Nat.even_spec in E. destruct E as [k Hk].
    destruct (IH k ltac:(lia) ltac:(lia)) as [m [u [Hu Ho]]].
    exists (S m), u. split; [ rewrite Nat.pow_succ_r'; lia | exact Ho ].
Qed.

Lemma odd_part_unique : forall x y u v, Nat.odd u = true -> Nat.odd v = true ->
  2 ^ x * u = 2 ^ y * v -> x = y /\ u = v.
Proof.
  intros x. induction x as [| x IH]; intros y u v Hu Hv H; destruct y as [| y].
  - split; [ reflexivity | cbn in H; lia ].
  - exfalso. rewrite Nat.pow_succ_r' in H. assert (E : u = 2 * (2 ^ y * v)) by (cbn [Nat.pow] in H; lia).
    rewrite E, Nat.odd_mul in Hu. cbn in Hu. discriminate.
  - exfalso. rewrite Nat.pow_succ_r' in H. assert (E : v = 2 * (2 ^ x * u)) by (cbn [Nat.pow] in H; lia).
    rewrite E, Nat.odd_mul in Hv. cbn in Hv. discriminate.
  - rewrite !Nat.pow_succ_r' in H. destruct (IH y u v Hu Hv) as [A B]; [ lia | split; [ lia | exact B ] ].
Qed.

(** IF A POWER OF THE RATIO IS A POWER OF TWO, SO IS THE RATIO. *)
Lemma ratio_is_a_power_of_two : forall M P b c, 0 < P -> P <= M -> 0 < b ->
  M ^ b = 2 ^ c * P ^ b -> exists t, M = 2 ^ t * P.
Proof.
  intros M P b c HP HM Hb H.
  destruct (odd_part M ltac:(lia)) as [m [u [Hu Ou]]]. destruct (odd_part P HP) as [p [v [Hv Ov]]].
  rewrite Hu, Hv, !Nat.pow_mul_l, <- !Nat.pow_mul_r, Nat.mul_assoc, <- Nat.pow_add_r in H.
  destruct (odd_part_unique (m * b) (c + p * b) (u ^ b) (v ^ b)) as [_ E];
    [ rewrite Nat.odd_pow by lia; exact Ou | rewrite Nat.odd_pow by lia; exact Ov | exact H | ].
  apply Nat.pow_inj_l in E; [ | lia ]. subst v.
  assert (Hup : 0 < u) by (destruct u; [ discriminate | lia ]).
  assert (L : p <= m).
  { destruct (Nat.le_gt_cases p m) as [L | L]; [ exact L | exfalso ].
    assert (2 ^ m < 2 ^ p) by (apply Nat.pow_lt_mono_r; lia). rewrite Hu, Hv in HM. nia. }
  exists (m - p). rewrite Hu, Hv, Nat.mul_assoc, <- Nat.pow_add_r. f_equal. f_equal. lia.
Qed.

Lemma self_powers_at_most : forall ns, self_powers ns <= whole ns ^ whole ns.
Proof.
  intro ns. unfold self_powers, whole. set (W := list_sum ns).
  assert (G : forall l, (forall n, In n l -> n <= W) -> nprod (fun n => n ^ n) l <= W ^ list_sum l).
  { intros l. induction l as [| n l IH]; intro H; [ cbn; lia | ].
    rewrite nprod_cons. change (list_sum (n :: l)) with (n + list_sum l). rewrite Nat.pow_add_r.
    apply Nat.mul_le_mono; [ apply Nat.pow_le_mono_l; apply H; left; reflexivity | ].
    apply IH. intros m Hm. apply H. right. exact Hm. }
  apply G. intros n Hn. unfold W. clear G W. induction ns as [| m ns IH]; [ destruct Hn | ].
  change (list_sum (m :: ns)) with (m + list_sum ns). destruct Hn as [<- | Hn]; [ lia | specialize (IH Hn); lia ].
Qed.

(** The criterion: one quotient, one logarithm, one comparison. *)
Definition is_exact (ns : list nat) : bool :=
  whole ns ^ whole ns =? 2 ^ Nat.log2 (whole ns ^ whole ns / self_powers ns) * self_powers ns.

Theorem exactness_is_decided : forall ns,
  is_exact ns = true <-> exists t, whole ns ^ whole ns = 2 ^ t * self_powers ns.
Proof.
  intro ns. unfold is_exact. rewrite Nat.eqb_eq. split; [ intro H; eexists; exact H | ].
  intros [t Ht]. pose proof (self_powers_pos ns) as HP.
  assert (D : whole ns ^ whole ns / self_powers ns = 2 ^ t) by (rewrite Ht; apply Nat.div_mul; lia).
  rewrite D, Nat.log2_pow2 by lia. exact Ht.
Qed.

(* ===================================================================== *)
(*  The entropy                                                            *)
(* ===================================================================== *)
Open Scope Q_scope.

(** Logarithms with one limit belong to one number. *)
Lemma lg_tells_apart : forall m n, (0 < m)%nat -> (0 < n)%nat -> same_limit (lg m) (lg n) -> m = n.
Proof.
  assert (G : forall m n, (0 < m)%nat -> (m < n)%nat -> ~ same_limit (lg m) (lg n)).
  { intros m n Hm L H. set (k := (3 * m)%nat).
    assert (W : (3 * m <= width k)%nat) by (pose proof (width_grows k); unfold k in *; lia).
    assert (P : 0 < 1 / qn (width k)) by (apply Qlt_shift_div_l; [ apply qn_width_pos | lra ]).
    destruct (H _ P) as [K HK]. specialize (HK (k + K)%nat ltac:(lia)).
    pose proof (lg_gap m n k Hm L W K) as J. apply Qabs_Qlt_condition in HK. destruct HK. lra. }
  intros m n Hm Hn H. destruct (Nat.lt_trichotomy m n) as [L | [E | L]]; [ | exact E | ].
  - destruct (G m n Hm L H).
  - destruct (G n m Hn L). apply same_limit_sym. exact H.
Qed.

(** THE VALUE, when N^N and the product of the powers differ by a power of two. *)
Theorem entropy_value : forall ns t, counts ns ->
  (whole ns ^ whole ns = 2 ^ t * self_powers ns)%nat ->
  same_limit (shannon ns) (fun _ => qn t / qn (whole ns)).
Proof.
  intros ns t Hns H. pose proof (whole_pos ns Hns) as HN.
  assert (PN : 0 < qn (whole ns)) by (change 0 with (qn 0); apply qn_lt; exact HN).
  assert (S1 : same_limit (fun k => qn (whole ns) * shannon ns k) (fun _ => qn t)).
  { eapply same_limit_trans; [ apply entropy_is_one_comparison; exact Hns | ]. rewrite H.
    eapply same_limit_trans.
    - apply (same_limit_plus (lg (2 ^ t * self_powers ns)) (fun k => lg (2 ^ t) k + lg (self_powers ns) k)
               (fun k => - (1) * lg (self_powers ns) k) (fun k => - (1) * lg (self_powers ns) k)).
      + apply (ms_additive lg lg_is_a_measure); [ apply nat_pow_pos; lia | apply self_powers_pos ].
      + apply same_limit_refl.
    - apply same_limit_ext. intro k. rewrite lg_power_of_two. ring. }
  apply (same_limit_scale (/ qn (whole ns))) in S1.
  eapply same_limit_trans; [ | eapply same_limit_trans; [ exact S1 | ] ].
  - apply same_limit_ext. intro k. field. lra.
  - apply same_limit_ext. intro k. unfold Qdiv. ring.
Qed.

(** THE CRITERION: the entropy equals a rational number exactly when the fraction is a power of two. *)
Theorem entropy_is_an_element_iff : forall ns, counts ns ->
  ((exists q, same_limit (shannon ns) (fun _ => q)) <->
   exists t, (whole ns ^ whole ns = 2 ^ t * self_powers ns)%nat).
Proof.
  intros ns Hns. split; [ | intros [t Ht]; exists (qn t / qn (whole ns)); apply entropy_value; assumption ].
  intros [q Hq]. pose proof (whole_pos ns Hns) as HN. pose proof (self_powers_pos ns) as HP.
  assert (PM : (0 < whole ns ^ whole ns)%nat) by (apply nat_pow_pos; exact HN).
  (* the value is not negative *)
  assert (Q0 : 0 <= q).
  { destruct (Qlt_le_dec q 0) as [L | L]; [ exfalso | exact L ].
    destruct (Hq (- q) ltac:(lra)) as [K HK]. specialize (HK K (Nat.le_refl K)).
    pose proof (entropy_nonneg ns K Hns). apply Qabs_Qlt_condition in HK. destruct HK. lra. }
  set (b := Pos.to_nat (Qden q)). set (a := Z.to_nat (Qnum q)).
  assert (Hb : (0 < b)%nat) by (unfold b; lia).
  assert (Eb : qn b * q == qn a).
  { unfold qn, a, b. rewrite Z2Nat.id by (destruct q as [x y]; unfold Qle in Q0; cbn in Q0 |- *; lia).
    rewrite positive_nat_Z. destruct q as [x y]. unfold Qeq, Qmult, inject_Z. cbn [Qnum Qden]. lia. }
  set (N := whole ns) in *. set (P := self_powers ns) in *. set (M := (N ^ N)%nat) in *.
  (* b * lg M and lg (2^(N*a)) + b * lg P have one limit *)
  assert (S1 : same_limit (fun k => lg M k + - (1) * lg P k) (fun _ => qn N * q)).
  { eapply same_limit_trans; [ apply same_limit_sym; apply entropy_is_one_comparison; exact Hns | ].
    apply (same_limit_scale (qn (whole ns)) (shannon ns) (fun _ => q)). exact Hq. }
  apply (same_limit_scale (qn b)) in S1.
  assert (S2 : same_limit (lg (M ^ b)) (lg (2 ^ (N * a) * P ^ b))).
  { eapply same_limit_trans; [ apply (measure_of_power lg lg_is_a_measure); exact PM | ].
    eapply same_limit_trans;
      [ | apply same_limit_sym; apply (ms_additive lg lg_is_a_measure); apply nat_pow_pos; [ lia | exact HP ] ].
    eapply same_limit_trans;
      [ | apply (same_limit_plus (fun _ => qn (N * a)) (lg (2 ^ (N * a))) (fun k => qn b * lg P k));
          [ apply same_limit_ext; intro k; symmetry; apply lg_power_of_two
          | apply same_limit_sym; apply (measure_of_power lg lg_is_a_measure); exact HP ] ].
    intros eps He. destruct (S1 eps He) as [K HK]. exists K. intros k Hk. specialize (HK k Hk). cbv beta in *.
    rewrite qn_mult, <- Eb.
    setoid_replace (qn b * lg M k - (qn N * (qn b * q) + qn b * lg P k))
      with (qn b * (lg M k + - (1) * lg P k) - qn b * (qn N * q)) by ring. exact HK. }
  apply lg_tells_apart in S2; [ | apply nat_pow_pos; exact PM | ].
  - apply (ratio_is_a_power_of_two M P b (N * a)); [ exact HP | apply self_powers_at_most | exact Hb | exact S2 ].
  - apply Nat.mul_pos_pos; apply nat_pow_pos; [ lia | exact HP ].
Qed.

(** Powers of two with a sum that is a power of two. *)
Theorem dyadic_is_exact : forall ns J, (forall n, In n ns -> exists j, n = 2 ^ j)%nat -> whole ns = (2 ^ J)%nat ->
  exists t, (whole ns ^ whole ns = 2 ^ t * self_powers ns)%nat.
Proof.
  intros ns J H HJ.
  assert (S : forall l, (forall n, In n l -> exists j, n = 2 ^ j)%nat -> exists s, self_powers l = (2 ^ s)%nat).
  { intro l. induction l as [| n l IH]; intro G; [ exists O; reflexivity | ].
    destruct (G n (or_introl eq_refl)) as [j Hj]. destruct IH as [s Hs]; [ intros m Hm; apply G; right; exact Hm | ].
    exists (j * n + s)%nat. unfold self_powers in *. rewrite nprod_cons, Hs, Nat.pow_add_r, Nat.pow_mul_r, <- Hj.
    reflexivity. }
  destruct (S ns H) as [s Hs]. pose proof (self_powers_at_most ns) as L. rewrite Hs in *.
  rewrite HJ, <- Nat.pow_mul_r in *. exists (J * 2 ^ J - s)%nat. rewrite <- Nat.pow_add_r. f_equal.
  apply Nat.pow_le_mono_r_iff in L; lia.
Qed.

(** NOT ONLY POWERS OF TWO: 24^24 = 2^42 * 9^9 * 8^8 * 6^6 * 1^1, so H(9,8,6,1) = 42/24 = 7/4. *)
Theorem entropy_of_9_8_6_1 : same_limit (shannon [9; 8; 6; 1]%nat) (fun _ => 7 # 4).
Proof.
  eapply same_limit_trans.
  - apply (entropy_value [9; 8; 6; 1]%nat 42%nat).
    + split; [ discriminate | ]. intros n Hn. cbn in Hn. lia.
    + change (whole [9; 8; 6; 1]%nat) with 24%nat. unfold self_powers. rewrite !nprod_cons.
      change (nprod (fun n : nat => (n ^ n)%nat) []) with 1%nat. apply Nat2Z.inj.
      rewrite !Nat2Z.inj_mul, !Nat2Z.inj_pow. vm_compute. reflexivity.
  - apply same_limit_ext. intro k. reflexivity.
Qed.

(** THREE EVEN OUTCOMES: no rational number is their entropy. *)
Theorem entropy_of_three_is_no_element : ~ exists q, same_limit (shannon [1; 1; 1]%nat) (fun _ => q).
Proof.
  intro H. apply entropy_is_an_element_iff in H.
  - apply exactness_is_decided in H. vm_compute in H. discriminate.
  - split; [ discriminate | ]. intros n Hn. cbn in Hn. lia.
Qed.

(** CAPSTONE: which side a distribution stands on is decided by one terminating criterion. *)
Theorem entropy_exactness_capstone :
  (forall ns, counts ns -> (is_exact ns = true <-> exists q, same_limit (shannon ns) (fun _ => q))) /\
  same_limit (shannon [9; 8; 6; 1]%nat) (fun _ => 7 # 4) /\
  ~ exists q, same_limit (shannon [1; 1; 1]%nat) (fun _ => q).
Proof.
  split; [ | split; [ exact entropy_of_9_8_6_1 | exact entropy_of_three_is_no_element ] ].
  intros ns Hns. rewrite exactness_is_decided. symmetry. apply entropy_is_an_element_iff. exact Hns.
Qed.
