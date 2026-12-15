(** * EntropyUniqueness.v — the entropy of every rational distribution: it exists as a process and it
      is the only one

    WHAT IS PROVED
      A rational distribution is given by whole numbers n_1 ... n_k (counts): its probabilities are
      n_i / N with N = n_1 + ... + n_k.  A measure of the uncertainty of such distributions is asked to
      obey the three rules of Shannon:
        (1) on N equally possible outcomes it is additive over the product, equals one on two outcomes
            and does not fall when outcomes are added                     [Measure of LogarithmProcess.v]
        (2) GROUPING: to name one of N equally possible outcomes is to name its group and then its
            place in the group: H(1,...,1) = H(n_1,...,n_k) + sum (n_i/N) H(1,...,1 (n_i times)).
      Then:
        entropy_is_unique     two such measures have the same limit on every rational distribution
        shannon_is_an_entropy the process  lg N - sum (n_i/N) lg n_i  obeys the rules
        shannon_is_the_only_one   so every such measure is this one: H = - sum p_i log p_i
        shannon_settles       its stage k is within 2/2^k of every later one
        shannon_by_frequencies    it depends on the probabilities alone: c*n_i give the same limit
      No continuity is asked: the distributions are rational and the values are processes.

    E/R/R
      Rules    additivity, the unit, growth, grouping
      Roles    "uncertainty of a distribution": one measure fills it
      Elements counts n_i, the rational values of the stages
      P4       the value is a process, every stage of it is computed; whether a rational number fills it
               (dyadic counts, but also 9, 8, 6, 1) or not (three even outcomes) is decided by one
               computation: EntropyExactness.v

    STATUS: 19 Qed, 0 Admitted, 0 axioms
    Author: Horsocrates (audit of the tome, Part XVII) | Date: December 2026 *)

From Stdlib Require Import PeanoNat ZArith QArith Qabs Lqa Lia List Setoid Morphisms.
From ToS Require Import information.ShannonUniqueness.
From ToS Require Import information.LogarithmProcess.
From ToS Require Import stdlib.FiniteSums.
Import ListNotations.
Open Scope Q_scope.

(* ===================================================================== *)
(*  Processes with one limit                                               *)
(* ===================================================================== *)

Lemma same_limit_refl : forall x, same_limit x x.
Proof. intros x eps He. exists O. intros k _. setoid_replace (x k - x k) with 0 by ring. exact He. Qed.

Lemma same_limit_sym : forall x y, same_limit x y -> same_limit y x.
Proof.
  intros x y H eps He. destruct (H eps He) as [K HK]. exists K. intros k Hk. specialize (HK k Hk).
  apply Qabs_Qlt_condition in HK. destruct HK. apply Qabs_Qlt_condition. split; lra.
Qed.

Lemma same_limit_trans : forall x y z, same_limit x y -> same_limit y z -> same_limit x z.
Proof.
  intros x y z H1 H2 eps He.
  destruct (H1 ((1#2) * eps) ltac:(lra)) as [K1 HK1]. destruct (H2 ((1#2) * eps) ltac:(lra)) as [K2 HK2].
  exists (K1 + K2)%nat. intros k Hk. specialize (HK1 k ltac:(lia)). specialize (HK2 k ltac:(lia)).
  apply Qabs_Qlt_condition in HK1. apply Qabs_Qlt_condition in HK2. destruct HK1, HK2.
  apply Qabs_Qlt_condition. split; lra.
Qed.

Lemma same_limit_ext : forall x y, (forall k, x k == y k) -> same_limit x y.
Proof. intros x y H eps He. exists O. intros k _. rewrite (H k). setoid_replace (y k - y k) with 0 by ring. exact He. Qed.

Lemma same_limit_plus : forall x y u v, same_limit x y -> same_limit u v ->
  same_limit (fun k => x k + u k) (fun k => y k + v k).
Proof.
  intros x y u v H1 H2 eps He.
  destruct (H1 ((1#2) * eps) ltac:(lra)) as [K1 HK1]. destruct (H2 ((1#2) * eps) ltac:(lra)) as [K2 HK2].
  exists (K1 + K2)%nat. intros k Hk. specialize (HK1 k ltac:(lia)). specialize (HK2 k ltac:(lia)).
  apply Qabs_Qlt_condition in HK1. apply Qabs_Qlt_condition in HK2. destruct HK1, HK2.
  apply Qabs_Qlt_condition. split; lra.
Qed.

Lemma same_limit_scale : forall c x y, same_limit x y -> same_limit (fun k => c * x k) (fun k => c * y k).
Proof.
  intros c x y H eps He. pose proof (Qabs_nonneg c) as Hc.
  assert (Hd : 0 < eps / (Qabs c + 1)) by (apply Qlt_shift_div_l; lra).
  destruct (H _ Hd) as [K HK]. exists K. intros k Hk. specialize (HK k Hk).
  setoid_replace (c * x k - c * y k) with (c * (x k - y k)) by ring. rewrite Qabs_Qmult.
  assert (E : eps == (Qabs c + 1) * (eps / (Qabs c + 1))) by (field; lra).
  pose proof (Qabs_nonneg (x k - y k)) as P.
  set (d := eps / (Qabs c + 1)) in *. rewrite E.
  apply Qle_lt_trans with (Qabs c * d); [ rewrite !(Qmult_comm (Qabs c)); apply Qmult_le_compat_r; lra | lra ].
Qed.

Lemma same_limit_lsum : forall (A : Type) (w : A -> Q) (x y : A -> nat -> Q) l,
  (forall a, In a l -> same_limit (x a) (y a)) ->
  same_limit (fun k => lsum (fun a => w a * x a k) l) (fun k => lsum (fun a => w a * y a k) l).
Proof.
  intros A w x y l. induction l as [| a l IH]; intro H; [ apply same_limit_refl | ]. cbn [lsum].
  apply (same_limit_plus (fun k => w a * x a k) (fun k => w a * y a k)).
  - apply same_limit_scale. apply H. left. reflexivity.
  - apply IH. intros b Hb. apply H. right. exact Hb.
Qed.

(** lg 1 is zero at every stage. *)
Lemma lg_one : forall k, lg 1 k == 0.
Proof. intro k. change 1%nat with (2 ^ 0)%nat. rewrite lg_power_of_two. reflexivity. Qed.

(* ===================================================================== *)
(*  Entropy on rational distributions                                      *)
(* ===================================================================== *)

(** Counts: all positive, at least one group. *)
Definition counts (ns : list nat) : Prop := ns <> [] /\ forall n, In n ns -> (0 < n)%nat.
Definition whole (ns : list nat) : nat := list_sum ns.

(** N equally possible outcomes. *)
Definition even (n : nat) : list nat := repeat 1%nat n.

Lemma whole_pos : forall ns, counts ns -> (0 < whole ns)%nat.
Proof.
  intros ns [Hne Hp]. destruct ns as [| n ns]; [ congruence | ]. unfold whole. simpl.
  specialize (Hp n (or_introl eq_refl)). lia.
Qed.

Lemma whole_even : forall n, whole (even n) = n.
Proof. intro n. unfold whole, even. induction n as [| n IH]; simpl; lia. Qed.

(** The probability of a group. *)
Definition share (ns : list nat) (n : nat) : Q := qn n / qn (whole ns).

Lemma shares_sum_to_one : forall ns, counts ns -> lsum (share ns) ns == 1.
Proof.
  intros ns H. unfold share.
  assert (P : 0 < qn (whole ns)) by (change 0 with (qn 0); apply qn_lt, whole_pos; exact H).
  rewrite (lsum_ext nat _ (fun n => qn n * / qn (whole ns))) by (intros; reflexivity).
  rewrite lsum_scale_r.
  assert (E : forall l, lsum qn l == qn (list_sum l)).
  { intro l. induction l as [| n l IH]; [ reflexivity | ].
    change (list_sum (n :: l)) with (n + list_sum l)%nat. rewrite qn_plus. cbn [lsum]. rewrite IH. reflexivity. }
  rewrite E. fold (whole ns). field. lra.
Qed.

(** THE RULES of a measure of uncertainty; the values are processes. *)
Record Entropy (H : list nat -> nat -> Q) : Prop := {
  en_even : Measure (fun n => H (even n));
  en_grouping : forall ns, counts ns ->
    same_limit (H (even (whole ns))) (fun k => H ns k + lsum (fun n => share ns n * H (even n) k) ns) }.

(** THE RULES FORCE THE VALUE on every rational distribution. *)
Lemma entropy_is_forced : forall H, Entropy H -> forall ns, counts ns ->
  same_limit (H ns) (fun k => H (even (whole ns)) k + (- (1)) * lsum (fun n => share ns n * H (even n) k) ns).
Proof.
  intros H HH ns Hns eps He. destruct (en_grouping H HH ns Hns eps He) as [K HK]. exists K.
  intros k Hk. specialize (HK k Hk). cbv beta in HK. apply Qabs_Qlt_condition in HK. destruct HK.
  apply Qabs_Qlt_condition. split; lra.
Qed.

(** THE ONLY ENTROPY. *)
Theorem entropy_is_unique : forall H G, Entropy H -> Entropy G -> forall ns, counts ns -> same_limit (H ns) (G ns).
Proof.
  intros H G HH HG ns Hns.
  eapply same_limit_trans; [ exact (entropy_is_forced H HH ns Hns) | ].
  eapply same_limit_trans; [ | apply same_limit_sym; exact (entropy_is_forced G HG ns Hns) ].
  assert (U : forall n, (0 < n)%nat -> same_limit (H (even n)) (G (even n))).
  { intros n Hn. exact (measure_is_unique _ _ (en_even H HH) (en_even G HG) n Hn). }
  apply same_limit_plus; [ apply U, whole_pos; exact Hns | ].
  apply same_limit_scale.
  apply (same_limit_lsum nat (share ns) (fun n => H (even n)) (fun n => G (even n))).
  intros n Hn. apply U. exact (proj2 Hns n Hn).
Qed.

(** THE ENTROPY OF SHANNON: lg N - sum (n_i/N) lg n_i, the stage k. *)
Definition shannon (ns : list nat) (k : nat) : Q := lg (whole ns) k - lsum (fun n => share ns n * lg n k) ns.

Lemma shannon_even : forall n k, (0 < n)%nat -> shannon (even n) k == lg n k.
Proof.
  intros n k Hn. unfold shannon. rewrite whole_even.
  rewrite (lsum_ext nat _ (fun _ => 0)); [ rewrite lsum_zero; ring | ].
  intros m Hm. unfold even in Hm. apply repeat_spec in Hm. subst m. rewrite lg_one. ring.
Qed.

Lemma measure_transfer : forall F G, (forall n k, (0 < n)%nat -> F n k == G n k) -> Measure F -> Measure G.
Proof.
  intros F G E HF. split.
  - intros m n Hm Hn.
    eapply same_limit_trans; [ apply same_limit_ext; intro k; symmetry; apply E; nia | ].
    eapply same_limit_trans; [ exact (ms_additive F HF m n Hm Hn) | ].
    apply same_limit_ext. intro k. rewrite (E m k Hm), (E n k Hn). reflexivity.
  - eapply same_limit_trans; [ | exact (ms_normalized F HF) ].
    apply same_limit_ext. intro k. symmetry. apply E. lia.
  - intros m n Hm Hmn eps He. destruct (ms_grows F HF m n Hm Hmn eps He) as [K HK]. exists K.
    intros k Hk. specialize (HK k Hk). rewrite <- (E m k Hm), <- (E n k) by lia. exact HK.
Qed.

(** IT EXISTS. *)
Theorem shannon_is_an_entropy : Entropy shannon.
Proof.
  split.
  - apply (measure_transfer lg); [ intros n k Hn; symmetry; apply shannon_even; exact Hn | exact lg_is_a_measure ].
  - intros ns Hns. apply same_limit_ext. intro k.
    rewrite shannon_even by (apply whole_pos; exact Hns).
    rewrite (lsum_ext nat (fun n => share ns n * shannon (even n) k) (fun n => share ns n * lg n k)).
    + unfold shannon. ring.
    + intros n Hn. rewrite shannon_even by (exact (proj2 Hns n Hn)). reflexivity.
Qed.

(** SHANNON'S THEOREM on rational distributions. *)
Theorem shannon_is_the_only_one : forall H, Entropy H -> forall ns, counts ns -> same_limit (H ns) (shannon ns).
Proof. intros H HH ns Hns. exact (entropy_is_unique H shannon HH shannon_is_an_entropy ns Hns). Qed.

(** The stage k is within 2/2^k of every later one: two bounds on the sum of the shares. *)
Theorem shannon_settles : forall ns k j, counts ns ->
  Qabs (shannon ns (k + j) - shannon ns k) < 2 / qn (width k).
Proof.
  intros ns k j Hns. pose proof (whole_pos ns Hns) as HN. pose proof (qn_width_pos k) as Pk.
  destruct (lg_settles (whole ns) k j HN) as [L U].
  set (d := 1 / qn (width k)) in *.
  assert (Hd : 0 < d) by (unfold d; apply Qlt_shift_div_l; lra).
  setoid_replace (2 / qn (width k)) with (d + d) by (unfold d; field; lra).
  assert (PN : 0 < qn (whole ns)) by (change 0 with (qn 0); apply qn_lt; exact HN).
  assert (Sh : forall n, In n ns -> 0 <= share ns n).
  { intros n Hn. unfold share. apply Qle_shift_div_l; [ exact PN | ]. rewrite Qmult_0_l.
    change 0 with (qn 0). apply qn_le. lia. }
  assert (S1 : lsum (fun n => share ns n * lg n k) ns <= lsum (fun n => share ns n * lg n (k + j)) ns).
  { apply lsum_le. intros n Hn. destruct (lg_settles n k j (proj2 Hns n Hn)) as [L1 _].
    rewrite !(Qmult_comm (share ns n)). apply Qmult_le_compat_r; [ exact L1 | apply Sh; exact Hn ]. }
  assert (S2 : lsum (fun n => share ns n * lg n (k + j)) ns <= lsum (fun n => share ns n * lg n k) ns + d).
  { setoid_replace (lsum (fun n => share ns n * lg n k) ns + d)
      with (lsum (fun n => share ns n * lg n k) ns + d * lsum (share ns) ns) by (rewrite (shares_sum_to_one ns Hns); ring).
    rewrite <- lsum_scale, <- lsum_plus. apply lsum_le. intros n Hn.
    destruct (lg_settles n k j (proj2 Hns n Hn)) as [_ U1]. fold d in U1.
    setoid_replace (share ns n * lg n k + d * share ns n) with ((lg n k + d) * share ns n) by ring.
    rewrite (Qmult_comm (share ns n)). apply Qmult_le_compat_r; [ lra | apply Sh; exact Hn ]. }
  unfold shannon. apply Qabs_Qlt_condition. split; lra.
Qed.

(** ONLY THE PROBABILITIES COUNT: the counts c*n_i give the same limit. *)
Theorem shannon_by_frequencies : forall c ns, (0 < c)%nat -> counts ns ->
  same_limit (shannon (map (Nat.mul c) ns)) (shannon ns).
Proof.
  intros c ns Hc Hns. pose proof (whole_pos ns Hns) as HN.
  assert (PN : 0 < qn (whole ns)) by (change 0 with (qn 0); apply qn_lt; exact HN).
  assert (Pc : 0 < qn c) by (change 0 with (qn 0); apply qn_lt; exact Hc).
  assert (W : whole (map (Nat.mul c) ns) = (c * whole ns)%nat).
  { unfold whole. clear. induction ns as [| n ns IH]; [ simpl; lia | ].
    change (list_sum (map (Nat.mul c) (n :: ns))) with (c * n + list_sum (map (Nat.mul c) ns))%nat.
    change (list_sum (n :: ns)) with (n + list_sum ns)%nat. rewrite IH. lia. }
  assert (E : forall k, shannon (map (Nat.mul c) ns) k ==
              lg (c * whole ns) k + (- (1)) * lsum (fun n => share ns n * lg (c * n) k) ns).
  { intro k. unfold shannon. rewrite W, lsum_map.
    rewrite (lsum_ext nat (fun x => share (map (Nat.mul c) ns) (c * x) * lg (c * x) k)
                          (fun n => share ns n * lg (c * n) k)); [ ring | ].
    intros n _. unfold share. rewrite W, !qn_mult. field. split; lra. }
  eapply same_limit_trans; [ apply same_limit_ext; exact E | ].
  eapply same_limit_trans.
  { apply (same_limit_plus (lg (c * whole ns)) (fun k => lg c k + lg (whole ns) k)
             (fun k => - (1) * lsum (fun n => share ns n * lg (c * n) k) ns)
             (fun k => - (1) * lsum (fun n => share ns n * (lg c k + lg n k)) ns)).
    - exact (ms_additive lg lg_is_a_measure c (whole ns) Hc HN).
    - apply same_limit_scale.
      apply (same_limit_lsum nat (share ns) (fun n => lg (c * n)) (fun n k => lg c k + lg n k)).
      intros n Hn. exact (ms_additive lg lg_is_a_measure c n Hc (proj2 Hns n Hn)). }
  apply same_limit_ext. intro k. unfold shannon.
  rewrite (lsum_ext nat (fun n => share ns n * (lg c k + lg n k)) (fun n => lg c k * share ns n + share ns n * lg n k))
    by (intros; ring).
  rewrite lsum_plus, lsum_scale, (shares_sum_to_one ns Hns). ring.
Qed.
