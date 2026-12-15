(** * IndependentTrials.v — repeated trials and the weak law of large numbers, with its stage computed

    WHAT IS PROVED
      The space of n independent trials is built from one finite space: its outcomes are the lists of n
      outcomes, the weight of a list is the product of the weights.  In it
        - the sum of the weights is 1 for every n                         [trials_total]
        - an event of the first trial and an event of the others are independent — a theorem about this
          space, not a premise; so after any past the probability of the next outcome is the same
                                                                          [past_does_not_matter]
        - the mean of the sum is n*mu and its mean square deviation is n*sigma^2
                                                                          [sum_mean, sum_variance]
        - P(|S_n/n - mu| >= eps) <= sigma^2 / (n eps^2)                   [deviation_bound]
      and from this the WEAK LAW OF LARGE NUMBERS: for every eps and delta the number of trials from
      which the probability of a deviation is at most delta is given by a formula
                                                                          [weak_law_of_large_numbers].
      No infinite product of spaces is used: for each n the space is a finite list.

    E/R/R
      Rules    the product of weights; the bound of Chebyshev (ChebyshevLLN.v)
      Roles    "mean", "deviation": roles of a function on lists of outcomes
      Elements the lists of n outcomes and their rational weights, for each n
      P4       the law speaks of a process of finite spaces and gives the stage for each accuracy; a
               statement about one infinite run of trials (the strong law) is not made here

    STATUS: 20 Qed, 0 Admitted, 0 axioms
    Author: Horsocrates (audit of the tome, Part XVII) | Date: December 2026 *)

From Stdlib Require Import PeanoNat ZArith QArith Qabs Qround Lqa Lia List Bool Setoid Morphisms.
From ToS Require Import stdlib.FiniteSums.
From ToS Require Import stdlib.FiniteProbabilityModel.
From ToS Require Import stdlib.ChebyshevLLN.
Import ListNotations.
Open Scope Q_scope.

Definition qn (n : nat) : Q := inject_Z (Z.of_nat n).

Lemma qn_S : forall n, qn (S n) == 1 + qn n.
Proof. intro n. unfold qn. rewrite Nat2Z.inj_succ, <- Z.add_1_l, inject_Z_plus. reflexivity. Qed.

Lemma qn_pos : forall n, (0 < n)%nat -> 0 < qn n.
Proof. intros n H. unfold qn. change 0 with (inject_Z 0). rewrite <- Zlt_Qlt. lia. Qed.

Section Trials.

Variable Out : Type.
Variable space : list Out.
Variable w : Out -> Q.
Hypothesis w_nonneg : forall o, In o space -> 0 <= w o.
Hypothesis w_total : lsum w space == 1.

(** The lists of n outcomes and the weight of a list. *)
Fixpoint trials (n : nat) : list (list Out) :=
  match n with
  | O => [[]]
  | S m => flat_map (fun o => map (cons o) (trials m)) space
  end.

Fixpoint weight (s : list Out) : Q := match s with [] => 1 | o :: r => w o * weight r end.

(** One step: the sum over the lists of n+1 outcomes is the sum over the first and over the rest. *)
Lemma trials_step : forall n (F : list Out -> Q),
  lsum F (trials (S n)) == lsum (fun o => lsum (fun s => F (o :: s)) (trials n)) space.
Proof.
  intros n F. cbn [trials]. rewrite lsum_flat_map. apply lsum_ext. intros o _. apply lsum_map.
Qed.

Lemma weight_nonneg : forall n s, In s (trials n) -> 0 <= weight s.
Proof.
  induction n as [| n IH]; intros s Hs.
  - destruct Hs as [<- | []]. simpl. lra.
  - cbn [trials] in Hs. apply in_flat_map in Hs. destruct Hs as [o [Ho Hs]].
    apply in_map_iff in Hs. destruct Hs as [r [<- Hr]]. simpl.
    apply Qmult_le_0_compat; [ apply w_nonneg; exact Ho | apply IH; exact Hr ].
Qed.

Lemma trials_length : forall n s, In s (trials n) -> length s = n.
Proof.
  induction n as [| n IH]; intros s Hs.
  - destruct Hs as [<- | []]. reflexivity.
  - cbn [trials] in Hs. apply in_flat_map in Hs. destruct Hs as [o [Ho Hs]].
    apply in_map_iff in Hs. destruct Hs as [r [<- Hr]]. simpl. f_equal. apply IH. exact Hr.
Qed.

(** The product of a value of the first trial and a value of the others. *)
Lemma trials_product : forall n (f : Out -> Q) (F : list Out -> Q),
  lsum (fun s => match s with [] => 0 | o :: r => (w o * f o) * (weight r * F r) end) (trials (S n)) ==
  lsum (fun o => w o * f o) space * lsum (fun r => weight r * F r) (trials n).
Proof.
  intros n f F. rewrite trials_step, <- lsum_scale_r. apply lsum_ext. intros o _. apply lsum_scale.
Qed.

Theorem trials_total : forall n, lsum weight (trials n) == 1.
Proof.
  induction n as [| n IH]; [ simpl; ring | ].
  rewrite trials_step.
  rewrite (lsum_ext _ _ w); [ exact w_total | ]. intros o _. simpl. rewrite lsum_scale, IH. ring.
Qed.

(** The space of n trials is again a finite model: its probability. *)
Definition prob_n (n : nat) (A : list Out -> bool) : Q := prob (list Out) (trials n) weight A.

Definition first_is (A : Out -> bool) (s : list Out) : bool := match s with [] => false | o :: _ => A o end.
Definition rest_is (B : list Out -> bool) (s : list Out) : bool := match s with [] => false | _ :: r => B r end.

(** INDEPENDENCE of the first trial and the rest is a theorem of this space. *)
Theorem trials_are_independent : forall n A B,
  prob_n (S n) (fun s => first_is A s && rest_is B s) == prob Out space w A * prob_n n B.
Proof.
  intros n A B. unfold prob_n. rewrite !prob_sum. rewrite trials_step, <- lsum_scale_r.
  apply lsum_ext. intros o _. cbn [first_is rest_is weight].
  destruct (A o); cbn [andb].
  - rewrite <- lsum_scale. apply lsum_ext. intros r _. destruct (B r); ring.
  - rewrite lsum_zero. ring.
Qed.

Lemma rest_alone : forall n B, prob_n (S n) (rest_is B) == prob_n n B.
Proof.
  intros n B. rewrite <- (Qmult_1_l (prob_n n B)), <- (prob_all Out space w w_total).
  rewrite <- trials_are_independent. unfold prob_n. apply prob_same. intros [| o r] _; reflexivity.
Qed.

(** AFTER ANY PAST the next outcome has the probability it had: the gambler's error is to deny this. *)
Theorem past_does_not_matter : forall n A B, ~ prob_n n B == 0 ->
  prob_n (S n) (fun s => first_is A s && rest_is B s) / prob_n (S n) (rest_is B) == prob Out space w A.
Proof. intros n A B H. rewrite trials_are_independent, rest_alone. field. exact H. Qed.

(* ===================================================================== *)
(*  The sum of the values of n trials                                      *)
(* ===================================================================== *)

Variable X : Out -> Q.

Definition mu : Q := mean_of Out space w X.
Definition sigma2 : Q := lsum (fun o => ((X o - mu) * (X o - mu)) * w o) space.

Fixpoint total (s : list Out) : Q := match s with [] => 0 | o :: r => X o + total r end.

Lemma centred_mean : lsum (fun o => (X o - mu) * w o) space == 0.
Proof.
  rewrite (lsum_ext _ _ (fun o => X o * w o - mu * w o)) by (intros; ring).
  rewrite lsum_minus, lsum_scale, w_total. unfold mu, mean_of. ring.
Qed.

Theorem sum_mean : forall n, lsum (fun s => (total s - qn n * mu) * weight s) (trials n) == 0.
Proof.
  induction n as [| n IH]; [ simpl; unfold qn; simpl; ring | ].
  rewrite trials_step.
  rewrite (lsum_ext _ _ (fun o => (X o - mu) * w o)); [ exact centred_mean | ].
  intros o _. cbn [total weight].
  rewrite (lsum_ext _ _ (fun r => ((X o - mu) * w o) * weight r + w o * ((total r - qn n * mu) * weight r)))
    by (intros r _; rewrite qn_S; ring).
  rewrite lsum_plus, !lsum_scale, IH, trials_total. ring.
Qed.

Theorem sum_variance : forall n,
  lsum (fun s => ((total s - qn n * mu) * (total s - qn n * mu)) * weight s) (trials n) == qn n * sigma2.
Proof.
  induction n as [| n IH]; [ simpl; unfold qn; simpl; ring | ].
  rewrite trials_step.
  rewrite (lsum_ext _ _ (fun o => ((X o - mu) * (X o - mu)) * w o + (qn n * sigma2) * w o)).
  - rewrite lsum_plus, lsum_scale, w_total, qn_S. fold sigma2. ring.
  - intros o _. cbn [total weight].
    rewrite (lsum_ext _ _ (fun r => (((X o - mu) * (X o - mu)) * w o) * weight r
        + ((2 * (X o - mu) * w o) * ((total r - qn n * mu) * weight r)
        + w o * (((total r - qn n * mu) * (total r - qn n * mu)) * weight r))))
      by (intros r _; rewrite qn_S; ring).
    rewrite !lsum_plus, !lsum_scale, IH, sum_mean, trials_total. ring.
Qed.

(** The law of the sum as a list of (value, weight), the form in which Chebyshev is stated. *)
Definition sum_law (n : nat) : dist := map (fun s => (total s, weight s)) (trials n).

Lemma tail_of_law : forall a m l,
  tail_w a (sqdev m (map (fun s => (total s, weight s)) l)) ==
  lsum weight (filter (fun s => Qle_bool a ((total s - m) * (total s - m))) l).
Proof.
  intros a m l. induction l as [| s l IH]; simpl; [ reflexivity | ].
  unfold sq at 1. destruct (Qle_bool a ((total s - m) * (total s - m))); simpl; rewrite IH; reflexivity.
Qed.

Lemma expect_of_law : forall m l,
  expect (sqdev m (map (fun s => (total s, weight s)) l)) ==
  lsum (fun s => ((total s - m) * (total s - m)) * weight s) l.
Proof.
  intros m l. induction l as [| s l IH]; simpl; [ reflexivity | rewrite IH; unfold sq; reflexivity ].
Qed.

(** "The mean of the n values differs from mu by at least eps." *)
Definition deviates (n : nat) (eps : Q) (s : list Out) : bool := Qle_bool eps (Qabs (total s / qn n - mu)).

Lemma Qabs_le_sq : forall a b, 0 < a -> a <= Qabs b -> a * a <= b * b.
Proof.
  intros a b Ha H. revert H. apply Qabs_case; intros Hb H; [ nra | nra ].
Qed.

Lemma deviates_sq : forall n eps s, (0 < n)%nat -> 0 < eps -> deviates n eps s = true ->
  Qle_bool (sq (qn n * eps)) ((total s - qn n * mu) * (total s - qn n * mu)) = true.
Proof.
  intros n eps s Hn He H. apply Qle_bool_iff. unfold deviates in H. apply Qle_bool_iff in H.
  apply Qabs_le_sq in H; [ | exact He ]. pose proof (qn_pos n Hn) as Hq.
  assert (E : (total s - qn n * mu) * (total s - qn n * mu) ==
              (qn n * qn n) * ((total s / qn n - mu) * (total s / qn n - mu))) by (field; lra).
  rewrite E. unfold sq. setoid_replace (qn n * eps * (qn n * eps)) with ((qn n * qn n) * (eps * eps)) by ring.
  rewrite !(Qmult_comm (qn n * qn n)). apply Qmult_le_compat_r; [ exact H | nra ].
Qed.

(** THE BOUND for n trials: exactly [cheb_bound] of ChebyshevLLN.v. *)
Theorem deviation_bound : forall n eps, (0 < n)%nat -> 0 < eps ->
  prob_n n (deviates n eps) <= cheb_bound sigma2 eps n.
Proof.
  intros n eps Hn He. pose proof (qn_pos n Hn) as Hq.
  assert (Hw : Forall (fun p : Q * Q => 0 <= snd p) (sum_law n)).
  { apply Forall_forall. intros p Hp. unfold sum_law in Hp. apply in_map_iff in Hp.
    destruct Hp as [s [<- Hs]]. simpl. apply (weight_nonneg n). exact Hs. }
  assert (Hne : 0 < qn n * eps) by nra.
  pose proof (chebyshev (sum_law n) (qn n * mu) (qn n * eps) Hw Hne) as C.
  unfold sum_law in C. rewrite tail_of_law, expect_of_law, sum_variance in C.
  set (T := lsum weight (filter (fun s => Qle_bool (sq (qn n * eps))
              ((total s - qn n * mu) * (total s - qn n * mu))) (trials n))) in *.
  assert (Hle : prob_n n (deviates n eps) <= T).
  { unfold prob_n, T. change (lsum weight (filter ?f (trials n))) with (prob (list Out) (trials n) weight f).
    apply prob_monotone; [ exact (weight_nonneg n) | ]. intros s _ H. apply deviates_sq; assumption. }
  apply Qle_trans with T; [ exact Hle | ]. unfold cheb_bound. fold (qn n).
  apply Qle_shift_div_l; [ unfold sq; nra | ].
  apply Qmult_le_l with (qn n); [ exact Hq | ].
  setoid_replace (qn n * (T * (qn n * sq eps))) with (sq (qn n * eps) * T) by (unfold sq; ring).
  exact C.
Qed.

(** The number of trials that is enough for eps and delta. *)
Definition enough (eps delta : Q) : nat := S (Z.to_nat (Qceiling (sigma2 / (delta * sq eps)))).

Lemma sigma2_nonneg : 0 <= sigma2.
Proof.
  unfold sigma2. apply lsum_nonneg. intros o Ho. apply Qmult_le_0_compat; [ apply Qsq_nonneg_l | apply w_nonneg; exact Ho ].
Qed.

(** THE WEAK LAW OF LARGE NUMBERS, the stage being computed from eps and delta. *)
Theorem weak_law_of_large_numbers : forall eps delta, 0 < eps -> 0 < delta ->
  forall n, (enough eps delta <= n)%nat -> prob_n n (deviates n eps) <= delta.
Proof.
  intros eps delta He Hd n Hn. unfold enough in Hn.
  assert (H0 : (0 < n)%nat) by lia. pose proof (qn_pos n H0) as Hq.
  apply Qle_trans with (cheb_bound sigma2 eps n); [ apply deviation_bound; assumption | ].
  unfold cheb_bound. fold (qn n). assert (Hs : 0 < sq eps) by (unfold sq; nra).
  apply Qle_shift_div_r; [ nra | ].
  assert (Hbig : sigma2 / (delta * sq eps) <= qn n).
  { apply Qle_trans with (inject_Z (Qceiling (sigma2 / (delta * sq eps)))); [ apply Qle_ceiling | ].
    unfold qn. rewrite <- Zle_Qle. lia. }
  assert (E : sigma2 == (sigma2 / (delta * sq eps)) * (delta * sq eps)) by (field; split; lra).
  rewrite E. setoid_replace (delta * (qn n * sq eps)) with (qn n * (delta * sq eps)) by ring.
  apply Qmult_le_compat_r; [ exact Hbig | nra ].
Qed.

End Trials.
