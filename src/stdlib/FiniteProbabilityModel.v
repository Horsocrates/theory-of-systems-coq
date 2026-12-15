(** * FiniteProbabilityModel.v — the finite space where the rules of probability are theorems

    WHAT IS PROVED
      Probability.v and ConditionalProbability.v state their results over an abstract P with the rules
      taken as hypotheses (P >= 0, P(A and B) <= P(A), P(A) + P(not A) = 1, additivity, ...).  Here the
      model the chapter speaks of is built: a finite list of outcomes with non-negative rational weights
      whose sum is 1; an event is a yes/no function on outcomes; its probability is the sum of the
      weights of the outcomes that pass.  In this model every one of those hypotheses is proved, so the
      theorems of both files hold of it without premises:
        conjunction_rule         P(A and B) <= P(A), and the inequality is strict exactly when some
                                 outcome of positive weight is in A and not in B
        bayes_in_the_model       P(H|E) = P(E|H) P(H) / P(E)
        base_rate_in_the_model   P(H|E) = P(E|H) with P(H and E) <> 0 gives P(H) = P(E)
        inclusion_exclusion, total_probability_in_the_model, complement_in_the_model
      A random variable is a function on the list of outcomes; its law is the list of (value, weight)
      of ChebyshevLLN.v, and the two ways to take the mean agree [mean_by_law].

    E/R/R
      Rules    the sum over the outcomes that pass; normalisation of the weights
      Roles    "event", "probability", "random variable", "law": roles over one finite list
      Elements the list of outcomes and their rational weights
      P4       everything is a finite rational sum; no completed space stands behind it

    STATUS: 25 Qed, 0 Admitted, 0 axioms
    Author: Horsocrates (audit of the tome, Part XVII) | Date: December 2026 *)

From Stdlib Require Import PeanoNat ZArith QArith Lqa Lia List Bool Setoid Morphisms.
From ToS Require Import stdlib.FiniteSums.
From ToS Require Import Probability.
From ToS Require stdlib.ConditionalProbability.
From ToS Require stdlib.ChebyshevLLN.
Import ListNotations.
Open Scope Q_scope.

Section Model.

Variable O : Type.
Variable space : list O.
Variable w : O -> Q.
Hypothesis w_nonneg : forall o, In o space -> 0 <= w o.
Hypothesis w_total : lsum w space == 1.

Definition event : Type := O -> bool.
Definition prob (A : event) : Q := lsum w (filter A space).
Definition e_all : event := fun _ => true.
Definition e_and (A B : event) : event := fun o => A o && B o.
Definition e_or (A B : event) : event := fun o => A o || B o.
Definition e_not (A : event) : event := fun o => negb (A o).

Lemma prob_sum : forall A, prob A == lsum (fun o => if A o then w o else 0) space.
Proof. intro A. apply lsum_filter. Qed.

Lemma prob_same : forall A B : event, (forall o, In o space -> A o = B o) -> prob A == prob B.
Proof. intros A B H. rewrite !prob_sum. apply lsum_ext. intros o Ho. rewrite (H o Ho). reflexivity. Qed.

Lemma prob_monotone : forall A B : event, (forall o, In o space -> A o = true -> B o = true) -> prob A <= prob B.
Proof.
  intros A B H. rewrite !prob_sum. apply lsum_le. intros o Ho.
  destruct (A o) eqn:E; [ rewrite (H o Ho E); apply Qle_refl | ].
  destruct (B o); [ apply w_nonneg; exact Ho | apply Qle_refl ].
Qed.

(** THE RULES, each proved. *)
Lemma prob_nonneg : forall A, 0 <= prob A.
Proof. intro A. apply lsum_nonneg. intros o Ho. apply filter_In in Ho. apply w_nonneg. exact (proj1 Ho). Qed.

Lemma prob_all : prob e_all == 1.
Proof. rewrite prob_sum. exact w_total. Qed.

Lemma prob_le_one : forall A, prob A <= 1.
Proof. intro A. rewrite <- prob_all. apply prob_monotone. reflexivity. Qed.

Lemma prob_and_comm : forall A B, prob (e_and A B) == prob (e_and B A).
Proof. intros A B. apply prob_same. intros o _. apply andb_comm. Qed.

(** THE CONJUNCTION RULE. *)
Theorem conjunction_rule : forall A B, prob (e_and A B) <= prob A.
Proof. intros A B. apply prob_monotone. intros o _ H. apply andb_true_iff in H. exact (proj1 H). Qed.

Lemma conjunction_rule_right : forall A B, prob (e_and A B) <= prob B.
Proof. intros A B. rewrite prob_and_comm. apply conjunction_rule. Qed.

Theorem inclusion_exclusion : forall A B, prob (e_or A B) + prob (e_and A B) == prob A + prob B.
Proof.
  intros A B. rewrite !prob_sum, <- !lsum_plus. apply lsum_ext. intros o _. unfold e_or, e_and.
  destruct (A o); destruct (B o); simpl; ring.
Qed.

Lemma prob_additive : forall A B, prob (e_and A B) == 0 -> prob (e_or A B) == prob A + prob B.
Proof. intros A B H. pose proof (inclusion_exclusion A B). lra. Qed.

Theorem complement_in_the_model : forall A, prob A + prob (e_not A) == 1.
Proof. intro A. unfold prob, e_not. rewrite lsum_filter_split. exact w_total. Qed.

Lemma prob_parts_disjoint : forall A B, prob (e_and (e_and A B) (e_and A (e_not B))) == 0.
Proof.
  intros A B. rewrite prob_sum, (lsum_ext _ _ (fun _ => 0)); [ apply lsum_zero | ].
  intros o _. unfold e_and, e_not. destruct (A o); destruct (B o); reflexivity.
Qed.

Lemma prob_parts_union : forall A B, prob (e_or (e_and A B) (e_and A (e_not B))) == prob A.
Proof.
  intros A B. apply prob_same. intros o _. unfold e_or, e_and, e_not. destruct (A o); destruct (B o); reflexivity.
Qed.

Theorem total_probability_in_the_model : forall A B,
  prob A == prob (e_and A B) + prob (e_and A (e_not B)).
Proof.
  exact (ConditionalProbability.total_probability event prob e_and e_not e_or
           prob_additive prob_parts_disjoint prob_parts_union).
Qed.

(** WHEN THE CONJUNCTION IS LESS PROBABLE: some outcome of positive weight passes A and not B. *)
Theorem conjunction_is_strict_iff : forall A B,
  prob (e_and A B) < prob A <-> exists o, In o space /\ 0 < w o /\ A o = true /\ B o = false.
Proof.
  intros A B. pose proof (total_probability_in_the_model A B) as T. split.
  - intro H. assert (Hp : 0 < prob (e_and A (e_not B))) by lra.
    destruct (existsb (fun o => negb (Qle_bool (w o) 0) && (A o && negb (B o))) space) eqn:E.
    + apply existsb_exists in E. destruct E as [o [Ho E]]. apply andb_true_iff in E. destruct E as [E1 E2].
      apply andb_true_iff in E2. destruct E2 as [E2 E3]. exists o. split; [ exact Ho | ].
      split; [ | split; [ exact E2 | apply negb_true_iff; exact E3 ] ].
      apply Qnot_le_lt. intro K. apply Qle_bool_iff in K. rewrite K in E1. discriminate.
    + exfalso. assert (Z : prob (e_and A (e_not B)) == 0).
      { rewrite prob_sum, (lsum_ext _ _ (fun _ => 0)); [ apply lsum_zero | ]. intros o Ho.
        assert (K : (negb (Qle_bool (w o) 0) && (A o && negb (B o)))%bool = false).
        { destruct (negb (Qle_bool (w o) 0) && (A o && negb (B o)))%bool eqn:K; [ | reflexivity ].
          rewrite <- E. symmetry. apply existsb_exists. exists o. split; assumption. }
        unfold e_and, e_not. destruct (A o); destruct (B o); simpl in *; try reflexivity.
        rewrite andb_true_r in K. apply negb_false_iff, Qle_bool_iff in K.
        apply Qle_antisym; [ exact K | apply w_nonneg; exact Ho ]. }
      lra.
  - intros [o [Ho [Hw [HA HB]]]].
    assert (Hp : w o <= prob (e_and A (e_not B))).
    { unfold prob. apply (lsum_term_le O w).
      - intros x Hx. apply filter_In in Hx. apply w_nonneg. exact (proj1 Hx).
      - apply filter_In. split; [ exact Ho | ]. unfold e_and, e_not. rewrite HA, HB. reflexivity. }
    lra.
Qed.

(** Conditional probability is the one of Probability.v taken on this P. *)
Definition given (A B : event) (HB : ~ prob B == 0) : Q := cond_prob event prob e_and A B HB.

Theorem given_in_unit : forall A B HB, 0 <= given A B HB /\ given A B HB <= 1.
Proof.
  intros A B HB. split.
  - apply (cond_prob_nonneg event prob e_and prob_nonneg).
  - apply (cond_prob_le_one event prob e_and prob_nonneg conjunction_rule_right).
Qed.

(** BAYES in the model. *)
Theorem bayes_in_the_model : forall H E (HE : ~ prob E == 0) (HH : ~ prob H == 0),
  given H E HE == given E H HH * prob H / prob E.
Proof. exact (bayes_rule event prob e_and prob_and_comm). Qed.

Theorem base_rate_in_the_model : forall H E (HE : ~ prob E == 0) (HH : ~ prob H == 0),
  ~ prob (e_and H E) == 0 -> given H E HE == given E H HH -> prob H == prob E.
Proof. exact (base_rate_fallacy_detected event prob e_and prob_nonneg prob_and_comm). Qed.

(** New evidence narrows the list of outcomes: conditioning is the same model on the outcomes that
    pass E, with the weights divided by their sum. *)
Theorem conditioning_is_a_model : forall E (HE : ~ prob E == 0),
  lsum (fun o => w o / prob E) (filter E space) == 1 /\
  (forall o, In o (filter E space) -> 0 <= w o / prob E) /\
  (forall A, lsum (fun o => w o / prob E) (filter A (filter E space)) == given A E HE).
Proof.
  intros E HE.
  assert (Hpos : 0 < prob E) by (pose proof (prob_nonneg E); destruct (Qle_lt_or_eq _ _ H); [ assumption | exfalso; apply HE; symmetry; assumption ]).
  split; [ | split ].
  - unfold Qdiv. rewrite lsum_scale_r. fold (prob E). field. exact HE.
  - intros o Ho. apply filter_In in Ho. apply Qle_shift_div_l; [ exact Hpos | ].
    rewrite Qmult_0_l. apply w_nonneg. exact (proj1 Ho).
  - intro A. unfold given, cond_prob, Qdiv. rewrite lsum_scale_r. apply Qmult_comp; [ | reflexivity ].
    unfold prob. rewrite !lsum_filter. apply lsum_ext. intros o _. unfold e_and.
    destruct (A o); destruct (E o); reflexivity.
Qed.

(** A random variable and its law: the mean over the outcomes is the mean over the law. *)
Definition mean_of (X : O -> Q) : Q := lsum (fun o => X o * w o) space.
Definition law_of (X : O -> Q) : ChebyshevLLN.dist := map (fun o => (X o, w o)) space.

Theorem mean_by_law : forall X, ChebyshevLLN.expect (law_of X) == mean_of X /\ ChebyshevLLN.total_w (law_of X) == 1.
Proof.
  intro X. unfold law_of, mean_of.
  assert (E : forall l, ChebyshevLLN.expect (map (fun o => (X o, w o)) l) == lsum (fun o => X o * w o) l).
  { induction l as [| o l IH]; simpl; [ reflexivity | rewrite IH; reflexivity ]. }
  assert (T : forall l, ChebyshevLLN.total_w (map (fun o => (X o, w o)) l) == lsum w l).
  { induction l as [| o l IH]; simpl; [ reflexivity | rewrite IH; reflexivity ]. }
  split; [ apply E | rewrite T; exact w_total ].
Qed.

Lemma mean_plus : forall X Y, mean_of (fun o => X o + Y o) == mean_of X + mean_of Y.
Proof. intros X Y. unfold mean_of. rewrite <- lsum_plus. apply lsum_ext. intros. ring. Qed.

(** The probability of an event is the mean of its indicator. *)
Lemma prob_is_mean_of_indicator : forall A, prob A == mean_of (fun o => if A o then 1 else 0).
Proof. intro A. rewrite prob_sum. apply lsum_ext. intros o _. destruct (A o); ring. Qed.

End Model.

(** The uniform model on a non-empty list: probability is the share of the outcomes that pass. *)
Definition uniform_weight {O : Type} (space : list O) (_ : O) : Q := 1 / inject_Z (Z.of_nat (length space)).

Lemma length_positive : forall (O : Type) (l : list O), l <> [] -> 0 < inject_Z (Z.of_nat (length l)).
Proof.
  intros O [| x l] H; [ contradiction | ]. change 0 with (inject_Z 0). rewrite <- Zlt_Qlt. cbn [length]. lia.
Qed.

Theorem uniform_model : forall (O : Type) (space : list O), space <> [] ->
  (forall o, In o space -> 0 <= uniform_weight space o) /\ lsum (uniform_weight space) space == 1 /\
  forall A, prob O space (uniform_weight space) A ==
            inject_Z (Z.of_nat (length (filter A space))) / inject_Z (Z.of_nat (length space)).
Proof.
  intros O space H. pose proof (length_positive O space H) as Hp.
  assert (Hn : ~ inject_Z (Z.of_nat (length space)) == 0) by lra. split; [ | split ].
  - intros o _. unfold uniform_weight. apply Qle_shift_div_l; [ exact Hp | lra ].
  - unfold uniform_weight. rewrite lsum_const. field. exact Hn.
  - intro A. unfold prob, uniform_weight. rewrite lsum_const. field. exact Hn.
Qed.
