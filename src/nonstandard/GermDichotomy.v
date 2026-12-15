(** * GermDichotomy.v — the price of the question "a unit or a zero divisor"

    Elements: a decidable set of stages S : nat -> bool; a germ; its indicator
    Roles:    cofinite, finite, undecided = the three answers about a set; a unit, a zero divisor = the two
              answers about a germ
    Rules:    a germ is a unit exactly when its zeros stop, and a zero divisor exactly when they do not;
              so "unit or zero divisor" is the question "do the hits of a decidable set stop or not"
    P4:       for every given process of the part the answer is proved and costs nothing: the zeros of delta
              never come, the zeros of the even indicator never stop.  The question about ALL germs is a
              question of depth two ("some stage after which every stage ..."), and its price is exactly
              LPO_omega — one rung above the question "does it happen at some stage", not the halting question.

    For an indicator three things are one: the Frechet filter decides the set; the indicator is a constant
    germ; the indicator is 0 or a unit.  The undecided sets are exactly those whose indicator is neither.

    STATUS: 22 Qed, 0 Admitted, 0 axioms
    Author: Horsocrates | Date: December 2026
*)

From Stdlib Require Import QArith Lqa Lia Arith Bool Cantor.
From ToS Require Import foundation.RoleLimitLadder foundation.QuantifierDepthLadder.
From ToS Require Import nonstandard.GermInfinitesimal nonstandard.GermRing.
From ToS Require nonstandard.UnitZeroDivisorBoundary nonstandard.StandardPart.
Module UZ := UnitZeroDivisorBoundary.
Open Scope nat_scope.

(* ================================================================== *)
(** ** 1. Do the hits stop                                              *)
(* ================================================================== *)

Definition cofinite (S : nat -> bool) : Prop := exists N, forall n, N <= n -> S n = true.
Definition finite (S : nat -> bool) : Prop := exists N, forall n, N <= n -> S n = false.
Definition cofinal (S : nat -> bool) : Prop := forall N, exists n, N <= n /\ S n = true.
Definition undecided (S : nat -> bool) : Prop := cofinal S /\ cofinal (fun n => negb (S n)).

(** Of every decidable set: its hits stop, or there is a hit beyond every stage. *)
Definition HitsStopOrNot : Prop := forall S : nat -> bool, finite S \/ cofinal S.

Section Flows.
  Variable a : nat -> nat -> bool.

  (** "No flow from N on has fired at the place coded by p." *)
  Definition quiet (N p : nat) : bool :=
    negb (Nat.leb N (fst (of_nat p)) && a (fst (of_nat p)) (snd (of_nat p))).

  Lemma quiet_false : forall N p, quiet N p = false -> exists k, N <= k /\ fires a k.
  Proof.
    intros N p H. unfold quiet in H. apply negb_false_iff, andb_true_iff in H. destruct H as [H1 H2].
    exists (fst (of_nat p)). split; [ apply Nat.leb_le; exact H1 | exists (snd (of_nat p)); exact H2 ].
  Qed.

  Lemma quiet_true : forall N, (forall p, quiet N p = true) -> forall k, N <= k -> ~ fires a k.
  Proof.
    intros N H k Hk [m Hm]. specialize (H (to_nat (k, m))). unfold quiet in H. rewrite cancel_of_to in H.
    cbn [fst snd] in H. rewrite Hm in H. apply Nat.leb_le in Hk. rewrite Hk in H. discriminate.
  Qed.
End Flows.

(** The question about one decidable set has the price of the cascade. *)
Theorem hits_stop_or_not_is_LPO_omega : HitsStopOrNot <-> LPO_omega.
Proof.
  split.
  - intros H a. destruct (H (changes (quiet a))) as [[T HT] | HI].
    + left. exists (fst (walk (quiet a) T)). apply quiet_true. exact (the_last_candidate_stands (quiet a) T HT).
    + right. intro N. destruct (proj2 (every_candidate_comes (quiet a) HI N)) as [p Hp].
      exact (quiet_false a N p Hp).
  - intros H S. destruct (H (fun k _ => S k)) as [[N HN] | HI].
    + left. exists N. intros n Hn. destruct (S n) eqn:E; [ | reflexivity ].
      exfalso. apply (HN n Hn). exists 0. exact E.
    + right. intro N. destruct (HI N) as [k [Hk [m Hm]]]. exists k. split; assumption.
Qed.

(** The three answers about a set have the same price. *)
Definition ThreeAnswers : Prop := forall S : nat -> bool, cofinite S \/ finite S \/ undecided S.

Lemma finite_of_complement : forall S, finite (fun n => negb (S n)) -> cofinite S.
Proof. intros S [N H]. exists N. intros n Hn. specialize (H n Hn). apply negb_false_iff in H. exact H. Qed.

Theorem three_answers_are_LPO_omega : ThreeAnswers <-> LPO_omega.
Proof.
  rewrite <- hits_stop_or_not_is_LPO_omega. split.
  - intros H S. destruct (H S) as [[N HN] | [F | [C _]]]; [ | left; exact F | right; exact C ].
    right. intro M. exists (Nat.max N M). split; [ lia | apply HN; lia ].
  - intros H S. destruct (H S) as [F | C]; [ right; left; exact F | ].
    destruct (H (fun n => negb (S n))) as [F | C']; [ left; exact (finite_of_complement S F) | ].
    right; right. split; assumption.
Qed.

(** The three answers exclude each other, and for a given set each of them is proved without a premise. *)
Theorem the_three_answers_exclude_each_other : forall S : nat -> bool,
  ~ (cofinite S /\ finite S) /\ ~ (cofinite S /\ undecided S) /\ ~ (finite S /\ undecided S).
Proof.
  intro S. split; [ | split ].
  - intros [[N HN] [M HM]]. specialize (HN (Nat.max N M) ltac:(lia)). specialize (HM (Nat.max N M) ltac:(lia)). congruence.
  - intros [[N HN] [_ C]]. destruct (C N) as [n [Hn E]]. rewrite (HN n Hn) in E. discriminate.
  - intros [[N HN] [C _]]. destruct (C N) as [n [Hn E]]. rewrite (HN n Hn) in E. discriminate.
Qed.

Theorem given_sets_have_free_answers :
  cofinite (fun _ => true) /\ finite (fun n => Nat.eqb n 0) /\ undecided Nat.even.
Proof.
  split; [ exists 0; reflexivity | split ].
  - exists 1. intros [ | n ] Hn; [ lia | reflexivity ].
  - split; intro N.
    + exists (2 * N). split; [ lia | ]. rewrite Nat.even_mul. reflexivity.
    + exists (S (2 * N)). split; [ lia | ]. rewrite Nat.even_succ, <- Nat.negb_even, Nat.even_mul. reflexivity.
Qed.

(* ================================================================== *)
(** ** 2. A unit or a zero divisor                                      *)
(* ================================================================== *)

Open Scope Q_scope.

Definition UnitOrZeroDivisor : Prop := forall x : GProc, UZ.g_unit x \/ UZ.g_zero_divisor x.

Definition zeros (x : GProc) (n : nat) : bool := Qeq_bool (x n) 0.

Lemma zeros_stop_iff_unit : forall x, finite (zeros x) <-> UZ.g_unit x.
Proof.
  intro x. rewrite UZ.unit_iff_eventually_nonzero. split; intros [N H]; exists N; intros n Hn; specialize (H n Hn).
  - intro E. apply Qeq_bool_iff in E. unfold zeros in H. congruence.
  - unfold zeros. destruct (Qeq_bool (x n) 0) eqn:E; [ | reflexivity ]. exfalso. apply H. apply Qeq_bool_iff. exact E.
Qed.

Lemma zeros_do_not_stop_iff_zero_divisor : forall x, cofinal (zeros x) <-> UZ.g_zero_divisor x.
Proof.
  intro x. rewrite UZ.zero_divisor_iff_cofinal_z. split; intros H N; destruct (H N) as [n [Hn E]]; exists n;
    (split; [ exact Hn | apply Qeq_bool_iff; exact E ]).
Qed.

(** No germ is both, and for the question about all germs the price is LPO_omega. *)
Theorem no_germ_is_both : forall x, ~ (UZ.g_unit x /\ UZ.g_zero_divisor x).
Proof.
  intros x [U Z]. apply zeros_stop_iff_unit in U. apply zeros_do_not_stop_iff_zero_divisor in Z.
  destruct U as [N HN]. destruct (Z N) as [n [Hn E]]. rewrite (HN n Hn) in E. discriminate.
Qed.

Definition hits_to_germ (S : nat -> bool) : GProc := fun n => if S n then 0 else 1.

Lemma zeros_of_hits : forall S n, zeros (hits_to_germ S) n = S n.
Proof. intros S n. unfold zeros, hits_to_germ. destruct (S n); reflexivity. Qed.

Theorem unit_or_zero_divisor_is_LPO_omega : UnitOrZeroDivisor <-> LPO_omega.
Proof.
  rewrite <- hits_stop_or_not_is_LPO_omega. split.
  - intros H S. destruct (H (hits_to_germ S)) as [U | Z].
    + left. apply zeros_stop_iff_unit in U. destruct U as [N HN]. exists N. intros n Hn.
      rewrite <- zeros_of_hits. exact (HN n Hn).
    + right. apply zeros_do_not_stop_iff_zero_divisor in Z. intro N. destruct (Z N) as [n [Hn E]].
      exists n. split; [ exact Hn | rewrite <- zeros_of_hits; exact E ].
  - intros H x. destruct (H (zeros x)) as [F | C].
    + left. apply zeros_stop_iff_unit. exact F.
    + right. apply zeros_do_not_stop_iff_zero_divisor. exact C.
Qed.

(** "The germ is zero, or it differs from zero beyond every stage" has the same price. *)
Theorem zero_or_not_is_LPO_omega :
  (forall x : GProc, geq x (gconst 0) \/ UZ.cofinal_nz x) <-> LPO_omega.
Proof.
  rewrite <- hits_stop_or_not_is_LPO_omega. split.
  - intros H S. destruct (H (fun n => if S n then 1 else 0)) as [[N HN] | C].
    + left. exists N. intros n Hn. specialize (HN n Hn). unfold gconst in HN. cbv beta in HN.
      destruct (S n); [ exfalso; lra | reflexivity ].
    + right. intro N. destruct (C N) as [n [Hn E]]. exists n. split; [ exact Hn | ]. cbv beta in E.
      destruct (S n); [ reflexivity | exfalso; apply E; reflexivity ].
  - intros H x. destruct (H (fun n => negb (zeros x n))) as [[N HN] | C].
    + left. exists N. intros n Hn. specialize (HN n Hn). apply negb_false_iff in HN. apply Qeq_bool_iff. exact HN.
    + right. intro N. destruct (C N) as [n [Hn E]]. exists n. split; [ exact Hn | ]. intro Z.
      apply Qeq_bool_iff in Z. unfold zeros in E. rewrite Z in E. discriminate.
Qed.

(* ================================================================== *)
(** ** 3. Indicators: three readings of one decision                    *)
(* ================================================================== *)

Definition ind (S : nat -> bool) : GProc := fun n => if S n then 1 else 0.

Lemma ind_square : forall S, geq (gmul (ind S) (ind S)) (ind S).
Proof. intro S. apply pointwise_geq. intro n. unfold gmul, ind. destruct (S n); ring. Qed.

(** Every germ equal to its own square is the indicator of a decidable set. *)
Theorem germs_equal_to_their_square_are_indicators : forall x, geq (gmul x x) x -> exists S, geq x (ind S).
Proof.
  intros x [N HN]. exists (fun n => negb (zeros x n)). exists N. intros n Hn. specialize (HN n Hn).
  unfold gmul in HN. unfold ind, zeros. destruct (Qeq_bool (x n) 0) eqn:E; cbn [negb].
  - apply Qeq_bool_iff. exact E.
  - assert (NZ : ~ x n == 0) by (intro Z; apply Qeq_bool_iff in Z; congruence).
    apply (Qmult_inj_r _ _ (x n) NZ). rewrite HN. ring.
Qed.

Lemma ind_rational_iff_decided : forall S, rational_germ (ind S) <-> cofinite S \/ finite S.
Proof.
  intro S. split.
  - intros [q [N HN]]. destruct (S N) eqn:E.
    + left. exists N. intros n Hn. pose proof (HN N (le_n N)) as A. pose proof (HN n Hn) as B. unfold ind, gconst in A, B.
      rewrite E in A. destruct (S n); [ reflexivity | exfalso; lra ].
    + right. exists N. intros n Hn. pose proof (HN N (le_n N)) as A. pose proof (HN n Hn) as B. unfold ind, gconst in A, B.
      rewrite E in A. destruct (S n); [ exfalso; lra | reflexivity ].
  - intros [[N HN] | [N HN]]; [ exists 1 | exists 0 ]; exists N; intros n Hn; unfold ind, gconst;
      rewrite (HN n Hn); reflexivity.
Qed.

Lemma ind_unit_iff_cofinite : forall S, unit_germ (ind S) <-> cofinite S.
Proof.
  intro S. split.
  - intros [y [N HN]]. exists N. intros n Hn. specialize (HN n Hn). unfold gmul, ind, gconst in HN.
    destruct (S n); [ reflexivity | exfalso; lra ].
  - intros [N HN]. exists (gconst 1). exists N. intros n Hn. unfold gmul, ind, gconst. rewrite (HN n Hn). reflexivity.
Qed.

Lemma ind_zero_iff_finite : forall S, geq (ind S) (gconst 0) <-> finite S.
Proof.
  intro S. split; intros [N HN]; exists N; intros n Hn; specialize (HN n Hn); unfold ind, gconst in *.
  - destruct (S n); [ exfalso; lra | reflexivity ].
  - rewrite HN. reflexivity.
Qed.

(** Three readings of one decision: the filter decides the set; the indicator equals a rational number; the
    indicator is zero or a unit. *)
Theorem three_readings_of_a_decided_set : forall S,
  ((cofinite S \/ finite S) <-> rational_germ (ind S)) /\
  ((cofinite S \/ finite S) <-> (unit_germ (ind S) \/ geq (ind S) (gconst 0))).
Proof.
  intro S. split.
  - symmetry. apply ind_rational_iff_decided.
  - rewrite ind_unit_iff_cofinite, ind_zero_iff_finite. reflexivity.
Qed.

(** The undecided sets are exactly those whose indicator and whose complement's indicator are zero divisors
    different from zero: the three forms of Chapter 19.3 come from the root, and lead back to it. *)
Theorem undecided_iff_two_zero_divisors : forall S,
  undecided S <-> (UZ.cofinal_nz (ind S) /\ UZ.g_zero_divisor (ind S)).
Proof.
  intro S. rewrite UZ.zero_divisor_iff_cofinal_z. split.
  - intros [A B]. split; intro N.
    + destruct (A N) as [n [Hn E]]. exists n. split; [ exact Hn | ]. unfold ind. rewrite E. lra.
    + destruct (B N) as [n [Hn E]]. exists n. split; [ exact Hn | ]. unfold ind. apply negb_true_iff in E. rewrite E. reflexivity.
  - intros [A B]. split; intro N.
    + destruct (A N) as [n [Hn E]]. exists n. split; [ exact Hn | ]. unfold ind in E.
      destruct (S n); [ reflexivity | exfalso; apply E; reflexivity ].
    + destruct (B N) as [n [Hn E]]. exists n. split; [ exact Hn | ]. unfold ind in E.
      destruct (S n); [ exfalso; lra | reflexivity ].
Qed.

(** The oscillator has no shadow at all — not only no constant value. *)
Theorem the_oscillator_has_no_shadow : forall S, undecided S -> forall L,
  ~ StandardPart.converges (fun n => if S n then 1 else - (1)) L.
Proof.
  intros S [A B] L H. destruct (H (1 # 2) ltac:(lra)) as [N HN].
  destruct (A N) as [n [Hn E]]. destruct (B N) as [m [Hm F]]. apply negb_true_iff in F.
  pose proof (HN n Hn) as P. pose proof (HN m Hm) as R. cbv beta in P, R. rewrite E in P. rewrite F in R. lra.
Qed.

(** ★ CAPSTONE. *)
Theorem the_boundary_in_the_ring_of_germs :
  (UnitOrZeroDivisor <-> LPO_omega) /\
  (ThreeAnswers <-> LPO_omega) /\
  (forall S, (cofinite S \/ finite S) <-> rational_germ (ind S)) /\
  (UZ.g_unit UZ.delta /\ UZ.g_zero_divisor UZ.even_ind).
Proof.
  split; [ exact unit_or_zero_divisor_is_LPO_omega | split; [ exact three_answers_are_LPO_omega | split ] ].
  - intro S. exact (proj1 (three_readings_of_a_decided_set S)).
  - split; [ exact UZ.delta_is_unit | exact UZ.even_ind_is_zero_divisor ].
Qed.
