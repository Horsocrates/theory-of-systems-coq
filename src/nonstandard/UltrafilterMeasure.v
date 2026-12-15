(** * UltrafilterMeasure.v — what an ultrafilter is, which of them are given, and what a free one costs

    Elements: decidable sets of stages S : nat -> bool; a rule m that answers "large" or "not large"
    Roles:    an ultrafilter = a two-valued measure; a principal one = "look at the stage k"; a free one =
              a rule that calls every finite set small
    Rules:    "respects complement and is monotone" is less than an ultrafilter: the majority of three
              stages does both and is not closed under intersection; additivity is the missing rule
    P4:       two-valued measures are given in plenty — every principal one is a finite look at one stage.
              The role-limit side begins with "free": a free measure reads no finite beginning of a set, and
              it decides of every thread whether it never fires (WLPO).  No such rule is asserted here:
              it stands as a premise.

    From every free measure another one is built that gives the opposite answer about the even stages, so no
    free measure is distinguished by its answers.

    STATUS: 25 Qed, 0 Admitted, 0 axioms
    Author: Horsocrates | Date: December 2026
*)

From Stdlib Require Import Arith Lia Bool.
From ToS Require Import foundation.RoleLimitLadder foundation.TowerOfFloors.
From ToS Require Import nonstandard.GermDichotomy.
From ToS Require nonstandard.SeedMeasureBridge.
Open Scope nat_scope.

Definition rule := (nat -> bool) -> bool.

Definition subset (S T : nat -> bool) : Prop := forall n, S n = true -> T n = true.
Definition meet (S T : nat -> bool) : nat -> bool := fun n => S n && T n.
Definition join (S T : nat -> bool) : nat -> bool := fun n => S n || T n.
Definition compl (S : nat -> bool) : nat -> bool := fun n => negb (S n).
Definition all : nat -> bool := fun _ => true.
Definition none : nat -> bool := fun _ => false.

(** The large sets of an ultrafilter. *)
Definition ultrafilter (m : rule) : Prop :=
  m all = true /\ m none = false /\
  (forall S T, subset S T -> m S = true -> m T = true) /\
  (forall S T, m S = true -> m T = true -> m (meet S T) = true) /\
  (forall S, m S = true \/ m (compl S) = true).

Definition weight (b : bool) : nat := if b then 1 else 0.

(** A two-valued measure: the whole has weight 1, and weights of disjoint sets add up. *)
Definition two_valued_measure (m : rule) : Prop :=
  m all = true /\
  (forall S T, (forall n, S n = T n) -> m S = m T) /\
  (forall S T, (forall n, S n && T n = false) -> weight (m (join S T)) = weight (m S) + weight (m T)).

(** A rule is free when every finite set is small. *)
Definition free (m : rule) : Prop := forall S, finite S -> m S = false.

(* ================================================================== *)
(** ** 1. One object in two descriptions                                *)
(* ================================================================== *)

Section Ultra.
  Variable m : rule.
  Hypothesis U : ultrafilter m.

  Lemma uf_mono : forall S T, subset S T -> m S = true -> m T = true.
  Proof. exact (proj1 (proj2 (proj2 U))). Qed.

  Lemma uf_meet : forall S T, m S = true -> m T = true -> m (meet S T) = true.
  Proof. exact (proj1 (proj2 (proj2 (proj2 U)))). Qed.

  Lemma uf_ext : forall S T, (forall n, S n = T n) -> m S = m T.
  Proof.
    intros S T H. destruct (m S) eqn:E; destruct (m T) eqn:F; try reflexivity.
    - rewrite (uf_mono S T ltac:(intros n K; rewrite <- H; exact K) E) in F. discriminate.
    - rewrite (uf_mono T S ltac:(intros n K; rewrite H; exact K) F) in E. discriminate.
  Qed.

  (** The two answers about a set and its complement are opposite. *)
  Lemma uf_compl : forall S, m (compl S) = negb (m S).
  Proof.
    intro S. destruct (m S) eqn:E; cbn [negb].
    - destruct (m (compl S)) eqn:F; [ | reflexivity ].
      pose proof (uf_meet _ _ E F) as K. rewrite (uf_ext (meet S (compl S)) none) in K.
      + rewrite (proj1 (proj2 U)) in K. discriminate.
      + intro n. unfold meet, compl, none. destruct (S n); reflexivity.
    - destruct (proj2 (proj2 (proj2 (proj2 U))) S) as [K | K]; [ congruence | exact K ].
  Qed.

  Lemma uf_join : forall S T, m (join S T) = m S || m T.
  Proof.
    intros S T. destruct (m S) eqn:E; cbn [orb].
    - apply (uf_mono S); [ intros n K; unfold join; rewrite K; reflexivity | exact E ].
    - destruct (m T) eqn:F.
      + apply (uf_mono T); [ intros n K; unfold join; rewrite K; apply orb_true_r | exact F ].
      + destruct (m (join S T)) eqn:G; [ | reflexivity ]. exfalso.
        assert (A : m (compl S) = true) by (rewrite uf_compl, E; reflexivity).
        assert (B : m (compl T) = true) by (rewrite uf_compl, F; reflexivity).
        pose proof (uf_meet _ _ G (uf_meet _ _ A B)) as K.
        rewrite (uf_ext _ none) in K; [ rewrite (proj1 (proj2 U)) in K; discriminate | ].
        intro n. unfold meet, join, compl, none. destruct (S n), (T n); reflexivity.
  Qed.

  Lemma ultrafilter_is_a_measure : two_valued_measure m.
  Proof.
    split; [ exact (proj1 U) | split; [ exact uf_ext | ] ]. intros S T D. rewrite uf_join.
    destruct (m S) eqn:E; destruct (m T) eqn:F; try reflexivity. exfalso.
    pose proof (uf_meet _ _ E F) as K. rewrite (uf_ext (meet S T) none D) in K.
    rewrite (proj1 (proj2 U)) in K. discriminate.
  Qed.
End Ultra.

Lemma measure_is_an_ultrafilter : forall m, two_valued_measure m -> ultrafilter m.
Proof.
  intros m [A [X D]].
  assert (Z : m none = false).
  { pose proof (D none none ltac:(reflexivity)) as H. rewrite (X (join none none) none ltac:(reflexivity)) in H.
    destruct (m none); [ cbn in H; discriminate | reflexivity ]. }
  assert (C : forall S, weight (m S) + weight (m (compl S)) = 1).
  { intro S. rewrite <- D; [ | intro n; unfold compl; destruct (S n); reflexivity ].
    rewrite (X (join S (compl S)) all); [ rewrite A; reflexivity | ].
    intro n. unfold join, compl, all. destruct (S n); reflexivity. }
  assert (M : forall S T, subset S T -> m S = true -> m T = true).
  { intros S T H E. pose proof (D S (meet T (compl S))) as K.
    rewrite (X (join S (meet T (compl S))) T) in K.
    - rewrite E in K. assert (Y : forall n, S n && meet T (compl S) n = false).
      { intro n. unfold meet, compl. destruct (S n), (T n); reflexivity. }
      specialize (K Y). destruct (m T); [ reflexivity | ]. cbn in K. discriminate.
    - intro n. unfold join, meet, compl. specialize (H n). destruct (S n) eqn:F; cbn.
      + symmetry. apply H. reflexivity.
      + apply andb_true_r. }
  split; [ exact A | split; [ exact Z | split; [ exact M | split ] ] ].
  - intros S T E F. destruct (m (meet S T)) eqn:G; [ reflexivity | exfalso ].
    (* S is the meet together with S outside T; the second part is small because T is large *)
    pose proof (D (meet S T) (meet S (compl T))
      ltac:(intro n; unfold meet, compl; destruct (S n), (T n); reflexivity)) as K.
    rewrite (X (join (meet S T) (meet S (compl T))) S) in K
      by (intro n; unfold join, meet, compl; destruct (S n), (T n); reflexivity).
    rewrite E, G in K. cbn [weight plus] in K.
    assert (L : m (meet S (compl T)) = true) by (destruct (m (meet S (compl T))); [ reflexivity | discriminate ]).
    pose proof (M _ (compl T) ltac:(intros n H; unfold meet in H; apply andb_true_iff in H; exact (proj2 H)) L) as N.
    pose proof (C T) as Q. rewrite F, N in Q. discriminate.
  - intro S. pose proof (C S) as K. destruct (m S); [ left; reflexivity | right ].
    destruct (m (compl S)); [ reflexivity | discriminate ].
Qed.

(** The filter description and the measure description give the same rules. *)
Theorem ultrafilter_iff_two_valued_measure : forall m, ultrafilter m <-> two_valued_measure m.
Proof. intro m. split; [ apply ultrafilter_is_a_measure | apply measure_is_an_ultrafilter ]. Qed.

(* ================================================================== *)
(** ** 2. Complement and monotony are not enough                        *)
(* ================================================================== *)

(** The answer of two stages out of the first three. *)
Definition majority : rule := fun S => (S 0 && S 1) || (S 1 && S 2) || (S 0 && S 2).

Theorem majority_respects_complement_and_is_not_an_ultrafilter :
  SeedMeasureBridge.is_uf_measure majority /\ ~ ultrafilter majority.
Proof.
  split.
  - split; [ reflexivity | split ].
    + intro S. unfold majority. destruct (S 0), (S 1), (S 2); reflexivity.
    + intros S T H. unfold majority. pose proof (H 0) as A. pose proof (H 1) as B. pose proof (H 2) as C.
      destruct (S 0), (S 1), (S 2); cbn; intro E; try discriminate;
        rewrite ?A, ?B, ?C by reflexivity; destruct (T 0), (T 1), (T 2); reflexivity.
  - intro U. pose proof (uf_meet _ U (fun n => Nat.leb n 1) (fun n => Nat.leb 1 n && Nat.leb n 2) eq_refl eq_refl) as K.
    cbn in K. discriminate.
Qed.

Lemma ultrafilter_respects_complement : forall m, ultrafilter m -> SeedMeasureBridge.is_uf_measure m.
Proof.
  intros m U. split; [ exact (proj1 U) | split; [ exact (uf_compl m U) | exact (uf_mono m U) ] ].
Qed.

(* ================================================================== *)
(** ** 3. Principal measures are given                                  *)
(* ================================================================== *)

(** "Look at the stage k." *)
Definition look (k : nat) : rule := fun S => S k.

Theorem every_look_is_an_ultrafilter : forall k, ultrafilter (look k) /\ ~ free (look k).
Proof.
  intro k. split.
  - split; [ reflexivity | split; [ reflexivity | split; [ intros S T H; exact (H k) | split ] ] ].
    + intros S T A B. unfold look, meet in *. rewrite A, B. reflexivity.
    + intro S. unfold look, compl. destruct (S k); [ left | right ]; reflexivity.
  - intro F. assert (E : look k (fun n => Nat.eqb n k) = false).
    { apply F. exists (S k). intros n Hn. apply Nat.eqb_neq. lia. }
    unfold look in E. rewrite Nat.eqb_refl in E. discriminate.
Qed.

Lemma look_reads_a_beginning : forall k, reads_a_beginning (look k).
Proof. intro k. exists (S k). intros g h H. unfold look. apply H. lia. Qed.

(** So "two-valued" is not yet the role-limit side: these measures decide every set by one finite look. *)
Theorem two_valued_measures_are_given :
  exists m : rule, two_valued_measure m /\ reads_a_beginning m /\ (forall S, m S = true \/ m (compl S) = true).
Proof.
  exists (look 0). destruct (every_look_is_an_ultrafilter 0) as [U _].
  split; [ exact (ultrafilter_is_a_measure _ U) | split; [ exact (look_reads_a_beginning 0) | ] ].
  exact (proj2 (proj2 (proj2 (proj2 U)))).
Qed.

(* ================================================================== *)
(** ** 4. The price of a free one                                       *)
(* ================================================================== *)

Section Free.
  Variable m : rule.
  Hypothesis U : ultrafilter m.
  Hypothesis F : free m.

  (** A free measure continues the Frechet filter. *)
  Lemma free_cofinite : forall S, cofinite S -> m S = true.
  Proof.
    intros S [N HN]. rewrite <- (negb_involutive (m S)), <- (uf_compl m U).
    rewrite (F (compl S)); [ reflexivity | ]. exists N. intros n Hn. unfold compl. rewrite (HN n Hn). reflexivity.
  Qed.

  Lemma free_of_eventually : forall S T, (exists N, forall n, N <= n -> S n = true -> T n = true) -> m S = true -> m T = true.
  Proof.
    intros S T [N HN] E.
    assert (C : m (fun n => Nat.leb N n) = true).
    { apply free_cofinite. exists N. intros n Hn. apply Nat.leb_le. exact Hn. }
    apply (uf_mono m U (meet S (fun n => Nat.leb N n))); [ | exact (uf_meet m U _ _ E C) ].
    intros n H. unfold meet in H. apply andb_true_iff in H. destruct H as [A B].
    apply HN; [ apply Nat.leb_le; exact B | exact A ].
  Qed.

  (** The stages at which the thread has already fired. *)
  Fixpoint seen (g : nat -> bool) (n : nat) : bool :=
    match n with O => g 0 | S k => seen g k || g (S k) end.

  Lemma seen_spec : forall g n, seen g n = true <-> exists k, k <= n /\ g k = true.
  Proof.
    intros g n. induction n as [ | n IH ]; cbn [seen].
    - split; [ intro H; exists 0; split; [ lia | exact H ] | intros [k [Hk H]]; replace 0 with k by lia; exact H ].
    - rewrite orb_true_iff, IH. split.
      + intros [[k [Hk H]] | H]; [ exists k; split; [ lia | exact H ] | exists (S n); split; [ lia | exact H ] ].
      + intros [k [Hk H]]. destruct (Nat.eq_dec k (S n)) as [-> | ].
        * right. exact H.
        * left. exists k. split; [ lia | exact H ].
  Qed.

  (** ★ A free measure decides of every thread whether it never fires. *)
  Theorem a_free_measure_gives_WLPO : WLPO.
  Proof.
    intro g. destruct (m (seen g)) eqn:E.
    - right. intro H. rewrite (uf_ext m U _ none) in E.
      + rewrite (proj1 (proj2 U)) in E. discriminate.
      + intro n. unfold none. destruct (seen g n) eqn:K; [ | reflexivity ].
        apply seen_spec in K. destruct K as [k [_ K]]. rewrite (H k) in K. discriminate.
    - left. intro n. destruct (g n) eqn:K; [ | reflexivity ]. exfalso.
      rewrite free_cofinite in E; [ discriminate | ]. exists n. intros p Hp. apply seen_spec. exists n. split; assumption.
  Qed.

  (** With Markov's principle the rung is LPO. *)
  Corollary a_free_measure_and_markov_give_LPO : MP -> LPO.
  Proof. intro M. apply lpo_iff_wlpo_and_mp. split; [ exact a_free_measure_gives_WLPO | exact M ]. Qed.

  (** A free measure reads no finite beginning of the set it judges. *)
  Theorem a_free_measure_reads_no_beginning : ~ reads_a_beginning m.
  Proof.
    intros [N HN]. specialize (HN all (fun n => Nat.ltb n N)).
    assert (A : m all = m (fun n => Nat.ltb n N)).
    { apply HN. intros i Hi. unfold all. symmetry. apply Nat.ltb_lt. exact Hi. }
    rewrite (proj1 U), F in A; [ discriminate | ]. exists N. intros n Hn. apply Nat.ltb_ge. exact Hn.
  Qed.

  (** The neighbours 2k and 2k+1 change places. *)
  Definition swap (n : nat) : nat := if Nat.even n then S n else pred n.

  Lemma swap_even : forall n, Nat.even (swap n) = negb (Nat.even n).
  Proof.
    intro n. unfold swap. destruct (Nat.even n) eqn:E.
    - rewrite Nat.even_succ, <- Nat.negb_even, E. reflexivity.
    - destruct n as [ | n ]; [ discriminate | ]. cbn [pred]. rewrite Nat.even_succ, <- Nat.negb_even in E.
      apply negb_false_iff in E. exact E.
  Qed.

  Lemma swap_large : forall N n, S N <= n -> N <= swap n.
  Proof. intros N n H. unfold swap. destruct (Nat.even n); lia. Qed.

  Definition swapped : rule := fun S => m (fun n => S (swap n)).

  (** ★ Another free measure with the opposite answer about the even stages. *)
  Theorem another_free_measure_disagrees :
    ultrafilter swapped /\ free swapped /\ swapped Nat.even = negb (m Nat.even).
  Proof.
    split; [ | split ].
    - split; [ exact (proj1 U) | split; [ exact (proj1 (proj2 U)) | split; [ | split ] ] ].
      + intros S T H. apply (uf_mono m U). intros n K. apply H. exact K.
      + intros S T A B. exact (uf_meet m U _ _ A B).
      + intro S. exact (proj2 (proj2 (proj2 (proj2 U))) (fun n => S (swap n))).
    - intros S [N HN]. apply F. exists (Datatypes.S N). intros n Hn. apply HN. apply swap_large. exact Hn.
    - unfold swapped. rewrite <- (uf_compl m U). apply (uf_ext m U). exact swap_even.
  Qed.
End Free.

(** If every decision about a thread reads a finite beginning, there is no free measure. *)
Theorem no_free_measure_among_readings : DecisionsReadBeginnings -> forall m, ultrafilter m -> ~ free m.
Proof. intros D m U F. exact (a_free_measure_reads_no_beginning m U F (D m)). Qed.

(** The answer about an undecided set is not fixed by the free measures: if there is one free measure, both
    answers about the even stages are given by free measures. *)
Corollary no_free_measure_is_distinguished : forall m, ultrafilter m -> free m ->
  (exists m1, ultrafilter m1 /\ free m1 /\ m1 Nat.even = true) /\
  (exists m2, ultrafilter m2 /\ free m2 /\ m2 Nat.even = false).
Proof.
  intros m U F. destruct (another_free_measure_disagrees m U F) as [V [G E]]. destruct (m Nat.even) eqn:K.
  - split; [ exists m; split; [ exact U | split; [ exact F | exact K ] ]
           | exists (swapped m); split; [ exact V | split; [ exact G | exact E ] ] ].
  - split; [ exists (swapped m); split; [ exact V | split; [ exact G | exact E ] ]
           | exists m; split; [ exact U | split; [ exact F | exact K ] ] ].
Qed.

(** ★ CAPSTONE. *)
Theorem what_an_ultrafilter_is_and_what_a_free_one_costs :
  (forall m, ultrafilter m <-> two_valued_measure m) /\
  (SeedMeasureBridge.is_uf_measure majority /\ ~ ultrafilter majority) /\
  (exists m, two_valued_measure m /\ reads_a_beginning m) /\
  (forall m, ultrafilter m -> free m -> WLPO /\ ~ reads_a_beginning m).
Proof.
  split; [ exact ultrafilter_iff_two_valued_measure | split; [ exact majority_respects_complement_and_is_not_an_ultrafilter | split ] ].
  - destruct two_valued_measures_are_given as [m [A [B _]]]. exists m. split; assumption.
  - intros m U F. split; [ exact (a_free_measure_gives_WLPO m U F) | exact (a_free_measure_reads_no_beginning m U F) ].
Qed.
