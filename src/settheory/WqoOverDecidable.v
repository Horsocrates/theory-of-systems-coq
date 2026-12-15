(** * WqoOverDecidable.v — what is free and what has a price over a decidable order

    Elements: a decidable quasi-order on the numbers; a sequence; pairs of places i < j; the order
              [grows g] read off a thread g
    Roles:    a good pair = the witness; "the sequence is bad" = a statement about all pairs; "this
              beginning goes on as a bad sequence" = the condition Nash-Williams' method puts on a step
    Rules:    over the numbers the good pair is found by the step f 0 + 1; a measure that reflects the order
              makes any two elements comparable; over a decidable order the question "is there a good pair"
              is LPO, and the condition on a step is not decided without WLPO
    P4:       decidability of the ORDER settles every finite stretch of a sequence.  The questions about
              the whole sequence stay questions about all stages, with the same price as in the first
              floor of the tower.

    STATUS: 24 Qed, 0 Admitted, 0 axioms
    Author: Horsocrates | Date: December 2026
*)

From Stdlib Require Import Arith Lia Bool List Cantor.
From ToS Require Import foundation.RoleLimitLadder foundation.DeterminacyAscent foundation.WqoProcessDecidable.
From ToS Require Import combinatorics.ErdosSzekeres cs.CountableSelectionFree.
Import ListNotations.

(* ===================================================================== *)
(** ** 1. Over the numbers the descent ends by a known step              *)
(* ===================================================================== *)

Theorem descent_ends_by_a_known_step : forall f : nat -> nat,
  exists i, i <= f 0 /\ f i <= f (S i).
Proof.
  intro f. assert (H : forall m, (exists i, i < m /\ f i <= f (S i)) \/ f m + m <= f 0).
  { induction m as [| m [[i [Hi H]] | H]]; [ right; lia | left; exists i; split; [ lia | exact H ] | ].
    destruct (le_lt_dec (f m) (f (S m))) as [Hle | Hlt].
    - left. exists m. split; [ lia | exact Hle ].
    - right. lia. }
  destruct (H (S (f 0))) as [[i [Hi Hf]] | X]; [ exists i; split; [ lia | exact Hf ] | lia ].
Qed.

Corollary measured_good_pair_by_a_known_step : forall (A : Type) (le : A -> A -> Prop) (h : A -> nat),
  (forall a b, h a <= h b -> le a b) ->
  forall f : nat -> A, exists i, i <= h (f 0) /\ le (f i) (f (S i)).
Proof.
  intros A le h H f. destruct (descent_ends_by_a_known_step (fun n => h (f n))) as [i [Hi Hf]].
  exists i. split; [ exact Hi | apply H; exact Hf ].
Qed.

(* ===================================================================== *)
(** ** 2. How far a reflecting measure reaches                           *)
(* ===================================================================== *)

Theorem a_reflecting_measure_makes_all_comparable :
  forall (A : Type) (le : A -> A -> Prop) (h : A -> nat),
  (forall a b, h a <= h b -> le a b) -> forall a b, le a b \/ le b a.
Proof.
  intros A le h H a b. destruct (Nat.le_ge_cases (h a) (h b)) as [X | X]; [ left | right ]; apply H; exact X.
Qed.

(** The order of pairs by both coordinates is a wqo (Dickson) that no measure in the numbers reflects. *)
Definition both_coordinates (p q : nat * nat) : Prop := fst p <= fst q /\ snd p <= snd q.

Theorem no_measure_reflects_the_order_of_pairs :
  ~ exists h : nat * nat -> nat, forall p q, h p <= h q -> both_coordinates p q.
Proof.
  intros [h H]. destruct (a_reflecting_measure_makes_all_comparable _ _ h H (0, 1) (1, 0)) as [[_ X] | [X _]];
    simpl in X; lia.
Qed.

(* ===================================================================== *)
(** ** 3. A decidable quasi-order read off a thread                      *)
(* ===================================================================== *)

Definition quasi_order (r : nat -> nat -> bool) : Prop :=
  (forall a, r a a = true) /\ (forall a b c, r a b = true -> r b c = true -> r a c = true).

(** Two different numbers are comparable once the thread has fired before both of them. *)
Definition grows (g : nat -> bool) (a b : nat) : bool := Nat.eqb a b || fired_by g (Nat.min a b).

Lemma fired_by_mono : forall g a b, a <= b -> fired_by g a = true -> fired_by g b = true.
Proof.
  intros g a b H X. apply fired_by_spec in X. destruct X as [k [Hk Hg]].
  apply fired_by_spec. exists k. split; [ lia | exact Hg ].
Qed.

Lemma grows_quasi_order : forall g, quasi_order (grows g).
Proof.
  intro g. split.
  - intro a. unfold grows. rewrite Nat.eqb_refl. reflexivity.
  - intros a b c H1 H2. unfold grows in *. apply orb_true_iff in H1, H2. apply orb_true_iff.
    destruct H1 as [H1 | H1]; [ apply Nat.eqb_eq in H1; subst b; exact H2 | ].
    destruct H2 as [H2 | H2]; [ apply Nat.eqb_eq in H2; subst c; right; exact H1 | right ].
    destruct (Nat.min_dec a c) as [E | E]; rewrite E.
    + apply (fired_by_mono g (Nat.min a b)); [ lia | exact H1 ].
    + apply (fired_by_mono g (Nat.min b c)); [ lia | exact H2 ].
Qed.

Lemma grows_silent : forall g, (forall n, g n = false) -> forall a b, a <> b -> grows g a b = false.
Proof.
  intros g H a b Hab. unfold grows. apply orb_false_iff. split; [ apply Nat.eqb_neq; exact Hab | ].
  destruct (fired_by g (Nat.min a b)) eqn:E; [ | reflexivity ].
  apply fired_by_spec in E. destruct E as [k [_ Hk]]. rewrite H in Hk. discriminate.
Qed.

Definition good (r : nat -> nat -> bool) (f : nat -> nat) : Prop := exists i j, i < j /\ r (f i) (f j) = true.
Definition bad (r : nat -> nat -> bool) (f : nat -> nat) : Prop := forall i j, i < j -> r (f i) (f j) = false.

(** Once the thread fires, every sequence has a good pair: among n + 2 values two fall into one class,
    "equal below n" or "both not below n". *)
Lemma grows_fired : forall g n, g n = true -> forall f, good (grows g) f.
Proof.
  intros g n Hn f.
  destruct (pigeonhole_via_L5 (S (S n)) (S n) (fun i => Nat.min (f i) n)) as [i [j [Hij [_ E]]]];
    [ intros i _; cbv beta; lia | lia | ].
  exists i, j. split; [ exact Hij | ]. unfold grows. apply orb_true_iff. cbv beta in E.
  destruct (Nat.eq_dec (f i) (f j)) as [Eq | Ne]; [ left; apply Nat.eqb_eq; exact Eq | right ].
  apply fired_by_spec. exists n. split; [ lia | exact Hn ].
Qed.

(* ===================================================================== *)
(** ** 4. Three questions about a decidable order and their prices       *)
(* ===================================================================== *)

(** Every finite stretch is settled without a premise. *)
Theorem every_finite_stretch_is_settled : forall r (f : nat -> nat) N,
  (exists i j, i < j /\ j < N /\ r (f i) (f j) = true) \/
  (forall i j, i < j -> j < N -> r (f i) (f j) = false).
Proof.
  intros r f. induction N as [| N [[i [j [Hij [Hj Hr]]]] | IH]].
  - right. intros i j _ H. lia.
  - left. exists i, j. split; [ exact Hij | split; [ lia | exact Hr ] ].
  - destruct (finite_search (fun i => r (f i) (f N)) N) as [[i [Hi Hr]] | H].
    + left. exists i, N. split; [ exact Hi | split; [ lia | exact Hr ] ].
    + right. intros i j Hij Hj. destruct (Nat.eq_dec j N) as [-> | Hne]; [ apply H; exact Hij | apply IH; lia ].
Qed.

(** ★ "The sequence has a good pair or is bad", asked of all decidable quasi-orders and all sequences, is
    LPO: the question of the first floor once more. *)
Theorem good_or_bad_is_LPO :
  (forall r f, quasi_order r -> good r f \/ bad r f) <-> LPO.
Proof.
  split.
  - intros H g. destruct (H (grows g) (fun i => i) (grows_quasi_order g)) as [[i [j [Hij Hr]]] | Hb].
    + left. unfold grows in Hr. apply orb_true_iff in Hr. destruct Hr as [E | Hf].
      * apply Nat.eqb_eq in E. lia.
      * apply fired_by_spec in Hf. destruct Hf as [k [_ Hk]]. exists k. exact Hk.
    + right. intro n. destruct (g n) eqn:E; [ | reflexivity ].
      specialize (Hb n (S n) ltac:(lia)). unfold grows in Hb. apply orb_false_iff in Hb. destruct Hb as [_ Hb].
      assert (X : fired_by g (Nat.min n (S n)) = true)
        by (apply fired_by_spec; exists n; split; [ lia | exact E ]).
      congruence.
  - intros lpo r f _.
    destruct (lpo (fun c => let p := Cantor.of_nat c in r (f (fst p)) (f (fst p + S (snd p))))) as [[c Hc] | H].
    + left. cbv zeta in Hc. exists (fst (Cantor.of_nat c)), (fst (Cantor.of_nat c) + S (snd (Cantor.of_nat c))).
      split; [ lia | exact Hc ].
    + right. intros i j Hij. specialize (H (Cantor.to_nat (i, j - S i))). cbv beta zeta in H.
      rewrite Cantor.cancel_of_to in H. cbn [fst snd] in H. replace (i + S (j - S i)) with j in H by lia.
      exact H.
Qed.

(** "The order is a wqo or has a bad sequence" costs at least as much. *)
Theorem wqo_or_a_bad_sequence_gives_LPO :
  (forall r, quasi_order r -> (forall f, good r f) \/ exists f, bad r f) -> LPO.
Proof.
  intros H g. destruct (H (grows g) (grows_quasi_order g)) as [Hw | [f Hf]].
  - left. destruct (Hw (fun i => i)) as [i [j [Hij Hr]]]. unfold grows in Hr.
    apply orb_true_iff in Hr. destruct Hr as [E | Hr]; [ apply Nat.eqb_eq in E; lia | ].
    apply fired_by_spec in Hr. destruct Hr as [k [_ Hk]]. exists k. exact Hk.
  - right. intro n. destruct (g n) eqn:E; [ exfalso | reflexivity ].
    destruct (grows_fired g n E f) as [i [j [Hij Hr]]]. rewrite (Hf i j Hij) in Hr. discriminate.
Qed.

(* ===================================================================== *)
(** ** 5. The minimal bad sequence: a rule on its condition, and the price of that rule *)
(* ===================================================================== *)

Definition beginning (f : nat -> nat) (n : nat) : list nat := map f (seq 0 n).

(** The beginning u goes on as a bad sequence — the condition of Nash-Williams' method. *)
Definition goes_on_bad (r : nat -> nat -> bool) (u : list nat) : Prop :=
  exists f, bad r f /\ beginning f (length u) = u.

Lemma beginning_S : forall f n, beginning f (S n) = beginning f n ++ [f n].
Proof. intros f n. unfold beginning. rewrite seq_S, map_app. reflexivity. Qed.

Lemma length_beginning : forall f n, length (beginning f n) = n.
Proof. intros f n. unfold beginning. rewrite length_map, length_seq. reflexivity. Qed.

Lemma beginning_value : forall f h n, beginning f n = beginning h n -> forall i, i < n -> f i = h i.
Proof.
  intros f h n E i Hi. assert (X : nth i (beginning f n) (f 0) = nth i (beginning h n) (f 0)) by (rewrite E; reflexivity).
  unfold beginning in X.
  rewrite (nth_indep (map h (seq 0 n)) (f 0) (h 0)) in X by (rewrite length_map, length_seq; exact Hi).
  rewrite !map_nth, seq_nth in X by exact Hi. exact X.
Qed.

Section MinimalBad.
  Variable r : nat -> nat -> bool.
  Variable ok : list nat -> bool.
  Hypothesis ok_spec : forall u, ok u = true <-> goes_on_bad r u.

  Lemma a_next_element_exists : forall u, ok u = true -> exists x, ok (u ++ [x]) = true.
  Proof.
    intros u H. apply ok_spec in H. destruct H as [f [Hf E]]. exists (f (length u)). apply ok_spec.
    exists f. split; [ exact Hf | ]. rewrite length_app. cbn [length]. rewrite Nat.add_1_r, beginning_S, E.
    reflexivity.
  Qed.

  Definition least_next (u : {u | ok u = true}) : nat :=
    proj1_sig (nat_least (fun x => ok (proj1_sig u ++ [x])) (a_next_element_exists _ (proj2_sig u))).

  Lemma least_next_ok : forall u, ok (proj1_sig u ++ [least_next u]) = true.
  Proof.
    intro u. unfold least_next.
    destruct (nat_least (fun x => ok (proj1_sig u ++ [x])) (a_next_element_exists _ (proj2_sig u))) as [x [Hx Hl]].
    exact Hx.
  Qed.

  Lemma least_next_least : forall u y, ok (proj1_sig u ++ [y]) = true -> least_next u <= y.
  Proof.
    intros u y Hy. unfold least_next.
    destruct (nat_least (fun x => ok (proj1_sig u ++ [x])) (a_next_element_exists _ (proj2_sig u))) as [x [Hx Hl]].
    cbn [proj1_sig]. destruct (le_lt_dec x y) as [H | H]; [ exact H | ].
    specialize (Hl y H). cbv beta in Hl. congruence.
  Qed.

  Variable start : ok [] = true.

  Fixpoint stretch (n : nat) : {u | ok u = true} :=
    match n with
    | O => exist _ [] start
    | S k => let u := stretch k in exist _ (proj1_sig u ++ [least_next u]) (least_next_ok u)
    end.

  Definition minimal_bad (n : nat) : nat := least_next (stretch n).

  Lemma stretch_is_a_beginning : forall n, proj1_sig (stretch n) = beginning minimal_bad n.
  Proof.
    induction n as [| n IH]; [ reflexivity | ]. rewrite beginning_S. cbn [stretch]. cbv zeta. cbn [proj1_sig].
    rewrite IH. reflexivity.
  Qed.

  Lemma minimal_bad_is_bad : bad r minimal_bad.
  Proof.
    intros i j Hij. pose proof (proj2_sig (stretch (S j))) as H. apply ok_spec in H.
    rewrite stretch_is_a_beginning in H. destruct H as [f [Hf E]]. rewrite length_beginning in E.
    rewrite <- (beginning_value _ _ _ E i) by lia. rewrite <- (beginning_value _ _ _ E j) by lia.
    apply Hf. exact Hij.
  Qed.

  Lemma minimal_bad_is_least : forall n h, bad r h -> beginning h n = beginning minimal_bad n ->
    minimal_bad n <= h n.
  Proof.
    intros n h Hh E. apply least_next_least. rewrite stretch_is_a_beginning, <- E, <- beginning_S.
    apply ok_spec. exists h. split; [ exact Hh | rewrite length_beginning; reflexivity ].
  Qed.
End MinimalBad.

(** ★ Nash-Williams' minimal bad sequence, with no dependent choice: when a rule answers "does this
    beginning go on as a bad sequence", the least next element is a function of the beginning. *)
Theorem minimal_bad_sequence_from_a_rule : forall (r : nat -> nat -> bool) (ok : list nat -> bool),
  (forall u, ok u = true <-> goes_on_bad r u) -> (exists f, bad r f) ->
  exists m, bad r m /\ forall n h, bad r h -> beginning h n = beginning m n -> m n <= h n.
Proof.
  intros r ok Hok [f Hf].
  assert (start : ok [] = true) by (apply Hok; exists f; split; [ exact Hf | reflexivity ]).
  exists (minimal_bad r ok Hok start).
  split; [ apply minimal_bad_is_bad | apply minimal_bad_is_least ].
Qed.

(** The minimal bad sequence is one: two sequences with this property have the same values. *)
Theorem the_minimal_bad_sequence_is_unique : forall (r : nat -> nat -> bool) m m',
  bad r m -> (forall n h, bad r h -> beginning h n = beginning m n -> m n <= h n) ->
  bad r m' -> (forall n h, bad r h -> beginning h n = beginning m' n -> m' n <= h n) ->
  forall n, m n = m' n.
Proof.
  intros r m m' Hb Hm Hb' Hm'.
  assert (B : forall n, beginning m n = beginning m' n).
  { induction n as [| n IH]; [ reflexivity | ]. rewrite !beginning_S, IH.
    specialize (Hm n m' Hb' (eq_sym IH)). specialize (Hm' n m Hb IH).
    replace (m n) with (m' n) by lia. reflexivity. }
  intro n. apply (beginning_value _ _ _ (B (S n))). lia.
Qed.

(** ... and the rule itself is not given by the decidability of the order: over all decidable quasi-orders
    the question it answers gives WLPO, already for the empty beginning. *)
Theorem the_condition_on_a_step_gives_WLPO :
  (forall r, quasi_order r -> forall u, goes_on_bad r u \/ ~ goes_on_bad r u) -> WLPO.
Proof.
  intros H g. destruct (H (grows g) (grows_quasi_order g) []) as [[f [Hf _]] | Hn]; [ left | right ].
  - intro n. destruct (g n) eqn:E; [ exfalso | reflexivity ].
    destruct (grows_fired g n E f) as [i [j [Hij Hr]]]. rewrite (Hf i j Hij) in Hr. discriminate.
  - intro Hs. apply Hn. exists (fun i => i). split; [ | reflexivity ].
    intros i j Hij. apply grows_silent; [ exact Hs | lia ].
Qed.

(* ===================================================================== *)
(** ** 6. Capstone                                                       *)
(* ===================================================================== *)

Theorem what_a_decidable_order_gives_and_what_it_costs :
  (forall f : nat -> nat, exists i, i <= f 0 /\ f i <= f (S i)) /\
  (forall r (f : nat -> nat) N, (exists i j, i < j /\ j < N /\ r (f i) (f j) = true) \/
                  (forall i j, i < j -> j < N -> r (f i) (f j) = false)) /\
  ((forall r f, quasi_order r -> good r f \/ bad r f) <-> LPO) /\
  (forall r ok, (forall u, ok u = true <-> goes_on_bad r u) -> (exists f, bad r f) ->
     exists m, bad r m /\ forall n h, bad r h -> beginning h n = beginning m n -> m n <= h n) /\
  ((forall r, quasi_order r -> forall u, goes_on_bad r u \/ ~ goes_on_bad r u) -> WLPO).
Proof.
  split; [ exact descent_ends_by_a_known_step | ]. split; [ exact every_finite_stretch_is_settled | ].
  split; [ exact good_or_bad_is_LPO | ]. split; [ exact minimal_bad_sequence_from_a_rule | ].
  exact the_condition_on_a_step_gives_WLPO.
Qed.

Print Assumptions what_a_decidable_order_gives_and_what_it_costs.
