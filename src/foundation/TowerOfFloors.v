(** * TowerOfFloors.v — the tower of floors past omega, and how wide its floors are

    Elements: the floors Floor a, one for every ordinal-process a; threads (points of floor 1); decisions
              about threads (points of floor 2); finite beginnings of a thread
    Roles:    "the next floor" = the predicates over the floor below; "the limit floor" = a point together
              with the number of its floor; the diagonal = the witness that nothing covers the next floor
    Rules:    the rule of ascent runs through limits: over the limit floor stands a floor again;
              a decision that reads a finite beginning is one row of a list numbered by floor 0
    P4:       the diagonal says only "no rule from the floor covers the next one". It does not say how wide
              the next floor is. If a decision about a thread reads a finite beginning of it, the decisions
              are listed by the numbers, and floor 2 is no wider than floor 0. If a rule tells "fires
              somewhere" from "never fires", no list of numbers covers floor 2. Width is a gift of
              omniscience; the ascent itself is not.

    Both readings are premises and stand in the statements; the list [table] needs neither.  They exclude
    each other (the_two_readings_exclude_each_other).  With the two axioms of the project the second one
    holds (excluded_middle_and_a_witness_give_the_rule), so the first one fails there.  That the first one
    is consistent with the system without axioms is known from models and is not proved here.

    STATUS: 24 Qed, 0 Admitted, 0 axioms
    Author: Horsocrates | Date: December 2026
*)

From Stdlib Require Import Arith Lia Bool List Cantor Eqdep_dec.
From ToS Require Import foundation.Ordinal foundation.ProcessHierarchyCore foundation.RoleLimitLadder.
Import ListNotations.

(* ===================================================================== *)
(** ** 1. A floor for every ordinal-process                              *)
(* ===================================================================== *)

Fixpoint Floor (a : Ord) : Type :=
  match a with
  | OZero => nat
  | OSucc b => Floor b -> bool
  | OLim f => { n : nat & Floor (f n) }
  end.

(** The floors with a finite number are the floors of ProcessHierarchyCore. *)
Theorem finite_floors_are_levels : forall n, Floor (nat_to_ord n) = Level n.
Proof. induction n as [| n IH]; simpl; [ reflexivity | rewrite IH; reflexivity ]. Qed.

(** The diagonal on every floor, with the place of difference named: the limit floors are included. *)
Theorem diagonal_on_every_floor : forall (a : Ord) (F : Floor a -> Floor (OSucc a)),
  exists g : Floor (OSucc a), forall x : Floor a, g x <> F x x.
Proof.
  intros a F. exists (fun x => negb (F x x)). intros x. cbv beta. destruct (F x x); discriminate.
Qed.

Lemma back_and_forth : forall (a b : Ord) (E : a = b) (y : Floor b),
  eq_rect a Floor (eq_rect b Floor y a (eq_sym E)) b E = y.
Proof. intros a b E. destruct E. reflexivity. Qed.

(** The limit floor is not covered from below: a floor whose successor also stands in the process does not
    cover the limit of the process. *)
Theorem no_floor_covers_its_limit : forall (f : nat -> Ord) (i j : nat), f j = OSucc (f i) ->
  forall F : Floor (f i) -> Floor (OLim f), exists p : Floor (OLim f), forall x, F x <> p.
Proof.
  intros f i j E F.
  pose (down := fun y : Floor (f j) => eq_rect (f j) Floor y (OSucc (f i)) E : Floor (f i) -> bool).
  pose (up := fun y : Floor (OSucc (f i)) => eq_rect (OSucc (f i)) Floor y (f j) (eq_sym E)).
  assert (DU : forall y, down (up y) = y).
  { intro y. exact (back_and_forth (f j) (OSucc (f i)) E y). }
  pose (h := fun x : Floor (f i) =>
    match Nat.eq_dec (projT1 (F x)) j with
    | left e => down (eq_rect _ (fun k => Floor (f k)) (projT2 (F x)) j e)
    | right _ => fun _ => true
    end).
  exists (existT (fun n => Floor (f n)) j (up (fun x => negb (h x x)))).
  intros x Hx.
  assert (Hh : h x = fun x => negb (h x x)).
  { unfold h at 1. rewrite Hx. cbn [projT1 projT2].
    destruct (Nat.eq_dec j j) as [e | n]; [ | exfalso; apply n; reflexivity ].
    rewrite (UIP_dec Nat.eq_dec e eq_refl). cbn [eq_rect]. apply DU. }
  apply (f_equal (fun k => k x)) in Hh. cbv beta in Hh. destruct (h x x); discriminate.
Qed.

(** All finite floors together form the floor omega; no finite floor covers it, and over it the ascent
    goes on: the number of floors does not stop at omega. *)
Theorem the_ascent_passes_omega :
  (forall n (F : Floor (nat_to_ord n) -> Floor omega), exists p, forall x, F x <> p) /\
  (forall F : Floor omega -> Floor (OSucc omega), exists g : Floor (OSucc omega), forall x, g x <> F x x).
Proof.
  split.
  - intros n F. exact (no_floor_covers_its_limit nat_to_ord n (S n) eq_refl F).
  - exact (diagonal_on_every_floor omega).
Qed.

(* ===================================================================== *)
(** ** 2. Words: the finite beginnings of a thread                       *)
(* ===================================================================== *)

Definition word (N : nat) (g : Level 1) : list bool := map g (seq 0 N).
Definition thread (w : list bool) : Level 1 := fun i => nth i w false.

Fixpoint words (N : nat) : list (list bool) :=
  match N with
  | O => [[]]
  | S k => map (cons false) (words k) ++ map (cons true) (words k)
  end.

Lemma in_words : forall w N, length w = N -> In w (words N).
Proof.
  induction w as [| b w IH]; intros [| N] H; try discriminate; [ left; reflexivity | ].
  injection H as H. simpl. apply in_or_app. destruct b; [ right | left ]; apply in_map, IH, H.
Qed.

Lemma length_word : forall N g, length (word N g) = N.
Proof. intros N g. unfold word. rewrite length_map, length_seq. reflexivity. Qed.

Lemma thread_word : forall N g i, i < N -> thread (word N g) i = g i.
Proof.
  intros N g i Hi. unfold thread, word.
  rewrite (nth_indep (map g (seq 0 N)) false (g 0)) by (rewrite length_map, length_seq; exact Hi).
  rewrite map_nth, seq_nth by exact Hi. reflexivity.
Qed.

Lemma word_agrees : forall N g h, word N g = word N h -> forall i, i < N -> g i = h i.
Proof. intros N g h E i Hi. rewrite <- (thread_word N g i Hi), <- (thread_word N h i Hi), E. reflexivity. Qed.

(** A decision about threads reads a finite beginning: threads with the same first N values get the same
    answer. *)
Definition reads_a_beginning (F : Level 2) : Prop :=
  exists N, forall g h : Level 1, (forall i, i < N -> g i = h i) -> F g = F h.

(* ===================================================================== *)
(** ** 3. One list, numbered by floor 0, holds all such decisions        *)
(* ===================================================================== *)

Fixpoint read_list (len c : nat) : list nat :=
  match len with
  | O => []
  | S k => let p := Cantor.of_nat c in fst p :: read_list k (snd p)
  end.

Definition nats_of (c : nat) : list nat := let p := Cantor.of_nat c in read_list (fst p) (snd p).

Lemma nats_of_onto : forall l : list nat, exists c, nats_of c = l.
Proof.
  intro l. assert (H : exists c, read_list (length l) c = l).
  { induction l as [| a l [c Hc]]; [ exists 0; reflexivity | ].
    exists (Cantor.to_nat (a, c)). cbn [length read_list]. rewrite Cantor.cancel_of_to. cbn [fst snd].
    rewrite Hc. reflexivity. }
  destruct H as [c Hc]. exists (Cantor.to_nat (length l, c)). unfold nats_of.
  rewrite Cantor.cancel_of_to. exact Hc.
Qed.

Definition word_of (c : nat) : list bool := map (Nat.eqb 1) (nats_of c).

Lemma word_of_onto : forall w, exists c, word_of c = w.
Proof.
  intro w. destruct (nats_of_onto (map (fun b : bool => if b then 1 else 0) w)) as [c Hc].
  exists c. unfold word_of. rewrite Hc, map_map. clear c Hc.
  induction w as [| b w IH]; [ reflexivity | ]. cbn [map]. rewrite IH. destruct b; reflexivity.
Qed.

(** Row n of the list: how long a beginning it reads, and which beginnings it accepts. *)
Definition same_word (u w : list bool) : bool := if list_eq_dec bool_dec u w then true else false.

Lemma same_word_spec : forall u w, same_word u w = true <-> u = w.
Proof. intros u w. unfold same_word. destruct (list_eq_dec bool_dec u w); split; congruence. Qed.

Definition table (n : nat) : Level 2 :=
  let p := Cantor.of_nat n in
  fun g => existsb (same_word (word (fst p) g)) (map word_of (nats_of (snd p))).

Lemma table_reads_a_beginning : forall n, reads_a_beginning (table n).
Proof.
  intro n. unfold table. destruct (Cantor.of_nat n) as [N c]. cbn [fst snd]. exists N. intros g h H.
  assert (E : word N g = word N h).
  { unfold word. apply map_ext_in. intros i Hi. apply in_seq in Hi. apply H. lia. }
  rewrite E. reflexivity.
Qed.

Lemma every_reading_is_a_row : forall F, reads_a_beginning F -> exists n, forall g, table n g = F g.
Proof.
  intros F [N HN].
  pose (accepted := filter (fun w => F (thread w)) (words N)).
  assert (C : exists c, map word_of (nats_of c) = accepted).
  { assert (P : exists l, map word_of l = accepted).
    { induction accepted as [| w l [cs Hcs]]; [ exists []; reflexivity | ].
      destruct (word_of_onto w) as [c Hc]. exists (c :: cs). simpl. rewrite Hc, Hcs. reflexivity. }
    destruct P as [l Hl]. destruct (nats_of_onto l) as [c Hc]. exists c. rewrite Hc. exact Hl. }
  destruct C as [c Hc]. exists (Cantor.to_nat (N, c)). intro g. unfold table.
  rewrite Cantor.cancel_of_to. cbn [fst snd]. rewrite Hc.
  assert (R : F (thread (word N g)) = F g) by (apply HN; intros i Hi; apply thread_word; exact Hi).
  rewrite <- R. destruct (F (thread (word N g))) eqn:E.
  - apply existsb_exists. exists (word N g). split; [ | apply same_word_spec; reflexivity ].
    apply filter_In. split; [ apply in_words, length_word | exact E ].
  - apply not_true_iff_false. intro X. apply existsb_exists in X. destruct X as [w [Hw Hs]].
    apply same_word_spec in Hs. subst w. apply filter_In in Hw. destruct Hw as [_ Hw]. congruence.
Qed.

(** THE LIST.  The decisions about threads that read a finite beginning are exactly the rows of one list
    numbered by floor 0. *)
Theorem readings_are_numbered_by_floor_0 : forall F : Level 2,
  reads_a_beginning F <-> exists n, forall g, table n g = F g.
Proof.
  intro F. split; [ exact (every_reading_is_a_row F) | ]. intros [n Hn].
  destruct (table_reads_a_beginning n) as [N HN]. exists N. intros g h H.
  rewrite <- (Hn g), <- (Hn h). exact (HN g h H).
Qed.

(* ===================================================================== *)
(** ** 4. The question of floor 2 is settled by a finite search          *)
(* ===================================================================== *)

(** "Is there a thread on which the decision says yes" — for a decision that reads a finite beginning the
    answer comes after finitely many beginnings.  The same question one floor below is LPO. *)
Theorem the_question_about_a_reading_is_decided : forall F : Level 2, reads_a_beginning F ->
  (exists g, F g = true) \/ (forall g, F g = false).
Proof.
  intros F [N HN]. destruct (existsb (fun w => F (thread w)) (words N)) eqn:E.
  - left. apply existsb_exists in E. destruct E as [w [_ Hw]]. exists (thread w). exact Hw.
  - right. intro g. destruct (F g) eqn:Eg; [ | reflexivity ].
    assert (X : existsb (fun w => F (thread w)) (words N) = true).
    { apply existsb_exists. exists (word N g). split; [ apply in_words, length_word | ].
      rewrite <- Eg. apply HN. intros i Hi. apply thread_word. exact Hi. }
    congruence.
Qed.

(** Equality of two such decisions is decided as well, as on floor 0. *)
Theorem equality_of_readings_is_decided : forall F G : Level 2,
  reads_a_beginning F -> reads_a_beginning G -> (forall g, F g = G g) \/ exists g, F g <> G g.
Proof.
  intros F G [N HN] [M HM].
  assert (R : reads_a_beginning (fun g => xorb (F g) (G g))).
  { exists (Nat.max N M). intros g h H. cbv beta.
    rewrite (HN g h), (HM g h) by (intros i Hi; apply H; lia). reflexivity. }
  destruct (the_question_about_a_reading_is_decided _ R) as [[g Hg] | H].
  - right. exists g. intro E. cbv beta in Hg. rewrite E, xorb_nilpotent in Hg. discriminate.
  - left. intro g. specialize (H g). cbv beta in H. destruct (F g), (G g); simpl in H; congruence.
Qed.

(** No decision that reads a finite beginning recognizes a thread: a thread is not told from its
    neighbours by finitely many values. *)
Theorem no_reading_recognizes_a_thread : forall (g : Level 1) (F : Level 2), reads_a_beginning F ->
  ~ (forall h, F h = true <-> forall n, h n = g n).
Proof.
  intros g F [N HN] H.
  pose (h := fun i => if Nat.ltb i N then g i else negb (g i)).
  assert (Fg : F g = true) by (apply H; reflexivity).
  assert (Fh : F h = true).
  { rewrite <- (HN g h); [ exact Fg | ]. intros i Hi. unfold h.
    apply Nat.ltb_lt in Hi. rewrite Hi. reflexivity. }
  pose proof (proj1 (H h) Fh N) as E. unfold h in E. rewrite Nat.ltb_irrefl in E.
  destruct (g N); discriminate.
Qed.

(* ===================================================================== *)
(** ** 5. Two premises, two widths                                       *)
(* ===================================================================== *)

(** Premise of the first reading: every decision about threads reads a finite beginning. *)
Definition DecisionsReadBeginnings : Prop := forall F : Level 2, reads_a_beginning F.

(** Premise of the second: a rule that finds a place where a thread fires or shows that it never does —
    LPO as a rule. *)
Definition FindsOrRefutes : Type := forall g : Level 1, {n | g n = true} + {forall n, g n = false}.

(** Under the first premise floor 2 is listed by floor 0 ... *)
Theorem floor_2_is_listed_by_floor_0 : DecisionsReadBeginnings ->
  forall F : Level 2, exists n, forall g, table n g = F g.
Proof. intros H F. exact (every_reading_is_a_row F (H F)). Qed.

(** ... and floor 3 is read on the numbers: two predicates over floor 2 that respect equality and agree on
    the rows of the list agree everywhere, so each of them is one thread. *)
Definition respects_equality (P : Level 3) : Prop := forall F G : Level 2, (forall g, F g = G g) -> P F = P G.

Theorem floor_3_is_a_thread : DecisionsReadBeginnings -> forall P Q : Level 3,
  respects_equality P -> respects_equality Q ->
  (forall n, P (table n) = Q (table n)) -> forall F, P F = Q F.
Proof.
  intros H P Q HP HQ E F. destruct (floor_2_is_listed_by_floor_0 H F) as [n Hn].
  rewrite <- (HP _ _ Hn), <- (HQ _ _ Hn). apply E.
Qed.

(** Under the second premise no list of numbers covers floor 2. *)
Theorem floor_2_is_not_listed_by_floor_0 : FindsOrRefutes ->
  forall e : nat -> Level 2, exists F : Level 2, forall n, exists g, F g <> e n g.
Proof.
  intros rule e.
  exists (fun g => match rule g with inleft (exist _ n _) => negb (e n g) | inright _ => true end).
  intro n. exists (Nat.eqb n). destruct (rule (Nat.eqb n)) as [[m Hm] | H].
  - apply Nat.eqb_eq in Hm. subst m. destruct (e n (Nat.eqb n)); discriminate.
  - specialize (H n). rewrite Nat.eqb_refl in H. discriminate.
Qed.

(** The premises exclude each other. *)
Theorem the_two_readings_exclude_each_other : DecisionsReadBeginnings -> FindsOrRefutes -> False.
Proof.
  intros H rule. destruct (floor_2_is_not_listed_by_floor_0 rule table) as [F HF].
  destruct (floor_2_is_listed_by_floor_0 H F) as [n Hn]. destruct (HF n) as [g Hg].
  apply Hg. symmetry. apply Hn.
Qed.

(** The second premise is the excluded middle together with a rule that hands over a witness. *)
Theorem excluded_middle_and_a_witness_give_the_rule : LEM ->
  (forall (A : Type) (P : A -> Prop), (exists x, P x) -> {x | P x}) -> FindsOrRefutes.
Proof.
  intros lem wit g.
  assert (H : exists o : option nat, match o with Some n => g n = true | None => forall n, g n = false end).
  { destruct (lem_lpo lem g) as [[n Hn] | Hn]; [ exists (Some n); exact Hn | exists None; exact Hn ]. }
  destruct (wit _ _ H) as [[n |] Hn]; [ left; exists n; exact Hn | right; exact Hn ].
Qed.

(* ===================================================================== *)
(** ** 6. Capstone                                                       *)
(* ===================================================================== *)

(** What the diagonal gives and what it leaves open: on every floor, the limit ones included, no rule from
    the floor covers the next; how wide floor 2 is against floor 0 is settled by the price paid for
    deciding about a thread. *)
Theorem ascent_is_free_and_width_has_a_price :
  (forall (a : Ord) (F : Floor a -> Floor (OSucc a)), exists g : Floor (OSucc a), forall x, g x <> F x x) /\
  (forall n (F : Floor (nat_to_ord n) -> Floor omega), exists p, forall x, F x <> p) /\
  (forall F : Level 2, reads_a_beginning F <-> exists n, forall g, table n g = F g) /\
  (FindsOrRefutes -> forall e : nat -> Level 2, exists F : Level 2, forall n, exists g, F g <> e n g).
Proof.
  split; [ exact diagonal_on_every_floor | ].
  split; [ exact (proj1 the_ascent_passes_omega) | ].
  split; [ exact readings_are_numbered_by_floor_0 | exact floor_2_is_not_listed_by_floor_0 ].
Qed.

Print Assumptions ascent_is_free_and_width_has_a_price.
Print Assumptions floor_3_is_a_thread.
