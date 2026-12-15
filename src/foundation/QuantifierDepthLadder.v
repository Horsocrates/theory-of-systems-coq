(** * QuantifierDepthLadder.v — a rung for every depth, and the games whose length is that depth

    Elements: a position l (the moves made so far, the last one first); a winning table g, read when the
              game is over; the number d of moves still to be made
    Roles:    d = the depth of the question = the length of the game; the rung of depth d = "the question
              of depth d has an answer for every table"
    Rules:    the side to move wins a game of d+1 moves when some move leaves the opponent without a win;
              a rung gives every lower rung; the excluded middle gives them all
    P4:       each question is finite in its depth, and the price grows with the depth, not with the floor.
              Depth 1 is LPO, depth 2 is LPO_omega: the two rungs of RoleLimitLadder are the first two
              steps of one ladder without a last step.

    Moves are natural numbers, the table is boolean.  That the rungs are distinct is not proved here: it
    needs a model (see RoleLimitLadder).

    STATUS: 25 Qed, 0 Admitted, 0 axioms
    Author: Horsocrates | Date: December 2026
*)

From Stdlib Require Import Arith Lia Bool List Cantor.
From ToS Require Import foundation.RoleLimitLadder.
Import ListNotations.

(* ===================================================================== *)
(** ** 1. The question of depth d                                        *)
(* ===================================================================== *)

(** The side to move at l wins with d moves left: there is a move after which the opponent does not win.
    Unfolded, this is a chain of d quantifiers over the numbers, taken in turn. *)
Fixpoint wins (d : nat) (g : list nat -> bool) (l : list nat) : Prop :=
  match d with
  | O => g l = true
  | S k => exists x, ~ wins k g (x :: l)
  end.

Definition rung (d : nat) : Prop := forall g : list nat -> bool, wins d g [] \/ ~ wins d g [].

Lemma wins_at_a_position : forall d g l m,
  wins d (fun k => g (k ++ l)) m <-> wins d g (m ++ l).
Proof.
  induction d as [| d IH]; intros g l m; simpl; [ reflexivity | ].
  split; intros [x Hx]; exists x; intro H; apply Hx; apply (IH g l (x :: m)); exact H.
Qed.

(** A rung answers from every position. *)
Lemma rung_at_a_position : forall d, rung d -> forall g l, wins d g l \/ ~ wins d g l.
Proof.
  intros d R g l. destruct (R (fun k => g (k ++ l))) as [H | H]; [ left | right ].
  - exact (proj1 (wins_at_a_position d g l []) H).
  - intro H'. apply H. apply (wins_at_a_position d g l []). exact H'.
Qed.

Theorem depth_0_is_free : rung 0.
Proof. intro g. simpl. destruct (g []); [ left; reflexivity | right; discriminate ]. Qed.

(** One more innermost quantifier that is not used. *)
Lemma one_idle_move : forall d g l, wins (S d) (fun k => negb (g (tl k))) l <-> wins d g l.
Proof.
  induction d as [| d IH]; intros g l.
  - simpl. split.
    + intros [x Hx]. destruct (g l); [ reflexivity | exfalso; apply Hx; reflexivity ].
    + intro H. exists 0. rewrite H. discriminate.
  - split; intros [x Hx]; exists x; intro H; apply Hx; apply IH; exact H.
Qed.

Theorem rung_gives_the_lower_one : forall d, rung (S d) -> rung d.
Proof.
  intros d R g. destruct (R (fun k => negb (g (tl k)))) as [H | H]; [ left | right ].
  - exact (proj1 (one_idle_move d g []) H).
  - intro H'. apply H. apply one_idle_move. exact H'.
Qed.

Corollary rung_gives_all_lower : forall d e, e <= d -> rung d -> rung e.
Proof.
  intros d e H. induction H as [| d _ IH]; intro R; [ exact R | ].
  apply IH, rung_gives_the_lower_one, R.
Qed.

Theorem excluded_middle_gives_every_rung : LEM -> forall d, rung d.
Proof. intros lem d g. apply lem. Qed.

(* ===================================================================== *)
(** ** 2. Depth 1 is LPO, depth 2 is LPO_omega                           *)
(* ===================================================================== *)

Theorem depth_1_is_LPO : rung 1 <-> LPO.
Proof.
  split.
  - intros R g. destruct (R (fun l => negb (g (hd 0 l)))) as [[n Hn] | H].
    + left. exists n. simpl in Hn. destruct (g n); [ reflexivity | exfalso; apply Hn; reflexivity ].
    + right. intro n. destruct (g n) eqn:E; [ | reflexivity ].
      exfalso. apply H. exists n. simpl. rewrite E. discriminate.
  - intros lpo g. destruct (lpo (fun n => negb (g [n]))) as [[n Hn] | H].
    + left. exists n. simpl. cbv beta in Hn. destruct (g [n]); discriminate.
    + right. intros [n Hn]. apply Hn. simpl. specialize (H n). cbv beta in H. destruct (g [n]); [ reflexivity | discriminate ].
Qed.

(** The walk over candidates: stay with the candidate c while the table says yes, go to the next one at
    the first no.  The walk stops changing exactly when some candidate stands every test. *)
Section Walk.
  Variable a : nat -> nat -> bool.

  Fixpoint walk (t : nat) : nat * nat :=
    match t with
    | O => (0, 0)
    | S s => let p := walk s in if a (fst p) (snd p) then (fst p, S (snd p)) else (S (fst p), 0)
    end.

  Definition changes (t : nat) : bool := negb (a (fst (walk t)) (snd (walk t))).

  Lemma walk_step_yes : forall t, changes t = false -> walk (S t) = (fst (walk t), S (snd (walk t))).
  Proof. intros t H. unfold changes in H. cbn [walk]. cbv zeta. destruct (a _ _); [ reflexivity | discriminate ]. Qed.

  Lemma walk_step_no : forall t, changes t = true -> walk (S t) = (S (fst (walk t)), 0).
  Proof. intros t H. unfold changes in H. cbn [walk]. cbv zeta. destruct (a _ _); [ discriminate | reflexivity ]. Qed.

  Lemma walk_passed : forall t j, j < snd (walk t) -> a (fst (walk t)) j = true.
  Proof.
    induction t as [| t IH]; intros j Hj; [ simpl in Hj; lia | ].
    destruct (changes t) eqn:E.
    - rewrite (walk_step_no t E) in Hj. simpl in Hj. lia.
    - rewrite (walk_step_yes t E) in Hj |- *. cbn [fst snd] in *.
      destruct (Nat.eq_dec j (snd (walk t))) as [-> | Hne]; [ | apply IH; lia ].
      unfold changes in E. apply negb_false_iff in E. exact E.
  Qed.

  Lemma walk_stays : forall T, (forall t, T <= t -> changes t = false) ->
    forall j, walk (T + j) = (fst (walk T), snd (walk T) + j).
  Proof.
    intros T H. induction j as [| j IH].
    - rewrite !Nat.add_0_r. destruct (walk T); reflexivity.
    - rewrite Nat.add_succ_r, (walk_step_yes (T + j)) by (apply H; lia).
      rewrite IH. cbn [fst snd]. f_equal. lia.
  Qed.

  Lemma the_last_candidate_stands : forall T, (forall t, T <= t -> changes t = false) ->
    forall k, a (fst (walk T)) k = true.
  Proof.
    intros T H k. destruct (Nat.lt_ge_cases k (snd (walk T))) as [Hk | Hk]; [ apply walk_passed; exact Hk | ].
    pose proof (H (T + (k - snd (walk T))) ltac:(lia)) as E. unfold changes in E.
    rewrite (walk_stays T H) in E. cbn [fst snd] in E. apply negb_false_iff in E.
    replace (snd (walk T) + (k - snd (walk T))) with k in E by lia. exact E.
  Qed.

  (** From a moment with candidate N, a later change means that N failed and N+1 came. *)
  Lemma the_next_candidate_comes : forall m t, changes (t + m) = true ->
    (exists j, a (fst (walk t)) j = false) /\ exists s, walk s = (S (fst (walk t)), 0).
  Proof.
    induction m as [| m IH]; intros t H.
    - rewrite Nat.add_0_r in H. split.
      + exists (snd (walk t)). unfold changes in H. apply negb_true_iff in H. exact H.
      + exists (S t). apply walk_step_no. exact H.
    - destruct (changes t) eqn:E.
      + split; [ | exists (S t); apply walk_step_no; exact E ].
        exists (snd (walk t)). unfold changes in E. apply negb_true_iff in E. exact E.
      + specialize (IH (S t)). rewrite Nat.add_succ_comm in IH. specialize (IH H).
        rewrite (walk_step_yes t E) in IH. cbn [fst] in IH. exact IH.
  Qed.

  Lemma every_candidate_comes : (forall T, exists t, T <= t /\ changes t = true) ->
    forall N, (exists t, walk t = (N, 0)) /\ exists j, a N j = false.
  Proof.
    intro H. assert (Step : forall N, (exists t, walk t = (N, 0)) ->
      (exists j, a N j = false) /\ exists s, walk s = (S N, 0)).
    { intros N [t Ht]. destruct (H t) as [u [Hu Hc]].
      destruct (the_next_candidate_comes (u - t) t) as [H1 H2].
      { replace (t + (u - t)) with u by lia. exact Hc. }
      rewrite Ht in H1, H2. split; assumption. }
    assert (Come : forall N, exists t, walk t = (N, 0)).
    { induction N as [| N IH]; [ exists 0; reflexivity | exact (proj2 (Step N IH)) ]. }
    intro N. split; [ apply Come | exact (proj1 (Step N (Come N))) ].
  Qed.
End Walk.

Theorem depth_2_is_LPO_omega : rung 2 <-> LPO_omega.
Proof.
  split.
  - intros R a.
    destruct (R (fun l => let p := Cantor.of_nat (hd 0 l) in negb (a (hd 0 (tl l) + fst p) (snd p)))) as [[N H] | H].
    + left. exists N. intros k Hk [m Hm]. apply H. exists (Cantor.to_nat (k - N, m)).
      cbn [wins hd tl]. rewrite Cantor.cancel_of_to. cbn [fst snd].
      replace (N + (k - N)) with k by lia. rewrite Hm. discriminate.
    + right. intro N.
      destruct (proj1 depth_1_is_LPO (rung_gives_the_lower_one 1 R)
        (fun p => a (N + fst (Cantor.of_nat p)) (snd (Cantor.of_nat p)))) as [[p Hp] | Hn].
      * exists (N + fst (Cantor.of_nat p)). split; [ lia | ]. exists (snd (Cantor.of_nat p)). exact Hp.
      * exfalso. apply H. exists N. intros [p Hp]. apply Hp. cbn [wins hd tl]. cbv zeta.
        specialize (Hn p). cbv beta in Hn. rewrite Hn. reflexivity.
  - intros O g. pose (a := fun N k => g [k; N]).
    destruct (O (fun t _ => changes a t)) as [[T HT] | H].
    + left. exists (fst (walk a T)). intros [k Hk]. apply Hk. cbn [wins].
      apply (the_last_candidate_stands a T). intros t Ht. destruct (changes a t) eqn:E; [ | reflexivity ].
      exfalso. apply (HT t Ht). exists 0. exact E.
    + right. intros [N HN]. apply HN.
      assert (H' : forall T, exists t, T <= t /\ changes a t = true).
      { intro T. destruct (H T) as [t [Ht [_ Hc]]]. exists t. split; assumption. }
      destruct (every_candidate_comes a H' N) as [_ [k Hk]]. exists k. cbn [wins]. unfold a in Hk.
      rewrite Hk. discriminate.
Qed.

(* ===================================================================== *)
(** ** 3. The rung of depth d is the determinacy of games of d moves     *)
(* ===================================================================== *)

(** Both sides said in positive words: the side to move wins — there is a move after which the opponent
    loses; it loses — after every move the opponent wins. *)
Fixpoint outcome (d : nat) (mover : bool) (g : list nat -> bool) (l : list nat) : Prop :=
  match d with
  | O => g l = mover
  | S k => if mover then exists x, outcome k false g (x :: l) else forall x, outcome k true g (x :: l)
  end.

Lemma outcome_is_sound : forall d g l,
  (outcome d true g l -> wins d g l) /\ (outcome d false g l -> ~ wins d g l).
Proof.
  induction d as [| d IH]; intros g l; simpl.
  - split; intro H; [ exact H | rewrite H; discriminate ].
  - split.
    + intros [x Hx]. exists x. exact (proj2 (IH g (x :: l)) Hx).
    + intros H [x Hx]. apply Hx. exact (proj1 (IH g (x :: l)) (H x)).
Qed.

(** The two outcomes exclude each other, with no premise. *)
Theorem outcomes_exclude_each_other : forall d g l, ~ (outcome d true g l /\ outcome d false g l).
Proof.
  intros d g l [H1 H2]. exact (proj2 (outcome_is_sound d g l) H2 (proj1 (outcome_is_sound d g l) H1)).
Qed.

Lemma outcome_under_a_rung : forall d, rung d -> forall g l,
  (wins d g l -> outcome d true g l) /\ (~ wins d g l -> outcome d false g l).
Proof.
  induction d as [| d IH]; intros R g l; simpl.
  - split; intro H; [ exact H | destruct (g l); [ exfalso; apply H; reflexivity | reflexivity ] ].
  - pose proof (rung_gives_the_lower_one d R) as Rd. split.
    + intros [x Hx]. exists x. exact (proj2 (IH Rd g (x :: l)) Hx).
    + intros H x. apply (proj1 (IH Rd g (x :: l))).
      destruct (rung_at_a_position d Rd g (x :: l)) as [Hw | Hn]; [ exact Hw | ].
      exfalso. apply H. exists x. exact Hn.
Qed.

(** THE THEOREM OF THE CHAPTER.  "Every game of d moves, the moves being numbers, has a winner" is the
    rung of depth d, neither more nor less. *)
Theorem games_of_d_moves_are_determined_iff_rung : forall d,
  (forall g, outcome d true g [] \/ outcome d false g []) <-> rung d.
Proof.
  intro d. split.
  - intros H g. destruct (H g) as [Hw | Hl]; [ left | right ].
    + exact (proj1 (outcome_is_sound d g []) Hw).
    + exact (proj2 (outcome_is_sound d g []) Hl).
  - intros R g. destruct (R g) as [Hw | Hl]; [ left | right ].
    + exact (proj1 (outcome_under_a_rung d R g []) Hw).
    + exact (proj2 (outcome_under_a_rung d R g []) Hl).
Qed.

Corollary games_of_one_move_are_LPO :
  (forall g, outcome 1 true g [] \/ outcome 1 false g []) <-> LPO.
Proof. rewrite (games_of_d_moves_are_determined_iff_rung 1). exact depth_1_is_LPO. Qed.

Corollary games_of_two_moves_are_LPO_omega :
  (forall g, outcome 2 true g [] \/ outcome 2 false g []) <-> LPO_omega.
Proof. rewrite (games_of_d_moves_are_determined_iff_rung 2). exact depth_2_is_LPO_omega. Qed.

(* ===================================================================== *)
(** ** 4. Finitely many moves at each step: no rung is needed             *)
(* ===================================================================== *)

(** When the player chooses among the first b numbers at every step, the winner is computed. *)
Fixpoint outcome_below (b d : nat) (mover : bool) (g : list nat -> bool) (l : list nat) : Prop :=
  match d with
  | O => g l = mover
  | S k => if mover then exists x, x < b /\ outcome_below b k false g (x :: l)
           else forall x, x < b -> outcome_below b k true g (x :: l)
  end.

Fixpoint winner_below (b d : nat) (g : list nat -> bool) (l : list nat) : bool :=
  match d with
  | O => g l
  | S k => existsb (fun x => negb (winner_below b k g (x :: l))) (seq 0 b)
  end.

Lemma winner_below_spec : forall b d g l, outcome_below b d (winner_below b d g l) g l.
Proof.
  intros b d g. induction d as [| d IH]; intro l; [ reflexivity | ]. cbn [winner_below outcome_below].
  destruct (existsb (fun x => negb (winner_below b d g (x :: l))) (seq 0 b)) eqn:E.
  - apply existsb_exists in E. destruct E as [x [Hx Hn]]. apply in_seq in Hx. apply negb_true_iff in Hn.
    exists x. split; [ lia | ]. rewrite <- Hn. apply IH.
  - intros x Hx. specialize (IH (x :: l)). destruct (winner_below b d g (x :: l)) eqn:W; [ exact IH | ].
    assert (X : existsb (fun x => negb (winner_below b d g (x :: l))) (seq 0 b) = true).
    { apply existsb_exists. exists x. split; [ apply in_seq; lia | rewrite W; reflexivity ]. }
    congruence.
Qed.

Theorem bounded_games_are_determined_freely : forall b d g,
  outcome_below b d true g [] \/ outcome_below b d false g [].
Proof.
  intros b d g. pose proof (winner_below_spec b d g []) as H.
  destruct (winner_below b d g []); [ left | right ]; exact H.
Qed.

(* ===================================================================== *)
(** ** 5. Capstone                                                       *)
(* ===================================================================== *)

Theorem depth_is_the_length_of_the_game :
  rung 0 /\ (forall d, rung (S d) -> rung d) /\ (rung 1 <-> LPO) /\ (rung 2 <-> LPO_omega) /\
  (forall d, (forall g, outcome d true g [] \/ outcome d false g []) <-> rung d) /\
  (forall b d g, outcome_below b d true g [] \/ outcome_below b d false g []) /\
  (LEM -> forall d, rung d).
Proof.
  split; [ exact depth_0_is_free | ]. split; [ exact rung_gives_the_lower_one | ].
  split; [ exact depth_1_is_LPO | ]. split; [ exact depth_2_is_LPO_omega | ].
  split; [ exact games_of_d_moves_are_determined_iff_rung | ].
  split; [ exact bounded_games_are_determined_freely | exact excluded_middle_gives_every_rung ].
Qed.

Print Assumptions depth_is_the_length_of_the_game.
