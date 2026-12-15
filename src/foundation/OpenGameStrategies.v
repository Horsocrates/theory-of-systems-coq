(** * OpenGameStrategies.v — open games without end: a strategy for one of the two players, and its price

    Elements: a position p (the moves made so far); a decidable condition W, read at each position; a
              strategy — a rule from positions to moves
    Roles:    player I moves at even length and aims to reach W; player II moves at odd length and keeps
              out of W; "I forces W within k moves from p" = the measure of the position
    Rules:    backward induction computes the measure; a player with a forced position keeps it; a player
              at a position that is never forced keeps it so
    P4:       the game has no last move, so "II never loses" is a statement about all stages.  The winner
              is named by one LPO question; the strategy of I is computed, with the number of moves known
              in advance; the strategy of II asks at each step "is this position never forced" (WLPO).

    There are two moves at each step.  The determinacy of open games in this sense (Gale and Stewart,
    1953) is exactly LPO, given the rule that writes yes/no answers into one sequence.

    STATUS: 18 Qed, 0 Admitted, 0 axioms
    Author: Horsocrates | Date: December 2026
*)

From Stdlib Require Import Arith Lia Bool List PArith.
From ToS Require Import foundation.RoleLimitLadder foundation.FiniteGameDeterminacy.
From ToS Require Import foundation.DeterminacyAscent combinatorics.InfinitePigeonholePrice.
Import ListNotations.

Definition Position := list bool.
Definition Strategy := Position -> bool.

(** The position after k moves, player I following s and player II following t. *)
Fixpoint play (s t : Strategy) (k : nat) : Position :=
  match k with
  | O => []
  | S j => let p := play s t j in p ++ [if Nat.even (length p) then s p else t p]
  end.

Lemma play_length : forall s t k, length (play s t k) = k.
Proof.
  intros s t. induction k as [| k IH]; [ reflexivity | ].
  cbn [play]. cbv zeta. rewrite length_app, IH. simpl. lia.
Qed.

(** Player I wins with s: whatever II does, W is reached at some stage.  Player II wins with t: whatever
    I does, W is reached at no stage. *)
Definition first_wins (W : Position -> bool) (s : Strategy) : Prop := forall t, exists k, W (play s t k) = true.
Definition second_wins (W : Position -> bool) (t : Strategy) : Prop := forall s k, W (play s t k) = false.
Definition determined (W : Position -> bool) : Prop :=
  (exists s, first_wins W s) \/ (exists t, second_wins W t).

Theorem not_both_win : forall W s t, first_wins W s -> second_wins W t -> False.
Proof. intros W s t H1 H2. destruct (H1 t) as [k Hk]. rewrite (H2 s k) in Hk. discriminate. Qed.

(* ===================================================================== *)
(** ** 1. Forcing within k moves                                         *)
(* ===================================================================== *)

Fixpoint force (W : Position -> bool) (k : nat) (p : Position) : bool :=
  W p ||
  match k with
  | O => false
  | S j => if Nat.even (length p) then force W j (p ++ [false]) || force W j (p ++ [true])
           else force W j (p ++ [false]) && force W j (p ++ [true])
  end.

Section Game.
  Variable W : Position -> bool.

  Lemma force_unfold : forall k p, force W k p = W p ||
    match k with
    | O => false
    | S j => if Nat.even (length p) then force W j (p ++ [false]) || force W j (p ++ [true])
             else force W j (p ++ [false]) && force W j (p ++ [true])
    end.
  Proof. intros [| k] p; reflexivity. Qed.

  Lemma force_mono : forall k m p, k <= m -> force W k p = true -> force W m p = true.
  Proof.
    induction k as [| k IH]; intros [| m] p Hm H; try lia; rewrite force_unfold in H |- *.
    - exact H.
    - apply orb_true_iff in H. destruct H as [H | H]; [ rewrite H; reflexivity | discriminate ].
    - apply orb_true_iff in H. apply orb_true_iff. destruct H as [H | H]; [ left; exact H | right ].
      assert (Hk : k <= m) by lia. destruct (Nat.even (length p)).
      + apply orb_true_iff in H. apply orb_true_iff.
        destruct H as [H | H]; [ left | right ]; apply (IH m _ Hk); exact H.
      + apply andb_true_iff in H. apply andb_true_iff. destruct H. split; apply (IH m _ Hk); assumption.
  Qed.

  (** Player I, at a position forced within k more moves, has a move that keeps it forced. *)
  Definition strategy_I (n : nat) : Strategy := fun p => negb (force W (n - S (length p)) (p ++ [false])).

  Lemma forced_play : forall n, force W n [] = true -> forall t k, k <= n ->
    (exists j, j <= k /\ W (play (strategy_I n) t j) = true) \/ force W (n - k) (play (strategy_I n) t k) = true.
  Proof.
    intros n H0 t. induction k as [| k IH]; intro Hk; [ right; rewrite Nat.sub_0_r; exact H0 | ].
    destruct (IH ltac:(lia)) as [[j [Hj Hw]] | H]; [ left; exists j; split; [ lia | exact Hw ] | ].
    pose proof (play_length (strategy_I n) t k) as Len. cbn [play]. cbv zeta.
    set (p := play (strategy_I n) t k) in *.
    replace (n - k) with (S (n - S k)) in H by lia. rewrite force_unfold in H.
    apply orb_true_iff in H. destruct H as [H | H]; [ left; exists k; split; [ lia | exact H ] | right ].
    destruct (Nat.even (length p)).
    - unfold strategy_I. rewrite Len. destruct (force W (n - S k) (p ++ [false])) eqn:E; [ exact E | exact H ].
    - apply andb_true_iff in H. destruct H as [Hf Ht]. destruct (t p); assumption.
  Qed.

  (** ★ The strategy of player I is computed, and the number of moves is known in advance. *)
  Theorem a_forced_game_is_won_in_n_moves : forall n, force W n [] = true ->
    forall t, exists k, k <= n /\ W (play (strategy_I n) t k) = true.
  Proof.
    intros n H t. destruct (forced_play n H t n (Nat.le_refl n)) as [X | X]; [ exact X | ].
    exists n. split; [ lia | ]. rewrite Nat.sub_diag in X. simpl in X. rewrite orb_false_r in X. exact X.
  Qed.

  (** Player II keeps the game at positions that are never forced.  [safe] answers "is the position never
      forced". *)
  Definition strategy_II (safe : Position -> bool) : Strategy := fun p => negb (safe (p ++ [false])).

  Lemma never_forced_stays : forall safe : Position -> bool,
    (forall p, safe p = true <-> forall k, force W k p = false) ->
    (forall k, force W k [] = false) ->
    forall s n k, force W k (play s (strategy_II safe) n) = false.
  Proof.
    intros safe Hs H0 s. induction n as [| n IH]; intro k; [ apply H0 | ]. cbn [play]. cbv zeta.
    set (p := play s (strategy_II safe) n) in *.
    destruct (Nat.even (length p)) eqn:Ev.
    - pose proof (IH (S k)) as H. rewrite force_unfold, Ev in H. apply orb_false_iff in H.
      destruct H as [_ H]. apply orb_false_iff in H. destruct H as [Hf Ht]. destruct (s p); assumption.
    - unfold strategy_II. destruct (safe (p ++ [false])) eqn:E.
      + exact (proj1 (Hs _) E k).
      + simpl. destruct (force W k (p ++ [true])) eqn:Ht; [ exfalso | reflexivity ].
        assert (X : safe (p ++ [false]) = true); [ | congruence ].
        apply Hs. intro m. destruct (force W m (p ++ [false])) eqn:Hf; [ exfalso | reflexivity ].
        pose proof (IH (S (Nat.max k m))) as H. rewrite force_unfold, Ev in H.
        apply orb_false_iff in H. destruct H as [_ H].
        rewrite (force_mono m (Nat.max k m) _ ltac:(lia) Hf) in H.
        rewrite (force_mono k (Nat.max k m) _ ltac:(lia) Ht) in H. discriminate.
  Qed.

  Theorem a_never_forced_game_is_held : forall safe : Position -> bool,
    (forall p, safe p = true <-> forall k, force W k p = false) ->
    (forall k, force W k [] = false) -> second_wins W (strategy_II safe).
  Proof.
    intros safe Hs H0 s k. pose proof (never_forced_stays safe Hs H0 s k 0) as H.
    simpl in H. rewrite orb_false_r in H. exact H.
  Qed.

  (** Within a known number of moves the strategy of player II is computed as well. *)
  Definition strategy_II_within (n : nat) : Strategy := fun p => force W (n - S (length p)) (p ++ [false]).

  Theorem an_unforced_game_is_held_for_n_moves : forall n, force W n [] = false ->
    forall s k, k <= n -> W (play s (strategy_II_within n) k) = false.
  Proof.
    intros n H0 s. assert (Inv : forall k, k <= n -> force W (n - k) (play s (strategy_II_within n) k) = false).
    { induction k as [| k IH]; intro Hk; [ rewrite Nat.sub_0_r; exact H0 | ].
      pose proof (IH ltac:(lia)) as H. pose proof (play_length s (strategy_II_within n) k) as Len.
      cbn [play]. cbv zeta. set (p := play s (strategy_II_within n) k) in *.
      replace (n - k) with (S (n - S k)) in H by lia. rewrite force_unfold in H.
      apply orb_false_iff in H. destruct H as [_ H]. destruct (Nat.even (length p)).
      - apply orb_false_iff in H. destruct H as [Hf Ht]. destruct (s p); assumption.
      - unfold strategy_II_within. rewrite Len.
        destruct (force W (n - S k) (p ++ [false])) eqn:E; [ exact H | exact E ]. }
    intros k Hk. pose proof (Inv k Hk) as H. rewrite force_unfold in H.
    apply orb_false_iff in H. exact (proj1 H).
  Qed.

  (** The measure is the value of the cut game of DeterminacyAscent, when W is open. *)
  Lemma force_is_the_value_of_the_cut_game : open_condition W -> forall k p,
    mover_wins (truncated_game W k p) = seen_by_mover (length p) (force W k p).
  Proof.
    intro Op. induction k as [| k IH]; intro p.
    - simpl. rewrite orb_false_r. reflexivity.
    - change (truncated_game W (S k) p)
        with (GNode [truncated_game W k (p ++ [false]); truncated_game W k (p ++ [true])]).
      rewrite mover_wins_node. cbn [any_neg]. rewrite !IH, !length_app. cbn [length].
      rewrite (force_unfold (S k) p).
      assert (Up : forall b, W p = true -> force W k (p ++ [b]) = true).
      { intros b Hp. rewrite force_unfold, (Op p [b] Hp). reflexivity. }
      replace (length p + 1) with (S (length p)) by lia. cbn [seen_by_mover].
      rewrite !negb_involutive, orb_false_r.
      assert (Seen : forall n b, seen_by_mover n b = if Nat.even n then b else negb b).
      { induction n as [| n IHn]; intro b; [ reflexivity | ]. cbn [seen_by_mover].
        rewrite IHn, Nat.even_succ, <- Nat.negb_even. destruct (Nat.even n), b; reflexivity. }
      rewrite !Seen. destruct (W p) eqn:Wp.
      + rewrite (Up false eq_refl), (Up true eq_refl). destruct (Nat.even (length p)); reflexivity.
      + destruct (Nat.even (length p)), (force W k (p ++ [false])), (force W k (p ++ [true])); reflexivity.
  Qed.
End Game.

(* ===================================================================== *)
(** ** 2. Positions are numbered                                         *)
(* ===================================================================== *)

Fixpoint to_pos (p : Position) : positive :=
  match p with [] => xH | true :: q => xI (to_pos q) | false :: q => xO (to_pos q) end.

Fixpoint of_pos (n : positive) : Position :=
  match n with xH => [] | xI m => true :: of_pos m | xO m => false :: of_pos m end.

Definition number (p : Position) : nat := Pos.to_nat (to_pos p).
Definition position (n : nat) : Position := of_pos (Pos.of_nat n).

Lemma position_number : forall p, position (number p) = p.
Proof.
  intro p. unfold position, number. rewrite Pos2Nat.id.
  induction p as [| [|] p IH]; simpl; [ reflexivity | rewrite IH | rewrite IH ]; reflexivity.
Qed.

(* ===================================================================== *)
(** ** 3. The price                                                      *)
(* ===================================================================== *)

(** The rule [safe] exists under WLPO, with the rule that writes yes/no answers into one sequence. *)
Lemma safe_exists : YesNoChoice -> WLPO -> forall W, exists safe : Position -> bool,
  forall p, safe p = true <-> forall k, force W k p = false.
Proof.
  intros AC wlpo W. destruct (AC (fun n => forall k, force W k (position n) = false)) as [t Ht].
  { intro n. exact (wlpo (fun k => force W k (position n))). }
  exists (fun p => t (number p)). intro p. rewrite (Ht (number p)), position_number. reflexivity.
Qed.

Theorem the_second_player_holds_under_WLPO : YesNoChoice -> WLPO -> forall W,
  (forall k, force W k [] = false) -> exists t, second_wins W t.
Proof.
  intros AC wlpo W H. destruct (safe_exists AC wlpo W) as [safe Hs].
  exists (strategy_II safe). exact (a_never_forced_game_is_held W safe Hs H).
Qed.

(** ★ Every open game is determined under LPO. *)
Theorem open_games_are_determined_under_LPO : YesNoChoice -> LPO -> forall W, determined W.
Proof.
  intros AC lpo W. destruct (lpo (fun k => force W k [])) as [[n Hn] | H].
  - left. exists (strategy_I W n). intro t.
    destruct (a_forced_game_is_won_in_n_moves W n Hn t) as [k [_ Hk]]. exists k. exact Hk.
  - right. exact (the_second_player_holds_under_WLPO AC (lpo_wlpo lpo) W H).
Qed.

(** ★ And the determinacy of open games gives LPO, with no premise. *)
Theorem determinacy_of_open_games_gives_LPO :
  (forall W, open_condition W -> determined W) -> LPO.
Proof.
  intros H g.
  assert (Op : open_condition (fun p => fired_by g (length p))).
  { intros p q Hp. apply fired_by_spec in Hp. destruct Hp as [k [Hk Hg]].
    apply fired_by_spec. exists k. split; [ rewrite length_app; lia | exact Hg ]. }
  destruct (H _ Op) as [[s Hs] | [t Ht]].
  - left. destruct (Hs (fun _ => false)) as [k Hk]. apply fired_by_spec in Hk.
    destruct Hk as [n [_ Hn]]. exists n. exact Hn.
  - right. intro n. destruct (g n) eqn:E; [ | reflexivity ].
    pose proof (Ht (fun _ => false) n) as X. cbv beta in X. rewrite play_length in X.
    assert (Y : fired_by g n = true) by (apply fired_by_spec; exists n; split; [ lia | exact E ]).
    congruence.
Qed.

(** THE EXACT PRICE of a strategy for one of the two players in every open game with two moves. *)
Theorem determinacy_of_open_games_is_LPO : YesNoChoice ->
  ((forall W, open_condition W -> determined W) <-> LPO).
Proof.
  intro AC. split; [ exact determinacy_of_open_games_gives_LPO | ].
  intros lpo W _. exact (open_games_are_determined_under_LPO AC lpo W).
Qed.

(** Every finite horizon is free: one of the players has a computed strategy for the first n moves. *)
Theorem every_finite_horizon_is_free : forall W n,
  (exists s, forall t, exists k, k <= n /\ W (play s t k) = true) \/
  (exists t, forall s k, k <= n -> W (play s t k) = false).
Proof.
  intros W n. destruct (force W n []) eqn:E; [ left | right ].
  - exists (strategy_I W n). exact (a_forced_game_is_won_in_n_moves W n E).
  - exists (strategy_II_within W n). exact (an_unforced_game_is_held_for_n_moves W n E).
Qed.

Theorem open_games_capstone :
  (forall W n, (exists s, forall t, exists k, k <= n /\ W (play s t k) = true) \/
               (exists t, forall s k, k <= n -> W (play s t k) = false)) /\
  (forall W s t, first_wins W s -> second_wins W t -> False) /\
  ((forall W, open_condition W -> determined W) -> LPO) /\
  (YesNoChoice -> LPO -> forall W, determined W).
Proof.
  split; [ exact every_finite_horizon_is_free | ]. split; [ exact not_both_win | ].
  split; [ exact determinacy_of_open_games_gives_LPO | exact open_games_are_determined_under_LPO ].
Qed.

Print Assumptions open_games_capstone.
Print Assumptions force_is_the_value_of_the_cut_game.
