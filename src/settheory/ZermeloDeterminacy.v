(** * ZermeloDeterminacy.v — every game of finite length is determined

    Elements: a history of moves (GameState), the two strategies, a winning
              condition W, the number of rounds K (all from BorelDeterminacy.v;
              moves are natural numbers, W is an arbitrary predicate).
    Roles:    WinI W r h — "player I FORCES W from history h with r rounds
              left"; a strategy plays "keeps the invariant".
    Rules:    by excluded middle player I either forces W from the empty
              history or does not; the strategy of the side that holds the
              invariant takes, at every history, a move that keeps it.
    P4 diagnostic: the game has finitely many rounds, but infinitely many
              moves at each round and an undecidable W — so "there is a good
              move at every history" has to be turned into a strategy
              FUNCTION.  The witness is not unique: this is L4_witness in its
              full strength, on top of excluded middle.

    zermelo_determinacy : forall W K, determined W K
        — Print Assumptions: Classical_Prop.classic + ToS_Axioms.L4_witness.
    BorelDeterminacy.weak_determinacy is only "P or not P" for "player I has a
    winning strategy"; here one of the TWO players gets a strategy.  For
    finite game TREES the same is proved with no assumptions at all:
    foundation/FiniteGameDeterminacy.finite_game_strategically_determined.

    zermelo_from_unique_witness (added 2027-01-02) : forall W K, determined W K
        from a hypothesis that hands over the witness of a UNIQUE existence:
        at every history the LEAST good move is taken (order, L5)
        — Print Assumptions: Classical_Prop.classic.

    STATUS: 10 Qed, 0 Admitted, no axioms of its own
    Author: Horsocrates | Date: November 2026
*)

From Stdlib Require Import List Lia Bool PeanoNat.
Import ListNotations.
From ToS Require Import ToS_Axioms.
From ToS Require Import settheory.BorelDeterminacy.

(* player I can force W from history h with r rounds left *)
Fixpoint WinI (W : GameState -> Prop) (r : nat) (h : GameState) : Prop :=
  match r with
  | O => W h
  | S r' => if Nat.even (length h)
            then exists m, WinI W r' (h ++ [m])
            else forall m, WinI W r' (h ++ [m])
  end.

Lemma choose_ex : forall (Q : nat -> Prop), exists m, (exists m', Q m') -> Q m.
Proof.
  intro Q. destruct (classic (exists m', Q m')) as [[m Hm] | Hn].
  - exists m. intros _. exact Hm.
  - exists 0. intro H. contradiction.
Qed.

Definition pick (Q : nat -> Prop) : nat :=
  proj1_sig (@ToS_Axioms.L4_witness nat _ (choose_ex Q)).

Lemma pick_spec : forall Q : nat -> Prop, (exists m, Q m) -> Q (pick Q).
Proof.
  intros Q H. unfold pick.
  exact (proj2_sig (@ToS_Axioms.L4_witness nat _ (choose_ex Q)) H).
Qed.

Definition sI_win (W : GameState -> Prop) (K : nat) : Strategy_I :=
  fun h => pick (fun m => WinI W (K - S (length h)) (h ++ [m])).

Definition sII_spoil (W : GameState -> Prop) (K : nat) : Strategy_II :=
  fun h => pick (fun m => ~ WinI W (K - S (length h)) (h ++ [m])).

Lemma play_step : forall sI sII k,
  play sI sII (S k) =
  play sI sII k ++
    [if Nat.even (length (play sI sII k))
     then sI (play sI sII k) else sII (play sI sII k)].
Proof. reflexivity. Qed.

Lemma winI_invariant : forall W K sII,
  WinI W K [] ->
  forall k, (k <= K)%nat -> WinI W (K - k) (play (sI_win W K) sII k).
Proof.
  intros W K sII H0. induction k as [| k IH]; intro Hk.
  - rewrite Nat.sub_0_r. exact H0.
  - assert (Hk' : (k <= K)%nat) by lia. specialize (IH Hk').
    pose proof (play_length (sI_win W K) sII k) as Hlen.
    replace (K - k)%nat with (S (K - S k)) in IH by lia.
    cbn [WinI] in IH.
    rewrite play_step.
    set (h := play (sI_win W K) sII k) in *.
    revert IH. destruct (Nat.even (length h)) eqn:Ev; intro IH.
    + unfold sI_win. rewrite Hlen.
      apply (pick_spec (fun m => WinI W (K - S k) (h ++ [m]))). exact IH.
    + apply IH.
Qed.

Lemma notwinI_invariant : forall W K sI,
  ~ WinI W K [] ->
  forall k, (k <= K)%nat -> ~ WinI W (K - k) (play sI (sII_spoil W K) k).
Proof.
  intros W K sI H0. induction k as [| k IH]; intro Hk.
  - rewrite Nat.sub_0_r. exact H0.
  - assert (Hk' : (k <= K)%nat) by lia. specialize (IH Hk').
    pose proof (play_length sI (sII_spoil W K) k) as Hlen.
    replace (K - k)%nat with (S (K - S k)) in IH by lia.
    cbn [WinI] in IH.
    rewrite play_step.
    set (h := play sI (sII_spoil W K) k) in *.
    revert IH. destruct (Nat.even (length h)) eqn:Ev; intro IH.
    + intro Hw. apply IH. exists (sI h). exact Hw.
    + unfold sII_spoil. rewrite Hlen.
      apply (pick_spec (fun m => ~ WinI W (K - S k) (h ++ [m]))).
      destruct (classic
                  (exists m, ~ WinI W (K - S k) (h ++ [m]))) as [Hex | Hno];
        [exact Hex |].
      exfalso. apply IH. intro m.
      destruct (classic (WinI W (K - S k) (h ++ [m])))
        as [Hy | Hn]; [exact Hy |].
      exfalso. apply Hno. exists m. exact Hn.
Qed.

(* Zermelo: every game of finite length K is determined *)
Theorem zermelo_determinacy : forall W K, determined W K.
Proof.
  intros W K. destruct (classic (WinI W K [])) as [Hw | Hn].
  - left. exists (sI_win W K). intro sII. unfold wins_I.
    pose proof (winI_invariant W K sII Hw K (Nat.le_refl _)) as H.
    rewrite Nat.sub_diag in H. exact H.
  - right. exists (sII_spoil W K). intros sI Hwin. unfold wins_I in Hwin.
    apply (notwinI_invariant W K sI Hn K (Nat.le_refl _)).
    rewrite Nat.sub_diag. exact Hwin.
Qed.

Print Assumptions zermelo_determinacy.

(* ===================================================================== *)
(*  The same from a UNIQUE witness  (added 2027-01-02)                     *)
(* ===================================================================== *)

(** zermelo_determinacy takes, at every history, SOME good move: the witness
    is not unique, and L4_witness is used in full.  Moves are natural numbers,
    and natural numbers are ordered (L5): at every history take the LEAST good
    move (0 when there is none).  That move is unique, so it is enough to be
    handed the witness of a UNIQUE existence.  UniqueWitness is a hypothesis
    of the section, not an axiom; the choice is made by the order. *)

Definition UniqueWitness : Type :=
  forall P : nat -> Prop, (exists! m, P m) -> { m | P m }.

Section FromUniqueWitness.
Variable UW : UniqueWitness.

(* m is the least element of Q, or 0 when Q is empty *)
Definition least_or_zero (Q : nat -> Prop) (m : nat) : Prop :=
  ((exists k, Q k) -> Q m /\ forall k, Q k -> m <= k) /\ (~ (exists k, Q k) -> m = 0).

Lemma nat_least_element : forall Q : nat -> Prop,
  (exists k, Q k) -> exists m, Q m /\ forall k, Q k -> m <= k.
Proof.
  intros Q [k Hk]. revert Hk.
  induction k as [k IH] using (well_founded_induction Wf_nat.lt_wf). intro Hk.
  destruct (classic (exists j, j < k /\ Q j)) as [[j [Hj Qj]] | Hn]; [ exact (IH j Hj Qj) | ].
  exists k. split; [ exact Hk | ]. intros j Qj.
  destruct (Nat.le_gt_cases k j); [ assumption | exfalso; apply Hn; exists j; auto ].
Qed.

Lemma least_or_zero_unique : forall Q, exists! m, least_or_zero Q m.
Proof.
  intro Q. destruct (classic (exists k, Q k)) as [E | N].
  - destruct (nat_least_element Q E) as [m [Qm Lm]]. exists m. split.
    + split; [ intros _; split; assumption | intro N; contradiction ].
    + intros m' [H _]. destruct (H E) as [Qm' Lm'].
      pose proof (Lm m' Qm'). pose proof (Lm' m Qm). lia.
  - exists 0. split; [ split; [ intro E; contradiction | reflexivity ] | ].
    intros m' [_ H]. symmetry. exact (H N).
Qed.

Definition pick_least (Q : nat -> Prop) : nat :=
  proj1_sig (UW (least_or_zero Q) (least_or_zero_unique Q)).

Lemma pick_least_spec : forall Q : nat -> Prop, (exists m, Q m) -> Q (pick_least Q).
Proof.
  intros Q E. unfold pick_least.
  exact (proj1 (proj1 (proj2_sig (UW (least_or_zero Q) (least_or_zero_unique Q))) E)).
Qed.

(* Zermelo with the least good move: the witness handed over is unique *)
Theorem zermelo_from_unique_witness : forall W K, determined W K.
Proof.
  intros W K. destruct (classic (WinI W K [])) as [Hw | Hn].
  - left. exists (fun h => pick_least (fun m => WinI W (K - S (length h)) (h ++ [m]))).
    intro sII. unfold wins_I.
    set (sI := fun h => pick_least (fun m => WinI W (K - S (length h)) (h ++ [m]))).
    assert (I : forall k, k <= K -> WinI W (K - k) (play sI sII k)).
    { induction k as [| k IH]; intro Hk; [ rewrite Nat.sub_0_r; exact Hw | ].
      specialize (IH ltac:(lia)). pose proof (play_length sI sII k) as L.
      replace (K - k) with (S (K - S k)) in IH by lia. cbn [WinI] in IH. rewrite play_step.
      set (h := play sI sII k) in *. revert IH. destruct (Nat.even (length h)); intro IH.
      - unfold sI. rewrite L.
        apply (pick_least_spec (fun m => WinI W (K - S k) (h ++ [m]))). exact IH.
      - apply IH. }
    pose proof (I K (le_n K)) as H. rewrite Nat.sub_diag in H. exact H.
  - right. exists (fun h => pick_least (fun m => ~ WinI W (K - S (length h)) (h ++ [m]))).
    intros sI Hwin. unfold wins_I in Hwin.
    set (sII := fun h => pick_least (fun m => ~ WinI W (K - S (length h)) (h ++ [m]))) in *.
    assert (I : forall k, k <= K -> ~ WinI W (K - k) (play sI sII k)).
    { induction k as [| k IH]; intro Hk; [ rewrite Nat.sub_0_r; exact Hn | ].
      specialize (IH ltac:(lia)). pose proof (play_length sI sII k) as L.
      replace (K - k) with (S (K - S k)) in IH by lia. cbn [WinI] in IH. rewrite play_step.
      set (h := play sI sII k) in *. revert IH. destruct (Nat.even (length h)); intro IH.
      - intro Hw. apply IH. exists (sI h). exact Hw.
      - unfold sII. rewrite L.
        apply (pick_least_spec (fun m => ~ WinI W (K - S k) (h ++ [m]))).
        destruct (classic (exists m, ~ WinI W (K - S k) (h ++ [m]))) as [Hex | Hno];
          [ exact Hex | ].
        exfalso. apply IH. intro m.
        destruct (classic (WinI W (K - S k) (h ++ [m]))) as [Hy | Hz]; [ exact Hy | ].
        exfalso. apply Hno. exists m. exact Hz. }
    apply (I K (le_n K)). rewrite Nat.sub_diag. exact Hwin.
Qed.

End FromUniqueWitness.

Print Assumptions zermelo_from_unique_witness.
