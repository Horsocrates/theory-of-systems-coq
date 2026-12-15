(* AUDIT, step 2: a directed musical response to the game.
   An isolated model of one decision at arbitrary observed history.
   No chess legality, physical timing, or musical conventions are assumed. *)
From Stdlib Require Import List Bool.
From ToS.foundation Require Import ERRLink.

(* The original examples are about coupling. They do not select the leader. *)
Theorem swapping_keeps_parity : forall a b c d : bool,
  parity (a,b) (c,d) <-> parity (b,a) (d,c).
Proof. intros [] [] [] []; split; trivial. Qed.

Theorem changes_together : forall board music next_board next_music : bool,
  parity (board,music) (next_board,next_music) <->
  (board = next_board <-> music = next_music).
Proof. intros [] [] [] []; unfold parity; simpl; intuition discriminate. Qed.

Theorem reversing_keeps_link : forall (A B : Type) (R : A + B -> A + B -> Prop),
  links_across R <-> links_across (fun x y => R y x).
Proof.
  intros A B R. split; intros [a [b [H|H]]]; exists a,b;
    [right|left|right|left]; assumption.
Qed.

Section Performance.
  Context {Move Cue : Type}.
  (* At a fixed history h, the board may play x. The orchestra has its
     own playable cues. The production additionally specifies their fit. *)
  Variable legal : list Move -> Move -> Prop.
  Variable playable : list Move -> Cue -> Prop.
  Variable sync : list Move -> Move -> Cue -> Prop.

  Definition joint h x y := legal h x /\ playable h y /\ sync h x y.
  Definition board_options_preserved :=
    forall h x, (exists y, joint h x y) <-> legal h x.
  Definition can_accompany :=
    forall h x, legal h x -> exists y, playable h y /\ sync h x y.

  (* Existence per move does not by itself select a responding procedure. *)
  Theorem preserves_iff_can_accompany :
    board_options_preserved <-> can_accompany.
  Proof.
    split.
    - intros P h x L. destruct (proj2 (P h x) L) as [y [_ H]]. now exists y.
    - intros P h x. split.
      + intros [y [L _]]. exact L.
      + intro L. destruct (P h x L) as [y H]. exists y. split; assumption.
  Qed.

  (* The input ends at the current move. No musical input to legal. *)
  Definition follows (respond : list Move -> Move -> Cue) :=
    forall h x, legal h x -> joint h x (respond h x).

  Theorem follower_preserves : forall respond,
    follows respond -> board_options_preserved.
  Proof.
    intros r F. apply preserves_iff_can_accompany.
    intros h x L. exists (r h x). exact (proj2 (F h x L)).
  Qed.

  (* Exactly when can a rule ignore the current event? It must work for
     EVERY legal continuation of the same history. *)
  Theorem fixed_iff_common : forall plan : list Move -> Cue,
    follows (fun h _ => plan h) <->
    forall h x, legal h x -> playable h (plan h) /\ sync h x (plan h).
  Proof.
    intro plan. split.
    - intros F h x L. exact (proj2 (F h x L)).
    - intros P h x L. split; [exact L|exact (P h x L)].
  Qed.

  Theorem disjoint_replies_force_response :
    forall respond, follows respond ->
    forall h x z, legal h x -> legal h z ->
    (forall y, playable h y -> sync h x y -> sync h z y -> False) ->
    respond h x <> respond h z.
  Proof.
    intros r F h x z Lx Lz D E.
    destruct (F h x Lx) as [_ [P X]]. destruct (F h z Lz) as [_ [_ Z]].
    rewrite <- E in Z. exact (D _ P X Z).
  Qed.
End Performance.

(* Illustrative staging choice only. The two signals stand for alternatives
   at one cue point. Both kinds of signal are possible in this abstraction. *)
Module ExampleScore.
Inductive Signal := Ordinary | GivesCheck.
Inductive Music := Continue | Accent | Pause.
Definition possible (_ : list Signal) (_ : Signal) := True.
Definition available (_ : list Signal) (_ : Music) := True.
Definition score (_ : list Signal) (x : Signal) (y : Music) : Prop :=
  match x with
  | Ordinary => y = Continue
  | GivesCheck => y = Accent \/ y = Pause
  end.
Definition reply (on_check : Music) (_ : list Signal) (x : Signal) :=
  match x with Ordinary => Continue | GivesCheck => on_check end.

Theorem two_choices :
  follows possible available score (reply Accent) /\
  follows possible available score (reply Pause) /\
  reply Accent <> reply Pause.
Proof.
  split; [intros h [] L; unfold joint, possible, available; simpl; auto|]. split.
  - intros h [] L; unfold joint, possible, available; simpl; auto.
  - intro E. pose proof (f_equal (fun r : list Signal -> Signal -> Music => r nil GivesCheck) E). discriminate.
Qed.

Theorem unchanged_game : board_options_preserved possible available score.
Proof. exact (follower_preserves _ _ _ _ (proj1 two_choices)). Qed.

Theorem coincidence_is_insufficient :
  joint possible available score nil Ordinary Continue /\
  ~ joint possible available score nil GivesCheck Continue /\
  (forall plan : list Signal -> Music,
    ~ follows possible available score (fun h _ => plan h)).
Proof.
  split; [repeat split|]. split.
  - intros [_ [_ [H|H]]]; discriminate.
  - intros plan F. apply (disjoint_replies_force_response _ _ _ _ F
      nil Ordinary GivesCheck I I); [|reflexivity].
    intros y _ X Z. simpl in X, Z. subst y. destruct Z; discriminate.
Qed.
End ExampleScore.

Print Assumptions swapping_keeps_parity.
Print Assumptions changes_together.
Print Assumptions reversing_keeps_link.
Print Assumptions preserves_iff_can_accompany.
Print Assumptions follower_preserves.
Print Assumptions fixed_iff_common.
Print Assumptions disjoint_replies_force_response.
Print Assumptions ExampleScore.two_choices.
Print Assumptions ExampleScore.unchanged_game.
Print Assumptions ExampleScore.coincidence_is_insufficient.
