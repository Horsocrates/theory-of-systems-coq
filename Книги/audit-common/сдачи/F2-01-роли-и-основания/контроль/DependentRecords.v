(* A tournament record derived from other records has two readings:
   what followed when it was made, and what follows at the current step.
   Every input below is required for this particular derivation.
   The facts of play remain in TournamentJournal throughout. *)
From Stdlib Require Import List PeanoNat Arith.Compare_dec Lia.
From ToS Require Import TheoryOfSystems_Core_ERR Roles.
Require ActualOccupancy RoleIdentity.
Import ListNotations ActualOccupancy.TournamentRecord ActualOccupancy.TournamentJournal.

Module DependentRecords.
Section Rules.
  Context {Slot Status : Type}.

  (* Only dependencies on specific reports, with a fixed rule and no
     alternative source for a missing input. Trees can be nested. *)
  Inductive Rule : Type -> Type :=
  | source (i : nat) : Rule (@Entry Slot Status)
  | project {A B : Type} (f : A -> B) (d : Rule A) : Rule B
  | combine {A B C : Type} (f : A -> B -> C) (x : Rule A) (y : Rule B) : Rule C.

  Fixpoint needs {A} (i : nat) (d : Rule A) : bool :=
    match d with
    | source k => Nat.eqb k i
    | project _ x => needs i x
    | combine _ x y => needs i x || needs i y
    end.

  (* None means that this derivation no longer supplies a current value.
     This says nothing about a replacement or about deleting old data. *)
  Fixpoint current {A} (log : list (@Event Slot Status)) (d : Rule A) : option A :=
    match d in Rule B return option B with
    | source k =>
        match read_at log k with
        | Some (r, Recorded) => Some r
        | _ => None
        end
    | project f x => option_map f (current log x)
    | combine f x y =>
        match current log x, current log y with
        | Some a, Some b => Some (f a b)
        | _, _ => None
        end
    end.

  (* A single entered annulment suffices at every depth. No operation
     on a dependent record is a premise of this theorem. *)
  Theorem one_change_all_depths : forall log i next,
    annul_step log i next -> forall A (d : Rule A),
    current next d = if needs i d then None else current log d.
  Proof.
    intros log i next H A d.
    induction d as [k|X Y f x IH|X Y Z f x IHx y IHy].
    - cbn [current needs]. destruct (Nat.eqb k i) eqn:E.
      + apply Nat.eqb_eq in E. subst k.
        destruct (changed_status_same_report _ _ _ H) as [r [_ R]].
        now rewrite R.
      + apply Nat.eqb_neq in E. now rewrite (other_reports_unchanged _ _ _ H k E).
    - cbn [current needs]. rewrite IH. destruct (needs i x); reflexivity.
    - cbn [current needs]. rewrite IHx, IHy.
      destruct (needs i x), (needs i y); try reflexivity.
      destruct (current log x); reflexivity.
  Qed.

  Theorem lost_iff_required : forall log i next A (d : Rule A) v,
    annul_step log i next -> current log d = Some v ->
    (current next d = None <-> needs i d = true).
  Proof.
    intros log i next A d v H V.
    rewrite (one_change_all_depths _ _ _ H _ d), V.
    destruct (needs i d); intuition congruence.
  Qed.

  Theorem independent_unchanged : forall log i next A (d : Rule A),
    annul_step log i next -> needs i d = false -> current next d = current log d.
  Proof.
    intros log i next A d H N. now rewrite (one_change_all_depths _ _ _ H _ d), N.
  Qed.

  Theorem earlier_value_preserved : forall log i next A (d : Rule A),
    annul_step log i next ->
    current (firstn (length log) next) d = current log d.
  Proof.
    intros log i next A d H. now rewrite (proj1 (one_step_no_new_game _ _ _ H)).
  Qed.
End Rules.

Module Pairing.
  (* In this example the winners of two games are to meet.
     The second player's qualification can survive loss of the pair. *)
  Inductive Player := A | B | C | D.
  Inductive Meeting := AB | CD.
  Definition winner (i : nat) : @Rule Meeting Player Player :=
    project (@result Meeting Player) (source i).
  Definition pairing := combine (@pair Player Player) (winner 0) (winner 1).
  Definition before : list (@Event Meeting Player) :=
    [Posted (@note Meeting Player AB A); Posted (@note Meeting Player CD C)].
  Definition after := before ++ [Annul 0].

  Theorem pairing_loses_basis_in_one_step :
    annul_step before 0 after /\ length after = S (length before) /\
    current before pairing = Some (A,C) /\ current after pairing = None /\
    current after (winner 1) = Some C /\
    current (firstn (length before) after) pairing = Some (A,C) /\
    reports after = reports before.
  Proof.
    assert (H : annul_step before 0 after).
    { split; [exists (@note Meeting Player AB A)|]; reflexivity. }
    destruct (one_step_no_new_game _ _ _ H) as [_ [L [_ R]]].
    split; [exact H|]. split; [exact L|]. split; [reflexivity|].
    split; [now rewrite (one_change_all_depths _ _ _ H _ pairing)|].
    split; [now rewrite (independent_unchanged _ _ _ _ (winner 1) H eq_refl)|].
    split; [now rewrite (earlier_value_preserved _ _ _ _ pairing H)|exact R].
  Qed.
End Pairing.

(* The tournament has a single final under a fixed prescription.
   Here we project its prospective participants onto two places.
   The key of each place is a semifinal, never a report number. *)
Module FinalRole.
  Import Pairing ConcreteRoles.
  Definition Log := list (@Event Meeting Player).
  Definition replay : Log := after ++ [Posted (@note Meeting Player AB B)].

  Definition meeting_eq (x y : Meeting) : {x = y} + {x <> y}.
  Proof. decide equality. Defined.

  (* Look up live reports by the meeting named in each report.
     A list makes conflicting reports visible without choosing a winner. *)
  Definition at_index (log : Log) (m : Meeting) (i : nat) : list Player :=
    match read_at log i with
    | Some (r, Recorded) =>
        if meeting_eq (@location Meeting Player r) m
        then [@result Meeting Player r] else []
    | _ => []
    end.
  Definition winners (log : Log) (m : Meeting) :=
    flat_map (at_index log m) (seq 0 (length log)).

  Theorem winner_iff_live_report : forall log m x,
    In x (winners log m) <->
    exists i, read_at log i = Some (@note Meeting Player m x, Recorded).
  Proof.
    intros log m x. unfold winners. rewrite in_flat_map. split.
    - intros [i [_ H]]. exists i. unfold at_index in H.
      destruct (read_at log i) as [[[k y] [|]]|]; try contradiction.
      cbn in H. destruct (meeting_eq k m) as [E|N]; [|contradiction].
      destruct H as [H|[]]. now subst.
    - intros [i H]. exists i. split.
      + apply in_seq. split; [lia|].
        destruct (le_dec (length log) i) as [Bnd|Bnd]; [|lia].
        unfold read_at in H. rewrite skipn_all2 in H by exact Bnd. discriminate.
      + unfold at_index. rewrite H. cbn. destruct m; now left.
  Qed.

  Definition candidates (m : Meeting) (x : Player) : Prop :=
    match m, x with AB, A | AB, B | CD, C | CD, D => True | _, _ => False end.
  Definition game : System (LS L2) :=
    mkSystem (LS L2) (mkCriterion (LS L2) Player (fun _ => True) L2
      (or_introl eq_refl)) Unbounded UniquePerRole.
  Definition plan : Plan game.
  Proof.
    refine (make_plan game Meeting (fun m => mkRoleSpec Player
      (match m with AB => 0 | CD => 1 end) (candidates m) (Essential 1)) _ _).
    - intros [] [] E; try reflexivity; discriminate.
    - intros []; left; reflexivity.
  Defined.

  (* The filters give the two pools. One prescription selects their
     credited winners in every state, including a missing qualifier. *)
  Definition follows (log : Log) (s : State plan) :=
    forall m x, occupant plan s m = Some x <-> In x (winners log m).

  (* One prescription at tournament level, with no player or report
     index fixed in advance. It concerns the draw, not actual play. *)
  Definition final_pair (log : Log) (x y : Player) :=
    (exists i, read_at log i = Some (@note Meeting Player AB x, Recorded)) /\
    (exists j, read_at log j = Some (@note Meeting Player CD y, Recorded)).

  Theorem final_pair_iff_both_places : forall log s, follows log s ->
    forall x y, final_pair log x y <->
      occupant plan s AB = Some x /\ occupant plan s CD = Some y.
  Proof.
    intros log s H x y. unfold final_pair.
    rewrite (H AB x), (H CD y), !winner_iff_live_report. reflexivity.
  Qed.

  Theorem lineup_determined : forall log s t,
    follows log s -> follows log t ->
    forall m, occupant plan s m = occupant plan t m.
  Proof.
    intros log s t S T m.
    destruct (occupant plan s m) as [x|] eqn:E.
    - symmetry. apply T. now apply S.
    - destruct (occupant plan t m) as [x|] eqn:F; [|reflexivity].
      apply T in F. apply S in F. congruence.
  Qed.

  Definition first := fill plan (empty plan) AB A eq_refl (conj I I).
  Definition original := fill plan first CD C eq_refl (conj I I).
  Definition gap := release plan original AB.
  Definition revised := fill plan gap AB B (release_at plan original AB) (conj I I).

  Theorem one_prescription_three_states :
    follows before original /\ follows after gap /\ follows replay revised.
  Proof.
    unfold follows. split; [|split]; intros [] []; vm_compute; intuition congruence.
  Qed.

  Theorem two_places_throughout :
    (forall m : Key game plan, m = AB \/ m = CD) /\
    occupant plan original AB = Some A /\ occupant plan gap AB = None /\
    occupant plan revised AB = Some B /\
    (forall s, In s [original; gap; revised] -> occupant plan s CD = Some C) /\
    staffed plan original /\ ~ staffed plan gap /\ staffed plan revised.
  Proof.
    split; [intros []; [now left|now right]|]. split; [reflexivity|].
    split; [apply release_at|]. split; [reflexivity|]. split.
    - intros s [<-|[<-|[<-|[]]]]; reflexivity.
    - split; [intros [] _; reflexivity|]. split.
      + intro H. specialize (H AB eq_refl). discriminate.
      + intros [] _; reflexivity.
  Qed.

  (* Control: a frozen pair of source indices and a rule by meeting agree
     at the original draw. The replay distinguishes the prescriptions. *)
  Definition by_meeting (m : Meeting) (log : Log) := winners log m.
  Definition by_row (m : Meeting) (log : Log) :=
    at_index log m (match m with AB => 0 | CD => 1 end).

  Theorem original_rows_do_not_define_the_role :
    (forall m, by_row m before = by_meeting m before) /\
    (forall m, by_row m after = by_meeting m after) /\
    current replay pairing = None /\ current replay (winner 3) = Some B /\
    by_meeting AB replay = [B] /\ by_meeting CD replay = [C] /\
    ~ RoleIdentity.corresponds by_meeting by_row AB AB.
  Proof.
    split; [intros []; reflexivity|]. split; [intros []; reflexivity|].
    repeat split. intro H. specialize (H replay). discriminate.
  Qed.
End FinalRole.

Module MatchThreshold.
  Import Pairing.

  (* One final between the two qualifiers. The regulations supply a
     positive number of wins, fixed for the duration of this match. *)
  Record Target := to_wins { needed : nat; positive : 0 < needed }.
  Inductive Game := FirstWin | SecondWin | Draw.
  Inductive Status := Playing (a b : nat) | Won (p : Player).

  (* Read the score after each game and stop at the first winner. *)
  Definition by_score (xy : Player * Player) (n : Target)
      (s : Status) (g : Game) : Status :=
    match s with
    | Won p => Won p
    | Playing a b =>
        let a' := match g with FirstWin => S a | _ => a end in
        let b' := match g with SecondWin => S b | _ => b end in
        if needed n <=? a' then Won (fst xy)
        else if needed n <=? b' then Won (snd xy)
        else Playing a' b'
    end.

  (* Only the winner of the latest game can reach the target now. *)
  Definition step (xy : Player * Player) (n : Target)
      (s : Status) (g : Game) : Status :=
    match s, g with
    | Playing a b, FirstWin =>
        if S a =? needed n then Won (fst xy) else Playing (S a) b
    | Playing a b, SecondWin =>
        if S b =? needed n then Won (snd xy) else Playing a (S b)
    | _, _ => s
    end.

  Definition play (xy : Player * Player) (n : Target) (games : list Game) :=
    fold_left (step xy n) games (Playing 0 0).
  Definition valid (n : Target) (s : Status) :=
    match s with
    | Playing a b => a < needed n /\ b < needed n
    | Won _ => True
    end.

  Lemma step_valid : forall xy n s g, valid n s ->
    valid n (step xy n s g) /\ by_score xy n s g = step xy n s g.
  Proof.
    intros xy n [a b|p] g H; [|destruct g; split; easy].
    cbn in H. destruct g; unfold by_score, step;
      repeat match goal with
      | |- context [if ?x <=? ?y then _ else _] => destruct (Nat.leb_spec0 x y)
      | |- context [if ?x =? ?y then _ else _] => destruct (Nat.eqb_spec x y)
      end; try lia; split; cbn; intuition lia.
  Qed.

  Theorem live_below_target : forall xy n games, valid n (play xy n games).
  Proof.
    intros xy n games. induction games using rev_ind.
    - split; apply positive.
    - unfold play in *. rewrite fold_left_app. exact (proj1 (step_valid _ _ _ x IHgames)).
  Qed.

  Definition required (xy : Player * Player) (input : Target * list Game) :=
    fold_left (by_score xy (fst input)) (snd input) (Playing 0 0).
  Definition conduct (xy : Player * Player) (input : Target * list Game) :=
    play xy (fst input) (snd input).

  Theorem one_prescription : forall xy, RoleIdentity.corresponds required conduct xy xy.
  Proof.
    intros xy [n games]. unfold required, conduct, play. cbn [fst snd].
    induction games using rev_ind; [reflexivity|].
    rewrite !fold_left_app, IHgames.
    exact (proj2 (step_valid xy n _ x (live_below_target xy n games))).
  Qed.

  Theorem draw_unchanged : forall xy n games rest,
    play xy n (games ++ Draw :: rest) = play xy n (games ++ rest).
  Proof.
    intros. unfold play. rewrite !fold_left_app.
    destruct (fold_left _ games _); reflexivity.
  Qed.

  (* A suffix of the supplied list lies outside a finished match. *)
  Theorem stops_at_winner : forall xy n games p,
    play xy n games = Won p -> forall rest, play xy n (games ++ rest) = Won p.
  Proof.
    intros xy n games p H rest. unfold play in *. rewrite fold_left_app, H.
    induction rest as [|g rest IH]; [reflexivity|]. destruct g; exact IH.
  Qed.

  Definition one := to_wins 1 (Nat.lt_0_succ 0).
  Definition two := to_wins 2 (Nat.lt_0_succ 1).

  Theorem same_final_two_targets :
    FinalRole.final_pair FinalRole.replay B C /\
    play (B,C) one [FirstWin] = Won B /\
    play (B,C) two [FirstWin] = Playing 1 0 /\
    play (B,C) two [FirstWin; SecondWin] = Playing 1 1 /\
    play (B,C) two [FirstWin; SecondWin; SecondWin] = Won C.
  Proof.
    split; [|repeat split].
    apply (proj2 (FinalRole.final_pair_iff_both_places _ _
      (proj2 (proj2 FinalRole.one_prescription_three_states)) B C)).
    split; reflexivity.
  Qed.
End MatchThreshold.

Module FinalContest.
  Import Pairing FinalRole MatchThreshold ConcreteRoles.

  (* The match has its own scoring rules. A simultaneous crossing
     leaves the choice of a winner open until a further rule is given. *)
  Inductive Verdict := First | Second | Simultaneous.
  Inductive Local := Counting (a b : nat) | Reached (v : Verdict).
  Definition advance (n : Target) (credit : Game -> nat * nat)
      (s : Local) (g : Game) : Local :=
    match s with
    | Reached _ => s
    | Counting a b =>
        let '(u,v) := credit g in
        let a' := a + u in let b' := b + v in
        match needed n <=? a', needed n <=? b' with
        | true, true => Reached Simultaneous
        | true, false => Reached First
        | false, true => Reached Second
        | false, false => Counting a' b'
        end
    end.
  Definition contest n credit games :=
    fold_left (advance n credit) games (Counting 0 0).
  Definition wins (g : Game) :=
    match g with FirstWin => (1,0) | SecondWin => (0,1) | Draw => (0,0) end.
  (* Half a point is one unit. Reaching or exceeding four units suffices. *)
  Definition halves (g : Game) :=
    match g with FirstWin => (2,0) | SecondWin => (0,2) | Draw => (1,1) end.
  Definition four := to_wins 4 (Nat.lt_0_succ 3).

  (* The earlier match to N wins is recovered for all game histories. *)
  Theorem recovers_wins : forall xy n games,
    let old := play xy n games in
    match contest n wins games with
    | Counting a b => old = Playing a b
    | Reached First => old = Won (fst xy)
    | Reached Second => old = Won (snd xy)
    | Reached Simultaneous => False
    end.
  Proof.
    intros xy n games. induction games using rev_ind; [reflexivity|].
    pose proof (live_below_target xy n games) as H.
    unfold contest, play in *. rewrite !fold_left_app. cbn [fold_left].
    destruct (fold_left (advance n wins) games _) as [a b|[]];
      cbn zeta in IHgames; try contradiction;
      rewrite IHgames in H |- *; try (destruct x; reflexivity).
    cbn in H. destruct x; unfold step, advance, wins;
      rewrite ?Nat.add_0_r, ?Nat.add_1_r;
      repeat match goal with
      | |- context [if ?x <=? ?y then _ else _] => destruct (Nat.leb_spec0 x y)
      | |- context [if ?x =? ?y then _ else _] => destruct (Nat.eqb_spec x y)
      end; try lia; reflexivity.
  Qed.

  (* At tournament level the input is the verdict on the two assigned
     places. No move, game score or point scale is supplied here. *)
  Definition report (s : Local) : option Verdict :=
    match s with Counting _ _ => None | Reached v => Some v end.
  Definition expected (xy : Player * Player) (r : option Verdict) :=
    match r with
    | Some First => Some (fst xy)
    | Some Second => Some (snd xy)
    | _ => None
    end.
  Definition award (s : State plan) (r : option Verdict) :=
    match occupant plan s AB, occupant plan s CD, r with
    | Some x, Some _, Some First => Some x
    | Some _, Some y, Some Second => Some y
    | _, _, _ => None
    end.

  Theorem one_final_role : forall log s, follows log s -> forall x y,
    final_pair log x y <-> RoleIdentity.corresponds expected award (x,y) s.
  Proof.
    intros log s F x y. rewrite (final_pair_iff_both_places log s F x y).
    split.
    - intros [X Y] r. unfold award. rewrite X,Y. destruct r as [[]|]; reflexivity.
    - intro H. pose proof (H (Some First)) as X. pose proof (H (Some Second)) as Y.
      unfold award in X,Y. destruct (occupant plan s AB), (occupant plan s CD);
        cbn in X,Y; try discriminate; split; symmetry; [exact X|exact Y].
  Qed.

  Theorem winner_iff : forall s r p, award s r = Some p <->
    exists x y, occupant plan s AB = Some x /\ occupant plan s CD = Some y /\
      ((r = Some First /\ p = x) \/ (r = Some Second /\ p = y)).
  Proof.
    intros s r p. unfold award.
    destruct (occupant plan s AB) as [x|], (occupant plan s CD) as [y|], r as [[]|];
      split; try discriminate;
      try (intros [u [v [U [V [[E P]|[E P]]]]]]; congruence);
      intro H; exists x,y; intuition congruence.
  Qed.

  Theorem same_report_same_award : forall log s t x y,
    follows log s -> follows log t -> final_pair log x y ->
    forall (left right : list Game -> Local) h k,
      report (left h) = report (right k) ->
      award s (report (left h)) = award t (report (right k)).
  Proof.
    intros log s t x y F G P left right h k E.
    pose proof (proj1 (one_final_role log s F x y) P) as L.
    pose proof (proj1 (one_final_role log t G x y) P) as R.
    rewrite E. exact (eq_trans (eq_sym (L _)) (R _)).
  Qed.

  Definition by_wins := contest two wins.
  Definition by_points := contest four halves.
  Definition sample := [FirstWin; Draw; Draw].
  Theorem different_internal_rules :
    by_wins sample = Counting 1 0 /\ by_points sample = Reached First /\
    award revised (report (by_wins sample)) = None /\
    award revised (report (by_points sample)) = Some B /\
    by_wins [FirstWin; FirstWin] = Reached First /\
    award revised (report (by_wins [FirstWin; FirstWin])) = Some B /\
    ~ RoleIdentity.corresponds (fun f h => report (f h))
        (fun f h => report (f h)) by_wins by_points.
  Proof.
    repeat split. intro H. specialize (H sample). discriminate.
  Qed.

  Theorem points_boundary :
    by_points [Draw; Draw; Draw] = Counting 3 3 /\
    by_points [Draw; Draw; Draw; FirstWin] = Reached First /\
    by_points [Draw; Draw; Draw; SecondWin] = Reached Second /\
    by_points [Draw; Draw; Draw; Draw] = Reached Simultaneous /\
    (forall s, award s (Some Simultaneous) = None).
  Proof.
    repeat split. intro s. unfold award.
    destruct (occupant plan s AB), (occupant plan s CD); reflexivity.
  Qed.
End FinalContest.

Module FinalPurpose.
  Import Pairing FinalRole MatchThreshold FinalContest ConcreteRoles.

  (* The task precedes the choice of a scoring or acceptance rule.
     Only a claim of success is tested here. An interruption or the end
     of an individual game is not such a claim. *)
  Definition achieved (s : State plan) (z : Local) :=
    exists! p, award s (report z) = Some p.
  Definition respects_goal (s : State plan) (score : list Game -> Local)
      (accept : Local -> Prop) :=
    forall games, accept (score games) -> achieved s (score games).

  Definition decisive (z : Local) := z = Reached First \/ z = Reached Second.
  Definition threshold (z : Local) := exists v, z = Reached v.

  Theorem achieved_iff : forall s z,
    achieved s z <-> staffed plan s /\ decisive z.
  Proof.
    intros s z. split.
    - intros [p [H _]]. apply winner_iff in H.
      destruct H as [x [y [X [Y R]]]]. split.
      + intros [] _; unfold count; [rewrite X|rewrite Y]; reflexivity.
      + destruct R as [[R _]|[R _]]; destruct z as [a b|[]];
          try discriminate; [now left|now right].
    - intros [S D].
      destruct (essential_has_one plan s AB S eq_refl) as [x [X _]].
      destruct (essential_has_one plan s CD S eq_refl) as [y [Y _]].
      unfold achieved, award. rewrite X,Y.
      destruct D as [-> | ->]; [exists x | exists y]; split;
        try reflexivity; intros p H; injection H as E; exact E.
  Qed.

  (* A crossing alone licenses success exactly when simultaneous
     crossings cannot occur in the chosen scoring procedure. *)
  Theorem threshold_iff : forall s score, staffed plan s ->
    (respects_goal s score threshold <->
       forall games, score games <> Reached Simultaneous).
  Proof.
    intros s score ready. split.
    - intros H games E.
      specialize (H games (ex_intro _ Simultaneous E)).
      apply achieved_iff in H. rewrite E in H.
      destruct H as [_ [H|H]]; discriminate.
    - intros N games [v E]. apply achieved_iff. split; [exact ready|].
      rewrite E. destruct v; [now left|now right|exact (False_rect _ (N games E))].
  Qed.

  Theorem wins_threshold_suffices : forall s n, staffed plan s ->
    respects_goal s (contest n wins) threshold.
  Proof.
    intros s n ready. apply (proj2 (threshold_iff s _ ready)).
    intros games E. pose proof (recovers_wins (B,C) n games) as H.
    rewrite E in H. exact H.
  Qed.

  Theorem points_threshold_fails : forall s,
    threshold (by_points [Draw; Draw; Draw; Draw]) /\
    ~ achieved s (by_points [Draw; Draw; Draw; Draw]) /\
    ~ respects_goal s by_points threshold.
  Proof.
    intro s. set (games := [Draw; Draw; Draw; Draw]).
    assert (T : threshold (by_points games)) by (exists Simultaneous; reflexivity).
    assert (N : ~ achieved s (by_points games)).
    { intro H. apply achieved_iff in H. destruct H as [_ [H|H]]; discriminate. }
    exact (conj T (conj N (fun H => N (H games T)))).
  Qed.

  (* Success is possible and every accepted outcome has one winner.
     This says nothing about whether every match eventually succeeds. *)
  Theorem decisive_points : forall s, staffed plan s ->
    respects_goal s by_points decisive /\
    (exists games, by_points games = Reached First) /\
    (exists games, by_points games = Reached Second).
  Proof.
    intros s ready. split.
    - intros games H. apply achieved_iff. now split.
    - split; [exists [FirstWin; FirstWin]|exists [SecondWin; SecondWin]]; reflexivity.
  Qed.
End FinalPurpose.
End DependentRecords.

Print Assumptions DependentRecords.one_change_all_depths.
Print Assumptions DependentRecords.lost_iff_required.
Print Assumptions DependentRecords.independent_unchanged.
Print Assumptions DependentRecords.earlier_value_preserved.
Print Assumptions DependentRecords.Pairing.pairing_loses_basis_in_one_step.
Print Assumptions DependentRecords.FinalRole.winner_iff_live_report.
Print Assumptions DependentRecords.FinalRole.final_pair_iff_both_places.
Print Assumptions DependentRecords.FinalRole.lineup_determined.
Print Assumptions DependentRecords.FinalRole.one_prescription_three_states.
Print Assumptions DependentRecords.FinalRole.two_places_throughout.
Print Assumptions DependentRecords.FinalRole.original_rows_do_not_define_the_role.
Print Assumptions DependentRecords.MatchThreshold.step_valid.
Print Assumptions DependentRecords.MatchThreshold.live_below_target.
Print Assumptions DependentRecords.MatchThreshold.one_prescription.
Print Assumptions DependentRecords.MatchThreshold.draw_unchanged.
Print Assumptions DependentRecords.MatchThreshold.stops_at_winner.
Print Assumptions DependentRecords.MatchThreshold.same_final_two_targets.
Print Assumptions DependentRecords.FinalContest.recovers_wins.
Print Assumptions DependentRecords.FinalContest.one_final_role.
Print Assumptions DependentRecords.FinalContest.winner_iff.
Print Assumptions DependentRecords.FinalContest.same_report_same_award.
Print Assumptions DependentRecords.FinalContest.different_internal_rules.
Print Assumptions DependentRecords.FinalContest.points_boundary.
Print Assumptions DependentRecords.FinalPurpose.achieved_iff.
Print Assumptions DependentRecords.FinalPurpose.threshold_iff.
Print Assumptions DependentRecords.FinalPurpose.wins_threshold_suffices.
Print Assumptions DependentRecords.FinalPurpose.points_threshold_fails.
Print Assumptions DependentRecords.FinalPurpose.decisive_points.
