(* Audit, steps 4-5. Ordered events, possibly repeated participants.
   Communication channels, changed observations and distinct recipients
   are separate. The last tests compare individual responses with a
   team outcome, without assuming a general law for competing signals. *)
From Stdlib Require Import Relations List Bool Lia PeanoNat.
From ToS.foundation Require ReasoningConstitution KnowledgeCollective.
Import ListNotations.

Module Wave.
  Section Order.
    Context {E : Type} (tick : E -> nat) (edge : E -> E -> Prop).
    Hypothesis later : forall x y, edge x y -> tick x < tick y.

    Theorem path_later : forall x y, clos_trans E edge x y -> tick x < tick y.
    Proof.
      intros x y H. induction H as [x y H|x y z _ I _ J]; [now apply later|lia].
    Qed.

    Theorem event_order : ReasoningConstitution.OrderedDependence E edge.
    Proof. intros x H. pose proof (path_later x x H). lia. Qed.
  End Order.

  Module Team.
    Inductive Person := Coach | Captain | Winger | Reserve.
    Inductive Event := Signal | Relay | Position | Review | Unrelated.
    Definition who e :=
      match e with Signal | Review => Coach | Relay => Captain
                 | Position => Winger | Unrelated => Reserve end.
    Definition step e :=
      match e with Signal => 0 | Relay => 1 | Position => 2
                 | Review => 3 | Unrelated => 4 end.

    (* The captain repeats the signal. The winger can also see it
       directly. The coach observes the wing before deciding what next. *)
    Inductive channel (visible : bool) : Event -> Event -> Prop :=
    | tell : channel visible Signal Relay
    | see : visible = true -> channel visible Signal Position
    | hear : channel visible Relay Position
    | observe : channel visible Position Review.

    (* Compare two runs that differ only in the initial instruction.
       Position records whether the winger is wide. Review records
       whether the coach calls for a pass to that wing. *)
    Definition output (visible already_wide signal : bool) (e : Event) :=
      let relay := signal in
      let wide := already_wide || (visible && signal) || relay in
      match e with
      | Signal => signal | Relay => relay
      | Position => wide | Review => wide | Unrelated => false
      end.
    Definition changed v w e := output v w true e <> output v w false e.
    (* Keep channels between changed observations. A redundant channel
       need not be individually necessary for the change. *)
    Definition link v w x y := channel v x y /\ changed v w x /\ changed v w y.
    Definition reached v w := clos_trans Event (link v w) Signal.
    Definition affected v w person := exists e, reached v w e /\ who e = person.

    Lemma later_link : forall v w x y, link v w x y -> step x < step y.
    Proof. intros v w x y [H _]. destruct H; simpl; lia. Qed.

    Theorem no_return_to_event : forall v w,
      ReasoningConstitution.OrderedDependence Event (link v w).
    Proof. intros v w. exact (event_order step (link v w) (later_link v w)). Qed.

    Lemma reached_changed : forall v w e, reached v w e -> changed v w e.
    Proof.
      intros v w e H. eapply (KnowledgeCollective.reach_closed Event (link v w) (changed v w)).
      - intros x y [_ [_ Y]] _. exact Y.
      - exact H.
      - discriminate.
    Qed.

    Example two_routes :
      link true false Signal Position /\
      link true false Signal Relay /\ link true false Relay Position.
    Proof. unfold link. repeat split; first [constructor; reflexivity | discriminate]. Qed.

    Theorem captain_reached : forall v w, reached v w Relay.
    Proof. intros v w. apply t_step. split; [constructor|split; discriminate]. Qed.

    Theorem via_captain : forall v, reached v false Position.
    Proof.
      intro v. eapply t_trans with (y := Relay); [apply captain_reached|].
      apply t_step. split; [constructor|destruct v; split; discriminate].
    Qed.

    Example indirect_only :
      ~ channel false Signal Position /\ reached false false Position.
    Proof. split; [intro H; inversion H; discriminate|apply via_captain]. Qed.

    Theorem feedback : forall v,
      reached v false Review /\ who Review = who Signal /\
      step Signal < step Review /\ ~ reached v false Signal.
    Proof.
      intro v. split.
      - eapply t_trans with (y := Position).
        + apply via_captain.
        + apply t_step. split; [constructor|destruct v; split; discriminate].
      - split; [reflexivity|]. split; [simpl; lia|exact (no_return_to_event v false Signal)].
    Qed.

    Example no_change_despite_channels :
      channel true Signal Position /\ channel true Relay Position /\
      ~ reached true true Position /\ ~ reached true true Review.
    Proof.
      split; [constructor; reflexivity|]. split; [constructor|]. split;
        intro H; apply (reached_changed _ _ _ H); reflexivity.
    Qed.

    (* The list includes feedback to the initiating person, but never
       counts the initial signal itself as an effect. *)
    Definition recipients (w : bool) :=
      if w then [Captain] else [Captain; Winger; Coach].

    Theorem exact_recipients : forall v w x,
      In x (recipients w) <-> affected v w x.
    Proof.
      intros v w x. split.
      - destruct w; simpl.
        + intros [<-|[]]. exists Relay. split; [apply captain_reached|reflexivity].
        + intros [<-|[<-|[<-|[]]]].
          * exists Relay. split; [apply captain_reached|reflexivity].
          * exists Position. split; [apply via_captain|reflexivity].
          * exists Review. split; [exact (proj1 (feedback v))|reflexivity].
      - intros [e [H <-]]. pose proof (reached_changed _ _ _ H) as C.
        pose proof (path_later step _ (later_link v w) _ _ H) as T.
        destruct w, e; simpl in *; first [tauto | lia | exfalso; apply C; reflexivity].
    Qed.

    Theorem distinct_recipients : forall w, NoDup (recipients w).
    Proof. intros []; simpl; repeat constructor; simpl; intuition discriminate. Qed.
  End Team.

  Module Mediation.
    (* One instruction, one captain, one player. The rule prescribes
       whether to relay this instruction in the current situation.
       The captain may fail to notice the cue or read it differently. *)
    Inductive Direction := Wide | Inside.
    Inductive Manner := Quiet | Ordinary | Emphatic.
    Record Captain := captain {
      notices : bool;
      reads : Direction -> Direction;
      manner : Manner
    }.
    Definition message := (Direction * Manner)%type.
    Definition relay (required : bool) (c : Captain) (d : Direction) : option message :=
      if required && notices c then Some (reads c d, manner c) else None.
    Definition content (m : option message) := option_map fst m.
    Definition complies (required : bool) (d : Direction) (m : option message) :=
      content m = if required then Some d else None.

    Theorem rule_and_bearer : forall required c d,
      complies required d (relay required c d) <->
      (required = true -> notices c = true /\ reads c d = d).
    Proof.
      intros [] [[] read style] d; unfold complies, content, relay; simpl;
        intuition congruence.
    Qed.

    (* The same observable silence may be required or a missed cue. *)
    Example silence_depends_on_rule : forall read style d,
      let c := captain false read style in
      relay false c d = None /\ relay true c d = None /\
      complies false d (relay false c d) /\ ~ complies true d (relay true c d).
    Proof. intros. repeat split; discriminate. Qed.

    (* A local measure: distance moved from the no-cue position during
       a fixed interval. The player response is a parameter. The
       experiment compares single routes, not competing instructions. *)
    Definition strength (response : Manner -> nat) (m : option message) :=
      match m with None => 0 | Some (_, style) => response style end.
    Definition direct d : option message := Some (d,Ordinary).
    Definition faithful style := captain true (fun d => d) style.
    Definition reverse d := match d with Wide => Inside | Inside => Wide end.

    Theorem same_content : forall style d,
      content (relay true (faithful style) d) = content (direct d).
    Proof. reflexivity. Qed.

    Theorem distortion_can_preserve_strength : forall response style d,
      let accurate := relay true (faithful style) d in
      let distorted := relay true (captain true reverse style) d in
      content accurate <> content distorted /\
      strength response accurate = strength response distorted.
    Proof. intros response style []; split; [discriminate|reflexivity|discriminate|reflexivity]. Qed.

    Definition example_player style :=
      match style with Quiet => 1 | Ordinary => 2 | Emphatic => 3 end.
    Example weaker_and_stronger :
      let via style := strength example_player (relay true (faithful style) Wide) in
      let baseline := strength example_player (direct Wide) in
      via Quiet = 1 /\ baseline = 2 /\ via Emphatic = 3 /\
      via Quiet < baseline /\ baseline < via Emphatic.
    Proof. cbn. lia. Qed.

    Example stronger_and_distorted :
      let m := relay true (captain true reverse Emphatic) Wide in
      content m = Some Inside /\ ~ complies true Wide m /\
      strength example_player (direct Wide) < strength example_player m.
    Proof. split; [reflexivity|]. split; [discriminate|cbn; lia]. Qed.

    Theorem zero_response_not_silence : forall response style d,
      response style = 0 ->
      let m := relay true (faithful style) d in
      m <> None /\ strength response m = strength response None.
    Proof. intros response style d R. split; [discriminate|exact R]. Qed.

    (* Return to the earlier binary position experiment. Restrict the
       two routes to the SAME directive. No arbitration rule is assumed. *)
    Definition position (visible already_wide : bool) (m : option message) :=
      already_wide || visible ||
      match content m with Some Wide => true | _ => false end.

    Theorem previous_position : forall visible already_wide style,
      position visible already_wide (relay true (faithful style) Wide) =
      Team.output visible already_wide true Team.Position.
    Proof. intros [] [] style; reflexivity. Qed.

    Theorem stopped_branch : forall v w c,
      position v w (relay false c Wide) = (w || v).
    Proof. intros [] [] c; reflexivity. Qed.

    Theorem relay_changes_position_iff : forall v w style,
      let c := faithful style in
      position v w (relay true c Wide) <> position v w (relay false c Wide) <->
      v = false /\ w = false.
    Proof. intros [] [] style; cbn; intuition congruence. Qed.
  End Mediation.

  Module JointSignals.
    (* The coach calls for attack, the captain for retreat. Hold the
       player and situation fixed within each comparison. The alternative
       actions are inputs to the experiment, not inferred from the play. *)
    Inductive Move := Attack | Retreat.
    Record Action := act { direction : Move; start : nat }.
    Record Responses := responses {
      together : Action;
      coach_only : Action;
      captain_only : Action
    }.
    Definition turns (both alone : Action) := direction both <> direction alone.
    Definition gap (both alone : Action) :=
      (start both - start alone) + (start alone - start both).

    Theorem same_action : forall a b,
      a = b <-> direction a = direction b /\ gap a b = 0.
    Proof.
      intros [d t] [d' t']; unfold gap; cbn. split.
      - intros H. inversion H. split; [reflexivity|lia].
      - intros [-> H]. f_equal. lia.
    Qed.

    (* A family of possible responses, not a model of obedience. *)
    Definition play (t : nat) (without_captain : Action) :=
      responses (act Attack t) without_captain (act Retreat t).

    Example different_effects : forall t delay, 0 < delay ->
      let r := play (t + delay) (act Attack t) in
      turns (together r) (captain_only r) /\
      gap (together r) (captain_only r) = 0 /\
      ~ turns (together r) (coach_only r) /\
      gap (together r) (coach_only r) = delay.
    Proof. intros t delay H. unfold turns, gap. cbn. repeat split; congruence || lia. Qed.

    Theorem timing_not_identified :
      ~ exists estimate : Action -> nat, forall r,
        estimate (together r) = gap (together r) (coach_only r).
    Proof.
      intros [f H].
      pose proof (H (play 3 (act Attack 1))) as H1.
      pose proof (H (play 3 (act Attack 3))) as H2.
      unfold gap in H1, H2. cbn in H1, H2. congruence.
    Qed.

    Theorem turn_not_identified :
      ~ exists infer : Action -> Prop, forall r,
        infer (together r) <-> turns (together r) (coach_only r).
    Proof.
      intros [f H].
      apply (proj1 (H (play 3 (act Attack 3)))).
      - apply (proj2 (H (play 3 (act Retreat 3)))). discriminate.
      - reflexivity.
    Qed.
  End JointSignals.

  Module PlayerReply.
    Import JointSignals.
    (* Outward manifestations only. The player chooses how to respond.
       Neither a motive nor an amount of will is encoded by a call. *)
    Record Episode := episode { motion : Action; call : option Move }.

    (* With all other inputs fixed, when does the player's movement
       alone suffice to predict a teammate's observed response? *)
    Theorem motion_suffices : forall (B : Type) (follow : Episode -> B),
      (exists f : Action -> B, forall e, follow e = f (motion e)) <->
      (forall e e', motion e = motion e' -> follow e = follow e').
    Proof.
      intros B follow. split.
      - intros [f H] e e' E. now rewrite H, (H e'), E.
      - intro H. exists (fun a => follow (episode a None)).
        intro e. apply H. reflexivity.
    Qed.

    (* In this paired example the player keeps attacking. When urged
       to retreat, the player also calls a teammate forward. Without
       a call the teammate would stay back. Both replies are stipulated. *)
    Definition teammate (e : Episode) :=
      match call e with Some m => m | None => Retreat end.
    Definition keeps_attacking t := episode (act Attack t) None.
    Definition calls_forward t := episode (act Attack t) (Some Attack).

    Example onward_despite_same_motion : forall t,
      motion (keeps_attacking t) = motion (calls_forward t) /\
      teammate (keeps_attacking t) = Retreat /\
      teammate (calls_forward t) = Attack.
    Proof. intros. repeat split. Qed.

    Theorem motion_insufficient_for_teammate :
      ~ exists f : Action -> Move, forall e, teammate e = f (motion e).
    Proof.
      intro H.
      pose proof (proj1 (motion_suffices Move teammate) H
        (keeps_attacking 1) (calls_forward 1) eq_refl) as E.
      discriminate.
    Qed.
  End PlayerReply.

  Module TeamStart.
    (* A drill starts as soon as all three recipients are ready. Compare
       runs within an episode by removing one source's cue at a time.
       Each readiness time already includes direct and relayed effects. *)
    Record Times := times { first : nat; second : nat; third : nat }.
    Definition start (t : Times) :=
      Nat.max (first t) (Nat.max (second t) (third t)).
    Definition gap (a b : nat) := (a - b) + (b - a).
    Definition shifts (a b : Times) :=
      times (gap (first a) (first b)) (gap (second a) (second b))
            (gap (third a) (third b)).

    Theorem start_shift_bound : forall a b,
      gap (start a) (start b) <= start (shifts a b).
    Proof.
      intros [x y z] [u v w]. unfold start, shifts, gap. cbn. lia.
    Qed.

    Record Episode := episode {
      both : Times;
      without_captain : Times;
      without_player : Times
    }.
    Definition individual (e : Episode) :=
      (shifts (both e) (without_captain e), shifts (both e) (without_player e)).
    (* The start time is one observation of the group. Changes in a
       participant's preparation are already results in their own right. *)
    Definition start_shifts (e : Episode) :=
      (gap (start (both e)) (start (without_captain e)),
       gap (start (both e)) (start (without_player e))).

    (* No rule generating the six responses is postulated. In both
       episodes, neither omission makes any participant ready later. *)
    Definition one := episode (times 6 6 4) (times 4 4 4) (times 6 6 1).
    Definition two := episode (times 4 4 7) (times 2 2 7) (times 4 4 4).

    Example same_individual_shifts :
      individual one = (times 2 2 0, times 0 0 3) /\
      individual two = individual one.
    Proof. split; reflexivity. Qed.

    Example reversed_start_effects :
      start_shifts one = (2, 0) /\ start_shifts two = (0, 3).
    Proof. split; reflexivity. Qed.

    (* Even restricting the question to delays, no comparison using
       these two profiles alone works for all such episodes. *)
    Definition no_later (a b : Times) :=
      first a <= first b /\ second a <= second b /\ third a <= third b.
    Definition delays_only (e : Episode) :=
      no_later (without_captain e) (both e) /\
      no_later (without_player e) (both e).
    Theorem shifts_do_not_rank_start_effects :
      ~ exists rank : Times * Times -> Prop, forall e, delays_only e ->
          (rank (individual e) <-> fst (start_shifts e) > snd (start_shifts e)).
    Proof.
      intros [rank H].
      assert (A : delays_only one) by (compute; repeat split; lia).
      assert (B : delays_only two) by (compute; repeat split; lia).
      assert (R : rank (individual one)).
      { apply (proj2 (H one A)). rewrite (proj1 reversed_start_effects). cbn. lia. }
      rewrite <- (proj2 same_individual_shifts) in R.
      apply (proj1 (H two B)) in R.
      rewrite (proj2 reversed_start_effects) in R. cbn in R. lia.
    Qed.

    (* Once ready, each participant waits until the group starts.
       The readiness time and the remaining wait partition one interval. *)
    Definition waiting (t : Times) :=
      times (start t - first t) (start t - second t) (start t - third t).

    Theorem time_partition : forall t,
      first t + first (waiting t) = start t /\
      second t + second (waiting t) = start t /\
      third t + third (waiting t) = start t.
    Proof. intros [x y z]. unfold waiting, start. cbn. lia. Qed.

    Theorem fixed_start_same_shift : forall a b, start a = start b ->
      shifts (waiting a) (waiting b) = shifts a b.
    Proof.
      intros a b E.
      pose proof (time_partition a) as A.
      pose proof (time_partition b) as B.
      unfold shifts, gap. f_equal; lia.
    Qed.

    Example changed_work_same_start :
      let a := without_captain two in
      let b := both two in
      start a = 7 /\ start b = 7 /\
      a <> b /\ waiting a = times 5 5 0 /\ waiting b = times 3 3 0.
    Proof. cbn. repeat split; discriminate. Qed.
  End TeamStart.

  Module SharedResult.
    (* One match, one kind of event. The same interception keeps its
       identifier across observations. Attribution is a separate input:
       neither the identity nor the importance of a cause is inferred. *)
    Inductive Route := Direct | Mediated.
    Definition results (observations : list nat) := nodup Nat.eq_dec observations.
    Definition involved (routes : nat -> list Route) (id : nat) :=
      match routes id with [] => false | _ => true end.
    Definition for_role routes observations :=
      filter (involved routes) (results observations).

    Theorem exact_role_results : forall routes obs id,
      In id (for_role routes obs) <-> In id obs /\ routes id <> [].
    Proof.
      intros routes obs id. unfold for_role, results.
      rewrite filter_In, nodup_In. unfold involved.
      destruct (routes id); intuition congruence.
    Qed.

    Theorem no_double_count : forall routes obs,
      NoDup (results obs) /\ NoDup (for_role routes obs).
    Proof.
      intros. unfold for_role, results. split.
      - apply NoDup_nodup.
      - apply NoDup_filter, NoDup_nodup.
    Qed.

    (* An event common to two roles occurs twice in the sum of their
       counts. Their union need not cover all recorded team events. *)
    Theorem overlap : forall a b obs,
      length (for_role a obs) + length (for_role b obs) =
      length (filter (fun id => involved a id || involved b id) (results obs)) +
      length (filter (fun id => involved a id && involved b id) (results obs)).
    Proof.
      intros a b obs. unfold for_role. generalize (results obs).
      intro ids. induction ids as [|id rest IH]; [reflexivity|].
      cbn [filter]. destruct (involved a id), (involved b id); cbn; lia.
    Qed.

    (* For each interception in this exercise, the keeper's instruction
       changed the defender's position and the defender won the ball. *)
    Definition keeper (_ : nat) := [Mediated].
    Definition defender (_ : nat) := [Direct].

    Example one_interception : forall id,
      let obs := [id; id] in
      for_role keeper obs = [id] /\ for_role defender obs = [id] /\
      results obs = [id].
    Proof.
      intro id. unfold for_role, results. cbn.
      destruct (Nat.eq_dec id id); [repeat split|congruence].
    Qed.

    Example two_interceptions : forall i j, i <> j ->
      let obs := [i; i; j; j] in
      for_role keeper obs = [i; j] /\ for_role defender obs = [i; j] /\
      results obs = [i; j].
    Proof.
      intros i j H. unfold for_role, results. cbn.
      repeat match goal with
      | |- context [Nat.eq_dec ?x ?y] => destruct (Nat.eq_dec x y); cbn; try congruence
      end. repeat split.
    Qed.
  End SharedResult.

  Module Interception.
    (* One defender, one pass. Some t means the defender reaches the
       passing lane at tick t; None means no such action. In this drill
       arriving by the deadline suffices. No other player can substitute. *)
    Definition in_time (deadline : nat) (arrival : option nat) : Prop :=
      match arrival with Some t => t <= deadline | None => False end.

    (* Remove one action at a time. The caller supplies ALL admissible
       responses under that omission, not a sample of past plays. An
       empty list cannot witness necessity. No probabilities are assumed. *)
    Definition required (deadline : nat) (actual : option nat)
        (without : list (option nat)) :=
      in_time deadline actual /\ without <> [] /\
      forall r, In r without -> ~ in_time deadline r.

    Theorem timely_alternative : forall deadline actual without t,
      In (Some t) without -> t <= deadline ->
      ~ required deadline actual without.
    Proof. intros d a w t H T [_ [_ N]]. exact (N (Some t) H T). Qed.

    Theorem stricter_deadline : forall early late actual without,
      early <= late -> in_time early actual ->
      required late actual without -> required early actual without.
    Proof.
      intros early late a w L A [_ [W N]]. split; [exact A|].
      split; [exact W|]. intros [t|] I H; [apply (N (Some t) I)|exact H].
      cbn in *. lia.
    Qed.

    (* The pass can be cut out through tick 3. With both actions the
       defender arrives at tick 2. Without the defender no one acts. *)
    Definition no_defender : list (option nat) := [None].
    Definition too_late := [None; Some 4].
    Definition can_make_it := [None; Some 3].

    Example both_actions_required :
      In (Some 4) too_late /\
      required 3 (Some 2) too_late /\ required 3 (Some 2) no_defender.
    Proof.
      split; [right; left; reflexivity|]. split.
      - split; [cbn; lia|]. split; [discriminate|].
        intros r [<-|[<-|[]]]; cbn; [tauto|lia].
      - split; [cbn; lia|]. split; [discriminate|].
        intros r [<-|[]]. cbn. tauto.
    Qed.

    Example alternative_changes_necessity :
      ~ required 3 (Some 2) can_make_it /\
      required 3 (Some 2) no_defender.
    Proof.
      split; [apply (timely_alternative _ _ _ 3); cbn; auto|].
      exact (proj2 (proj2 both_actions_required)).
    Qed.

    (* Being in position by tick 2 is more demanding than cutting out
       the pass by tick 3. The pass itself is the same in both tests. *)
    Example needed_for_earlier_position :
      required 2 (Some 2) can_make_it /\ ~ required 3 (Some 2) can_make_it.
    Proof.
      split; [|exact (proj1 alternative_changes_necessity)].
      split; [cbn; lia|]. split; [discriminate|].
      intros r [<-|[<-|[]]]; cbn; [tauto|lia].
    Qed.
  End Interception.
End Wave.

Print Assumptions Wave.path_later.
Print Assumptions Wave.event_order.
Print Assumptions Wave.Team.later_link.
Print Assumptions Wave.Team.no_return_to_event.
Print Assumptions Wave.Team.reached_changed.
Print Assumptions Wave.Team.two_routes.
Print Assumptions Wave.Team.captain_reached.
Print Assumptions Wave.Team.via_captain.
Print Assumptions Wave.Team.indirect_only.
Print Assumptions Wave.Team.feedback.
Print Assumptions Wave.Team.no_change_despite_channels.
Print Assumptions Wave.Team.exact_recipients.
Print Assumptions Wave.Team.distinct_recipients.
Print Assumptions Wave.Mediation.rule_and_bearer.
Print Assumptions Wave.Mediation.silence_depends_on_rule.
Print Assumptions Wave.Mediation.same_content.
Print Assumptions Wave.Mediation.distortion_can_preserve_strength.
Print Assumptions Wave.Mediation.weaker_and_stronger.
Print Assumptions Wave.Mediation.stronger_and_distorted.
Print Assumptions Wave.Mediation.zero_response_not_silence.
Print Assumptions Wave.Mediation.previous_position.
Print Assumptions Wave.Mediation.stopped_branch.
Print Assumptions Wave.Mediation.relay_changes_position_iff.
Print Assumptions Wave.JointSignals.same_action.
Print Assumptions Wave.JointSignals.different_effects.
Print Assumptions Wave.JointSignals.timing_not_identified.
Print Assumptions Wave.JointSignals.turn_not_identified.
Print Assumptions Wave.PlayerReply.motion_suffices.
Print Assumptions Wave.PlayerReply.onward_despite_same_motion.
Print Assumptions Wave.PlayerReply.motion_insufficient_for_teammate.
Print Assumptions Wave.TeamStart.start_shift_bound.
Print Assumptions Wave.TeamStart.same_individual_shifts.
Print Assumptions Wave.TeamStart.reversed_start_effects.
Print Assumptions Wave.TeamStart.shifts_do_not_rank_start_effects.
Print Assumptions Wave.TeamStart.time_partition.
Print Assumptions Wave.TeamStart.fixed_start_same_shift.
Print Assumptions Wave.TeamStart.changed_work_same_start.
Print Assumptions Wave.SharedResult.exact_role_results.
Print Assumptions Wave.SharedResult.no_double_count.
Print Assumptions Wave.SharedResult.overlap.
Print Assumptions Wave.SharedResult.one_interception.
Print Assumptions Wave.SharedResult.two_interceptions.
Print Assumptions Wave.Interception.timely_alternative.
Print Assumptions Wave.Interception.stricter_deadline.
Print Assumptions Wave.Interception.both_actions_required.
Print Assumptions Wave.Interception.alternative_changes_necessity.
Print Assumptions Wave.Interception.needed_for_earlier_position.
