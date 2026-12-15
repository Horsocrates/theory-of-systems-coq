(* A soft system can have an occupied role whose holder fails its
   admission test. Occupancy is supplied as a fact about performance,
   not inferred from an unchecked name on a sheet. *)
From Stdlib Require Import List Lia PeanoNat Arith.Compare_dec.
From ToS Require Import TheoryOfSystems_Core_ERR Roles.
From ToS.foundation Require KnowledgeIdentityRoles.
Require ExecutionPhase RelativeHierarchy.
Import ConcreteRoles.

Module Actual.
Section Places.
  Context {L : Level} {S : System L} (p : Plan S).

  (* Keep exactly the keys of the existing plan and the same domain.
     Drop only the evidence of eligibility attached to a checked state. *)
  Record Facts := observed { who : Key S p -> option (ElemOf L S) }.
  Definition vacant := observed (fun _ => None).
  Definition admits_all (a : Facts) :=
    forall k x, who a k = Some x -> eligible p k x.

  Theorem vacancy_or_one : forall a k,
    who a k = None \/ exists! x, who a k = Some x.
  Proof.
    intros a k. destruct (who a k) as [x|]; [right|now left].
    exists x. split; congruence.
  Qed.

  Definition enter (a : Facts) (k : Key S p) (x : ElemOf L S)
      (_ : who a k = None) : Facts :=
    observed (fun j => if key_eq p j k then Some x else who a j).

  Theorem enter_at : forall a k x free,
    who (enter a k x free) k = Some x.
  Proof. intros. simpl. destruct (key_eq p k k); congruence. Qed.

  Theorem enter_other : forall a k x free j, j <> k ->
    who (enter a k x free) j = who a j.
  Proof. intros. simpl. destruct (key_eq p j k); congruence. Qed.

  Theorem admission_after_entry : forall a k x free,
    admits_all (enter a k x free) <-> admits_all a /\ eligible p k x.
  Proof.
    intros a k x free. split.
    - intro H. split.
      + intros j y Y. destruct (key_eq p j k) as [->|N]; [congruence|].
        apply (H j y). rewrite enter_other; assumption.
      + apply (H k x). apply enter_at.
    - intros [old ok] j y Y. destruct (key_eq p j k) as [->|N].
      + rewrite enter_at in Y. injection Y as E. now subst y.
      + apply (old j y). rewrite enter_other in Y; assumption.
  Qed.

  (* Exact representation, including vacancies. No equality of functions
     or equality of proofs is needed. Eligibility is the test of this
     plan, not a general test of the entire appointment procedure. *)
  Theorem checked_iff : forall a,
    (exists s : State p, forall k, occupant p s k = who a k) <-> admits_all a.
  Proof.
    intros a. split.
    - intros [s E] k x H. apply (qualified p s k x). now rewrite E.
    - intro H. exists (make_state p (who a) H). intro k. reflexivity.
  Qed.

  Definition assess {A : Type} (a : Facts) (k : Key S p)
      (test : ElemOf L S -> A) := option_map test (who a k).

  Theorem assessment_absent_iff : forall A a k (test : ElemOf L S -> A),
    assess a k test = None <-> who a k = None.
  Proof.
    intros. unfold assess. destruct (who a k); simpl; intuition congruence.
  Qed.

  Theorem checked_phase_preserved : forall (s : State p) obs k,
    assess (observed (occupant p s)) k (fun x => (x, obs k x)) =
      ExecutionPhase.Execution.at_step p s obs k.
  Proof. intros. reflexivity. Qed.
End Places.
End Actual.

Module GameB.
  Import Actual RelativeHierarchy.RefereeAppointment RelativeHierarchy.GameSignal
         RelativeHierarchy.MoveReview RelativeHierarchy.Officiating.
  Definition p := board panel.
  Definition presiding (x : Name) : Facts p :=
    enter p (vacant p) tt x eq_refl.

  (* In this particular plan, the only admission requirement beyond the
     common domain is a seat on the tournament panel. *)
  Theorem appointment_iff_pool : forall x,
    admits_all p (presiding x) <-> pool panel x.
  Proof.
    intro x. unfold presiding. rewrite admission_after_entry. split.
    - intros [_ [_ H]]. exact H.
    - intro H. split; [intros k y E; discriminate|exact (conj I H)].
  Qed.

  Theorem outsider_really_occupies :
    who p (presiding Chris) tt = Some Chris /\
    ~ admits_all p (presiding Chris) /\
    ~ exists s : State p, forall k, occupant p s k = who p (presiding Chris) k.
  Proof.
    assert (bad : ~ admits_all p (presiding Chris)).
    { rewrite appointment_iff_pool. intros [E|E]; discriminate. }
    split; [exact (enter_at p (vacant p) tt Chris eq_refl)|]. split; [exact bad|].
    now rewrite checked_iff.
  Qed.

  (* A fixed episode: the request is understood and the disputed move
     actually breaks the rule. Success here means checking the move and
     applying the prescribed consequence. No inference about the event's
     recognition of the game result, or a person's general competence. *)
  Definition Response := Stage -> option Action.
  Definition goal_met (acts : Response) : bool :=
    match acts (BeforeReview Understood), acts (AfterReview BreachEstablished) with
    | Some CheckMove, Some ApplyConsequence => true
    | _, _ => false
    end.
  Definition result (a : Facts p) (acts : Name -> Response) :=
    assess p a tt (fun x => goal_met (acts x)).

  (* Alternative scenarios for the actual bearer. The rule gives the
     successful trace. In the other trace the call goes unanswered. *)
  Definition followed (_ : Name) : Response := instruction tt.
  Definition missed (_ : Name) : Response := fun _ => None.

  Theorem either_outcome_for_same_appointment : forall x,
    result (presiding x) followed = Some true /\
    result (presiding x) missed = Some false.
  Proof. intro x. split; reflexivity. Qed.

  Theorem opposite_cases :
    (~ admits_all p (presiding Chris) /\ result (presiding Chris) followed = Some true) /\
    (admits_all p (presiding Alex) /\ result (presiding Alex) missed = Some false).
  Proof.
    split.
    - split; [exact (proj1 (proj2 outsider_really_occupies))|reflexivity].
    - split; [apply appointment_iff_pool; exact alex_in|reflexivity].
  Qed.

  Theorem vacancy_has_no_personal_result :
    (forall acts, result (vacant p) acts = None) /\
    ~ staffed p (empty p).
  Proof.
    split; [reflexivity|]. intro H. specialize (H tt eq_refl). discriminate.
  Qed.
End GameB.

(* Compare the same game at two levels. Locally the objective is to
   follow the prescribed decision at each recorded stage. At tournament
   level it is to obtain a credited result in the scheduled meeting.
   All conditions for credit other than panel membership are held fixed. *)
Module TournamentResult.
  Import Actual GameB RelativeHierarchy.RefereeAppointment
         RelativeHierarchy.MoveReview RelativeHierarchy.Officiating.

  Definition decision_eq (a b : option Action) : {a = b} + {a <> b}.
  Proof. decide equality. decide equality. Defined.

  Fixpoint correct (acts : Response) (steps : list Stage) : nat :=
    match steps with
    | nil => 0
    | s :: rest =>
        if decision_eq (acts s) (need EnforceGameRules s)
        then S (correct acts rest) else correct acts rest
    end.

  Theorem score_bound : forall acts steps, correct acts steps <= length steps.
  Proof.
    intros acts steps. induction steps as [|s rest IH]; [reflexivity|].
    cbn [correct length]. destruct (decision_eq _ _); lia.
  Qed.

  Theorem all_decisions_correct : forall x steps,
    correct (followed x) steps = length steps.
  Proof.
    intros x steps. induction steps as [|s rest IH]; [reflexivity|].
    cbn [correct length]. destruct (decision_eq _ _) as [E|N].
    - now rewrite IH.
    - exfalso. apply N. destruct s as [[]|[]]; reflexivity.
  Qed.

  (* A policy specifies what happens to the first result when the
     organiser appoints someone outside the panel. It never changes
     either the actual bearer or the correctness of their decisions. *)
  Inductive Ruling := CreditFirst | RequireReplay.

  Definition admission_dec (x : Name) :
    {admits_all p (presiding x)} + {~ admits_all p (presiding x)}.
  Proof.
    destruct x.
    - left. apply appointment_iff_pool. exact alex_in.
    - left. apply appointment_iff_pool. exact boris_in.
    - right. exact (proj1 (proj2 outsider_really_occupies)).
  Defined.

  (* The outcome of applying the policy to established facts. It does
     not specify the standing of a report before the discovery. *)
  Definition ruling (outside : Ruling) (x : Name) : Ruling :=
    if admission_dec x then CreditFirst else outside.

  Theorem strict_credit_iff : forall x,
    ruling RequireReplay x = CreditFirst <-> admits_all p (presiding x).
  Proof.
    intro x. unfold ruling. destruct (admission_dec x) as [H|N].
    - split; [intro; exact H|intro; reflexivity].
    - split; [discriminate|intro H; contradiction].
  Qed.

  Theorem same_maximum_different_results : forall steps,
    correct (followed Alex) steps = length steps /\
    correct (followed Chris) steps = length steps /\
    ruling RequireReplay Alex = CreditFirst /\
    ruling RequireReplay Chris = RequireReplay.
  Proof. intro steps. rewrite !all_decisions_correct. repeat split. Qed.

  Theorem score_alone_cannot_decide : forall steps,
    ~ exists decide : nat -> Ruling, forall x,
      decide (correct (followed x) steps) = ruling RequireReplay x.
  Proof.
    intros steps [decide H].
    pose proof (H Alex) as A. pose proof (H Chris) as C.
    rewrite all_decisions_correct in A, C.
    change (decide (length steps) = CreditFirst) in A.
    change (decide (length steps) = RequireReplay) in C. congruence.
  Qed.

  Theorem rule_matters :
    ~ admits_all p (presiding Chris) /\
    ruling CreditFirst Chris = CreditFirst /\
    ruling RequireReplay Chris = RequireReplay.
  Proof. split; [exact (proj1 (proj2 outsider_really_occupies))|repeat split]. Qed.

  (* A ruling is not an expenditure. None denotes the baseline without
     a replay. A positive expense is a separate fact of the case. *)
  Definition total_spent (initial : nat) (replay_paid : option nat) :=
    match replay_paid with None => initial | Some c => initial + c end.

  Theorem realised_extra_cost : forall initial c, 0 < c ->
    total_spent initial None < total_spent initial (Some c) /\
    total_spent initial (Some c) - total_spent initial None = c.
  Proof. intros. unfold total_spent. lia. Qed.
End TournamentResult.

(* One scheduled meeting, two distinct games actually played. The domain
   is restricted to games of this pairing. Eligibility for the meeting
   and recognition of a finished game's result are separate tests. *)
Module MeetingHistory.
  Import ListNotations RelativeHierarchy.RefereeAppointment TournamentResult.
  Module T := RelativeHierarchy.Tournament.
  Inductive Instance := Original | Rematch.

  Definition event : System (T.local_rank L2 T.Whole) :=
    mkSystem (LS L3)
      (mkCriterion (LS L3) Instance (fun _ => True) (T.local_rank L2 T.MeetingB)
        (or_introl eq_refl)) Unbounded UniquePerRole.

  (* Project onto just the meeting in question. Its necessity is a
     parameter, held fixed when the bearer changes. *)
  Definition meeting (mandatory : bool) : Plan event.
  Proof.
    refine (make_plan event unit (fun _ => mkRoleSpec Instance 0
      (fun _ => True) (if mandatory then Essential 1 else Optional)) _ _).
    - intros [] [] _. reflexivity.
    - intros []. destruct mandatory; [left|right]; reflexivity.
  Defined.

  Definition first_game (m : bool) : State (meeting m) :=
    fill (meeting m) (empty (meeting m)) tt Original eq_refl (conj I I).
  (* The author identifies this state with the actual interval between
     annulment and replay. Release alone would not imply such an interval. *)
  Definition cleared (m : bool) := release (meeting m) (first_game m) tt.
  Definition second_game (m : bool) : State (meeting m) :=
    fill (meeting m) (cleared m) tt Rematch
      (release_at (meeting m) (first_game m) tt) (conj I I).

  Theorem one_place_two_successive_bearers : forall m,
    (forall k : Key event (meeting m), k = tt) /\
    Original <> Rematch /\
    occupant (meeting m) (first_game m) tt = Some Original /\
    occupant (meeting m) (second_game m) tt = Some Rematch /\
    count (meeting m) (first_game m) tt = 1 /\
    count (meeting m) (second_game m) tt = 1.
  Proof.
    intro m. split; [intros []; reflexivity|]. split; [discriminate|].
    destruct m; repeat split.
  Qed.

  Theorem never_both : forall m (s : State (meeting m)),
    occupant (meeting m) s tt = Some Original ->
    occupant (meeting m) s tt <> Some Rematch.
  Proof. intros m s E. rewrite E. discriminate. Qed.

  Theorem vacancy_and_necessity : forall m,
    occupant (meeting m) (cleared m) tt = None /\
    (staffed (meeting m) (cleared m) <-> m = false).
  Proof.
    intro m. split; [apply release_at|]. destruct m.
    - split; [intro H; specialize (H tt eq_refl); discriminate|discriminate].
    - split; [reflexivity|intros _ [] H; discriminate].
  Qed.

  (* Read the bearer at an independently supplied completion. This
     operation alone establishes neither completion nor registration.
     Both completions are assumptions of this example. *)
  Definition finish {m} (s : State (meeting m)) : list Instance :=
    match occupant (meeting m) s tt with None => [] | Some i => [i] end.
  Definition history m := finish (first_game m) ++ finish (second_game m).
  Definition referee (i : Instance) : Name :=
    match i with Original => Chris | Rematch => Alex end.
  (* Final credit given the established appointments. Even for a
     one-game list this is not the live view before the review. *)
  Definition accepted (i : Instance) :=
    if admission_dec (referee i) then true else false.
  Definition credited (games : list Instance) := filter accepted games.

  Theorem acceptance_uses_tournament_rule : forall i,
    accepted i = true <-> ruling RequireReplay (referee i) = CreditFirst.
  Proof. intro i. unfold accepted, ruling. destruct (admission_dec _); intuition congruence. Qed.

  Theorem one_credit_two_completions : forall m,
    finish (first_game m) = [Original] /\
    credited (finish (first_game m)) = [] /\
    history m = [Original; Rematch] /\ credited (history m) = [Rematch].
  Proof. intros []; repeat split. Qed.

  Theorem only_second_result : forall (Result : Type) (outcome : Instance -> Result) m,
    map outcome (history m) = [outcome Original; outcome Rematch] /\
    map outcome (credited (history m)) = [outcome Rematch].
  Proof.
    intros Result outcome m. destruct (one_credit_two_completions m) as [_ [_ [H C]]].
    rewrite C, H. split; reflexivity.
  Qed.
End MeetingHistory.

(* Projection of the single meeting onto the identity model.
   Key 0 is the declared place. Other keys lie outside this projection.
   The two different play IDs are not the scores of the games. *)
Module MeetingPotential.
  Import MeetingHistory ExecutionPhase.Execution ListNotations.
  Module K := KnowledgeIdentityRoles.

  Definition constitution (m : bool) : K.Constitution :=
    fun k => match k with
             | 0 => if m then K.RNecessary else K.RPermitted
             | S _ => K.RForbidden
             end.

  Definition play_id (i : Instance) := match i with Original => 1 | Rematch => 2 end.
  Definition filling {m} (s : State (meeting m)) : K.Filling :=
    fun k => match k with
             | 0 => option_map play_id (occupant (meeting m) s tt)
             | S _ => None
             end.

  Theorem manifestation_iff_staffed : forall m (s : State (meeting m)),
    K.well_manifested (constitution m) (filling s) <-> staffed (meeting m) s.
  Proof.
    intros m s. split.
    - intros W [] H. destruct m; [|discriminate].
      destruct (K.essence_always_manifest _ _ 0 W eq_refl) as [i E].
      unfold count. unfold filling in E.
      destruct (occupant (meeting true) s tt); [reflexivity|discriminate].
    - intros F [|k].
      + split; intro H.
        * destruct m; [|discriminate].
          specialize (F tt eq_refl). unfold count in F. unfold filling.
          destruct (occupant (meeting true) s tt) as [i|].
          -- exists (play_id i). reflexivity.
          -- discriminate.
        * destruct m; discriminate.
      + split; [discriminate|reflexivity].
  Qed.

  Theorem interval_without_bearer : forall m,
    count (meeting m) (first_game m) tt = 1 /\
    count (meeting m) (cleared m) tt = 0 /\
    count (meeting m) (second_game m) tt = 1 /\
    forall obs, at_step (meeting m) (cleared m) obs tt = None.
  Proof.
    intro m. destruct (one_place_two_successive_bearers m) as [_ [_ [_ [_ [A B]]]]].
    pose proof (proj1 (vacancy_and_necessity m)) as E.
    split; [exact A|]. split; [unfold count; now rewrite E|].
    split; [exact B|]. intro obs. now apply no_execution_iff.
  Qed.

  Theorem gap_compatible_iff_permitted : forall m,
    K.well_manifested (constitution m) (filling (cleared m)) <->
    constitution m 0 = K.RPermitted.
  Proof.
    intro m. rewrite manifestation_iff_staffed, (proj2 (vacancy_and_necessity m)).
    destruct m; split; intro H; try discriminate; reflexivity.
  Qed.

  Theorem actual_potential_actual :
    let layer := fun s : State (meeting false) =>
      K.layer_of (constitution false 0) (filling s 0) in
    layer (first_game false) = K.LActual /\
    layer (cleared false) = K.LPotential /\
    layer (second_game false) = K.LActual.
  Proof. repeat split. Qed.

  (* A valid snapshot need not have discharged the task of this round.
     There is a concrete possible filling. Its later occurrence is a
     separate fact, never inferred from a zero count. *)
  Theorem open_meeting_without_credit :
    K.well_manifested (constitution false) (filling (cleared false)) /\
    credited (finish (first_game false)) = [] /\
    (exists (free : occupant (meeting false) (cleared false) tt = None)
            (ok : eligible (meeting false) tt Rematch),
       occupant (meeting false)
         (fill (meeting false) (cleared false) tt Rematch free ok) tt = Some Rematch).
  Proof.
    split; [apply gap_compatible_iff_permitted; reflexivity|].
    split; [exact (proj1 (proj2 (one_credit_two_completions false)))|].
    exists (proj1 (vacancy_and_necessity false)), (conj I I).
    exact (fill_at (meeting false) (cleared false) tt Rematch
      (proj1 (vacancy_and_necessity false)) (conj I I)).
  Qed.

  (* Before the original and after annulment, the current occupant
     alone cannot recover the list of previously completed games. *)
  Theorem same_vacancy_different_history : forall m,
    ~ exists recover : option Instance -> list Instance,
        recover (occupant (meeting m) (empty (meeting m)) tt) = [] /\
        recover (occupant (meeting m) (cleared m) tt) = finish (first_game m).
  Proof.
    intros m [recover [A B]].
    rewrite (proj1 (vacancy_and_necessity m)),
            (proj1 (one_credit_two_completions m)) in B.
    change (recover None = []) in A. change (recover None = [Original]) in B.
    rewrite A in B. discriminate.
  Qed.
End MeetingPotential.

(* The physical games and the tournament's records have different
   carriers. We count only records of games, not plans or standings. *)
Module TournamentRecord.
  Import ListNotations.

  Section Opening.
    Context {Slot Game : Type}.
    Variable planned : Slot -> Prop.
    Variable place : Game -> Slot.
    Variable possible : Game -> Prop.

    (* Initial potential, before the first play of this meeting.
       A replay after annulment is a different case, treated above. *)
    Definition unplayed_potential (begun : list Game) (s : Slot) :=
      planned s /\ (exists g, place g = s /\ possible g) /\
      ~ In s (map place begun).

    Theorem opening_iff :
      (forall s, planned s -> unplayed_potential [] s) <->
      (forall s, planned s -> exists g, place g = s /\ possible g).
    Proof.
      split.
      - intros H s P. exact (proj1 (proj2 (H s P))).
      - intros H s P. split; [exact P|]. split; [apply H; exact P|simpl; tauto].
    Qed.
  End Opening.

  Section Series.
    Context {Slot Game Status : Type}.
    Variable place : Game -> Slot.
    Variable outcome : Game -> Status.

    Record Entry := note { location : Slot; result : Status }.
    Definition report (g : Game) := note (place g) (outcome g).

    (* Compare only completed game/record pairs in recording order.
       No premise about concurrent games, delays or credit decisions. *)
    Inductive Paired : list Game -> list Entry -> Prop :=
    | opening : Paired [] []
    | add_record : forall games log g, Paired games log ->
        Paired (games ++ [g]) (log ++ [report g]).

    Theorem faithful_history : forall games log, Paired games log ->
      log = map report games /\ length log = length games.
    Proof.
      intros games log H. induction H as [|games log g H [E L]].
      - split; reflexivity.
      - rewrite map_app, E. split; [reflexivity|].
        now rewrite !length_app, length_map.
    Qed.

    Theorem zero_game_records : forall log, Paired [] log -> log = [].
    Proof. intros log H. exact (proj1 (faithful_history [] log H)). Qed.

    Theorem recorded_step : forall games log g, Paired games log ->
      exists next, Paired (games ++ [g]) next /\
        next = log ++ [report g] /\ length next = S (length log).
    Proof.
      intros games log g H. exists (log ++ [report g]).
      split; [now apply add_record|]. split; [reflexivity|].
      rewrite length_app. simpl. lia.
    Qed.
  End Series.

  Import MeetingHistory.
  Definition here (_ : Instance) := tt.

  (* Neither the availability of a first game nor its absence at
     opening decides the mandatory flag of the one-place projection. *)
  Theorem opening_meeting : forall m,
    count (meeting m) (empty (meeting m)) tt = 0 /\
    unplayed_potential (fun _ => True) here (eligible (meeting m) tt) [] tt.
  Proof.
    intro m. split; [reflexivity|]. split; [exact I|].
    split; [exists Original; repeat split|simpl; tauto].
  Qed.

  (* In the example where both completions are recorded, one credit
     is consistent with two game reports even if their outcomes coincide. *)
  Theorem two_reports_one_credit : forall (Status : Type)
    (outcome : Instance -> Status) m,
    Paired here outcome (history m)
      [report here outcome Original; report here outcome Rematch] /\
    length (credited (history m)) = 1.
  Proof.
    intros Status outcome m.
    destruct (one_credit_two_completions m) as [_ [_ [E C]]].
    rewrite C, E. split; [|reflexivity].
    exact (add_record here outcome [Original] [report here outcome Original] Rematch
      (add_record here outcome [] [] Original (opening here outcome))).
  Qed.
End TournamentRecord.

(* The tournament may also record a ruling about an earlier report.
   The position identifies the report even when two scores coincide.
   Recorded says nothing about provisional or final credit. *)
Module TournamentJournal.
  Import ListNotations TournamentRecord MeetingHistory.
  Inductive Standing := Recorded | Annulled.

  Section Journal.
    Context {Slot Status : Type}.
    Inductive Event :=
    | Posted (r : @Entry Slot Status)
    | Annul (target : nat).

    Definition reports (log : list Event) :=
      flat_map (fun e => match e with Posted r => [r] | Annul _ => [] end) log.

    Definition refers (i : nat) (e : Event) :=
      match e with Posted _ => false | Annul j => Nat.eqb i j end.

    (* Index zero is the first entry. Only a recorded change addressing
       that entry can affect its status. *)
    Definition read_at (log : list Event) (i : nat) :=
      match skipn i log with
      | Posted r :: rest =>
          Some (r, if existsb (refers i) rest then Annulled else Recorded)
      | _ => None
      end.

    (* This transition models the first annulment of an existing report.
       Its grounds are supplied by the tournament rule, not by this test. *)
    Definition annul_step (log : list Event) (i : nat) (next : list Event) :=
      (exists r, read_at log i = Some (r, Recorded)) /\
      next = log ++ [Annul i].

    Theorem earlier_report_required : forall log i next, annul_step log i next ->
      exists r, nth_error log i = Some (Posted r).
    Proof.
      intros log i next [[r H] _]. exists r. unfold read_at in H.
      assert (E : nth_error log i = hd_error (skipn i log)).
      { clear H. revert i. induction log; intros [|i]; simpl; auto. }
      rewrite E. destruct (skipn i log) as [|[x|n] rest]; try discriminate.
      inversion H. reflexivity.
    Qed.

    Theorem one_step_no_new_game : forall log i next, annul_step log i next ->
      firstn (length log) next = log /\ length next = S (length log) /\
      nth_error next (length log) = Some (Annul i) /\ reports next = reports log.
    Proof.
      intros log i next [_ ->]. unfold reports.
      rewrite firstn_app, firstn_all, Nat.sub_diag, length_app,
              nth_error_app2 by lia.
      rewrite Nat.sub_diag, flat_map_app. simpl.
      rewrite !app_nil_r. repeat split; lia.
    Qed.

    Lemma read_after_ruling : forall log i k,
      read_at (log ++ [Annul i]) k =
        if Nat.eqb k i
        then option_map (fun v => (fst v, Annulled)) (read_at log k)
        else read_at log k.
    Proof.
      intros log i k. unfold read_at. rewrite skipn_app.
      destruct (le_dec (length log) k) as [H|H].
      - rewrite skipn_all2 by exact H.
        destruct (k - length log) as [|[|n]]; destruct (Nat.eqb k i); reflexivity.
      - replace (k - length log) with 0 by lia.
        destruct (skipn k log) as [|[r|n] rest]; simpl;
          try rewrite existsb_app; simpl; destruct (Nat.eqb k i);
          try destruct (existsb (refers k) rest); reflexivity.
    Qed.

    Theorem changed_status_same_report : forall log i next, annul_step log i next ->
      exists r, read_at log i = Some (r, Recorded) /\
                read_at next i = Some (r, Annulled).
    Proof.
      intros log i next [[r H] ->]. exists r. split; [exact H|].
      now rewrite read_after_ruling, Nat.eqb_refl, H.
    Qed.

    Theorem other_reports_unchanged : forall log i next, annul_step log i next ->
      forall k, k <> i -> read_at next k = read_at log k.
    Proof.
      intros log i next [_ ->] k N. rewrite read_after_ruling.
      apply Nat.eqb_neq in N. now rewrite N.
    Qed.

    Lemma reference_iff : forall i later,
      existsb (refers i) later = true <-> In (Annul i) later.
    Proof.
      intros i later. rewrite existsb_exists. split.
      - intros [[r|j] [H E]]; [discriminate|].
        apply Nat.eqb_eq in E. now subst.
      - intro H. exists (Annul i). split; [exact H|apply Nat.eqb_refl].
    Qed.

    (* The old report can be anywhere in a finite journal. Extension
       need not be empty, and may change arbitrarily many other reports. *)
    Theorem status_after_extension : forall log i r later,
      read_at log i = Some (r, Recorded) ->
      read_at (log ++ later) i =
        Some (r, if existsb (refers i) later then Annulled else Recorded).
    Proof.
      intros log i r later H. unfold read_at in *.
      assert (bound : i < length log).
      { destruct (le_dec (length log) i) as [E|E]; [|lia].
        rewrite skipn_all2 in H by exact E. discriminate. }
      rewrite skipn_app. replace (i - length log) with 0 by lia.
      destruct (skipn i log) as [|[x|j] rest]; try discriminate.
      cbn [skipn app]. rewrite existsb_app.
      destruct (existsb (refers i) rest); [discriminate|].
      inversion H. reflexivity.
    Qed.

    Theorem holds_until_targeted_change : forall log i r later,
      read_at log i = Some (r, Recorded) ->
      (read_at (log ++ later) i = Some (r, Recorded) <-> ~ In (Annul i) later) /\
      (read_at (log ++ later) i = Some (r, Annulled) <-> In (Annul i) later).
    Proof.
      intros log i r later H.
      rewrite (status_after_extension _ _ _ later H), <- reference_iff.
      destruct (existsb (refers i) later); intuition congruence.
    Qed.

    Theorem reports_alone_cannot_determine_standing : forall log i next,
      annul_step log i next ->
      ~ exists recover : list (@Entry Slot Status) -> option Standing,
          recover (reports log) = option_map snd (read_at log i) /\
          recover (reports next) = option_map snd (read_at next i).
    Proof.
      intros log i next H [recover [A B]].
      destruct (one_step_no_new_game _ _ _ H) as [_ [_ [_ E]]].
      destruct (changed_status_same_report _ _ _ H) as [r [R C]].
      rewrite E, A, R, C in B. discriminate.
    Qed.

    Theorem same_score_distinct_records : forall r,
      let log := [Posted r; Annul 0; Posted r] in
      read_at log 0 = Some (r, Annulled) /\
      read_at log 2 = Some (r, Recorded).
    Proof. intro r. split; reflexivity. Qed.
  End Journal.

  (* Only these three events are counted in this example. No separate
     step for crediting the rematch is assumed or ruled out. *)
  Theorem three_steps_two_games : forall (Status : Type)
      (outcome : Instance -> Status) m,
    let first := [Posted (report here outcome Original)] in
    let ruled := first ++ [Annul 0] in
    let final := ruled ++ [Posted (report here outcome Rematch)] in
    annul_step first 0 ruled /\ length final = 3 /\
    Paired here outcome (history m) (reports final) /\
    length (history m) = 2 /\ credited (history m) = [Rematch].
  Proof.
    intros Status outcome m first ruled final.
    split; [split; [exists (report here outcome Original)|]; reflexivity|].
    split; [reflexivity|]. split; [exact (proj1 (two_reports_one_credit _ outcome m))|].
    destruct (one_credit_two_completions m) as [_ [_ [E C]]].
    split; [now rewrite E|exact C].
  Qed.
End TournamentJournal.

(* An improper appointment is already a fact. Whether it grounds
   annulment depends on the rule. Its discovery manifests that ground.
   Only the case of discovery after the game report is modelled here. *)
Module AnnulmentGround.
  Import ListNotations Actual GameB RelativeHierarchy.RefereeAppointment
    TournamentResult MeetingHistory TournamentRecord TournamentJournal.

  (* Establishment is relative to a perspective. Neither a finding
     nor an obligation to act inserts an event into the journal. *)
  Inductive AppointmentFacts := Unestablished | Established.
  Inductive Ground := Absent | Potential | Manifest.

  Definition ground (policy : Ruling) (x : Name) (facts : AppointmentFacts) :=
    match ruling policy x with
    | CreditFirst => Absent
    | RequireReplay =>
        match facts with Unestablished => Potential | Established => Manifest end
    end.

  Theorem potential_iff_violation_and_rule : forall policy x,
    ground policy x Unestablished = Potential <->
    ~ admits_all p (presiding x) /\ policy = RequireReplay.
  Proof.
    intros policy x. unfold ground, ruling.
    destruct (admission_dec x); destruct policy; intuition congruence.
  Qed.

  Theorem discovery_manifests_existing_ground : forall policy x,
    ground policy x Established = Manifest <->
    ground policy x Unestablished = Potential.
  Proof.
    intros policy x. unfold ground. destruct (ruling policy x); intuition congruence.
  Qed.

  (* An appointment may already be irregular when no result yet exists. *)
  Theorem ground_before_any_report : forall (Slot Status : Type),
    ground RequireReplay Chris Unestablished = Potential /\
    ~ exists i next, @annul_step Slot Status [] i next.
  Proof.
    intros Slot Status. split; [reflexivity|]. intros [i [next H]].
    destruct (earlier_report_required [] i next H) as [r E]. destruct i; discriminate.
  Qed.

  Section PostedResult.
    Context {Slot Status : Type} (r : @Entry Slot Status).

    (* Read the actual subsequent entries. In this example the original
       report is effective when posted and has index zero. *)
    Definition in_force (later : list Event) :=
      read_at (Posted r :: later) 0 = Some (r, Recorded).

    Theorem in_force_iff_no_entry : forall later,
      in_force later <-> ~ In (Annul 0) later.
    Proof.
      intro later. exact (proj1 (holds_until_targeted_change [Posted r] 0 r later eq_refl)).
    Qed.

    (* Justification is a constraint on an entered change. A manifested
       ground by itself has no converse implication. *)
    Definition justified (policy : Ruling) (x : Name) (facts : AppointmentFacts)
        (later : list (@Event Slot Status)) :=
      In (Annul 0) later -> ground policy x facts = Manifest.

    (* Compare a decision with its implementation. Retaining a result
       does not require adding a fictitious confirmation entry. *)
    Definition implemented (d : Ruling) (later : list (@Event Slot Status)) :=
      In (Annul 0) later <-> d = RequireReplay.

    Theorem effective_before_discovery : forall policy x later,
      justified policy x Unestablished later -> in_force later.
    Proof.
      intros policy x later J. apply in_force_iff_no_entry. intro E.
      specialize (J E). unfold ground in J. destruct (ruling policy x); discriminate.
    Qed.

    Theorem manifest_without_entry :
      ground RequireReplay Chris Established = Manifest /\
      justified RequireReplay Chris Established [] /\ in_force [].
    Proof. split; [reflexivity|]. split; [intros []|reflexivity]. Qed.

    Theorem effective_after_implementation_iff : forall d later,
      implemented d later -> (in_force later <-> d = CreditFirst).
    Proof.
      intros d later H. unfold implemented in H. rewrite in_force_iff_no_entry, H.
      destruct d; intuition congruence.
    Qed.

    Theorem first_report_changes_at_entry : forall later, in_force later ->
      let before := Posted r :: later in
      let after := before ++ [Annul 0] in
      annul_step before 0 after /\
      read_at after 0 = Some (r, Annulled) /\ reports after = reports before.
    Proof.
      intros later H before after.
      assert (E : annul_step before 0 after).
      { split; [exists r; exact H|reflexivity]. }
      split; [exact E|]. split.
      - unfold after. rewrite read_after_ruling.
        change (read_at before 0 = Some (r, Recorded)) in H. now rewrite H.
      - exact (proj2 (proj2 (proj2 (one_step_no_new_game _ _ _ E)))).
    Qed.

    Theorem same_violation_other_policy : forall later,
      justified CreditFirst Chris Established later ->
      ~ admits_all p (presiding Chris) /\
      ground CreditFirst Chris Unestablished = Absent /\
      ground CreditFirst Chris Established = Absent /\ in_force later.
    Proof.
      intros later J. split; [exact (proj1 (proj2 outsider_really_occupies))|].
      split; [reflexivity|]. split; [reflexivity|].
      apply in_force_iff_no_entry. intro E. specialize (J E). discriminate.
    Qed.

    Theorem final_credit_agrees_after_implementation : forall i later,
      implemented (ruling RequireReplay (referee i)) later ->
      (in_force later <-> accepted i = true).
    Proof.
      intros i later H. rewrite (effective_after_implementation_iff _ _ H).
      symmetry. apply acceptance_uses_tournament_rule.
    Qed.
  End PostedResult.
End AnnulmentGround.

(* A participant has established the improper appointment. Consider
   only the route from that witness to the holder of the responsible
   tournament role, with no independent discovery or other source.
   Report describes the progress of the message for each recipient.
   Understanding the report and establishing its truth are distinct. *)
Module TournamentNotice.
  Import ListNotations Actual RelativeHierarchy.RefereeAppointment
    RelativeHierarchy.GameSignal TournamentResult TournamentRecord
    TournamentJournal AnnulmentGround.

  Section Recipient.
    Context {L : Level} {S : System L} (p : Plan S) (a : Facts p)
      (head : Key S p) (notice : ElemOf L S -> Report).

    Definition reached_head :=
      exists h, who p a head = Some h /\ notice h = Understood.

    (* A necessary condition only. No rule of automatic acceptance
       or mandatory further investigation is supplied here. *)
    Definition via_notice (finding : AppointmentFacts) :=
      finding = Established -> reached_head.

    Theorem addressed_by_role : forall h, who p a head = Some h ->
      (reached_head <-> notice h = Understood).
    Proof.
      intros h E. split.
      - intros [y [Y M]]. congruence.
      - intro M. exists h. now split.
    Qed.

    Theorem no_head_contact : forall h, who p a head = Some h ->
      (notice h = NotSent \/ notice h = SentOnly \/ notice h = DeliveredOnly) ->
      ~ reached_head.
    Proof.
      intros h E H. rewrite (addressed_by_role h E). intuition congruence.
    Qed.

    Theorem different_recipient : forall h other, who p a head = Some h ->
      h <> other -> (forall y, notice y = Understood -> y = other) ->
      ~ reached_head.
    Proof.
      intros h other E N only. rewrite (addressed_by_role h E).
      intro H. exact (N (only h H)).
    Qed.

    Theorem delivery_condition_leaves_finding_open :
      reached_head -> via_notice Unestablished /\ via_notice Established.
    Proof. intro H. split; intro; exact H. Qed.

    Context {Slot Status : Type} (r : @Entry Slot Status).

    Theorem private_knowledge_preserves_result : forall finding later,
      via_notice finding -> ~ reached_head ->
      justified RequireReplay Chris finding later ->
      ground RequireReplay Chris Established = Manifest /\
      ground RequireReplay Chris finding = Potential /\ in_force r later.
    Proof.
      intros [|] later via absent J.
      - split; [reflexivity|]. split; [reflexivity|].
        exact (effective_before_discovery r RequireReplay Chris later J).
      - exfalso. exact (absent (via eq_refl)).
    Qed.

    Theorem justified_annulment_requires_head : forall policy x finding
        (later : list (@Event Slot Status)),
      via_notice finding -> justified policy x finding later -> In (Annul 0) later ->
      exists h, who p a head = Some h /\ received (notice h) /\ notice h = Understood.
    Proof.
      intros policy x finding later via J step. specialize (J step).
      assert (E : finding = Established).
      { destruct finding; [|reflexivity]. unfold ground in J.
        destruct (ruling policy x); discriminate. }
      destruct (via E) as [h [seat msg]]. exists h.
      split; [exact seat|]. split; [now right|exact msg].
    Qed.

    (* Both possibilities pass the communication condition alone.
       The order of the head's actions is modelled separately. *)
    Theorem receipt_alone_does_not_select_outcome :
      reached_head ->
      (exists f, via_notice f /\ justified RequireReplay Chris f
        ([] : list (@Event Slot Status)) /\ in_force r []) /\
      (exists f, via_notice f /\ justified RequireReplay Chris f
        ([Annul 0] : list (@Event Slot Status)) /\
        annul_step [Posted r] 0 [Posted r; Annul 0]).
    Proof.
      intro H. destruct (delivery_condition_leaves_finding_open H) as [U E].
      split.
      - exists Unestablished. split; [exact U|]. split; [intros []|reflexivity].
      - exists Established. split; [exact E|]. split; [intro; reflexivity|].
        split; [exists r|]; reflexivity.
    Qed.
  End Recipient.
End TournamentNotice.

(* The head understands a participant's claim that the appointed
   referee is outside the panel. This claim can be mistaken. Lists
   below describe completed actions of the head, not journal entries.
   They specify the prescribed order, not a guarantee of performance. *)
Module AppointmentReview.
  Import ListNotations RelativeHierarchy.RefereeAppointment
    RelativeHierarchy.GameSignal TournamentResult TournamentRecord
    TournamentJournal AnnulmentGround TournamentNotice.

  Inductive Finding := OnPanel | OutsidePanel.
  Definition verify (x : Name) :=
    if admission_dec x then OnPanel else OutsidePanel.
  Definition decide (policy : Ruling) (f : Finding) :=
    match f with OnPanel => CreditFirst | OutsidePanel => policy end.

  Theorem verification_checks_roster : forall x,
    verify x = OnPanel <-> pool panel x.
  Proof.
    intro x. rewrite <- GameB.appointment_iff_pool.
    unfold verify. destruct (admission_dec x); intuition congruence.
  Qed.

  Theorem decision_uses_finding_and_rule : forall policy x,
    decide policy (verify x) = ruling policy x.
  Proof.
    intros policy x. unfold verify, ruling. destruct (admission_dec x); reflexivity.
  Qed.

  Inductive Action := Check (f : Finding) | Decide (d : Ruling).
  Inductive Follows (heard : Prop) (policy : Ruling) (x : Name) : list Action -> Prop :=
  | waiting : Follows heard policy x []
  | checked : heard -> Follows heard policy x [Check (verify x)]
  | resolved : forall f, Follows heard policy x [Check f] ->
      Follows heard policy x [Check f; Decide (decide policy f)].

  Theorem finding_requires_check : forall heard policy x f,
    Follows heard policy x [Check f] <-> heard /\ f = verify x.
  Proof.
    intros heard policy x f. split.
    - intro H. inversion H; subst. now split.
    - intros [H ->]. now apply checked.
  Qed.

  Theorem decision_requires_prior_check : forall heard policy x acts d,
    Follows heard policy x acts -> In (Decide d) acts ->
    heard /\ acts = [Check (verify x); Decide d] /\ d = ruling policy x.
  Proof.
    intros heard policy x acts d H member.
    destruct H as [|notice|f review]; simpl in member.
    - contradiction.
    - intuition discriminate.
    - destruct member as [bad|[E|bad]]; [discriminate| |contradiction].
      apply finding_requires_check in review. destruct review as [heard0 ->].
      inversion E; subst. split; [exact heard0|].
      split; [reflexivity|apply decision_uses_finding_and_rule].
  Qed.

  Theorem head_can_check_but_not_skip : forall {L : Level} {S : System L}
      (p : Plan S) (a : Actual.Facts p) head notice policy x,
    let heard := reached_head p a head notice in
    (Follows heard policy x [Check (verify x)] <-> heard) /\
    (forall d, ~ Follows heard policy x [Decide d]).
  Proof.
    intros L S p a head notice policy x heard. split.
    - rewrite finding_requires_check. tauto.
    - intros d H. inversion H.
  Qed.

  (* A conclusive check has one prescribed continuation under this
     fixed policy. Existence of a continuation does not execute it. *)
  Theorem unique_prescribed_decision : forall heard policy x f,
    Follows heard policy x [Check f] ->
    exists! d, Follows heard policy x [Check f; Decide d].
  Proof.
    intros heard policy x f H. exists (decide policy f). split.
    - now apply resolved.
    - intros d D. inversion D. reflexivity.
  Qed.

  Theorem same_claim_opposite_findings : forall heard : Prop, heard ->
    Follows heard RequireReplay Chris [Check OutsidePanel; Decide RequireReplay] /\
    Follows heard RequireReplay Alex [Check OnPanel; Decide CreditFirst] /\
    Follows heard CreditFirst Chris [Check OutsidePanel; Decide CreditFirst].
  Proof.
    intros heard H. split; [|split].
    - exact (resolved heard RequireReplay Chris (verify Chris) (checked _ _ _ H)).
    - exact (resolved heard RequireReplay Alex (verify Alex) (checked _ _ _ H)).
    - exact (resolved heard CreditFirst Chris (verify Chris) (checked _ _ _ H)).
  Qed.

  (* The same check and decision are compatible with different current
     standings. The journal is an independent input, not an output of Follows. *)
  Theorem pending_then_entered : forall (Slot Status : Type)
      (r : @Entry Slot Status) (heard : Prop) later,
    heard -> ~ In (Annul 0) later ->
    Follows heard RequireReplay Chris [Check OutsidePanel] /\
    Follows heard RequireReplay Chris [Check OutsidePanel; Decide RequireReplay] /\
    in_force r later /\ ~ implemented RequireReplay later /\
    implemented RequireReplay (later ++ [Annul 0]) /\
    read_at (Posted r :: later ++ [Annul 0]) 0 = Some (r, Annulled).
  Proof.
    intros Slot Status r heard later H N.
    pose proof (proj1 (same_claim_opposite_findings heard H)) as D.
    pose proof (proj2 (in_force_iff_no_entry r later) N) as F.
    split; [exact (checked heard RequireReplay Chris H)|].
    split; [exact D|]. split; [exact F|].
    split; [intro I; exact (N (proj2 I eq_refl))|]. split.
    - split; [intro; reflexivity|intro; apply in_or_app; right; now left].
    - exact (proj1 (proj2 (first_report_changes_at_entry r later F))).
  Qed.

  Theorem implemented_decision_and_record : forall (Slot Status : Type)
      (r : @Entry Slot Status) heard policy x acts d later,
    Follows heard policy x acts -> In (Decide d) acts -> implemented d later ->
    justified policy x Established later /\
    (in_force r later <-> d = CreditFirst) /\
    (read_at (Posted r :: later) 0 = Some (r, Annulled) <-> d = RequireReplay).
  Proof.
    intros Slot Status r heard policy x acts d later H M I.
    destruct (decision_requires_prior_check _ _ _ _ _ H M) as [_ [_ D]].
    split.
    - intro E. unfold ground. now rewrite <- D, (proj1 I E).
    - split; [now apply effective_after_implementation_iff|].
      exact (iff_trans (proj2 (holds_until_targeted_change [Posted r] 0 r later eq_refl)) I).
  Qed.
End AppointmentReview.

Print Assumptions Actual.vacancy_or_one.
Print Assumptions Actual.enter_at.
Print Assumptions Actual.enter_other.
Print Assumptions Actual.admission_after_entry.
Print Assumptions Actual.checked_iff.
Print Assumptions Actual.assessment_absent_iff.
Print Assumptions Actual.checked_phase_preserved.
Print Assumptions GameB.appointment_iff_pool.
Print Assumptions GameB.outsider_really_occupies.
Print Assumptions GameB.either_outcome_for_same_appointment.
Print Assumptions GameB.opposite_cases.
Print Assumptions GameB.vacancy_has_no_personal_result.
Print Assumptions TournamentResult.score_bound.
Print Assumptions TournamentResult.all_decisions_correct.
Print Assumptions TournamentResult.strict_credit_iff.
Print Assumptions TournamentResult.same_maximum_different_results.
Print Assumptions TournamentResult.score_alone_cannot_decide.
Print Assumptions TournamentResult.rule_matters.
Print Assumptions TournamentResult.realised_extra_cost.
Print Assumptions MeetingHistory.one_place_two_successive_bearers.
Print Assumptions MeetingHistory.never_both.
Print Assumptions MeetingHistory.vacancy_and_necessity.
Print Assumptions MeetingHistory.acceptance_uses_tournament_rule.
Print Assumptions MeetingHistory.one_credit_two_completions.
Print Assumptions MeetingHistory.only_second_result.
Print Assumptions MeetingPotential.manifestation_iff_staffed.
Print Assumptions MeetingPotential.interval_without_bearer.
Print Assumptions MeetingPotential.gap_compatible_iff_permitted.
Print Assumptions MeetingPotential.actual_potential_actual.
Print Assumptions MeetingPotential.open_meeting_without_credit.
Print Assumptions MeetingPotential.same_vacancy_different_history.
Print Assumptions TournamentRecord.opening_iff.
Print Assumptions TournamentRecord.faithful_history.
Print Assumptions TournamentRecord.zero_game_records.
Print Assumptions TournamentRecord.recorded_step.
Print Assumptions TournamentRecord.opening_meeting.
Print Assumptions TournamentRecord.two_reports_one_credit.
Print Assumptions TournamentJournal.earlier_report_required.
Print Assumptions TournamentJournal.one_step_no_new_game.
Print Assumptions TournamentJournal.read_after_ruling.
Print Assumptions TournamentJournal.changed_status_same_report.
Print Assumptions TournamentJournal.other_reports_unchanged.
Print Assumptions TournamentJournal.reference_iff.
Print Assumptions TournamentJournal.status_after_extension.
Print Assumptions TournamentJournal.holds_until_targeted_change.
Print Assumptions TournamentJournal.reports_alone_cannot_determine_standing.
Print Assumptions TournamentJournal.same_score_distinct_records.
Print Assumptions TournamentJournal.three_steps_two_games.
Print Assumptions AnnulmentGround.potential_iff_violation_and_rule.
Print Assumptions AnnulmentGround.discovery_manifests_existing_ground.
Print Assumptions AnnulmentGround.ground_before_any_report.
Print Assumptions AnnulmentGround.effective_before_discovery.
Print Assumptions AnnulmentGround.in_force_iff_no_entry.
Print Assumptions AnnulmentGround.manifest_without_entry.
Print Assumptions AnnulmentGround.effective_after_implementation_iff.
Print Assumptions AnnulmentGround.first_report_changes_at_entry.
Print Assumptions AnnulmentGround.same_violation_other_policy.
Print Assumptions AnnulmentGround.final_credit_agrees_after_implementation.
Print Assumptions TournamentNotice.addressed_by_role.
Print Assumptions TournamentNotice.no_head_contact.
Print Assumptions TournamentNotice.different_recipient.
Print Assumptions TournamentNotice.delivery_condition_leaves_finding_open.
Print Assumptions TournamentNotice.private_knowledge_preserves_result.
Print Assumptions TournamentNotice.justified_annulment_requires_head.
Print Assumptions TournamentNotice.receipt_alone_does_not_select_outcome.
Print Assumptions AppointmentReview.verification_checks_roster.
Print Assumptions AppointmentReview.decision_uses_finding_and_rule.
Print Assumptions AppointmentReview.finding_requires_check.
Print Assumptions AppointmentReview.decision_requires_prior_check.
Print Assumptions AppointmentReview.head_can_check_but_not_skip.
Print Assumptions AppointmentReview.unique_prescribed_decision.
Print Assumptions AppointmentReview.same_claim_opposite_findings.
Print Assumptions AppointmentReview.pending_then_entered.
Print Assumptions AppointmentReview.implemented_decision_and_record.
