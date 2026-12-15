(* Step 5. Projection after a tournament official who plays in A has
   been appointed to referee B. The two offices coexist. Selection for
   the game is a condition on its occupant, not a containment edge. *)
From Stdlib Require Import Relations List.
From ToS Require Import TheoryOfSystems_Core_ERR Roles.
Require ExecutionPhase RoleIdentity.

Module Tournament.
  Inductive Bearer := Event | FirstGame | SecondGame | Person.
  Inductive Place := Whole | Entrant | Official | MeetingA | MeetingB | WhiteA | RefereeB.

  Definition bearer (p : Place) : Bearer :=
    match p with
    | Whole => Event
    | MeetingA => FirstGame
    | MeetingB => SecondGame
    | Entrant | Official | WhiteA | RefereeB => Person
    end.

  Definition parent (p : Place) : option Place :=
    match p with
    | Whole => None
    | Entrant | Official | MeetingA | MeetingB => Some Whole
    | WhiteA => Some MeetingA
    | RefereeB => Some MeetingB
    end.

  Definition adjacent (rank : Place -> Level) :=
    forall p q, parent p = Some q -> rank q = LS (rank p).

  (* The choice of the lowest level is immaterial. *)
  Definition local_rank (b : Level) (p : Place) : Level :=
    match p with
    | Whole => LS (LS b)
    | Entrant | Official | MeetingA | MeetingB => LS b
    | WhiteA | RefereeB => b
    end.

  Theorem adjacent_placements : forall b, adjacent (local_rank b).
  Proof.
    intros b [] q H; simpl in H; inversion H; reflexivity.
  Qed.

  (* The hierarchy fixes the relative levels, even for a placement of
     the same person in another role. No freedom to relabel a single seat. *)
  Theorem determined_by_hierarchy : forall rank,
    adjacent rank -> forall p, rank p = local_rank (rank WhiteA) p.
  Proof.
    intros rank H.
    pose proof (H WhiteA MeetingA eq_refl) as A.
    pose proof (H MeetingA Whole eq_refl) as W.
    pose proof (H MeetingB Whole eq_refl) as B.
    pose proof (H Entrant Whole eq_refl) as E.
    pose proof (H Official Whole eq_refl) as O.
    pose proof (H RefereeB MeetingB eq_refl) as R.
    intros []; simpl; congruence.
  Qed.

  Theorem one_person_two_distances : forall rank, adjacent rank ->
    bearer Entrant = bearer WhiteA /\ rank Entrant = LS (rank WhiteA).
  Proof.
    intros rank H. split; [reflexivity | exact (determined_by_hierarchy rank H Entrant)].
  Qed.

  Theorem two_referee_roles : forall rank, adjacent rank ->
    bearer Official = bearer RefereeB /\ Official <> RefereeB /\
    parent Official = Some Whole /\ parent RefereeB = Some MeetingB /\
    rank Official = LS (rank RefereeB) /\ rank RefereeB = rank WhiteA.
  Proof.
    intros rank H.
    rewrite (determined_by_hierarchy rank H Official),
            (determined_by_hierarchy rank H RefereeB).
    repeat split; discriminate.
  Qed.

  Theorem no_single_adjacent_rank :
    ~ exists r : Bearer -> Level, adjacent (fun p => r (bearer p)).
  Proof.
    intros [r H].
    pose proof (proj2 (one_person_two_distances _ H)) as E.
    change (r Person = LS (r Person)) in E.
    apply (level_lt_irrefl (r Person)). rewrite E at 2. left. reflexivity.
  Qed.

  (* Forget the places and keep only the systems. Strict ordering without
     adjacency still exists on these four bearers. *)
  Definition inside (x y : Bearer) :=
    exists p q, parent p = Some q /\ bearer p = x /\ bearer q = y.

  Definition height (b : Level) (x : Bearer) : Level :=
    match x with
    | Person => b
    | FirstGame | SecondGame => LS b
    | Event => LS (LS b)
    end.

  Theorem strict_on_bearers : forall b x y, inside x y ->
    height b x << height b y.
  Proof.
    intros b x y [p [q [H [<- <-]]]].
    destruct p; simpl in H; inversion H; simpl; auto.
  Qed.

  Theorem no_return_to_person_or_system : forall x,
    ~ clos_trans Bearer inside x x.
  Proof.
    assert (rise : forall x y, clos_trans Bearer inside x y ->
      height L2 x << height L2 y).
    { intros x y C. induction C.
      - now apply (strict_on_bearers L2).
      - eapply level_lt_trans; eassumption. }
    intros x C. exact (level_lt_irrefl _ (rise x x C)).
  Qed.
End Tournament.

(* The tournament roster is fixed at selection time. In this example
   both tournament officials are candidates for each of three games.
   No tie-breaking rule, extra filters or automatic revocation assumed. *)
Module RefereeAppointment.
  Import ConcreteRoles.
  Inductive Name := Alex | Boris | Chris.
  Inductive Seat := Player | Official1 | Official2.
  Inductive Game := B | C | D.

  Definition base (b : Level) : System (LS b) :=
    mkSystem (LS b)
      (mkCriterion (LS b) Name (fun _ => True) b (or_introl eq_refl))
      Unbounded UniquePerRole.

  Definition event : System (Tournament.local_rank L2 Tournament.Whole) := base L3.
  Definition game : System (Tournament.local_rank L2 Tournament.MeetingB) := base L2.
  Definition spec_of (k : Seat) : RoleSpec Name :=
    mkRoleSpec Name (match k with Player => 0 | Official1 => 1 | Official2 => 2 end)
      (fun _ => True) Optional.
  Definition roster : Plan event.
  Proof.
    refine (make_plan event Seat spec_of _ _).
    - intros [] [] E; try reflexivity; discriminate.
    - intros []; right; reflexivity.
  Defined.

  Definition pool (t : State roster) (x : Name) :=
    occupant roster t Official1 = Some x \/ occupant roster t Official2 = Some x.

  (* A local key is meaningful in its own game. Each game has a
     separate state, including while its referee position is vacant. *)
  Definition board (t : State roster) : Plan game.
  Proof.
    refine (make_plan game unit
      (fun _ => mkRoleSpec Name 0 (pool t) (Essential 1)) _ _).
    - intros [] [] _. reflexivity.
    - intros []; left; reflexivity.
  Defined.

  Theorem possible_iff_in_pool : forall t x,
    (exists s, occupant (board t) s tt = Some x) <-> pool t x.
  Proof.
    intros t x. split.
    - intros [s H]. exact (proj2 (qualified (board t) s tt x H)).
    - intro H. exists (fill (board t) (empty (board t)) tt x eq_refl (conj I H)).
      apply fill_at.
  Qed.

  Definition Sheet (t : State roster) := Game -> State (board t).
  Definition blank (t : State roster) : Sheet t := fun _ => empty (board t).
  Definition at_game {t} (m : Sheet t) (g : Game) := occupant (board t) (m g) tt.
  Definition game_eq (g h : Game) : {g = h} + {g <> h}.
  Proof. decide equality. Defined.

  Definition appoint {t} (m : Sheet t) (g : Game) (x : Name)
      (free : at_game m g = None) (member : pool t x) : Sheet t :=
    fun h => if game_eq h g
             then fill (board t) (m g) tt x free (conj I member)
             else m h.

  Theorem appointed_from_roster : forall t (m : Sheet t) g x,
    at_game m g = Some x -> pool t x.
  Proof.
    intros t m g x H. apply (proj1 (possible_iff_in_pool t x)). now exists (m g).
  Qed.

  Theorem only_this_game : forall t (m : Sheet t) g x free member,
    at_game (appoint m g x free member) g = Some x /\
    forall h, h <> g -> at_game (appoint m g x free member) h = at_game m h.
  Proof.
    intros t m g x free member. split.
    - unfold at_game, appoint. destruct (game_eq g g); [|contradiction].
      exact (fill_at (board t) (m g) tt x free (conj I member)).
    - intros h N. unfold at_game, appoint. destruct (game_eq h g); congruence.
  Qed.

  Definition players := fill roster (empty roster) Player Chris eq_refl (conj I I).
  Definition first := fill roster players Official1 Alex eq_refl (conj I I).
  Definition panel := fill roster first Official2 Boris eq_refl (conj I I).
  Definition alex_in : pool panel Alex := or_introl eq_refl.
  Definition boris_in : pool panel Boris := or_intror eq_refl.

  Example pool_before_selection :
    pool panel Alex /\ pool panel Boris /\
    occupant roster panel Player = Some Chris /\ ~ pool panel Chris /\
    forall g, at_game (blank panel) g = None.
  Proof.
    split; [exact alex_in|]. split; [exact boris_in|]. split; [reflexivity|].
    split; [intros [H|H]; discriminate|intros; reflexivity].
  Qed.

  Definition one := appoint (blank panel) B Alex eq_refl alex_in.
  Example same_pool_different_referees :
    at_game one B = Some Alex /\
    at_game (appoint (blank panel) B Boris eq_refl boris_in) B = Some Boris /\
    at_game one C = None /\ at_game one D = None.
  Proof. repeat split. Qed.

  (* Independent appointments in successive games. No claim about
     simultaneous capacity. The occupied seat cannot be filled again. *)
  Fail Definition overwrite := appoint one B Boris eq_refl boris_in.
  Definition two := appoint one C Alex eq_refl alex_in.
  Definition three := appoint two D Alex eq_refl alex_in.
  Example one_official_three_games :
    occupant roster panel Official1 = Some Alex /\
    forall g, at_game three g = Some Alex /\ count (board panel) (three g) tt = 1.
  Proof. split; [reflexivity|intros []; split; reflexivity]. Qed.
End RefereeAppointment.

(* An unassigned tournament official can already have duties. The two
   instructions below are test conditions, not rules of chess. *)
Module RefereeExecution.
  Import ConcreteRoles ExecutionPhase.Execution RefereeAppointment.

  Theorem game_vacancy_iff : forall t (m : Sheet t) g obs,
    at_step (board t) (m g) obs tt = None <-> at_game m g = None.
  Proof. intros. exact (no_execution_iff (board t) (m g) obs tt). Qed.

  Theorem pool_has_tournament_duty : forall t x obs,
    pool t x ->
    exists k, (k = Official1 \/ k = Official2) /\
              exists! f, at_step roster t obs k = Some (x, f).
  Proof.
    intros t x obs [H|H].
    - exists Official1. split; [now left|].
      exact (proj1 (bearer_iff roster t obs Official1 x) H).
    - exists Official2. split; [now right|].
      exact (proj1 (bearer_iff roster t obs Official2 x) H).
  Qed.

  (* Only the official's readiness before selection is examined.
     Confirming readiness is the active act in this example. *)
  Inductive Instruction := StandBy | ConfirmNow.
  Inductive Conduct := WaitingReady | Confirming.

  Definition required (r : Instruction) : Phase :=
    match r with StandBy => Passive | ConfirmNow => Active end.
  Definition observed (c : Conduct) : Phase :=
    match c with WaitingReady => Passive | Confirming => Active end.
  Definition actual (c : Conduct) :=
    at_step roster panel (fun _ _ => observed c) Official1.
  Definition phase_matches (r : Instruction) (c : Conduct) :=
    actual c = Some (Alex, required r).

  Example before_selection :
    pool panel Alex /\ actual WaitingReady = Some (Alex, Passive) /\
    actual Confirming = Some (Alex, Active) /\
    forall g obs, at_step (board panel) (blank panel g) obs tt = None.
  Proof.
    split; [exact alex_in|]. split; [reflexivity|]. split; [reflexivity|].
    intros g obs. apply (proj2 (game_vacancy_iff panel (blank panel) g obs)).
    reflexivity.
  Qed.

  Example same_wait_different_requirement :
    phase_matches StandBy WaitingReady /\
    ~ phase_matches ConfirmNow WaitingReady /\
    phase_matches ConfirmNow Confirming.
  Proof. unfold phase_matches. split; [reflexivity|]. split; [discriminate|reflexivity]. Qed.

  (* Even a correct prediction of every assignment would not supply the
     required phase unless the execution rule were supplied as well. *)
  Theorem assignments_do_not_determine_requirement :
    ~ exists predict : Sheet panel -> Phase,
        forall r, predict (blank panel) = required r.
  Proof.
    intros [predict H]. pose proof (H StandBy) as P. pose proof (H ConfirmNow) as A.
    unfold required in P, A. congruence.
  Qed.
End RefereeExecution.

(* An appointed game referee watches continuously. Monitoring alone is
   a passive phase of this role. The rule specifies when intervention
   is due. It does not certify what the official actually did. *)
Module GameWatch.
  Import ConcreteRoles ExecutionPhase.Execution ExecutionPhase.Engagement
         RefereeAppointment ListNotations.

  Inductive Situation := NoGround | InterventionDue.
  Definition required (s : Situation) : Phase :=
    match s with NoGround => Passive | InterventionDue => Active end.

  Definition watching (_ : unit) (_ : Name) := Passive.
  Definition conforms (s : Situation) (seen : option (Name * Phase)) :=
    exists x, seen = Some (x, required s).

  Theorem passive_is_occupied :
    at_step (board panel) (one B) watching tt = Some (Alex, Passive) /\
    count (board panel) (one B) tt = 1 /\
    at_step (board panel) (blank panel B) watching tt = None.
  Proof. repeat split. Qed.

  (* The same observed waiting is sufficient for phase agreement only
     when the rule does not call for an intervention. *)
  Theorem waiting_matches_iff : forall s,
    conforms s (at_step (board panel) (one B) watching tt) <-> s = NoGround.
  Proof.
    intros []; split.
    - reflexivity.
    - intro. exists Alex. reflexivity.
    - intros [x E]. discriminate E.
    - discriminate.
  Qed.

  (* Samples cover the whole window at the chosen resolution. No
     conversion from internal steps to clock time is assumed. *)
  Theorem watching_counts : forall n prior,
    counts prior (repeat Passive n) = (0, 0).
  Proof.
    induction n as [|n IH]; intro prior; [reflexivity|].
    destruct prior; exact (IH Passive).
  Qed.

  Theorem quiet_game_vs_vacancy : forall n prior,
    measure (board panel) (one B) tt (repeat watching n) prior =
      Some (Alex, (0, 0)) /\
    measure (board panel) (blank panel B) tt (repeat watching n) prior = None.
  Proof.
    intros n prior. split.
    - change (Some (Alex, counts prior
        (map (fun obs : unit -> Name -> Phase => obs tt Alex) (repeat watching n))) =
        Some (Alex, (0, 0))).
      rewrite map_repeat. unfold watching. now rewrite watching_counts.
    - reflexivity.
  Qed.
End GameWatch.

(* A real violation requiring a response is fixed throughout this case.
   The second player is to signal it. The referee can also see and
   recognise the violation directly. No inference about intent, blame,
   or the truth of an unverified complaint is made. *)
Module GameSignal.
  Import ExecutionPhase.Execution RefereeAppointment GameWatch.

  (* These are stages of one player's report, not four different rules.
     Understood means that the call to act was recognised as such. *)
  Inductive Report := NotSent | SentOnly | DeliveredOnly | Understood.
  Definition sent (r : Report) := r <> NotSent.
  Definition received (r : Report) := r = DeliveredOnly \/ r = Understood.
  Definition recognised (r : Report) (saw_violation : bool) :=
    saw_violation = true \/ r = Understood.

  Definition still_watching := at_step (board panel) (one B) watching tt.

  (* Failure to respond to a known trigger is narrower than a mismatch
     between prescribed and observed phases. A vacant role has no bearer
     to whom such a failure can be attributed. *)
  Definition unanswered (r : Report) (saw_violation : bool)
      (step : option (Name * Phase)) :=
    recognised r saw_violation /\ step = Some (Alex, Passive) /\
    ~ conforms InterventionDue step.

  Theorem report_stages :
    (forall r, received r -> sent r) /\
    (sent SentOnly /\ ~ received SentOnly) /\
    (received DeliveredOnly /\ ~ recognised DeliveredOnly false).
  Proof.
    split.
    - intros r [H|H] E; congruence.
    - split.
      + split; [discriminate|intros [H|H]; discriminate].
      + split; [now left|intros [H|H]; discriminate].
  Qed.

  Theorem known_but_inactive : forall r saw,
    unanswered r saw still_watching <-> recognised r saw.
  Proof.
    intros r saw. split; [intros [K _]; exact K|].
    intro K. split; [exact K|]. split; [reflexivity|].
    intro C. pose proof (proj1 (waiting_matches_iff InterventionDue) C).
    discriminate.
  Qed.

  Theorem direct_sight_suffices : forall r, unanswered r true still_watching.
  Proof. intro r. apply known_but_inactive. now left. Qed.

  Theorem recognised_call_unanswered :
    unanswered Understood false still_watching.
  Proof. apply known_but_inactive. now right. Qed.

  (* Two cases with the same required response and the same passivity.
     A report was sent in both. Sending alone cannot establish that
     the referee ignored a known trigger. *)
  Theorem same_sending_and_inaction :
    sent SentOnly /\ sent Understood /\
    ~ conforms InterventionDue still_watching /\
    ~ unanswered SentOnly false still_watching /\
    unanswered Understood false still_watching.
  Proof.
    split; [discriminate|]. split; [discriminate|].
    split; [exact (proj2 (proj2 recognised_call_unanswered))|].
    split; [|exact recognised_call_unanswered].
    rewrite known_but_inactive. intros [H|H]; discriminate.
  Qed.
End GameSignal.

(* A request to check a move, without prior knowledge of an infringement.
   The grounds for starting a review and for applying a consequence are
   different. A later finding is not available at the time of the request. *)
Module MoveReview.
  Import ExecutionPhase.Execution ExecutionPhase.Engagement
         RefereeAppointment GameWatch GameSignal ListNotations.

  Inductive Action := CheckMove | ApplyConsequence.
  Inductive Finding := LegalMove | BreachEstablished.

  (* Only the route via the second player's request is considered here.
     None means that there is no finding yet. *)
  Definition grounded (r : Report) (result : option Finding) (a : Action) :=
    match a with
    | CheckMove => r = Understood
    | ApplyConsequence => result = Some BreachEstablished
    end.

  Definition performing (_ : Action) (_ : unit) (_ : Name) := Active.
  Definition checking := performing CheckMove.
  Definition applying := performing ApplyConsequence.

  Theorem request_before_finding :
    grounded Understood None CheckMove /\
    ~ grounded Understood None ApplyConsequence.
  Proof. split; [reflexivity|discriminate]. Qed.

  Theorem review_ground_independent : forall r f,
    grounded r None CheckMove <-> grounded r (Some f) CheckMove.
  Proof. intros; split; trivial. Qed.

  Theorem same_request_different_findings :
    grounded Understood (Some LegalMove) CheckMove /\
    ~ grounded Understood (Some LegalMove) ApplyConsequence /\
    grounded Understood (Some BreachEstablished) CheckMove /\
    grounded Understood (Some BreachEstablished) ApplyConsequence.
  Proof. repeat split; discriminate. Qed.

  (* The request alone does not establish that the referee acted. *)
  Theorem beginning_review_changes_phase :
    grounded Understood None CheckMove /\
    still_watching = Some (Alex, Passive) /\
    at_step (board panel) (one B) checking tt = Some (Alex, Active) /\
    conforms InterventionDue (at_step (board panel) (one B) checking tt).
  Proof. repeat split. exists Alex. reflexivity. Qed.

  (* One sample per action in these examples. The last two paths have
     equal active time, but only the last returns to passive in between. *)
  Definition measure_game := measure (board panel) (one B) tt.
  Example review_and_follow_up :
    measure_game [watching; checking; watching] Passive = Some (Alex, (1,1)) /\
    measure_game [watching; checking; applying; watching] Passive = Some (Alex, (1,2)) /\
    measure_game [watching; checking; watching; applying; watching] Passive =
      Some (Alex, (2,2)).
  Proof. repeat split. Qed.
End MoveReview.

(* One function at the level of a single game. None means neither of
   the two active acts is prescribed now. The role still exists. *)
Module Officiating.
  Import ConcreteRoles RefereeAppointment GameSignal MoveReview.
  Inductive Duty := EnforceGameRules.
  Inductive Stage := BeforeReview (r : Report) | AfterReview (f : Finding).

  Definition need (_ : Duty) (s : Stage) : option Action :=
    match s with
    | BeforeReview Understood => Some CheckMove
    | AfterReview BreachEstablished => Some ApplyConsequence
    | _ => None
    end.

  Definition basis (s : Stage) (a : Action) : Prop :=
    match s with
    | BeforeReview r => grounded r None a
    | AfterReview f => grounded Understood (Some f) a
    end.

  Definition basis_dec (s : Stage) (a : Action) : {basis s a} + {~ basis s a}.
  Proof.
    destruct s as [[]|[]], a; unfold basis, grounded;
      first [left; reflexivity | right; discriminate].
  Defined.

  (* The stage determines which action is under consideration. Its
     ground is tested before issuing the instruction to the same seat. *)
  Definition SeatKey := Key game (board panel).
  Definition instruction (_ : SeatKey) (s : Stage) : option Action :=
    let a := match s with
             | BeforeReview _ => CheckMove
             | AfterReview _ => ApplyConsequence
             end in
    if basis_dec s a then Some a else None.

  Theorem one_function_one_place :
    (forall f, exists! k, RoleIdentity.corresponds need instruction f k) /\
    (forall k, exists! f, RoleIdentity.corresponds need instruction f k).
  Proof.
    assert (C : RoleIdentity.corresponds need instruction EnforceGameRules tt).
    { intros [[]|[]]; reflexivity. }
    split.
    - intros []. exists tt. split; [exact C|intros [] _; reflexivity].
    - intros []. exists EnforceGameRules. split; [exact C|intros [] _; reflexivity].
  Qed.

  (* Every implementation matching the full prescription has to allow
     both acts at the same place. A single fixed response cannot do so. *)
  Theorem any_matching_role_has_both_actions :
    forall (R : Type) (rule : R -> Stage -> option Action) k,
      RoleIdentity.corresponds need rule EnforceGameRules k ->
      rule k (BeforeReview Understood) = Some CheckMove /\
      rule k (AfterReview BreachEstablished) = Some ApplyConsequence /\
      rule k (AfterReview LegalMove) = None /\ CheckMove <> ApplyConsequence.
  Proof.
    intros R rule k C. unfold RoleIdentity.corresponds in C.
    rewrite <- (C (BeforeReview Understood)), <- (C (AfterReview BreachEstablished)),
            <- (C (AfterReview LegalMove)). repeat split; discriminate.
  Qed.

  Theorem prescribed_action_has_basis : forall k s a,
    instruction k s = Some a -> basis s a.
  Proof.
    intros k s a. unfold instruction.
    destruct (basis_dec s _); intro H; [inversion H; subst; assumption|discriminate].
  Qed.

  (* The continuing justification of a completed check does not issue
     a fresh order to repeat that check. *)
  Theorem earlier_basis_does_not_repeat_review : forall k f,
    basis (AfterReview f) CheckMove /\
    instruction k (AfterReview f) <> Some CheckMove.
  Proof. intros k []; split; [reflexivity|discriminate|reflexivity|discriminate]. Qed.

  Theorem same_occupied_place :
    exists k : SeatKey, occupant (board panel) (one B) k = Some Alex /\
      instruction k (BeforeReview Understood) = Some CheckMove /\
      instruction k (AfterReview BreachEstablished) = Some ApplyConsequence.
  Proof. exists tt. repeat split. Qed.
End Officiating.

(* A valid assignment permits an inference about the roster. A name
   written on an unchecked sheet does not carry the same evidence. *)
Module RosterEvidence.
  Import RefereeAppointment.

  Theorem game_assignment_and_roster :
    (forall t (m : Sheet t) g x, at_game m g = Some x -> pool t x) /\
    (exists x, pool panel x /\ forall g, at_game three g <> Some x).
  Proof.
    split; [exact appointed_from_roster|].
    exists Boris. split; [exact boris_in|]. intros []; discriminate.
  Qed.

  Definition raw_entry (g : Game) : option Name :=
    match g with B => Some Chris | _ => None end.

  Theorem entry_without_qualification :
    raw_entry B = Some Chris /\ ~ pool panel Chris /\
    ~ exists m : Sheet panel, forall g, at_game m g = raw_entry g.
  Proof.
    pose proof (proj1 (proj2 (proj2 (proj2 pool_before_selection)))) as H.
    split; [reflexivity|]. split; [exact H|].
    intros [m E]. apply H. exact (appointed_from_roster panel m B Chris (E B)).
  Qed.
End RosterEvidence.

Print Assumptions Tournament.adjacent_placements.
Print Assumptions Tournament.determined_by_hierarchy.
Print Assumptions Tournament.one_person_two_distances.
Print Assumptions Tournament.two_referee_roles.
Print Assumptions Tournament.no_single_adjacent_rank.
Print Assumptions Tournament.strict_on_bearers.
Print Assumptions Tournament.no_return_to_person_or_system.
Print Assumptions RefereeAppointment.possible_iff_in_pool.
Print Assumptions RefereeAppointment.appointed_from_roster.
Print Assumptions RefereeAppointment.only_this_game.
Print Assumptions RefereeAppointment.pool_before_selection.
Print Assumptions RefereeAppointment.same_pool_different_referees.
Print Assumptions RefereeAppointment.one_official_three_games.
Print Assumptions RefereeExecution.game_vacancy_iff.
Print Assumptions RefereeExecution.pool_has_tournament_duty.
Print Assumptions RefereeExecution.before_selection.
Print Assumptions RefereeExecution.same_wait_different_requirement.
Print Assumptions RefereeExecution.assignments_do_not_determine_requirement.
Print Assumptions GameWatch.passive_is_occupied.
Print Assumptions GameWatch.waiting_matches_iff.
Print Assumptions GameWatch.watching_counts.
Print Assumptions GameWatch.quiet_game_vs_vacancy.
Print Assumptions GameSignal.report_stages.
Print Assumptions GameSignal.known_but_inactive.
Print Assumptions GameSignal.direct_sight_suffices.
Print Assumptions GameSignal.recognised_call_unanswered.
Print Assumptions GameSignal.same_sending_and_inaction.
Print Assumptions MoveReview.request_before_finding.
Print Assumptions MoveReview.review_ground_independent.
Print Assumptions MoveReview.same_request_different_findings.
Print Assumptions MoveReview.beginning_review_changes_phase.
Print Assumptions MoveReview.review_and_follow_up.
Print Assumptions Officiating.one_function_one_place.
Print Assumptions Officiating.any_matching_role_has_both_actions.
Print Assumptions Officiating.prescribed_action_has_basis.
Print Assumptions Officiating.earlier_basis_does_not_repeat_review.
Print Assumptions Officiating.same_occupied_place.
Print Assumptions RosterEvidence.game_assignment_and_roster.
Print Assumptions RosterEvidence.entry_without_qualification.
