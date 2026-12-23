(** * ERRSharedStart.v — Common signal of a start for two musicians as ToS System

    A small model of a drum count-in.  A drummer and a guitarist have to enter
    together; the drummer gives the count with stick clicks and then plays the
    drum part.  Giving the count is a function of its own, with its own role.
    Four checks follow: giving, receiving and following are kept apart; the
    link between the count and the players is compared with delivery to both;
    the content a channel has to carry is found; a masked count is replaced.

    Elements: Drummer and Guitarist; counts [CountIn] (serial number, beginning,
              extra clicks, gap); histories [History] (the count issued, the
              count received by each player, the response of each); revisions
              [Revision] (moment of change, replacement count, history).
    Roles:    [DrumPart], [GuitarPart] — to play one's part; [CoordinateStart] —
              to give both players one count from which the moment of entry can
              be determined; the message of [enough] — to carry what a recipient
              needs to find that moment; [delivered] — to test whether the
              common count has reached both; [coordinated] — to test whether
              both also follow it.
    Rules:    one place for each role, two players for three roles
              ([compatible] excludes playing both parts); enter one gap after
              the last click ([entry]); a common start is one issued count
              received by both; the drummer who hears the noise moves the start
              ([responds_to_noise]).
    Status:   a small model: a test of one arrangement of a duet, not a law of
              interaction.  Checked on it: the count given is not the count
              received ([giving_is_not_receiving]); equal sound with different
              histories ([same_sound_different_history]); one recipient makes a
              link and does not make a common start
              ([one_recipient_suffices_for_link]); what the message must
              distinguish ([necessary_distinctions]); a masked count and its
              replacement ([change_alone_does_not_suffice]).
    STATUS: 34 Qed, 0 Admitted, 0 axioms
    Author: Horsocrates | Date: December 2026

    ============================== E/R/R razbor ==============================
    Goal: both musicians enter at one moment by one count.
    Rules (they stand before the roles and the elements):
      - the start needs a common signal.  This is a decision about the duet and
        a part of the definition [coordinated], not a theorem of the file;
      - the agreed convention: the entry is one gap after the last click;
      - the count has to reach every player who has to enter; following it is a
        rule of the part each one plays;
      - if the drummer hears the noise that masks the count, the start is moved.
    Roles (the functions the rules call for): two parts and the coordination of
      the start.  Releasing the third role leaves both parts occupied and the
      plan unstaffed ([vacant_start_role]).
    Elements (selected for the roles): the drummer holds two roles, the
      guitarist one; a count, a history and a revision are finite records.
    P4 diagnostic (could it be otherwise? — answered by explicit histories):
      - the count is given and the guitarist misses it ([missed]);
      - both receive it and one plays by a plan of one's own ([own_plan]);
      - nobody gives a count and both happen to enter together ([accidental]);
      - the start is moved and the replacement is missed again, or it is
        received and names the old moment ([change_alone_does_not_suffice],
        [receipt_does_not_prove_adjustment]).
    Boundaries:
      1. No cause is inferred from audible simultaneity: a history with a count
         and a history without one can sound the same.
      2. An observed onset does not determine the response of a player
         ([observations_cannot_decide]).
      3. The time limits in [adjusted] are an assumption of the check, not a
         general deadline for a timely response.
      4. The rule on moving the start is a decision about the arrangement of
         this duet.  Nothing is inferred about conduct after an actual start or
         about personal fault.
      5. A history holds at most one issued count; [all_recipients_same_event]
         rests on this.
      6. One entrance is modelled.  Keeping the tempo, the physics of sound and
         the ability to hear are outside.
*)


From ToS.foundation Require Import ERREnsembleEntrance.
From Stdlib Require Import Lia.
From ToS Require Import TheoryOfSystems_Core_ERR Roles.
Import ConcreteRoles.

(* ================================================================== *)
(** ** 1. Three roles, one count, two players                          *)
(* ================================================================== *)

(** Module [SharedStart]: the plan of the duet, the count and its convention,
    and histories in which issuing, receiving and following are separate. *)
Module SharedStart.
Inductive Player := Drummer | Guitarist.
Inductive Task := DrumPart | GuitarPart | CoordinateStart.
Definition band := mkSystem L2
  (mkCriterion L2 Player (fun _ => True) L1 L1_lt_L2) (Finite 2) UniquePerRole.
(** The drummer holds the drum part and the coordination of the start, the
    guitarist holds the guitar part. *)
Definition owner k := match k with GuitarPart => Guitarist | _ => Drummer end.
Definition number k := match k with DrumPart => 0 | GuitarPart => 1 | CoordinateStart => 2 end.
Definition roles : Plan band.
Proof.
  refine (@make_plan L2 band Task
    (fun k => mkRoleSpec Player (number k) (fun x => x = owner k) (Essential 1)) _ _).
  - intros [] []; simpl; congruence.
  - intros []; left; reflexivity.
Defined.
Definition booked : State roles.
Proof.
  refine (@make_state L2 band roles (fun k => Some (owner k)) _).
  intros k x H. split; [exact I|]. inversion H. reflexivity.
Defined.
(* The example allows giving the count before playing one's part.
   Physical ability and the period of readiness are model inputs. *)
Definition compatible (_ : Player) (tasks : Task -> Prop) :=
  ~ (tasks DrumPart /\ tasks GuitarPart).
(** The plan works with two players for three roles: coordination of the start
    is a role of its own, held by the drummer. *)
Theorem two_players_three_roles :
  operational roles booked compatible /\
  occupant roles booked DrumPart = Some Drummer /\
  occupant roles booked CoordinateStart = Some Drummer /\
  occupant roles booked GuitarPart = Some Guitarist.
Proof.
  split; [|repeat split; reflexivity]. split; [intros [] _; reflexivity|].
  intros x _ [H K]. simpl in H,K. congruence.
Qed.
(** With the coordinating role released, both parts stay occupied and the plan
    is no longer staffed. *)
Theorem vacant_start_role :
  let s := release roles booked CoordinateStart in
  occupant roles s DrumPart = Some Drummer /\
  occupant roles s GuitarPart = Some Guitarist /\ ~ staffed roles s.
Proof.
  cbv zeta. split; [reflexivity|]. split; [reflexivity|].
  intro H. specialize (H CoordinateStart eq_refl). discriminate.
Qed.

(* One event identity and a sequence of at least two stick clicks.
   The agreed convention in this example is to enter one beat later. *)
Record CountIn := countIn { serial : nat; begin_at : nat; extra_clicks : nat;
                             gap_minus_one : nat }.
Definition size c := 2 + extra_clicks c.
Definition gap c := S (gap_minus_one c).
Definition click c i := begin_at c + i * gap c.
Definition entry c := click c (size c).
(** Every click of the count comes before the entry. *)
Theorem clicks_precede_entry : forall c i, i < size c -> click c i < entry c.
Proof. intros c i H. unfold entry, click, gap. nia. Qed.
(** The convention of the model: the entry is one gap after the last click. *)
Theorem last_click_rule : forall c, click c (size c - 1) + gap c = entry c.
Proof. intros c. unfold entry, click, size. nia. Qed.

(* Issuance, receipt and acting on the signal are separate data.
   Independent is an onset chosen without reference to this count. *)
Inductive Response := Follow | Independent (time : nat).
Record History := log { issued : option CountIn; received : Player -> option CountIn;
                        response : Player -> Response }.
(** The onset of a player: for one who follows, the entry of the count received,
    and none if no count was received; for an independent one, the time chosen. *)
Definition onset h p :=
  match response h p with
  | Follow => option_map entry (received h p)
  | Independent t => Some t
  end.
(** A common start: the drummer holds the coordinating role, one count is issued
    and both players receive that count.  [coordinated] adds that both follow. *)
Definition common_start (s : State roles) h c :=
  occupant roles s CoordinateStart = Some Drummer /\
  issued h = Some c /\ forall p, received h p = Some c.
Definition coordinated s h :=
  exists c, common_start s h c /\ forall p, response h p = Follow.
Definition audible h t := forall p, onset h p = Some t.
(** One count received by both and followed by both gives one audible entry. *)
Theorem common_count_works : forall s h c, common_start s h c ->
  (forall p, response h p = Follow) -> audible h (entry c).
Proof.
  intros s h c [_ [_ R]] F p. unfold onset. rewrite F,R. reflexivity.
Qed.
(** A coordinated history has an issued count whose entry is what is heard.
    That a coordinated start has a count is part of the definition. *)
Theorem actual_count_needed : forall s h, coordinated s h ->
  exists c, issued h = Some c /\ audible h (entry c).
Proof.
  intros s h [c [C F]]. exists c. split; [exact (proj1 (proj2 C))|].
  exact (common_count_works s h c C F).
Qed.
Definition on_count c := log (Some c) (fun _ => Some c) (fun _ => Follow).
Definition accidental t := log None (fun _ => None) (fun _ => Independent t).
(** Equal sound, different histories: in one both follow the count, in the
    other no count exists and both enter at the same time by themselves. *)
Theorem same_sound_different_history : forall c,
  coordinated booked (on_count c) /\ audible (on_count c) (entry c) /\
  audible (accidental (entry c)) (entry c) /\ ~ coordinated booked (accidental (entry c)).
Proof.
  intro c. split.
  - exists c. repeat split; reflexivity.
  - split; [intro p; reflexivity|]. split; [intro p; reflexivity|].
    intros [d [[_ [E _]] _]]. discriminate.
Qed.
(** The count is given, the drummer has it, the guitarist does not. *)
Definition missed c := log (Some c)
  (fun p => match p with Drummer => Some c | Guitarist => None end)
  (fun _ => Follow).
(** Giving is not receiving: the count is issued, the guitarist has no onset,
    and the history is not coordinated. *)
Theorem giving_is_not_receiving : forall c,
  issued (missed c) = Some c /\ onset (missed c) Drummer = Some (entry c) /\
  onset (missed c) Guitarist = None /\ ~ coordinated booked (missed c).
Proof.
  intro c. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
  intros [d [[_ [_ R]] _]]. specialize (R Guitarist). discriminate.
Qed.
(** Both receive the count and one enters a beat later: receiving does not
    replace the rule of following. *)
Theorem rule_for_following_matters : forall c, exists h,
  common_start booked h c /\ onset h Drummer = Some (entry c) /\
  onset h Guitarist = Some (S (entry c)).
Proof.
  intro c. exists (log (Some c) (fun _ => Some c)
          (fun p => match p with Drummer => Follow | Guitarist => Independent (S (entry c)) end)).
  repeat split; reflexivity.
Qed.
(** [ResultCheck.clock] reads only the two onset times: the beat of the cue may
    be any.  The field [cue] is a number and cannot say that no count was
    issued. *)
Theorem old_clock_ignores_cue : forall t u v x y,
  ResultCheck.clock t (Entrance.trace u x y) <->
  ResultCheck.clock t (Entrance.trace v x y).
Proof. reflexivity. Qed.
(** With one tempo the beats of the same number coincide if and only if the
    beginnings coincide. *)
Theorem same_tempo_different_origin : forall a b n period : nat,
  a + n * period = b + n * period <-> a = b.
Proof. intros. lia. Qed.
End SharedStart.

(* ================================================================== *)
(** ** 2. A link, delivery to both, following                          *)
(* ================================================================== *)

From Stdlib Require Import List Arith Lia.
From ToS.foundation Require Import ERRLink.
Import ListNotations SharedStart.

(** Module [Interaction]: the link across a boundary from [ERRLink] is compared
    with delivery to both players and with following.  It is not assumed that
    an observed onset determines the response of a player. *)
Module Interaction.
(** For any relation on two sides: it splits into two inner relations if and
    only if nothing is related across the boundary. *)
Theorem sum_iff_no_crossing {A B : Type} (R : A+B -> A+B -> Prop) :
  sum_decomposable R <-> ~ links_across R.
Proof.
  split.
  - intros D L. exact (linked_not_sum _ _ _ L D).
  - intro H. exists (fun a a' => R (inl a) (inl a')),
                    (fun b b' => R (inr b) (inr b')).
    intros [a|b] [c|d]; simpl; try reflexivity.
    + split; [intro E; apply H; exists a,d; now left|contradiction].
    + split; [intro E; apply H; exists c,b; now right|contradiction].
Qed.

(* Fix the boundary: issued count events on one side, recipients on the other. *)
Definition delivery (h : History) (x y : CountIn + Player) :=
  match x,y with
  | inl c, inr p => issued h = Some c /\ received h p = Some c
  | _,_ => False
  end.
(** One and the same issued count is delivered to every player. *)
Definition reaches_both h := exists c, forall p, delivery h (inl c) (inr p).
(** One recipient is enough for a link across the boundary, and it is not
    enough for delivery to both or for a coordinated start. *)
Theorem one_recipient_suffices_for_link : forall c,
  links_across (delivery (missed c)) /\
  ~ sum_decomposable (delivery (missed c)) /\
  ~ reaches_both (missed c) /\ ~ coordinated booked (missed c).
Proof.
  intro c. assert (L : links_across (delivery (missed c))).
  { exists c, Drummer. left. split; reflexivity. }
  split; [exact L|]. split; [exact (linked_not_sum _ _ _ L)|]. split.
  - intros [d H]. destruct (H Guitarist) as [_ G]. discriminate.
  - exact (proj2 (proj2 (proj2 (giving_is_not_receiving c)))).
Qed.
(** Delivery to both is the same as delivery to each, since a history holds at
    most one issued count. *)
Theorem all_recipients_same_event : forall h,
  reaches_both h <-> (forall p, exists c, delivery h (inl c) (inr p)).
Proof.
  intro h. split.
  - intros [c H] p. exists c. apply H.
  - intro H. destruct (H Drummer) as [d [D _]]. exists d. intro p.
    destruct (H p) as [c [C R]]. rewrite D in C. inversion C; subst.
    split; assumption.
Qed.
(** A coordinated start is delivery to both together with following by both. *)
Theorem coverage_and_response : forall h,
  coordinated booked h <-> reaches_both h /\ forall p, response h p = Follow.
Proof.
  intro h. split.
  - intros [c [[_ [I R]] F]]. split; [exists c; intro p; split; auto|exact F].
  - intros [[c R] F]. exists c. split; [|exact F].
    split; [reflexivity|]. split; [exact (proj1 (R Drummer))|].
    intro p. exact (proj2 (R p)).
Qed.

(* The guitarist receives the count, but plays by an independent plan. *)
Definition own_plan c t := log (Some c) (fun _ => Some c)
  (fun p => match p with Drummer => Follow | Guitarist => Independent t end).
(** The count reaches both, the guitarist enters a beat later, and there is no
    common moment of entry. *)
Theorem late_despite_delivery : forall c,
  reaches_both (own_plan c (S (entry c))) /\
  ~ (exists t, audible (own_plan c (S (entry c))) t).
Proof.
  intro c. split; [exists c; intro p; split; reflexivity|].
  intros [t H]. pose proof (H Drummer) as D. specialize (H Guitarist).
  change (Some (entry c) = Some t) in D.
  change (Some (S (entry c)) = Some t) in H.
  injection D as D. injection H as H. lia.
Qed.
(** What an observer of the duet has: the count issued, the counts received,
    the onsets.  The response is not among them. *)
Definition same_observations h k :=
  issued h = issued k /\
  (forall p, received h p = received k p) /\
  (forall p, onset h p = onset k p).
(** Two histories with the same observations: in one both follow the count, in
    the other the guitarist has chosen the same moment independently. *)
Theorem same_delivery_same_time : forall c,
  same_observations (on_count c) (own_plan c (entry c)) /\
  coordinated booked (on_count c) /\ ~ coordinated booked (own_plan c (entry c)).
Proof.
  intro c. split.
  - split; [reflexivity|]. split; intros []; reflexivity.
  - split; [exact (proj1 (same_sound_different_history c))|].
    intros [d [_ F]]. specialize (F Guitarist). discriminate.
Qed.
(** Hence no test that respects these observations tells a coordinated start
    from an uncoordinated one. *)
Theorem observations_cannot_decide : forall c : CountIn,
  ~ (exists test : History -> Prop,
     (forall h k, same_observations h k -> test h -> test k) /\
     (forall h, test h <-> coordinated booked h)).
Proof.
  intros c [test [stable spec]].
  destruct (same_delivery_same_time c) as [E [yes no]]. apply no.
  apply (proj1 (spec _)). eapply stable; [exact E|].
  apply (proj2 (spec _)). exact yes.
Qed.
(** The table of [ERRLink] does not determine the results: a win for each side
    and two draws give the same score 2 : 2. *)
Theorem equal_totals_different_results :
  let wins := [mkGame 0 WinA; mkGame 1 WinB] in
  let draws := [mkGame 0 Draw; mkGame 1 Draw] in
  table wins = (2,2) /\ table wins = table draws /\ map result wins <> map result draws.
Proof. cbv zeta. split; [reflexivity|]. split; [reflexivity|discriminate]. Qed.
End Interaction.

(* ================================================================== *)
(** ** 3. What the channel has to carry                                *)
(* ================================================================== *)

From ToS Require Import TheoryOfSystems_Core_ERR.
From ToS.foundation Require Import ERRComposition ERROperator.
Import SharedStart.
(** Module [CueTransfer]: which differences must a channel transmit?  The input
    is an actual count, the output is a moment of entry.  Both systems carry a
    trivial relation, so preserving the relation demands nothing, and the
    requirement of a correct moment is seen by itself. *)
Module CueTransfer.
Definition simple (X : Type) : FunctionalSystem L2.
Proof.
  refine {| fs_constitution := TrivialConstitution; fs_domain := X;
            fs_relations := (fun _ _ => True); fs_functional := I;
            fs_element_level := fun _ => L1; fs_level_valid := fun _ => _ |}.
  exact L1_lt_L2.
Defined.
Definition signal := simple CountIn.
Definition times := simple nat.
Definition wire (f : CountIn -> nat) : ERRMorphism signal times :=
  @mkERRMorphism L2 signal times f (fun _ _ _ => I).
(** The action of the count on the times, as an outside operator. *)
Definition send (f : CountIn -> nat) : OutsideOperator times :=
  outside_via signal (wire f) (err_id signal).
(** A transfer is correct if every count gives its own moment of entry. *)
Definition correct (f : CountIn -> nat) :=
  forall c, err_map (oo_action (send f)) c = entry c.
Theorem direct_works : correct entry.
Proof. intro c. reflexivity. Qed.

(* A listener gets only the message, with the same decoding rule each time. *)
Definition enough {M : Type} (message : CountIn -> M) :=
  exists decode : M -> nat, correct (fun c => decode (message c)).
(** What the channel must carry: if a message is enough, counts with one
    message have one moment of entry.  Counts that differ in the moment must
    differ in the message. *)
Theorem necessary_distinctions {M} (message : CountIn -> M) :
  enough message -> forall c d, message c = message d -> entry c = entry d.
Proof.
  intros [decode ok] c d E. change (forall x, decode (message x) = entry x) in ok.
  now rewrite <- (ok c), <- (ok d), E.
Qed.
Definition early := countIn 0 0 0 0.
Definition later := countIn 1 1 0 0.
(** The gap alone is not enough: two counts of one tempo begin at different
    times. *)
Theorem tempo_alone_fails : ~ enough gap.
Proof.
  intro H. pose proof (necessary_distinctions gap H early later eq_refl) as E.
  discriminate.
Qed.
(** A constant answer is right for one count and wrong for another: one
    success does not make a transfer correct. *)
Theorem matches_once_only :
  err_map (oo_action (send (fun _ => entry early))) early = entry early /\
  ~ correct (fun _ => entry early).
Proof.
  split; [reflexivity|intro H; specialize (H later); discriminate].
Qed.
(* Serial numbers distinguish count events. For recovering the target time
   only, the last click and the interval suffice. *)
Definition last_and_gap c := (click c (size c - 1), gap c).
(** The last click and the gap are enough for the moment, and they do not
    identify the count: two different counts share them. *)
Theorem timestamp_instead_of_identity :
  enough last_and_gap /\
  exists c d, c <> d /\ last_and_gap c = last_and_gap d.
Proof.
  split.
  - exists (fun p => fst p + snd p). intro c. exact (last_click_rule c).
  - exists early, (countIn 1 0 0 0). split; [discriminate|reflexivity].
Qed.

(* A local design test. If the recipient follows what arrives,
   a requirement on the sender alone still permits a lost count. *)
Definition sent h c := issued h = Some c.
Definition delivered h c := sent h c /\ forall p, received h p = Some c.
Definition use_if_received h c :=
  forall p, received h p = Some c -> response h p = Follow.
(** The count is sent, every player would follow what is received, and the
    entry fails, because the guitarist has received nothing. *)
Theorem missing_link c :
  sent (missed c) c /\ use_if_received (missed c) c /\
  ~ delivered (missed c) c /\ ~ audible (missed c) (entry c).
Proof.
  split; [reflexivity|]. split; [intros [] _; reflexivity|]. split.
  - intros [_ H]. specialize (H Guitarist). discriminate.
  - intro H. specialize (H Guitarist). discriminate.
Qed.
(** Delivery to both with the same rule of following gives a coordinated start
    at the entry of the count. *)
Theorem receipt_closes_gap h c :
  delivered h c -> use_if_received h c -> coordinated booked h /\ audible h (entry c).
Proof.
  intros [I R] F. assert (C : common_start booked h c) by (split; [reflexivity|now split]).
  assert (U : forall p, response h p = Follow) by (intro p; exact (F p (R p))).
  split; [now exists c|exact (common_count_works booked h c C U)].
Qed.
End CueTransfer.

(* ================================================================== *)
(** ** 4. A masked count and its replacement                           *)
(* ================================================================== *)

From Stdlib Require Import Lia.
Import SharedStart CueTransfer.

(** Module [AdjustedStart]: the guitarist misses the original count.  A
    replacement, if issued, takes the place of that attempt.  That the drummer
    who hears the noise has to move the start is a decision about this duet;
    the time limits of a timely response are a test assumption, not a general
    deadline. *)
Module AdjustedStart.

(* 'heard' records the drummer hearing the interfering noise.
   'received' in a History records the musicians receiving the cue. *)
Record Revision := revision {
  change_at : nat;
  replacement : CountIn;
  final_history : History
}.
(** The count in force, the history that follows, and the result of the
    coordinating role: the count in force has reached both players. *)
Definition selected (original : CountIn) (r : option Revision) :=
  match r with Some a => replacement a | None => original end.
Definition outcome (original : CountIn) (r : option Revision) :=
  match r with Some a => final_history a | None => missed original end.
Definition sync_result original r :=
  delivered (outcome original r) (selected original r).

(** A change of plan: made at or after the detection of the noise, before the
    old entry and before the entry it sets, which differs from the old one.  The
    change and its communication are tested separately. *)
Definition adjusted (c : CountIn) (detected : nat) (r : option Revision) :=
  match r with
  | None => False
  | Some a => detected <= change_at a /\ change_at a < entry c /\
              change_at a < entry (replacement a) /\
              entry (replacement a) <> entry c
  end.
Definition responds_to_noise c (heard : option nat) r :=
  forall t, heard = Some t -> adjusted c t r.

(** Without a replacement the masked count gives no result. *)
Theorem first_attempt_fails c : ~ sync_result c None.
Proof. exact (proj1 (proj2 (proj2 (missing_link c)))). Qed.

(** Leaving the plan as it is does not answer a noise that was heard. *)
Theorem ignoring_heard_noise c t : ~ responds_to_noise c (Some t) None.
Proof. intro H. exact (H t eq_refl). Qed.

(* This is a bound on the chosen scheduling model. Nothing is inferred
   about conduct after an actual start or about personal culpability. *)
Theorem timely_change_requires_opportunity c t r :
  responds_to_noise c (Some t) r -> t < entry c.
Proof.
  intro H. specialize (H t eq_refl). destruct r as [a|]; cbn [adjusted] in H; [lia|contradiction].
Qed.

(** In this model the result needs a replacement count, issued and received by
    both players. *)
Theorem result_requires_replacement c r :
  sync_result c r -> exists a, r = Some a /\
     issued (final_history a) = Some (replacement a) /\
     forall p, received (final_history a) p = Some (replacement a).
Proof.
  destruct r as [a|]; intro H.
  - exists a. split; [reflexivity|exact H].
  - exact (False_rect _ (first_attempt_fails c H)).
Qed.

(** The same change and the same count issued: in one history the guitarist
    misses it again, in the other both receive it.  Moving the start does not
    by itself give the result. *)
Theorem change_alone_does_not_suffice c d t :
  t < entry c -> entry c < entry d ->
  let lost := Some (revision t d (missed d)) in
  let ok := Some (revision t d (on_count d)) in
  responds_to_noise c (Some t) lost /\
  responds_to_noise c (Some t) ok /\
  issued (outcome c lost) = issued (outcome c ok) /\
  ~ sync_result c lost /\ sync_result c ok.
Proof.
  intros T D. cbv zeta. split.
  - intros s E. injection E as E. subst s. change (t <= t /\ t < entry c /\ t < entry d /\ entry d <> entry c). lia.
  - split.
    + intros s E. injection E as E. subst s. change (t <= t /\ t < entry c /\ t < entry d /\ entry d <> entry c). lia.
    + split; [reflexivity|]. split.
      * exact (first_attempt_fails d).
      * split; [reflexivity|intro p; reflexivity].
Qed.

(** A replacement with the old moment of entry can reach both players, and the
    requirement to move the start stays unmet. *)
Theorem receipt_does_not_prove_adjustment c d t :
  entry d = entry c ->
  let r := Some (revision t d (on_count d)) in
  sync_result c r /\ ~ responds_to_noise c (Some t) r.
Proof.
  intro E. split.
  - split; [reflexivity|intro p; reflexivity].
  - intro H. specialize (H t eq_refl). exact (proj2 (proj2 (proj2 H)) E).
Qed.

(** With the count in force delivered and followed, both enter at its moment. *)
Theorem players_follow_new_time c r :
  sync_result c r ->
  use_if_received (outcome c r) (selected c r) ->
  coordinated booked (outcome c r) /\ audible (outcome c r) (entry (selected c r)).
Proof. exact (receipt_closes_gap _ _). Qed.

(** An example in numbers.  Four clicks at 0, 1, 2, 3 are masked, the entry was
    set at 4.  At 3 another attempt is scheduled; its clicks at 5, 6, 7, 8 set
    the entry at 9. *)
Definition before := countIn 0 0 2 0.
Definition after := countIn 1 5 2 0.
Definition retry := Some (revision 3 after (on_count after)).
Theorem four_click_example :
  entry before = 4 /\ entry after = 9 /\
  responds_to_noise before (Some 3) retry /\
  sync_result before retry /\ audible (outcome before retry) 9.
Proof.
  split; [reflexivity|]. split; [reflexivity|].
  pose proof (change_alone_does_not_suffice before after 3
       (ltac:(change (3 < 4); lia)) (ltac:(change (4 < 9); lia))) as X.
  split; [exact (proj1 (proj2 X))|]. split.
  - exact (proj2 (proj2 (proj2 (proj2 X)))).
  - intro p; reflexivity.
Qed.
End AdjustedStart.
