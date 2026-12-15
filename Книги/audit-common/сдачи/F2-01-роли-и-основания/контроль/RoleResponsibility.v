(* A team's duty to respond and the ethics of restitution are separate.
   This audit tests a specified rule. It does not derive an obligation
   from an observed failure or from the mere ability to intervene. *)
From Stdlib Require Import Arith List QArith Lqa Lia.
From ToS.ethics Require EthicsResponsibility.
From ToS Require Import L5Resolution.
Require InfluenceProbability RoleWeight.
Open Scope nat_scope.

Module FollowUp.
  (* A known and diagnosed problem, a free choice, and two available,
     approved responses. Only the duty to carry out one of them before
     the deadline is tested. A duty to investigate is a separate rule. *)
  Inductive Actor := Coach | Defender.
  Inductive Measure := TargetedDrill | Reassignment.
  Record Review := review {
    initial_error_by : Actor;
    assigned_by_role : Actor;
    response : option (Measure * nat);
    recurred : bool
  }.

  Definition timely deadline r :=
    exists m t, response r = Some (m,t) /\ t <= deadline.
  Definition omission deadline who r :=
    assigned_by_role r = who /\ ~ timely deadline r.

  Theorem separate_errors : forall deadline,
    let r := review Defender Coach None true in
    initial_error_by r <> Coach /\
    omission deadline Coach r /\ ~ omission deadline Defender r.
  Proof.
    intros d r. split; [discriminate|]. split.
    - split; [reflexivity|]. intros [m [t [E _]]]. discriminate.
    - intros [E _]. discriminate.
  Qed.

  (* The correction rule in this exercise depends on who holds the
     relevant role and on their response, even if the source changes. *)
  Theorem same_assignment_and_response : forall deadline who a b,
    assigned_by_role a = assigned_by_role b -> response a = response b ->
    (omission deadline who a <-> omission deadline who b).
  Proof. intros d who a b H E. unfold omission, timely. now rewrite H, E. Qed.

  Theorem deadline_matters : forall d source m again,
    timely d (review source Coach (Some (m,d)) again) /\
    omission d Coach (review source Coach (Some (m,S d)) again).
  Proof.
    intros d source m again. split.
    - exists m, d. split; [reflexivity|apply Nat.le_refl].
    - split; [reflexivity|]. intros [a [t [E L]]].
      cbn in E. inversion E; subst. exact (Nat.nle_succ_diag_l d L).
  Qed.

  (* For either value of recurrence, two otherwise identical reports
     can differ in whether the coach fulfilled the stated requirement. *)
  Theorem recurrence_does_not_decide : forall d again,
    let acted := review Defender Coach (Some (TargetedDrill,d)) again in
    let idle := review Defender Coach None again in
    recurred acted = recurred idle /\
    ~ omission d Coach acted /\ omission d Coach idle.
  Proof.
    intros d again acted idle. split; [reflexivity|]. split.
    - intros [_ H]. apply H. exists TargetedDrill, d. split; [reflexivity|apply Nat.le_refl].
    - split; [reflexivity|]. intros [m [t [E _]]]. discriminate.
  Qed.
End FollowUp.

Module Inquiry.
  Module E := EthicsResponsibility.

  (* A free coach must review a specific report if it can be reviewed
     before the lineup is fixed. The report can confirm the intended
     choice. The result of the match is observed only afterwards. *)
  Inductive Keeper := Senior | Junior.
  Inductive Result := Win | Draw | Loss.
  Record Review := review {
    required : bool;
    first_chance : option nat;
    checked : option nat;
    chosen : Keeper;
    result : Result
  }.

  (* first_chance is the earliest feasible completion time, accounting
     for access and time needed to review. It is not just delivery time. *)
  Definition possible d chance :=
    exists t : nat, chance = Some t /\ t <= d.
  Definition completed d r :=
    exists a t, first_chance r = Some a /\ checked r = Some t /\
                a <= t /\ t <= d.
  Definition missed d r :=
    required r = true /\ possible d (first_chance r) /\ ~ completed d r.

  Theorem same_choice_and_result : forall d k y,
    let read := review true (Some d) (Some d) k y in
    let skipped := review true (Some d) None k y in
    chosen read = chosen skipped /\ result read = result skipped /\
    ~ missed d read /\ missed d skipped.
  Proof.
    intros d k y read skipped. split; [reflexivity|]. split; [reflexivity|].
    split.
    - intros [_ [_ N]]. apply N. exists d,d. repeat split; reflexivity.
    - split; [reflexivity|]. split.
      + exists d. split; reflexivity.
      + intros [a [t [_ [H _]]]]. discriminate.
  Qed.

  Theorem no_verdict_from_outcome : forall d,
    ~ exists verdict : Keeper -> Result -> Prop,
        forall r, verdict (chosen r) (result r) <-> missed d r.
  Proof.
    intros d [test H].
    destruct (same_choice_and_result d Junior Loss) as [_ [_ [N M]]].
    apply N. apply (proj1 (H (review true (Some d) (Some d) Junior Loss))).
    exact (proj2 (H (review true (Some d) None Junior Loss)) M).
  Qed.

  Theorem no_access_in_time : forall d r,
    ~ possible d (first_chance r) -> ~ missed d r.
  Proof. intros d r N [_ [A _]]. exact (N A). Qed.

  (* Step 64. For a fact not yet known, suppose one encodes only
     whether the gap was actually noticed. A timely signal here means
     a feasible way to recognize the gap, not necessarily to resolve it.
     This is a test of that encoding, not a change to E.Epist. *)
  Definition by_notice (noticed : bool) : E.Epist :=
    if noticed then E.KnownUnknown else E.UnknownUnknown.
  Definition honest64 (intent noticed : bool) d signal :=
    intent = true /\ noticed = false /\ ~ possible d signal.

  Theorem missing_condition : forall i n d s,
    honest64 i n d s <->
    E.honest_ignorance i (by_notice n) /\ ~ possible d s.
  Proof.
    intros i [] d s; unfold honest64, E.honest_ignorance, by_notice;
      intuition discriminate.
  Qed.

  Theorem same_notice_different_access : forall d,
    E.honest_ignorance true (by_notice false) /\
    ~ E.duty_applies (by_notice false) /\
    honest64 true false d None /\
    ~ honest64 true false d (Some d).
  Proof.
    intro d. assert (H : E.honest_ignorance true (by_notice false)) by
      (split; reflexivity).
    split; [exact H|]. split; [exact (E.honest_ignorance_no_duty _ _ H)|].
    split.
    - split; [reflexivity|]. split; [reflexivity|]. intros [t [E _]]. discriminate.
    - intros [_ [_ N]]. apply N. exists d. split; reflexivity.
  Qed.
End Inquiry.

Module DecisionTime.
  Import Inquiry ListNotations.
  Module T := InfluenceProbability.Tournament.

  (* The role supplies the full list, including skipped checks. They
     are jointly feasible when available. The deadline is the time
     when the coach must decide, not a deadline for learning the truth. *)
  Definition fulfilled d (checks : list Review) :=
    forall r, In r checks -> required r = true ->
      possible d (first_chance r) -> completed d r.

  Lemma missed_excludes_fulfilment : forall d checks r,
    In r checks -> missed d r -> ~ fulfilled d checks.
  Proof.
    intros d checks r I [R [A N]] F. exact (N (F r I R A)).
  Qed.

  (* A video is available by d. A second observation first becomes
     possible at the next step. Both concern the same open question. *)
  Definition file d watched :=
    [review true (Some d) watched Junior Loss;
     review true (Some (S d)) None Junior Loss].

  Lemma due_at_decision : forall d watched,
    fulfilled d (file d watched) <-> watched = Some d.
  Proof.
    intros d watched. split.
    - intro F.
      assert (A : possible d (Some d)) by (exists d; split; reflexivity).
      destruct (F (review true (Some d) watched Junior Loss)
        (or_introl eq_refl) eq_refl A) as [a [t [Ha [Ht [L U]]]]].
      cbn in Ha, Ht. inversion Ha; subst a. now rewrite Ht, (Nat.le_antisymm _ _ U L).
    - intros -> r [<-|[<-|[]]] R A.
      + exists d,d. repeat split; reflexivity.
      + destruct A as [t [E L]]. cbn in E. inversion E; subst t.
        exact (False_rect _ (Nat.nle_succ_diag_l d L)).
  Qed.

  Theorem same_gap_different_care : forall d,
    E.duty_applies E.KnownUnknown /\
    ~ E.honest_ignorance true E.KnownUnknown /\
    fulfilled d (file d (Some d)) /\ ~ fulfilled d (file d None).
  Proof.
    intro d. rewrite !due_at_decision. split; [reflexivity|].
    split; [intros [_ H]; discriminate|]. split; [reflexivity|discriminate].
  Qed.

  (* Compare the two forecasts for every still admissible value of r.
     This tests robustness of a comparison. It is not a decision rule. *)
  Local Open Scope Q_scope.
  Definition at_least_as_good (k : Keeper) (r : Q) :=
    match k with
    | Senior => T.youth r <= T.incumbent
    | Junior => T.incumbent <= T.youth r
    end.
  Definition throughout k lo hi :=
    forall r, lo <= r <= hi -> at_least_as_good k r.

  Theorem range_test : forall lo hi, lo <= hi ->
    (throughout Senior lo hi <-> hi <= (9#40)) /\
    (throughout Junior lo hi <-> (9#40) <= lo).
  Proof.
    intros lo hi L. unfold throughout, at_least_as_good, T.youth,
      T.incumbent, T.forecast. split; split.
    - intro H. specialize (H hi ltac:(lra)). lra.
    - intros H r B. lra.
    - intro H. specialize (H lo ltac:(lra)). lra.
    - intros H r B. lra.
  Qed.

  Example diligence_without_uniform_choice : forall d,
    fulfilled d (file d (Some d)) /\
    ~ (exists k, throughout k (21#100) (25#100)) /\
    T.youth (21#100) < T.incumbent < T.youth (25#100).
  Proof.
    intro d. split; [now apply due_at_decision|]. split.
    - destruct (range_test (21#100) (25#100) ltac:(lra)) as [A B].
      intros [[] H]; [apply A in H|apply B in H]; lra.
    - split; reflexivity.
  Qed.

  Example uncertain_but_same_preference :
    (23#100) < (25#100) /\
    forall r, (23#100) <= r <= (25#100) -> T.incumbent < T.youth r.
  Proof.
    split; [reflexivity|]. intros r H. apply T.keeper_threshold. lra.
  Qed.
End DecisionTime.

Module CoachChoice.
  Import Inquiry ListNotations.
  Module T := InfluenceProbability.Tournament.
  Module Team := RoleWeight.Team.

  (* The coach supplies a criterion on eligible candidates. With two
     keepers, a strict order is determined by its first member. *)
  Definition rank (first k : Keeper) : nat :=
    match first, k with
    | Senior, Senior | Junior, Junior => 0
    | _, _ => 1
    end.
  Definition priority (first : Keeper) : DecTotalOrder Keeper.
  Proof.
    refine {| dto_le := fun x y => rank first x <= rank first y;
              dto_le_dec := fun x y => le_dec (rank first x) (rank first y) |}.
    - intros x y. lia.
    - destruct first; intros [] []; cbn; intros; try reflexivity; lia.
    - intros x y z. apply Nat.le_trans.
  Defined.

  Local Open Scope Q_scope.
  Definition preferred (criterion : Keeper -> Q) (tie : Keeper) :=
    if Qlt_le_dec (criterion Senior) (criterion Junior) then Junior
    else if Qlt_le_dec (criterion Junior) (criterion Senior) then Senior
    else tie.

  Definition assign criterion tie :=
    @l5_resolve_gen Keeper (priority (preferred criterion tie)).
  Definition person k := match k with Senior => Team.A | Junior => Team.C end.

  Theorem respects_pool : forall criterion tie pool k,
    assign criterion tie pool = Some k ->
    In k pool /\ Team.feasible Team.B (person k).
  Proof.
    intros c t pool k H. split.
    - exact (@l5_resolve_gen_in _ _ _ _ H).
    - destruct k; apply Team.feasibility; cbn; intuition discriminate.
  Qed.

  (* A different time of announcement alone cannot change the output
     if the criterion, tie policy and candidate set are all unchanged. *)
  Theorem fixed_choice : forall c t pools pools' x y,
    assign c t pools = Some x -> assign c t pools' = Some y ->
    (forall k, In k pools <-> In k pools') -> x = y.
  Proof.
    intros c t. exact (@l5_resolve_gen_deterministic Keeper
      (priority (preferred c t))).
  Qed.

  Theorem only_candidate : forall c t k, assign c t [k] = Some k.
  Proof. reflexivity. Qed.

  (* Comparing lower or upper estimates are two illustrative criteria.
     Neither endpoint is asserted to be the actual probability. *)
  Definition estimate (r : Q) (k : Keeper) :=
    match k with Senior => T.incumbent | Junior => T.youth r end.

  Example same_information : forall tie,
    assign (estimate (21#100)) tie [Senior; Junior] = Some Senior /\
    assign (estimate (25#100)) tie [Senior; Junior] = Some Junior /\
    ~ (exists k, DecisionTime.throughout k (21#100) (25#100)).
  Proof.
    intro t. split; [reflexivity|]. split; [reflexivity|].
    exact (proj1 (proj2 (DecisionTime.diligence_without_uniform_choice 0%nat))).
  Qed.

  Example updated_lower_bound : forall tie,
    assign (estimate (21#100)) tie [Senior; Junior] = Some Senior /\
    assign (estimate (23#100)) tie [Senior; Junior] = Some Junior.
  Proof. intro t. split; reflexivity. Qed.

  Example actual_tie : forall tie,
    assign (estimate (9#40)) tie [Senior; Junior] = Some tie.
  Proof. intros []; reflexivity. Qed.
End CoachChoice.

Module ChoiceOfMethod.
  Import Inquiry CoachChoice ListNotations.

  (* The operator chooses the procedure before any draw. The draw
     supplies a priority, not a claim about ability or equal scores.
     The pool has already passed the applicable eligibility checks. *)
  Inductive Method :=
  | Compare (criterion : Keeper -> Q) (tie : Keeper)
  | DrawLots.
  Inductive Face := Heads | Tails.
  Definition first (m : Method) (f : Face) : Keeper :=
    match m with
    | Compare c tie => preferred c tie
    | DrawLots => match f with Heads => Senior | Tails => Junior end
    end.
  Definition run (m : Method) (f : Face) :=
    @l5_resolve_gen Keeper (priority (first m f)).

  Theorem comparison_ignores_draw : forall c tie f pool,
    run (Compare c tie) f pool = assign c tie pool.
  Proof. reflexivity. Qed.

  Theorem method_preserves_eligibility : forall m f pool k,
    run m f pool = Some k ->
    In k pool /\ Team.feasible Team.B (person k).
  Proof.
    intros m f pool k H. split.
    - exact (@l5_resolve_gen_in _ _ _ _ H).
    - destruct k; apply Team.feasibility; cbn; intuition discriminate.
  Qed.

  Theorem no_extra_candidates : forall m f k,
    run m f [] = None /\ run m f [k] = Some k.
  Proof. intros. split; reflexivity. Qed.

  Theorem resolved_order : forall m f p p' a b,
    run m f p = Some a -> run m f p' = Some b ->
    (forall k, In k p <-> In k p') -> a = b.
  Proof.
    intros m f. exact (@l5_resolve_gen_deterministic Keeper
      (priority (first m f))).
  Qed.

  (* The coach has completed the available checks. No candidate
     dominates over the forecast range. The same method admits both
     outcomes without assuming a tie or a probability for either face. *)
  Example lot_under_uncertainty : forall d,
    DecisionTime.fulfilled d (DecisionTime.file d (Some d)) /\
    ~ (exists k, DecisionTime.throughout k (21#100) (25#100)) /\
    run DrawLots Heads [Senior; Junior] = Some Senior /\
    run DrawLots Tails [Senior; Junior] = Some Junior.
  Proof.
    intro d. destruct (DecisionTime.diligence_without_uniform_choice d)
      as [F [N _]]. split; [exact F|]. split; [exact N|]. split; reflexivity.
  Qed.

  Example same_appointment_different_methods :
    let pool := [Senior; Junior] in
    let m := Compare (estimate (25#100)) Senior in
    m <> DrawLots /\
    run m Tails pool = run DrawLots Tails pool /\
    run m Heads pool <> run DrawLots Heads pool.
  Proof. cbn. split; [discriminate|]. split; [reflexivity|discriminate]. Qed.
End ChoiceOfMethod.

Module AppointmentEffects.
  Import Inquiry.
  Module I := RoleWeight.RoleInteraction.

  (* Both keepers are eligible. Each table concerns the junior, even
     when the senior starts. Compare like situations, one indicator at
     a time. No common unit for motivation and rapport is assumed. *)
  Inductive Day := Ordinary | Birthday.
  Definition Indicator := Day -> Keeper -> nat.
  Definition starter_motivation (m : Indicator) :=
    m Ordinary Junior < m Birthday Junior.
  Definition closer_after_selection (r : Indicator) (day : Day) :=
    r day Senior < r day Junior.

  (* Only when differences within an indicator have a meaning can we
     compare the gain from selection on two different days. *)
  Definition table (r : Indicator) : I.Score :=
    fun starts birthday =>
      r (if birthday then Birthday else Ordinary)
        (if starts then Junior else Senior).
  Lemma stronger_on_birthday : forall r,
    (0 < I.interaction (table r))%Z <->
    r Birthday Senior + r Ordinary Junior < r Birthday Junior + r Ordinary Senior.
  Proof.
    intro r. unfold I.interaction, I.improvement, table,
      RoleWeight.RoleContribution.change. lia.
  Qed.

  (* Two hypothetical responses. The numbers are only markers for
     absence/presence of a particular change in this exercise. *)
  Definition whenever_selected : Indicator := fun _ k =>
    match k with Senior => 0 | Junior => 1 end.
  Definition on_special_day : Indicator := fun day k =>
    match day, k with Birthday, Junior => 1 | _, _ => 0 end.

  Example same_birthday_different_explanations :
    starter_motivation on_special_day /\
    closer_after_selection whenever_selected Birthday /\
    closer_after_selection on_special_day Birthday /\
    (forall k, whenever_selected Birthday k = on_special_day Birthday k) /\
    I.interaction (table whenever_selected) = 0%Z /\
    I.interaction (table on_special_day) = 1%Z.
  Proof.
    repeat split; try reflexivity; try (intros []; reflexivity);
      unfold starter_motivation, closer_after_selection,
        whenever_selected, on_special_day; lia.
  Qed.

  (* Neither a decision nor even both responses on the birthday alone
     identify whether that day magnified the effect of the appointment. *)
  Theorem birthday_alone_insufficient :
    ~ exists test : (Keeper -> nat) -> Prop, forall r : Indicator,
       test (r Birthday) <-> (0 < I.interaction (table r))%Z.
  Proof.
    intros [test H]. destruct same_birthday_different_explanations
      as [_ [_ [_ [_ [A B]]]]].
    assert (P : test (on_special_day Birthday)).
    { apply (proj2 (H on_special_day)). rewrite B. lia. }
    change (test (whenever_selected Birthday)) in P.
    apply (proj1 (H whenever_selected)) in P. rewrite A in P. lia.
  Qed.
End AppointmentEffects.

Module RestitutionAudit.
  Module E := EthicsResponsibility.
  (* Ethics step 63. The extra fact is that the harm resulted from a
     wrong choice. It is not a judgement about the actor's intent. *)
  Definition under_step_63 (a : E.RAct) (from_wrong_choice : Prop) :=
    E.responsible a /\ E.harm a = true /\ from_wrong_choice.

  Theorem exact_extra_condition : forall a wrong,
    under_step_63 a wrong <-> E.owes_restitution a /\ wrong.
  Proof. unfold under_step_63, E.owes_restitution. tauto. Qed.

  (* The domain decides which readings of a record are admissible.
     Varying an unrestricted Prop does not exhibit two real cases.
     In particular, an intervention alone is no witness of harm. *)
  Definition agrees_on (possible : E.RAct -> Prop -> Prop) :=
    forall a wrong, possible a wrong ->
      (E.owes_restitution a <-> under_step_63 a wrong).

  Theorem agreement_iff : forall (possible : E.RAct -> Prop -> Prop),
    agrees_on possible <->
    (forall a wrong, possible a wrong ->
       E.responsible a -> E.harm a = true -> wrong).
  Proof.
    intro possible. split.
    - intros H a wrong P R D.
      destruct (proj1 (H a wrong P) (conj R D)) as [_ [_ W]]. exact W.
    - intros H a wrong P. rewrite exact_extra_condition.
      split.
      + intros [R D]. split; [exact (conj R D)|exact (H a wrong P R D)].
      + intros [R _]. exact R.
  Qed.

  (* A stronger objection to the representation needs two admissible
     cases with the same record and different grounds for restitution. *)
  Theorem same_record_obstruction :
    forall (possible : E.RAct -> Prop -> Prop) a w1 w2,
    possible a w1 -> possible a w2 -> E.owes_restitution a ->
    w1 -> ~ w2 ->
    ~ exists classify : E.RAct -> Prop, forall b wrong,
      possible b wrong -> (classify b <-> under_step_63 b wrong).
  Proof.
    intros possible a w1 w2 P1 P2 D W N [test H].
    pose proof (H a w1 P1) as H1. pose proof (H a w2 P2) as H2.
    rewrite exact_extra_condition in H1, H2. tauto.
  Qed.
End RestitutionAudit.

Print Assumptions FollowUp.separate_errors.
Print Assumptions FollowUp.same_assignment_and_response.
Print Assumptions FollowUp.deadline_matters.
Print Assumptions FollowUp.recurrence_does_not_decide.
Print Assumptions Inquiry.same_choice_and_result.
Print Assumptions Inquiry.no_verdict_from_outcome.
Print Assumptions Inquiry.no_access_in_time.
Print Assumptions Inquiry.missing_condition.
Print Assumptions Inquiry.same_notice_different_access.
Print Assumptions DecisionTime.missed_excludes_fulfilment.
Print Assumptions DecisionTime.due_at_decision.
Print Assumptions DecisionTime.same_gap_different_care.
Print Assumptions DecisionTime.range_test.
Print Assumptions DecisionTime.diligence_without_uniform_choice.
Print Assumptions DecisionTime.uncertain_but_same_preference.
Print Assumptions CoachChoice.respects_pool.
Print Assumptions CoachChoice.fixed_choice.
Print Assumptions CoachChoice.only_candidate.
Print Assumptions CoachChoice.same_information.
Print Assumptions CoachChoice.updated_lower_bound.
Print Assumptions CoachChoice.actual_tie.
Print Assumptions ChoiceOfMethod.comparison_ignores_draw.
Print Assumptions ChoiceOfMethod.method_preserves_eligibility.
Print Assumptions ChoiceOfMethod.no_extra_candidates.
Print Assumptions ChoiceOfMethod.resolved_order.
Print Assumptions ChoiceOfMethod.lot_under_uncertainty.
Print Assumptions ChoiceOfMethod.same_appointment_different_methods.
Print Assumptions AppointmentEffects.stronger_on_birthday.
Print Assumptions AppointmentEffects.same_birthday_different_explanations.
Print Assumptions AppointmentEffects.birthday_alone_insufficient.
Print Assumptions RestitutionAudit.exact_extra_condition.
Print Assumptions RestitutionAudit.agreement_iff.
Print Assumptions RestitutionAudit.same_record_obstruction.
