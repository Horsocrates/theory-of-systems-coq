(* Step 4. Both roles are mandatory and cannot be held by the same
   person. First compare whole lineups, without assuming additive scores.
   Constant weights are a separate, explicitly conditional example. *)
From Stdlib Require Import Arith List Lia ZArith.
From ToS Require Import TheoryOfSystems_Core_ERR Roles.
From ToS.ethics Require EthicsStatus.
Import ConcreteRoles ListNotations.
Open Scope nat_scope.

Module Team.
  Inductive Person := A | B | C.
  Inductive Job := Coach | Keeper.
  Definition team := mkSystem L2
    (mkCriterion L2 Person (fun _ => True) L1 L1_lt_L2) (Finite 3) UniquePerRole.
  Definition duties (j : Job) : RoleSpec Person :=
    match j with
    | Coach => mkRoleSpec Person 1 (fun x => x <> C) (Essential 1)
    | Keeper => mkRoleSpec Person 2 (fun x => x <> B) (Essential 1)
    end.
  Definition plan : Plan team.
  Proof.
    refine (make_plan team Job duties _ _).
    - intros [] [] H; try reflexivity; discriminate.
    - intros []; left; reflexivity.
  Defined.
  Definition apart (_ : Person) (jobs : Job -> Prop) := jobs Coach -> ~ jobs Keeper.
  Definition feasible (c k : Person) :=
    exists s, operational plan s apart /\
              occupant plan s Coach = Some c /\ occupant plan s Keeper = Some k.

  Lemma feasibility : forall c k, feasible c k <-> c <> C /\ k <> B /\ c <> k.
  Proof.
    intros c k. split.
    - intros [s [[_ separate] [X Y]]].
      split; [exact (proj2 (qualified plan s Coach c X))|].
      split; [exact (proj2 (qualified plan s Keeper k Y))|].
      intro E. subst k. exact (separate c (ex_intro _ Coach X) X Y).
    - intros [X [Y N]].
      pose (first := fill plan (empty plan) Coach c eq_refl (conj I X)).
      exists (fill plan first Keeper k eq_refl (conj I Y)).
      split; [split|split; reflexivity].
      + intros [] _; reflexivity.
      + intros x _ H K. change (Some c = Some x) in H.
        change (Some k = Some x) in K. congruence.
  Qed.

  Theorem three_lineups : forall c k, feasible c k <->
    (c = A /\ k = C) \/ (c = B /\ k = A) \/ (c = B /\ k = C).
  Proof. intros [] []; rewrite feasibility; intuition congruence. Qed.

  (* Coach is one essential role of the team. The choice of its bearer
     is a separate question, asked only of operational rosters. *)
  Theorem coach_required : forall s, operational plan s apart ->
    (exists! c, occupant plan s Coach = Some c) /\
    ~ operational plan (release plan s Coach) apart.
  Proof.
    intros s [ready _]. split.
    - exact (essential_has_one plan s Coach ready eq_refl).
    - intros [vacant _]. specialize (vacant Coach eq_refl).
      unfold count in vacant. rewrite release_at in vacant. discriminate.
  Qed.

  (* The release is internal to the construction of the next roster.
     Only the two endpoints represent the team. The condition below
     depends on this example's explicit ban on combining the jobs. *)
  Definition appoint_coach s c (ok : eligible plan Coach c) :=
    fill plan (release plan s Coach) Coach c (release_at plan s Coach) ok.

  Theorem coach_with_same_keeper : forall s c (ok : eligible plan Coach c),
    operational plan s apart ->
    let next := appoint_coach s c ok in
    occupant plan next Coach = Some c /\
    occupant plan next Keeper = occupant plan s Keeper /\
    (operational plan next apart <-> occupant plan s Keeper <> Some c).
  Proof.
    intros s c ok [ready _] next.
    assert (Hc : occupant plan next Coach = Some c) by
      (unfold next, appoint_coach; apply fill_at).
    assert (Hk : occupant plan next Keeper = occupant plan s Keeper).
    { unfold next, appoint_coach. rewrite fill_other by discriminate.
      apply release_other. discriminate. }
    split; [exact Hc|]. split; [exact Hk|]. split.
    - intros [_ separate] K.
      apply (separate c (ex_intro _ Coach Hc) Hc). now rewrite Hk.
    - intro N. split.
      + intros [] required; unfold count.
        * rewrite Hc. reflexivity.
        * rewrite Hk. exact (ready Keeper required).
      + intros x _ X Y. rewrite Hc in X. rewrite Hk in Y. congruence.
  Qed.

  (* Common outcome scale, possibly including interactions. Only the
     results of feasible lineups participate in the comparison. *)
  Definition outcome := Person -> Person -> nat.
  Definition best (f : outcome) (c k : Person) :=
    feasible c k /\ forall x y, feasible x y -> f x y <= f c k.
  Definition results (f : outcome) := [f A C; f B A; f B C].

  Lemma results_spec : forall f v, In v (results f) <->
    exists c k, feasible c k /\ f c k = v.
  Proof.
    intros f v. unfold results. simpl. split.
    - intros [E|[E|[E|[]]]].
      + exists A, C. rewrite three_lineups. auto.
      + exists B, A. rewrite three_lineups. auto.
      + exists B, C. rewrite three_lineups. auto.
    - intros [c [k [H E]]]. rewrite three_lineups in H.
      destruct H as [[-> ->]|[[-> ->]|[-> ->]]]; auto.
  Qed.

  Theorem best_iff : forall f c k, best f c k <->
    feasible c k /\ f c k = EthicsStatus.maxfit (results f).
  Proof.
    intros f c k. split.
    - intros [H M]. split; [exact H|]. apply Nat.le_antisymm.
      + apply EthicsStatus.maxfit_upper. apply results_spec. now exists c, k.
      + pose proof (EthicsStatus.maxfit_attained (results f) (ltac:(discriminate))) as R.
        apply results_spec in R. destruct R as [x [y [F E]]]. rewrite <- E. now apply M.
    - intros [H E]. split; [exact H|]. intros x y F. rewrite E.
      apply EthicsStatus.maxfit_upper. apply results_spec. now exists x, y.
  Qed.

  Theorem optimal_lineup_exists : forall f, exists c k, best f c k.
  Proof.
    intro f. pose proof (EthicsStatus.maxfit_attained (results f) (ltac:(discriminate))) as R.
    apply results_spec in R. destruct R as [c [k H]]. exists c, k. now apply best_iff.
  Qed.

  (* For the fixed baseline B,C, a comparison of two one-person
     substitutions works even if the outcome need not be a weighted sum. *)
  Theorem compare_teams : forall f,
    (best f A C <-> f B A <= f A C /\ f B C <= f A C) /\
    (best f B A <-> f A C <= f B A /\ f B C <= f B A) /\
    (best f B C <-> f A C <= f B C /\ f B A <= f B C).
  Proof.
    intro f. rewrite !best_iff, !three_lineups. unfold results, EthicsStatus.maxfit.
    cbn [fold_right]. rewrite Nat.max_0_r. intuition (try congruence; lia).
  Qed.

  (* Optional quantitative model: wc,wk are impacts per unit of
     improvement, dc,dk are independently supplied improvements over
     B as coach and C as keeper. No numerical gaps follow from rankings. *)
  Definition weighted (base wc wk dc dk : nat) : outcome := fun c k =>
    base + (match c with A => wc * dc | _ => 0 end) +
           (match k with A => wk * dk | _ => 0 end).

  Theorem weighted_choice : forall base wc wk dc dk,
    let f := weighted base wc wk dc dk in
    (best f A C <-> wk * dk <= wc * dc) /\
    (best f B A <-> wc * dc <= wk * dk) /\
    (best f B C <-> wc * dc = 0 /\ wk * dk = 0).
  Proof.
    intros base wc wk dc dk f. destruct (compare_teams f) as [X [Y Z]].
    rewrite X, Y, Z. unfold f, weighted. lia.
  Qed.

  (* The coach has the larger weight in all three trials. Only wc varies. *)
  Example weight_alone_does_not_determine_selection : forall base,
    (best (weighted base 5 2 1 2) A C /\ ~ best (weighted base 5 2 1 2) B A) /\
    (best (weighted base 4 2 1 2) A C /\ best (weighted base 4 2 1 2) B A) /\
    (~ best (weighted base 3 2 1 2) A C /\ best (weighted base 3 2 1 2) B A).
  Proof.
    intro b. destruct (weighted_choice b 5 2 1 2) as [X [Y _]].
    destruct (weighted_choice b 4 2 1 2) as [P [Q _]].
    destruct (weighted_choice b 3 2 1 2) as [U [V _]].
    rewrite X,Y,P,Q,U,V. lia.
  Qed.
End Team.

Module RoleContribution.
  Import Team.
  (* Both scores refer to occupied roles under the same conditions.
     The goal is to maximize the score. Do not truncate a loss to zero. *)
  Definition change (score reference : nat) : Z :=
    (Z.of_nat score - Z.of_nat reference)%Z.

  Theorem comparison_changes_sign : forall low current high,
    low < current -> current < high ->
    (0 < change current low /\ change current high < 0)%Z.
  Proof. unfold change. intros. lia. Qed.

  (* In Team.weighted, B coaching with C in goal is the starting lineup.
     Vary coaching performance relative to B, keeping C in goal. The
     levels are supplied in one quality scale, not inferred from ranks. *)
  Definition score_at base wc wk dk level :=
    weighted base wc wk level dk A C.

  Theorem signed_change : forall base wc wk dk actual reference,
    change (score_at base wc wk dk actual) (score_at base wc wk dk reference) =
    (Z.of_nat wc * change actual reference)%Z.
  Proof.
    intros. unfold change, score_at, weighted.
    rewrite !Nat.add_0_r, !Nat2Z.inj_add, !Nat2Z.inj_mul. ring.
  Qed.

  Theorem known_quality_gap : forall base wk dk gap w w',
    0 < gap ->
    score_at base w wk dk gap = score_at base w' wk dk gap -> w = w'.
  Proof.
    intros. unfold score_at, weighted in *. nia.
  Qed.

  (* Even observing every lineup cannot distinguish these two
     factorizations without an independent measure of the quality gap. *)
  Example same_scores_different_weights : forall base wk dk,
    weighted base 4 wk 1 dk = weighted base 2 wk 2 dk.
  Proof. reflexivity. Qed.

  (* Three levels of execution of the same coaching function, with
     identical weight. The middle score satisfies the target of 7
     while still falling short of the best of the three. *)
  Example meets_target_but_can_improve : forall wk dk,
    let score := score_at 4 2 wk dk in
    score 1 = 6 /\ score 2 = 8 /\ score 3 = 10 /\
    7 <= score 2 /\
    change (score 2) (score 1) = 2%Z /\
    change (score 2) (score 3) = (-2)%Z.
  Proof. intros. cbn. repeat split; lia. Qed.
End RoleContribution.

Module TeamStrategy.
  (* One recurring task per match: play out of a press. One route is
     open and known to the coach. We test only the choice of route.
     Execution is the players' joint response to the selected plan;
     it can differ between routes. It is not a second, additive score. *)
  Inductive Route := Centre | Wing.
  Record Situation := situation {
    open_route : Route;
    executed : Route -> bool
  }.
  Definition meets (plan : Route) (s : Situation) := plan = open_route s.
  Definition succeeds (plan : Route) (s : Situation) :=
    match plan, open_route s with
    | Centre, Centre | Wing, Wing => executed s plan
    | _, _ => false
    end.

  Theorem success_iff : forall plan s,
    succeeds plan s = true <-> meets plan s /\ executed s plan = true.
  Proof. intros [] [[] run]; unfold meets; cbn; intuition congruence. Qed.

  (* With independent evidence that the plan was carried out, the
     observed outcome tests the coach's requirement in this drill. *)
  Theorem when_execution_known : forall plan s, executed s plan = true ->
    (meets plan s <-> succeeds plan s = true).
  Proof. intros plan s E. rewrite success_iff. tauto. Qed.

  Definition results plan games := map (succeeds plan) games.
  Definition suitable plan games := Forall (meets plan) games.

  (* In the first series, the centre is blocked but the players can
     execute either sequence of passes. In the second it is open but
     the sequence breaks down. In both the initial plan is Centre. *)
  Definition blocked := situation Wing (fun _ => true).
  Definition breakdown := situation Centre (fun _ => false).

  Theorem identical_run_different_causes : forall n,
    let a := repeat blocked (S n) in
    let b := repeat breakdown (S n) in
    results Centre a = results Centre b /\
    ~ suitable Centre a /\ suitable Centre b /\
    results Wing a = repeat true (S n) /\
    results Wing b = results Centre b.
  Proof.
    intro n. unfold results, suitable. cbn zeta. rewrite !map_repeat.
    split; [reflexivity|]. split.
    - intro H. inversion H as [|? ? F _]. discriminate F.
    - split; [|split; reflexivity].
      apply Forall_forall. intros s H. apply repeat_spec in H. subst s. reflexivity.
  Qed.

  Theorem results_alone_insufficient :
    ~ exists assess : list bool -> Prop, forall games,
      assess (results Centre games) <-> suitable Centre games.
  Proof.
    intros [assess H].
    destruct (identical_run_different_causes 0) as [E [N [Y _]]].
    apply N. apply (proj1 (H _)). rewrite E. apply (proj2 (H _)). exact Y.
  Qed.

  (* Hold the plan fixed. Distinguish a one-off correction from a
     lasting change in execution. Whether training or selection can
     produce this change is outside the model. *)
  Definition coordinated := situation Centre (fun _ => true).
  Example one_repair : forall n,
    results Centre (coordinated :: repeat breakdown n) =
    true :: repeat false n.
  Proof. intro n. unfold results. cbn [map]. rewrite map_repeat. reflexivity. Qed.

  Theorem sustained_repair : forall n,
    results Centre (repeat coordinated n) = repeat true n /\
    results Centre (repeat coordinated n) = results Wing (repeat blocked n).
  Proof. intro n. unfold results. rewrite !map_repeat. split; reflexivity. Qed.
End TeamStrategy.

Module KeeperTactics.
  (* Replay the same numbered situations with the same players. The coach
     chooses a route and arranges cover BEFORE observing pass accuracy.
     Direct play always succeeds. Coverage in a tactic gives the
     defender an opportunity; the response determines its outcome. *)
  Inductive Route := Direct | ViaKeeper (cover : bool).
  Definition Tactic := nat -> Route.
  Definition Accuracy := nat -> bool.
  Definition perfect : Accuracy := fun _ => true.

  (* The response says what the defender would do if called upon.
     It is observable only on inaccurate passes with cover available. *)
  Definition Response := nat -> bool.
  Definition reliable : Response := fun _ => true.
  Inductive Result := Bypassed | Accurate | Recovered | FailedCover | Lost.
  Definition play (t : Tactic) (a : Accuracy) (d : Response) (i : nat) :=
    match t i with
    | Direct => Bypassed
    | ViaKeeper cover =>
        if a i then Accurate else
        if cover then (if d i then Recovered else FailedCover) else Lost
    end.
  Definition events (test : Result -> bool) t a d ids :=
    length (filter test (map (play t a d) ids)).
  Definition touches := events (fun r => match r with Bypassed => false | _ => true end).
  Definition misses := events (fun r => match r with Accurate | Bypassed => false | _ => true end).
  Definition chances := events (fun r => match r with Recovered | FailedCover => true | _ => false end).
  Definition recoveries := events (fun r => match r with Recovered => true | _ => false end).
  Definition kept := events (fun r => match r with Lost | FailedCover => false | _ => true end).

  (* The quality comparison changes neither who is playing nor the
     routes. A recovery still costs an intervention by a teammate. *)
  Theorem fixed_routes : forall t a d ids,
    touches t a d ids = touches t perfect d ids /\
    kept t perfect d ids = length ids /\ recoveries t perfect d ids = 0 /\
    chances t perfect d ids = 0.
  Proof.
    intros t a d ids. unfold touches, kept, recoveries, chances, events.
    induction ids as [|i ids IH]; [auto|].
    cbn [map]. unfold play, perfect in *. destruct (t i) as [|[]], (a i), (d i);
      cbn [filter length]; lia.
  Qed.

  Definition gain t a d ids := kept t perfect d ids - kept t a d ids.
  Theorem error_accounting : forall t a d ids,
    misses t a d ids = gain t a d ids + recoveries t a d ids.
  Proof.
    intros t a d ids. unfold gain. rewrite (proj1 (proj2 (fixed_routes t a d ids))).
    assert (E : kept t a d ids <= length ids /\
      misses t a d ids + kept t a d ids = length ids + recoveries t a d ids).
    { unfold misses, kept, recoveries, events.
      induction ids as [|i ids IH]; [auto|].
      cbn [map]. destruct (play t a d i); cbn [filter length]; lia. }
    lia.
  Qed.

  (* The keeper is involved in the first four or eight trials. In the
     third plan a defender can recover a bad pass in trials 1 to 6. *)
  Inductive Plan := Four | Eight | EightWithCover.
  Definition route (p : Plan) : Tactic := fun i =>
    match p with
    | Four => if i <=? 4 then ViaKeeper false else Direct
    | Eight => if i <=? 8 then ViaKeeper false else Direct
    | EightWithCover => if i <=? 8 then ViaKeeper (i <=? 6) else Direct
    end.
  Definition drill := seq 1 10.
  Definition alternating : Accuracy := Nat.odd.
  Definition report p :=
    let t := route p in
    (touches t alternating reliable drill, misses t alternating reliable drill,
     recoveries t alternating reliable drill, kept t alternating reliable drill,
     kept t perfect reliable drill, gain t alternating reliable drill).

  Example same_roster_three_plans :
    Team.feasible Team.B Team.C /\
    report Four = (4, 2, 0, 8, 10, 2) /\
    report Eight = (8, 4, 0, 6, 10, 4) /\
    report EightWithCover = (8, 4, 3, 9, 10, 1).
  Proof.
    split; [apply Team.feasibility; intuition discriminate|].
    vm_compute. repeat split.
  Qed.

  (* Even participation and accuracy together do not fix the gain
     in retained possessions for this same improvement in passing. *)
  Theorem no_gain_from_counts_alone :
    ~ exists f : nat -> nat -> nat, forall p,
      let t := route p in gain t alternating reliable drill =
        f (touches t alternating reliable drill) (misses t alternating reliable drill).
  Proof.
    intros [f H]. pose proof (H Eight) as A. pose proof (H EightWithCover) as B.
    change (4 = f 8 4) in A. change (1 = f 8 4) in B. congruence.
  Qed.

  (* Keep the coach's plan, the keeper's passes and the trials fixed.
     The number of calls for help is independent of success in helping. *)
  Theorem same_opportunities : forall t a d e ids,
    misses t a d ids = misses t a e ids /\
    chances t a d ids = chances t a e ids.
  Proof.
    intros t a d e ids. unfold misses, chances, events.
    induction ids as [|i ids IH]; [auto|].
    cbn [map]. unfold play in *.
    destruct (t i) as [|[]], (a i), (d i), (e i); cbn [filter length]; lia.
  Qed.

  Theorem cover_reduces_gain : forall t a d e ids,
    recoveries t a d ids < recoveries t a e ids <->
    gain t a e ids < gain t a d ids.
  Proof.
    intros t a d e ids. pose proof (same_opportunities t a d e ids) as [H _].
    rewrite !error_accounting in H. lia.
  Qed.

  Definition fixed := route EightWithCover.
  Definition through (last : nat) : Response := fun i => i <=? last.
  Definition cover_report d :=
    (chances fixed alternating d drill, recoveries fixed alternating d drill,
     kept fixed alternating d drill, kept fixed perfect d drill,
     gain fixed alternating d drill).

  Example changing_only_cover_execution :
    cover_report (through 0) = (3, 0, 6, 10, 4) /\
    cover_report (through 2) = (3, 1, 7, 10, 3) /\
    cover_report (through 4) = (3, 2, 8, 10, 2) /\
    cover_report reliable    = (3, 3, 9, 10, 1).
  Proof. vm_compute. repeat split. Qed.

  (* Even the entire trace with perfect passing cannot test how a
     defender would have coped with a misplaced pass. *)
  Theorem no_call_same_trace : forall t d e ids,
    map (play t perfect d) ids = map (play t perfect e) ids.
  Proof.
    intros. apply map_ext. intro i. unfold play, perfect. now destruct (t i).
  Qed.

  (* Improving both from the same baseline saves four possessions.
     Counting the two separate improvements (four and three) overlaps. *)
  Theorem no_independent_scores :
    ~ exists (keeper : Accuracy -> Z) (defender : Response -> Z),
        forall a d, Z.of_nat (kept fixed a d drill) = (keeper a + defender d)%Z.
  Proof.
    intros [k [f H]].
    pose proof (H alternating (through 0)) as A.
    pose proof (H alternating reliable) as B.
    pose proof (H perfect (through 0)) as C.
    pose proof (H perfect reliable) as D.
    change (6 = k alternating + f (through 0))%Z in A.
    change (9 = k alternating + f reliable)%Z in B.
    change (10 = k perfect + f (through 0))%Z in C.
    change (10 = k perfect + f reliable)%Z in D.
    lia.
  Qed.
End KeeperTactics.

Module RoleInteraction.
  (* Both roles are occupied in all four cases. false and true select
     the reference and improved execution of each role, respectively.
     The outcome, time horizon and conditions are fixed within a table. *)
  Definition Score := bool -> bool -> nat.
  Definition improvement (f : Score) (partner : bool) :=
    RoleContribution.change (f true partner) (f false partner).
  Definition interaction (f : Score) :=
    (improvement f true - improvement f false)%Z.
  Definition together (f g : Score) : Score := fun k p => f k p + g k p.

  (* Swapping the two comparisons preserves the difference of gains.
     This identity makes no claim about the direction of causation. *)
  Theorem swap_comparisons : forall f,
    interaction f = interaction (fun p k => f k p).
  Proof. intros. unfold interaction, improvement, RoleContribution.change. lia. Qed.

  Theorem combine_scores : forall f g,
    interaction (together f g) = (interaction f + interaction g)%Z.
  Proof. intros. unfold interaction, improvement, RoleContribution.change, together. lia. Qed.

  (* Connect the signed comparison to the existing ten-trial drill. *)
  Definition with_cover (precise successful : bool) :=
    KeeperTactics.kept KeeperTactics.fixed
      (if precise then KeeperTactics.perfect else KeeperTactics.alternating)
      (if successful then KeeperTactics.reliable else KeeperTactics.through 0)
      KeeperTactics.drill.
  Example cover_comparison :
    improvement with_cover false = 4%Z /\ improvement with_cover true = 1%Z /\
    interaction with_cover = (-3)%Z.
  Proof. vm_compute. repeat split. Qed.

  (* One keeper and one forward. Score one if the forward controls the
     ball by the deadline. In space either improvement suffices; under
     pressure both are required. These are conditions of the examples. *)
  Definition point (success : bool) := if success then 1 else 0.
  Definition in_space : Score := fun k p => point (orb k p).
  Definition pressed : Score := fun k p => point (andb k p).

  Example compensation_and_reinforcement :
    improvement in_space false = 1%Z /\ improvement in_space true = 0%Z /\
    improvement pressed false = 0%Z /\ improvement pressed true = 1%Z /\
    interaction in_space = (-1)%Z /\ interaction pressed = 1%Z.
  Proof. repeat split. Qed.

  (* Summing mixed episodes loses information, even if we know the
     resulting score for all four combinations of execution levels. *)
  Definition pass_only : Score := fun k _ => point k.
  Definition reception_only : Score := fun _ p => point p.
  Theorem identical_totals :
    (forall k p, together in_space pressed k p = together pass_only reception_only k p) /\
    interaction pass_only = 0%Z /\ interaction reception_only = 0%Z /\
    interaction (together in_space pressed) = 0%Z /\
    improvement (together in_space pressed) false = 1%Z /\
    improvement (together in_space pressed) true = 1%Z.
  Proof. split; [intros [] []; reflexivity|repeat split]. Qed.

  (* For any number of each kind of trial, counting each success once. *)
  Definition series (open_count pressed_count : nat) : Score :=
    fun k p => open_count * in_space k p + pressed_count * pressed k p.
  Theorem series_interaction : forall n m,
    interaction (series n m) = (Z.of_nat m - Z.of_nat n)%Z.
  Proof.
    intros. unfold interaction, improvement, RoleContribution.change, series.
    cbn [in_space pressed point orb andb]. lia.
  Qed.

  (* All four runs replay the same situations. The two gains measure
     sensitivity to the pass, separately for each level of reception. *)
  Theorem series_gains : forall n m,
    improvement (series n m) false = Z.of_nat n /\
    improvement (series n m) true = Z.of_nat m.
  Proof.
    intros. unfold improvement, RoleContribution.change, series.
    cbn [in_space pressed point orb andb]. lia.
  Qed.

  (* An optional scoring rule. Each success earns u or v points in
     the same unit; the counts n and m are still counts of trials. *)
  Definition points (n m u v : nat) : Score := fun k p =>
    n * (u * in_space k p) + m * (v * pressed k p).
  Theorem points_by_context : forall n m u v,
    improvement (points n m u v) false = Z.of_nat (n*u) /\
    improvement (points n m u v) true = Z.of_nat (m*v) /\
    interaction (points n m u v) = (Z.of_nat (m*v) - Z.of_nat (n*u))%Z.
  Proof.
    intros. assert (E : forall k p, points n m u v k p = series (n*u) (m*v) k p).
    { intros. unfold points, series. now rewrite !Nat.mul_assoc. }
    pose proof (series_gains (n*u) (m*v)) as G.
    pose proof (series_interaction (n*u) (m*v)) as D.
    unfold interaction, improvement in *. rewrite !E. tauto.
  Qed.

  (* A threshold evaluates the complete run once. Applying the threshold
     separately to the plays and adding the results changes the question. *)
  Definition reaches (q : nat) (f : Score) : Score :=
    fun k p => point (q <=? f k p).
  Theorem target_rule : forall q n m k p,
    reaches q (series n m) k p =
    if q =? 0 then 1
    else if q <=? n then in_space k p
    else if q <=? (n+m) then pressed k p
    else 0.
  Proof.
    intros q n m [] []; unfold reaches, series, in_space, pressed, point;
      cbn [orb andb]; rewrite ?Nat.mul_0_r, ?Nat.mul_1_r, ?Nat.add_0_r;
      repeat match goal with
      | |- context [if ?x =? ?y then _ else _] => destruct (Nat.eqb_spec x y)
      | |- context [if ?x <=? ?y then _ else _] => destruct (Nat.leb_spec0 x y)
      end; lia.
  Qed.

  Example same_ten_plays :
    interaction (series 8 2) = (-6)%Z /\
    interaction (points 8 2 1 4) = 0%Z /\
    interaction (points 8 2 1 5) = 2%Z /\
    interaction (reaches 8 (series 8 2)) = (-1)%Z /\
    interaction (reaches 9 (series 8 2)) = 1%Z.
  Proof. vm_compute. repeat split. Qed.
End RoleInteraction.

Module TeamObjective.
  Import Team.
  Module E := EthicsStatus.

  (* A single threshold on a single result can turn a strict ranking
     into a tie, but an original maximizer is still a maximizer. *)
  Definition credit (q : nat) (f : outcome) : outcome :=
    fun c k => RoleInteraction.point (E.passes q (f c k)).

  Theorem best_after_cutoff : forall f q c k,
    best f c k -> best (credit q f) c k.
  Proof.
    intros f q c k [F H]. split; [exact F|].
    intros x y P. specialize (H x y P).
    unfold credit, E.passes, RoleInteraction.point.
    destruct (Nat.leb_spec0 q (f x y)), (Nat.leb_spec0 q (f c k)); lia.
  Qed.

  (* A second test on the whole lineup. Eligibility and compatibility
     have already been checked by feasible. The quota is a hard minimum. *)
  Definition meets_goal (f : outcome) (quota : nat) c k :=
    feasible c k /\ E.correct quota (f c k).

  Theorem empty_pool_iff : forall f quota,
    E.pool quota (results f) = [] <->
    ~ exists c k, meets_goal f quota c k.
  Proof.
    intros f q. rewrite E.pool_nil_iff. split.
    - intros H [c [k [F G]]]. apply (H (f c k)); [|exact G].
      apply results_spec. now exists c, k.
    - intros H v V G. apply results_spec in V.
      destruct V as [c [k [F <-]]]. apply H. exists c, k. now split.
  Qed.

  Theorem best_meets_attainable_goal : forall f quota c k, best f c k ->
    (meets_goal f quota c k <-> exists x y, meets_goal f quota x y).
  Proof.
    intros f q c k [F M]. split.
    - intro H. now exists c, k.
    - intros [x [y [P G]]]. split; [exact F|].
      exact (Nat.le_trans q (f x y) (f c k) G (M x y P)).
  Qed.

  (* Independent example with the same Team.plan and three lineups.
     The two scores out of ten are inputs for each fixed pair. *)
  Definition trials (c k : Person) : list nat :=
    match c, k with
    | A, C => [8; 8]
    | B, A => [7; 9]
    | B, C => [7; 7]
    | _, _ => []
    end.
  Definition passed (q : nat) : outcome :=
    fun c k => length (E.pool q (trials c k)).

  Example two_series :
    results (fun c k => fold_right Nat.add 0 (trials c k)) = [16; 16; 14] /\
    results (passed 8) = [2; 1; 0] /\ results (passed 9) = [0; 1; 0].
  Proof. repeat split. Qed.

  Theorem change_of_best_lineup : forall c k,
    (best (passed 8) c k <-> c = A /\ k = C) /\
    (best (passed 9) c k <-> c = B /\ k = A).
  Proof.
    intros [] []; rewrite !best_iff, !three_lineups;
      vm_compute; intuition congruence.
  Qed.

  Example unique_best_below_goal :
    best (passed 9) B A /\ meets_goal (passed 9) 1 B A /\
    ~ exists c k, meets_goal (passed 9) 2 c k.
  Proof.
    split.
    - apply (proj2 (change_of_best_lineup B A)). now split.
    - split.
      + split; [apply feasibility; intuition discriminate|].
        exact (Nat.le_refl 1).
      + apply (proj1 (empty_pool_iff (passed 9) 2)). reflexivity.
  Qed.
End TeamObjective.

Print Assumptions Team.feasibility.
Print Assumptions Team.three_lineups.
Print Assumptions Team.coach_required.
Print Assumptions Team.coach_with_same_keeper.
Print Assumptions Team.results_spec.
Print Assumptions Team.best_iff.
Print Assumptions Team.optimal_lineup_exists.
Print Assumptions Team.compare_teams.
Print Assumptions Team.weighted_choice.
Print Assumptions Team.weight_alone_does_not_determine_selection.
Print Assumptions RoleContribution.comparison_changes_sign.
Print Assumptions RoleContribution.signed_change.
Print Assumptions RoleContribution.known_quality_gap.
Print Assumptions RoleContribution.same_scores_different_weights.
Print Assumptions RoleContribution.meets_target_but_can_improve.
Print Assumptions TeamStrategy.success_iff.
Print Assumptions TeamStrategy.when_execution_known.
Print Assumptions TeamStrategy.identical_run_different_causes.
Print Assumptions TeamStrategy.results_alone_insufficient.
Print Assumptions TeamStrategy.one_repair.
Print Assumptions TeamStrategy.sustained_repair.
Print Assumptions KeeperTactics.fixed_routes.
Print Assumptions KeeperTactics.error_accounting.
Print Assumptions KeeperTactics.same_roster_three_plans.
Print Assumptions KeeperTactics.no_gain_from_counts_alone.
Print Assumptions KeeperTactics.same_opportunities.
Print Assumptions KeeperTactics.cover_reduces_gain.
Print Assumptions KeeperTactics.changing_only_cover_execution.
Print Assumptions KeeperTactics.no_call_same_trace.
Print Assumptions KeeperTactics.no_independent_scores.
Print Assumptions RoleInteraction.swap_comparisons.
Print Assumptions RoleInteraction.combine_scores.
Print Assumptions RoleInteraction.cover_comparison.
Print Assumptions RoleInteraction.compensation_and_reinforcement.
Print Assumptions RoleInteraction.identical_totals.
Print Assumptions RoleInteraction.series_interaction.
Print Assumptions RoleInteraction.series_gains.
Print Assumptions RoleInteraction.points_by_context.
Print Assumptions RoleInteraction.target_rule.
Print Assumptions RoleInteraction.same_ten_plays.
Print Assumptions TeamObjective.best_after_cutoff.
Print Assumptions TeamObjective.empty_pool_iff.
Print Assumptions TeamObjective.best_meets_attainable_goal.
Print Assumptions TeamObjective.two_series.
Print Assumptions TeamObjective.change_of_best_lineup.
Print Assumptions TeamObjective.unique_best_below_goal.
