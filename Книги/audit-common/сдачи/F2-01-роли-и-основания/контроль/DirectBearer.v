(* Audit, step 3. Fix a system at one instant. The core identifies a
   concrete role by its local identifier. Compare that check with the
   earlier test of equality of the full specification below. *)
From Stdlib Require Import List Lia Arith Bool.
From ToS Require Import TheoryOfSystems_Core_ERR Roles.
Import ListNotations.
Open Scope nat_scope.

Section Direct.
  Context {L : Level} {S : StructuredSystem L}.
  Variable rows : list (RoleAssignment L S).

  Definition bears (role : RoleSpec (ElemType L S)) (e : ElemType L S) :=
    exists a, In a rows /\ ra_role L S a = role /\ ra_element L S a = e.

  (* This is an upper bound. Optional vacant roles stay possible. *)
  Definition single_bearer :=
    forall role x y, bears role x -> bears role y -> x = y.

  Theorem single_iff_same_position :
    single_bearer <->
    forall a b, In a rows -> In b rows ->
      ra_role L S a = ra_role L S b -> ra_position L S a = ra_position L S b.
  Proof.
    split.
    - intros U a b A B R.
      assert (E : ra_element L S a = ra_element L S b).
      { apply (U (ra_role L S b)).
        - exists a. auto.
        - exists b. auto. }
      apply (ss_L5_valid L S _ _ (ra_element L S b)).
      + rewrite <- E. apply ra_at_position.
      + apply ra_at_position.
    - intros P r x y [a [A [R <-]]] [b [B [T <-]]].
      pose proof (P a b A B (eq_trans R (eq_sym T))) as E.
      pose proof (ra_at_position L S a) as U.
      rewrite E, (ra_at_position L S b) in U. congruence.
  Qed.

  Theorem filled_has_one : single_bearer ->
    forall r, (exists x, bears r x) -> exists! x, bears r x.
  Proof.
    intros U r [x X]. exists x. split; [exact X|]. intros y Y. exact (U r x y X Y).
  Qed.

  Theorem concrete_single : concrete_assignments L S rows -> single_bearer.
  Proof.
    intros [_ [_ U]]. apply (proj2 single_iff_same_position).
    intros a b A B E. apply (U a b A B). unfold assignment_role_id. now rewrite E.
  Qed.

  Lemma failed_check_rejects :
    sys_uniqueness L (ss_base L S) = UniquePerRole ->
    check_role_positions L S rows = false -> ~ L4_grounded L S rows.
  Proof.
    intros policy F [_ U].
    pose proof (proj2 (check_role_positions_spec L S rows) (U policy)). congruence.
  Qed.
End Direct.

Module Ensemble.
  (* A duo suffices to tell two direct appointments from one ensemble.
     Natural numbers identify players; >5 is the existing test criterion.
     A signal is a request to enter or to wait. *)
  Record Duo : Set := duo {
    leader : nat; follower : nat; apart : leader <> follower;
    signal : bool -> bool; respond : bool -> bool
  }.
  Definition coordinated (d : Duo) :=
    forall request, respond d (signal d request) = request.

  Definition inner (d : Duo) : StructuredSystem L2.
  Proof.
    refine (mkStructuredSystem L2
      (mkSystem L2 nat_gt_5_criterion Unbounded UniquePerRole)
      (fun p => match p with 0 => Some (leader d) | 1 => Some (follower d)
                           | _ => None end) _).
    intros [|[|p]] [|[|q]] e A B; try reflexivity; try discriminate;
      pose proof (apart d); simpl in A, B; congruence.
  Defined.
  Definition give_sign := mkRoleSpec nat 0 (fun _ => True) (Essential 1).
  Definition take_sign := mkRoleSpec nat 1 (fun _ => True) (Essential 1).
  Definition a (d : Duo) :=
    mkRoleAssignment L2 (inner d) 0 give_sign (leader d) eq_refl I.
  Definition b (d : Duo) :=
    mkRoleAssignment L2 (inner d) 1 take_sign (follower d) eq_refl I.
  Definition wrong (d : Duo) :=
    mkRoleAssignment L2 (inner d) 1 give_sign (follower d) eq_refl I.

  Definition players (d : Duo) := leader d > 5 /\ follower d > 5.
  Lemma players_meet_criterion : forall d, players d -> ERR_WellFormed L2 (inner d).
  Proof.
    intros d [A B]. constructor; [apply ss_L5_valid|].
    intros [|[|p]] e E; try discriminate; change (e > 5);
      simpl in E; inversion E; subst; assumption.
  Qed.

  (* Two occupied positions have witnesses. The old coverage condition
     still holds, but the role identifier now has to select one position. *)
  Theorem duplicate_rejected : forall d, players d ->
    sys_uniqueness L2 (ss_base L2 (inner d)) = UniquePerRole /\
    ERR_WellFormed L2 (inner d) /\
    positions_grounded L2 (inner d) [a d; wrong d] /\
    check_role_positions L2 (inner d) [a d; wrong d] = false /\
    ~ L4_grounded L2 (inner d) [a d; wrong d] /\
    ~ single_bearer [a d; wrong d].
  Proof.
    intros d P. split; [reflexivity|]. split; [exact (players_meet_criterion d P)|]. split.
    - intros [|[|p]] e E; try discriminate.
      + exists (a d). split; [left|]; reflexivity.
      + exists (wrong d). split; [right; left|]; reflexivity.
    - split; [reflexivity|]. split; [apply failed_check_rejects; reflexivity|].
      intro U. pose proof (proj1 (single_iff_same_position _) U
        (a d) (wrong d) (or_introl eq_refl) (or_intror (or_introl eq_refl)) eq_refl)
        as E. discriminate.
  Qed.

  (* Change the filter while retaining identifier 0. The new filter
     accepts the follower and rejects the leader. The full specifications
     differ, so a test keyed only by equal records misses the collision. *)
  Definition alias_role d :=
    mkRoleSpec nat 0 (fun n => n = follower d) (Essential 1).
  Definition alias_row d :=
    mkRoleAssignment L2 (inner d) 1 (alias_role d) (follower d) eq_refl eq_refl.
  Theorem different_filters_same_id_rejected : forall d,
    give_sign <> alias_role d /\
    assignment_role_id L2 (inner d) (a d) = assignment_role_id L2 (inner d) (alias_row d) /\
    positions_grounded L2 (inner d) [a d; alias_row d] /\
    single_bearer [a d; alias_row d] /\
    check_role_positions L2 (inner d) [a d; alias_row d] = false /\
    ~ L4_grounded L2 (inner d) [a d; alias_row d].
  Proof.
    intro d. assert (N : give_sign <> alias_role d).
    { intro E. apply (apart d). change (rspec_filter nat (alias_role d) (leader d)).
      rewrite <- E. exact I. }
    split; [exact N|]. split; [reflexivity|]. split.
    - intros [|[|p]] e E; try discriminate.
      + exists (a d). split; [left|]; reflexivity.
      + exists (alias_row d). split; [right; left|]; reflexivity.
    - split.
      + apply (proj2 (single_iff_same_position _)).
        intros x y [<-|[<-|[]]] [<-|[<-|[]]] E; try reflexivity;
          exfalso; apply N; [exact E|symmetry; exact E].
      + split; [reflexivity|apply failed_check_rejects; reflexivity].
  Qed.

  Definition organized (d : Duo) :=
    concrete_assignments L2 (inner d) [a d; b d].
  Theorem separate_roles : forall d, players d -> organized d.
  Proof.
    intros d P. split; [exact (players_meet_criterion d P)|]. split.
    - intros [|[|p]] e E; try discriminate.
      + exists (a d). split; [left|]; reflexivity.
      + exists (b d). split; [right; left|]; reflexivity.
    - apply (proj1 (check_role_positions_spec _ _ _)). reflexivity.
  Qed.

  Theorem repeated_row_one_bearer : forall d, players d ->
    let rows := [a d; a d; b d] in
    check_role_positions L2 (inner d) rows = true /\
    concrete_assignments L2 (inner d) rows /\
    L4_grounded L2 (inner d) rows /\
    (exists! t, bears rows give_sign t) /\ bears rows give_sign (leader d).
  Proof.
    intros d P rows.
    assert (C : concrete_assignments L2 (inner d) rows).
    { split; [exact (players_meet_criterion d P)|]. split.
      - intros pos e E. destruct (separate_roles d P) as [_ [G _]].
        destruct (G pos e E) as [x [X Y]]. exists x. split; [right; exact X|exact Y].
      - apply (proj1 (check_role_positions_spec _ _ _)). reflexivity. }
    assert (B : bears rows give_sign (leader d)).
    { exists (a d). split; [left; reflexivity|split; reflexivity]. }
    split; [reflexivity|]. split; [exact C|].
    split; [exact (concrete_assignments_grounded _ _ _ C)|]. split; [|exact B].
    apply (filled_has_one _ (concrete_single _ C)). exists (leader d). exact B.
  Qed.

  (* The parent selects a complete, decodable duo value. Its criterion
     checks the lower organization. Its role also tests the joint action. *)
  Definition acceptable := mkCriterion L3 Duo organized L2 L2_lt_L3.
  Definition play_together := mkRoleSpec Duo 0 coordinated (Essential 1).
  Definition outer (d : Duo) : StructuredSystem L3.
  Proof.
    refine (mkStructuredSystem L3 (mkSystem L3 acceptable Unbounded UniquePerRole)
      (fun p => match p with 0 => Some d | _ => None end) _).
    intros [|p] [|q] e A B; try discriminate; reflexivity.
  Defined.
  Definition appointment d (H : coordinated d) :=
    mkRoleAssignment L3 (outer d) 0 play_together d eq_refl H.

  Theorem one_above_two_below : forall d (H : coordinated d), players d ->
    let rows := [appointment d H] in
    check_role_positions L2 (inner d) [a d; b d] = true /\
    L4_grounded L2 (inner d) [a d; b d] /\
    check_role_positions L3 (outer d) rows = true /\
    concrete_assignments L3 (outer d) rows /\ L4_grounded L3 (outer d) rows /\
    single_bearer rows /\ (exists! t, bears rows play_together t) /\
    bears rows play_together d /\ organized d /\
    bears [a d; b d] give_sign (leader d) /\
    bears [a d; b d] take_sign (follower d) /\ leader d <> follower d.
  Proof.
    intros d H P rows. pose proof (separate_roles d P) as D.
    assert (C : concrete_assignments L3 (outer d) rows).
    { split.
      - constructor; [apply ss_L5_valid|].
        intros [|p] e E; try discriminate. simpl in E. injection E as E. subst e. exact D.
      - split.
        + intros [|p] e E; try discriminate.
          exists (appointment d H). split; [left|]; reflexivity.
        + apply (proj1 (check_role_positions_spec _ _ _)). reflexivity. }
    pose proof (concrete_single rows C) as U.
    assert (B : bears rows play_together d).
    { exists (appointment d H). split; [left; reflexivity|split; reflexivity]. }
    split; [reflexivity|]. split; [exact (concrete_assignments_grounded _ _ _ D)|].
    split; [reflexivity|]. split; [exact C|].
    split; [exact (concrete_assignments_grounded _ _ _ C)|].
    split; [exact U|]. split; [apply (filled_has_one _ U); exists d; exact B|].
    split; [exact B|]. split; [exact D|]. split.
    - exists (a d). split; [left; reflexivity|split; reflexivity].
    - split; [|apply apart]. exists (b d).
      split; [right; left; reflexivity|split; reflexivity].
  Qed.

  Definition good := duo 6 7 (ltac:(discriminate)) (fun b => b) (fun b => b).
  Definition missed := duo 6 7 (ltac:(discriminate)) (fun b => b) (fun _ => false).
  Example same_people_different_result :
    players good /\ coordinated good /\ organized missed /\
    ~ rspec_filter _ play_together missed.
  Proof.
    split; [unfold players; simpl; lia|]. split; [intro; reflexivity|].
    split; [apply separate_roles; unfold players; simpl; lia|].
    intro H. specialize (H true). discriminate.
  Qed.
End Ensemble.

Print Assumptions single_iff_same_position.
Print Assumptions filled_has_one.
Print Assumptions concrete_single.
Print Assumptions failed_check_rejects.
Print Assumptions Ensemble.players_meet_criterion.
Print Assumptions Ensemble.duplicate_rejected.
Print Assumptions Ensemble.different_filters_same_id_rejected.
Print Assumptions Ensemble.separate_roles.
Print Assumptions Ensemble.repeated_row_one_bearer.
Print Assumptions Ensemble.one_above_two_below.
Print Assumptions Ensemble.same_people_different_result.
