(* Step 4. The bearer occupies a concrete role throughout its execution.
   At a given step, the phase concerns this bearer in this role.
   Classification is supplied by the example, not inferred from occupancy. *)
From Stdlib Require Import List Lia.
From ToS Require Import TheoryOfSystems_Core_ERR Roles.
Require RoleIdentity Selection.
Import ConcreteRoles.

Module Execution.
  Inductive Phase := Passive | Active.

  Section AtStep.
    Context {L : Level} {S : System L} (p : Plan S).
    Variable s : State p.
    Variable observed : Key S p -> ElemOf L S -> Phase.

    Definition at_step (r : Key S p) : option (ElemOf L S * Phase) :=
      match occupant p s r with
      | None => None
      | Some x => Some (x, observed r x)
      end.

    Theorem no_execution_iff : forall r,
      at_step r = None <-> occupant p s r = None.
    Proof. intro r. unfold at_step. destruct (occupant p s r); intuition congruence. Qed.

    Theorem bearer_iff : forall r x,
      occupant p s r = Some x <-> exists! f, at_step r = Some (x,f).
    Proof.
      intros r x. unfold at_step. split.
      - intro E. rewrite E. exists (observed r x). split; congruence.
      - intros [f [E _]]. destruct (occupant p s r); congruence.
    Qed.

    Theorem either_phase_fills_one : forall r x f,
      at_step r = Some (x,f) -> count p s r = 1.
    Proof.
      intros r x f. unfold at_step, count. destruct (occupant p s r); congruence.
    Qed.
  End AtStep.

  (* A change of phase does not require a new assignment. *)
  Theorem same_bearer_at_two_steps : forall L (S : System L) (p : Plan S)
      s first next r x y a b,
    at_step p s first r = Some (x,a) ->
    at_step p s next r = Some (y,b) -> x = y.
  Proof.
    intros L S p s first next r x y a b. unfold at_step.
    destruct (occupant p s r); congruence.
  Qed.

  Theorem release_ends_execution : forall L (S : System L) (p : Plan S) s obs r,
    at_step p (release p s r) obs r = None.
  Proof. intros. apply no_execution_iff. apply release_at. Qed.
End Execution.

Module Match.
  Import Execution Selection.PlayerCoach.
  (* In this example coaching from the pitch is allowed. *)
  Definition directing (r : Job) (_ : Person) :=
    match r with Coach => Active | Keeper => Passive end.
  Definition saving (r : Job) (_ : Person) :=
    match r with Coach => Passive | Keeper => Active end.

  Example one_person_two_phases :
    operational plan (lineup A) (compatible true) /\
    at_step plan (lineup A) directing Coach = Some (A,Active) /\
    at_step plan (lineup A) directing Keeper = Some (A,Passive) /\
    at_step plan (lineup A) saving Coach = Some (A,Passive) /\
    at_step plan (lineup A) saving Keeper = Some (A,Active).
  Proof.
    destruct filled_is_not_permission as [_ [_ [H _]]]. split; [exact H|repeat split].
  Qed.
End Match.

Module Score.
  Import Execution RoleIdentity.Quartet.
  (* At this level only sounding the part counts as active.
     This test says nothing about pitch, timing or quality of a note. *)
  Definition prescribed (r : Chair) (c : Cue) :=
    if follow r c then Active else Passive.

  Definition phase_matches {Player : Type} (actual : option (Player * Phase))
      (r : Chair) (c : Cue) :=
    exists x, actual = Some (x, prescribed r c).

  Example rest_and_missed_entry : forall (Player : Type) (x : Player),
    phase_matches (Some (x,Passive)) ViolinI (solo UpperII) /\
    ~ phase_matches (Some (x,Passive)) ViolinI (solo UpperI) /\
    phase_matches (Some (x,Active)) ViolinI (solo UpperI) /\
    ~ phase_matches (None : option (Player * Phase)) ViolinI (solo UpperII).
  Proof.
    intros Player x. repeat split; first [exists x; reflexivity | intros [y E]; discriminate].
  Qed.
End Score.

Module Engagement.
  Import Execution ListNotations.
  (* One uninterrupted appointment. The phase just before the window is
     an input: an already active bearer need not enter the active phase. *)
  Fixpoint entries (prior : Phase) (xs : list Phase) : nat :=
    match xs with
    | [] => 0
    | f :: tail =>
        (match prior, f with Passive, Active => 1 | _, _ => 0 end)
        + entries f tail
    end.

  Fixpoint active_steps (xs : list Phase) : nat :=
    match xs with
    | [] => 0
    | f :: tail =>
        (match f with Active => 1 | Passive => 0 end) + active_steps tail
    end.

  Definition counts prior xs := (entries prior xs, active_steps xs).

  Theorem bounds : forall xs prior,
    entries prior xs <= active_steps xs /\ active_steps xs <= length xs.
  Proof.
    induction xs as [|f tail IH]; intro prior; [simpl; lia|].
    specialize (IH f). destruct prior, f; simpl; lia.
  Qed.

  (* An initially unknown boundary can change the entry count by at most one. *)
  Theorem boundary : forall xs,
    entries Passive xs = entries Active xs +
      match xs with Active :: _ => 1 | _ => 0 end.
  Proof. intros [|[] tail]; simpl; lia. Qed.

  Fixpoint final_phase (prior : Phase) (xs : list Phase) : Phase :=
    match xs with [] => prior | f :: tail => final_phase f tail end.

  Theorem split_window : forall xs ys prior,
    entries prior (xs ++ ys) =
      entries prior xs + entries (final_phase prior xs) ys /\
    active_steps (xs ++ ys) = active_steps xs + active_steps ys.
  Proof.
    induction xs as [|f tail IH]; intros ys prior; [simpl; auto|].
    specialize (IH ys f). simpl. lia.
  Qed.

  (* No phase series is attributed to an empty role. A fixed roster
     ensures that the samples all refer to the same bearer. *)
  Section Window.
    Context {L : Level} {S : System L} (p : Plan S) (s : State p).
    Variable r : Key S p.
    Variable samples : list (Key S p -> ElemOf L S -> Phase).
    Definition measure (prior : Phase) :=
      match occupant p s r with
      | None => None
      | Some x => Some (x, counts prior (map (fun obs => obs r x) samples))
      end.

    Theorem no_measurement_iff : forall prior,
      measure prior = None <-> occupant p s r = None.
    Proof. intro prior. unfold measure. destruct (occupant p s r); intuition congruence. Qed.
  End Window.

  Example two_variables :
    counts Passive [Passive; Active; Active; Active; Passive; Passive] = (1,3) /\
    counts Passive [Passive; Active; Passive; Active; Passive; Active] = (3,3) /\
    counts Passive [Passive; Active; Active; Active; Active; Passive] = (1,4) /\
    counts Active (repeat Active 6) = (0,6).
  Proof. repeat split. Qed.

  Import Selection.PlayerCoach.
  Example same_person_different_counts :
    let steps := [Match.directing; Match.saving; Match.directing] in
    measure plan (lineup A) Coach steps Passive = Some (A,(2,2)) /\
    measure plan (lineup A) Keeper steps Passive = Some (A,(1,1)) /\
    measure plan (appointed A) Keeper steps Passive = None.
  Proof. repeat split. Qed.
End Engagement.

Print Assumptions Execution.no_execution_iff.
Print Assumptions Execution.bearer_iff.
Print Assumptions Execution.either_phase_fills_one.
Print Assumptions Execution.same_bearer_at_two_steps.
Print Assumptions Execution.release_ends_execution.
Print Assumptions Match.one_person_two_phases.
Print Assumptions Score.rest_and_missed_entry.
Print Assumptions Engagement.bounds.
Print Assumptions Engagement.boundary.
Print Assumptions Engagement.split_window.
Print Assumptions Engagement.no_measurement_iff.
Print Assumptions Engagement.two_variables.
Print Assumptions Engagement.same_person_different_counts.
