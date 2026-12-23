(** * ERREnsembleEntrance.v — Entrance of a two-part ensemble as ToS System

    A small model for one question: when does obeying the rules guarantee the
    result of the whole?  Two players have to sound two given notes on a given
    beat.  The result is tested by a listener who hears the sounds and does not
    see the cue, so the test is stated apart from the list of rules, and a gap
    in the list shows as a run that obeys the list and misses the result.

    Elements: the players Anna and Boris; the duo as one element of the
              orchestra; beats (natural numbers); runs [trace] (the beat of the
              cue and two audible events: beat, pitch code); finite lists of
              rules of the five kinds in [Rule].
    Roles:    [First] and [Second] — to sound the assigned note, one place each;
              the place given by [outside] — to stand in the orchestra as one
              ensemble; the cue — to give both players one moment; [target] — to
              test the result; [omit_witness] — to show what a missing rule
              lets through.
    Rules:    [Note1], [Note2] — the note of a part; [Follow1], [Follow2] — sound
              at the cue; [Signal] — the cue falls on the appointed beat.
              [ensures] — every run obeying the list reaches the target;
              [viable] — the assigned players can obey the whole list in every
              required case; [adequate] — both together.
    Status:   a small model: a test of one specified arrangement of an entrance,
              not a law of all music.  Checked on it: a list of rules of these
              kinds guarantees the target if and only if it contains the whole
              score ([exact_boundary]); covering the roles does not give
              sufficiency ([covered_but_insufficient]); consistency of the rules
              is necessary and does not by itself give success
              ([design_consistency_is_necessary],
              [abstract_feasibility_can_fail_for_roster]).
    STATUS: 19 Qed, 0 Admitted, 0 axioms
    Author: Horsocrates | Date: December 2026

    ============================== E/R/R razbor ==============================
    Goal: on beat [t] the listener hears note 60 of one part and note 64 of the
      other.  The goal is written as [target] before any list of rules.
    Rules (they stand before the roles and the elements):
      - the note rules belong to the parts; the two rules of following and the
        rule on the cue link the parts and belong to no single one ([role_of]);
      - a guarantee needs two checks: a common run exists for every required
        case, and every common run reaches the target.  A list that no run obeys
        would pass the second check alone
        ([removing_all_runs_cannot_help]).
    Roles (the functions the rules call for): two parts, one place each; the
      common moment is given from outside the duo.
    Elements (selected for the roles): Anna for [First], Boris for [Second];
      eligibility is the filter of the role.
    P4 diagnostic (could it be otherwise? — answered by explicit runs):
      - without a note rule a wrong note passes; without a rule of following one
        part is off the beat; without [Signal] both enter together and late
        ([omit_witness], [together_but_late]);
      - with a common time scale in place of the cue the same target is reached
        by a run that does not obey the score ([cue_is_relative_to_design]): the
        rule on the cue belongs to this arrangement.
    Boundaries:
      1. This is a check of the given arrangement of one entrance.  The exact
         boundary is stated for lists of the five kinds in [Rule] and for
         [target]; it is not a law of all music.
      2. The conductor is outside the duo; the run keeps only the beat of the
         cue.
      3. A beat is a natural number and a note is a code.  Delay, duration and
         the rest of the piece are outside the model.
      4. [clock] says that both onsets fall on the beat.  Where the players take
         the common time from is not modelled.
      5. The list of functions a goal needs is not derived here: the file checks
         a list that is already given.
*)

From Stdlib Require Import List Lia.
From ToS Require Import TheoryOfSystems_Core_ERR Roles.
From ToS.foundation Require Import ERRRuleConsistency.
Import ConcreteRoles ListNotations.

(* ================================================================== *)
(** ** 1. The entrance: two plans, five rules, the listener's test     *)
(* ================================================================== *)

(** Module [Entrance]: the duo is appointed in the orchestra and has a plan of
    its own; the five kinds of rule are read on a run; the result is tested by
    the sounds alone. *)
Module Entrance.
(* A name for the ensemble refers to an internal plan. Staffing that
   plan is separate from appointing the ensemble in the orchestra. *)
Inductive Band := Duo.
Definition orchestra := mkSystem L3
  (mkCriterion L3 Band (fun _ => True) L2 L2_lt_L3) (Finite 1) UniquePerRole.
Definition outside : Plan orchestra.
Proof.
  refine (@make_plan L3 orchestra unit
    (fun _ => mkRoleSpec Band 1 (fun _ => True) (Essential 1)) _ _).
  - intros [] []; reflexivity.
  - intros []; left; reflexivity.
Defined.
Definition booked := fill outside (empty outside) tt Duo eq_refl (conj I I).

(** The players and the parts; each part is open to its assigned player. *)
Inductive Player := Anna | Boris.
Inductive Part := First | Second.
Definition assigned p := match p with First => Anna | Second => Boris end.
Definition ensemble := mkSystem L2
  (mkCriterion L2 Player (fun _ => True) L1 L1_lt_L2) (Finite 2) UniquePerRole.
Definition inside (_ : Band) : Plan ensemble.
Proof.
  refine (@make_plan L2 ensemble Part
    (fun p => mkRoleSpec Player (match p with First => 1 | Second => 2 end)
                 (fun x => x = assigned p) (Essential 1)) _ _).
  - intros [] []; simpl; congruence.
  - intros []; left; reflexivity.
Defined.
Definition plan := inside Duo.
Definition full : State plan.
Proof.
  refine (@make_state L2 ensemble plan (fun p => Some (assigned p)) _).
  intros p x E. split; [exact I|]. inversion E. reflexivity.
Defined.
(** The condition on combining roles: a player holds at most one part. *)
Definition one_part (_ : Player) (rs : Part -> Prop) :=
  forall a b, rs a -> rs b -> a = b.
(** One appointment of the duo in the orchestra goes together with an empty
    inner plan and with a staffed one: the outer record does not settle the
    inner roster. *)
Theorem same_booking_two_rosters :
  occupant outside booked tt = Some Duo /\
  ~ staffed plan (empty plan) /\ operational plan full one_part.
Proof.
  split; [reflexivity|]. split.
  - intro H. specialize (H First eq_refl). discriminate.
  - split; [intros [] _; reflexivity|].
    intros x _ [] [] A B; try reflexivity; simpl in *; congruence.
Qed.

(** [CheckedProject] does not check that its rules concern its plan: the rules
    of the workshops, labelled with no role, are accepted for the plan of the
    duo, and Anna is appointed through that record. *)
Definition machines := @mkCheckedProject L2 ensemble plan (shop_spec 4)
    (fun _ => None) (proj2 (shop_spec_consistent_iff 4) (le_n 4)).
Theorem unchecked_correspondence :
  spec_consistent (cp_spec machines) /\
  (forall p, rules_of machines p = []) /\
  occupant plan
    (checked_fill machines (empty plan) First Anna eq_refl (conj I eq_refl))
    First = Some Anna.
Proof. split; [exact (cp_consistent machines)|]. split; [reflexivity|reflexivity]. Qed.

(** A run: the beat of the cue and two audible events (beat, pitch code). *)
Record Run := trace {cue : nat; first : nat * nat; second : nat * nat}.
(** Five kinds of rule: the note of each part, sounding at the cue for each
    part, the cue on the appointed beat. *)
Inductive Rule := Note1 | Note2 | Follow1 | Follow2 | Signal.
(** Every beat is a required case; availability adds no condition here. *)
Definition required (_ : nat) := True.
Definition available (_ : nat) (_ : Run) := True.
Definition obey (beat : nat) (r : Run) (rule : Rule) :=
  match rule with
  | Note1 => snd (first r) = 60
  | Note2 => snd (second r) = 64
  | Follow1 => fst (first r) = cue r
  | Follow2 => fst (second r) = cue r
  | Signal => cue r = beat
  end.
Definition performs := serves available obey.
Definition feasible := WF5 required available obey.
Definition heard_together r := fst (first r) = fst (second r).
(* The listener checks only sounds. The cue is invisible. *)
Definition target t r := first r = (t,60) /\ second r = (t,64).
(** The guarantee: every run that obeys the list reaches the target.  Whether
    such a run exists is asked separately, by [feasible]. *)
Definition ensures (rules : list Rule) :=
  forall t r, performs rules t r -> target t r.
(** Three lists: the notes alone; the notes and following the cue; the whole
    score. *)
Definition parts := [Note1; Note2].
Definition synced := [Note1; Note2; Follow1; Follow2].
Definition score := [Note1; Note2; Follow1; Follow2; Signal].
(** Two runs: both notes on the beat; the second part one beat late. *)
Definition correct t := trace t (t,60) (t,64).
Definition split_entry t := trace t (t,60) (S t,64).

Ltac play := split; [exact I|repeat constructor].
(** On every beat there is a run that obeys the whole score. *)
Theorem score_feasible : feasible score.
Proof. intros t _. exists (correct t). play. Qed.
(** The notes alone can be obeyed, and on every beat they admit both outcomes:
    a run that reaches the target and a run that misses it. *)
Theorem parts_success_and_failure : feasible parts /\
  forall t, (performs parts t (correct t) /\ target t (correct t)) /\
            (performs parts t (split_entry t) /\ ~ target t (split_entry t)).
Proof.
  split; [intros t _; exists (correct t); play|]. intro t.
  split; split; [play|split; reflexivity|play|].
  intros [_ E]. simpl in E. injection E. lia.
Qed.
(** Following one cue guarantees a common entrance. *)
Theorem sync_guarantees_together : forall t r, performs synced t r -> heard_together r.
Proof.
  intros t r [_ R]. pose proof (proj1 (Forall_forall _ _) R) as H.
  exact (eq_trans (H Follow1 (or_intror (or_intror (or_introl eq_refl))))
                  (eq_sym (H Follow2 (or_intror (or_intror (or_intror (or_introl eq_refl))))))).
Qed.
(** A common entrance can miss the beat: nothing in [synced] ties the cue to
    the appointed moment. *)
Theorem together_but_late : forall t, performs synced t (correct (S t)) /\
    heard_together (correct (S t)) /\ ~ target t (correct (S t)).
Proof.
  intro t. split; [play|]. split; [reflexivity|].
  intros [E _]. simpl in E. injection E. lia.
Qed.
(** The whole score guarantees the target. *)
Theorem score_ensures : ensures score.
Proof.
  intros t [c [x a] [y b]] [_ H].
  unfold score in H. repeat match goal with
    | F : Forall _ (_ :: _) |- _ => inversion F; clear F; subst
  end. unfold target. simpl in *. split; congruence.
Qed.

(** For each kind of rule, a run that obeys the other four and misses the
    target. *)
Definition omit_witness t rule :=
  match rule with
  | Note1 => trace t (t,61) (t,64)
  | Note2 => trace t (t,60) (t,65)
  | Follow1 => trace t (S t,60) (t,64)
  | Follow2 => split_entry t
  | Signal => correct (S t)
  end.
(** If a list lacks a rule, the run chosen for that rule obeys the list and
    misses the target. *)
Lemma any_missing_rule : forall rs k t, ~ In k rs ->
  performs rs t (omit_witness t k) /\ ~ target t (omit_witness t k).
Proof.
  intros rs k t N. split.
  - split; [exact I|]. apply Forall_forall. intros j J.
    assert (k <> j) by (intros ->; contradiction).
    destruct k,j; try contradiction; reflexivity.
  - destruct k; intros [E F]; simpl in *; congruence || (injection E || injection F; lia).
Qed.
(** The exact boundary among all lists made of these five kinds of rule: a list
    guarantees the target if and only if it contains the whole score.  Order
    and repetition do not matter.  Availability is [True] in this check, so no
    requirement on time is hidden in it. *)
Theorem exact_boundary : forall rs, ensures rs <-> incl score rs.
Proof.
  intro rs. split.
  - intros H k _. destruct (in_dec (fun x y : Rule => ltac:(decide equality)) k rs)
      as [Y|N]; [exact Y|]. exfalso.
    destruct (any_missing_rule rs k 0 N) as [P F]. exact (F (H _ _ P)).
  - intros Irs t r R. apply score_ensures. destruct R as [A F].
    split; [exact A|]. apply Forall_forall. intros k K.
    exact (proj1 (Forall_forall _ _) F k (Irs k K)).
Qed.

(** The label of a rule: each note rule belongs to its part, the other three
    kinds belong to no single part. *)
Definition role_of k :=
  match k with Note1 => Some First | Note2 => Some Second | _ => None end.
Definition local_spec := mkProjectSpec nat Run Rule required available obey parts.
Definition local_project := @mkCheckedProject L2 ensemble plan local_spec role_of
    (proj1 parts_success_and_failure).
(** Both roles are staffed, the rules are consistent, each part carries its own
    rule, and the target is still not guaranteed: covering the roles does not
    give sufficiency. *)
Theorem covered_but_insufficient :
  operational plan full one_part /\ spec_consistent (cp_spec local_project) /\
  rules_of local_project First = [Note1] /\ rules_of local_project Second = [Note2] /\
  ~ ensures parts.
Proof.
  split; [exact (proj2 (proj2 same_booking_two_rosters))|].
  split; [exact (cp_consistent local_project)|].
  split; [reflexivity|]. split; [reflexivity|].
  intro H. destruct (proj2 (proj2 parts_success_and_failure 0)) as [P N].
  exact (N (H _ _ P)).
Qed.
End Entrance.

(* ================================================================== *)
(** ** 2. The check of the result for a fixed project                  *)
(* ================================================================== *)

From Stdlib Require Import List Lia.
From ToS.foundation Require Import ERRRuleConsistency.
Import ListNotations.

(** Module [ResultCheck]: what the assigned players can do is added to WF5, the
    guarantee is stated against an independent target, and two arrangements of
    time are put to one and the same listening test. *)
Module ResultCheck.
Section FixedProject.
Context {Case Run Rule : Type}.
Variable required : Case -> Prop.
Variables admitted available target : Case -> Run -> Prop.
Variable obey : Case -> Run -> Rule -> Prop.
Variable rules : list Rule.
(* available c r is feasibility for the assigned carriers in case c.
   target is specified independently, before selecting a list of rules. *)
Definition actual c r := admitted c r /\ available c r.
Definition viable := WF5 required actual obey rules.
Definition sound := forall c r, required c -> serves actual obey rules c r -> target c r.
Definition adequate := viable /\ sound.

(** If the assigned players can obey the whole list, the list is consistent by
    itself: WF5 is a necessary condition. *)
Theorem design_consistency_is_necessary :
    viable -> WF5 required admitted obey rules.
Proof.
  intros V c H. destruct (V c H) as [r [[A _] R]].
  exists r. exact (conj A R).
Qed.
(** An adequate project has, for every required case, a run that obeys the
    rules and reaches the target. *)
Theorem nonvacuous_success : adequate ->
    forall c, required c -> exists r, serves actual obey rules c r /\ target c r.
Proof.
  intros [V G] c H. destruct (V c H) as [r R].
  exists r. exact (conj R (G c r H R)).
Qed.
(** One run that obeys everything and misses the target refutes adequacy. *)
Theorem refute_by_trace : forall c r,
    required c -> serves actual obey rules c r -> ~target c r -> ~adequate.
Proof. intros c r C R N [_ G]. exact (N (G c r C R)). Qed.
(** A required case with no run left refutes adequacy as well: forbidding every
    run does not repair a project. *)
Theorem removing_all_runs_cannot_help : forall c,
    required c -> (forall r, ~ serves actual obey rules c r) -> ~adequate.
Proof. intros c C N [V _]. destruct (V c C) as [r R]. exact (N r R). Qed.
End FixedProject.

Import Entrance.
(** Another arrangement: each player consults a common time scale, and nothing
    is required of the cue. *)
Definition clock t r := fst (first r) = t /\ fst (second r) = t.
(** The notes together with the common time give the target. *)
Theorem clock_works : forall t r, performs parts t r -> clock t r -> target t r.
Proof.
  intros t [c [x a] [y b]] [_ F] [X Y].
  unfold parts in F. inversion F; subst.
  match goal with G : Forall _ [Note2] |- _ => inversion G end.
  unfold target. simpl in *. split; congruence.
Qed.
(** On every beat the target is reached by a run that does not obey the whole
    score: the rule on the cue belongs to the arrangement with a cue. *)
Theorem cue_is_relative_to_design : forall t,
   exists r, performs parts t r /\ clock t r /\ target t r /\ ~ performs score t r.
Proof.
  intro t. exists (trace (S t) (t,60) (t,64)).
  split; [split; [exact I|repeat constructor]|].
  split; [split; reflexivity|]. split; [split; reflexivity|].
  intros [_ F]. pose proof (proj1 (Forall_forall _ _) F Signal
    (or_intror (or_intror (or_intror (or_intror (or_introl eq_refl)))))) as E.
  simpl in E. lia.
Qed.
(** The score is consistent by itself, and it cannot be obeyed when the second
    player is able to enter only after the beat. *)
Theorem abstract_feasibility_can_fail_for_roster :
    feasible score /\
    ~ viable required available (fun t r => fst (second r) > t) obey score.
Proof.
  split; [exact score_feasible|]. intro V.
  destruct (V 0 I) as [r [[A L] F]].
  destruct (score_ensures 0 r (conj A F)) as [_ E]. rewrite E in L. simpl in L. lia.
Qed.
(** For every beat there is a successful run, and the project still gives no
    guarantee. *)
Theorem every_case_can_succeed_without_guarantee :
  (forall t, exists r, performs parts t r /\ target t r) /\
  ~ adequate required available available target obey parts.
Proof.
  split.
  - intro t. exists (correct t). exact (proj1 (proj2 parts_success_and_failure t)).
  - destruct (proj2 (proj2 parts_success_and_failure 0)) as [[A R] N].
    intros [_ G]. exact (N (G 0 (split_entry 0) I (conj (conj A A) R))).
Qed.
(** The whole score is adequate when nothing further limits the players. *)
Theorem score_adequate :
    adequate required available available target obey score.
Proof.
  split.
  - intros t _. destruct (score_feasible t I) as [r [A F]].
    exists r. exact (conj (conj A A) F).
  - intros t r _ [[A _] F]. exact (score_ensures t r (conj A F)).
Qed.
End ResultCheck.
