(** * ERRObservedMoves.v — Step, visible slice and noticed options as ToS System

    A small model of what an observer and a player can read off one step.  The
    same slice stands at different steps; a slice can hide that a finish has
    been reached; whether a change can still be made in time has an exact
    boundary; an available move can be absent from the list a player looks at.

    Elements: numbered steps of a trajectory; slices (states of [flip]); counts
              and revisions from [ERRSharedStart]; the moment [t] at which the
              noise is detected and the minimum delay [cost]; the two options
              [Keep] and [Change].
    Roles:    the number of the step — to tell apart the steps of one history;
              the slice ([view], [evolve]) — to show what is visible at a step;
              [can_schedule] — to limit the options by the delay; [acceptable] —
              to test an option against time, the rule on the noise and the
              result; the list of [from_list] — to hold what the player has
              noticed.
    Rules:    a full entry is the pair of a step and its slice ([full]); a
              change is issued no earlier than detection plus delay, and before
              the old start; a sound list names available options only
              ([sound_list]).
    Status:   a small model.  Checked on it: one slice at different steps
              ([same_slice_different_step]); a slice can hide a finish
              ([slice_can_hide_a_finish]); acting in time is possible if and
              only if detection plus delay is less than the start
              ([opportunity_iff]); a move that did not enter the list
              ([missed_move]).  The delay and the two options are local test
              inputs.
    STATUS: 8 Qed, 0 Admitted, 0 axioms
    Author: Horsocrates | Date: December 2026

    ============================== E/R/R razbor ==============================
    Goal: to separate three questions — which step it is, what is visible at it,
      and what can still be done from it.
    Rules (they stand before the roles and the elements):
      - the number of a step belongs to the full entry, so entries of one
        history coincide only at one step ([index_prevents_return]);
      - a decision that depends on more than the slice cannot be recovered from
        the slice ([hidden_condition]);
      - an acceptable change meets three conditions at once: the delay, the rule
        on the noise that was heard, the result for both players.
    Roles (the functions the rules call for): numbering, showing, limiting by
      time, testing, listing.
    Elements (selected for the roles): two steps of [flip], one count with the
      entry at 4 and noise detected at 3, delays 0 and 1.
    P4 diagnostic (could it be otherwise? — answered by examples):
      - with delay 0 the change is available and absent from the list: an
        oversight in the model;
      - with delay 1 the same list is sound and no acceptable option exists
        ([seeing_the_same_list_does_not_decide_feasibility]).
    Boundaries:
      1. The delay and the two options are inputs of the check.  No value of the
         delay follows from the rule of the duet.
      2. Chess moves are not modelled; the word move names an option of this
         check.
      3. The possibility in [opportunity_iff] assumes that a later start is
         allowed and that the replacement reaches both players.
      4. A list tells what was noticed.  Neither the pool of available options
         nor any judgement of the player follows from it.
*)


From ToS.foundation Require Import ERRSharedStart.

From Stdlib Require Import List Arith Lia.
From ToS Require Import TheoryOfSystems_Core_ERR.
From ToS.foundation Require Import ERRComposition ERRDynamics ERRDynamicsArrow.
Import ListNotations SharedStart CueTransfer AdjustedStart.

(** Module [ObservedMoves]: the step and its slice, what a slice can hide, the
    boundary of acting in time, the list of noticed options. *)
Module ObservedMoves.

(* ================================================================== *)
(** ** 1. The step and the slice                                       *)
(* ================================================================== *)

(** The full entry at a step: its number together with the visible slice. *)
Section Time.
Context {L} {A : FunctionalSystem L} (f : InsideOperator A) (x : get_Elements A).
Definition full (n : nat) := (n, evolve f x n).
(** Within one history two full entries coincide only at one step.  The number
    is part of the entry, so this holds for every trajectory. *)
Theorem index_prevents_return m n : full m = full n <-> m = n.
Proof. split; [intro H; exact (f_equal fst H)|intros ->; reflexivity]. Qed.
End Time.
(** One slice at different steps: [flip] shows the same state at steps 0 and 2,
    and the full entries differ. *)
Theorem same_slice_different_step x :
  snd (full flip x 0) = snd (full flip x 2) /\ full flip x 0 <> full flip x 2.
Proof.
  split; [symmetry; apply (proj1 state_recurs_time_does_not x)|].
  intro E. apply index_prevents_return in E. discriminate.
Qed.

(* If the observation forgets an input needed for a decision, the
   rule cannot be recovered from that observation alone. *)
Theorem hidden_condition {X V : Type} (view : X -> V) (goal : X -> Prop) a b :
  view a = view b -> goal a -> ~ goal b ->
  ~ (exists judge : V -> Prop, forall x, judge (view x) <-> goal x).
Proof.
  intros E A B [judge H]. apply B, (proj1 (H b)).
  rewrite <- E. exact (proj2 (H a) A).
Qed.
(** A slice can hide a finish.  Let the finish be reached from step 2 on: no
    test of the visible state of [flip] recognises it. *)
Theorem slice_can_hide_a_finish x :
  ~ (exists judge : get_Elements SB -> Prop,
       forall n, judge (evolve flip x n) <-> 2 <= n).
Proof.
  eapply (hidden_condition (evolve flip x) (fun n => 2 <= n) 2 0).
  - apply (proj1 state_recurs_time_does_not x).
  - lia.
  - lia.
Qed.

(* ================================================================== *)
(** ** 2. Acting in time                                               *)
(* ================================================================== *)

(** The drummer detects the noise at [t]; [cost] is the minimum time until a
    change can be issued.  The rule of the duet does not fix its value. *)
Definition can_schedule (t cost : nat) (r : option Revision) :=
  match r with None => True | Some a => t + cost <= change_at a end.
(** An acceptable option: it can be issued in time, it answers the noise, and
    the count in force reaches both players. *)
Definition acceptable c t cost r :=
  can_schedule t cost r /\ responds_to_noise c (Some t) r /\ sync_result c r.

(* A possible later count with an arbitrary start beyond the old entry.
   The witness assumes a clear channel, with both musicians following. *)
Definition proposed c t cost :=
  let d := countIn (S (serial c)) (S (entry c)) (extra_clicks c) (gap_minus_one c) in
  Some (revision (t + cost) d (on_count d)).
(** Before the boundary the proposed later count is acceptable. *)
Lemma feasible_before c t cost :
  t + cost < entry c -> acceptable c t cost (proposed c t cost).
Proof.
  intro H. unfold proposed.
  set (d := countIn _ _ _ _).
  assert (Later : entry c < entry d).
  { unfold entry at 2. unfold click. change (entry c < S (entry c) + size d * gap d). lia. }
  split; [exact (Nat.le_refl _)|]. split.
  - intros s E. injection E as E. subst s.
    change (t <= t + cost /\ t + cost < entry c /\
      t + cost < entry d /\ entry d <> entry c). lia.
  - split; [reflexivity|intro p; reflexivity].
Qed.
(** The exact boundary of acting in time: an acceptable option exists if and
    only if detection plus delay is less than the old start. *)
Theorem opportunity_iff c t cost :
  (exists r, acceptable c t cost r) <-> t + cost < entry c.
Proof.
  split.
  - intros [[a|] [F [H _]]]; specialize (H t eq_refl); cbn [adjusted] in H.
    + cbn [can_schedule] in F. lia.
    + contradiction.
  - intro H. exists (proposed c t cost). now apply feasible_before.
Qed.

(* ================================================================== *)
(** ** 3. The options noticed by a player                              *)
(* ================================================================== *)

(** An option is an issued plan, not a promise of receipt.  The outcomes of the
    two options are set by the example ([fixture]). *)
Inductive Move := Keep | Change.
Definition fixture m := match m with Keep => None | Change => retry end.
Definition available cost m := can_schedule 3 cost (fixture m).
Definition good cost m := acceptable before 3 cost (fixture m).
(** The noticed options, and a list that names available options only. *)
Definition from_list (xs : list Move) m := In m xs.
Definition sound_list cost xs := forall m, from_list xs m -> available cost m.
(** A move that did not enter the list: with delay 0 the change is available
    and good, the list holds only [Keep], and nothing on the list is good. *)
Theorem missed_move :
  sound_list 0 [Keep] /\ available 0 Change /\ good 0 Change /\
  ~ exists m, from_list [Keep] m /\ good 0 m.
Proof.
  split.
  - intros m [<-|F]; [exact I|contradiction].
  - split; [exact (Nat.le_refl _)|]. split.
    + split; [exact (Nat.le_refl _)|].
      destruct four_click_example as [_ [_ [A [B _]]]]. exact (conj A B).
    + intros [m [[<-|F] [_ [_ H]]]]; [exact (first_attempt_fails before H)|contradiction].
Qed.
(** One list, two situations: with delay 0 an acceptable option exists, with
    delay 1 there is none.  The list does not tell which of the two holds. *)
Theorem seeing_the_same_list_does_not_decide_feasibility :
  sound_list 0 [Keep] /\ sound_list 1 [Keep] /\
  (exists r, acceptable before 3 0 r) /\ ~ (exists r, acceptable before 3 1 r).
Proof.
  split; [exact (proj1 missed_move)|]. split.
  - intros m [<-|F]; [exact I|contradiction].
  - rewrite !opportunity_iff. change (3+0 < 4 /\ ~ (3+1 < 4)). lia.
Qed.
End ObservedMoves.
