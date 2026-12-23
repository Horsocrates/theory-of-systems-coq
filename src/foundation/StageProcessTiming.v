(** * StageProcessTiming.v — Final block of records and order of events as ToS System

    Small checks on the transition of [StageProcess].  After any earlier events a
    long enough unbroken block of record submissions takes the pass out of the
    open status.  The order of events matters: the same last two events, in the
    other order, leave the pass open.

    Elements: events (a record handed in, a return sent by the operator); their
              finite lists, split into earlier events and a final block; states
              [PassState]; for the examples, tables of one and two stages with
              every record accepted.
    Roles:    [stage_work_left] — to bound the record submissions still possible;
              [named_end] — to say what an end is: closed on accepted grounds at
              every stage, or stopped at a named stage with a reason; the
              operator — to send the work back from outside the table; the ledger
              — to keep every accepted record.
    Rules:    a stage reads only earlier stages ([grounds_earlier]) and sends
              returns only to earlier stages ([returns_go_earlier]); the final
              block holds records only and is longer than the work left; a record
              after closure changes nothing; a permitted return of the operator
              reopens a closed pass.
    Status:   small checks of the accepted transition, not a separate model of a
              process.  Proved under the two conditions on the table:
              [last_block] and [uniform_final_block]; on examples:
              [one_return_arbitrarily_late],
              [reopening_revisits_stage_but_keeps_ledger],
              [the_same_record_can_close_or_stop].
    STATUS: 8 Qed, 0 Admitted, 0 axioms
    Author: Horsocrates | Date: December 2026

    ============================== E/R/R razbor ==============================
    Goal: to name a condition under which a pass with arbitrary earlier events
      comes to an end.
    Rules (they stand before the roles and the elements):
      - the bound of [stage_run_ends] is applied from the state reached by the
        earlier events;
      - the work left at any state is at most the work left at the start
        ([work_bounded]), so one length of the final block serves every earlier
        history.
    Roles (the functions the rules call for): bounding, naming the end, sending
      back, keeping the record.
    Elements (selected for the roles): one record [offer], one return [back], a
      budget of one round and no returns by records.
    P4 diagnostic (could it be otherwise? — answered by examples):
      - return, then record: closed; record, then return: open; and this after
        any number of earlier submissions ([one_return_arbitrarily_late]);
      - after a return the place and the current records are as at the start, and
        the ledger is not, so the state differs from the start
        ([reopening_revisits_stage_but_keeps_ledger]).
    Boundaries:
      1. Every statement is about the transition and the invariant of
         [StageProcess]; that file is not changed.
      2. The end is guaranteed for a final block of records.  Returns of the
         operator after it are not bounded and can reopen a closed pass.
      3. The length in [uniform_final_block] is sufficient; that it is the least
         one is not claimed.
      4. An end is a closure or a named stop.  Which of the two comes is decided
         by the rule and the budgets.
      5. Whether the content of an accepted record is true is outside, as in
         [StageProcess].
*)


From Stdlib Require Import List Arith Lia.
From ToS.foundation Require Import ReasoningConstitution StageProcess.
Import ListNotations.

(** Module [StageTiming]: the final block of records for any table that meets the
    two conditions, then examples on tables of one and two stages.  The file is
    named otherwise than the module, so that the two names stay apart. *)
Module StageTiming.

(* ================================================================== *)
(** ** 1. A final block of records ends the pass                       *)
(* ================================================================== *)

Section General.
Variable last : nat.
Variables tk ret : nat -> list nat.
Variable R : Type.
Variable B : Budgets.
Variable rule : nat -> list (nat * option R) -> R -> Verdict.
Hypothesis earlier : grounds_earlier last tk.
Hypothesis backwards : returns_go_earlier last ret.
Local Notation run := (stage_run last tk ret R B rule).
Local Notation work := (stage_work_left last R B).
(** The state after a list of events from the start. *)
Definition course (es : list (PassEvent R)) := run (start R) es.
(** A named end: closed, with an accepted record at every stage, or stopped with
    a reason that names the stage reached. *)
Definition named_end (s : PassState R) :=
  (ps_status R s = PassClosed /\ ps_at R s = S last /\
   forall k, k <= last -> exists r,
     nth_error (ps_recs R s) k = Some r /\
     rule k (stage_view tk R (ps_recs R s) k) r = VAccept) \/
  (exists w, ps_status R s = PassStopped w /\
             stop_step w = ps_at R s /\ ps_at R s <= last).

Lemma split_history xs ys : course (xs ++ ys) = run (course xs) ys.
Proof. unfold course, stage_run. apply fold_left_app. Qed.

(** At any state the work left is at most the work left at the start. *)
Lemma work_bounded s : work s <= work (start R).
Proof.
  rewrite stage_start_work_left. unfold stage_work_left.
  apply Nat.add_le_mono; [apply Nat.add_le_mono; apply Nat.mul_le_mono_r|]; lia.
Qed.

(** After any earlier events, a block of records longer than the work left at
    that point brings the pass to a named end. *)
Theorem last_block prefix records :
  forallb (is_record R) records = true ->
  work (course prefix) < length records ->
  named_end (course (prefix ++ records)).
Proof.
  intros HR HL.
  pose proof (stage_every_run_kept last tk ret R B rule earlier backwards) as inv.
  assert (End : ps_status R (course (prefix ++ records)) <> PassOpen).
  { rewrite split_history.
    destruct (ps_status R (course prefix)) eqn:E.
    - eapply stage_run_ends; [exact (earlier_returns_stay_inside _ _ backwards)| |exact E|exact HR|exact HL].
      exact (proj1 (proj2 (inv prefix)) E).
    - rewrite stage_records_on_ended; [congruence|congruence|exact HR].
    - rewrite stage_records_on_ended; [congruence|congruence|exact HR]. }
  pose proof (inv (prefix ++ records)) as IV.
  destruct (stage_run_ends_named last tk R B rule _ IV End) as [[C P]|S].
  - left. split; [exact C|]. split; [exact P|].
    exact (stage_result_rests_on_grounds last tk R B rule _ IV C).
  - right. exact S.
Qed.

(** The same with one length for all earlier histories: longer than the work left
    at the start. *)
Theorem uniform_final_block prefix records :
  forallb (is_record R) records = true ->
  work (start R) < length records -> named_end (course (prefix ++ records)).
Proof.
  intros H L. apply last_block; [exact H|].
  exact (Nat.le_lt_trans _ _ _ (work_bounded _) L).
Qed.
End General.

(* ================================================================== *)
(** ** 2. The order of the last events                                 *)
(* ================================================================== *)

(** One stage, every record accepted, a budget of one round and no returns by
    records.  A record after closure is ignored; a permitted return of the
    operator reopens the pass. *)
Definition empty (_ : nat) : list nat := [].
Definition accept_all (_ : nat) (_ : list (nat * option unit)) (_ : unit) := VAccept.
Definition here := course 0 empty empty unit (mkBudgets 1 0) accept_all.
Definition offer := ERecord unit tt false.
Definition back := EOperator unit 0 [1].
Definition done := here [offer].

(** Any number of submissions after closure leaves the state as it is. *)
Lemma accepted_forever n : here (offer :: repeat offer n) = done.
Proof.
  change (stage_run 0 empty empty unit (mkBudgets 1 0) accept_all done (repeat offer n) = done).
  apply stage_records_on_ended.
  - discriminate.
  - induction n; [reflexivity|exact IHn].
Qed.

(** The order of the last two events decides the final status, after any number
    of earlier submissions: return and record — closed, record and return —
    open. *)
Theorem one_return_arbitrarily_late n :
  let xs := offer :: repeat offer n in
  ps_status unit (here (xs ++ [back;offer])) = PassClosed /\
  ps_status unit (here (xs ++ [offer;back])) = PassOpen.
Proof.
  cbv zeta. unfold here. rewrite !split_history.
  unfold here in *. pose proof (accepted_forever n) as E. unfold here in E.
  rewrite E. split; reflexivity.
Qed.

(** A return to the initial stage restores the place and the empty list of
    current records; the accepted record stays in the ledger, so the state
    differs from the start. *)
Theorem reopening_revisits_stage_but_keeps_ledger :
  let s := here [offer;back] in
  ps_at unit s = ps_at unit (start unit) /\
  ps_recs unit s = ps_recs unit (start unit) /\
  ps_ledger unit s = [(0,tt)] /\ s <> start unit.
Proof. repeat split; discriminate. Qed.

(** Two stages.  Two submissions close the pass; one submission of the same
    record marked as over the budget stops it at stage 1. *)
Theorem the_same_record_can_close_or_stop :
  let two := course 1 empty empty unit (mkBudgets 1 0) accept_all in
  ps_status unit (two [offer;offer]) = PassClosed /\
  ps_status unit (two [ERecord unit tt true]) = PassStopped (OverBudget 1).
Proof. split; reflexivity. Qed.
End StageTiming.
