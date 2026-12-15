(* AUDIT. A task specified by a role in an enclosing system.
   The carrier of the outer role is the entire input/output process.
   The inner rule is a parameter of that process. No new project axioms. *)
From Stdlib Require Import List Arith Lia Bool.
From ToS Require Import TheoryOfSystems_Core_ERR.
From ToS.foundation Require Import ReasoningConstitution.
Import ListNotations.
Open Scope nat_scope.

Definition target : nat -> Prop := crit_predicate L2 nat_gt_5_criterion.
Definition machine := list (PassEvent nat) -> PassState nat.
Definition final_rule := nat -> list (nat * option nat) -> nat -> Verdict.
Definition execute (r : final_rule) : machine :=
  fun events => run nat table_budgets r (start nat) events.

Definition closed (m : machine) events :=
  ps_status nat (m events) = PassClosed.
Definition at_answer (m : machine) events n :=
  nth_error (ps_recs nat (m events)) answer_step = Some n.
Definition possible (m : machine) n :=
  exists events, closed m events /\ at_answer m events n.
Definition safe_for (P : nat -> Prop) (m : machine) :=
  forall events, closed m events -> exists n, at_answer m events n /\ P n.

(* These are two explicitly chosen tasks, not a universal definition of purpose.
   The first asks for at least one successful run and correctness of EVERY
   success. The second also requires coverage of every qualifying value. *)
Definition witness_role (P : nat -> Prop) : RoleSpec machine :=
  mkRoleSpec machine 0 (fun m => safe_for P m /\ exists es, closed m es) (Essential 1).
Definition coverage_role (P : nat -> Prop) : RoleSpec machine :=
  mkRoleSpec machine 1 (fun m => safe_for P m /\ forall n, P n -> possible m n) (Essential 1).
Definition fits (role : RoleSpec machine) (m : machine) :=
  rspec_filter machine role m.

Theorem final_check_suffices : forall (P : nat -> Prop) (r : final_rule),
  (forall prior n, r answer_step prior n = VAccept -> P n) ->
  safe_for P (execute r).
Proof.
  intros P r H es C.
  pose proof (every_pass_well_kept nat table_budgets r es) as I.
  destruct (answer_rests_on_accepted_grounds nat table_budgets r _ I C
            answer_step (le_n _)) as [n [N A]].
  exists n. split; [exact N | exact (H _ _ A)].
Qed.

Lemma safe_output : forall P m n, safe_for P m -> possible m n -> P n.
Proof.
  intros P m n H [es [C N]]. destruct (H es C) as [k [K V]].
  unfold at_answer in N,K. rewrite K in N. injection N as E. subst k. exact V.
Qed.

(* A vacuous safety claim is insufficient for the witness task. *)
Definition never : machine := execute (fun _ _ _ => VBlock).
Theorem silent_process : forall P, safe_for P never /\ ~ fits (witness_role P) never.
Proof.
  assert (forall P, safe_for P never) as H.
  { intros P. apply final_check_suffices. intros v n A. discriminate. }
  intro P. split; [apply H|]. intros [_ [es C]].
  destruct (H (fun _ => False) es C) as [n [_ F]]. exact F.
Qed.

(* A controlled family: only the answer gate checks the numeric predicate.
   All previous steps accept. The trace below is a witness, not a claim
   about the contents of a real reasoning session. *)
Definition gate (test : nat -> bool) : final_rule :=
 fun k _ n => if Nat.eqb k answer_step then
    if test n then VAccept else VBlock
  else VAccept.
Definition trace (n : nat) := repeat (ERecord nat n false) 8.
Definition with_test (test : nat -> bool) := execute (gate test).

Theorem gate_safe : forall test,
  safe_for (fun n => test n = true) (with_test test).
Proof.
  intro test. apply final_check_suffices. intros prior n.
  unfold gate. rewrite Nat.eqb_refl. destruct (test n); congruence.
Qed.

Lemma accepted_trace : forall test n, test n = true ->
  closed (with_test test) (trace n) /\ at_answer (with_test test) (trace n) n.
Proof.
  intros test n A.
  unfold closed, at_answer, with_test, execute, trace.
  cbv. rewrite A. split; reflexivity.
Qed.

Theorem possible_iff_gate : forall test n,
  possible (with_test test) n <-> test n = true.
Proof.
  intros test n. split.
  - apply (safe_output _ _ n (gate_safe test)).
  - intro H. exists (trace n). exact (accepted_trace test n H).
Qed.

(* A closed run is only as informative as its rule. This input is a
   counterexample to unconditional soundness for arbitrary rules. *)
Theorem permissive_accepts_zero :
  possible (with_test (fun _ => true)) 0 /\ ~ target 0.
Proof.
  split; [apply possible_iff_gate; reflexivity | change (~ (0 > 5)); lia].
Qed.

Theorem witness_iff : forall P test,
  fits (witness_role P) (with_test test) <->
  ((forall n, test n = true -> P n) /\ exists n, test n = true).
Proof.
  intros P test. split.
  - intros [S [es C]]. split.
    + intros n H. apply (safe_output _ _ n S). apply possible_iff_gate. exact H.
    + destruct (S es C) as [n [N _]]. exists n. apply possible_iff_gate.
      exists es. split; assumption.
  - intros [H [n A]]. split.
    + intros es C. destruct (gate_safe test es C) as [k [N K]].
      exists k. split; auto.
    + exists (trace n). exact (proj1 (accepted_trace test n A)).
Qed.

Theorem coverage_iff : forall P test,
  fits (coverage_role P) (with_test test) <->
  (forall n, test n = true <-> P n).
Proof.
  intros P test. split.
  - intros [S C] n. rewrite <- possible_iff_gate. split; [apply (safe_output _ _ n S)|apply C].
  - intro H. split.
    + intros es C. destruct (gate_safe test es C) as [k [N K]].
      exists k. split; [exact N | apply H; exact K].
    + intros n Pn. apply possible_iff_gate. apply H. exact Pn.
Qed.

Definition above (cut : nat) := with_test (Nat.ltb cut).
Theorem witness_threshold : forall cut,
  fits (witness_role target) (above cut) <-> 5 <= cut.
Proof.
  intro cut. unfold above. rewrite witness_iff.
  change (((forall n, (cut <? n) = true -> n > 5) /\ exists n, (cut <? n) = true) <-> 5 <= cut).
  split.
  - intros [H _]. specialize (H (S cut) (proj2 (Nat.ltb_lt _ _) (Nat.lt_succ_diag_r cut))). lia.
  - intro H. split.
    + intros n A. apply Nat.ltb_lt in A. lia.
    + exists (S cut). apply Nat.ltb_lt. lia.
Qed.
Theorem coverage_threshold : forall cut,
  fits (coverage_role target) (above cut) <-> cut = 5.
Proof.
  intro cut. unfold above. rewrite coverage_iff.
  change ((forall n, (cut <? n) = true <-> n > 5) <-> cut = 5).
  split.
  - intro H. pose proof (H 6) as A. pose proof (H (S cut)) as B.
    rewrite Nat.ltb_lt in A,B. lia.
  - intros -> n. rewrite Nat.ltb_lt. lia.
Qed.
Theorem different_roles_same_machine :
  fits (witness_role target) (above 6) /\
  ~ fits (coverage_role target) (above 6) /\
  possible (above 6) 7 /\ ~ possible (above 6) 6 /\
  fits (coverage_role target) (above 5) /\
  ~ fits (witness_role target) (above 4).
Proof.
  unfold above at 3 4.
  rewrite !witness_threshold, !coverage_threshold, !possible_iff_gate.
  repeat split; try reflexivity; try discriminate; lia.
Qed.

Print Assumptions final_check_suffices.
Print Assumptions safe_output.
Print Assumptions silent_process.
Print Assumptions gate_safe.
Print Assumptions accepted_trace.
Print Assumptions possible_iff_gate.
Print Assumptions permissive_accepts_zero.
Print Assumptions witness_iff.
Print Assumptions coverage_iff.
Print Assumptions witness_threshold.
Print Assumptions coverage_threshold.
Print Assumptions different_roles_same_machine.
