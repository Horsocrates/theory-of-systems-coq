(* Приёмка C2. Собирается, только если в StageProcess.v стоят ровно эти утверждения,
   а определения совпадают с каркасом. Файл не менять: расхождение — вопрос C2-N.
   coqc -q -Q C:/Users/abary/tos-audit-build/src ToS StageProcess.v
   coqc -q -Q C:/Users/abary/tos-audit-build/src ToS Priemka.v *)
From Stdlib Require Import List Arith Lia Bool Relations.
Import ListNotations.
From ToS Require Import TheoryOfSystems_Core_ERR.
From ToS Require Import foundation.ReasoningConstitution.
Require Import StageProcess.

(* Определения каркаса: каждое сверяется с определением файла *)
Module Skeleton.
Section StageTable.
  Variable last : nat.                                 (* the last stage; the table has rows 0..last *)
  Variable tk : nat -> list nat.                       (* what a stage takes *)
  Variable ret : nat -> list nat.                      (* where a record of a stage may send the work back *)
  Variable Rec : Type.
  Variable B : Budgets.
  Variable rule : nat -> list (nat * option Rec) -> Rec -> Verdict.

  (** The conditions on the table: premises of theorems, only where needed. *)
  Definition grounds_earlier : Prop := forall k j, k <= last -> In j (tk k) -> j < k.
  Definition returns_go_earlier : Prop := forall k j, k <= last -> In j (ret k) -> j < k.
  Definition returns_stay_inside : Prop := forall k j, k <= last -> In j (ret k) -> j <= last.

  Definition stage_view (recs : list Rec) (k : nat) : list (nat * option Rec) :=
    map (fun j => (j, nth_error recs j)) (tk k).

  Definition stage_return_allowed (k to : nat) (why : list nat) : bool :=
    existsb (Nat.eqb to) (ret k) && nonempty why.

  Definition stage_accept (s : PassState Rec) (r : Rec) : PassState Rec :=
    mkPass Rec (S (ps_at Rec s)) (ps_recs Rec s ++ [r]) 0 (ps_returns Rec s)
      (ps_ledger Rec s ++ [(ps_at Rec s, r)])
      (if ps_at Rec s =? last then PassClosed else PassOpen).

  Definition stage_judge (s : PassState Rec) (r : Rec) : PassState Rec :=
    match rule (ps_at Rec s) (stage_view (ps_recs Rec s) (ps_at Rec s)) r with
    | VBlock => spend_round Rec B s
    | VAccept => stage_accept s r
    | VReturn to why =>
        if stage_return_allowed (ps_at Rec s) to why
        then if ps_returns Rec s <? returns_per_pass B
             then go_back Rec s to (S (ps_returns Rec s))
             else set_status Rec s (PassStopped (ReturnsExhausted (ps_at Rec s) to))
        else spend_round Rec B s
    end.

  Definition stage_step (s : PassState Rec) (e : PassEvent Rec) : PassState Rec :=
    match e with
    | ERecord _ r over =>
        match ps_status Rec s with
        | PassOpen => after_budget Rec (stage_judge s r) over
        | _ => s
        end
    | EOperator _ to why =>
        if operator_may Rec s to && nonempty why
        then go_back Rec s to (ps_returns Rec s) else s
    end.

  Definition stage_run (s : PassState Rec) (es : list (PassEvent Rec)) : PassState Rec :=
    fold_left stage_step es s.

  Definition stage_work_left (s : PassState Rec) : nat :=
    (returns_per_pass B - ps_returns Rec s) * ((last + 2) * S (rounds_per_step B))
    + (S last - ps_at Rec s) * S (rounds_per_step B)
    + (rounds_per_step B - ps_round Rec s).

  Definition StageInv (s : PassState Rec) : Prop :=
    length (ps_recs Rec s) = ps_at Rec s /\
    (ps_status Rec s = PassOpen -> ps_at Rec s <= last) /\
    (ps_status Rec s = PassClosed -> ps_at Rec s = S last) /\
    (forall w, ps_status Rec s = PassStopped w ->
       stop_step w = ps_at Rec s /\ ps_at Rec s <= last) /\
    (forall j r, nth_error (ps_recs Rec s) j = Some r ->
       rule j (stage_view (ps_recs Rec s) j) r = VAccept) /\
    (forall j r, nth_error (ps_recs Rec s) j = Some r -> In (j, r) (ps_ledger Rec s)) /\
    ps_returns Rec s <= returns_per_pass B.
End StageTable.

(** The table of the audit: 0 read, 1 compare, 2 hand over, 3 accept. *)
Definition audit_takes (k : nat) : list nat :=
  match k with 1 => [0] | 2 => [0; 1] | 3 => [0; 1; 2] | _ => [] end.
Definition audit_returns (k : nat) : list nat :=
  match k with 3 => [0; 1; 2] | _ => [] end.
(** An example rule: at acceptance [false] sends the work back to the comparison. *)
Definition audit_rule (k : nat) (_ : list (nat * option bool)) (r : bool) : Verdict :=
  match k, r with 3, false => VReturn 1 [0] | _, _ => VAccept end.
End Skeleton.
Goal @StageProcess.grounds_earlier = @Skeleton.grounds_earlier. Proof. reflexivity. Qed.
Goal @StageProcess.returns_go_earlier = @Skeleton.returns_go_earlier. Proof. reflexivity. Qed.
Goal @StageProcess.returns_stay_inside = @Skeleton.returns_stay_inside. Proof. reflexivity. Qed.
Goal @StageProcess.stage_view = @Skeleton.stage_view. Proof. reflexivity. Qed.
Goal @StageProcess.stage_return_allowed = @Skeleton.stage_return_allowed. Proof. reflexivity. Qed.
Goal @StageProcess.stage_accept = @Skeleton.stage_accept. Proof. reflexivity. Qed.
Goal @StageProcess.stage_judge = @Skeleton.stage_judge. Proof. reflexivity. Qed.
Goal @StageProcess.stage_step = @Skeleton.stage_step. Proof. reflexivity. Qed.
Goal @StageProcess.stage_run = @Skeleton.stage_run. Proof. reflexivity. Qed.
Goal @StageProcess.stage_work_left = @Skeleton.stage_work_left. Proof. reflexivity. Qed.
Goal @StageProcess.StageInv = @Skeleton.StageInv. Proof. reflexivity. Qed.
Goal @StageProcess.audit_takes = @Skeleton.audit_takes. Proof. reflexivity. Qed.
Goal @StageProcess.audit_returns = @Skeleton.audit_returns. Proof. reflexivity. Qed.
Goal @StageProcess.audit_rule = @Skeleton.audit_rule. Proof. reflexivity. Qed.

(* Утверждения *)
Goal
  forall last tk ret Rec B rule, grounds_earlier last tk -> returns_go_earlier last ret ->
    forall es, StageInv last tk Rec B rule (stage_run last tk ret Rec B rule (start Rec) es).
Proof. exact stage_every_run_kept. Qed.

Goal
  forall last tk ret Rec B rule, grounds_earlier last tk -> returns_go_earlier last ret ->
    forall s e, StageInv last tk Rec B rule s -> StageInv last tk Rec B rule (stage_step last tk
    ret Rec B rule s e).
Proof. exact stage_step_keeps. Qed.

Goal
  forall last tk Rec B rule s, StageInv last tk Rec B rule s -> forall k, k < ps_at Rec s ->
    exists r, nth_error (ps_recs Rec s) k = Some r /\ rule k (stage_view tk Rec (ps_recs Rec s)
    k) r = VAccept.
Proof. exact stage_no_skip. Qed.

Goal
  forall last tk ret Rec B rule, returns_go_earlier last ret -> forall s e, StageInv last tk Rec
    B rule s -> ps_at Rec (stage_step last tk ret Rec B rule s e) <= S (ps_at Rec s).
Proof. exact stage_pointer_moves_by_one. Qed.

Goal
  forall last tk ret Rec B rule, returns_go_earlier last ret -> forall s e, StageInv last tk Rec
    B rule s -> ps_at Rec (stage_step last tk ret Rec B rule s e) = S (ps_at Rec s) -> exists r
    o, e = ERecord Rec r o /\ rule (ps_at Rec s) (stage_view tk Rec (ps_recs Rec s) (ps_at Rec
    s)) r = VAccept.
Proof. exact stage_ahead_only_by_acceptance. Qed.

Goal
  forall last tk ret Rec B rule s e, ps_at Rec (stage_step last tk ret Rec B rule s e) < ps_at
    Rec s -> (exists r o to why, e = ERecord Rec r o /\ rule (ps_at Rec s) (stage_view tk Rec
    (ps_recs Rec s) (ps_at Rec s)) r = VReturn to why /\ In to (ret (ps_at Rec s)) /\ why <> []
    /\ ps_at Rec (stage_step last tk ret Rec B rule s e) = to) \/ (exists to why, e = EOperator
    Rec to why /\ why <> [] /\ ps_at Rec (stage_step last tk ret Rec B rule s e) = to).
Proof. exact stage_back_moves_are_returns. Qed.

Goal
  forall last tk ret Rec B rule s to, stage_step last tk ret Rec B rule s (EOperator Rec to [])
    = s.
Proof. exact stage_return_without_reason_refused. Qed.

Goal
  forall last tk ret Rec B rule s r o to why, ps_status Rec s = PassOpen -> rule (ps_at Rec s)
    (stage_view tk Rec (ps_recs Rec s) (ps_at Rec s)) r = VReturn to why -> stage_return_allowed
    ret (ps_at Rec s) to why = false -> ps_at Rec (stage_step last tk ret Rec B rule s (ERecord
    Rec r o)) = ps_at Rec s.
Proof. exact stage_return_outside_table_blocked. Qed.

Goal
  forall last tk ret Rec B rule, returns_stay_inside last ret -> forall es s, ps_at Rec s <=
    last -> ps_status Rec s = PassOpen -> forallb (is_record Rec) es = true -> stage_work_left
    last Rec B s < length es -> ps_status Rec (stage_run last tk ret Rec B rule s es) <>
    PassOpen.
Proof. exact stage_run_ends. Qed.

Goal
  forall last tk Rec B rule s, StageInv last tk Rec B rule s -> ps_status Rec s <> PassOpen ->
    (ps_status Rec s = PassClosed /\ ps_at Rec s = S last) \/ (exists w, ps_status Rec s =
    PassStopped w /\ stop_step w = ps_at Rec s /\ ps_at Rec s <= last).
Proof. exact stage_run_ends_named. Qed.

Goal
  forall last Rec B, stage_work_left last Rec B (start Rec) = returns_per_pass B * ((last + 2) *
    S (rounds_per_step B)) + S last * S (rounds_per_step B) + rounds_per_step B.
Proof. exact stage_start_work_left. Qed.

Goal
  forall last tk Rec B rule s, StageInv last tk Rec B rule s -> ps_status Rec s = PassClosed ->
    forall k, k <= last -> exists r, nth_error (ps_recs Rec s) k = Some r /\ rule k (stage_view
    tk Rec (ps_recs Rec s) k) r = VAccept.
Proof. exact stage_result_rests_on_grounds. Qed.

Goal
  forall last tk ret Rec B rule s r1 r2 o, rule (ps_at Rec s) (stage_view tk Rec (ps_recs Rec s)
    (ps_at Rec s)) r1 = rule (ps_at Rec s) (stage_view tk Rec (ps_recs Rec s) (ps_at Rec s)) r2
    -> status_part Rec (stage_step last tk ret Rec B rule s (ERecord Rec r1 o)) = status_part
    Rec (stage_step last tk ret Rec B rule s (ERecord Rec r2 o)).
Proof. exact stage_status_is_rule_of_record. Qed.

Goal
  forall last tk ret Rec B rule s e j, StageInv last tk Rec B rule s -> j < ps_at Rec s -> j <
    ps_at Rec (stage_step last tk ret Rec B rule s e) -> nth_error (ps_recs Rec (stage_step last
    tk ret Rec B rule s e)) j = nth_error (ps_recs Rec s) j.
Proof. exact stage_accepted_kept_unless_return. Qed.

Goal
  forall last tk ret Rec B rule s e, exists l, ps_ledger Rec (stage_step last tk ret Rec B rule
    s e) = ps_ledger Rec s ++ l.
Proof. exact stage_ledger_only_appended. Qed.

Goal
  forall last tk, grounds_earlier last tk -> OrderedDependence {k : nat | k <= last} (fun a b =>
    In (proj1_sig a) (tk (proj1_sig b))).
Proof. exact stage_table_is_ordered. Qed.

Goal
  forall last ret, returns_go_earlier last ret -> returns_stay_inside last ret.
Proof. exact earlier_returns_stay_inside. Qed.

Goal
  grounds_earlier answer_step takes.
Proof. exact pass_table_grounds. Qed.

Goal
  returns_go_earlier answer_step returns_by_record.
Proof. exact pass_table_returns. Qed.

Goal
  forall Rec B rule s e, stage_step answer_step takes returns_by_record Rec B rule s e = kstep
    Rec B rule s e.
Proof. exact pass_step_is_stage_step. Qed.

Goal
  forall Rec B rule es s, stage_run answer_step takes returns_by_record Rec B rule s es = run
    Rec B rule s es.
Proof. exact pass_run_is_stage_run. Qed.

Goal
  forall Rec B rule s, StageInv answer_step takes Rec B rule s <-> Inv Rec B rule s.
Proof. exact pass_inv_is_stage_inv. Qed.

Goal
  forall Rec B s, stage_work_left answer_step Rec B s = work_left Rec B s.
Proof. exact pass_work_is_stage_work. Qed.

Goal
  exists last ret (rule : nat -> list (nat * option bool) -> bool -> Verdict) es,
    returns_stay_inside last ret /\ let s := stage_run last (fun _ => []) ret bool table_budgets
    rule (start bool) es in ps_status bool s = PassClosed /\ exists k, k <= last /\ nth_error
    (ps_recs bool s) k = None.
Proof. exact forward_return_loses_a_ground. Qed.

Goal
  exists last tk (rule : nat -> list (nat * option bool) -> bool -> Verdict) es, let s :=
    stage_run last tk (fun _ => []) bool table_budgets rule (start bool) es in ps_status bool s
    = PassClosed /\ exists k r, k <= last /\ nth_error (ps_recs bool s) k = Some r /\ rule k
    (stage_view tk bool (ps_recs bool s) k) r <> VAccept.
Proof. exact late_ground_breaks_acceptance. Qed.

Goal
  exists last ret (rule : nat -> list (nat * option bool) -> bool -> Verdict), forall n,
    ps_status bool (stage_run last (fun _ => []) ret bool table_budgets rule (start bool)
    (repeat (ERecord bool true false) n)) = PassOpen.
Proof. exact outside_return_never_ends. Qed.

Goal
  forall Rec B rule r, rule 0 [] r = VAccept -> let s := stage_run 0 (fun _ => []) (fun _ => [])
    Rec B rule (start Rec) [ERecord Rec r false] in ps_status Rec s = PassClosed /\ ps_ledger
    Rec s = [(0, r)].
Proof. exact one_stage_closes. Qed.

Goal
  grounds_earlier 3 audit_takes /\ returns_go_earlier 3 audit_returns.
Proof. exact audit_table_fits. Qed.

Goal
  forall k to, In to (audit_returns k) -> k = 3 /\ to < 3.
Proof. exact audit_only_acceptance_returns. Qed.

Goal
  forall Rec, stage_work_left 3 Rec table_budgets (start Rec) = 119.
Proof. exact audit_start_work. Qed.

Goal
  let s := stage_run 3 audit_takes audit_returns bool table_budgets audit_rule (start bool) (map
    (fun r => ERecord bool r false) [true; true; true; false; true; true; true]) in ps_status
    bool s = PassClosed /\ ps_returns bool s = 1 /\ map fst (ps_ledger bool s) = [0; 1; 2; 1; 2;
    3].
Proof. exact audit_return_and_close. Qed.

(* Цена *)
Print Assumptions stage_every_run_kept.
Print Assumptions stage_step_keeps.
Print Assumptions stage_no_skip.
Print Assumptions stage_pointer_moves_by_one.
Print Assumptions stage_ahead_only_by_acceptance.
Print Assumptions stage_back_moves_are_returns.
Print Assumptions stage_return_without_reason_refused.
Print Assumptions stage_return_outside_table_blocked.
Print Assumptions stage_run_ends.
Print Assumptions stage_run_ends_named.
Print Assumptions stage_start_work_left.
Print Assumptions stage_result_rests_on_grounds.
Print Assumptions stage_status_is_rule_of_record.
Print Assumptions stage_accepted_kept_unless_return.
Print Assumptions stage_ledger_only_appended.
Print Assumptions stage_table_is_ordered.
Print Assumptions earlier_returns_stay_inside.
Print Assumptions pass_table_grounds.
Print Assumptions pass_table_returns.
Print Assumptions pass_step_is_stage_step.
Print Assumptions pass_run_is_stage_run.
Print Assumptions pass_inv_is_stage_inv.
Print Assumptions pass_work_is_stage_work.
Print Assumptions forward_return_loses_a_ground.
Print Assumptions late_ground_breaks_acceptance.
Print Assumptions outside_return_never_ends.
Print Assumptions one_stage_closes.
Print Assumptions audit_table_fits.
Print Assumptions audit_only_acceptance_returns.
Print Assumptions audit_start_work.
Print Assumptions audit_return_and_close.
