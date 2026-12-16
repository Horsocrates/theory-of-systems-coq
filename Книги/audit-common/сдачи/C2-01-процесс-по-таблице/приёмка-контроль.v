(* Контроль приёмки C2-01, написан отдельно от сдачи и от Priemka.v *)
From Stdlib Require Import List Arith Lia Bool.
Import ListNotations.
From ToS Require Import TheoryOfSystems_Core_ERR.
From ToS Require Import foundation.ReasoningConstitution.
From ToS Require Import foundation.StageProcess.

(* 1. Прежние теоремы о проходе рассуждения — случаи общих. *)
Theorem old_every_pass_well_kept : forall Rec B rule es, Inv Rec B rule (run Rec B rule (start Rec) es).
Proof.
  intros. rewrite <- pass_run_is_stage_run. apply pass_inv_is_stage_inv.
  exact (stage_every_run_kept _ _ _ _ _ _ pass_table_grounds pass_table_returns es).
Qed.
Theorem old_pass_ends : forall Rec B rule es s, Inv Rec B rule s -> ps_status Rec s = PassOpen ->
  forallb (is_record Rec) es = true -> work_left Rec B s < length es ->
  ps_status Rec (run Rec B rule s es) <> PassOpen.
Proof.
  intros Rec B rule es s HI Ho Hr Hl. rewrite <- pass_run_is_stage_run.
  apply stage_run_ends; try assumption.
  - apply earlier_returns_stay_inside. exact pass_table_returns.
  - destruct HI as (_ & Hop & _). exact (Hop Ho).
Qed.

(* 2. Таблица аудита: при любом правиле и любых записях 120 подач хватает. *)
Theorem audit_ends : forall Rec rule (es : list (PassEvent Rec)),
  forallb (is_record Rec) es = true -> length es = 120 ->
  ps_status Rec (stage_run 3 audit_takes audit_returns Rec table_budgets rule (start Rec) es) <> PassOpen.
Proof.
  intros Rec rule es Hr Hl. apply stage_run_ends; [|simpl; lia|reflexivity|exact Hr|].
  - apply earlier_returns_stay_inside. exact (proj2 audit_table_fits).
  - rewrite audit_start_work, Hl. lia.
Qed.

(* 3. Граница 3 шапки верна: возвраты человека могут держать процесс открытым сколько угодно. *)
Definition yes (k : nat) (_ : list (nat * option bool)) (_ : bool) : Verdict := VAccept.
Fixpoint loop (n : nat) : list (PassEvent bool) :=
  match n with 0 => [] | S m => ERecord bool true false :: EOperator bool 0 [0] :: loop m end.
Theorem operator_not_bounded : forall n s, ps_at bool s = 0 -> ps_recs bool s = [] -> ps_status bool s = PassOpen ->
  ps_status bool (stage_run 3 audit_takes audit_returns bool table_budgets yes s (loop n)) = PassOpen.
Proof.
  induction n as [|n IH]; intros s Ha Hr Ho; [exact Ho|].
  destruct s as [a rs rd rt lg st]; simpl in Ha, Hr, Ho; subst a rs st.
  simpl. apply IH; reflexivity.
Qed.

(* 4. Ослабленное условие строго слабее. *)
Theorem strictly_weaker : exists last ret, returns_stay_inside last ret /\ ~ returns_go_earlier last ret.
Proof.
  exists 1, (fun k => match k with 0 => [1] | _ => [] end). split.
  - intros [|[|k]] j Hk Hj; simpl in Hj; [destruct Hj as [<-|[]]; lia | contradiction | lia].
  - intro H. specialize (H 0 1 (Nat.le_0_l _) (or_introl eq_refl)). lia.
Qed.
Print Assumptions old_every_pass_well_kept. Print Assumptions old_pass_ends. Print Assumptions audit_ends.
Print Assumptions operator_not_bounded. Print Assumptions strictly_weaker.
