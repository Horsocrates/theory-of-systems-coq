(* Контроль Fable к C3-01. Сборка: coqc -q -Q <сборка>/src ToS приёмка-контроль.v *)
From Stdlib Require Import List Arith Lia.
Import ListNotations.
From ToS Require Import foundation.ReasoningConstitution.
From ToS Require Import foundation.StageProcess.
From ToS Require Import foundation.GroundedReturn.

(* Прежний возврат «шаг и всё после него» и возврат по основаниям дают одно
   ровно тогда, когда каждый следующий этап опирается на пересматриваемый. *)
Theorem tail_agrees_exactly : forall last tk, grounds_earlier last tk -> forall j, j <= last ->
  (forall k, k <= last -> (stands [] (table_grounds last tk) [j] k <-> k < j)) <->
  (forall k, j <= k -> k <= last -> rests_on (table_grounds last tk) k j).
Proof.
  intros last tk E j J. split.
  - intros H k L K. destruct (stands_or_not [] (table_grounds last tk) [j] k) as [S|S].
    + apply H in S; lia.
    + destruct (revised_rests_on_a_doubted [] (table_grounds last tk) [j] k) as (y & [<-|[]] & R); [|exact R].
      split; [exact (table_stage_stands last tk E k K) | exact S].
  - intros H k K. rewrite (table_return_keeps_exactly last tk E j k K). split.
    + intro N. destruct (Nat.lt_ge_cases k j) as [L|L]; [exact L|]. destruct (N (H k L K)).
    + intros L R.
      assert (X : revised [] (table_grounds last tk) [j] k).
      { split; [exact (table_stage_stands last tk E k K)|].
        intro S. apply (table_return_keeps_exactly last tk E j k K) in S. exact (S R). }
      pose proof (tail_return_misses_nothing last tk E j k X). lia.
Qed.

(* На таблице аудита оба возврата совпадают для каждого этапа. *)
Theorem audit_returns_agree : forall j k, j <= 3 -> k <= 3 ->
  (stands [] (table_grounds 3 audit_takes) [j] k <-> k < j).
Proof.
  intros j k J K. rewrite stands_decided, <- memb_true_iff.
  rewrite <- Nat.ltb_lt. apply Bool.eq_iff_eq_true.
  do 4 (destruct j as [|j]; [do 4 (destruct k as [|k]; [vm_compute; reflexivity|]); lia|]). lia.
Qed.

(* Граница «кругов не больше числа оснований» точна: здесь меньше не хватает. *)
Definition chain := [mkGround [2] 3; mkGround [1] 2; mkGround [0] 1].
Theorem bound_is_reached :
  In 3 (standing [0] chain [] 3) /\ ~ In 3 (standing [0] chain [] 2).
Proof. split; [vm_compute; tauto|]. rewrite <- memb_true_iff. vm_compute. discriminate. Qed.

(* Основание без посылок тоже начинает: список given для этого не нужен. *)
Theorem empty_ground_starts : stands [] [mkGround [] 5] [] 5.
Proof. apply stands_decided. vm_compute. tauto. Qed.

(* Круг, в который входит такое основание, уже обоснован. *)
Theorem circle_with_a_start :
  stands [] (mkGround [] 0 :: circle) [] 0 /\ stands [] (mkGround [] 0 :: circle) [] 1.
Proof. split; apply stands_decided; vm_compute; tauto. Qed.

Print Assumptions tail_agrees_exactly.
Print Assumptions audit_returns_agree.
Print Assumptions bound_is_reached.
Print Assumptions empty_ground_starts.
Print Assumptions circle_with_a_start.
