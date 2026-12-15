(* Step 4. The input is a finite list of comparable, completed plays.
   A play without the target error is not a claim that no goal occurred.
   The endpoint and unit here are goals conceded on this particular chance.
   Neither causal attribution nor predictive calibration follows from counts. *)
From Stdlib Require Import List Bool Lia QArith PeanoNat.
From ToS.physics Require Decoherence.
Import ListNotations.
Open Scope nat_scope.

Module ErrorPrice.
  Inductive Outcome := Saved | Missed | Goal.
  Inductive Play := NoSuchError | AfterError (result : Outcome).

  Definition price (o : Outcome) : nat :=
    match o with Saved | Missed => 0 | Goal => 1 end.

  Definition error (p : Play) :=
    match p with NoSuchError => false | AfterError _ => true end.
  Definition scenario (o : Outcome) (p : Play) :=
    match o, p with
    | Saved, AfterError Saved | Missed, AfterError Missed | Goal, AfterError Goal => true
    | _, _ => false
    end.

  Definition errors := Decoherence.count_true error.
  Definition cases (o : Outcome) := Decoherence.count_true (scenario o).

  Theorem scenario_partition : forall h,
    cases Saved h + cases Missed h + cases Goal h = errors h.
  Proof.
    unfold cases, errors, Decoherence.count_true.
    induction h as [|[|[]] h IH]; simpl in *; lia.
  Qed.

  (* In particular, actual price is not the number of mistakes. *)
  Definition total_loss (h : list Play) :=
    fold_right (fun p n => match p with
      | NoSuchError => n | AfterError o => price o + n end) 0 h.

  Theorem realized_total : forall h, total_loss h = cases Goal h.
  Proof.
    unfold total_loss, cases, Decoherence.count_true.
    induction h as [|[|[]] h IH]; simpl in *; lia.
  Qed.

  (* None: no relevant observations. Some 0: observed, no successes. *)
  Definition share (k n : nat) : option Q :=
    match n with
    | 0 => None
    | S m => Some (inject_Z (Z.of_nat k) / inject_Z (Z.of_nat (S m)))%Q
    end.
  Definition error_rate h := share (errors h) (length h).
  Definition given_error o h := share (cases o h) (errors h).
  Definition per_play o h := share (cases o h) (length h).

  Lemma share_bounded : forall k n q,
    k <= n -> share k n = Some q -> (0 <= q /\ q <= 1)%Q.
  Proof.
    intros k [|n] q B E; [discriminate|].
    unfold share in E. injection E as E. subst q.
    assert (P : (0 < inject_Z (Z.of_nat (S n)))%Q).
    { unfold Qlt, inject_Z. simpl. lia. }
    split.
    - apply Qle_shift_div_l; [exact P|]. rewrite Qmult_0_l.
      unfold Qle, inject_Z. simpl. lia.
    - apply Qle_shift_div_r; [exact P|]. rewrite Qmult_1_l.
      unfold Qle, inject_Z. simpl. lia.
  Qed.

  Theorem historical_share_bounded : forall o h q,
    given_error o h = Some q -> (0 <= q /\ q <= 1)%Q.
  Proof.
    intros o h q E. eapply share_bounded; [|exact E].
    apply Decoherence.count_true_subset. intros [|x] H; [destruct o; discriminate|reflexivity].
  Qed.

  Theorem no_estimate_iff : forall o h,
    given_error o h = None <-> errors h = 0.
  Proof. intros o h. unfold given_error. destruct (errors h); simpl; intuition congruence. Qed.

  (* Finite-sample identity. Independence of the two events is not assumed. *)
  Theorem two_denominators : forall o h r s,
    error_rate h = Some r -> given_error o h = Some s ->
    exists t, per_play o h = Some t /\ (t == r * s)%Q.
  Proof.
    intros o h r s R S. unfold error_rate, given_error, per_play in *.
    destruct (length h) as [|n]; [discriminate|].
    destruct (errors h) as [|m]; [discriminate|].
    unfold share in R, S. injection R as R. injection S as S. subst r s.
    eexists. split; [reflexivity|].
    fold (Z.of_nat (Datatypes.S n)) (Z.of_nat (Datatypes.S m)).
    field; unfold Qeq, inject_Z; simpl; intuition discriminate.
  Qed.

  (* All three continuations of each history are allowed in this example. *)
  Lemma next_realized_price : forall h o,
    total_loss (h ++ [AfterError o]) = total_loss h + price o.
  Proof.
    induction h as [|[|x] h IH]; intro o; [destruct o; reflexivity|apply IH|].
    change (price x + total_loss (h ++ [AfterError o]) = price x + total_loss h + price o).
    rewrite IH. lia.
  Qed.

  Theorem history_does_not_fix_price : forall h,
    ~ exists k : nat, forall o, total_loss (h ++ [AfterError o]) = total_loss h + k.
  Proof.
    intros h [k F]. pose proof (F Saved) as X. pose proof (F Goal) as Y.
    rewrite next_realized_price in X, Y. cbn [price] in X, Y. lia.
  Qed.

  Definition sample := repeat NoSuchError 90 ++ repeat (AfterError Saved) 5 ++
    repeat (AfterError Missed) 3 ++ repeat (AfterError Goal) 2.

  Example worked_example :
    error_rate sample = Some (10 / 100)%Q /\
    given_error Saved sample = Some (5 / 10)%Q /\
    given_error Missed sample = Some (3 / 10)%Q /\
    given_error Goal sample = Some (2 / 10)%Q /\
    per_play Goal sample = Some (2 / 100)%Q /\ total_loss sample = 2.
  Proof. repeat split. Qed.

  Example no_error_vs_successful_recovery :
    given_error Goal [NoSuchError] = None /\
    given_error Goal [AfterError Saved] = Some 0%Q /\
    error_rate [AfterError Saved] = Some 1%Q /\ total_loss [AfterError Saved] = 0.
  Proof. repeat split. Qed.
End ErrorPrice.

(* The same local change can have different consequences for the team.
   Compare the standing score with the final score after a last-play goal.
   No further play is modelled. The rules below are illustrative. *)
Module ErrorImpact.
  Inductive Result := Win | Draw | Loss.
  Definition result (scored conceded : nat) :=
    match Nat.compare scored conceded with
    | Gt => Win | Eq => Draw | Lt => Loss
    end.
  Definition points (r : Result) :=
    match r with Win => 3 | Draw => 1 | Loss => 0 end.
  Definition advances (cut prior : nat) (r : Result) :=
    Nat.leb cut (prior + points r).

  (* Keep the units separate: goals conceded, points lost and loss of
     qualification. The last two depend on the comparison score. *)
  Definition effects (cut prior scored conceded : nat) (o : ErrorPrice.Outcome) :=
    let cost := ErrorPrice.price o in
    let before := result scored conceded in
    let after := result scored (conceded + cost) in
    (cost, points before - points after,
     advances cut prior before && negb (advances cut prior after)).

  Theorem no_goal_no_change : forall cut prior scored conceded o,
    ErrorPrice.price o = 0 ->
    effects cut prior scored conceded o = (0, 0, false).
  Proof.
    intros cut prior scored conceded o H. unfold effects.
    rewrite H, Nat.add_0_r, Nat.sub_diag, andb_negb_r. reflexivity.
  Qed.

  (* The last goal against a tied team costs its place exactly when the
     point for a draw was necessary and sufficient for qualification. *)
  Theorem decisive_draw_iff : forall cut prior n,
    effects cut prior n n ErrorPrice.Goal = (1, 1, true) <->
    cut = prior + 1.
  Proof.
    intros cut prior n.
    assert (R : result n n = Draw) by (unfold result; rewrite Nat.compare_refl; reflexivity).
    assert (D : result n (n + 1) = Loss).
    { unfold result. rewrite (proj2 (Nat.compare_lt_iff n (n + 1)) (ltac:(lia))). reflexivity. }
    unfold effects. cbn [ErrorPrice.price]. rewrite R, D.
    unfold advances. cbn [points].
    destruct (Nat.leb_spec0 cut (prior + 1));
      destruct (Nat.leb_spec0 cut (prior + 0)); simpl; split; intro H;
      try discriminate; try reflexivity; lia.
  Qed.

  Example same_local_price :
    effects 6 5 5 0 ErrorPrice.Goal = (1, 0, false) /\
    effects 6 6 0 0 ErrorPrice.Goal = (1, 1, false) /\
    effects 6 5 0 0 ErrorPrice.Goal = (1, 1, true).
  Proof. repeat split. Qed.

  (* If the rule uses only W/D/L, a 5-0 win and a 5-1 win have the
     same effect with fixed prior data. A rule requiring a margin of
     five goals needs strictly more information than W/D/L. *)
  Definition margin_five (scored conceded : nat) := Nat.leb (conceded + 5) scored.

  Theorem result_alone_insufficient :
    ~ exists decide : Result -> bool, forall scored conceded,
       decide (result scored conceded) = margin_five scored conceded.
  Proof.
    intros [decide H]. pose proof (H 5 0) as X. pose proof (H 5 1) as Y.
    change (decide Win = true) in X. change (decide Win = false) in Y. congruence.
  Qed.
End ErrorImpact.

Print Assumptions ErrorPrice.scenario_partition.
Print Assumptions ErrorPrice.realized_total.
Print Assumptions ErrorPrice.share_bounded.
Print Assumptions ErrorPrice.historical_share_bounded.
Print Assumptions ErrorPrice.no_estimate_iff.
Print Assumptions ErrorPrice.two_denominators.
Print Assumptions ErrorPrice.next_realized_price.
Print Assumptions ErrorPrice.history_does_not_fix_price.
Print Assumptions ErrorPrice.worked_example.
Print Assumptions ErrorPrice.no_error_vs_successful_recovery.
Print Assumptions ErrorImpact.no_goal_no_change.
Print Assumptions ErrorImpact.decisive_draw_iff.
Print Assumptions ErrorImpact.same_local_price.
Print Assumptions ErrorImpact.result_alone_insufficient.
