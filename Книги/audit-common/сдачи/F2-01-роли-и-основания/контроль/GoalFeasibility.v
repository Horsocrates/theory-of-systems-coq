(* Audit: a necessary condition for a design intended to deliver a
   mandatory result. The allowed runs and the objective must be supplied.
   No axiom identifies success on one run with sufficient justification. *)
From Stdlib Require Import Arith List Lia ZArith.
From ToS.ethics Require EthicsStatus.
From ToS.foundation Require ERRDynamics.
Require Purpose RoleWeight.
Import ListNotations.

Definition attainable {Run : Type} (allowed goal : Run -> Prop) :=
  exists r, allowed r /\ goal r.

Theorem unattainable_iff {Run : Type} (allowed goal : Run -> Prop) :
  ~ attainable allowed goal <-> forall r, allowed r -> ~ goal r.
Proof.
  split.
  - intros H r A G. apply H. now exists r.
  - intros H [r [A G]]. exact (H r A G).
Qed.

Module Trials.
  Import RoleWeight.Team.
  Module T := RoleWeight.TeamObjective.
  Module E := EthicsStatus.

  (* A legal score sheet and a score sheet obtainable with the available
     people are different requirements. The regulation imposes only the
     number of series and the number of plays in each. *)
  Definition legal (count cap : nat) (xs : list nat) :=
    length xs = count /\ Forall (fun x => x <= cap) xs.
  Definition available (xs : list nat) :=
    exists c k, feasible c k /\ T.trials c k = xs.
  Definition goal (threshold quota : nat) (xs : list nat) :=
    quota <= length (E.pool threshold xs).

  Theorem regulatory_bound : forall count cap threshold quota,
    attainable (legal count cap) (goal threshold quota) <->
    quota = 0 \/ (quota <= count /\ threshold <= cap).
  Proof.
    intros n cap q need. split.
    - intros [xs [[Len Bound] Enough]]. unfold goal in Enough.
      destruct need as [|k]; [now left|]. right. split.
      + rewrite <- Len. eapply Nat.le_trans; [exact Enough|].
        clear. unfold E.pool. induction xs as [|x xs IH]; [reflexivity|].
        cbn [filter]. destruct (E.passes q x); cbn [length]; lia.
      + assert (X : exists x, In x (E.pool q xs)).
        { destruct (E.pool q xs) as [|x rest]; [inversion Enough|].
          exists x. now left. }
        destruct X as [x H]. apply E.in_pool_iff in H as [I Pass].
        rewrite Forall_forall in Bound. exact (Nat.le_trans q x cap Pass (Bound x I)).
    - intros H. exists (repeat cap n). split.
      + split; [apply repeat_length|]. apply Forall_forall.
        intros x I. apply repeat_spec in I. now subst.
      + unfold goal. destruct H as [->|[N C]]; [apply Nat.le_0_l|].
        assert (P : E.passes q cap = true) by (apply E.passes_reflect; exact C).
        assert (F : E.pool q (repeat cap n) = repeat cap n).
        { clear N. unfold E.pool. induction n as [|n IH]; [reflexivity|].
          cbn [repeat filter]. now rewrite P, IH. }
        now rewrite F, repeat_length.
  Qed.

  Lemma available_is_legal : forall xs, available xs -> legal 2 10 xs.
  Proof.
    intros xs [c [k [F <-]]]. apply three_lineups in F.
    unfold legal. rewrite Forall_forall.
    destruct F as [[-> ->]|[[-> ->]|[-> ->]]]; cbn; intuition lia.
  Qed.

  Theorem roster_iff : forall q need,
    attainable available (goal q need) <->
    exists c k, T.meets_goal (T.passed q) need c k.
  Proof.
    intros q need. split.
    - intros [xs [[c [k [F <-]]] G]]. exists c, k. now split.
    - intros [c [k [F G]]]. exists (T.trials c k). split; [|exact G].
      exists c, k. now split.
  Qed.

  Example failed_but_attainable :
    available [7;9] /\ ~ goal 8 2 [7;9] /\ attainable available (goal 8 2).
  Proof.
    split; [exists B, A; split; [apply feasibility; intuition discriminate|reflexivity]|].
    split; [change (~ (2 <= 1)); lia|].
    exists [8;8]. split; [|exact (Nat.le_refl 2)].
    exists A, C. split; [apply feasibility; intuition discriminate|reflexivity].
  Qed.

  Example roster_limit :
    best (T.passed 9) B A /\ ~ attainable available (goal 9 2) /\
    attainable (legal 2 10) (goal 9 2).
  Proof.
    destruct T.unique_best_below_goal as [Bst [_ No]].
    split; [exact Bst|]. rewrite roster_iff, regulatory_bound. intuition lia.
  Qed.

  Example rules_limit :
    ~ attainable (legal 2 10) (goal 9 3) /\ ~ attainable available (goal 9 3).
  Proof.
    assert (H : ~ attainable (legal 2 10) (goal 9 3)) by
      (rewrite regulatory_bound; lia).
    split; [exact H|]. intros [xs [A G]]. apply H.
    exists xs. split; [now apply available_is_legal|exact G].
  Qed.
End Trials.

Module Development.
  (* A budget of at most n transitions. The first disjunct uses less
     of the budget. It does not introduce an idle move into the rules. *)
  Fixpoint within {State : Type} (step : State -> State -> Prop)
      (n : nat) (x : State) (goal : State -> Prop) : Prop :=
    match n with
    | 0 => goal x
    | S k => within step k x goal \/
             attainable (step x) (fun y => within step k y goal)
    end.

  Lemma extend_budget {State : Type} (step : State -> State -> Prop)
      (x : State) (goal : State -> Prop) : forall m n,
    m <= n -> within step m x goal -> within step n x goal.
  Proof. intros m n L H. induction L; [exact H|now left]. Qed.

  (* One and the same intermediate state must be reachable from here
     and still admit a continuation to the original goal. *)
  Theorem by_stages {State : Type} (step : State -> State -> Prop)
      (goal : State -> Prop) : forall m n x,
    within step (m + n) x goal <->
    within step m x (fun y => within step n y goal).
  Proof.
    induction m as [|m IH]; intros n x; [reflexivity|].
    cbn [Nat.add within]. rewrite IH. apply or_iff_compat_l.
    split; intros [y [M H]]; exists y; split; [exact M| |exact M|].
    - apply (proj1 (IH n y)), H.
    - apply (proj2 (IH n y)), H.
  Qed.

  (* Specialization to the project's deterministic ERR dynamics. *)
  Import ERRDynamics.
  Theorem along_trajectory {L} {Sys : TheoryOfSystems_Core_ERR.FunctionalSystem L}
      (f : InsideOperator Sys) (goal : TheoryOfSystems_Core_ERR.get_Elements Sys -> Prop) :
    forall n x, within (fun a b => b = evolve f a 1) n x goal <->
      exists k, k <= n /\ goal (trajectory f x k).
  Proof.
    assert (shift : forall x k, trajectory f x (S k) = trajectory f (evolve f x 1) k).
    { intros x k. replace (S k) with (k + 1) by lia. apply evolve_compose. }
    induction n as [|n IH]; intro x.
    - split; [intro H; now exists 0|].
      intros [k [B G]]. replace k with 0 in G by lia. exact G.
    - split.
      + intros [H|[y [-> H]]]; apply IH in H as [k [B G]].
        * exists k. split; [lia|exact G].
        * exists (S k). split; [lia|now rewrite shift].
      + intros [[|k] [B G]].
        * left. apply IH. exists 0. split; [lia|exact G].
        * right. exists (evolve f x 1). split; [reflexivity|].
          apply IH. exists k. split; [lia|now rewrite shift in G].
  Qed.
End Development.

Module Practice.
  Import Development RoleWeight.Team.
  Module E := EthicsStatus.

  (* A hypothetical extension of Trials. Keep the selected pair and
     improve one of its two exercise scores by one, up to ten. *)
  Inductive train : list nat -> list nat -> Prop :=
  | first : forall a b, a < 10 -> train [a;b] [S a;b]
  | second : forall a b, b < 10 -> train [a;b] [a;S b].

  Lemma required_total : forall n a b,
    within train n [a;b] (Trials.goal 9 2) -> 18 <= a + b + n.
  Proof.
    induction n as [|n IH]; intros a b H.
    - change (2 <= length (filter (E.passes 9) [a;b])) in H.
      cbn [filter] in H.
      destruct (E.passes 9 a) eqn:A; destruct (E.passes 9 b) eqn:B;
        cbn [length] in H; try lia.
      unfold E.passes in A, B. apply Nat.leb_le in A, B. lia.
    - destruct H as [H|[y [T H]]].
      + specialize (IH a b H). lia.
      + inversion T; subst.
        * specialize (IH (S a) b H). lia.
        * specialize (IH a (S b) H). lia.
  Qed.

  Theorem preparation_time : forall n,
    attainable Trials.available (fun xs => within train n xs (Trials.goal 9 2))
    <-> 2 <= n.
  Proof.
    intro n. split.
    - intros [xs [[c [k [F <-]]] H]]. apply three_lineups in F.
      destruct F as [[-> ->]|[[-> ->]|[-> ->]]]; apply required_total in H; lia.
    - intro N. exists [8;8]. split.
      + exists A, C. split; [apply feasibility; intuition discriminate|reflexivity].
      + eapply extend_budget; [exact N|].
        right. exists [9;8]. split; [apply first; lia|].
        right. exists [9;9]. split; [apply second; lia|exact (Nat.le_refl 2)].
  Qed.

  (* Equal gains in total performance can lead to different outcomes. *)
  Example choice_of_second_step :
    train [8;8] [9;8] /\
    train [9;8] [9;9] /\ Trials.goal 9 2 [9;9] /\
    train [9;8] [10;8] /\ ~ Trials.goal 9 2 [10;8].
  Proof.
    split; [apply first; lia|]. split; [apply second; lia|].
    split; [exact (Nat.le_refl 2)|]. split; [apply first; lia|].
    change (~ (2 <= 1)). lia.
  Qed.
End Practice.

Module Competition.
  Import Development.
  (* Both profiles are sampled at the same boundaries of a competition.
     Teams need not take the same number of internal steps in between. *)
  Definition tick (t u : nat) := u = S t.

  Lemma common_calendar (P : nat -> Prop) : forall n t,
    within tick n t P <-> exists k, t <= k <= t + n /\ P k.
  Proof.
    induction n as [|n IH]; intro t.
    - split.
      + intro H. exists t. split; [lia|exact H].
      + intros [k [B H]]. replace k with t in H by lia. exact H.
    - split.
      + intros [H|[u [E H]]]; apply IH in H as [k [B Pk]].
        * exists k. split; [lia|exact Pk].
        * unfold tick in E. exists k. split; [lia|exact Pk].
      + intros [k [B Pk]]. destruct (Nat.eq_dec k t) as [->|D].
        * left. apply IH. exists t. split; [lia|exact Pk].
        * right. exists (S t). split; [reflexivity|].
          apply IH. exists k. split; [lia|exact Pk].
  Qed.

  Local Open Scope Z_scope.
  Definition profile := nat -> Z.
  Definition gain (p : profile) (t u : nat) := p u - p t.
  Definition gap (us rival : profile) (t : nat) := rival t - us t.

  (* Over one shared positive interval, comparing average rates is
     equivalent to comparing gains. No linear growth is assumed. *)
  Theorem gap_change (us rival : profile) (t u : nat) :
    gap us rival u - gap us rival t = gain rival t u - gain us t u.
  Proof. unfold gap, gain. lia. Qed.

  Corollary falling_behind (us rival : profile) (t u : nat) :
    gap us rival t < gap us rival u <-> gain us t u < gain rival t u.
  Proof. pose proof (gap_change us rival t u). lia. Qed.

  (* Reaching parity at least once by the deadline does not imply
     holding it until the end of the competition. *)
  Theorem catch_up_by (us rival : profile) (t n : nat) :
    within tick n t (fun k => rival k <= us k) <->
    exists k, (t <= k <= t + n)%nat /\
              gap us rival t <= gain us t k - gain rival t k.
  Proof.
    rewrite common_calendar. unfold gap, gain.
    split; intros [k [B H]]; exists k; split; [exact B|lia|exact B|lia].
  Qed.

  (* A toy ranking on a single scale, with one team and 19 opponents. *)
  Definition standing (score : Z) (others : list Z) :=
    S (length (filter (Z.ltb score) others)).

  Definition overtook (us : profile) (t u : nat) (p : profile) :=
    andb (negb (us t <? p t)) (us u <? p u).

  Lemma overtook_faster (us p : profile) (t u : nat) :
    overtook us t u p = true -> gain us t u < gain p t u.
  Proof.
    unfold overtook. rewrite Bool.andb_true_iff, Bool.negb_true_iff,
      Z.ltb_ge, Z.ltb_lt. unfold gain. lia.
  Qed.

  (* Same field, same scale at both dates. Other opponents may also
     drop behind us, so a loss of r places implies at least r crossings. *)
  Theorem rank_loss_bound (us : profile) (t u : nat) (field : list profile) :
    (standing (us u) (map (fun p => p u) field) <=
     standing (us t) (map (fun p => p t) field) +
       length (filter (overtook us t u) field))%nat.
  Proof.
    unfold standing. induction field as [|p rest IH]; [reflexivity|].
    cbn [map filter]. unfold overtook at 1.
    destruct (us t <? p t); destruct (us u <? p u); cbn [negb andb length]; lia.
  Qed.

  Definition opponents (leader pack chasing : Z) :=
    leader :: (repeat pack 8 ++ repeat chasing 4 ++ repeat 50 6).

  Example same_rank_opposite_gaps :
    standing 60 (opponents 80 70 59) = 10%nat /\
    standing 70 (opponents 85 75 71) = 14%nat /\
    standing 70 (opponents 95 75 71) = 14%nat /\
    85 - 70 < 80 - 60 < 95 - 70.
  Proof. repeat split; reflexivity. Qed.
End Competition.

Module Succession.
  Import RoleWeight.Team.
  Local Open Scope nat_scope.

  (* Extra constraints on a specific person in a specific job at t.
     Team.feasible still checks the actual slots and joint assignment. *)
  Definition Conditions := Person -> Job -> nat -> Prop.
  Definition allowed (w : Conditions) t c k :=
    feasible c k /\ w c Coach t /\ w k Keeper t.

  (* At h the successor is already on duty. Earlier preparation does
     not create another occupant of the same goalkeeper slot. *)
  Definition keeper (h t : nat) := if t <? h then A else C.
  Definition covered (w : Conditions) (h horizon : nat) :=
    h <= horizon /\ forall t, t <= horizon -> allowed w t B (keeper h t).

  Theorem coverage_iff : forall w h horizon,
    covered w h horizon <->
    h <= horizon /\
    (forall t, t <= horizon -> w B Coach t) /\
    (forall t, t < h -> w A Keeper t) /\
    (forall t, h <= t <= horizon -> w C Keeper t).
  Proof.
    intros w h horizon. split.
    - intros [H F]. split; [exact H|]. split.
      + intros t T. exact (proj1 (proj2 (F t T))).
      + split.
        * intros t T. pose proof (proj2 (proj2 (F t ltac:(lia)))) as K.
          unfold keeper in K. apply Nat.ltb_lt in T. now rewrite T in K.
        * intros t [L T]. pose proof (proj2 (proj2 (F t T))) as K.
          unfold keeper in K. apply Nat.ltb_ge in L. now rewrite L in K.
    - intros [H [CoachOK [Before After]]]. split; [exact H|].
      intros t T. unfold allowed, keeper. split.
      + destruct (t <? h); apply feasibility; intuition discriminate.
      + split; [now apply CoachOK|]. destruct (t <? h) eqn:E.
        * apply Before. now apply Nat.ltb_lt.
        * apply After. apply Nat.ltb_ge in E. lia.
  Qed.

  (* In this pool A and C are the only possible keepers. *)
  Lemma no_keeper : forall (w : Conditions) t,
    ~ w A Keeper t -> ~ w C Keeper t -> ~ exists c k, allowed w t c k.
  Proof.
    intros w t NA NC [c [k [F [_ K]]]]. apply three_lineups in F.
    destruct F as [[_ ->]|[[_ ->]|[_ ->]]]; contradiction.
  Qed.

  (* Exercise only. A's keeper eligibility ends at leave. A has level
     9. C starts at 5 and gains one unit per completed training period.
     The role requires level 8. Training can continue after appointment. *)
  Definition skill (start : nat) (p : Person) (t : nat) :=
    match p with A => 9 | C => 5 + (t - start) | B => 0 end.
  Definition exercise (leave start : nat) : Conditions :=
    fun p j t => match j with
      | Coach => True
      | Keeper => (p = A -> t < leave) /\ 8 <= skill start p t
      end.

  Theorem training_window : forall leave start h horizon,
    covered (exercise leave start) h horizon <->
    start + 3 <= h /\ h <= leave /\ h <= horizon.
  Proof.
    intros leave start h horizon. rewrite coverage_iff.
    cbn [exercise skill]. split.
    - intros [H [_ [Before After]]].
      destruct (After h ltac:(lia)) as [_ Ready].
      assert (h <= leave).
      { destruct (Nat.lt_ge_cases leave h) as [L|L]; [|lia].
        pose proof (proj1 (Before leave L) eq_refl). lia. }
      lia.
    - intros [R [L H]]. split; [exact H|]. split; [auto|].
      split; intros t T; split; try discriminate; intros; lia.
  Qed.

  Example prepared_in_time :
    covered (exercise 3 0) 3 4 /\
    keeper 3 2 = A /\ keeper 3 3 = C /\
    skill 0 C 3 = 8 /\ skill 0 C 4 = 9.
  Proof. rewrite training_window. repeat split; try reflexivity; lia. Qed.

  Example started_too_late :
    ~ exists c k, allowed (exercise 3 1) 3 c k.
  Proof.
    apply no_keeper; cbn [exercise skill]; intros [E Q].
    - specialize (E eq_refl). lia.
    - lia.
  Qed.

  Example restriction_is_role_specific :
    (~ exists c, allowed (exercise 3 0) 3 c A) /\
    allowed (exercise 3 0) 3 A C.
  Proof.
    split.
    - intros [c [_ [_ [E _]]]]. specialize (E eq_refl). lia.
    - split; [apply feasibility; intuition discriminate|].
      cbn [exercise skill]. repeat split; try discriminate; lia.
  Qed.
End Succession.

Module Rotation.
  Import RoleWeight.Team.
  Local Open Scope nat_scope.

  (* A new exercise. Each list entry is the sole keeper for one match.
     Coach B stays. Both A and C qualify for the current role. *)
  Definition schedule (games : nat) (xs : list Person) :=
    length xs = games /\ Forall (feasible B) xs.

  Fixpoint starts (xs : list Person) : nat :=
    match xs with
    | [] => 0
    | C :: rest => S (starts rest)
    | _ :: rest => starts rest
    end.

  (* Stipulated TEAM results during qualifying, not inferred from
     keeper ratings. Practice affects C's level at the next stage. *)
  Fixpoint points (xs : list Person) : nat :=
    match xs with
    | [] => 0
    | A :: rest => 3 + points rest
    | C :: rest => 1 + points rest
    | B :: rest => points rest
    end.

  Definition next_level (need : nat) (xs : list Person) :=
    if need <=? starts xs then 10 else 8.
  Definition goal (quota need : nat) (xs : list Person) :=
    quota <= points xs /\ 10 <= next_level need xs.

  Lemma accounting : forall xs, Forall (feasible B) xs ->
    starts xs <= length xs /\ points xs + 2 * starts xs = 3 * length xs.
  Proof.
    intros xs H. induction H as [|p rest F _ IH]; [cbn; lia|].
    apply feasibility in F. destruct p; cbn [starts points length]; intuition lia.
  Qed.

  Theorem goal_iff : forall games quota need xs, schedule games xs ->
    (goal quota need xs <->
     need <= starts xs /\ quota + 2 * starts xs <= 3 * games).
  Proof.
    intros games quota need xs [<- F]. pose proof (accounting xs F).
    unfold goal, next_level. destruct (need <=? starts xs) eqn:E.
    - apply Nat.leb_le in E. lia.
    - apply Nat.leb_gt in E. lia.
  Qed.

  Lemma realize : forall n m,
    schedule (n + m) (repeat C n ++ repeat A m) /\
    starts (repeat C n ++ repeat A m) = n.
  Proof.
    intros n m. split.
    - split; [now rewrite length_app, !repeat_length|].
      rewrite Forall_app. split; apply Forall_forall; intros p H;
        apply repeat_spec in H; subst p; apply feasibility; intuition discriminate.
    - induction n as [|n IH]; cbn [repeat app starts].
      + induction m; [reflexivity|exact IHm].
      + now rewrite IH.
  Qed.

  (* A constructive threshold for meeting both objectives. *)
  Theorem both_attainable : forall games quota need,
    attainable (schedule games) (goal quota need) <->
    need <= games /\ quota + 2 * need <= 3 * games.
  Proof.
    intros games quota need. split.
    - intros [xs [H G]]. apply (goal_iff _ _ _ _ H) in G.
      destruct H as [L F]. pose proof (accounting xs F). lia.
    - intros [N Q]. destruct (realize need (games - need)) as [S K].
      replace (need + (games - need)) with games in S by lia.
      exists (repeat C need ++ repeat A (games - need)). split; [exact S|].
      apply (goal_iff _ _ _ _ S). lia.
  Qed.

  Example two_starts_required : forall xs, schedule 3 xs ->
    (goal 5 2 xs <-> starts xs = 2 /\ points xs = 5).
  Proof.
    intros xs H. rewrite (goal_iff _ _ _ _ H).
    destruct H as [L F]. pose proof (accounting xs F). lia.
  Qed.

  Example limits_of_tradeoff :
    attainable (schedule 3) (goal 5 2) /\
    ~ attainable (schedule 3) (goal 6 2) /\
    schedule 3 [A;A;A] /\ points [A;A;A] = 9 /\ ~ goal 5 2 [A;A;A].
  Proof.
    rewrite !both_attainable. split; [lia|]. split; [lia|].
    split; [exact (proj1 (realize 0 3))|].
    split; [reflexivity|]. unfold goal, next_level. cbn. lia.
  Qed.
End Rotation.

Module RemainingGoals.
  Import RoleWeight.Team Rotation.
  Local Open Scope nat_scope.

  (* The prefix is fixed when the coach chooses the remaining lineup. *)
  Lemma split_totals : forall played rest,
    points (played ++ rest) = points played + points rest /\
    starts (played ++ rest) = starts played + starts rest.
  Proof.
    induction played as [|p played IH]; intro rest; [now split|].
    specialize (IH rest). destruct p; cbn [app points starts]; lia.
  Qed.

  (* Nat subtraction leaves no outstanding requirement once a threshold
     is met. These are remaining tasks, not numerical efficiency scores. *)
  Theorem outstanding : forall quota need played rest,
    goal quota need (played ++ rest) <->
    goal (quota - points played) (need - starts played) rest.
  Proof.
    intros q d xs ys. destruct (split_totals xs ys) as [P S].
    unfold goal, next_level. rewrite P, S.
    destruct (d <=? starts xs + starts ys) eqn:E;
      destruct (d - starts xs <=? starts ys) eqn:F;
      repeat match goal with
      | H : (_ <=? _) = true |- _ => apply Nat.leb_le in H
      | H : (_ <=? _) = false |- _ => apply Nat.leb_gt in H
      end; lia.
  Qed.

  Lemma all_practice : forall n,
    schedule n (repeat C n) /\ starts (repeat C n) = n /\ points (repeat C n) = n.
  Proof.
    intro n. destruct (realize n 0) as [H K].
    cbn [repeat] in H, K. rewrite app_nil_r, Nat.add_0_r in H.
    rewrite app_nil_r in K. split; [exact H|]. split; [exact K|].
    destruct H as [L F]. pose proof (accounting _ F). lia.
  Qed.

  (* Only for Rotation's artificial scoring table. The quantifier varies
     keepers, not match results. See MatchOutcomes below. *)
  Definition secured (quota : nat) (played : list Person) (n : nat) :=
    forall rest, schedule n rest -> quota <= points (played ++ rest).

  Theorem secured_iff : forall quota played n,
    secured quota played n <-> quota <= points played + n.
  Proof.
    intros q xs n. split.
    - intro H. destruct (all_practice n) as [S [_ P]].
      specialize (H _ S). rewrite (proj1 (split_totals _ _)), P in H. exact H.
    - intros H ys [L F]. pose proof (accounting _ F).
      rewrite (proj1 (split_totals _ _)). lia.
  Qed.

  Theorem practice_decides : forall quota need played n,
    secured quota played n -> forall rest, schedule n rest ->
    (goal quota need (played ++ rest) <-> need - starts played <= starts rest).
  Proof.
    intros q d xs n H ys S. specialize (H ys S).
    rewrite (proj1 (split_totals _ _)) in H. rewrite outstanding.
    unfold goal, next_level. destruct (d - starts xs <=? starts ys) eqn:E.
    - apply Nat.leb_le in E. lia.
    - apply Nat.leb_gt in E. lia.
  Qed.

  Theorem best_remaining : forall quota need played n,
    secured quota played n ->
    (forall rest, schedule n rest -> starts rest <= starts (repeat C n)) /\
    (attainable (schedule n) (fun rest => goal quota need (played ++ rest)) <->
     need <= starts played + n).
  Proof.
    intros q d xs n H. destruct (all_practice n) as [S [K _]].
    assert (M : forall rest, schedule n rest -> starts rest <= starts (repeat C n)).
    { intros ys [L F]. pose proof (accounting _ F). lia. }
    split; [exact M|]. split.
    - intros [ys [Y G]]. apply (practice_decides _ _ _ _ H _ Y) in G.
      specialize (M ys Y). lia.
    - intro N. exists (repeat C n). split; [exact S|].
      apply (practice_decides _ _ _ _ H _ S). lia.
  Qed.

  Example timing_matters :
    points [A] < 5 /\ secured 5 [A] 2 /\ goal 5 2 [A;C;C] /\
    5 <= points [A;A] /\
    ~ attainable (schedule 1) (fun rest => goal 5 2 ([A;A] ++ rest)) /\
    goal 5 2 [A;A;C;C].
  Proof.
    assert (H : secured 5 [A;A] 1) by (rewrite secured_iff; cbn; lia).
    rewrite (proj2 (best_remaining 5 2 _ 1 H)), secured_iff.
    unfold goal, next_level. cbn. lia.
  Qed.
End RemainingGoals.

Module MatchOutcomes.
  Import RoleWeight.Team Rotation.
  Local Open Scope nat_scope.

  (* Banked points are observed. A lineup does not determine the
     additional points. The relation may depend on the entire plan. *)
  Definition Outcomes := list Person -> nat -> Prop.
  Definition ensures (possible : Outcomes) (banked quota : nat)
      (plan : list Person) :=
    forall extra, possible plan extra -> quota <= banked + extra.

  (* The earlier result assumes exactly one return for every plan. *)
  Lemma fixed_returns : forall quota played n,
    RemainingGoals.secured quota played n <->
    forall plan, schedule n plan ->
      ensures (fun xs extra => extra = points xs) (points played) quota plan.
  Proof.
    intros q xs n. split.
    - intros H plan S extra E. subst extra.
      rewrite <- (proj1 (RemainingGoals.split_totals xs plan)). exact (H plan S).
    - intros H plan S. rewrite (proj1 (RemainingGoals.split_totals xs plan)).
      exact (H plan S _ eq_refl).
  Qed.

  (* A zero-point continuation for this plan is sufficient. This
     hypothesis concerns the whole run, without any independence claim. *)
  Theorem zero_possible : forall (possible : Outcomes) banked quota plan,
    possible plan 0 ->
    (ensures possible banked quota plan <-> quota <= banked).
  Proof.
    intros possible b q plan Z. split.
    - intro G. specialize (G 0 Z). lia.
    - intros H extra _. lia.
  Qed.

  (* Example of a set of possible results, with no probabilities. *)
  Inductive scores : Outcomes :=
  | done : scores [] 0
  | match_result : forall p rest earned extra,
      (earned = 0 \/ earned = 1 \/ earned = 3) ->
      scores rest extra -> scores (p :: rest) (earned + extra).

  Lemma losses_possible : forall plan, scores plan 0.
  Proof.
    intro xs. induction xs as [|p rest IH]; [constructor|].
    exact (match_result p rest 0 0 (or_introl eq_refl) IH).
  Qed.

  Theorem threshold_with_losses : forall banked quota plan,
    ensures scores banked quota plan <-> quota <= banked.
  Proof. intros. apply zero_possible, losses_possible. Qed.

  Example same_choice_different_results :
    schedule 2 [C;C] /\
    scores [C;C] 2 /\ 5 <= 3 + 2 /\
    scores [C;C] 1 /\ 3 + 1 < 5 /\
    ~ ensures scores 3 5 [C;C].
  Proof.
    assert (D : forall p rest k, scores rest k -> scores (p :: rest) (1 + k)).
    { intros p rest k H. apply match_result; [now right; left|exact H]. }
    split; [exact (proj1 (RemainingGoals.all_practice 2))|].
    split; [exact (D C [C] 1 (D C [] 0 done))|]. split; [lia|].
    split; [exact (D C [C] 0 (losses_possible [C]))|].
    rewrite threshold_with_losses. lia.
  Qed.
End MatchOutcomes.

Module Answers.
  Import Purpose.
  Definition delivers (P : nat -> Prop) (m : machine) :=
    attainable (closed m) (fun es => exists n, at_answer m es n /\ P n).

  Theorem witness_requirements : forall P m,
    fits (witness_role P) m <-> safe_for P m /\ delivers P m.
  Proof.
    intros P m. split.
    - intros [S [es H]]. split; [exact S|].
      exists es. split; [exact H|now apply S].
    - intros [S [es [H _]]]. split; [exact S|now exists es].
  Qed.

  (* The same procedure accepts 6 and 0. One valid answer cannot
     certify a role requiring every accepted answer to exceed five. *)
  Example possible_but_unfit :
    let m := with_test (fun _ => true) in
    delivers target m /\ ~ fits (witness_role target) m.
  Proof.
    intro m. split.
    - destruct (accepted_trace (fun _ => true) 6 eq_refl) as [H A].
      exists (trace 6). split; [exact H|]. exists 6. split; [exact A|].
      change (6 > 5). lia.
    - intros [S _]. destruct permissive_accepts_zero as [Z N].
      exact (N (safe_output target m 0 S Z)).
  Qed.
End Answers.

Print Assumptions unattainable_iff.
Print Assumptions Trials.regulatory_bound.
Print Assumptions Trials.available_is_legal.
Print Assumptions Trials.roster_iff.
Print Assumptions Trials.failed_but_attainable.
Print Assumptions Trials.roster_limit.
Print Assumptions Trials.rules_limit.
Print Assumptions Development.extend_budget.
Print Assumptions Development.by_stages.
Print Assumptions Development.along_trajectory.
Print Assumptions Practice.required_total.
Print Assumptions Practice.preparation_time.
Print Assumptions Practice.choice_of_second_step.
Print Assumptions Competition.common_calendar.
Print Assumptions Competition.gap_change.
Print Assumptions Competition.falling_behind.
Print Assumptions Competition.catch_up_by.
Print Assumptions Competition.overtook_faster.
Print Assumptions Competition.rank_loss_bound.
Print Assumptions Competition.same_rank_opposite_gaps.
Print Assumptions Succession.coverage_iff.
Print Assumptions Succession.no_keeper.
Print Assumptions Succession.training_window.
Print Assumptions Succession.prepared_in_time.
Print Assumptions Succession.started_too_late.
Print Assumptions Succession.restriction_is_role_specific.
Print Assumptions Rotation.accounting.
Print Assumptions Rotation.goal_iff.
Print Assumptions Rotation.realize.
Print Assumptions Rotation.both_attainable.
Print Assumptions Rotation.two_starts_required.
Print Assumptions Rotation.limits_of_tradeoff.
Print Assumptions RemainingGoals.split_totals.
Print Assumptions RemainingGoals.outstanding.
Print Assumptions RemainingGoals.all_practice.
Print Assumptions RemainingGoals.secured_iff.
Print Assumptions RemainingGoals.practice_decides.
Print Assumptions RemainingGoals.best_remaining.
Print Assumptions RemainingGoals.timing_matters.
Print Assumptions MatchOutcomes.fixed_returns.
Print Assumptions MatchOutcomes.zero_possible.
Print Assumptions MatchOutcomes.losses_possible.
Print Assumptions MatchOutcomes.threshold_with_losses.
Print Assumptions MatchOutcomes.same_choice_different_results.
Print Assumptions Answers.witness_requirements.
Print Assumptions Answers.possible_but_unfit.
