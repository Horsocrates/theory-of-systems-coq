(** * StageProcess.v — process over any finite table of stages as a ToS System

    General form of the transition kernel proved for the eight-step pass of
    reasoning in [ReasoningConstitution.v].  A table of stages has rows
    [0..last], a dependence list [tk k] of earlier stages read at stage [k],
    and a list [ret k] of stages to which a record at stage [k] may send the
    work back.  Under explicit conditions on the table — stated as premises
    only on the theorems that need them — the process guarantees no skipped
    stages, bounded step movement, reasoned returns, termination on record
    streams within an explicit natural-number bound, accepted grounds under a
    closed result, rule-determined status, prefix preservation up to return,
    and an append-only ledger.

    Types of state, event, verdict and budgets ([PassState], [PassEvent],
    [Verdict], [Budgets]) are shared with [ReasoningConstitution.v], so on the
    eight-step reasoning table [stage_step] and [kstep] are definitionally
    equal without state translation.

    Elements: the stages [0..last] (elements of level L1 in [stage_system]);
              the records (an abstract parameter type [Rec]); the events of
              the ledger (a record handed in with an over-budget flag, or a
              return sent by a human operator); the state of a process
              (pointer, current course of records, blocked round counter,
              record-sent returns spent, full ledger of accepted records,
              status).
    Roles:    [tk] — the dependence role: which stages stage [k] reads through
              [stage_view]; [rule] — the judging role: the verdict on a record
              given the view of its stage; [ret] — where a record at stage [k]
              may send the work back; the human operator — outside the table's
              return list and outside its return budget.
    Rules:    [grounds_earlier] — a stage reads only earlier stages, making
              the dependence acyclic ([OrderedDependence]);
              [returns_go_earlier] — a record-sent return goes only to an
              earlier stage and carries a non-empty reason;
              [returns_stay_inside] — a record-sent return stays within
              [0..last], which suffices for termination; finite round and
              return budgets bound record streams; status is determined by the
              rule applied to the record; accepted records stay until a return
              moves the pointer back across them; the ledger is only appended.
    Status:   general stage theorems (forward progress, returns, termination,
              grounds and record), definitional bridge to
              [ReasoningConstitution], one-stage and four-stage audit examples,
              and three counterexamples showing each table condition is needed.
    STATUS: 51 Qed, 0 Admitted, 0 axioms
    Author: Horsocrates | Date: December 2026

    ============================== E/R/R razbor ==============================
    Goal: extract the general form of a stage-table process from the eight-step
      pass of reasoning, separating what follows from the transition form itself
      and which condition on the table each guarantee requires.
    Rules (given first):
      - [grounds_earlier]: every stage [k <= last] reads only stages [j < k];
        needed for acyclicity of dependence and stability of [stage_view] when
        later records are appended or truncated.
      - [returns_go_earlier]: every stage [k <= last] sends returns only to
        [j < k]; needed to keep the invariant and forbid forward jumps masked
        as returns.
      - [returns_stay_inside]: every stage [k <= last] sends returns only to
        [j <= last]; strictly weaker than [returns_go_earlier]
        ([earlier_returns_stay_inside]) and sufficient for termination
        ([stage_run_ends]).
    Roles (the functions the rules call for): feeding a stage with earlier
      records ([tk], [stage_view]); judging a submitted record ([rule]);
      returning work to a listed stage with reasons ([ret],
      [stage_return_allowed], and [EOperator] for human returns); accounting
      for remaining rounds and returns ([spend_round], [stage_work_left]).
    Elements (selected for the roles): finite stage indices [{k : nat | k <= last}],
      records of type [Rec], finite event lists [list (PassEvent Rec)], and
      [PassState Rec] obtained by folding [stage_step] from [start Rec].
    P4 diagnostic (could it be otherwise? — verified by counterexamples):
      - if a return goes forward instead of earlier, the process can close
        while skipping an intermediate stage ([forward_return_loses_a_ground]);
      - if a stage reads a later stage, accepting that later stage alters the
        earlier stage's view after the fact, breaking its acceptance guarantee
        ([late_ground_breaks_acceptance]);
      - if a return jumps past [last], subsequent acceptances keep advancing
        the pointer past the closing test [ps_at =? last] so the process stays
        open for arbitrarily long record streams ([outside_return_never_ends]).
    Boundaries:
      1. This file does not claim that the mission-control program (TsUP)
         executes this model: that correspondence is checked by the program's
         own tests.
      2. This file does not claim that the content of an accepted record is
         true: the rule of each stage is a parameter.
      3. The measure [stage_work_left] bounds record submissions ([ERecord])
         only.  It does not count returns sent by a human ([EOperator]): the
         stage table puts no limit on their number.
      4. One table describes one linear chain of stages ([0..last]).  Works
         running side by side are distinct processes.
      5. In content, this general form stands prior to the pass of reasoning,
         and the eight-step pass is its special case ([last = 7], [takes],
         [returns_by_record]).  The import runs in the reverse direction
         ([StageProcess] imports [ReasoningConstitution]) because the accepted
         file is kept unchanged.
*)

From Stdlib Require Import List Arith Lia Bool Relations.
Import ListNotations.
From ToS Require Import TheoryOfSystems_Core_ERR.
From ToS Require Import foundation.ReasoningConstitution.

(* ================================================================== *)
(** ** 1. The stage table, transition machine, measure and invariant   *)
(* ================================================================== *)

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

  (* ---------------------------------------------------------------- *)
  (** *** 1.1. Structural helpers and invariant preservation          *)
  (* ---------------------------------------------------------------- *)

  Lemma stage_return_allowed_spec : forall k to why,
    stage_return_allowed k to why = true -> In to (ret k) /\ why <> [].
  Proof.
    intros k to why H. unfold stage_return_allowed in H.
    apply andb_prop in H as [H1 H2]. split.
    - apply existsb_exists in H1 as [x [Hx Ex]].
      apply Nat.eqb_eq in Ex. subst x. exact Hx.
    - exact (nonempty_true _ _ H2).
  Qed.

  Lemma stage_view_stable : grounds_earlier -> forall recs recs' k,
    k <= last ->
    (forall i, i < k -> nth_error recs' i = nth_error recs i) ->
    stage_view recs' k = stage_view recs k.
  Proof.
    intros Hge recs recs' k Hk H. unfold stage_view. apply map_ext_in.
    intros i Hi. rewrite (H i (Hge k i Hk Hi)). reflexivity.
  Qed.

  Lemma StageInv_set_stopped : forall s w,
    StageInv s -> ps_at Rec s <= last -> stop_step w = ps_at Rec s ->
    StageInv (set_status Rec s (PassStopped w)).
  Proof.
    intros s w (Hlen & Hop & Hcl & Hst & Hrule & Hled & Hret) Hat Hw.
    unfold StageInv, set_status; simpl.
    refine (conj Hlen (conj _ (conj _ (conj _ (conj Hrule (conj Hled Hret)))))).
    - intro E; discriminate E.
    - intro E; discriminate E.
    - intros w' E. injection E as E. subst w'. split; [exact Hw | exact Hat].
  Qed.

  Lemma StageInv_spend_round : forall s,
    StageInv s -> ps_status Rec s = PassOpen -> StageInv (spend_round Rec B s).
  Proof.
    intros s HI Ho. pose proof HI as (Hlen & Hop & Hcl & Hst & Hrule & Hled & Hret).
    unfold spend_round. destruct (S (ps_round Rec s) <? rounds_per_step B).
    - unfold StageInv; simpl.
      exact (conj Hlen (conj Hop (conj Hcl (conj Hst (conj Hrule (conj Hled Hret)))))).
    - apply StageInv_set_stopped; [exact HI | exact (Hop Ho) | reflexivity].
  Qed.

  Lemma StageInv_go_back : grounds_earlier -> forall s to n,
    StageInv s -> to <= ps_at Rec s -> to <= last -> n <= returns_per_pass B ->
    StageInv (go_back Rec s to n).
  Proof.
    intros Hge s to n (Hlen & Hop & Hcl & Hst & Hrule & Hled & Hret) Hto Htol Hn.
    unfold StageInv, go_back; simpl.
    refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ Hn)))))).
    - rewrite length_firstn, Hlen. apply Nat.min_l. exact Hto.
    - intros _. exact Htol.
    - intro E; discriminate E.
    - intros w E; discriminate E.
    - intros j r H.
      destruct (Nat.lt_ge_cases j to) as [Hj|Hj].
      + rewrite (nth_error_firstn_lt _ _ _ _ Hj) in H.
        rewrite (stage_view_stable Hge (ps_recs Rec s) (firstn to (ps_recs Rec s)) j).
        * exact (Hrule j r H).
        * lia.
        * intros i Hi. apply nth_error_firstn_lt. lia.
      + rewrite (nth_error_firstn_ge _ _ _ _ Hj) in H. discriminate H.
    - intros j r H.
      destruct (Nat.lt_ge_cases j to) as [Hj|Hj].
      + rewrite (nth_error_firstn_lt _ _ _ _ Hj) in H. exact (Hled j r H).
      + rewrite (nth_error_firstn_ge _ _ _ _ Hj) in H. discriminate H.
  Qed.

  Lemma StageInv_accept : grounds_earlier -> forall s r,
    StageInv s -> ps_status Rec s = PassOpen ->
    rule (ps_at Rec s) (stage_view (ps_recs Rec s) (ps_at Rec s)) r = VAccept ->
    StageInv (stage_accept s r).
  Proof.
    intros Hge s r (Hlen & Hop & Hcl & Hst & Hrule & Hled & Hret) Ho Hr.
    specialize (Hop Ho).
    unfold StageInv, stage_accept; simpl.
    refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ Hret)))))).
    - rewrite length_app. simpl. lia.
    - intro E. destruct (ps_at Rec s =? last) eqn:Ea; [discriminate E|].
      apply Nat.eqb_neq in Ea. lia.
    - intro E. destruct (ps_at Rec s =? last) eqn:Ea; [|discriminate E].
      apply Nat.eqb_eq in Ea. lia.
    - intros w E. destruct (ps_at Rec s =? last); discriminate E.
    - intros j r' H.
      destruct (Nat.lt_ge_cases j (length (ps_recs Rec s))) as [Hj|Hj].
      + rewrite nth_error_app1 in H by exact Hj.
        rewrite (stage_view_stable Hge (ps_recs Rec s) (ps_recs Rec s ++ [r]) j).
        * exact (Hrule j r' H).
        * lia.
        * intros i Hi. apply nth_error_app1. lia.
      + rewrite nth_error_app2 in H by exact Hj.
        destruct (j - length (ps_recs Rec s)) as [|m] eqn:Em.
        * simpl in H. injection H as Heq. subst r'.
          assert (Hj' : j = ps_at Rec s) by lia. subst j.
          rewrite (stage_view_stable Hge (ps_recs Rec s) (ps_recs Rec s ++ [r]) (ps_at Rec s)).
          -- exact Hr.
          -- exact Hop.
          -- intros i Hi. apply nth_error_app1. lia.
        * destruct m; simpl in H; discriminate H.
    - intros j r' H.
      destruct (Nat.lt_ge_cases j (length (ps_recs Rec s))) as [Hj|Hj].
      + rewrite nth_error_app1 in H by exact Hj.
        apply in_or_app. left. exact (Hled j r' H).
      + rewrite nth_error_app2 in H by exact Hj.
        destruct (j - length (ps_recs Rec s)) as [|m] eqn:Em.
        * simpl in H. injection H as Heq. subst r'.
          apply in_or_app. right. simpl. left. f_equal. lia.
        * destruct m; simpl in H; discriminate H.
  Qed.

  Lemma StageInv_after_budget : forall s o,
    StageInv s -> StageInv (after_budget Rec s o).
  Proof.
    intros s o HI.
    unfold after_budget. destruct (ps_status Rec s) eqn:E; try exact HI.
    destruct o; [|exact HI].
    apply StageInv_set_stopped; [exact HI | | reflexivity].
    destruct HI as (_ & Hop & _). exact (Hop E).
  Qed.

  Lemma StageInv_judge : grounds_earlier -> returns_go_earlier -> forall s r,
    StageInv s -> ps_status Rec s = PassOpen -> StageInv (stage_judge s r).
  Proof.
    intros Hge Hre s r HI Ho.
    pose proof HI as (Hlen & Hop & Hcl & Hst & Hrule & Hled & Hret).
    unfold stage_judge.
    destruct (rule (ps_at Rec s) (stage_view (ps_recs Rec s) (ps_at Rec s)) r)
      as [| |to why] eqn:Ev.
    - apply StageInv_spend_round; assumption.
    - apply StageInv_accept; assumption.
    - destruct (stage_return_allowed (ps_at Rec s) to why) eqn:Ea.
      + destruct (stage_return_allowed_spec _ _ _ Ea) as [Hin _].
        pose proof (Hop Ho) as Hlast.
        pose proof (Hre (ps_at Rec s) to Hlast Hin) as Hlt.
        destruct (ps_returns Rec s <? returns_per_pass B) eqn:Eb.
        * apply Nat.ltb_lt in Eb.
          apply StageInv_go_back; [exact Hge | exact HI | lia | lia | lia].
        * apply StageInv_set_stopped; [exact HI | exact Hlast | reflexivity].
      + apply StageInv_spend_round; assumption.
  Qed.

  (* ---------------------------------------------------------------- *)
  (** *** 1.2. Forward progress                                       *)
  (* ---------------------------------------------------------------- *)

  (** One step of the process preserves the invariant. *)
  Theorem stage_step_keeps : grounds_earlier -> returns_go_earlier ->
    forall s e, StageInv s -> StageInv (stage_step s e).
  Proof.
    intros Hge Hre s e HI.
    destruct e as [r o | to why]; unfold stage_step.
    - destruct (ps_status Rec s) eqn:E; try exact HI.
      apply StageInv_after_budget. apply StageInv_judge; assumption.
    - destruct (operator_may Rec s to && nonempty why) eqn:Em; [|exact HI].
      apply andb_prop in Em as [Hm _].
      unfold operator_may in Hm.
      destruct (ps_status Rec s) eqn:E; cbn in Hm;
        pose proof HI as (Hlen & Hop & Hcl & Hst & Hrule & Hled & Hret).
      + apply Nat.ltb_lt in Hm. pose proof (Hop E) as Hlast.
        apply StageInv_go_back; [exact Hge | exact HI | lia | lia | exact Hret].
      + apply Nat.ltb_lt in Hm. pose proof (Hcl E) as HSlast.
        apply StageInv_go_back; [exact Hge | exact HI | lia | lia | exact Hret].
      + apply Nat.leb_le in Hm. destruct (Hst _ E) as [_ Hlast].
        apply StageInv_go_back; [exact Hge | exact HI | exact Hm | lia | exact Hret].
  Qed.

  Lemma StageInv_start : StageInv (start Rec).
  Proof.
    unfold StageInv, start; simpl.
    refine (conj eq_refl (conj _ (conj _ (conj _ (conj _ (conj _ _)))))).
    - intros _. lia.
    - intro E; discriminate E.
    - intros w E; discriminate E.
    - intros j r H. destruct j; discriminate H.
    - intros j r H. destruct j; discriminate H.
    - lia.
  Qed.

  Lemma StageInv_run : grounds_earlier -> returns_go_earlier ->
    forall es s, StageInv s -> StageInv (stage_run s es).
  Proof.
    intros Hge Hre.
    induction es as [|e es IH]; intros s HI; simpl; [exact HI|].
    apply IH. apply (stage_step_keeps Hge Hre). exact HI.
  Qed.

  (** Every run starting from [start] satisfies [StageInv]. *)
  Theorem stage_every_run_kept : grounds_earlier -> returns_go_earlier ->
    forall es, StageInv (stage_run (start Rec) es).
  Proof.
    intros Hge Hre es.
    apply (StageInv_run Hge Hre). exact StageInv_start.
  Qed.

  (** One step of the machine falls into one of four cases: pointer and course
      stay unchanged; an accepted record advances by one; a record returns work
      according to [ret]; or the operator returns work. *)
  Lemma stage_step_cases : forall s e,
    (ps_at Rec (stage_step s e) = ps_at Rec s /\
     ps_recs Rec (stage_step s e) = ps_recs Rec s /\
     ps_ledger Rec (stage_step s e) = ps_ledger Rec s /\
     ps_returns Rec (stage_step s e) = ps_returns Rec s)
    \/
    (exists r o, e = ERecord Rec r o /\ ps_status Rec s = PassOpen /\
       rule (ps_at Rec s) (stage_view (ps_recs Rec s) (ps_at Rec s)) r = VAccept /\
       ps_at Rec (stage_step s e) = S (ps_at Rec s) /\
       ps_recs Rec (stage_step s e) = ps_recs Rec s ++ [r] /\
       ps_ledger Rec (stage_step s e) = ps_ledger Rec s ++ [(ps_at Rec s, r)] /\
       ps_returns Rec (stage_step s e) = ps_returns Rec s)
    \/
    (exists r o to why, e = ERecord Rec r o /\ ps_status Rec s = PassOpen /\
       rule (ps_at Rec s) (stage_view (ps_recs Rec s) (ps_at Rec s)) r = VReturn to why /\
       In to (ret (ps_at Rec s)) /\ why <> [] /\
       ps_at Rec (stage_step s e) = to /\
       ps_recs Rec (stage_step s e) = firstn to (ps_recs Rec s) /\
       ps_ledger Rec (stage_step s e) = ps_ledger Rec s /\
       ps_returns Rec (stage_step s e) = S (ps_returns Rec s))
    \/
    (exists to why, e = EOperator Rec to why /\ operator_may Rec s to = true /\ why <> [] /\
       ps_at Rec (stage_step s e) = to /\
       ps_recs Rec (stage_step s e) = firstn to (ps_recs Rec s) /\
       ps_ledger Rec (stage_step s e) = ps_ledger Rec s /\
       ps_returns Rec (stage_step s e) = ps_returns Rec s /\
       ps_status Rec (stage_step s e) = PassOpen).
  Proof.
    intros s e. destruct e as [r o | to why].
    - unfold stage_step. destruct (ps_status Rec s) eqn:Es.
      2, 3: left; repeat split; reflexivity.
      destruct (after_budget_keeps Rec (stage_judge s r) o) as (A1 & A2 & A3 & A4).
      rewrite A1, A2, A3, A4.
      unfold stage_judge.
      destruct (rule (ps_at Rec s) (stage_view (ps_recs Rec s) (ps_at Rec s)) r)
        as [| |to why] eqn:Ev.
      + left. unfold spend_round.
        destruct (S (ps_round Rec s) <? rounds_per_step B); repeat split; reflexivity.
      + right; left. exists r, o. repeat split; first [reflexivity | assumption].
      + destruct (stage_return_allowed (ps_at Rec s) to why) eqn:Ea.
        * destruct (stage_return_allowed_spec _ _ _ Ea) as [Hin Hwhy].
          destruct (ps_returns Rec s <? returns_per_pass B) eqn:Eb.
          -- right; right; left. exists r, o, to, why.
             repeat split; first [reflexivity | assumption].
          -- left. repeat split; reflexivity.
        * left. unfold spend_round.
          destruct (S (ps_round Rec s) <? rounds_per_step B); repeat split; reflexivity.
    - unfold stage_step. destruct (operator_may Rec s to && nonempty why) eqn:Em.
      + apply andb_prop in Em as [Hm Hn].
        right; right; right. exists to, why.
        repeat split; first [reflexivity | assumption | exact (nonempty_true _ _ Hn)].
      + left. repeat split; reflexivity.
  Qed.

  (** Every stage before [ps_at] holds an accepted record judged over its view. *)
  Theorem stage_no_skip : forall s, StageInv s -> forall k, k < ps_at Rec s ->
    exists r, nth_error (ps_recs Rec s) k = Some r /\
      rule k (stage_view (ps_recs Rec s) k) r = VAccept.
  Proof.
    intros s (Hlen & _ & _ & _ & Hrule & _ & _) k Hk.
    destruct (nth_error (ps_recs Rec s) k) as [r|] eqn:E.
    - exists r. split; [reflexivity | exact (Hrule k r E)].
    - apply nth_error_None in E. lia.
  Qed.

  (** One event moves the pointer at most one stage forward. *)
  Theorem stage_pointer_moves_by_one : returns_go_earlier ->
    forall s e, StageInv s -> ps_at Rec (stage_step s e) <= S (ps_at Rec s).
  Proof.
    intros Hre s e HI.
    destruct (stage_step_cases s e) as
      [(A & _) | [(r & o & _ & _ & _ & A & _) |
       [(r & o & to & why & _ & Ho & _ & Hin & _ & A & _) |
        (to & why & _ & Hm & _ & A & _)]]];
      rewrite A.
    - lia.
    - lia.
    - destruct HI as (_ & Hop & _).
      pose proof (Hre (ps_at Rec s) to (Hop Ho) Hin). lia.
    - unfold operator_may in Hm.
      destruct (ps_status Rec s);
        [apply Nat.ltb_lt in Hm | apply Nat.ltb_lt in Hm | apply Nat.leb_le in Hm]; lia.
  Qed.

  (** The pointer advances only when a submitted record is accepted by [rule]. *)
  Theorem stage_ahead_only_by_acceptance : returns_go_earlier ->
    forall s e, StageInv s -> ps_at Rec (stage_step s e) = S (ps_at Rec s) ->
    exists r o, e = ERecord Rec r o /\
      rule (ps_at Rec s) (stage_view (ps_recs Rec s) (ps_at Rec s)) r = VAccept.
  Proof.
    intros Hre s e HI H.
    destruct (stage_step_cases s e) as
      [(A & _) | [(r & o & He & _ & Hr & _) |
       [(r & o & to & why & _ & Ho & _ & Hin & _ & A & _) |
        (to & why & _ & Hm & _ & A & _)]]].
    - lia.
    - exists r, o. split; assumption.
    - destruct HI as (_ & Hop & _).
      pose proof (Hre (ps_at Rec s) to (Hop Ho) Hin). lia.
    - unfold operator_may in Hm.
      destruct (ps_status Rec s);
        [apply Nat.ltb_lt in Hm | apply Nat.ltb_lt in Hm | apply Nat.leb_le in Hm]; lia.
  Qed.

  (* ---------------------------------------------------------------- *)
  (** *** 1.3. Returns                                                *)
  (* ---------------------------------------------------------------- *)

  (** Every backward move of the pointer is a return carrying a non-empty
      list of reasons, either allowed by [ret] on a record or sent by the
      operator. *)
  Theorem stage_back_moves_are_returns : forall s e,
    ps_at Rec (stage_step s e) < ps_at Rec s ->
    (exists r o to why, e = ERecord Rec r o /\
       rule (ps_at Rec s) (stage_view (ps_recs Rec s) (ps_at Rec s)) r = VReturn to why /\
       In to (ret (ps_at Rec s)) /\ why <> [] /\ ps_at Rec (stage_step s e) = to) \/
    (exists to why, e = EOperator Rec to why /\ why <> [] /\
       ps_at Rec (stage_step s e) = to).
  Proof.
    intros s e H.
    destruct (stage_step_cases s e) as
      [(A & _) | [(r & o & _ & _ & _ & A & _) |
       [(r & o & to & why & He & _ & Hr & Hin & Hw & A & _) |
        (to & why & He & _ & Hw & A & _)]]].
    - lia.
    - lia.
    - left. exists r, o, to, why.
      split; [exact He | split; [exact Hr | split; [exact Hin | split; [exact Hw | exact A]]]].
    - right. exists to, why.
      split; [exact He | split; [exact Hw | exact A]].
  Qed.

  (** An operator return with an empty reason list is refused. *)
  Theorem stage_return_without_reason_refused : forall s to,
    stage_step s (EOperator Rec to []) = s.
  Proof.
    intros s to. unfold stage_step. simpl. rewrite andb_false_r. reflexivity.
  Qed.

  (** A record asking for a return outside [ret] or without a reason is
      treated as a blocked round: the pointer does not move. *)
  Theorem stage_return_outside_table_blocked : forall s r o to why,
    ps_status Rec s = PassOpen ->
    rule (ps_at Rec s) (stage_view (ps_recs Rec s) (ps_at Rec s)) r = VReturn to why ->
    stage_return_allowed (ps_at Rec s) to why = false ->
    ps_at Rec (stage_step s (ERecord Rec r o)) = ps_at Rec s.
  Proof.
    intros s r o to why Ho Hr Ha. unfold stage_step. rewrite Ho.
    destruct (after_budget_keeps Rec (stage_judge s r) o) as (A & _). rewrite A.
    unfold stage_judge. rewrite Hr, Ha. unfold spend_round.
    destruct (S (ps_round Rec s) <? rounds_per_step B); reflexivity.
  Qed.

  (* ---------------------------------------------------------------- *)
  (** *** 1.4. Termination                                            *)
  (* ---------------------------------------------------------------- *)

  (** Going earlier implies staying inside [0..last]. *)
  Theorem earlier_returns_stay_inside : returns_go_earlier -> returns_stay_inside.
  Proof.
    intros H k j Hk Hj. pose proof (H k j Hk Hj). lia.
  Qed.

  Lemma stage_spend_decreases : forall s,
    ps_status Rec (spend_round Rec B s) = PassOpen ->
    stage_work_left (spend_round Rec B s) < stage_work_left s.
  Proof.
    intros s H. revert H. unfold spend_round.
    destruct (S (ps_round Rec s) <? rounds_per_step B) eqn:E; intro H.
    - apply Nat.ltb_lt in E. unfold stage_work_left. cbn [ps_at ps_round ps_returns].
      apply Nat.add_lt_mono_l. lia.
    - discriminate H.
  Qed.

  Lemma stage_accept_decreases : forall s r,
    ps_at Rec s <= last ->
    stage_work_left (stage_accept s r) < stage_work_left s.
  Proof.
    intros s r H. unfold stage_work_left, stage_accept.
    cbn [ps_at ps_round ps_returns].
    replace (S last - ps_at Rec s) with (S (S last - S (ps_at Rec s))) by lia.
    rewrite (Nat.mul_succ_l (S last - S (ps_at Rec s)) (S (rounds_per_step B))).
    generalize ((S last - S (ps_at Rec s)) * S (rounds_per_step B)) as q.
    generalize ((returns_per_pass B - ps_returns Rec s) *
                ((last + 2) * S (rounds_per_step B))) as p.
    intros p q. lia.
  Qed.

  Lemma stage_go_back_decreases : forall s to,
    ps_returns Rec s < returns_per_pass B ->
    to <= last ->
    stage_work_left (go_back Rec s to (S (ps_returns Rec s))) < stage_work_left s.
  Proof.
    intros s to H1 H2. unfold stage_work_left, go_back.
    cbn [ps_at ps_round ps_returns].
    replace (returns_per_pass B - ps_returns Rec s)
      with (S (returns_per_pass B - S (ps_returns Rec s))) by lia.
    rewrite (Nat.mul_succ_l (returns_per_pass B - S (ps_returns Rec s))
                            ((last + 2) * S (rounds_per_step B))).
    assert (Hq : (S last - to) * S (rounds_per_step B) <=
                 S last * S (rounds_per_step B))
      by (apply Nat.mul_le_mono_r; lia).
    assert (Hm : (last + 2) * S (rounds_per_step B) =
                 S last * S (rounds_per_step B) + S (rounds_per_step B)).
    { replace (last + 2) with (S (S last)) by lia.
      apply Nat.mul_succ_l. }
    revert Hq Hm.
    generalize ((returns_per_pass B - S (ps_returns Rec s)) *
                ((last + 2) * S (rounds_per_step B))) as p.
    generalize ((last + 2) * S (rounds_per_step B)) as m2.
    generalize (S last * S (rounds_per_step B)) as m1.
    generalize ((S last - to) * S (rounds_per_step B)) as q.
    generalize ((S last - ps_at Rec s) * S (rounds_per_step B)) as q'.
    intros q' q m1 m2 p Hq Hm. lia.
  Qed.

  Lemma stage_judge_open_step : returns_stay_inside -> forall s r,
    ps_at Rec s <= last ->
    ps_status Rec s = PassOpen ->
    ps_status Rec (stage_judge s r) = PassOpen ->
    ps_at Rec (stage_judge s r) <= last /\
    stage_work_left (stage_judge s r) < stage_work_left s.
  Proof.
    intros Hrsi s r Hat Ho Hj. revert Hj. unfold stage_judge.
    destruct (rule (ps_at Rec s) (stage_view (ps_recs Rec s) (ps_at Rec s)) r)
      as [| |to why] eqn:Ev; intro Hj.
    - split.
      + unfold spend_round in Hj |- *.
        destruct (S (ps_round Rec s) <? rounds_per_step B); [exact Hat | discriminate Hj].
      + apply stage_spend_decreases. exact Hj.
    - split.
      + unfold stage_accept in Hj |- *. cbn [ps_at ps_status] in Hj |- *.
        destruct (ps_at Rec s =? last) eqn:El; [discriminate Hj|].
        apply Nat.eqb_neq in El. lia.
      + apply stage_accept_decreases. exact Hat.
    - revert Hj. destruct (stage_return_allowed (ps_at Rec s) to why) eqn:Ea; intro Hj.
      + destruct (stage_return_allowed_spec _ _ _ Ea) as [Hin _].
        pose proof (Hrsi (ps_at Rec s) to Hat Hin) as Hto.
        revert Hj. destruct (ps_returns Rec s <? returns_per_pass B) eqn:Eb; intro Hj.
        * apply Nat.ltb_lt in Eb. split.
          -- exact Hto.
          -- apply stage_go_back_decreases; [exact Eb | exact Hto].
        * discriminate Hj.
      + split.
        * unfold spend_round in Hj |- *.
          destruct (S (ps_round Rec s) <? rounds_per_step B); [exact Hat | discriminate Hj].
        * apply stage_spend_decreases. exact Hj.
  Qed.

  Lemma stage_record_open_step : returns_stay_inside -> forall s r o,
    ps_at Rec s <= last ->
    ps_status Rec s = PassOpen ->
    ps_status Rec (stage_step s (ERecord Rec r o)) = PassOpen ->
    ps_at Rec (stage_step s (ERecord Rec r o)) <= last /\
    stage_work_left (stage_step s (ERecord Rec r o)) < stage_work_left s.
  Proof.
    intros Hrsi s r o Hat Ho Ho'.
    assert (E : stage_step s (ERecord Rec r o) = after_budget Rec (stage_judge s r) o)
      by (unfold stage_step; rewrite Ho; reflexivity).
    rewrite E in *.
    pose proof (after_budget_open Rec _ _ Ho') as E2.
    rewrite E2 in Ho' |- *.
    apply (stage_judge_open_step Hrsi); assumption.
  Qed.

  Lemma stage_records_on_ended : forall es s,
    ps_status Rec s <> PassOpen ->
    forallb (is_record Rec) es = true ->
    stage_run s es = s.
  Proof.
    induction es as [|e es IH]; intros s Hs Hr; [reflexivity|].
    destruct e as [r o | to why]; simpl in Hr; [|discriminate Hr].
    change (stage_run s (ERecord Rec r o :: es))
      with (stage_run (stage_step s (ERecord Rec r o)) es).
    assert (E : stage_step s (ERecord Rec r o) = s).
    { unfold stage_step. destruct (ps_status Rec s) eqn:Es;
        [exfalso; apply Hs; reflexivity | reflexivity | reflexivity]. }
    rewrite E. apply IH; assumption.
  Qed.

  (** Any stream of record submissions longer than [stage_work_left s] brings
      an open process within [0..last] to a non-open status. *)
  Theorem stage_run_ends : returns_stay_inside ->
    forall es s, ps_at Rec s <= last -> ps_status Rec s = PassOpen ->
    forallb (is_record Rec) es = true -> stage_work_left s < length es ->
    ps_status Rec (stage_run s es) <> PassOpen.
  Proof.
    intro Hrsi.
    induction es as [|e es IH]; intros s Hat Ho Hr Hl.
    - simpl in Hl. lia.
    - change (length (e :: es)) with (S (length es)) in Hl.
      change (stage_run s (e :: es)) with (stage_run (stage_step s e) es).
      destruct e as [r o | to why]; simpl in Hr; [|discriminate Hr].
      destruct (ps_status Rec (stage_step s (ERecord Rec r o))) eqn:E.
      + destruct (stage_record_open_step Hrsi s r o Hat Ho E) as [Hat' Hw'].
        apply IH; [exact Hat' | exact E | exact Hr | lia].
      + rewrite stage_records_on_ended;
          [rewrite E; discriminate | rewrite E; discriminate | exact Hr].
      + rewrite stage_records_on_ended;
          [rewrite E; discriminate | rewrite E; discriminate | exact Hr].
  Qed.

  (** A finished process either closed at [S last] or stopped at a named
      stage within [0..last]. *)
  Theorem stage_run_ends_named : forall s,
    StageInv s -> ps_status Rec s <> PassOpen ->
    (ps_status Rec s = PassClosed /\ ps_at Rec s = S last) \/
    (exists w, ps_status Rec s = PassStopped w /\
       stop_step w = ps_at Rec s /\ ps_at Rec s <= last).
  Proof.
    intros s HI H.
    destruct (ps_status Rec s) eqn:E.
    - exfalso. apply H. reflexivity.
    - left. split; [reflexivity|]. destruct HI as (_ & _ & Hcl & _). exact (Hcl E).
    - right. exists why. destruct HI as (_ & _ & _ & Hst & _).
      destruct (Hst why E) as [A1 A2].
      split; [reflexivity | split; assumption].
  Qed.

  (** Initial work bound at [start]. *)
  Theorem stage_start_work_left :
    stage_work_left (start Rec) =
      returns_per_pass B * ((last + 2) * S (rounds_per_step B))
      + S last * S (rounds_per_step B) + rounds_per_step B.
  Proof.
    unfold stage_work_left, start. cbn [ps_at ps_round ps_returns].
    rewrite !Nat.sub_0_r. reflexivity.
  Qed.

  (* ---------------------------------------------------------------- *)
  (** *** 1.5. Grounds, record, ledger and ordered dependence         *)
  (* ---------------------------------------------------------------- *)

  (** When the process closes, every stage [0..last] holds a record accepted
      by its rule over its view. *)
  Theorem stage_result_rests_on_grounds : forall s,
    StageInv s -> ps_status Rec s = PassClosed ->
    forall k, k <= last ->
    exists r, nth_error (ps_recs Rec s) k = Some r /\
      rule k (stage_view (ps_recs Rec s) k) r = VAccept.
  Proof.
    intros s HI Hc k Hk. pose proof HI as (_ & _ & Hcl & _).
    apply (stage_no_skip s HI). rewrite (Hcl Hc). lia.
  Qed.

  (** Two records receiving the same verdict from [rule] produce the same
      status tuple. *)
  Theorem stage_status_is_rule_of_record : forall s r1 r2 o,
    rule (ps_at Rec s) (stage_view (ps_recs Rec s) (ps_at Rec s)) r1 =
    rule (ps_at Rec s) (stage_view (ps_recs Rec s) (ps_at Rec s)) r2 ->
    status_part Rec (stage_step s (ERecord Rec r1 o)) =
    status_part Rec (stage_step s (ERecord Rec r2 o)).
  Proof.
    intros s r1 r2 o H. unfold stage_step.
    destruct (ps_status Rec s) eqn:Es; try reflexivity.
    unfold stage_judge. rewrite H.
    destruct (rule (ps_at Rec s) (stage_view (ps_recs Rec s) (ps_at Rec s)) r2)
      as [| |to why].
    - reflexivity.
    - unfold after_budget, stage_accept, status_part, set_status. simpl.
      destruct (ps_at Rec s =? last); [reflexivity | destruct o; reflexivity].
    - reflexivity.
  Qed.

  (** An accepted record at stage [j] remains unchanged as long as the
      pointer stays strictly above [j]. *)
  Theorem stage_accepted_kept_unless_return : forall s e j,
    StageInv s -> j < ps_at Rec s -> j < ps_at Rec (stage_step s e) ->
    nth_error (ps_recs Rec (stage_step s e)) j = nth_error (ps_recs Rec s) j.
  Proof.
    intros s e j HI Hj Hj'.
    destruct (stage_step_cases s e) as
      [(_ & R & _) | [(r & o & _ & _ & _ & _ & R & _) |
       [(r & o & to & why & _ & _ & _ & _ & _ & A & R & _) |
        (to & why & _ & _ & _ & A & R & _)]]];
      rewrite R.
    - reflexivity.
    - destruct HI as (Hlen & _). apply nth_error_app1. lia.
    - apply nth_error_firstn_lt. lia.
    - apply nth_error_firstn_lt. lia.
  Qed.

  (** Every step only appends to [ps_ledger]. *)
  Theorem stage_ledger_only_appended : forall s e,
    exists l, ps_ledger Rec (stage_step s e) = ps_ledger Rec s ++ l.
  Proof.
    intros s e.
    destruct (stage_step_cases s e) as
      [(_ & _ & L & _) | [(r & o & _ & _ & _ & _ & _ & L & _) |
       [(r & o & to & why & _ & _ & _ & _ & _ & _ & _ & L & _) |
        (to & why & _ & _ & _ & _ & _ & L & _)]]].
    - exists []. rewrite L, app_nil_r. reflexivity.
    - exists [(ps_at Rec s, r)]. exact L.
    - exists []. rewrite L, app_nil_r. reflexivity.
    - exists []. rewrite L, app_nil_r. reflexivity.
  Qed.

  Lemma stage_chain_earlier : grounds_earlier ->
    forall a b : {k : nat | k <= last},
      clos_trans {k : nat | k <= last}
        (fun x y => In (proj1_sig x) (tk (proj1_sig y))) a b ->
      proj1_sig a < proj1_sig b.
  Proof.
    intros Hge a b H.
    induction H as [x y Hxy | x y z _ IH1 _ IH2].
    - exact (Hge (proj1_sig y) (proj1_sig x) (proj2_sig y) Hxy).
    - lia.
  Qed.

  (** Under [grounds_earlier], the dependence relation on [{k : nat | k <= last}]
      satisfies [OrderedDependence] (no stage transitively depends on itself). *)
  Theorem stage_table_is_ordered : grounds_earlier ->
    OrderedDependence {k : nat | k <= last}
      (fun a b => In (proj1_sig a) (tk (proj1_sig b))).
  Proof.
    intros Hge x H.
    pose proof (stage_chain_earlier Hge x x H). lia.
  Qed.

  (** Any stage table satisfying [grounds_earlier] forms an L2 [FunctionalSystem]
      whose elements are the stages [0..last] at level L1. *)
  Definition stage_system (Hge : grounds_earlier) : FunctionalSystem L2 :=
    {| fs_constitution := OrderedDependence;
       fs_domain := {k : nat | k <= last};
       fs_relations := fun a b => In (proj1_sig a) (tk (proj1_sig b));
       fs_functional := stage_table_is_ordered Hge;
       fs_element_level := fun _ => L1;
       fs_level_valid := fun _ => L1_lt_L2 |}.

  Theorem stage_table_is_a_system : forall Hge : grounds_earlier,
    get_Elements (stage_system Hge) = {k : nat | k <= last} /\
    (forall a b : {k : nat | k <= last},
       get_Roles (stage_system Hge) a b <-> In (proj1_sig a) (tk (proj1_sig b))) /\
    get_Rules (stage_system Hge).
  Proof.
    intro Hge. split; [reflexivity|]. split.
    - intros a b. apply iff_refl.
    - exact (stage_table_is_ordered Hge).
  Qed.
End StageTable.

(* ================================================================== *)
(** ** 2. Bridge to the eight-step pass of reasoning                  *)
(* ================================================================== *)

Theorem pass_table_grounds : grounds_earlier answer_step takes.
Proof.
  intros k j _ H. exact (takes_earlier k j H).
Qed.

Theorem pass_table_returns : returns_go_earlier answer_step returns_by_record.
Proof.
  intros k j _ H. exact (returns_earlier k j H).
Qed.

Theorem pass_step_is_stage_step : forall Rec B rule s e,
  stage_step answer_step takes returns_by_record Rec B rule s e =
  kstep Rec B rule s e.
Proof.
  intros Rec B rule s e. reflexivity.
Qed.

Theorem pass_run_is_stage_run : forall Rec B rule es s,
  stage_run answer_step takes returns_by_record Rec B rule s es =
  run Rec B rule s es.
Proof.
  intros Rec B rule es.
  induction es as [|e es IH]; intro s; simpl; [reflexivity | apply IH].
Qed.

Theorem pass_inv_is_stage_inv : forall Rec B rule s,
  StageInv answer_step takes Rec B rule s <-> Inv Rec B rule s.
Proof.
  intros Rec B rule s. apply iff_refl.
Qed.

Theorem pass_work_is_stage_work : forall Rec B s,
  stage_work_left answer_step Rec B s = work_left Rec B s.
Proof.
  intros Rec B s. reflexivity.
Qed.

(* ================================================================== *)
(** ** 3. Why each table condition is needed: three counterexamples   *)
(* ================================================================== *)

(** Without [returns_go_earlier] (even when [returns_stay_inside] holds),
    a return going forward can skip a stage and still close the process. *)
Theorem forward_return_loses_a_ground :
  exists last ret (rule : nat -> list (nat * option bool) -> bool -> Verdict) es,
    returns_stay_inside last ret /\
    let s := stage_run last (fun _ => []) ret bool table_budgets rule (start bool) es in
    ps_status bool s = PassClosed /\
    exists k, k <= last /\ nth_error (ps_recs bool s) k = None.
Proof.
  exists 1,
    (fun k => match k with 0 => [1] | _ => [] end),
    (fun k (_ : list (nat * option bool)) (_ : bool) =>
       match k with 0 => VReturn 1 [0] | _ => VAccept end),
    [ERecord bool true false; ERecord bool true false].
  split.
  - intros k j Hk Hj.
    destruct k as [|[|k]]; simpl in Hj;
      [destruct Hj as [Hj|Hj]; [subst; lia | contradiction]
      | contradiction
      | lia].
  - simpl. split; [reflexivity|].
    exists 1. split; [lia | reflexivity].
Qed.

(** Without [grounds_earlier], a stage reading a later stage can pass its
    rule when judged (while the later slot is [None]) and violate its rule
    once the process closes (after the later slot becomes [Some _]). *)
Theorem late_ground_breaks_acceptance :
  exists last tk (rule : nat -> list (nat * option bool) -> bool -> Verdict) es,
    let s := stage_run last tk (fun _ => []) bool table_budgets rule (start bool) es in
    ps_status bool s = PassClosed /\
    exists k r, k <= last /\ nth_error (ps_recs bool s) k = Some r /\
      rule k (stage_view tk bool (ps_recs bool s) k) r <> VAccept.
Proof.
  exists 1,
    (fun k => match k with 0 => [1] | _ => [] end),
    (fun k (v : list (nat * option bool)) (_ : bool) =>
       match k, v with
       | 0, (_, Some _) :: _ => VBlock
       | _, _ => VAccept
       end),
    [ERecord bool true false; ERecord bool true false].
  simpl. split; [reflexivity|].
  exists 0, true. split; [lia|]. split; [reflexivity|]. discriminate.
Qed.

Lemma outside_return_open_from :
  forall m s,
    1 <= ps_at bool s ->
    ps_status bool s = PassOpen ->
    ps_status bool
      (stage_run 0 (fun _ => []) (fun k => match k with 0 => [1] | _ => [] end)
         bool table_budgets
         (fun k (_ : list (nat * option bool)) (_ : bool) =>
            match k with 0 => VReturn 1 [0] | _ => VAccept end)
         s (repeat (ERecord bool true false) m)) = PassOpen.
Proof.
  induction m as [|m IH]; intros s Hat Ho; [exact Ho|].
  cbn [repeat stage_run fold_left].
  assert (E :
    stage_step 0 (fun _ => []) (fun k => match k with 0 => [1] | _ => [] end)
      bool table_budgets
      (fun k (_ : list (nat * option bool)) (_ : bool) =>
         match k with 0 => VReturn 1 [0] | _ => VAccept end)
      s (ERecord bool true false)
    = stage_accept 0 bool s true).
  { unfold stage_step. rewrite Ho. unfold stage_judge.
    destruct (ps_at bool s) as [|k] eqn:Ek; [lia|].
    unfold after_budget.
    destruct (ps_status bool (stage_accept 0 bool s true)); reflexivity. }
  rewrite E. apply IH.
  - unfold stage_accept; simpl. lia.
  - unfold stage_accept; simpl.
    destruct (ps_at bool s) as [|k]; [lia | reflexivity].
Qed.

(** Without [returns_stay_inside], a return past [last] pushes the pointer
    beyond the closing test [ps_at =? last], so the process remains open
    after any number of record submissions. *)
Theorem outside_return_never_ends :
  exists last ret (rule : nat -> list (nat * option bool) -> bool -> Verdict),
    forall n,
      ps_status bool
        (stage_run last (fun _ => []) ret bool table_budgets rule (start bool)
           (repeat (ERecord bool true false) n)) = PassOpen.
Proof.
  exists 0,
    (fun k => match k with 0 => [1] | _ => [] end),
    (fun k (_ : list (nat * option bool)) (_ : bool) =>
       match k with 0 => VReturn 1 [0] | _ => VAccept end).
  intros [|m]; [reflexivity|].
  simpl. apply outside_return_open_from; [simpl; lia | reflexivity].
Qed.

(* ================================================================== *)
(** ** 4. Examples: one-stage table and the four-stage audit table    *)
(* ================================================================== *)

Theorem one_stage_closes : forall Rec B rule r,
  rule 0 [] r = VAccept ->
  let s := stage_run 0 (fun _ => []) (fun _ => []) Rec B rule (start Rec)
             [ERecord Rec r false] in
  ps_status Rec s = PassClosed /\ ps_ledger Rec s = [(0, r)].
Proof.
  intros Rec B rule r Hr.
  unfold stage_run, stage_step, stage_judge, stage_view, start; simpl.
  rewrite Hr. simpl. split; reflexivity.
Qed.

(** The table of the audit: 0 read, 1 compare, 2 hand over, 3 accept. *)
Definition audit_takes (k : nat) : list nat :=
  match k with 1 => [0] | 2 => [0; 1] | 3 => [0; 1; 2] | _ => [] end.
Definition audit_returns (k : nat) : list nat :=
  match k with 3 => [0; 1; 2] | _ => [] end.
(** An example rule: at acceptance [false] sends the work back to the comparison. *)
Definition audit_rule (k : nat) (_ : list (nat * option bool)) (r : bool) : Verdict :=
  match k, r with 3, false => VReturn 1 [0] | _, _ => VAccept end.

Theorem audit_table_fits :
  grounds_earlier 3 audit_takes /\ returns_go_earlier 3 audit_returns.
Proof.
  split.
  - intros k j _ Hj.
    destruct k as [|[|[|[|k]]]]; simpl in Hj;
      repeat (destruct Hj as [Hj|Hj]; [subst; lia|]); contradiction.
  - intros k j _ Hj.
    destruct k as [|[|[|[|k]]]]; simpl in Hj;
      repeat (destruct Hj as [Hj|Hj]; [subst; lia|]); contradiction.
Qed.

Theorem audit_only_acceptance_returns :
  forall k to, In to (audit_returns k) -> k = 3 /\ to < 3.
Proof.
  intros k to H.
  destruct k as [|[|[|[|k]]]]; simpl in H;
    repeat (destruct H as [H|H]; [subst; split; [reflexivity | lia]|]);
    contradiction.
Qed.

Theorem audit_start_work :
  forall Rec, stage_work_left 3 Rec table_budgets (start Rec) = 119.
Proof.
  intro Rec. reflexivity.
Qed.

Theorem audit_return_and_close :
  let s := stage_run 3 audit_takes audit_returns bool table_budgets audit_rule (start bool)
             (map (fun r => ERecord bool r false)
                [true; true; true; false; true; true; true]) in
  ps_status bool s = PassClosed /\
  ps_returns bool s = 1 /\
  map fst (ps_ledger bool s) = [0; 1; 2; 1; 2; 3].
Proof.
  vm_compute. split; [reflexivity | split; reflexivity].
Qed.
