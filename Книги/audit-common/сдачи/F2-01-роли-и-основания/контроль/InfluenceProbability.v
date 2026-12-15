(* A cue and one fixed outcome: does the defender intercept the pass?
   Each scenario is evaluated with and without the cue, with the same
   weight. The pairing is a model input, not an inference from observing
   two success rates in different populations. *)
From Stdlib Require Import List QArith Lqa.
From ToS.foundation Require Import KnowledgeProbabilityKolmogorov.
From ToS.stdlib Require Import ConditionalProbability.
Import ListNotations.
Open Scope Q_scope.

Module CueEffect.
  (* Classify by success in the two versions of a single scenario. *)
  Inductive Outcome := Both | Helped | Hindered | Neither.
  Definition weights := Outcome -> Q.
  Definition valid (p : weights) :=
    (forall o, 0 <= p o) /\
    qsum p [Helped; Hindered; Both; Neither] == 1.

  Definition uncued (p : weights) := qsum p [Both; Hindered].
  Definition cued (p : weights) := qsum p [Both; Helped].
  Definition delta p := cued p - uncued p.
  Definition changed (p : weights) := qsum p [Helped; Hindered].

  Theorem net_effect : forall p, delta p == p Helped - p Hindered.
  Proof. intro p. unfold delta, cued, uncued, qsum. cbn. ring. Qed.

  Theorem zero_net_iff : forall p, delta p == 0 <-> p Helped == p Hindered.
  Proof. intro p. rewrite net_effect. split; intro H; lra. Qed.

  (* Comparing the net gains needs only the two success rates for
     each defender, even if some scenarios are made worse. *)
  Theorem same_cued_rate : forall a b, cued a == cued b ->
    (delta b < delta a <-> uncued a < uncued b).
  Proof. unfold delta. intros a b H. split; intro I; lra. Qed.

  Theorem change_bounds : forall p, valid p ->
    0 <= changed p /\ changed p <= 1 /\
    - changed p <= delta p /\ delta p <= changed p.
  Proof.
    intros p [H N].
    pose proof (event_in_unit p [Helped; Hindered] [Both; Neither]
      (fun o _ => H o) N) as [Lo Hi].
    split; [exact Lo|]. split; [exact Hi|].
    rewrite net_effect. unfold changed, qsum. cbn.
    pose proof (H Helped). pose proof (H Hindered). split; lra.
  Qed.

  Theorem change_equals_net_iff : forall p,
    changed p == delta p <-> p Hindered == 0.
  Proof.
    intro p. rewrite net_effect. unfold changed, qsum. cbn. split; intro H; lra.
  Qed.

  (* Concrete rational distributions for illustration only. *)
  Definition table (b h d n : Q) : weights :=
    fun o => match o with
             | Both => b | Helped => h | Hindered => d | Neither => n
             end.
  Definition defender_a := table (2#10) (7#10) 0 (1#10).
  Definition defender_b := table (8#10) (1#10) 0 (1#10).

  Local Ltac check_table :=
    split; [intros []; vm_compute; discriminate | reflexivity].

  Example two_defenders :
    valid defender_a /\ valid defender_b /\
    uncued defender_a == 2#10 /\ uncued defender_b == 8#10 /\
    cued defender_a == 9#10 /\ cued defender_b == 9#10 /\
    delta defender_a == 7#10 /\ delta defender_b == 1#10.
  Proof.
    split; [check_table|]. split; [check_table|]. repeat split; reflexivity.
  Qed.

  (* Identical success probabilities can conceal opposite changes in
     different scenarios. No conclusion about response time is implied. *)
  Definition stable := table (8#10) 0 0 (2#10).
  Definition offsetting := table (6#10) (2#10) (2#10) 0.

  Example equal_rates_different_changes :
    valid stable /\ valid offsetting /\
    uncued stable == 8#10 /\ cued stable == 8#10 /\
    uncued offsetting == 8#10 /\ cued offsetting == 8#10 /\
    delta stable == 0 /\ delta offsetting == 0 /\
    changed stable == 0 /\ changed offsetting == 4#10.
  Proof.
    split; [check_table|]. split; [check_table|]. repeat split; reflexivity.
  Qed.

  (* For this binary objective, changed measures how often the cue
     alters the outcome. Its signed contribution to success is delta.
     The baseline limits how many failures can turn into successes
     and how many successes can be lost. *)
  Theorem attainable_effect : forall b m d : Q,
    (exists p, valid p /\ uncued p == b /\ changed p == m /\ delta p == d)
    <-> (-m <= d /\ d <= m /\ m - 2*b <= d /\ d <= 2*(1-b) - m).
  Proof.
    intros b m d. split.
    - intros [p [[W N] [B [M D]]]].
      pose proof (W Both). pose proof (W Helped).
      pose proof (W Hindered). pose proof (W Neither).
      unfold delta, uncued, cued, changed, qsum in B, M, D, N.
      cbn [fold_right] in B, M, D, N. repeat split; lra.
    - intros [L [U [F G]]].
      (* The helped and hindered shares have sum m and difference d. *)
      exists (table (b - (m-d)*(1#2)) ((m+d)*(1#2))
                    ((m-d)*(1#2)) (1-b - (m+d)*(1#2))).
      unfold valid, delta, uncued, cued, changed, qsum.
      split.
      + split.
        * intros []; cbn [table]; lra.
        * cbn [fold_right table]. lra.
      + cbn [fold_right table]. repeat split; lra.
  Qed.

  (* At an 80% baseline only 20% can be rescued. If 40% of outcomes
     change, at least 20% are lost, so a net gain is impossible. *)
  Example previous_baseline : forall d,
    (exists p, valid p /\ uncued p == 8#10 /\ changed p == 4#10 /\ delta p == d)
    <-> (-(4#10) <= d /\ d <= 0).
  Proof.
    intro d. rewrite attainable_effect.
    split; intros; repeat split; lra.
  Qed.

  (* Fix the same 50% baseline and 80% change rate across all three
     examples. Each direction of change has its own probability. *)
  Definition helpful := table (2#10) (5#10) (3#10) 0.
  Definition balanced := table (1#10) (4#10) (4#10) (1#10).
  Definition harmful := table 0 (3#10) (5#10) (2#10).
  Definition comparison p d :=
    valid p /\ uncued p == 5#10 /\ changed p == 8#10 /\ delta p == d.
  Example same_change_three_effects :
    comparison helpful (2#10) /\ comparison balanced 0 /\
    comparison harmful (-(2#10)).
  Proof.
    split; [|split].
    all: unfold comparison; split; [check_table|repeat split; reflexivity].
  Qed.
End CueEffect.

Module Tournament.
  (* Each forecast refers to one strategy and the information available
     at the time of the decision. A title requires qualification. *)
  Definition forecast (qualify after : Q) := qualify * after.

  Theorem title_rule {Event : Type} (P : Event -> Q)
      (inter : Event -> Event -> Event) (title pass : Event) :
    P (inter title pass) == P title -> 0 < P pass ->
    P title == forecast (P pass) (cond_prob_ext Event P inter title pass).
  Proof.
    intros Req Pos. unfold forecast. rewrite <- Req, Qmult_comm.
    exact (cond_prob_chain Event P inter title pass Pos).
  Qed.

  (* Solving for the unknown conditional chance gives the boundary
     at which the alternative overtakes the reference strategy. *)
  Theorem threshold : forall baseline qualify after,
    0 < qualify ->
    (baseline < forecast qualify after <-> baseline / qualify < after).
  Proof.
    intros b q a Pos. unfold forecast. rewrite Qmult_comm. split.
    - apply Qlt_shift_div_r. exact Pos.
    - intro H. apply (Qmult_lt_compat_r _ _ q Pos) in H.
      assert (E : b / q * q == b) by (field; lra). now rewrite E in H.
  Qed.

  (* No independence of qualification and later success, or of the
     sources of uncertainty, is assumed. Bounds need not be tight. *)
  Definition between (lo x hi : Q) := 0 <= lo <= x /\ x <= hi <= 1.
  Lemma bounds : forall l p h u r v,
    between l p h -> between u r v ->
    l * u <= forecast p r <= h * v.
  Proof.
    unfold between, forecast. intros l p h u r v A B.
    split; apply Qmult_le_compat_nonneg; split; lra.
  Qed.

  Theorem separated : forall l1 p1 h1 u1 r1 v1 l2 p2 h2 u2 r2 v2,
    between l1 p1 h1 -> between u1 r1 v1 ->
    between l2 p2 h2 -> between u2 r2 v2 ->
    h1 * v1 < l2 * u2 -> forecast p1 r1 < forecast p2 r2.
  Proof.
    intros l1 p1 h1 u1 r1 v1 l2 p2 h2 u2 r2 v2 A B C D E.
    pose proof (bounds _ _ _ _ _ _ A B).
    pose proof (bounds _ _ _ _ _ _ C D). lra.
  Qed.

  (* Illustrative forecasts only. The incumbent qualifies more often.
     Both youth scenarios improve the conditional chance of winning. *)
  Definition incumbent := forecast (9#10) (1#5).
  Definition youth := forecast (4#5).

  Example keeper_threshold : forall r,
    incumbent < youth r <-> (9#40) < r.
  Proof.
    intro r. unfold youth. rewrite threshold by reflexivity.
    assert (T : incumbent / (4#5) == 9#40) by reflexivity.
    now rewrite T.
  Qed.

  Example unknown_changes_choice :
    (1#5) < (21#100) < (1#4) /\
    youth (21#100) == (168#1000) /\ incumbent == (18#100) /\
    youth (9#40) == incumbent /\ youth (1#4) == (20#100) /\
    youth (21#100) < incumbent < youth (1#4).
  Proof. repeat split; reflexivity. Qed.
End Tournament.

Print Assumptions CueEffect.net_effect.
Print Assumptions CueEffect.zero_net_iff.
Print Assumptions CueEffect.same_cued_rate.
Print Assumptions CueEffect.change_bounds.
Print Assumptions CueEffect.change_equals_net_iff.
Print Assumptions CueEffect.two_defenders.
Print Assumptions CueEffect.equal_rates_different_changes.
Print Assumptions CueEffect.attainable_effect.
Print Assumptions CueEffect.previous_baseline.
Print Assumptions CueEffect.same_change_three_effects.
Print Assumptions Tournament.title_rule.
Print Assumptions Tournament.threshold.
Print Assumptions Tournament.bounds.
Print Assumptions Tournament.separated.
Print Assumptions Tournament.keeper_threshold.
Print Assumptions Tournament.unknown_changes_choice.
