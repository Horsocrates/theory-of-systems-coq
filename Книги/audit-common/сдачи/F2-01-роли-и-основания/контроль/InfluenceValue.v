(* One objective and one unit at a time. Weights of scenarios come from
   InfluenceProbability. The consequence of a realized error comes from
   ErrorPrice. A missed interception alone is not evidence of an error. *)
From Stdlib Require Import List ZArith QArith Lqa.
From ToS.foundation Require Import KnowledgeProbabilityKolmogorov.
Require ErrorPrice InfluenceProbability.
Import ListNotations.
Open Scope Q_scope.

Module InfluenceValue.
  Module E := ErrorPrice.ErrorPrice.
  Module C := InfluenceProbability.CueEffect.

  (* A diagnosed error contributes the negative of its realized cost
     when the objective is to concede fewer goals. A recovery costs
     zero on this measure. No predicted risk is added to actual loss. *)
  Definition contribution (play : E.Play) : Z :=
    match play with
    | E.NoSuchError => 0%Z
    | E.AfterError outcome => (- Z.of_nat (E.price outcome))%Z
    end.

  Theorem realized_cost_once : forall plays,
    fold_right Z.add 0%Z (map contribution plays) =
      (- Z.of_nat (E.total_loss plays))%Z.
  Proof.
    induction plays as [|[|o] tail IH]; [reflexivity|exact IH|].
    change ((- Z.of_nat (E.price o)) + fold_right Z.add 0 (map contribution tail)
            = - Z.of_nat (E.price o + E.total_loss tail))%Z.
    rewrite IH, Nat2Z.inj_add. ring.
  Qed.

  (* Each class is assigned its mean signed difference in team outcome
     between cued and uncued play. A positive number favours the cue.
     The within-class differences require information beyond the rates. *)
  Definition expected (p : C.weights) (effect : C.Outcome -> Q) :=
    qsum (fun o => p o * effect o) [C.Helped; C.Hindered; C.Both; C.Neither].

  (* Restricted example: only changes in interception affect this goal.
     gain and cost are nonnegative magnitudes in the same unit. *)
  Definition by_interception (gain cost : Q) (o : C.Outcome) :=
    match o with
    | C.Helped => gain
    | C.Hindered => -cost
    | C.Both | C.Neither => 0
    end.

  Theorem two_consequences : forall p gain cost,
    expected p (by_interception gain cost) ==
    p C.Helped * gain - p C.Hindered * cost.
  Proof. intros. unfold expected, qsum. cbn [fold_right by_interception]. ring. Qed.

  Theorem unit_consequences : forall p,
    expected p (by_interception 1 1) == C.delta p.
  Proof. intro p. rewrite two_consequences, C.net_effect. ring. Qed.

  Theorem balanced_interceptions : forall gain cost,
    expected C.balanced (by_interception gain cost) == (4#10) * (gain - cost).
  Proof.
    intros. rewrite two_consequences. cbn [C.balanced C.table]. ring.
  Qed.

  Theorem balanced_positive_iff : forall gain cost,
    0 < expected C.balanced (by_interception gain cost) <-> cost < gain.
  Proof. intros. rewrite balanced_interceptions. split; intro H; lra. Qed.

  (* Twenty-five and five percentage points of conditional change
     in goal risk, swapped between groups. These are assumptions. *)
  Example same_interceptions_opposite_goal_effect :
    C.valid C.balanced /\ C.delta C.balanced == 0 /\
    expected C.balanced (by_interception (1#4) (1#20)) == 8#100 /\
    expected C.balanced (by_interception (1#20) (1#4)) == -(8#100).
  Proof.
    pose proof (proj1 (proj2 C.same_change_three_effects)) as [V [_ [_ D]]].
    split; [exact V|]. split; [exact D|]. split; reflexivity.
  Qed.
End InfluenceValue.

Print Assumptions InfluenceValue.realized_cost_once.
Print Assumptions InfluenceValue.two_consequences.
Print Assumptions InfluenceValue.unit_consequences.
Print Assumptions InfluenceValue.balanced_interceptions.
Print Assumptions InfluenceValue.balanced_positive_iff.
Print Assumptions InfluenceValue.same_interceptions_opposite_goal_effect.
