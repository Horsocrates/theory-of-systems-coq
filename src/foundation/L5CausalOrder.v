(** * L5CausalOrder.v — the cone precedence on events is a partial order (the reading: L5 order)
    Elements: CausalEvent, causally_precedes
    Roles:    the cone precedence = a partial order (the reading: L5 ORDER → causal structure)
    Rules:    reflexive, antisymmetric, transitive = partial order
    STATUS:   20 Qed, 0 Admitted, 0 new axioms (what the formulas hold: the closing note)
    Author:   Horsocrates | Date: April 2026

    THE READING: L5 order IS the causal structure (the relation is given by the definition below).
    Events = (site, stage) pairs. Causal precedence requires:
    (1) stage e1 ≤ stage e2 (written in; the reading: time flows forward, L5 arrow)
    (2) |site e2 - site e1| ≤ stage e2 - stage e1 (written in, speed 1; the reading: P4)

    This IS a partial order (reflexive, antisymmetric, transitive).
    A pair of incomparable events exists → no total order (incomparable = spacelike: see the end).
*)

From Stdlib Require Import PeanoNat Lia ZArith.

(* ================================================================ *)
(*  CAUSAL EVENTS                                                    *)
(* ================================================================ *)

Record CausalEvent := mkCE {
  ce_site : nat;
  ce_stage : nat;
}.

(** Causal precedence: stage monotone + spatial distance ≤ temporal distance *)
Definition causally_precedes (e1 e2 : CausalEvent) : Prop :=
  (ce_stage e1 <= ce_stage e2)%nat /\
  (Z.abs (Z.of_nat (ce_site e2) - Z.of_nat (ce_site e1))
   <= Z.of_nat (ce_stage e2 - ce_stage e1))%Z.

(* ================================================================ *)
(*  PARTIAL ORDER PROPERTIES                                         *)
(* ================================================================ *)

Lemma causal_reflexive : forall e, causally_precedes e e.
Proof.
  intro e. unfold causally_precedes. split.
  - lia.
  - rewrite Nat.sub_diag. simpl. lia.
Qed.

Lemma causal_antisymmetric : forall e1 e2,
  causally_precedes e1 e2 -> causally_precedes e2 e1 ->
  ce_stage e1 = ce_stage e2 /\ ce_site e1 = ce_site e2.
Proof.
  intros e1 e2 [Hs1 Hd1] [Hs2 Hd2].
  assert (ce_stage e1 = ce_stage e2) as Heq by lia.
  split; [exact Heq |].
  rewrite Heq in Hd1. rewrite Nat.sub_diag in Hd1. simpl in Hd1.
  rewrite Heq in Hd2. rewrite Nat.sub_diag in Hd2. simpl in Hd2.
  lia.
Qed.

Lemma causal_transitive : forall e1 e2 e3,
  causally_precedes e1 e2 -> causally_precedes e2 e3 ->
  causally_precedes e1 e3.
Proof.
  intros e1 e2 e3 [Hs12 Hd12] [Hs23 Hd23].
  unfold causally_precedes. split.
  - lia.
  - (* Triangle inequality on Z: |x3-x1| ≤ |x2-x1| + |x3-x2| *)
    (* And (s2-s1) + (s3-s2) = s3-s1 *)
    assert (Z.of_nat (ce_stage e3 - ce_stage e1) =
            Z.of_nat (ce_stage e2 - ce_stage e1) +
            Z.of_nat (ce_stage e3 - ce_stage e2))%Z as Hstage.
    { lia. }
    rewrite Hstage.
    assert (Z.abs (Z.of_nat (ce_site e3) - Z.of_nat (ce_site e1)) <=
            Z.abs (Z.of_nat (ce_site e2) - Z.of_nat (ce_site e1)) +
            Z.abs (Z.of_nat (ce_site e3) - Z.of_nat (ce_site e2)))%Z as Htri.
    { lia. }
    lia.
Qed.

Theorem causal_is_partial_order :
  (forall e, causally_precedes e e) /\
  (forall e1 e2, causally_precedes e1 e2 -> causally_precedes e2 e1 ->
    ce_stage e1 = ce_stage e2 /\ ce_site e1 = ce_site e2) /\
  (forall e1 e2 e3, causally_precedes e1 e2 -> causally_precedes e2 e3 ->
    causally_precedes e1 e3).
Proof.
  split; [exact causal_reflexive |
  split; [exact causal_antisymmetric |
  exact causal_transitive]].
Qed.

(* ================================================================ *)
(*  NO BACKWARD CAUSATION (THE FIRST PART OF THE DEFINITION)         *)
(* ================================================================ *)

Lemma no_backward : forall e1 e2,
  (ce_stage e2 < ce_stage e1)%nat -> ~ causally_precedes e1 e2.
Proof.
  intros e1 e2 Hlt [Hs _]. lia.
Qed.

(* ================================================================ *)
(*  SPACELIKE SEPARATION: A PAIR OF INCOMPARABLE EVENTS              *)
(* ================================================================ *)

(** Concrete witness: the events (0,0) and (5,1): the site step is 5, the stage step is 1 *)
Definition origin := mkCE 0 0.
Definition far_event := mkCE 5 1.

Lemma spacelike_not_causal : ~ causally_precedes origin far_event.
Proof.
  unfold causally_precedes, origin, far_event. simpl.
  intros [_ H]. lia.
Qed.

Lemma spacelike_not_causal_rev : ~ causally_precedes far_event origin.
Proof.
  unfold causally_precedes, far_event, origin. simpl.
  intros [H _]. lia.
Qed.

(** These events are INCOMPARABLE in the partial order *)
Theorem spacelike_incomparable :
  ~ causally_precedes origin far_event /\
  ~ causally_precedes far_event origin.
Proof.
  split; [exact spacelike_not_causal | exact spacelike_not_causal_rev].
Qed.

(* ================================================================ *)
(*  TIMELIKE: A PAIR OF COMPARABLE EVENTS                            *)
(* ================================================================ *)

Definition next_event := mkCE 0 1.

Lemma timelike_causal : causally_precedes origin next_event.
Proof.
  unfold causally_precedes, origin, next_event. simpl. lia.
Qed.

(* ================================================================ *)
(*  SYNTHESIS                                                        *)
(* ================================================================ *)

Theorem l5_causal_synthesis :
  (* Partial order *)
  (forall e, causally_precedes e e) /\
  (forall e1 e2, causally_precedes e1 e2 -> causally_precedes e2 e1 ->
    ce_stage e1 = ce_stage e2 /\ ce_site e1 = ce_site e2) /\
  (forall e1 e2 e3, causally_precedes e1 e2 -> causally_precedes e2 e3 ->
    causally_precedes e1 e3) /\
  (* No backward causation *)
  (forall e1 e2, (ce_stage e2 < ce_stage e1)%nat ->
    ~ causally_precedes e1 e2) /\
  (* Spacelike incomparability exists *)
  ~ causally_precedes origin far_event /\
  ~ causally_precedes far_event origin.
Proof.
  split; [exact causal_reflexive |
  split; [exact causal_antisymmetric |
  split; [exact causal_transitive |
  split; [exact no_backward |
  split; [exact spacelike_not_causal |
  exact spacelike_not_causal_rev]]]]].
Qed.

(* ================================================================ *)
(*  DECEMBER 2026: WHAT THE DEFINITION IS AND WHAT IT CHOOSES       *)
(* ================================================================ *)

From Stdlib Require Import Relation_Operators.

(** Events with equal fields are equal. *)
Lemma ce_eq : forall e1 e2 : CausalEvent,
  ce_site e1 = ce_site e2 -> ce_stage e1 = ce_stage e2 -> e1 = e2.
Proof. intros [x1 t1] [x2 t2]; simpl; intros; subst; reflexivity. Qed.

(** Antisymmetry as equality of events (causal_antisymmetric gives it by components). *)
Theorem causal_antisymmetric_eq : forall e1 e2,
  causally_precedes e1 e2 -> causally_precedes e2 e1 -> e1 = e2.
Proof.
  intros e1 e2 H12 H21. destruct (causal_antisymmetric e1 e2 H12 H21) as [Ht Hx].
  apply ce_eq; assumption.
Qed.

(** Spacelike: the site step exceeds the stage step. *)
Definition ce_spacelike (e1 e2 : CausalEvent) : Prop :=
  (Z.abs (Z.of_nat (ce_stage e2) - Z.of_nat (ce_stage e1))
   < Z.abs (Z.of_nat (ce_site e2) - Z.of_nat (ce_site e1)))%Z.

(** With content: two events are incomparable exactly when they are spacelike. *)
Theorem spacelike_is_incomparability : forall e1 e2,
  ce_spacelike e1 e2 <-> (~ causally_precedes e1 e2 /\ ~ causally_precedes e2 e1).
Proof.
  intros [x1 t1] [x2 t2]. unfold ce_spacelike, causally_precedes; simpl.
  split.
  - intro H. split; intros [Hs Hd]; lia.
  - intros [H1 H2].
    destruct (Nat.le_gt_cases t1 t2) as [Hle | Hgt].
    + destruct (Z_lt_le_dec (Z.abs (Z.of_nat t2 - Z.of_nat t1))
                            (Z.abs (Z.of_nat x2 - Z.of_nat x1))) as [Hlt | Hge];
        [ exact Hlt | exfalso; apply H1; split; lia ].
    + destruct (Z_lt_le_dec (Z.abs (Z.of_nat t2 - Z.of_nat t1))
                            (Z.abs (Z.of_nat x2 - Z.of_nat x1))) as [Hlt | Hge];
        [ exact Hlt | exfalso; apply H2; split; lia ].
Qed.

Theorem origin_and_far_event_are_spacelike : ce_spacelike origin far_event.
Proof. unfold ce_spacelike, origin, far_event; simpl. lia. Qed.

(** A unit step: one stage forward, at most one site aside. *)
Definition unit_step (e1 e2 : CausalEvent) : Prop :=
  ce_stage e2 = S (ce_stage e1) /\
  (Z.abs (Z.of_nat (ce_site e2) - Z.of_nat (ce_site e1)) <= 1)%Z.

Lemma unit_step_precedes : forall e1 e2, unit_step e1 e2 -> causally_precedes e1 e2.
Proof.
  intros e1 e2 [Hs Hd]. unfold causally_precedes. split; [ lia | ].
  replace (ce_stage e2 - ce_stage e1)%nat with 1%nat by lia. simpl. exact Hd.
Qed.

Lemma cone_is_reached_in_n_steps : forall (n : nat) (e1 e2 : CausalEvent),
  ce_stage e2 = (ce_stage e1 + n)%nat -> causally_precedes e1 e2 ->
  clos_refl_trans CausalEvent unit_step e1 e2.
Proof.
  induction n as [| n IH]; intros e1 e2 Hn Hc.
  - assert (E : e1 = e2).
    { apply ce_eq; [ | lia ]. destruct Hc as [_ Hd].
      replace (ce_stage e2 - ce_stage e1)%nat with 0%nat in Hd by lia. simpl in Hd. lia. }
    subst e2. apply rt_refl.
  - destruct e1 as [x1 t1], e2 as [x2 t2]. simpl in Hn.
    destruct Hc as [Hs Hd]. simpl in Hs, Hd.
    replace (t2 - t1)%nat with (S n) in Hd by lia.
    set (x' := if (x1 <? x2)%nat then S x1 else if (x2 <? x1)%nat then Nat.pred x1 else x1).
    apply rt_trans with (y := mkCE x' (S t1)).
    + apply rt_step. unfold unit_step; simpl. split; [ reflexivity | ].
      unfold x'. destruct (x1 <? x2)%nat eqn:E1; [ lia | ].
      destruct (x2 <? x1)%nat eqn:E2; [ apply Nat.ltb_lt in E2; lia | lia ].
    + apply IH; [ simpl; lia | ].
      unfold causally_precedes; simpl. split; [ lia | ].
      replace (t2 - S t1)%nat with n by lia.
      unfold x'. destruct (x1 <? x2)%nat eqn:E1.
      * apply Nat.ltb_lt in E1. lia.
      * apply Nat.ltb_ge in E1. destruct (x2 <? x1)%nat eqn:E2.
        -- apply Nat.ltb_lt in E2. lia.
        -- apply Nat.ltb_ge in E2. lia.
Qed.

(** With content: the cone is the reachability by unit steps.  The bound of the definition is
    what a local rule generates: one stage forward, at most one site aside. *)
Theorem causal_precedence_is_reachability_by_unit_steps : forall e1 e2,
  causally_precedes e1 e2 <-> clos_refl_trans CausalEvent unit_step e1 e2.
Proof.
  intros e1 e2. split.
  - intro Hc. apply (cone_is_reached_in_n_steps (ce_stage e2 - ce_stage e1)); [ | exact Hc ].
    destruct Hc as [Hs _]. lia.
  - intro H. induction H as [a b Hab | a | a b c _ IH1 _ IH2].
    + exact (unit_step_precedes a b Hab).
    + exact (causal_reflexive a).
    + exact (causal_transitive a b c IH1 IH2).
Qed.

(** The cone of speed c: at most c sites per stage. *)
Definition cone_of_speed (c : nat) (e1 e2 : CausalEvent) : Prop :=
  (ce_stage e1 <= ce_stage e2)%nat /\
  (Z.abs (Z.of_nat (ce_site e2) - Z.of_nat (ce_site e1))
   <= Z.of_nat c * Z.of_nat (ce_stage e2 - ce_stage e1))%Z.

(** The relation of this file is the cone of speed 1. *)
Theorem causally_precedes_is_the_cone_of_speed_one : forall e1 e2,
  causally_precedes e1 e2 <-> cone_of_speed 1 e1 e2.
Proof.
  intros e1 e2. unfold causally_precedes, cone_of_speed.
  change (Z.of_nat 1) with 1%Z. rewrite Z.mul_1_l. reflexivity.
Qed.

(** The cone of every speed is a partial order: the three properties do not single out speed 1. *)
Theorem every_speed_gives_a_partial_order : forall c : nat,
  (forall e, cone_of_speed c e e) /\
  (forall e1 e2, cone_of_speed c e1 e2 -> cone_of_speed c e2 e1 -> e1 = e2) /\
  (forall e1 e2 e3, cone_of_speed c e1 e2 -> cone_of_speed c e2 e3 -> cone_of_speed c e1 e3).
Proof.
  intro c. split; [ | split ].
  - intro e. unfold cone_of_speed. split; [ lia | ].
    rewrite Nat.sub_diag. simpl. lia.
  - intros e1 e2 [Hs1 Hd1] [Hs2 Hd2].
    assert (Ht : ce_stage e1 = ce_stage e2) by lia.
    apply ce_eq; [ | exact Ht ].
    rewrite Ht, Nat.sub_diag in Hd1. simpl in Hd1. lia.
  - intros e1 e2 e3 [Hs12 Hd12] [Hs23 Hd23]. unfold cone_of_speed. split; [ lia | ].
    assert (E : Z.of_nat (ce_stage e3 - ce_stage e1) =
                (Z.of_nat (ce_stage e2 - ce_stage e1) + Z.of_nat (ce_stage e3 - ce_stage e2))%Z)
      by lia.
    rewrite E, Z.mul_add_distr_l. lia.
Qed.

(** And the cones differ: the pair that is incomparable at speed 1 is comparable at speed 5. *)
Theorem the_partial_order_properties_do_not_choose_the_speed :
  cone_of_speed 5 origin far_event /\ ~ cone_of_speed 1 origin far_event.
Proof.
  split.
  - unfold cone_of_speed, origin, far_event; simpl. lia.
  - unfold cone_of_speed, origin, far_event; simpl. intros [_ H]. lia.
Qed.

(* ================================================================ *)
(*  CLOSING NOTE: WHAT THE FORMULAS OF THIS FILE HOLD               *)
(* ================================================================ *)

(** (Audit of foundation, second reading, step 49, December 2026.)
    1. An event is a pair (site, stage).  causally_precedes e1 e2 is given by its definition: the
       stage does not decrease and the site step is at most the stage step.  Both parts are
       written in; L5 and P4 are the reading of the two parts.
    2. Theorems: the relation is a partial order (causal_is_partial_order; antisymmetry as
       equality of events: causal_antisymmetric_eq) and is not total (spacelike_incomparable).
       no_backward is the first part of the definition, negated.
    3. What the definition amounts to (causal_precedence_is_reachability_by_unit_steps): e1
       precedes e2 exactly when e2 is reached from e1 by finitely many unit steps, one stage
       forward and at most one site aside.  The cone is what this local rule generates; the rule
       itself, one site per stage, is the choice.
    4. Incomparability has a formula (spacelike_is_incomparability): two events are incomparable
       exactly when the site step exceeds the stage step.
    5. The properties of a partial order do not choose the speed: the cone of every speed is a
       partial order (every_speed_gives_a_partial_order), the relation of this file is the cone
       of speed 1 (causally_precedes_is_the_cone_of_speed_one), and the cones differ
       (the_partial_order_properties_do_not_choose_the_speed).
    6. The reading: L5 order IS the causal structure.  The formulas hold: a relation defined as
       the cone of speed 1 on a line of sites is a partial order and is the reachability by unit
       steps.  The passage from the law L5 to this relation is in no formula of this file.
       Neighbours: the tie to the signs of the interval is
       CausalStructureSynthesis.causal_precedence_is_the_sign_of_the_interval (removed on 2027-01-01); the same order
       on another record is ObserverSystemTime.causal_le_is_causally_precedes.
    PRICE: all 20 statements are closed under the global context. *)
