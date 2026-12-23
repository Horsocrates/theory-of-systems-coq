(** * ERRRuleBounds.v — Two bounds on statements about rules as ToS System

    Two small checks.  One: a rule about the course of a process — links that
    have arisen are kept — is not equivalent to any static rule applied to every
    step separately.  Two: the disjunction of two rules is their least upper
    bound in the order of strength, and it can lose the passage to the product
    of systems that each of the two rules has.

    Elements: carriers with a relation; processes of relations [ProcRel];
              constitutions; the two-element carrier [bool] with two relations
              for the counterexample.
    Roles:    [stagewise] — to test the relation of every step by itself;
              [monotone_settling] — to test the passage from a step to the next;
              [cjoin] — to accept what at least one of two rules accepts;
              [product_closed] — to test whether a rule passes to the product;
              [outgoing], [incoming] — to serve as the pair of rules in the
              counterexample.
    Rules:    [cstronger] orders constitutions by strength; a process keeps its
              links when a pair related at a step stays related at the next;
              every element has an exit ([outgoing]) or every element has an
              entry ([incoming]).
    Status:   a small check of two statements about rules, not a theory of
              constitutions.  Proved: no constitution applied stagewise is
              equivalent to keeping the links ([monotone_not_stagewise]); the
              disjunction is the least upper bound ([cjoin_is_lub]) and need not
              be closed under products ([product_closed_not_join_closed]).
    STATUS: 7 Qed, 0 Admitted, 0 axioms
    Author: Horsocrates | Date: December 2026

    ============================== E/R/R razbor ==============================
    Goal: to mark how far a rule on one relation reaches: over the steps of a
      process and over the product of two systems.
    Rules (they stand before the roles and the elements):
      - a constant process keeps every link, so a stagewise rule that accepts
        every link-keeping process accepts every relation ([all_slices]), and
        then it also accepts a process that loses links;
      - each of two rules may pass to the product while their disjunction does
        not: one factor may satisfy one rule, the other factor the other.
    Roles (the functions the rules call for): testing a step, testing a
      passage, joining two rules, testing the product.
    Elements (selected for the roles): the processes of
      [monotone_is_process_level]; the carrier [bool] with arrows into [true]
      and with arrows out of [true].
    P4 diagnostic (could it be otherwise? — answered by the counterexample):
      the pair (false,false) of the product has neither an exit nor an entry
      ([cjoin_counterexample]).
    Boundaries:
      1. A stagewise test reads the current relation on the original carrier.
         Tests that also read the number of the step, neighbouring steps or
         another carrier are not considered.
      2. The least upper bound is taken in the ambient order of strength
         [cstronger], over all constitutions.
      3. Whether a list of rules can be obeyed together is not treated here: see
         [ERRRuleConsistency].
*)


From ToS Require Import TheoryOfSystems_Core_ERR.
From ToS.foundation Require Import ERRComposition ERRCombinationCalculus ERRProcessConstitution.

(** Module [RuleBounds]: keeping the links against stagewise tests, then the
    disjunction of two rules. *)
Module RuleBounds.

(* ================================================================== *)
(** ** 1. Keeping the links is not a stagewise rule                    *)
(* ================================================================== *)

(** Every constant process keeps every link.  Hence a fixed stagewise rule that
    accepts all link-keeping processes accepts every relation. *)
Lemma all_slices (C : Constitution) (D : Type) :
  (forall P : ProcRel D, monotone_settling D P -> stagewise C D P) ->
  forall R : D -> D -> Prop, C D R.
Proof.
  intros H R. apply (proj1 (stagewise_const C D R)).
  apply H. intros n x y Hxy. exact Hxy.
Qed.

(** Keeping the links that have arisen reduces to no stagewise test: for no
    constitution do the two agree on all carriers and all processes. *)
Theorem monotone_not_stagewise :
  forall C : Constitution,
    ~ (forall (D : Type) (P : ProcRel D),
         stagewise C D P <-> monotone_settling D P).
Proof.
  intros C H.
  destruct monotone_is_process_level as [D [P [Q [_ [_ [_ Hloss]]]]]].
  apply Hloss. apply (proj1 (H D Q)). intro n.
  exact (all_slices C D (fun U => proj2 (H D U)) (Q n)).
Qed.

(* ================================================================== *)
(** ** 2. The disjunction of two rules                                 *)
(* ================================================================== *)

(** The disjunction of two rules: accept what at least one of them accepts. *)
Definition cjoin (C1 C2 : Constitution) : Constitution :=
  fun D R => C1 D R \/ C2 D R.

(** The disjunction is the least upper bound of the two rules in the order of
    strength: each rule is stronger than it, and it is stronger than every rule
    that both of them imply. *)
Theorem cjoin_is_lub (C1 C2 : Constitution) :
  cstronger C1 (cjoin C1 C2) /\
  cstronger C2 (cjoin C1 C2) /\
  (forall C, cstronger C1 C -> cstronger C2 C ->
             cstronger (cjoin C1 C2) C).
Proof.
  split; [intros D R H; left; exact H |].
  split; [intros D R H; right; exact H |].
  intros C H1 H2 D R [HR | HR]; [exact (H1 D R HR) | exact (H2 D R HR)].
Qed.

(** Every element has an exit; every element has an entry. *)
Definition outgoing : Constitution := fun D R => forall x : D, exists y, R x y.
Definition incoming : Constitution := fun D R => forall y : D, exists x, R x y.

(** Each of the two rules passes to the product. *)
Lemma outgoing_closed : product_closed outgoing.
Proof.
  intros A R B S HA HB [a b].
  destruct (HA a) as [x Hx]. destruct (HB b) as [y Hy].
  exists (x,y). exact (conj Hx Hy).
Qed.

Lemma incoming_closed : product_closed incoming.
Proof.
  intros A R B S HA HB [a b].
  destruct (HA a) as [x Hx]. destruct (HB b) as [y Hy].
  exists (x,y). exact (conj Hx Hy).
Qed.

(** In the left factor every arrow ends at [true], in the right factor every
    arrow begins at [true].  The left factor has all exits, the right factor all
    entries, and the pair (false,false) of the product has neither. *)
Theorem cjoin_counterexample : ~ product_closed (cjoin outgoing incoming).
Proof.
  intro H.
  specialize (H bool (fun _ y => y = true) bool (fun x _ => x = true)).
  assert (bad : outgoing (bool * bool)%type
          (prod_rel (fun _ y => y = true) (fun x _ => x = true)) \/
                incoming (bool * bool)%type
          (prod_rel (fun _ y => y = true) (fun x _ => x = true))).
  { apply H.
    - left. intro x. exists true. reflexivity.
    - right. intro y. exists true. reflexivity. }
  destruct bad as [out | inc].
  - destruct (out (false,false)) as [y [_ E]]. discriminate E.
  - destruct (inc (false,false)) as [x [E _]]. discriminate E.
Qed.

(** Two rules may each pass to the product of systems while their disjunction
    does not. *)
Theorem product_closed_not_join_closed :
  exists C1 C2 : Constitution, product_closed C1 /\ product_closed C2 /\
    ~ product_closed (cjoin C1 C2).
Proof.
  exists outgoing, incoming.
  exact (conj outgoing_closed (conj incoming_closed cjoin_counterexample)).
Qed.

End RuleBounds.
