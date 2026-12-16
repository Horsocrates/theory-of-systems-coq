(** * WhatDecidesAQuestion.v -- one question asked of four givens: integers, a number, a collection,
      a program.

    Part XX reads the boundary of finitization as one line.  What is proved is a scheme with four
    places: the answer is drawn by what the object is given by.

      - The object is a finite datum (an integer matrix): both questions of the boundary are decided.
      - The object is a number, given by a process: every question that has one answer on all records
        of the number and two answers on numbers costs WLPO; equality with a rational costs exactly
        that when the rate is known.
      - The object is a closed collection, given by a tree: the dichotomy costs at least LPO.
      - The object is what a program does: no program decides any question of that kind.

    The second place and the fourth have one shape (a question that belongs to the thing and not to
    its record, with a "yes" and a "no" in view), and two outcomes: a price and a prohibition.

    ============ E/R/R ============
      Rules (L5): what the object is given by -> what its questions cost.
      Roles (L4): the datum, the record, the thing.
      Elements  : four integers; the steps of a process; the nodes of a tree; the text of a program.
    P4: the first place is a finite given; the other three are read through one.

    KNOWN: each of the four statements in its own field (rational root theorem; Ishihara; reverse
    mathematics of the perfect set theorem; Rice).
    NEW in this library: the four side by side over one definition of "drawn by a criterion".

    STATUS: 5 Qed, 0 Admitted, 0 axioms
    Author: Horsocrates | Date: December 2026
*)

From Stdlib Require Import QArith Bool.
From ToS Require Import CauchyReal.
From ToS Require Import cs.BoundaryDecidability cs.WhileLanguage cs.OneDiagonal cs.ComputationBoundary.
From ToS Require Import stdlib.CrystallographicOrders stdlib.TwoGatesOfTheMatrix.
From ToS Require Import foundation.RoleLimitLadder.
From ToS Require Import foundation.QuestionsAboutANumber.
From ToS Require Import foundation.DichotomyOfCollections.

Local Open Scope cauchy_scope.

(** A question that belongs to the thing: one answer on all records, and both answers occur. *)
Definition belongs_to_the_thing {A : Type} (same_thing : A -> A -> Prop) (P : A -> Prop) : Prop :=
  (forall a b, same_thing a b -> (P a <-> P b)) /\ (exists a, P a) /\ (exists b, ~ P b).

(** A finite datum: integers of a matrix. *)
Theorem a_finite_datum_decides : ElementDrawn TwoGatesOfTheMatrix.rational_eigenvalue /\ ElementDrawn returns.
Proof. split; [ exact the_eigenvalue_gate_is_decided | exact the_return_gate_is_decided ]. Qed.

(** A number: every question of the thing has a price. *)
Theorem a_number_names_a_price : forall P : CauchySeq -> Prop,
  belongs_to_the_thing cauchy_equiv P -> ElementDrawn P -> WLPO.
Proof.
  intros P [H1 [H2 H3]]. apply a_drawn_side_of_numbers_costs_WLPO; [ | exact H2 | exact H3 ].
  intros a b Hab. exact (proj1 (H1 a b Hab)).
Qed.

(** What a program does: no program decides a question of the thing. *)
Theorem a_program_is_not_decided : forall P : prog -> Prop,
  belongs_to_the_thing same P -> ~ exists r, decides r P.
Proof. intros P [H1 [H2 H3]]. exact (no_program_decides_semantics P H1 H2 H3). Qed.

(** The four places together. *)
Theorem what_decides_a_question :
  (ElementDrawn TwoGatesOfTheMatrix.rational_eigenvalue /\ ElementDrawn returns) /\
  (forall P : CauchySeq -> Prop, belongs_to_the_thing cauchy_equiv P -> ElementDrawn P -> WLPO) /\
  (dichotomy_of_trees -> LPO) /\
  (forall P : prog -> Prop, belongs_to_the_thing same P -> ~ exists r, decides r P).
Proof.
  split; [ exact a_finite_datum_decides | ].
  split; [ exact a_number_names_a_price | ].
  split; [ exact the_dichotomy_costs_LPO | exact a_program_is_not_decided ].
Qed.

(** The three prices stand in one order: what decides all closed collections decides every search, and
    what decides every search reads every question of equality between numbers with a known rate. *)
Theorem the_prices_stand_in_order :
  (dichotomy_of_trees -> LPO) /\ (LPO -> WLPO) /\
  (WLPO -> forall (a : nat -> Q) (q : Q), rated a -> goes_to a q \/ ~ goes_to a q).
Proof.
  split; [ exact the_dichotomy_costs_LPO | split; [ exact lpo_wlpo | ] ].
  exact (proj1 equality_of_rated_numbers_is_WLPO).
Qed.
