(** * CoreRecordsDerived.v -- What the core records give, and what they leave open
    Elements: a flipping generator (bool), the natural numbers on their places, criteria on one domain
    Roles:    the measure that grows with every step; the label of an element in FunctionalSystem
    Rules:    a productive step is not idle; a growing measure excludes a return;
              no element carries the label of its own system
    Status:   theorems about the records of TheoryOfSystems_Core_ERR.v
    STATUS: 12 Qed, 4 Defined, 0 Admitted, 0 axioms
    Author: Horsocrates | Date: December 2026

    1. GENERATORS (L4, L5, P4).  pgen_productive excludes an idle step: step e <> e.  It does
       not exclude a return: negation on bool goes true, false, true (flip_returns).  When
       some measure grows with every step, all elements are distinct
       (ranked_unfolding_distinct).  Reading: L4 gives each step its ground, L5 gives the
       order in which a process does not return.
    2. THE VALIDITY CONDITION.  The record does not ask the seed to be valid, so the
       productivity clause may be empty (idle_generator); with a valid seed every element of
       the unfolding is valid (unfolding_valid).
    3. A COMPLETE SYSTEM.  The number p stands at the place p, the generator is the
       successor (nat_complete_system); its unfolding has no repetition.
    4. LEVELS.  No element of a FunctionalSystem of level L carries the label L, whatever
       the domain is (fs_no_element_of_own_level).
    5. IDENTITY (P3).  Systems whose criteria lie on different domains differ
       (P3_two_empty_systems_differ, core).  On one domain two criteria with everywhere false
       predicates are extensionally the same, and no theorem here separates them
       (empty_criteria_extensionally_same).
    6. UNIVERSES.  All types System L lie in one universe.  Coq rejects System L2 as a domain
       for a criterion of level L2 and of level L3 alike (the two Fail commands). *)

From Stdlib Require Import List Arith Lia.
From ToS Require Import TheoryOfSystems_Core_ERR.
Import ListNotations.

(* ================================================================== *)
(*  1. Generators: an idle step and a return                           *)
(* ================================================================== *)

Definition flip_generator : ProductiveGenerator bool.
Proof.
  refine {| pgen_seed := true; pgen_step := negb; pgen_valid := fun _ => True |}.
  - intros e _. exact I.
  - intros [|] _; discriminate.
Defined.

(** Every step is productive, and after two steps the process is where it began. *)
Lemma flip_returns :
  unfold_productive bool flip_generator 2 = [true; false; true].
Proof. reflexivity. Qed.

Corollary productive_unfolding_may_repeat :
  ~ NoDup (unfold_productive bool flip_generator 2).
Proof.
  rewrite flip_returns. intro H. inversion H as [|x l Hn _ E].
  apply Hn. right. left. reflexivity.
Qed.

Section GrowingMeasure.

Variable E : Type.
Variable G : ProductiveGenerator E.
Variable rank : E -> nat.
Hypothesis rank_grows : forall e, rank e < rank (pgen_step E G e).

(** The newest element is above all the earlier ones. *)
Lemma unfolding_head_is_highest : forall n, exists h t,
  unfold_productive E G n = h :: t /\ forall x, In x t -> rank x < rank h.
Proof.
  induction n as [|n [h [t [Heq Hlt]]]]; simpl.
  - exists (pgen_seed E G), []. split; [reflexivity | intros x []].
  - rewrite Heq. exists (pgen_step E G h), (h :: t). split; [reflexivity|].
    intros x [Hx | Hx].
    + subst x. apply rank_grows.
    + apply Nat.lt_trans with (rank h); [apply Hlt; exact Hx | apply rank_grows].
Qed.

Theorem ranked_unfolding_distinct : forall n, NoDup (unfold_productive E G n).
Proof.
  induction n as [|n IH]; simpl.
  - constructor; [intros [] | constructor].
  - destruct (unfolding_head_is_highest n) as [h [t [Heq Hlt]]].
    rewrite Heq in *. constructor; [|exact IH].
    intros [Hx | Hx].
    + pose proof (rank_grows h) as K. rewrite <- Hx in K. exact (Nat.lt_irrefl _ K).
    + specialize (Hlt _ Hx). pose proof (rank_grows h) as K. lia.
Qed.

End GrowingMeasure.

(* ================================================================== *)
(*  2. The validity condition                                          *)
(* ================================================================== *)

(** No element is valid, and the generator stands still. *)
Definition idle_generator : ProductiveGenerator bool.
Proof.
  refine {| pgen_seed := true; pgen_step := fun b => b; pgen_valid := fun _ => False |};
  intros e [].
Defined.

Lemma idle_generator_stands_still :
  unfold_productive bool idle_generator 2 = [true; true; true].
Proof. reflexivity. Qed.

Theorem unfolding_valid : forall (E : Type) (G : ProductiveGenerator E) n,
  pgen_valid E G (pgen_seed E G) ->
  forall x, In x (unfold_productive E G n) -> pgen_valid E G x.
Proof.
  intros E G n Hs. induction n as [|n IH]; simpl; intros x Hx.
  - destruct Hx as [Hx | []]. subst x. exact Hs.
  - destruct (unfold_productive E G n) as [|h t].
    + destruct Hx.
    + destruct Hx as [Hx | Hx].
      * subst x. apply pgen_preserves. apply IH. left. reflexivity.
      * apply IH. exact Hx.
Qed.

(* ================================================================== *)
(*  3. A complete system: the natural numbers with the successor       *)
(* ================================================================== *)

Definition nat_places_criterion : Criterion L2 := {|
  crit_domain := nat;
  crit_predicate := fun _ => True;
  crit_level_witness := L1;
  crit_level_valid := L1_lt_L2;
|}.

Definition nat_in_places : StructuredSystem L2.
Proof.
  refine {| ss_base := mkSystem L2 nat_places_criterion Unbounded UniquePerRole;
            ss_assignment := fun p => Some p |}.
  intros p1 p2 e H1 H2. congruence.
Defined.

Definition successor_generator : ProductiveGenerator nat.
Proof.
  refine {| pgen_seed := 0; pgen_step := S; pgen_valid := fun _ => True |}.
  - intros e _. exact I.
  - intros e _ H. exact (Nat.neq_succ_diag_l e H).
Defined.

Definition nat_complete_system (depth : nat) : CompleteSystem L2 :=
  mkCompleteSystem L2 nat_in_places (Some successor_generator) depth
    (proj1 (L4_holds_by_place L2 nat_in_places)).

Corollary successor_unfolding_distinct : forall n,
  NoDup (unfold_productive nat successor_generator n).
Proof.
  intro n. apply (ranked_unfolding_distinct nat successor_generator (fun e => e)).
  intro e. exact (Nat.lt_succ_diag_r e).
Qed.

(** Every step n of the unfolding adds the number n, and it has its place. *)
Lemma successor_unfolding_head : forall n,
  hd_error (unfold_productive nat successor_generator n) = Some n.
Proof.
  induction n as [|n IH]; [reflexivity|]. simpl.
  destruct (unfold_productive nat successor_generator n) as [|h t]; [discriminate|].
  simpl in *. congruence.
Qed.

Lemma every_number_has_its_place : forall n, element_at nat_in_places n.
Proof. intro n. exists n. reflexivity. Qed.

(* ================================================================== *)
(*  4. Levels in a functional system                                   *)
(* ================================================================== *)

(** err_self_reference_blocked is the case L3 with the domain FunctionalSystem L3. *)
Theorem fs_no_element_of_own_level : forall L (S : FunctionalSystem L) (e : fs_domain L S),
  fs_element_level L S e <> L.
Proof.
  intros L S e H. pose proof (fs_level_valid L S e) as K. rewrite H in K.
  exact (level_lt_irrefl L K).
Qed.

(* ================================================================== *)
(*  5. Criteria on one domain with everywhere false predicates         *)
(* ================================================================== *)

Lemma empty_criteria_extensionally_same : forall (D : Type) (P Q : D -> Prop),
  (forall x, ~ P x) -> (forall x, ~ Q x) -> forall x, P x <-> Q x.
Proof.
  intros D P Q HP HQ x. split; intro H; [destruct (HP x H) | destruct (HQ x H)].
Qed.

(* ================================================================== *)
(*  6. Universes                                                       *)
(* ================================================================== *)

(** The types of systems of different levels, and the product over all levels, stand in one
    list: they lie in one universe. *)
Definition system_types : list Type :=
  [System L1; System L2; System L3; (forall L : Level, System L)].

(** There is no system of level L1, so the product over all levels is empty too. *)
Lemma no_system_for_every_level : (forall L : Level, System L) -> False.
Proof.
  intro f. exact (crit_level_valid L1 (sys_criterion L1 (f L1))).
Qed.

Fail Definition systems_L2_in_level_L2 : Criterion L2 := {|
  crit_domain := System L2; crit_predicate := fun _ => True;
  crit_level_witness := L1; crit_level_valid := L1_lt_L2 |}.

Fail Definition systems_L2_in_level_L3 : Criterion L3 := {|
  crit_domain := System L2; crit_predicate := fun _ => True;
  crit_level_witness := L2; crit_level_valid := L2_lt_L3 |}.

Print Assumptions ranked_unfolding_distinct.
Print Assumptions nat_complete_system.
Print Assumptions fs_no_element_of_own_level.
Print Assumptions no_system_for_every_level.
