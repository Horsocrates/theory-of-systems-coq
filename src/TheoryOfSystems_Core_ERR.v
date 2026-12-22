(** * TheoryOfSystems_Core_ERR.v -- The core records: levels, criteria, systems, places, E/R/R
    Elements: Level (L1, LS); Criterion, System; positions (nat) and the elements standing on them
    Roles:    the place of an element in a structured system; a relation in FunctionalSystem
    Rules:    the label of a criterion lies below its system; one element has one place;
              a step of a generator gives something other than what it started from
    Status:   definitions, and theorems about them.  No theorem of this file uses an axiom
              (until 2026-12 L4_equiv_Difference used classic).
    STATUS: 38 Qed, 3 Defined, 0 Admitted, 0 axioms
    More about these records: foundation/CoreRecordsDerived.v (what they give and what they
    leave open), foundation/StructuralPath.v (places), foundation/PrinciplesFromLawsDerived.v
    (labels of levels), Roles.v (roles as functions with requirements).
    Author: Horsocrates | Date: January 2026
*)




From Stdlib Require Import Init.Nat.
From Stdlib Require Import List.
From Stdlib Require Import PeanoNat.
From Stdlib Require Import Lia.
From ToS Require Import ToS_Axioms.
From Stdlib Require Import Classical_Pred_Type.
From Stdlib Require Import QArith.
From Stdlib Require Import Qabs.
Import ListNotations.

(* ========================================================================= *)
(*                   PART I: LEVEL HIERARCHY (P1)                           *)
(* ========================================================================= *)

(**
  HIERARCHY OF LEVELS
  ===================

  L1 is the level of the foundation: Logic, given before any construction.  It is not
  a storey of the tower: no criterion and no system has the level L1, because nothing
  stands below L1 (L1_criterion_absurd, SystemCategory.v).

  The elements of a system are systems, each one or more levels below the whole:
  a piece, a game, a tournament.  So an element stands closer to the foundation.

  NOTATION: l1 << l2 means "l1 is closer to the foundation than l2",
            i.e. l1 is more fundamental, l2 is more derived.

  WHAT THE FORMULAS SAY
  - level_lt is a strict order: level_lt_irrefl, level_lt_trans.
  - The level of a criterion is a label: crit_level_witness, with the field
    crit_level_witness << L.  The type crit_domain is not tied to the label
    (level_label_is_free, foundation/PrinciplesFromLawsDerived.v).
*)






(** Levels start from 1 (Logic = foundation) *)
Inductive Level : Set :=
  | L1 : Level                    (* L1 = Logic = Foundation *)
  | LS : Level -> Level.          (* LS L = one step away from foundation *)

Definition L2 := LS L1.           (* Systems within Logic *)
Definition L3 := LS L2.           (* Systems within L2 systems *)
Definition L4_level := LS L3.     (* Meta-level *)

(** Strict order: l1 << l2 means "l1 is more fundamental than l2" *)
Fixpoint level_lt (l1 l2 : Level) : Prop :=
  match l2 with
  | L1 => False                   (* Nothing is more fundamental than Logic *)
  | LS l2' => l1 = l2' \/ level_lt l1 l2'
  end.

Notation "l1 << l2" := (level_lt l1 l2) (at level 70).
(** Read: "l1 is closer to foundation than l2" *)

(** Helper: level depth *)
Fixpoint level_depth (l : Level) : nat :=
  match l with
  | L1 => 1
  | LS l' => S (level_depth l')
  end.

(** level_lt strictly decreases depth *)
Lemma level_lt_depth : forall l1 l2,
  l1 << l2 -> (level_depth l1 < level_depth l2)%nat.
Proof.
  intros l1 l2. revert l1. induction l2; intros l1 H.
  - simpl in H. contradiction.
  - simpl in H. destruct H as [Heq | Hlt].
    + subst. simpl. lia.
    + simpl. specialize (IHl2 l1 Hlt). lia.
Qed.

(** CRITICAL: Irreflexivity: nothing is less than itself *)
Lemma level_lt_irrefl : forall l, ~ (l << l).
Proof.
  intros l H.
  apply level_lt_depth in H.
  lia.
Qed.

(** Transitivity *)
Lemma level_lt_trans : forall l1 l2 l3,
  l1 << l2 -> l2 << l3 -> l1 << l3.
Proof.
  intros l1 l2 l3 H12 H23.
  induction l3.
  - simpl in H23. contradiction.
  - simpl in H23. simpl. destruct H23 as [Heq | Hlt].
    + subst. right. exact H12.
    + right. apply IHl3. exact Hlt.
Qed.

(** Useful lemmas *)
Lemma L1_lt_L2 : L1 << L2.
Proof. simpl. left. reflexivity. Qed.

Lemma L2_lt_L3 : L2 << L3.
Proof. simpl. left. reflexivity. Qed.

Lemma L1_lt_L3 : L1 << L3.
Proof. apply (level_lt_trans L1 L2 L3 L1_lt_L2 L2_lt_L3). Qed.

(** P1 as theorem: no self-membership *)
Theorem P1_no_self_membership : forall L, ~ (L << L).
Proof. exact level_lt_irrefl. Qed.

(**
  P1 AND THE TOWER

  Every system S of level L:
  1. contains elements of levels below L (closer to the foundation);
  2. is not an element of itself (P1: not L << L);
  3. may itself be an element of a system of a higher level.

      Logic                     the foundation of the tower, level L1
        |
      systems of level L2       their criteria carry the label L1
        |
      systems of level L3       their criteria carry the label L1 or L2
        |
       ...                      there is no last storey

  P1_no_self_membership speaks about levels: no level precedes itself.  Membership
  of an element in a system is element_at, below; the two are joined by the label of
  the criterion.
*)









(* ========================================================================= *)
(*                   PART II: CRITERION AND P2                              *)
(* ========================================================================= *)

(** Criterion with P2 guarantee *)
Record Criterion (L : Level) : Type := mkCriterion {
  crit_domain : Type;
  crit_predicate : crit_domain -> Prop;
  crit_level_witness : Level;
  crit_level_valid : crit_level_witness << L;
}.

(** P2 is automatically satisfied by construction *)
Definition P2_valid (L : Level) (C : Criterion L) : Prop :=
  crit_level_witness L C << L.

Lemma P2_always_holds : forall L (C : Criterion L), P2_valid L C.
Proof.
  intros L C.
  unfold P2_valid.
  exact (crit_level_valid L C).
Qed.

(** Example: criterion for natural numbers > 5 *)
Definition nat_gt_5_criterion : Criterion L2 := {|
  crit_domain := nat;
  crit_predicate := fun n => (n > 5)%nat;
  crit_level_witness := L1;
  crit_level_valid := L1_lt_L2;
|}.


(* ========================================================================= *)
(*                   PART III: SYSTEM STRUCTURE                             *)
(* ========================================================================= *)

Inductive PositionBound : Type :=
  | Finite : nat -> PositionBound
  | Unbounded : PositionBound.

Inductive UniquenessConstraint : Type :=
  | UniquePerRole : UniquenessConstraint
  | MultiplePerRole : UniquenessConstraint.

(** Simplified System definition *)
Record System (L : Level) : Type := mkSystem {
  sys_criterion : Criterion L;
  sys_pos_bound : PositionBound;
  sys_uniqueness : UniquenessConstraint;
}.

(** Example systems *)
Definition example_nat_system : System L2 := {|
  sys_criterion := nat_gt_5_criterion;
  sys_pos_bound := Unbounded;
  sys_uniqueness := MultiplePerRole;
|}.


(* ========================================================================= *)
(*                   PART IV: BLOCKING RUSSELL'S PARADOX                    *)
(* ========================================================================= *)

(**
  RUSSELL'S PARADOX: R = { x | x is not an element of x }

  Why it is not formed in the Theory of Systems:

  1. A criterion is set before any question of membership, and it speaks about a
     level below its system (P2): crit_level_witness << L.

  2. The collection of "all systems that are not elements of themselves" needs a
     criterion of the same level as the system it defines.

  3. That would be a proof of L << L, and L << L is refuted (level_lt_irrefl).

  The theorem below says this about the label for the level L2.  The premise about
  the domain is not used in the proof: no criterion whatever carries the label of its
  own level (criterion_label_never_own_level, foundation/TransfiniteInductionLevel.v,
  where the Russell collection itself is treated on every level).
*)








(** No criterion of level L2 carries the label L2, whatever its domain *)
Theorem russell_paradox_blocked : 
  ~ exists (C : Criterion L2), 
    crit_domain L2 C = System L2 /\ 
    crit_level_witness L2 C = L2.
Proof.
  intros [C [Hdom Hlev]].
  pose proof (crit_level_valid L2 C) as Hvalid.
  rewrite Hlev in Hvalid.
  apply (level_lt_irrefl L2). exact Hvalid.
Qed.

(**
  KEY INSIGHT:

  The paradox is not forbidden: it is not formed.  A criterion for "systems that are
  not elements of themselves" would carry the label of its own level, and the field
  crit_level_valid has no proof for such a label.

  The hierarchy is derived from the structure of distinction; it is not imposed
  afterwards as a ban.
*)








(* ========================================================================= *)
(*                   PART V: INTENSIONAL IDENTITY (P3)                      *)
(* ========================================================================= *)

(** Intensional equality: the criterion, the position bound and the uniqueness policy match *)
Definition systems_intensionally_equal {L : Level} 
  (S1 S2 : System L) : Prop :=
  sys_criterion L S1 = sys_criterion L S2 /\
  sys_pos_bound L S1 = sys_pos_bound L S2 /\
  sys_uniqueness L S1 = sys_uniqueness L S2.

(** P3 on two empty systems.  "Even primes greater than 2" speaks about numbers,
    "round squares" about figures.  Neither has an element, and they are two systems:
    identity goes by the criterion.  Set theory has one empty set. *)
Definition even_primes_gt_2_crit : Criterion L2 := {|
  crit_domain := nat;
  crit_predicate := fun n =>
    (n > 1)%nat /\ (forall d, Nat.divide d n -> d = 1%nat \/ d = n) /\
    (n > 2)%nat /\ Nat.even n = true;
  crit_level_witness := L1;
  crit_level_valid := L1_lt_L2;
|}.

Inductive PlaneFigure : Set := RoundFigure | SquareFigure.

Definition round_squares_crit : Criterion L2 := {|
  crit_domain := PlaneFigure;
  crit_predicate := fun x => x = RoundFigure /\ x = SquareFigure;
  crit_level_witness := L1;
  crit_level_valid := L1_lt_L2;
|}.

Definition empty_even_primes : System L2 :=
  mkSystem L2 even_primes_gt_2_crit (Finite 0) UniquePerRole.
Definition empty_round_squares : System L2 :=
  mkSystem L2 round_squares_crit (Finite 0) UniquePerRole.

Theorem P3_two_empty_systems_differ :
  (forall n, ~ crit_predicate L2 even_primes_gt_2_crit n) /\
  (forall x, ~ crit_predicate L2 round_squares_crit x) /\
  ~ systems_intensionally_equal empty_even_primes empty_round_squares.
Proof.
  split; [|split].
  - intros n [_ [Hp [Hg He]]]. apply Nat.even_spec in He. destruct He as [k Hk].
    destruct (Hp 2%nat) as [H|H]; [exists k; lia | discriminate | lia].
  - intros x [H1 H2]. rewrite H1 in H2. discriminate.
  - intros [H _]. simpl in H.
    assert (Two : exists a b : crit_domain L2 round_squares_crit,
                  forall x, x = a \/ x = b)
      by (exists RoundFigure, SquareFigure; intros [|]; auto).
    rewrite <- H in Two. simpl in Two. destruct Two as [a [b Two]].
    destruct (Two 0%nat), (Two 1%nat), (Two 2%nat); congruence.
Qed.

(** The criteria differ by their domains.  Two criteria on one domain whose predicates are
    both false everywhere cannot be told apart here: see CoreRecordsDerived.v. *)



(* ========================================================================= *)
(*                   PART VI: HIERARCHY OF SYSTEMS                          *)
(* ========================================================================= *)

(**
  THE HIERARCHY IN ACTION
  =======================

  L1   Logic: the foundation, no system stands on it
  L2   systems of atoms; a real process (a Cauchy sequence of rationals) is one of them
  L3   systems whose elements are systems of level L2: analysis works with reals

  NOTE ON COQ UNIVERSES
  All types System L lie in one universe, whatever L is, and crit_domain lies one
  universe lower.  So Coq rejects System L2 as a domain both for a criterion of level L2
  and for a criterion of level L3 ("universe inconsistency").  The universe check does not
  follow the levels of this file: it also rejects what the hierarchy allows.  That is why
  systems of systems are written here through indices.  The check of both rejections is
  in foundation/CoreRecordsDerived.v.
*)















(** Index type for L2 systems: a practical encoding *)
Definition SystemL2Index := nat.

(** Criterion that works with indices to L2 systems *)
Definition SystemL2IndexCriterion : Criterion L3 := {|
  crit_domain := SystemL2Index;
  crit_predicate := fun _ => True;
  crit_level_witness := L1;
  crit_level_valid := L1_lt_L3;
|}.

(** "Mathematical Analysis": a system of level L3.  It works with indices that point to
    systems of level L2 (real numbers).  The formula holds the indices only; which system
    an index points to is not recorded. *)
Definition MathematicalAnalysis : System L3 := {|
  sys_criterion := SystemL2IndexCriterion;
  sys_pos_bound := Unbounded;
  sys_uniqueness := UniquePerRole;
|}.

(**
  WHAT KEEPS A SYSTEM FROM ITS OWN LEVEL

  The field crit_level_valid does: the label of a criterion lies strictly below the
  level of its system.  The universe check of Coq works beside it and independently
  of it (see the note above).
*)










(* ========================================================================= *)
(*                   PART VII: ESSENCE VS ROLE                              *)
(* ========================================================================= *)

(**
  IDENTITY AND ROLE
  =================

  A = A is the Law of Identity.  It is not derived from a role.

  What keeps A identical is its essence: the constitution, that is, its rules and its
  necessary roles.  Elements come and go while the constitution stays.

  The role that A itself plays in a parent system is another matter.  One system may
  play different roles in different parents and stays the same system.

  EXAMPLE: water
  - Essence: the rule of its structure, two places for hydrogen and one for oxygen.
  - In a cell:      the role of a solvent.
  - In a turbine:   the role of a coolant.
  - In chemistry:   the role of a molecule.
  Three roles in three parents, one system.

  In the formulas of this file essence is the criterion together with the bound on the
  positions and the uniqueness constraint (systems_intensionally_equal); roles as
  functions with requirements of their own are in Roles.v.
*)

















(** Role necessity with minimum count *)
Inductive RoleNecessity : Type :=
  | Essential : nat -> RoleNecessity   (* Minimum N elements required *)
  | Optional : RoleNecessity.          (* May have 0 or more *)

(** Extended Role with necessity *)
Record RoleSpec (ElemType : Type) : Type := mkRoleSpec {
  rspec_id : nat;
  rspec_filter : ElemType -> Prop;
  rspec_necessity : RoleNecessity;
}.

(** Role instance: how a system participates in a parent system *)
Record RoleInstance (L : Level) : Type := mkRoleInstance {
  ri_system : System L;                (* A, the system itself *)
  ri_parent_level : Level;             (* Level of parent *)
  ri_role_name : nat;                  (* Which role it plays *)
  (* ri_valid : can fulfill the role -- would require more structure *)
}.

(**
  THREE LEVELS OF BEING

  1. EXISTENCE (absolute):      A exists.
  2. BELONGING (relational):    A is an element of T: A exists and satisfies T's criterion.
  3. FUNCTIONING (active):      A fulfills a role in T: A belongs to T, is assigned to the
                                role and performs its function.

  Each level presupposes the one before it.  The theorem is err_three_levels_of_being,
  foundation/ERRBeingAndStatus.v.  (Until 2026-12 a marker three_levels_of_being := True
  stood here.)
*)



(**
  P3 (INTENSIONAL IDENTITY)

  A and B are one system when their criteria and their structure coincide.
  A coinciding role in some parent, a coinciding function there or a coinciding name
  does not make them one; a different role in another parent does not make A two.
*)







(* ========================================================================= *)
(*                   PART VII-B: GENERATOR AND PROCESS (P4)                 *)
(* ========================================================================= *)

(**
  P4: PRINCIPLE OF FINITUDE
  ==========================
  
  Infinity is a property of PROCESS, not of object.
  At any moment, a system contains finitely many elements.
  
  A Generator produces new elements step by step.
  A Process is a Generator applied to a System with finite depth.
*)

(** Generator: produces new elements *)
Record Generator (ElemType : Type) : Type := mkGenerator {
  gen_seed : ElemType;                        (* Starting element *)
  gen_step : ElemType -> ElemType;            (* How to produce next *)
  gen_valid : ElemType -> Prop;               (* Validity predicate *)
  gen_preserves : forall e, gen_valid e -> gen_valid (gen_step e);
}.

(** Process: bounded application of generator *)
Record Process (L : Level) : Type := mkProcess {
  proc_system : System L;
  proc_generator : option (Generator (crit_domain L (sys_criterion L proc_system)));
  proc_depth : nat;                           (* P4: always finite! *)
}.

(** Unfold a generator n steps *)
Fixpoint unfold_gen {E : Type} (G : Generator E) (n : nat) : list E :=
  match n with
  | O => [gen_seed E G]
  | S n' => let prev := unfold_gen G n' in
            match prev with
            | [] => []
            | h :: _ => gen_step E G h :: prev
            end
  end.


(* ========================================================================= *)
(*                   PART VIII: L5 - LAW OF ORDER (POSITIONALITY)           *)
(* ========================================================================= *)

(**
  L5: LAW OF ORDER / POSITIONALITY
  =================================
  
  A system is not a chaotic set, but a STRUCTURE where each element
  occupies a POSITION (Role).
  
  KEY FORMALIZATION:
  - Position is simply a unique identifier (nat)
  - Assignment maps positions to elements
  - L5 CONSTRAINT: Each element has a UNIQUE position
    (if e is at p1 and p2, then p1 = p2)
*)

Section L5_Positionality.

(** Position as unique identifier within a system *)
Definition Position := nat.

(** Structured System: each element is bound to a position *)
Record StructuredSystem (L : Level) : Type := mkStructuredSystem {
  ss_base : System L;
  ss_assignment : Position -> option (crit_domain L (sys_criterion L ss_base));
  
  (** L5: Each element corresponds to a UNIQUE position *)
  (** If the same element is at p1 and p2, then p1 = p2 *)
  ss_L5_valid : forall p1 p2 e,
    ss_assignment p1 = Some e -> 
    ss_assignment p2 = Some e -> 
    p1 = p2;
}.

(** An element of the domain may stand nowhere: the assignment is partial. *)
(** What ss_L5_valid excludes is two places for one element. *)

(** Helper: element is in the system at some position *)
Definition element_at {L : Level} (S : StructuredSystem L) (e : crit_domain L (sys_criterion L (ss_base L S))) : Prop :=
  exists p, ss_assignment L S p = Some e.

(** Helper: position is occupied *)
Definition position_occupied {L : Level} (S : StructuredSystem L) (p : Position) : Prop :=
  exists e, ss_assignment L S p = Some e.

End L5_Positionality.

(* ========================================================================= *)
(*                   L5-RESOLUTION: CANONICAL TIE-BREAKING                   *)
(* ========================================================================= *)

(**
  L5 STATUS ASSIGNMENT
  ====================

  L5 does not "resolve ambiguity" — it CONSTITUTES the order that assigns
  each role to a determinate position. Without L5, there is no "first" or "last."

  PRINCIPLE:
    L5's sequential order assigns each Role to the FIRST qualifying Position.
    This is not a tie-breaking mechanism applied after ambiguity arises —
    it is the foundational order that DEFINES what "first" means.

  WHY FIRST IN L5 ORDER?
    1. L5 constitutes order; min = first position in that order
    2. Well-ordering of nat guarantees the first position exists and is unique
    3. No external information needed — L5 itself provides the structure

  APPLICATIONS:
    - argmax (EVT): L5 assigns argmax status to first position with max value
    - trisection (Uncountability): L5 assigns witness status to first valid subinterval
    - Role assignment (E/R/R): L5 assigns each role to its determinate position

  FORMAL STATEMENT:
    L5_resolve returns the least of the candidate positions and the default.
    When some candidate is at most the default, the result is min(S), a candidate.

  CONTRAST WITH AC:
    AC asserts existence of a choice function on UNORDERED sets.
    L5 does not choose — L5 defines what "first" means.
    The two are categorically different:
      AC = existence assertion on unordered collections.
      L5 = constitution of order itself.
*)

Section L5_Resolution.

(** L5 status assignment: the least of the candidate positions and the default *)
Definition L5_resolve (candidates : list Position) (default : Position) : Position :=
  fold_right Nat.min default candidates.

(** L5_resolve lies below every candidate; when it is one itself: L5_resolve_in, StructuralPath.v *)
Lemma L5_resolve_le_all : forall candidates default,
  candidates <> nil ->
  forall p, In p candidates -> (L5_resolve candidates default <= p)%nat.
Proof.
  intros candidates default Hne p Hin.
  unfold L5_resolve.
  induction candidates as [|x xs IH].
  - destruct Hin.
  - simpl. destruct Hin as [Heq | Hin'].
    + subst. apply Nat.le_min_l.
    + apply Nat.le_trans with (fold_right Nat.min default xs).
      * apply Nat.le_min_r.
      * destruct xs.
        { destruct Hin'. }
        { apply IH. discriminate. exact Hin'. }
Qed.

(** L5_resolve returns something <= default *)
Lemma L5_resolve_le_default : forall candidates default,
  (L5_resolve candidates default <= default)%nat.
Proof.
  intros. unfold L5_resolve.
  induction candidates as [|x xs IH].
  - simpl. apply Nat.le_refl.
  - simpl. apply Nat.le_trans with (fold_right Nat.min default xs).
    + apply Nat.le_min_r.
    + exact IH.
Qed.

End L5_Resolution.


(* ========================================================================= *)
(*                   PART IX: L4 - LAW OF SUFFICIENT REASON                 *)
(* ========================================================================= *)

(**
  L4: LAW OF SUFFICIENT REASON / DISTINGUISHABILITY
  ==================================================

  A difference has a ground.  Two elements of a structured system are told apart
  - by the criterion (the predicate behaves differently), or
  - by the position (L5).

  IDENTITY OF INDISCERNIBLES:
  if e1 and e2 are told apart by nothing, then e1 = e2.

  In a structured system the place is already such a ground (L4_holds_by_place).
*)



Section L4_Distinguishability.

Variable L : Level.
Variable S : StructuredSystem L.

(** Domain type for convenience *)
Let E := crit_domain L (sys_criterion L (ss_base L S)).

(** Two elements are DISTINGUISHABLE if they differ in position *)
Definition distinguishable_by_position (e1 e2 : E) : Prop :=
  forall p1 p2,
    ss_assignment L S p1 = Some e1 ->
    ss_assignment L S p2 = Some e2 ->
    p1 <> p2.

(** Two elements are DISTINGUISHABLE if predicate behaves differently *)
Definition distinguishable_by_predicate (e1 e2 : E) : Prop :=
  let pred := crit_predicate L (sys_criterion L (ss_base L S)) in
  ~ (pred e1 <-> pred e2).

(** DIFFERENTIATION: elements are distinguishable by position OR predicate *)
Definition differentiated (e1 e2 : E) : Prop :=
  distinguishable_by_position e1 e2 \/ distinguishable_by_predicate e1 e2.

(** L4 PRINCIPLE: If elements are NOT differentiated, they are equal *)
(** This is the Identity of Indiscernibles *)
Definition L4_principle : Prop :=
  forall e1 e2 : E,
    element_at S e1 ->
    element_at S e2 ->
    ~ differentiated e1 e2 ->
    e1 = e2.

(** CONTRAPOSITIVE: Difference_Exists *)
(** If x <> y, then there exists a ground for distinction *)
Definition Difference_Exists : Prop :=
  forall e1 e2 : E,
    element_at S e1 ->
    element_at S e2 ->
    e1 <> e2 ->
    differentiated e1 e2.

(** The place is the ground.  One place carries one element, so different elements stand
    at different places; by L5 one element has one place.  Both statements hold in every
    structured system, without any axiom. *)
Theorem L4_holds_by_place : L4_principle /\ Difference_Exists.
Proof.
  split; intros e1 e2 [p1 H1] [p2 H2].
  - intros Hnd. destruct (Nat.eq_dec p1 p2) as [Hp | Hp].
    + subst p2. rewrite H1 in H2. injection H2 as H2. exact H2.
    + exfalso. apply Hnd. left. intros q1 q2 K1 K2 Hq. apply Hp.
      rewrite (ss_L5_valid L S p1 q1 e1 H1 K1), (ss_L5_valid L S p2 q2 e2 H2 K2).
      exact Hq.
  - intros Hneq. left. intros q1 q2 K1 K2 Hq. subst q2.
    rewrite K1 in K2. injection K2 as K2. exact (Hneq K2).
Qed.

(** Hence they are equivalent: each holds by itself. *)
Lemma L4_equiv_Difference : L4_principle <-> Difference_Exists.
Proof. destruct L4_holds_by_place as [H1 H2]. split; intros _; assumption. Qed.






End L4_Distinguishability.


(* ========================================================================= *)
(*                   PART X: P4 CONNECTION - PRODUCTIVE GENERATOR           *)
(* ========================================================================= *)

(**
  P4 + L4 CONNECTION: NO IDLE STEPS
  =================================

  Each step of a productive generator gives something other than what it started from:
  gen_step e <> e.  This excludes standing still.  It does not exclude a return after two
  or more steps; a return is excluded when the steps grow by some measure
  (flip_returns, ranked_unfolding_distinct in foundation/CoreRecordsDerived.v). *)


Section P4_L4_Connection.

Variable ElemType : Type.

(** Generator with productivity constraint *)
Record ProductiveGenerator : Type := mkProductiveGenerator {
  pgen_seed : ElemType;
  pgen_step : ElemType -> ElemType;
  pgen_valid : ElemType -> Prop;
  pgen_preserves : forall e, pgen_valid e -> pgen_valid (pgen_step e);
  
  (** L4 CONNECTION: no idle step: each step gives another element *)
  pgen_productive : forall e, pgen_valid e -> pgen_step e <> e;
}.

End P4_L4_Connection.

(** StructuredProcess: combines StructuredSystem + Generator with L4 validity *)
Section StructuredProcess.

Variable L : Level.

Record StructuredProcess : Type := mkStructuredProcess {
  sp_system : StructuredSystem L;
  sp_generator : option (ProductiveGenerator (crit_domain L (sys_criterion L (ss_base L sp_system))));
  sp_depth : nat;
  
  (** L4 VALIDITY: Generator cannot produce "empty steps" *)
  (** Each step must have SUFFICIENT REASON for arising *)
  sp_L4_valid : match sp_generator with
                | Some G => forall e, pgen_valid _ G e -> pgen_step _ G e <> e
                | None => True
                end;
}.

(** Process step produces element with sufficient ground *)
Definition process_step_grounded (P : StructuredProcess) : Prop :=
  match sp_generator P with
  | Some G => 
      forall e1 e2,
        pgen_valid _ G e1 ->
        e2 = pgen_step _ G e1 ->
        e1 <> e2  (* The new element is genuinely different *)
  | None => True
  end.

(** L4 validity implies grounded steps *)
Lemma sp_L4_implies_grounded : forall P : StructuredProcess,
  process_step_grounded P.
Proof.
  intros [sys gen depth Hvalid].
  unfold process_step_grounded. simpl.
  destruct gen as [G|].
  - intros e1 e2 Hv Heq. 
    subst e2.
    intro Hcontra.  (* Assume e1 = pgen_step G e1 *)
    symmetry in Hcontra.
    apply (Hvalid e1 Hv). exact Hcontra.
  - exact I.
Qed.

End StructuredProcess.

(** Unfold a productive generator n steps: the list of n+1 elements, newest first *)
Section UnfoldProductive.

Variable ElemType : Type.

Fixpoint unfold_productive (G : ProductiveGenerator ElemType) (n : nat) : list ElemType :=
  match n with
  | O => [pgen_seed ElemType G]
  | S n' => 
      let prev := unfold_productive G n' in
      match prev with
      | [] => []
      | h :: t => pgen_step ElemType G h :: prev
      end
  end.

(** All elements are distinct when the steps grow by some measure: ranked_unfolding_distinct,
    foundation/CoreRecordsDerived.v.  pgen_productive alone does not give it. *)

End UnfoldProductive.


(* ========================================================================= *)
(*        PART X-B: SYSTEM UPDATE WITH L4/L5 INVARIANT PRESERVATION         *)
(* ========================================================================= *)

(**
  SYSTEM UPDATE: Adding Elements While Preserving Invariants
  ===========================================================
  
  To add an element to a StructuredSystem, we must ensure:
  1. L5: The target position is FREE (not occupied)
  2. L4: The new element is DISTINGUISHABLE from all existing ones
  
  If both conditions hold, we can safely add the element and
  the resulting system still satisfies L5.
*)

Section SystemUpdate.

Variable L : Level.

(** Type of elements for convenience *)
Definition ElemType (S : StructuredSystem L) := 
  crit_domain L (sys_criterion L (ss_base L S)).

(** Check if position is free *)
Definition position_free (S : StructuredSystem L) (p : Position) : Prop :=
  ss_assignment L S p = None.

(** Check if element is distinguishable from all existing elements *)
Definition distinguishable_from_all (S : StructuredSystem L) 
  (e : ElemType S) : Prop :=
  forall p e',
    ss_assignment L S p = Some e' ->
    e <> e'.

(** Conditions for valid insertion *)
Record InsertionValid (S : StructuredSystem L) (p : Position) (e : ElemType S) : Prop := {
  iv_position_free : position_free S p;
  iv_distinguishable : distinguishable_from_all S e;
}.

(** Update the assignment function *)
Definition update_assignment (S : StructuredSystem L) (p : Position) (e : ElemType S)
  : Position -> option (ElemType S) :=
  fun q => if Nat.eqb q p then Some e else ss_assignment L S q.

(** KEY LEMMA: Updated assignment preserves L5 when insertion is valid *)
Lemma update_preserves_L5 :
  forall (S : StructuredSystem L) (p : Position) (e : ElemType S),
    InsertionValid S p e ->
    forall p1 p2 e',
      update_assignment S p e p1 = Some e' ->
      update_assignment S p e p2 = Some e' ->
      p1 = p2.
Proof.
  intros S p e [Hfree Hdist] p1 p2 e' H1 H2.
  unfold update_assignment in *.
  destruct (Nat.eqb p1 p) eqn:Ep1;
  destruct (Nat.eqb p2 p) eqn:Ep2.
  - (* p1 = p, p2 = p *)
    apply Nat.eqb_eq in Ep1. apply Nat.eqb_eq in Ep2.
    congruence.
  - (* p1 = p, p2 <> p *)
    apply Nat.eqb_eq in Ep1. apply Nat.eqb_neq in Ep2.
    injection H1 as He. subst e'.
    (* e' = e, but e' is at position p2 in original system *)
    (* This contradicts distinguishable_from_all *)
    exfalso.
    apply (Hdist p2 e).
    + exact H2.
    + reflexivity.
  - (* p1 <> p, p2 = p *)
    apply Nat.eqb_neq in Ep1. apply Nat.eqb_eq in Ep2.
    injection H2 as He. subst e'.
    (* e' = e, but e' is at position p1 in original system *)
    exfalso.
    apply (Hdist p1 e).
    + exact H1.
    + reflexivity.
  - (* p1 <> p, p2 <> p: both from original system *)
    apply Nat.eqb_neq in Ep1. apply Nat.eqb_neq in Ep2.
    (* Use original L5 *)
    exact (ss_L5_valid L S p1 p2 e' H1 H2).
Qed.

(** Build the updated system with proof of L5 *)
Definition system_update (S : StructuredSystem L) (p : Position) (e : ElemType S)
  (Hvalid : InsertionValid S p e) : StructuredSystem L := {|
  ss_base := ss_base L S;
  ss_assignment := update_assignment S p e;
  ss_L5_valid := update_preserves_L5 S p e Hvalid;
|}.

(** The new element is now in the system *)
Lemma update_element_present :
  forall (S : StructuredSystem L) (p : Position) (e : ElemType S)
         (Hvalid : InsertionValid S p e),
    ss_assignment L (system_update S p e Hvalid) p = Some e.
Proof.
  intros S p e Hvalid.
  unfold system_update, update_assignment. simpl.
  rewrite Nat.eqb_refl. reflexivity.
Qed.

(** Old elements are preserved *)
Lemma update_preserves_old :
  forall (S : StructuredSystem L) (p : Position) (e : ElemType S)
         (Hvalid : InsertionValid S p e) (q : Position),
    q <> p ->
    ss_assignment L (system_update S p e Hvalid) q = ss_assignment L S q.
Proof.
  intros S p e Hvalid q Hneq.
  unfold system_update, update_assignment. simpl.
  destruct (Nat.eqb q p) eqn:Eqp.
  - apply Nat.eqb_eq in Eqp. contradiction.
  - reflexivity.
Qed.

(** COROLLARY: L4 (Difference_Exists) is preserved after update *)
(** If L4 held before and new element is distinguishable, L4 still holds *)
Lemma update_preserves_L4 :
  forall (S : StructuredSystem L) (p : Position) (e : ElemType S)
         (Hvalid : InsertionValid S p e),
    (* If original system satisfies: different elements have different positions *)
    (forall e1 e2 p1 p2, 
       ss_assignment L S p1 = Some e1 -> 
       ss_assignment L S p2 = Some e2 ->
       e1 <> e2 -> p1 <> p2) ->
    (* Then updated system also satisfies this *)
    (forall e1 e2 p1 p2,
       ss_assignment L (system_update S p e Hvalid) p1 = Some e1 ->
       ss_assignment L (system_update S p e Hvalid) p2 = Some e2 ->
       e1 <> e2 -> p1 <> p2).
Proof.
  intros S p e [Hfree Hdist] HL4 e1 e2 p1 p2 H1 H2 Hneq.
  unfold system_update, update_assignment in *. simpl in *.
  destruct (Nat.eqb p1 p) eqn:Ep1;
  destruct (Nat.eqb p2 p) eqn:Ep2.
  - (* p1 = p, p2 = p, so e1 = e2 = e, contradiction with Hneq *)
    injection H1 as He1. injection H2 as He2.
    subst. exfalso. apply Hneq. reflexivity.
  - (* p1 = p, p2 <> p, so p1 <> p2 *)
    apply Nat.eqb_eq in Ep1. apply Nat.eqb_neq in Ep2.
    congruence.
  - (* p1 <> p, p2 = p, so p1 <> p2 *)
    apply Nat.eqb_neq in Ep1. apply Nat.eqb_eq in Ep2.
    congruence.
  - (* p1 <> p, p2 <> p: use original L4 *)
    apply Nat.eqb_neq in Ep1. apply Nat.eqb_neq in Ep2.
    apply HL4 with e1 e2; assumption.
Qed.

(** DECIDABILITY: We can check if insertion is valid (for finite systems) *)
(** For a position p in a finite system, we can check:
    1. Is p free? (compare with all occupied positions)
    2. Is e distinguishable? (compare with all existing elements) *)

(** Count of elements in system (for finite systems) *)
Definition system_size (S : StructuredSystem L) (bound : nat) : nat :=
  length (filter (fun p => match ss_assignment L S p with 
                           | Some _ => true 
                           | None => false 
                           end) 
                 (seq 0 bound)).

(** Helper: filter with pointwise-equal predicates gives equal results *)
Lemma filter_ext_in_nat :
  forall (f g : nat -> bool) (l : list nat),
    (forall a, In a l -> f a = g a) -> filter f l = filter g l.
Proof.
  intros f g l Hfg. induction l as [|x l' IH].
  - reflexivity.
  - simpl. rewrite Hfg by (left; reflexivity).
    destruct (g x); [f_equal |]; apply IH;
    intros a Ha; apply Hfg; right; exact Ha.
Qed.

(** Helper: seq produces a list with no duplicates *)
Lemma NoDup_seq_local : forall start len, NoDup (seq start len).
Proof.
  intros start len. revert start. induction len as [|n IH]; intro start.
  - constructor.
  - simpl. constructor.
    + rewrite in_seq. lia.
    + apply IH.
Qed.

(** After update, size increases by 1 *)
Lemma update_increases_size :
  forall (Sys : StructuredSystem L) (p : Position) (e : ElemType Sys)
         (Hvalid : InsertionValid Sys p e) (bound : nat),
    (p < bound)%nat ->
    system_size (system_update Sys p e Hvalid) bound = (1 + system_size Sys bound)%nat.
Proof.
  intros Sys p e Hvalid bound Hp.
  destruct Hvalid as [Hfree Hdist].
  unfold system_size, system_update, update_assignment. simpl.
  (* Prove via induction on a general NoDup list containing p *)
  enough (H : forall l,
    NoDup l -> In p l ->
    length (filter
      (fun q => match (if (q =? p)%nat then Some e
                       else ss_assignment L Sys q)
                with Some _ => true | None => false end) l) =
    S (length (filter
      (fun q => match ss_assignment L Sys q
                with Some _ => true | None => false end) l))).
  { apply H. apply NoDup_seq_local. apply in_seq. lia. }
  intros l Hnd Hin.
  induction l as [|a l' IH].
  - inversion Hin.
  - inversion Hnd as [| ? ? Hna Hnd']. subst.
    destruct Hin as [Heq | Hin'].
    + (* a = p *)
      subst a. simpl filter.
      rewrite Nat.eqb_refl. simpl.
      rewrite Hfree. simpl.
      (* S (length (filter f l')) = S (length (filter g l')) *)
      f_equal. f_equal.
      apply filter_ext_in_nat.
      intros q Hq.
      assert (Hqp : (q =? p)%nat = false).
      { apply Nat.eqb_neq. intro. subst. contradiction. }
      rewrite Hqp. reflexivity.
    + (* a <> p, but p is in l' *)
      assert (Hneq : a <> p) by (intro; subst; contradiction).
      simpl filter.
      assert (Hap : (a =? p)%nat = false) by (apply Nat.eqb_neq; exact Hneq).
      rewrite Hap.
      destruct (ss_assignment L Sys a); simpl;
        [f_equal |]; apply IH; assumption.
Qed.

End SystemUpdate.


(* ========================================================================= *)
(*                   PART XI: COMPLETE INTEGRATION                          *)
(* ========================================================================= *)

(**
  COMPLETE STRUCTURED SYSTEM WITH L4 + L5
  ========================================

  - P1, P2: the label of the criterion lies below the level of the system
  - P4: a finite depth and, if given, a productive generator
  - L4: cs_L4_holds; by L4_holds_by_place it holds in every structured system
  - L5: ss_L5_valid: one element has one place
*)



Section CompleteSystem.

Record CompleteSystem (L : Level) : Type := mkCompleteSystem {
  cs_structured : StructuredSystem L;
  cs_generator : option (ProductiveGenerator (crit_domain L (sys_criterion L (ss_base L cs_structured))));
  cs_depth : nat;
  
  (** L4 holds in this system *)
  cs_L4_holds : L4_principle L cs_structured;
}.

(** Example: the natural numbers with the successor, nat_complete_system in
    foundation/CoreRecordsDerived.v: the number p stands at the place p, the generator
    starts with 0 and goes to S, and S n <> n makes it productive. *)






End CompleteSystem.


(* ========================================================================= *)
(*        PART XII: TASK 1 - ACCESS ONLY THROUGH POSITION                   *)
(* ========================================================================= *)

(**
  ACCESS THROUGH THE POSITION
  ===========================

  access_at gives the element that stands at a position, if any.  PositionedAccess keeps
  an element together with its position and the proof that it stands there.  Then the
  position determines the element (access_determined_by_position), and by L5 the element
  determines the position (positioned_access_unique).

  The type of the elements is not hidden: the records of this file are open.
*)



Section OpaqueAccess.

Variable L : Level.

(** The element at a position, if the position is occupied *)

Definition access_at (S : StructuredSystem L) (p : Position) 
  : option (crit_domain L (sys_criterion L (ss_base L S))) :=
  ss_assignment L S p.

(** Positioned access: we know element exists but access via position *)
Record PositionedAccess (S : StructuredSystem L) : Type := mkPositionedAccess {
  pa_position : Position;
  pa_element : crit_domain L (sys_criterion L (ss_base L S));
  pa_valid : ss_assignment L S pa_position = Some pa_element;
}.

(** A PositionedAccess carries the proof that the element stands at the position *)


(** THEOREM: Access is determined by position *)
Lemma access_determined_by_position :
  forall (S : StructuredSystem L) (pa1 pa2 : PositionedAccess S),
    pa_position S pa1 = pa_position S pa2 ->
    pa_element S pa1 = pa_element S pa2.
Proof.
  intros S [p1 e1 H1] [p2 e2 H2] Hpos.
  simpl in *. subst p2.
  rewrite H1 in H2. 
  injection H2 as Heq. exact Heq.
Qed.

(** If two PositionedAccess have same element, same position (by L5) *)
Lemma positioned_access_unique :
  forall (S : StructuredSystem L) (pa1 pa2 : PositionedAccess S),
    pa_element S pa1 = pa_element S pa2 ->
    pa_position S pa1 = pa_position S pa2.
Proof.
  intros S pa1 pa2 Helem.
  destruct pa1 as [p1 e1 H1].
  destruct pa2 as [p2 e2 H2].
  simpl in Helem. subst e2.
  exact (ss_L5_valid L S p1 p2 e1 H1 H2).
Qed.

(** An element of the domain without a place is not an element of the structured system:
    element_at asks for a position. *)


(** One element at two positions: the positions are equal (by L5) *)
Lemma same_element_same_position :
  forall (S : StructuredSystem L) (p1 p2 : Position) 
         (e : crit_domain L (sys_criterion L (ss_base L S))),
    ss_assignment L S p1 = Some e ->
    ss_assignment L S p2 = Some e ->
    p1 = p2.
Proof.
  intros S p1 p2 e H1 H2.
  exact (ss_L5_valid L S p1 p2 e H1 H2).
Qed.

End OpaqueAccess.


(* ========================================================================= *)
(*        PART XIII: TASK 2 - CANTOR'S PARADOX BLOCKED                      *)
(* ========================================================================= *)

(**
  CANTOR'S PARADOX: THE SET OF ALL SETS
  ======================================

  Classical paradox: for "the set of all sets" S the power set P(S) would be larger than
  S, and yet a part of S.

  In the Theory of Systems the collection of all systems is not formed:
  a criterion speaks about a level below its system, and the tower of levels has no last
  storey.  There is no level from which all systems would lie below.

  WHAT THE FORMULAS SAY
  The theorems below are about the label: no criterion of level L carries the label L.
  The premise about the domain is not used in the proofs.

  ABOUT COQ
  The type "forall L, System L" is an ordinary type in the same universe as System L.
  It cannot be a crit_domain for the same reason as System L1 cannot: crit_domain lies
  one universe lower.  The reason is not that it is a dependent product.
*)








Section CantorParadox.

(** For every level L: a criterion over the systems of level L with the label L does not exist *)






Theorem cantor_paradox_blocked_v1 :
  forall L,
    ~ exists (C : Criterion L), 
      (** Domain would need to contain systems at level L itself *)
      crit_domain L C = System L /\
      crit_level_witness L C = L.
Proof.
  intros L [C [Hdom Hlev]].
  pose proof (crit_level_valid L C) as Hvalid.
  rewrite Hlev in Hvalid.
  (** Now we need level_lt L L, and this is refuted *)
  apply (level_lt_irrefl L). exact Hvalid.
Qed.

(** The same about a system: its criterion does not carry the label of its own level *)

Theorem no_self_level_elements :
  forall L (S : System L),
    ~ (crit_domain L (sys_criterion L S) = System L /\
       crit_level_witness L (sys_criterion L S) = L).
Proof.
  intros L S [Hdom Hlev].
  pose proof (crit_level_valid L (sys_criterion L S)) as Hvalid.
  rewrite Hlev in Hvalid.
  exact (level_lt_irrefl L Hvalid).
Qed.

(** The case L2.  This is the same statement as russell_paradox_blocked above: both speak
    about the label, not about the collection that was to be formed. *)
















Theorem cantor_no_system_of_all_L2_systems :
  ~ exists (C : Criterion L2),
    (** Trying to have all L2 systems as self-level elements *)
    crit_domain L2 C = System L2 /\
    crit_level_witness L2 C = L2.
Proof.
  intros [C [Hdom Hlev]].
  pose proof (crit_level_valid L2 C) as Hvalid.
  rewrite Hlev in Hvalid.
  (** Hvalid : L2 << L2 contradicts irreflexivity *)
  exact (level_lt_irrefl L2 Hvalid).
Qed.

(** READING

  Cantor's paradox asks: "What is the cardinality of the set of all sets?"

  In the Theory of Systems the question has no subject:
  - each system of level L has elements of levels below L;
  - the hierarchy has no top: L1, L2, L3, ... goes on as a process;
  - "all systems" would need a level above all levels.

  The paradox is not formed: its object cannot be constructed.
*)




End CantorParadox.


(* ========================================================================= *)
(*        PART XIV: TASK 3 - REALPROCESS AS STRUCTUREDSYSTEM                *)
(* ========================================================================= *)

(**
  A REAL PROCESS AS A STRUCTURED SYSTEM
  =====================================

  A real process is a sequence of rationals, R : nat -> Q.

  Its values are not yet a structured system: the process 0, 0, 0, ... has one value at
  all places, and ss_L5_valid asks for one place for one element.
  The elements of a process are its steps: the step number n with the value R n.
  Different steps are different elements even when the values coincide.  So every process is
  a structured system of steps (process_steps).

  The Cauchy property is a further condition on the values.
*)

Section RealProcessConnection.

(** Criterion and system of rational numbers *)
Definition QCriterion : Criterion L2 := {|
  crit_domain := Q;
  crit_predicate := fun _ => True;  (** All rationals are valid *)
  crit_level_witness := L1;
  crit_level_valid := L1_lt_L2;
|}.

Definition QSystem : System L2 := {|
  sys_criterion := QCriterion;
  sys_pos_bound := Unbounded;
  sys_uniqueness := UniquePerRole;
|}.

(** Criterion and system of steps: a step is a number together with a value *)
Definition StepCriterion : Criterion L2 := {|
  crit_domain := (nat * Q)%type;
  crit_predicate := fun _ => True;
  crit_level_witness := L1;
  crit_level_valid := L1_lt_L2;
|}.

Definition StepSystem : System L2 := {|
  sys_criterion := StepCriterion;
  sys_pos_bound := Unbounded;
  sys_uniqueness := UniquePerRole;
|}.

(** The values of a process, place by place *)
Definition Sequence := Position -> option Q.

Definition total_to_assignment (R : nat -> Q) : Sequence :=
  fun p => Some (R p).

(** The values alone do not satisfy L5: the constant process has one value at two places *)
Lemma constant_values_break_L5 :
  ~ (forall p1 p2 e,
       total_to_assignment (fun _ => 0) p1 = Some e ->
       total_to_assignment (fun _ => 0) p2 = Some e ->
       p1 = p2).
Proof.
  intro H. specialize (H 0%nat 1%nat 0 eq_refl eq_refl). discriminate.
Qed.

(** When the values do not repeat, they do *)
Lemma injective_assignment_L5 :
  forall (R : nat -> Q),
    (forall n m, R n = R m -> n = m) ->
    forall p1 p2 e,
      total_to_assignment R p1 = Some e ->
      total_to_assignment R p2 = Some e ->
      p1 = p2.
Proof.
  intros R Hinj p1 p2 e H1 H2.
  unfold total_to_assignment in *.
  inversion H1. inversion H2.
  apply Hinj. congruence.
Qed.

(** The steps of any process satisfy L5 *)
Definition step_assignment (R : nat -> Q) : Position -> option (nat * Q) :=
  fun p => Some (p, R p).

Lemma functional_assignment_L5 :
  forall (R : nat -> Q) p1 p2 e,
    step_assignment R p1 = Some e ->
    step_assignment R p2 = Some e ->
    p1 = p2.
Proof.
  intros R p1 p2 [n q] H1 H2.
  unfold step_assignment in *. congruence.
Qed.

(** Every process is a structured system of its steps *)
Definition process_steps (R : nat -> Q) : StructuredSystem L2 :=
  mkStructuredSystem L2 StepSystem (step_assignment R) (functional_assignment_L5 R).

(** The Cauchy property of the values *)
Definition cauchy_like (R : nat -> Q) : Prop :=
  forall eps : Q, 0 < eps ->
    exists N, forall n m,
      (n >= N)%nat -> (m >= N)%nat -> Qabs (R n - R m) < eps.

(** A process with the Cauchy property; as a structured system it is process_steps *)
Record CauchyStructuredSystem : Type := mkCauchySystem {
  css_sequence : nat -> Q;
  css_cauchy : cauchy_like css_sequence;
}.

(** An enumeration of processes is a system of level L3 with the indices as its domain.
    For every enumeration ShrinkingIntervals_ERR.v builds, by trisection, a process that
    differs from each of the enumerated ones (unit_interval_uncountable_trisect_v2).
    The construction itself is a function from enumerations to processes. *)
Definition EnumerationCriterion : Criterion L3 := {|
  crit_domain := nat;  (** Indices into the enumeration *)
  crit_predicate := fun _ => True;
  crit_level_witness := L1;
  crit_level_valid := L1_lt_L3;
|}.

End RealProcessConnection.

















(* ========================================================================= *)
(*        PART XV: INTEGRATION SUMMARY                                      *)
(* ========================================================================= *)

(**
  ACCESS THROUGH THE POSITION
  - PositionedAccess keeps an element with its position; position and element determine
    each other.

  CANTOR'S PARADOX
  - cantor_paradox_blocked_v1: no criterion of level L carries the label L.

  REAL PROCESSES
  - The steps of a process are a structured system of level L2 (process_steps).
  - The Cauchy property is a condition on the values (cauchy_like).
  - An enumeration of processes has the level L3, its domain holds the indices.

  UNCOUNTABILITY IN THIS FRAMEWORK
  1. Given an enumeration E of processes.
  2. A process D is constructed from E by trisection.
  3. D differs from every E(n).
  4. So D is not among the values of E: no enumeration exhausts the processes.

  The levels here: rationals are atoms; processes are systems of level L2; enumerations
  have the level L3; the proof speaks about enumerations.
*)




















(* ========================================================================= *)
(*                   PART XVI: SUMMARY                                      *)
(* ========================================================================= *)

(**
  IDENTITY
    A = A is the Law of Identity.  Essence: rules and necessary roles.

  LEVELS
    Logic is the foundation (L1).  System records begin at L2.  Every element stands
    one or more levels below its whole.  There is no last level.

  THE LAWS OF LOGIC AND WHERE THIS FILE USES THEM
    L1  Identity               systems_intensionally_equal
    L2  Non-contradiction      level_lt_irrefl: not (L << L)
    L3  Excluded middle        not used in the proofs of this file
    L4  Sufficient reason      L4_holds_by_place; pgen_productive: no idle step
    L5  Order                  level_lt; ss_L5_valid: one element, one place; L5_resolve

  THE PRINCIPLES
    P1  Hierarchy              P1_no_self_membership
    P2  Primacy of criterion   the field crit_level_valid; P2_always_holds
    P3  Intensional identity   P3_two_empty_systems_differ
    P4  Finite actuality       Generator and Process with a finite depth

  THE RECORDS
    Criterion, System          what belongs to the system
    StructuredSystem           places of the elements
    StructuredProcess          a structured system with a productive generator
    FunctionalSystem           Elements, Roles, Rules (below)

  MAIN THEOREMS
    L4_holds_by_place              in a structured system every difference has a ground
    access_determined_by_position  one position, one element
    positioned_access_unique       one element, one position (L5)
    update_increases_size          an admissible insertion adds exactly one element
    russell_paradox_blocked, cantor_paradox_blocked_v1
                                   no criterion carries the label of its own level

  RUSSELL'S THEORY OF TYPES imposes a hierarchy as a remedy for the paradox.  Here the
  hierarchy is derived from the structure of distinction, and the paradoxical
  construction is an error of construction.
*)









































































Print Assumptions russell_paradox_blocked.
Print Assumptions P1_no_self_membership.
Print Assumptions P3_two_empty_systems_differ.
Print Assumptions L4_equiv_Difference.
Print Assumptions sp_L4_implies_grounded.


(* ========================================================================= *)
(*        PART XVII: E/R/R - FUNCTIONAL SYSTEM (Elements/Roles/Rules)       *)
(* ========================================================================= *)

(**
  E/R/R: THREE ASPECTS OF THE ACT OF DISTINCTION
  ==============================================
  
  PHILOSOPHICAL DEDUCTION FROM FIRST PRINCIPLE:
  
  A = exists                           [First Principle]
       |
       v
  A is distinguishable from ~A         [Definition of existence]
       |
       v
  ACT OF DISTINCTION                   [Primary Actualization]
   |-- WHAT: A (substrate)             -> Elements
   |-- HOW: separation A/~A            -> Roles  
   +-- WHY: L1-L5                      -> Rules
  
  E/R/R are THREE ASPECTS of a single act, not three parts.
  Impossible to have distinction without all three simultaneously.
  
  DEDUCTION FROM LAWS L1-L5:
  - L1 (Identity):           A = A -> Elements preserve identity
  - L2 (Non-contradiction):  ~(A /\ ~A) -> Roles are consistent
  - L3 (Excluded middle):    A \/ ~A -> Element either satisfies Role or not
  - L4 (Sufficient reason):  Distinction is self-grounding -> Rules are primary
  - L5 (Order):              Hierarchy -> Rules > Roles > Elements
  
  PRODUCTS (Actualization from P4):
  
  Process (potential) --[Constitution]--> Product (actual)
  
  Products(L) = Elements(L+1)   [from P1 + L5]
*)

Section ERR_FunctionalSystem.

(** ======================================================================= *)
(**                    CONSTITUTION (L4 + P2)                               *)
(** ======================================================================= *)

Definition Constitution := forall (D : Type) (R : D -> D -> Prop), Prop.

Definition TrivialConstitution : Constitution :=
  fun (D : Type) (R : D -> D -> Prop) => True.

Definition EquivalenceConstitution : Constitution :=
  fun (D : Type) (R : D -> D -> Prop) =>
    (forall x : D, R x x) /\
    (forall x y : D, R x y -> R y x) /\
    (forall x y z : D, R x y -> R y z -> R x z).

(** ======================================================================= *)
(**                    FUNCTIONAL SYSTEM                                    *)
(** ======================================================================= *)

Record FunctionalSystem (L : Level) := mkFunctionalSystem {
  fs_constitution : Constitution;
  fs_domain : Type;
  fs_relations : fs_domain -> fs_domain -> Prop;
  fs_functional : fs_constitution fs_domain fs_relations;
  fs_element_level : fs_domain -> Level;
  fs_level_valid : forall e, fs_element_level e << L
}.

Arguments fs_constitution {L}.
Arguments fs_domain {L}.
Arguments fs_relations {L}.
Arguments fs_functional {L}.
Arguments fs_element_level {L}.
Arguments fs_level_valid {L}.

(** E/R/R Aspect Extraction *)
Definition get_Elements {L : Level} (S : FunctionalSystem L) : Type :=
  fs_domain S.

Definition get_Roles {L : Level} (S : FunctionalSystem L) 
  : fs_domain S -> fs_domain S -> Prop :=
  fs_relations S.

Definition get_Rules {L : Level} (S : FunctionalSystem L) : Prop :=
  fs_constitution S (fs_domain S) (fs_relations S).

(** ======================================================================= *)
(**                    L1: ATOMIC SYSTEMS                                   *)
(** ======================================================================= *)

Definition NatOrderFunctionalSystem : FunctionalSystem L2.
Proof.
  refine {|
    fs_constitution := TrivialConstitution;
    fs_domain := nat;
    fs_relations := le;
    fs_functional := I;
    fs_element_level := fun _ => L1;
    fs_level_valid := fun _ => _
  |}.
  exact L1_lt_L2.
Defined.

(** ======================================================================= *)
(**                    PRODUCTS OF L1 (P4 - Actualization)                  *)
(** ======================================================================= *)

Definition ERR_Process := nat -> Q.

Definition ERR_Q_close (eps : Q) (q1 q2 : Q) : Prop :=
  Qabs (q1 - q2) < eps.

Definition ERR_is_Cauchy (seq : ERR_Process) : Prop :=
  forall eps : Q, eps > 0 ->
    exists N : nat, forall m n : nat,
      (m > N)%nat -> (n > N)%nat ->
      ERR_Q_close eps (seq m) (seq n).

Record ERR_CauchyProcess := mkERR_CauchyProcess {
  err_cp_seq : ERR_Process;
  err_cp_cauchy : ERR_is_Cauchy err_cp_seq
}.

Definition err_cauchy_equiv (p1 p2 : ERR_CauchyProcess) : Prop :=
  forall eps : Q, eps > 0 ->
    exists N : nat, forall n : nat,
      (n > N)%nat ->
      ERR_Q_close eps (err_cp_seq p1 n) (err_cp_seq p2 n).

Lemma err_cauchy_equiv_refl : forall p, err_cauchy_equiv p p.
Proof.
  intros p eps Heps. exists 0%nat. intros n Hn.
  unfold ERR_Q_close.
  setoid_replace (err_cp_seq p n - err_cp_seq p n) with 0 by ring.
  rewrite Qabs_pos; [assumption | apply Qle_refl].
Qed.

Lemma err_cauchy_equiv_sym : forall p1 p2, 
  err_cauchy_equiv p1 p2 -> err_cauchy_equiv p2 p1.
Proof.
  intros p1 p2 H eps Heps.
  destruct (H eps Heps) as [N HN]. exists N. intros n Hn.
  specialize (HN n Hn). unfold ERR_Q_close in *.
  setoid_replace (err_cp_seq p2 n - err_cp_seq p1 n) 
    with (-(err_cp_seq p1 n - err_cp_seq p2 n)) by ring.
  rewrite Qabs_opp. exact HN.
Qed.

Lemma err_cauchy_equiv_trans : forall p1 p2 p3, 
  err_cauchy_equiv p1 p2 -> err_cauchy_equiv p2 p3 -> err_cauchy_equiv p1 p3.
Proof.
  intros p1 p2 p3 H12 H23 eps Heps.
  assert (Heps2 : eps / (2#1) > 0).
  { apply Qlt_shift_div_l; [reflexivity | ].
    setoid_replace (0 * (2#1)) with 0 by ring. exact Heps. }
  destruct (H12 (eps/(2#1)) Heps2) as [N1 HN1].
  destruct (H23 (eps/(2#1)) Heps2) as [N2 HN2].
  exists (max N1 N2). intros n Hn.
  assert (Hn1 : (n > N1)%nat) by lia.
  assert (Hn2 : (n > N2)%nat) by lia.
  specialize (HN1 n Hn1). specialize (HN2 n Hn2).
  unfold ERR_Q_close in *.
  apply Qle_lt_trans with (Qabs (err_cp_seq p1 n - err_cp_seq p2 n) + 
                           Qabs (err_cp_seq p2 n - err_cp_seq p3 n)).
  - setoid_replace (err_cp_seq p1 n - err_cp_seq p3 n) 
      with ((err_cp_seq p1 n - err_cp_seq p2 n) + 
            (err_cp_seq p2 n - err_cp_seq p3 n)) by ring.
    apply Qabs_triangle.
  - setoid_replace eps with (eps/(2#1) + eps/(2#1)) by field.
    apply Qplus_lt_compat; assumption.
Qed.

(** ======================================================================= *)
(**                    L2: REAL PROCESSES                                   *)
(** ======================================================================= *)

Definition RealProcessFunctionalSystem : FunctionalSystem L3.
Proof.
  refine {|
    fs_constitution := EquivalenceConstitution;
    fs_domain := ERR_CauchyProcess;
    fs_relations := err_cauchy_equiv;
    fs_functional := _;
    fs_element_level := fun _ => L2;
    fs_level_valid := fun _ => _
  |}.
  - split; [| split].
    + exact err_cauchy_equiv_refl.
    + exact err_cauchy_equiv_sym.
    + exact err_cauchy_equiv_trans.
  - exact L2_lt_L3.
Defined.

(** ======================================================================= *)
(**                    PRODUCTS OF L2                                       *)
(** ======================================================================= *)

Definition ERR_Enumeration := nat -> ERR_CauchyProcess.

Definition err_enum_equiv (E1 E2 : ERR_Enumeration) : Prop :=
  forall n : nat, err_cauchy_equiv (E1 n) (E2 n).

Lemma err_enum_equiv_refl : forall E, err_enum_equiv E E.
Proof. intros E n. apply err_cauchy_equiv_refl. Qed.

Lemma err_enum_equiv_sym : forall E1 E2, 
  err_enum_equiv E1 E2 -> err_enum_equiv E2 E1.
Proof. intros E1 E2 H n. apply err_cauchy_equiv_sym. apply H. Qed.

Lemma err_enum_equiv_trans : forall E1 E2 E3, 
  err_enum_equiv E1 E2 -> err_enum_equiv E2 E3 -> err_enum_equiv E1 E3.
Proof. 
  intros E1 E2 E3 H12 H23 n. 
  apply err_cauchy_equiv_trans with (E2 n); [apply H12 | apply H23]. 
Qed.

(** ======================================================================= *)
(**                    L3: ENUMERATIONS                                     *)
(** ======================================================================= *)

Definition EnumerationFunctionalSystem : FunctionalSystem L4_level.
Proof.
  refine {|
    fs_constitution := EquivalenceConstitution;
    fs_domain := ERR_Enumeration;
    fs_relations := err_enum_equiv;
    fs_functional := _;
    fs_element_level := fun _ => L3;
    fs_level_valid := fun _ => _
  |}.
  - split; [| split].
    + exact err_enum_equiv_refl.
    + exact err_enum_equiv_sym.
    + exact err_enum_equiv_trans.
  - simpl. left. reflexivity.
Defined.

(** ======================================================================= *)
(**                    LEVEL CHAIN DEMONSTRATION                            *)
(** ======================================================================= *)

Check (get_Elements NatOrderFunctionalSystem).
Check (get_Elements RealProcessFunctionalSystem).
Check (get_Elements EnumerationFunctionalSystem).

(** ======================================================================= *)
(**                    PARADOX BLOCKING                                     *)
(** ======================================================================= *)

Theorem err_self_reference_blocked : 
  ~ (exists (S : FunctionalSystem L3), 
       fs_domain S = FunctionalSystem L3 /\
       forall e, fs_element_level S e = L3).
Proof.
  intros [S [Hdom Hlev]].
  assert (He : fs_domain S) by (rewrite Hdom; exact RealProcessFunctionalSystem).
  pose proof (fs_level_valid S He) as Hlt.
  rewrite Hlev in Hlt.
  exact (level_lt_irrefl L3 Hlt).
Qed.

Print Assumptions err_self_reference_blocked.

End ERR_FunctionalSystem.

