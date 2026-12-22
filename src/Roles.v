(* ========================================================================= *)
(*                    ROLES: L4-GROUNDED PURPOSE THEORY                    *)
(*                                                                          *)
(*  Part of: Theory of Systems — Coq Formalization                         *)
(*                                                                          *)
(*  Roles are WHY an element exists in a system — grounded in L4            *)
(*  (Sufficient Reason). An element without a role violates L4.             *)
(*                                                                          *)
(*  E/R/R aspects of a single act of distinction:                           *)
(*    Elements (WHAT)     ← L1 (Identity)                                  *)
(*    Roles    (WHY/FOR)  ← L4 (Sufficient Reason)                         *)
(*    Rules    (HOW)      ← L5 (Order)                                     *)
(*                                                                          *)
(*  Construct with ConcreteRoles. Parts I and VI check existing records.    *)
(*  STATUS: 50 Qed, 3 Defined, 0 Admitted, 0 axioms                         *)
(*  Author: Horsocrates | Date: March 2026                                  *)
(* ========================================================================= *)

From Stdlib Require Import Init.Nat.
From Stdlib Require Import List.
From Stdlib Require Import PeanoNat.
From Stdlib Require Import Lia.
From ToS Require Import ToS_Axioms.
From Stdlib Require Import Classical_Pred_Type.
Import ListNotations.

From ToS Require Import TheoryOfSystems_Core_ERR.

(* ========================================================================= *)
(*                   PART I: ROLE ASSIGNMENT AND GROUNDING                  *)
(* ========================================================================= *)

(**
  ROLE GROUNDING (L4)
  ====================

  An element in a well-formed system MUST have a role.
  A role is not "metadata" — it's the REASON the element is in the system.

  Without a role, the element has no sufficient reason to exist in the system.
  This is not a missing field — it's a well-formedness VIOLATION.
*)

Section RoleTheory.

Variable L : Level.

(** Element type for a given system *)
Definition ElemOf (S : System L) : Type :=
  crit_domain L (sys_criterion L S).

(** A role assignment: binds an element to a role in a structured system *)
Record RoleAssignment (S : StructuredSystem L) : Type := mkRoleAssignment {
  ra_position : Position;
  ra_role : RoleSpec (crit_domain L (sys_criterion L (ss_base L S)));
  ra_element : crit_domain L (sys_criterion L (ss_base L S));
  (* The element is actually at the assigned position *)
  ra_at_position : ss_assignment L S ra_position = Some ra_element;
  (* The element satisfies the role's filter *)
  ra_satisfies : rspec_filter _ ra_role ra_element;
}.

(** Coverage alone asks for a reason at each occupied position. *)
Definition positions_grounded (S : StructuredSystem L)
    (assignments : list (RoleAssignment S)) : Prop :=
  forall p e,
    ss_assignment L S p = Some e ->
    exists ra, In ra assignments /\ ra_position S ra = p.

(** Within a single system at a fixed instant the local role identifier
    names a concrete slot. Two different slots may have the same filter.
    Repeating the same appointment adds no new bearer. *)
Definition assignment_role_id (S : StructuredSystem L) (a : RoleAssignment S) :=
  rspec_id _ (ra_role S a).

Definition unique_role_positions (S : StructuredSystem L)
    (rows : list (RoleAssignment S)) : Prop :=
  forall a b, In a rows -> In b rows ->
    assignment_role_id S a = assignment_role_id S b ->
    ra_position S a = ra_position S b.

Definition check_role_positions (S : StructuredSystem L)
    (rows : list (RoleAssignment S)) : bool :=
  forallb (fun a => forallb (fun b =>
    if Nat.eqb (assignment_role_id S a) (assignment_role_id S b)
    then Nat.eqb (ra_position S a) (ra_position S b)
    else true) rows) rows.

Lemma check_role_positions_spec : forall S rows,
  check_role_positions S rows = true <-> unique_role_positions S rows.
Proof.
  intros S rows. unfold check_role_positions. rewrite forallb_forall. split.
  - intros H a b A B E. specialize (H a A).
    rewrite forallb_forall in H. specialize (H b B).
    rewrite E, Nat.eqb_refl in H. now apply Nat.eqb_eq.
  - intros H a A. rewrite forallb_forall. intros b B.
    destruct (Nat.eqb_spec (assignment_role_id S a) (assignment_role_id S b))
      as [E|E]; [apply Nat.eqb_eq; exact (H a b A B E)|reflexivity].
Qed.

(** This is the direction role -> bearer. The converse would prohibit an
    element from taking distinct compatible roles at its one position. *)
Theorem unique_role_bearers_iff : forall S rows,
  unique_role_positions S rows <->
  forall a b, In a rows -> In b rows ->
    assignment_role_id S a = assignment_role_id S b ->
    ra_element S a = ra_element S b.
Proof.
  intros S rows. split; intros H a b A B R; specialize (H a b A B R).
  - pose proof (ra_at_position S a) as P.
    rewrite H, (ra_at_position S b) in P. congruence.
  - apply (ss_L5_valid L S _ _ (ra_element S b)).
    + rewrite <- H. apply ra_at_position.
    + apply ra_at_position.
Qed.

(** The second conjunct enforces the system's declared policy, independently
    of the L4 coverage premise. MultiplePerRole remains available for
    legacy descriptions of role classes. See concrete_assignments below.
    Until 2026-12-13 the name L4_grounded meant coverage alone,
    which is now positions_grounded. *)
Definition L4_grounded (S : StructuredSystem L)
    (rows : list (RoleAssignment S)) : Prop :=
  positions_grounded S rows /\
  (sys_uniqueness L (ss_base L S) = UniquePerRole -> unique_role_positions S rows).

Lemma grounded_unique_bearer : forall S rows,
  L4_grounded S rows -> sys_uniqueness L (ss_base L S) = UniquePerRole ->
  forall a b, In a rows -> In b rows ->
    assignment_role_id S a = assignment_role_id S b ->
    ra_element S a = ra_element S b.
Proof.
  intros S rows [_ U] policy. exact (proj1 (unique_role_bearers_iff S rows) (U policy)).
Qed.

(** L4 grounding is a necessary condition for well-formedness *)
Lemma L4_grounded_implies_no_orphans :
  forall (S : StructuredSystem L) (assignments : list (RoleAssignment S)),
    L4_grounded S assignments ->
    forall p, position_occupied S p ->
    exists ra, In ra assignments /\ ra_position S ra = p.
Proof.
  intros S assignments [HL4 _] p [e Hp].
  exact (HL4 p e Hp).
Qed.

(* ========================================================================= *)
(*                   PART II: E/R/R CATEGORY SEPARATION                    *)
(* ========================================================================= *)

(**
  E/R/R CATEGORIES
  =================

  Every component in a system belongs to exactly one category:
    E (Element) — WHAT is being distinguished
    R (Role)    — WHY / FOR WHAT PURPOSE
    R (Rule)    — HOW the distinction is made

  These are not three independent "things" but three aspects of ONE act
  of distinction. An element cannot be its own rule.
*)

Inductive ERR_Category : Type :=
  | Cat_Element : ERR_Category
  | Cat_Role    : ERR_Category
  | Cat_Rule    : ERR_Category.

(** Categories are decidably equal *)
Lemma err_cat_eq_dec : forall (c1 c2 : ERR_Category), {c1 = c2} + {c1 <> c2}.
Proof.
  intros c1 c2.
  destruct c1, c2;
    try (left; reflexivity);
    right; discriminate.
Qed.

(** Category assignment for a system component *)
Record CategorizedComponent : Type := mkCategorized {
  cc_id : nat;
  cc_category : ERR_Category;
}.

(** Well-formedness: no component occupies two categories *)
Definition categories_exclusive (components : list CategorizedComponent) : Prop :=
  forall c1 c2,
    In c1 components -> In c2 components ->
    cc_id c1 = cc_id c2 ->
    cc_category c1 = cc_category c2.

(** An element cannot be its own rule: separation theorem *)
Theorem err_element_not_rule :
  forall (components : list CategorizedComponent) c,
    categories_exclusive components ->
    In c components ->
    cc_category c = Cat_Element ->
    ~ exists c', In c' components /\ cc_id c' = cc_id c /\ cc_category c' = Cat_Rule.
Proof.
  intros components c Hexcl Hin Hcat [c' [Hin' [Hid Hcat']]].
  assert (Heq := Hexcl c c' Hin Hin' (eq_sym Hid)).
  rewrite Hcat, Hcat' in Heq. discriminate.
Qed.

(** Symmetrically: a rule cannot be its own element *)
Theorem err_rule_not_element :
  forall (components : list CategorizedComponent) c,
    categories_exclusive components ->
    In c components ->
    cc_category c = Cat_Rule ->
    ~ exists c', In c' components /\ cc_id c' = cc_id c /\ cc_category c' = Cat_Element.
Proof.
  intros components c Hexcl Hin Hcat [c' [Hin' [Hid Hcat']]].
  assert (Heq := Hexcl c c' Hin Hin' (eq_sym Hid)).
  rewrite Hcat, Hcat' in Heq. discriminate.
Qed.

(* ========================================================================= *)
(*                   PART III: ROLE LEVEL PRESERVATION (P1)                 *)
(* ========================================================================= *)

(**
  ROLE-LEVEL SEPARATION
  ======================

  L is the level of the system playing the role. Its containing
  system must be one or more levels higher in this hierarchy.
  The level test alone cannot establish which system contains it.
  The criterion of the role bearer is checked separately below.
*)

(** Check the strict order of the bearer and parent levels. *)
Definition role_level_valid (ri : RoleInstance L) : Prop :=
  L << ri_parent_level L ri.

(** The system that plays a role has its criterion at a lower level *)
Lemma role_instance_respects_P2 :
  forall (ri : RoleInstance L),
    crit_level_witness L (sys_criterion L (ri_system L ri)) << L.
Proof.
  intros ri.
  exact (crit_level_valid L (sys_criterion L (ri_system L ri))).
Qed.

(* ========================================================================= *)
(*                   PART IV: L5 ROLE DETERMINACY                          *)
(* ========================================================================= *)

(**
  ROLE DETERMINACY UNDER L5
  ==========================

  L5's constitutive order assigns each role to a determinate position:
  the first qualifying element in L5's sequential order.
  L5 does not "resolve" an ambiguity — it defines the structure
  in which each role has exactly one position-bearer.

  This uses L5_resolve from Core_ERR.v.
*)

(** Candidates for a role: positions whose elements satisfy a decidable test.
    The decider [decide] is a boolean approximation of rspec_filter. *)
Definition role_candidates (S : StructuredSystem L)
    (decide : crit_domain L (sys_criterion L (ss_base L S)) -> bool)
    : list Position -> list Position :=
  filter (fun p =>
    match ss_assignment L S p with
    | Some e => decide e
    | None => false
    end).

(** L5 order assigns the role to the first qualifying position *)
Definition resolve_role (S : StructuredSystem L)
    (decide : crit_domain L (sys_criterion L (ss_base L S)) -> bool)
    (positions : list Position) (default : Position) : Position :=
  L5_resolve (role_candidates S decide positions) default.

(** L5 resolution is deterministic: same inputs → same output *)
Lemma resolve_role_deterministic :
  forall S decide positions default,
    resolve_role S decide positions default = resolve_role S decide positions default.
Proof.
  reflexivity.
Qed.

(** L5 resolve picks from candidates *)
Lemma resolve_role_le_all_candidates :
  forall S decide positions default p,
    In p (role_candidates S decide positions) ->
    role_candidates S decide positions <> [] ->
    (resolve_role S decide positions default <= p)%nat.
Proof.
  intros S decide positions default p Hin Hne.
  unfold resolve_role.
  apply L5_resolve_le_all; assumption.
Qed.

(* ========================================================================= *)
(*                   PART V: STATUS AS DERIVED CONCEPT                     *)
(* ========================================================================= *)

(**
  STATUS IS DERIVED
  ==================

  Status is not a fourth primitive alongside E/R/R.
  Status = state an element acquires when rules are applied.

  Given an element e and a set of rules, the status of e is DETERMINED.
  Status is an epiphenomenon of (Element, Rules), not an independent thing.
*)

Inductive ElementStatus : Type :=
  | ES_Active      (* Element currently fulfills its role *)
  | ES_Dormant     (* Element exists but role not currently active *)
  | ES_Constrained (* Element's behavior restricted by rules *)
  | ES_Free.       (* Element unconstrained by current rules *)

(** A status function assigns status based on element position and rules *)
Definition StatusFunction (E : Type) := E -> list (RoleSpec E) -> ElementStatus.

(** Status is deterministic: same element + same rules → same status *)
Lemma status_deterministic :
  forall (E : Type) (sf : StatusFunction E) (e : E) (rules : list (RoleSpec E)),
    sf e rules = sf e rules.
Proof.
  reflexivity.
Qed.

(** Status depends only on element and rules, not on naming or context *)
Lemma status_context_independent :
  forall (E : Type) (sf : StatusFunction E) (e : E)
         (rules1 rules2 : list (RoleSpec E)),
    rules1 = rules2 -> sf e rules1 = sf e rules2.
Proof.
  intros E sf e rules1 rules2 Heq.
  subst. reflexivity.
Qed.

(* ========================================================================= *)
(*                   PART VI: WELL-FORMEDNESS                              *)
(* ========================================================================= *)

(**
  E/R/R WELL-FORMEDNESS
  ======================

  This legacy record checks membership and placement. A Position here
  indexes a carrier in a register. Its role slots are a separate matter.
  Use concrete_assignments to audit an existing list of assignments.
*)

(** Membership and placement, independent of any list of appointments. *)
Record ERR_WellFormed (S : StructuredSystem L) : Prop := mkWellFormed {
  wf_L5 : forall p1 p2 e,
    ss_assignment L S p1 = Some e ->
    ss_assignment L S p2 = Some e ->
    p1 = p2;
  wf_L4 : forall p e,
    ss_assignment L S p = Some e ->
    crit_predicate L (sys_criterion L (ss_base L S)) e;
}.

(** Concrete roles always have one direct bearer when filled, including
    when the underlying placement comes from a legacy system. Coverage
    of mandatory vacancies and joint performance require further data. *)
Definition concrete_assignments (S : StructuredSystem L)
    (rows : list (RoleAssignment S)) : Prop :=
  ERR_WellFormed S /\ positions_grounded S rows /\ unique_role_positions S rows.

Lemma concrete_assignments_grounded : forall S rows,
  concrete_assignments S rows -> L4_grounded S rows.
Proof. intros S rows [_ [G U]]. split; [exact G|intros _; exact U]. Qed.

(** L5 is always satisfied by construction *)
Lemma wf_L5_from_structure :
  forall (S : StructuredSystem L),
    forall p1 p2 e,
      ss_assignment L S p1 = Some e ->
      ss_assignment L S p2 = Some e ->
      p1 = p2.
Proof.
  intros S p1 p2 e H1 H2.
  exact (ss_L5_valid L S p1 p2 e H1 H2).
Qed.

(** Well-formed systems satisfy L5 automatically *)
Lemma wf_has_L5 :
  forall (S : StructuredSystem L) (wf : ERR_WellFormed S),
    forall p1 p2 e,
      ss_assignment L S p1 = Some e ->
      ss_assignment L S p2 = Some e ->
      p1 = p2.
Proof.
  intros S wf.
  exact (wf_L5 S wf).
Qed.

(* ========================================================================= *)
(*                   PART VII: CONCRETE EXAMPLES                           *)
(* ========================================================================= *)

(**
  EXAMPLE: Natural numbers as a system with roles
  =================================================

  System: nat (at level L2)
  Elements: natural numbers
  Roles:
    - zero_role: function as base case (fulfilled by 0)
    - successor_role: function as inductive step (fulfilled by S n)
  Rules:
    - Each number has exactly one of these roles
    - zero_role has necessity Essential 1 (exactly one base case)
*)

(** Define roles for nat *)
Definition zero_role : RoleSpec nat := {|
  rspec_id := 0;
  rspec_filter := fun n => n = 0;
  rspec_necessity := Essential 1;
|}.

Definition successor_role : RoleSpec nat := {|
  rspec_id := 1;
  rspec_filter := fun n => exists m, n = S m;
  rspec_necessity := Optional;
|}.

(** Zero fulfills zero_role *)
Lemma zero_fulfills_zero_role : rspec_filter nat zero_role 0.
Proof. simpl. reflexivity. Qed.

(** Nonzero fulfills successor_role *)
Lemma succ_fulfills_successor_role :
  forall n, rspec_filter nat successor_role (S n).
Proof. simpl. intro n. exists n. reflexivity. Qed.

(** Every nat has exactly one role *)
Lemma nat_role_coverage :
  forall n, rspec_filter nat zero_role n \/ rspec_filter nat successor_role n.
Proof.
  intros n. destruct n.
  - left. simpl. reflexivity.
  - right. simpl. exists n. reflexivity.
Qed.

(** Roles are disjoint *)
Lemma nat_roles_disjoint :
  forall n, ~ (rspec_filter nat zero_role n /\ rspec_filter nat successor_role n).
Proof.
  intros n [H0 HS]. simpl in *.
  subst. destruct HS as [m Hm]. discriminate.
Qed.

End RoleTheory.

(* Construction order: a system's rules specify the concrete roles.
   Each declared role is itself the key of one slot. No Position or
   untyped assignment list is accepted by this construction. *)
Module ConcreteRoles.
Section Construction.
  Context {L : Level} {S : System L}.

  Record Plan (base : System L) := make_plan {
    Key : Type;
    spec : Key -> RoleSpec (ElemOf L base);
    ids_distinct : forall r t,
      rspec_id _ (spec r) = rspec_id _ (spec t) -> r = t;
    unit_slot : forall r,
      rspec_necessity _ (spec r) = Essential 1 \/
      rspec_necessity _ (spec r) = Optional
  }.
  Arguments Key {base}.
  Arguments spec {base}.
  Arguments ids_distinct {base}.
  Arguments unit_slot {base}.

  Variable plan : Plan S.
  Definition eligible (r : Key plan) (e : ElemOf L S) :=
    crit_predicate L (sys_criterion L S) e /\ rspec_filter _ (spec plan r) e.

  Record State := make_state {
    occupant : Key plan -> option (ElemOf L S);
    qualified : forall r e, occupant r = Some e -> eligible r e
  }.

  Definition empty : State :=
    make_state (fun _ => None) (fun _ _ E => ltac:(discriminate E)).

  Definition count (s : State) (r : Key plan) : nat :=
    match occupant s r with None => 0 | Some _ => 1 end.

  Theorem slot_zero_or_one : forall s r,
    (count s r = 0 /\ occupant s r = None) \/
    (count s r = 1 /\ exists! e, occupant s r = Some e).
  Proof.
    intros s r. unfold count. destruct (occupant s r) as [e|].
    - right. split; [reflexivity|]. exists e. split; [reflexivity|congruence].
    - left. split; reflexivity.
  Qed.

  Definition key_eq (r t : Key plan) : {r = t} + {r <> t}.
  Proof.
    destruct (Nat.eq_dec (rspec_id _ (spec plan r)) (rspec_id _ (spec plan t))) as [E|N].
    - left. exact (ids_distinct plan r t E).
    - right. intro E. subst t. contradiction.
  Defined.

  (* The slot must already be declared and vacant. Any change to an
     occupied slot requires an explicit release before a new assignment.
     Boundary of the guarantee: fill checks the vacancy and eligibility.
     Whether the rules of the project can be obeyed together (WF5) is
     settled before any appointment in foundation/ERRRuleConsistency.v:
     CheckedProject keeps a Plan, a specification of rules, their labels
     by role and the proof of WF5 in one record; that the specification
     fits the plan is justified separately. checked_fill is this fill on
     that plan. Called directly on a bare Plan, fill has no such proof. *)
  Definition fill (s : State) (r : Key plan) (e : ElemOf L S)
      (free : occupant s r = None) (ok : eligible r e) : State.
  Proof.
    refine (make_state (fun k => if key_eq k r then Some e else occupant s k) _).
    intros k x. destruct (key_eq k r) as [E|N].
    - subst k. intro X. injection X as X. now subst x.
    - apply qualified.
  Defined.

  Lemma fill_at : forall s r e free ok,
    occupant (fill s r e free ok) r = Some e.
  Proof. intros. simpl. destruct (key_eq r r); congruence. Qed.

  Lemma fill_other : forall s r e free ok k, k <> r ->
    occupant (fill s r e free ok) k = occupant s k.
  Proof. intros. simpl. destruct (key_eq k r); congruence. Qed.

  Definition release (s : State) (r : Key plan) : State.
  Proof.
    refine (make_state (fun k => if key_eq k r then None else occupant s k) _).
    intros k x. destruct (key_eq k r); [discriminate|apply qualified].
  Defined.

  Lemma release_at : forall s r, occupant (release s r) r = None.
  Proof. intros. simpl. destruct (key_eq r r); congruence. Qed.

  Lemma release_other : forall s r k, k <> r ->
    occupant (release s r) k = occupant s k.
  Proof. intros. simpl. destruct (key_eq k r); congruence. Qed.

  (* Even mandatory slots exist before staffing. The following condition
     concerns a complete roster at a given time, not an intermediate one. *)
  Definition staffed (s : State) :=
    forall r, rspec_necessity _ (spec plan r) = Essential 1 -> count s r = 1.

  Theorem essential_has_one : forall s r, staffed s ->
    rspec_necessity _ (spec plan r) = Essential 1 ->
    exists! e, occupant s r = Some e.
  Proof.
    intros s r ready required. specialize (ready r required).
    destruct (slot_zero_or_one s r) as [[E _]|[_ E]]; [congruence|exact E].
  Qed.

  (* A shared carrier must be able to discharge its entire assigned set
     of duties under the scheduling and resource rules of this system. *)
  Definition operational (s : State)
      (can_combine : ElemOf L S -> (Key plan -> Prop) -> Prop) :=
    staffed s /\ forall e, (exists r, occupant s r = Some e) ->
      can_combine e (fun r => occupant s r = Some e).
End Construction.
End ConcreteRoles.

(* ========================================================================= *)
(*                   PART VIII: CROSS-LEVEL THEOREMS                       *)
(* ========================================================================= *)

(**
  These theorems don't depend on a fixed level L.
*)

(** Every level has its own role instances *)
Lemma role_instances_per_level :
  forall L1_lev L2_lev (ri : RoleInstance L1_lev),
    ri_parent_level L1_lev ri = L2_lev ->
    L2_lev = ri_parent_level L1_lev ri.
Proof.
  intros. symmetry. exact H.
Qed.

(** ERR_Category has exactly 3 values *)
Lemma err_category_exhaustive :
  forall c : ERR_Category, c = Cat_Element \/ c = Cat_Role \/ c = Cat_Rule.
Proof.
  destruct c; auto.
Qed.

(** All three categories are distinct *)
Lemma err_categories_distinct :
  Cat_Element <> Cat_Role /\ Cat_Role <> Cat_Rule /\ Cat_Element <> Cat_Rule.
Proof.
  repeat split; discriminate.
Qed.

(** A FILLING: a system of some level fills a role in a containing system.
    The level of the filler changes from one filling to another, so each
    filling carries its own level. *)
Definition RoleFilling : Type := {L : Level & RoleInstance L}.

(** The filling respects the order of levels (P1): the containing system
    stands above the filler by one or more steps of this hierarchy. The
    test compares levels; which system contains the filler is established
    by the appointment, not by this test. *)
Definition filling_valid (f : RoleFilling) : Prop :=
  role_level_valid (projT1 f) (projT2 f).

Definition fillings_respect_levels (fs : list RoleFilling) : Prop :=
  forall f, In f fs -> filling_valid f.

(** The containing system never stands on the level of the filler. *)
Lemma filling_parent_differs : forall f, filling_valid f ->
  ri_parent_level (projT1 f) (projT2 f) <> projT1 f.
Proof.
  intros [L ri] H E. unfold filling_valid, role_level_valid in H.
  cbn in H, E. rewrite E in H. exact (level_lt_irrefl L H).
Qed.

(** Three strictly rising levels: the criterion of the filler, the filler,
    the containing system. *)
Lemma filling_three_levels : forall f, filling_valid f ->
  crit_level_witness (projT1 f)
    (sys_criterion (projT1 f) (ri_system (projT1 f) (projT2 f)))
    << projT1 f /\
  projT1 f << ri_parent_level (projT1 f) (projT2 f) /\
  crit_level_witness (projT1 f)
    (sys_criterion (projT1 f) (ri_system (projT1 f) (projT2 f)))
    << ri_parent_level (projT1 f) (projT2 f).
Proof.
  intros [L ri] H. unfold filling_valid, role_level_valid in H. cbn in H. cbn.
  split; [exact (role_instance_respects_P2 L ri)|].
  split; [exact H|].
  exact (level_lt_trans _ _ _ (role_instance_respects_P2 L ri) H).
Qed.

(* ========================================================================= *)
(*                   PART IX: STATUS ≠ ROLE (ERR Paper §2.4.1)             *)
(* ========================================================================= *)

(**
  STATUS AS DERIVED CONCEPT (expanded)
  ======================================

  CRITICAL DISTINCTION (from ERR paper v3):
    - Role (L4) = WHY an element exists in the system
      Example: "point in domain [a,b]" — reason for being there
    - Status = WHAT an element BECAME after rules were applied
      Example: "maximum" — result of applying comparison rule

  min/max are STATUSES, not roles. "Maximum" is what a point becomes
  after the rule "compare f-values" has been applied to all elements.

  Status is not a fourth primitive — it's Rule + Element → Status.
*)

(** Mathematical statuses — results of applying rules in analysis *)
Inductive MathStatus : Type :=
  | MS_Maximum     (* Element achieves supremum *)
  | MS_Minimum     (* Element achieves infimum *)
  | MS_Interior    (* Element is not extremal *)
  | MS_Convergent  (* Process converges *)
  | MS_Divergent   (* Process diverges *)
  | MS_Satisfies   (* Element satisfies criterion *)
  | MS_Violates.   (* Element violates criterion *)

(** Epistemic statuses — for Regulus/reasoning verification *)
Inductive EpistemicStatus : Type :=
  | EP_Known       (* Value is established *)
  | EP_Unknown     (* Value not yet determined *)
  | EP_Constrained (* Value restricted by rules *)
  | EP_Free        (* Value unconstrained *)
  | EP_Dependent.  (* Value depends on other elements *)

(** MathStatus is decidably equal *)
Lemma math_status_eq_dec :
  forall (s1 s2 : MathStatus), {s1 = s2} + {s1 <> s2}.
Proof.
  intros s1 s2; destruct s1, s2;
    try (left; reflexivity);
    right; discriminate.
Qed.

(** EpistemicStatus is decidably equal *)
Lemma ep_status_eq_dec :
  forall (s1 s2 : EpistemicStatus), {s1 = s2} + {s1 <> s2}.
Proof.
  intros s1 s2; destruct s1, s2;
    try (left; reflexivity);
    right; discriminate.
Qed.

(** Status assignment: records which element acquired which status *)
Record StatusAssignment (D StatusSpace : Type) := mkStatusAssignment {
  sa_element : D;
  sa_status : StatusSpace;
}.

(** Status is deterministic: same rule application → same status *)
Lemma status_assignment_deterministic :
  forall (D S : Type) (assign : D -> S) (e : D),
    assign e = assign e.
Proof.
  reflexivity.
Qed.

(* ========================================================================= *)
(*                   PART X: DEPENDENCIES (ERR Paper §2.4.2)               *)
(* ========================================================================= *)

(**
  DEPENDENCIES: THE ORDER OF CONSTRUCTION
  =========================================

  A dependency is a deterministic dependence of construction: the item
  at [dep_from] is determined through the item at [dep_to] (author's word
  of 21.12.2026). The direction names the scale of the dependence:
    - Vertical: between levels (L1 → L2 → L3)
    - Horizontal: within the same level
    - External: to the containing system

  Mutual influence in time is no circle of this kind. The state at a
  later step is determined through the state at an earlier step, and the
  two states are different items.

  Well-formedness condition 4: there is an order of determination, and
  every item is determined after what it depends on. A circle in this
  order is the place where a paradox is written down: a status that
  would have to be determined through itself.
*)

Inductive DepDirection : Type :=
  | Dep_Vertical    (* Between levels *)
  | Dep_Horizontal  (* Within same level *)
  | Dep_External.   (* To containing system *)

(** A dependency: element at index [dep_from] depends on element at [dep_to] *)
Record Dependency := mkDep {
  dep_from : nat;
  dep_to : nat;
  dep_direction : DepDirection;
}.

(** The weak check: no item depends directly on itself within a level.
    Until 21.12.2026 this was the body of [deps_acyclic]. A return in two
    or more steps passes it. *)
Definition no_direct_loop (deps : list Dependency) : Prop :=
  ~ exists idx, In (mkDep idx idx Dep_Horizontal) deps.

(** A numbering respects the dependencies: every item is determined after
    what it depends on. *)
Definition ranked_by (rank : nat -> nat) (deps : list Dependency) : Prop :=
  forall d, In d deps -> (rank (dep_to d) < rank (dep_from d))%nat.

(** Condition 4: there is an order of determination. This is the
    well-foundedness of the dependencies, written as a measure that
    strictly decreases along every one of them. *)
Definition deps_acyclic (deps : list Dependency) : Prop :=
  exists rank : nat -> nat, ranked_by rank deps.

(** A proposed numbering is checked by computation. *)
Definition check_rank (rank : nat -> nat) (deps : list Dependency) : bool :=
  forallb (fun d => Nat.ltb (rank (dep_to d)) (rank (dep_from d))) deps.

Lemma check_rank_spec : forall rank deps,
  check_rank rank deps = true <-> ranked_by rank deps.
Proof.
  intros rank deps. unfold check_rank, ranked_by. rewrite forallb_forall.
  split; intros H d Hd; apply Nat.ltb_lt; exact (H d Hd).
Qed.

Lemma check_rank_sound : forall rank deps,
  check_rank rank deps = true -> deps_acyclic deps.
Proof.
  intros rank deps H. exists rank. exact (proj1 (check_rank_spec rank deps) H).
Qed.

(** One or more steps along the dependencies, in any direction. *)
Inductive dep_path (deps : list Dependency) : nat -> nat -> Prop :=
  | dp_one : forall d, In d deps -> dep_path deps (dep_from d) (dep_to d)
  | dp_more : forall d c, In d deps -> dep_path deps (dep_to d) c ->
      dep_path deps (dep_from d) c.

(** No item is reached from itself in one or more steps. *)
Definition deps_no_return (deps : list Dependency) : Prop :=
  forall a, ~ dep_path deps a a.

Lemma path_lowers_rank : forall rank deps, ranked_by rank deps ->
  forall a b, dep_path deps a b -> (rank b < rank a)%nat.
Proof.
  intros rank deps H a b P. induction P as [d Hd | d c Hd P IH].
  - exact (H d Hd).
  - specialize (H d Hd). lia.
Qed.

(** With an order of determination nothing returns to itself, whatever the
    number of steps. *)
Theorem acyclic_no_return : forall deps, deps_acyclic deps -> deps_no_return deps.
Proof.
  intros deps [rank H] a P. pose proof (path_lowers_rank rank deps H a a P). lia.
Qed.

Lemma no_return_no_loop : forall deps, deps_no_return deps ->
  forall idx dir, ~ In (mkDep idx idx dir) deps.
Proof.
  intros deps H idx dir Hin. apply (H idx).
  exact (dp_one deps (mkDep idx idx dir) Hin).
Qed.

(** The order of determination gives the former weak check. *)
Lemma acyclic_no_direct_loop : forall deps, deps_acyclic deps -> no_direct_loop deps.
Proof.
  intros deps H [idx Hin].
  exact (no_return_no_loop deps (acyclic_no_return deps H) idx Dep_Horizontal Hin).
Qed.

(** Zero or more horizontal steps within the fuel: with any fuel left,
    every item reaches itself. A proposition; extraction erases it. *)
Fixpoint reachable_in (deps : list Dependency) (from to : nat) (fuel : nat) : Prop :=
  match fuel with
  | O => False
  | S f =>
    from = to \/
    exists mid, In (mkDep from mid Dep_Horizontal) deps /\ reachable_in deps mid to f
  end.

(** Vertical dependencies are acyclic by level_lt_irrefl (P1) *)
Lemma vertical_deps_acyclic :
  forall (deps : list Dependency),
    (forall d, In d deps -> dep_direction d = Dep_Vertical ->
      (dep_from d < dep_to d)%nat) ->
    ~ exists idx, In (mkDep idx idx Dep_Vertical) deps.
Proof.
  intros deps Hlt [idx Hin].
  specialize (Hlt _ Hin eq_refl). simpl in Hlt. lia.
Qed.

(* ========================================================================= *)
(*        PART XI: 4-CONDITION WELL-FORMEDNESS (ERR Paper §7)               *)
(* ========================================================================= *)

(**
  WELL-FORMEDNESS CRITERION (§7 of ERR paper v3)
  =================================================

  A construction is well-formed if and only if:
    1. Every component occupies exactly one E/R/R category
    2. No component references itself in a different category
    3. The filling respects the order of levels: whatever fills a role is
       itself a system, and its level is below the level of the containing
       system by one step or more
    4. There is an order of determination: every item is determined after
       what it depends on, so no Status depends circularly on itself

  These are DERIVED from the conditions of determinate existence,
  not imposed externally.

  How the record holds them (revised 21.12.2026).
    Condition 1 is a field. Condition 2 follows from it and is a theorem
    (wf4_implies_category_separation).
    Condition 3 is a field over the fillings of the construction. Until
    21.12.2026 the field had the type True. The former wording, "no
    object occupies roles belonging to different hierarchical levels",
    is replaced by what the field checks: the order of levels in every
    filling. Example (author's word of 21.12.2026): the system "game"
    takes from the pool "referee" of the system "tournament". The place
    in the pool and the place in the game are two fillings, and each of
    them respects the order of levels (RefereePool in
    foundation/ERRRuleConsistency.v).
    Condition 4 is a field with the order of determination. Until
    21.12.2026 it excluded only a direct loop.

  The four conditions concern components, fillings and dependencies.
  This record has no data about the admissible performances of the
  functions, so it cannot say whether the rules can be obeyed together.
  That fifth condition (WF5) is stated in foundation/ERRRuleConsistency.v,
  where ERR_WellFormed_5 keeps this record as its first field.
*)

Record ERR_WellFormed_Full := mkWF4 {
  wf4_components : list CategorizedComponent;
  wf4_deps : list Dependency;
  wf4_fillings : list RoleFilling;
  (* Condition 1: E/R/R category exclusivity *)
  wf4_cond1 : categories_exclusive wf4_components;
  (* Condition 3: every filling respects the order of levels *)
  wf4_cond3 : fillings_respect_levels wf4_fillings;
  (* Condition 4: there is an order of determination *)
  wf4_cond4 : deps_acyclic wf4_deps;
}.

(** Condition 2, from condition 1: no element is its own rule *)
Theorem wf4_implies_category_separation :
  forall (wf : ERR_WellFormed_Full) c,
    In c (wf4_components wf) ->
    cc_category c = Cat_Element ->
    ~ exists c', In c' (wf4_components wf) /\
                 cc_id c' = cc_id c /\ cc_category c' = Cat_Rule.
Proof.
  intros wf c. exact (err_element_not_rule (wf4_components wf) c (wf4_cond1 wf)).
Qed.

(** Condition 3: the containing system stands above the filler *)
Theorem wf4_filling_below_parent :
  forall (wf : ERR_WellFormed_Full) f,
    In f (wf4_fillings wf) ->
    projT1 f << ri_parent_level (projT1 f) (projT2 f).
Proof.
  intros wf f Hin. exact (wf4_cond3 wf f Hin).
Qed.

(** Condition 3: no system fills a role in a system of its own level *)
Theorem wf4_no_filling_in_own_level :
  forall (wf : ERR_WellFormed_Full) f,
    In f (wf4_fillings wf) ->
    ri_parent_level (projT1 f) (projT2 f) <> projT1 f.
Proof.
  intros wf f Hin. exact (filling_parent_differs f (wf4_cond3 wf f Hin)).
Qed.

(** Well-formedness condition 4 implies no self-dependency *)
Theorem wf4_no_self_dep :
  forall (wf : ERR_WellFormed_Full) idx,
    ~ In (mkDep idx idx Dep_Horizontal) (wf4_deps wf).
Proof.
  intros wf idx.
  exact (no_return_no_loop (wf4_deps wf)
           (acyclic_no_return (wf4_deps wf) (wf4_cond4 wf)) idx Dep_Horizontal).
Qed.

(** Condition 4: nothing is determined through itself, in any number of steps *)
Theorem wf4_no_return :
  forall (wf : ERR_WellFormed_Full) a, ~ dep_path (wf4_deps wf) a a.
Proof.
  intros wf. exact (acyclic_no_return (wf4_deps wf) (wf4_cond4 wf)).
Qed.

(* ========================================================================= *)
(*          PART XII: CIRCULAR DEPENDENCY = PARADOX (Key Theorem)           *)
(* ========================================================================= *)

(**
  THE UNIFIED PARADOX DIAGNOSIS
  ===============================

  Every classical paradox follows the same pattern:
  an element's STATUS depends on ITSELF via a contradictory map.

  Russell: R ∈ R ↔ R ∉ R  →  status(R) = ¬ status(R)
  Liar: "this is false"   →  truth(L) = ¬ truth(L)
  Grelling: "heterological" →  het(H) = ¬ het(H)

  In each case: status = f(status) where f has no fixpoint.
  For booleans with f = negb, this is immediately absurd.

  This is WHY paradoxes are paradoxes: they demand a fixpoint
  of a fixpoint-free map.
*)

(** A circular status assignment: status = negation of status *)
Definition circular_status (s : bool) : Prop := s = negb s.

(** THE KEY THEOREM: circular status dependency is absurd *)
Theorem circular_dep_is_paradox :
  forall s : bool, ~ circular_status s.
Proof.
  intros s Hcirc. unfold circular_status in Hcirc.
  destruct s; discriminate.
Qed.

(** Russell's paradox as circular status dependency:
    R ∈ R ↔ R ∉ R means membership status = ¬ membership status *)
Theorem russell_is_circular_status :
  ~ exists (mem : bool), mem = negb mem.
Proof.
  intros [mem Hmem].
  exact (circular_dep_is_paradox mem Hmem).
Qed.

(** Liar's paradox: truth value = ¬ truth value *)
Theorem liar_is_circular_status :
  ~ exists (truth : bool), truth = negb truth.
Proof.
  intros [t Ht].
  exact (circular_dep_is_paradox t Ht).
Qed.

(** General theorem: ANY fixpoint-free map on bool creates paradox *)
Theorem no_fixpoint_no_status :
  forall (f : bool -> bool),
    (forall b, f b <> b) ->
    ~ exists s, s = f s.
Proof.
  intros f Hnofp [s Hs].
  exact (Hnofp s (eq_sym Hs)).
Qed.

(** negb is fixpoint-free *)
Lemma negb_no_fixpoint : forall b, negb b <> b.
Proof.
  intros []; discriminate.
Qed.

(** What a well-formed construction gives against the circle of status.
    Until 21.12.2026 a corollary well_formed_no_paradox stood here with
    the conclusion True. Its place is taken by statements with content,
    proved in foundation/ERRRuleConsistency.v:
      - wf4_statuses_determined: over the dependencies of a well-formed
        construction every status is determined, and in exactly one way;
      - liar_no_status, pair_no_status: a circle through negation has no
        status, and truth_teller_two_statuses: a circle through identity
        has two;
      - well_formed_no_contradiction: the list of rules of a well-formed
        construction entails no statement together with its negation. *)

(* ========================================================================= *)
(*                   SUMMARY                                                *)
(* ========================================================================= *)

(**
  PROVEN:

  Part I   — Role grounding:
    check_role_positions_spec, unique_role_bearers_iff,
    grounded_unique_bearer, L4_grounded_implies_no_orphans

  Part II  — E/R/R category separation:
    err_cat_eq_dec, err_element_not_rule, err_rule_not_element

  Part III — Role-level preservation:
    role_instance_respects_P2

  Part IV  — L5 role determinacy:
    resolve_role_deterministic, resolve_role_le_all_candidates

  Part V   — Status as derived concept:
    status_deterministic, status_context_independent

  Part VI  — Well-formedness (2-condition):
    wf_L5_from_structure, wf_has_L5

  Part VII — Concrete examples:
    zero_fulfills_zero_role, succ_fulfills_successor_role,
    nat_role_coverage, nat_roles_disjoint

  Part VIII — Cross-level:
    role_instances_per_level, err_category_exhaustive, err_categories_distinct,
    filling_parent_differs, filling_three_levels

  Part IX  — Status ≠ Role (ERR paper §2.4.1):
    math_status_eq_dec, ep_status_eq_dec, status_assignment_deterministic

  Part X   — Dependencies (ERR paper §2.4.2):
    check_rank_spec, check_rank_sound, path_lowers_rank, acyclic_no_return,
    no_return_no_loop, acyclic_no_direct_loop, vertical_deps_acyclic

  Part XI  — 4-condition well-formedness (ERR paper §7):
    wf4_implies_category_separation, wf4_filling_below_parent,
    wf4_no_filling_in_own_level, wf4_no_self_dep, wf4_no_return

  Part XII — Circular dependency = paradox (KEY):
    circular_dep_is_paradox, russell_is_circular_status,
    liar_is_circular_status, no_fixpoint_no_status,
    negb_no_fixpoint

  KEY INSIGHTS (v3):
  1. Roles (L4) = WHY. Status = WHAT BECAME. min/max are statuses, not roles.
  2. Dependencies have an order of determination — condition 4 of well-formedness
  3. ALL paradoxes are circular status dependencies: s = f(s) where f has no fixpoint
  4. Russell, Liar, Grelling are structurally identical — same bool negation pattern
  5. Well-formedness = 4 conditions: category exclusivity + no self-reference
     (a consequence of the first) + every filling respects the order of levels +
     an order of determination

  AXIOMS: none (0 axioms; Classical_Pred_Type is imported unused)
*)

Print Assumptions circular_dep_is_paradox.
Print Assumptions no_fixpoint_no_status.
Print Assumptions wf4_no_self_dep.
Print Assumptions vertical_deps_acyclic.
Print Assumptions wf4_no_return.
Print Assumptions wf4_no_filling_in_own_level.
Print Assumptions filling_three_levels.
Print Assumptions check_rank_spec.
