(** * ERRLawsCorrespondence.v — E/R/R ↔ Laws of Logic correspondence
    Elements: E↔L1, R↔L4, R↔L5, L4+L5 complementarity
    Roles:    each E/R/R component grounded in specific law
    Rules:    from Law of Order paper §4.2.1, §8.5 / ERR Framework §2
    STATUS:   20 Qed, 0 Admitted, 0 axioms (see the closing note)
    Author:   Horsocrates | Date: April 2026

    FROM THE PAPER (§4.2.1, Derivation of Three Components):
    "Elements (what exists) ← L1 (Identity)
     Roles (why significant) ← L4 (Sufficient Reason)
     Rules (how structured) ← L5 (Order)"

    FROM §8.5 (L4 and L5 as Complementary Principles):
    "L4 eliminates arbitrariness of GROUNDS (why this, not that?)
     L5 eliminates arbitrariness of STRUCTURE (in what order?)
     Together: full determinacy."

    WHAT IS PROVED HERE (audit of the foundation layer, 06.12.2026):
    - the pairing category <-> law is a one-to-one matching of two
      three-element lists of names (err_law_bijection);
    - full determinacy is defined below as a boolean; in Prop it reads:
      a Role is present, a Rule is present, the system is well-formed
      (fully_determinate_iff). Hence a system of the model with no Role, or
      with no Rule, is never fully determinate (no_role_not_determinate,
      no_rule_not_determinate) -- for every system, beyond the three examples.
    The grounding of the triad in the laws (Elements <- L1, Roles <- L4,
    Rules <- L5) is the argument of the paper; this file states its
    consequence for the model and leaves the argument to the text.
*)

From Stdlib Require Import QArith Lia ZArith List PeanoNat Bool.
From Stdlib Require Import Lqa.
Import ListNotations.

From ToS Require Import foundation.ERRWellFormedness.

Open Scope Q_scope.

(* ================================================================ *)
(*  E/R/R ↔ LAWS CORRESPONDENCE                                     *)
(* ================================================================ *)

(** The three laws grounding E/R/R *)
Inductive ERRLaw :=
  | Law_L1_Identity       (* grounds Elements: what IS *)
  | Law_L4_SufficientReason  (* grounds Roles: WHY significant *)
  | Law_L5_Order.            (* grounds Rules: HOW structured *)

(** Formal mapping: category → grounding law *)
Definition category_law (c : ERRCategory) : ERRLaw :=
  match c with
  | Cat_Element => Law_L1_Identity
  | Cat_Role => Law_L4_SufficientReason
  | Cat_Rule => Law_L5_Order
  end.

(** Inverse: law → category *)
Definition law_category (l : ERRLaw) : ERRCategory :=
  match l with
  | Law_L1_Identity => Cat_Element
  | Law_L4_SufficientReason => Cat_Role
  | Law_L5_Order => Cat_Rule
  end.

(* ================================================================ *)
(*  CORRESPONDENCE IS BIJECTIVE                                      *)
(* ================================================================ *)

Lemma category_law_roundtrip : forall c : ERRCategory,
  law_category (category_law c) = c.
Proof. intro c. destruct c; reflexivity. Qed.

Lemma law_category_roundtrip : forall l : ERRLaw,
  category_law (law_category l) = l.
Proof. intro l. destruct l; reflexivity. Qed.

(** The pairing written above is one-to-one *)
Theorem err_law_bijection :
  (forall c, law_category (category_law c) = c) /\
  (forall l, category_law (law_category l) = l).
Proof.
  split; [exact category_law_roundtrip | exact law_category_roundtrip].
Qed.

(* ================================================================ *)
(*  WHAT EACH LAW PROVIDES                                           *)
(* ================================================================ *)

(** The formula: x = x in any type. The reading: L1 → Elements are determinate *)
Definition L1_provides_identity : Prop :=
  forall (A : Type) (x : A), x = x.

Lemma L1_reflexivity : L1_provides_identity.
Proof. intros A x. reflexivity. Qed.

(** What L4 and L5 provide is stated below, after [is_fully_determinate]:
    [L4_provides_justification] and [L5_provides_structure] speak about
    every system of the model. *)

(* ================================================================ *)
(*  L4 + L5 COMPLEMENTARITY (§8.5)                                  *)
(* ================================================================ *)

(** L4 alone: we know WHY but not HOW → indeterminate structure *)
(** L5 alone: we know HOW but not WHY → unmotivated order *)
(** L4 + L5: both → FULL DETERMINACY *)

(** A system is fully determinate when it has at least one Role (the L4
    side), at least one Rule (the L5 side), and is well-formed *)
Definition is_fully_determinate (S : ERRSystem) : bool :=
  let has_roles := existsb
    (fun i => err_cat_eqb (errs_category S i) Cat_Role)
    (seq 0 (errs_n_components S)) in
  let has_rules := existsb
    (fun i => err_cat_eqb (errs_category S i) Cat_Rule)
    (seq 0 (errs_n_components S)) in
  has_roles && has_rules && is_well_formed S.

(** [existsb] over [seq 0 n] finds a witness below [n], and conversely *)
Lemma existsb_seq_witness : forall (p : nat -> bool) (n : nat),
  existsb p (seq 0 n) = true <-> exists i, (i < n)%nat /\ p i = true.
Proof.
  intros p n. rewrite existsb_exists. split.
  - intros [i [Hin Hp]]. apply in_seq in Hin. exists i. split; [lia | exact Hp].
  - intros [i [Hi Hp]]. exists i. split; [apply in_seq; lia | exact Hp].
Qed.

Lemma err_cat_eqb_eq : forall c1 c2 : ERRCategory,
  err_cat_eqb c1 c2 = true <-> c1 = c2.
Proof. intros [] []; simpl; split; intro H; try reflexivity; discriminate. Qed.

(** GENERAL FORM. Full determinacy = a Role is present (the L4 side),
    a Rule is present (the L5 side), and the system is well-formed. *)
Theorem fully_determinate_iff : forall S : ERRSystem,
  is_fully_determinate S = true <->
  (exists i, (i < errs_n_components S)%nat /\ errs_category S i = Cat_Role) /\
  (exists j, (j < errs_n_components S)%nat /\ errs_category S j = Cat_Rule) /\
  is_well_formed S = true.
Proof.
  intro S. unfold is_fully_determinate. cbv zeta.
  rewrite !andb_true_iff, !existsb_seq_witness.
  split.
  - intros [[[i [Hi Hc]] [j [Hj Hd]]] Hw]. split; [| split].
    + exists i. split; [exact Hi | apply err_cat_eqb_eq; exact Hc].
    + exists j. split; [exact Hj | apply err_cat_eqb_eq; exact Hd].
    + exact Hw.
  - intros [[i [Hi Hc]] [[j [Hj Hd]] Hw]]. split; [split |].
    + exists i. split; [exact Hi | apply err_cat_eqb_eq; exact Hc].
    + exists j. split; [exact Hj | apply err_cat_eqb_eq; exact Hd].
    + exact Hw.
Qed.

(** The reading: L4 provides sufficient reason → Roles are justified.
    "An element without purpose is indistinguishable from non-existence."
    The formula: a conjunct of the definition — such a system has a Role. *)
Definition L4_provides_justification : Prop :=
  forall S : ERRSystem, is_fully_determinate S = true ->
    exists i, (i < errs_n_components S)%nat /\ errs_category S i = Cat_Role.

Lemma L4_justification : L4_provides_justification.
Proof. intros S H. apply fully_determinate_iff in H. exact (proj1 H). Qed.

(** The reading: L5 provides order → Rules are deterministic.
    "Rules establish the structure that makes the system a system."
    The formula: conjuncts of the definition — such a system has a Rule and is
    well-formed. *)
Definition L5_provides_structure : Prop :=
  forall S : ERRSystem, is_fully_determinate S = true ->
    (exists j, (j < errs_n_components S)%nat /\ errs_category S j = Cat_Rule) /\
    is_well_formed S = true.

Lemma L5_structure : L5_provides_structure.
Proof. intros S H. apply fully_determinate_iff in H. exact (proj2 H). Qed.

(** Without a Role no system of the model is fully determinate;
    without a Rule likewise. The three examples below are instances. *)
Theorem no_role_not_determinate : forall S : ERRSystem,
  (forall i, (i < errs_n_components S)%nat -> errs_category S i <> Cat_Role) ->
  is_fully_determinate S = false.
Proof.
  intros S Hno. destruct (is_fully_determinate S) eqn:E; [| reflexivity].
  apply fully_determinate_iff in E. destruct E as [[i [Hi Hc]] _].
  exfalso. exact (Hno i Hi Hc).
Qed.

Theorem no_rule_not_determinate : forall S : ERRSystem,
  (forall j, (j < errs_n_components S)%nat -> errs_category S j <> Cat_Rule) ->
  is_fully_determinate S = false.
Proof.
  intros S Hno. destruct (is_fully_determinate S) eqn:E; [| reflexivity].
  apply fully_determinate_iff in E. destruct E as [_ [[j [Hj Hd]] _]].
  exfalso. exact (Hno j Hj Hd).
Qed.

Lemma nat_fully_determinate : is_fully_determinate nat_system = true.
Proof. vm_compute. reflexivity. Qed.

(** System with roles but no rules: INDETERMINATE *)
Definition roles_no_rules : ERRSystem := mkERRSys 2
  (fun i => match i with 0%nat => Cat_Element | _ => Cat_Role end)
  (fun _ _ => false).

Lemma roles_no_rules_indeterminate :
  is_fully_determinate roles_no_rules = false.
Proof. vm_compute. reflexivity. Qed.

(** System with rules but no roles: POINTLESS *)
Definition rules_no_roles : ERRSystem := mkERRSys 2
  (fun i => match i with 0%nat => Cat_Element | _ => Cat_Rule end)
  (fun _ _ => false).

Lemma rules_no_roles_pointless :
  is_fully_determinate rules_no_roles = false.
Proof. vm_compute. reflexivity. Qed.

(** L4+L5 complementarity theorem:
    Need BOTH roles (L4) AND rules (L5) for full determinacy *)
Theorem L4_L5_complementarity :
  (* With both: determinate *)
  is_fully_determinate nat_system = true /\
  (* Without rules (L5): indeterminate *)
  is_fully_determinate roles_no_rules = false /\
  (* Without roles (L4): pointless *)
  is_fully_determinate rules_no_roles = false.
Proof.
  split; [exact nat_fully_determinate |
  split; [exact roles_no_rules_indeterminate |
  exact rules_no_roles_pointless]].
Qed.

(* ================================================================ *)
(*  SYNTHESIS                                                        *)
(* ================================================================ *)

Theorem err_laws_correspondence_synthesis :
  (* Bijection: E↔L1, R↔L4, R↔L5 *)
  (forall c, law_category (category_law c) = c) /\
  (forall l, category_law (law_category l) = l) /\
  (* L1 provides identity *)
  L1_provides_identity /\
  (* L4+L5 complementarity: need both for determinacy *)
  is_fully_determinate nat_system = true /\
  is_fully_determinate roles_no_rules = false /\
  is_fully_determinate rules_no_roles = false.
Proof.
  split; [exact category_law_roundtrip |
  split; [exact law_category_roundtrip |
  split; [exact L1_reflexivity |
  split; [exact nat_fully_determinate |
  split; [exact roles_no_rules_indeterminate |
  exact rules_no_roles_pointless]]]]].
Qed.

(**
  BOOK REFERENCE:
  This file formalizes §2 of ERR_Framework_Draft.md, §4.2.1 and §8.5 of Law_of_Order.

  Key theorems:
  - err_law_bijection: the hand-written pairing E↔L1, R↔L4, R↔L5 is one-to-one
  - fully_determinate_iff: full determinacy = Role present, Rule present,
    well-formed -- for every system of the model
  - no_role_not_determinate, no_rule_not_determinate: the general form of
    the two negative examples
  - L4_L5_complementarity: need BOTH roles AND rules for full determinacy
    "Reason without structure is chaos justified.
     Structure without reason is order unmotivated.
     Only together: genuine determinacy." (§8.5.4)

  Three concrete systems tested:
  - nat_system (has E+R+R): FULLY DETERMINATE ✓
  - roles_no_rules (has E+R but no R): INDETERMINATE ✗
  - rules_no_roles (has E+R but no R): POINTLESS ✗
*)

(* ================================================================ *)
(*  DECEMBER 2026: WHAT THE PAIRING AND THE DEFINITION DO NOT FIX   *)
(* ================================================================ *)

(** One-to-one does not single out the pairing: another pairing of the
    same two lists of names is one-to-one as well. *)
Definition other_pairing (c : ERRCategory) : ERRLaw :=
  match c with
  | Cat_Element => Law_L4_SufficientReason
  | Cat_Role => Law_L1_Identity
  | Cat_Rule => Law_L5_Order
  end.

Definition other_pairing_back (l : ERRLaw) : ERRCategory :=
  match l with
  | Law_L1_Identity => Cat_Role
  | Law_L4_SufficientReason => Cat_Element
  | Law_L5_Order => Cat_Rule
  end.

Theorem another_pairing_is_also_one_to_one :
  (forall c, other_pairing_back (other_pairing c) = c) /\
  (forall l, other_pairing (other_pairing_back l) = l) /\
  other_pairing Cat_Element <> category_law Cat_Element.
Proof.
  split; [ intro c; destruct c; reflexivity | ].
  split; [ intro l; destruct l; reflexivity | ].
  discriminate.
Qed.

(** A component of a given category is present. *)
Definition has_cat (S : ERRSystem) (c : ERRCategory) : Prop :=
  exists i, (i < errs_n_components S)%nat /\ errs_category S i = c.

(** The definition of full determinacy does not ask for an Element: a
    system of one Role and one Rule is fully determinate. *)
Definition role_and_rule_only : ERRSystem := mkERRSys 2
  (fun i => match i with 0%nat => Cat_Role | _ => Cat_Rule end)
  (fun _ _ => false).

Theorem full_determinacy_does_not_ask_for_an_element :
  is_fully_determinate role_and_rule_only = true /\
  ~ has_cat role_and_rule_only Cat_Element.
Proof.
  split; [ vm_compute; reflexivity | ].
  intros [i [Hi Hc]]. destruct i as [| [| i]]; simpl in Hi, Hc; try discriminate; lia.
Qed.

(** Nor does it read what refers to what: nat_system is fully
    determinate, and no component of it refers to any other. *)
Theorem nat_system_is_fully_determinate_with_no_reference_at_all :
  is_fully_determinate nat_system = true /\
  (forall i j, errs_references nat_system i j = false).
Proof. split; [ exact nat_fully_determinate | intros i j; reflexivity ]. Qed.

(** The three conditions of fully_determinate_iff are independent: each
    of them fails alone while the other two hold. *)
Definition self_ref_pair : ERRSystem := mkERRSys 2
  (fun i => match i with 0%nat => Cat_Role | _ => Cat_Rule end)
  (fun i j => (i =? 0)%nat && (j =? 0)%nat).

Theorem each_of_the_three_conditions_can_fail_alone :
  (~ has_cat rules_no_roles Cat_Role /\ has_cat rules_no_roles Cat_Rule /\
   is_well_formed rules_no_roles = true) /\
  (has_cat roles_no_rules Cat_Role /\ ~ has_cat roles_no_rules Cat_Rule /\
   is_well_formed roles_no_rules = true) /\
  (has_cat self_ref_pair Cat_Role /\ has_cat self_ref_pair Cat_Rule /\
   is_well_formed self_ref_pair = false).
Proof.
  split; [ | split ].
  - split; [ | split ].
    + intros [i [Hi Hc]]. destruct i as [| [| i]]; simpl in Hi, Hc; try discriminate; lia.
    + exists 1%nat. split; [ simpl; lia | reflexivity ].
    + vm_compute; reflexivity.
  - split; [ | split ].
    + exists 1%nat. split; [ simpl; lia | reflexivity ].
    + intros [j [Hj Hc]]. destruct j as [| [| j]]; simpl in Hj, Hc; try discriminate; lia.
    + vm_compute; reflexivity.
  - split; [ | split ].
    + exists 0%nat. split; [ simpl; lia | reflexivity ].
    + exists 1%nat. split; [ simpl; lia | reflexivity ].
    + vm_compute; reflexivity.
Qed.

(* ================================================================ *)
(*  CLOSING NOTE: WHAT THE FORMULAS OF THIS FILE HOLD               *)
(* ================================================================ *)

(** (Audit of foundation, second reading, step 52, December 2026.)
    1. The pairing.  category_law and law_category are two tables
       written by hand; err_law_bijection says that they undo each
       other.  One-to-one does not single the pairing out: another
       pairing of the same names is one-to-one as well
       (another_pairing_is_also_one_to_one).  Which law grounds which
       category is the argument of the paper.
    2. L1.  L1_provides_identity is x = x for a term of any type; it
       names no element and no system of the model.  That Elements are
       determinate by L1 is the reading.
    3. Full determinacy.  is_fully_determinate is defined in this file
       as: a Role is present, a Rule is present, the system is
       well-formed.  fully_determinate_iff carries this definition from
       bool to Prop; L4_provides_justification and L5_provides_structure
       return its conjuncts; no_role_not_determinate and
       no_rule_not_determinate are their contrapositives.  The laws L4
       and L5 are the names of the two sides.
    4. What the definition does not read.  It does not ask for an
       Element (full_determinacy_does_not_ask_for_an_element), and it
       does not ask every element to have a reason and a place:
       nat_system is fully determinate with no reference between its
       components (nat_system_is_fully_determinate_with_no_reference_at_all).
       The three conditions are independent
       (each_of_the_three_conditions_can_fail_alone).
    5. In no formula of this file: the grounding of the triad in the
       laws (Elements <- L1, Roles <- L4, Rules <- L5), the removal of
       arbitrariness of grounds and of structure.  They are the
       argument of the paper, as the header says.
    PRICE: all 20 statements are closed under the global context. *)
