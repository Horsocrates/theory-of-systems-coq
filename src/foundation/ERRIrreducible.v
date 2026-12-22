(** * ERRIrreducible.v — остаток: the E/R/R triad in three comparisons — each aspect varies while
      the data that can be held fixed stay fixed (the formal shadow of the paper's "three aspects,
      none omittable").

    The E/R/R paper claims the three aspects are inseparable ("one cannot have a distinction without
    all three").  The formal shadow of "none omittable" given here is VARIATION: Rules vary with
    Elements and Roles fixed; Roles vary with Elements and Rules fixed; Elements vary with Rules
    fixed.  A relation is typed over its domain, so Roles cannot be held fixed across two domains.

      ★ rules_independent    : Elements & Roles fixed, Rules differ (reuses Кирпич 1's BoolEq systems);
      ★ roles_independent    : Elements & Rules fixed, Roles differ (eq vs the full relation);
      ★ elements_independent : Rules fixed, Elements differ (unit vs bool — a different TYPE).

    Together: Rules are not fixed by (Elements, Roles), Roles by (Elements, Rules), Elements by Rules.

    ============================== E/R/R разбор ==============================
    Rules (the generative rule first):
      (1) Rules vary with Elements & Roles fixed; (2) Roles vary with Elements & Rules fixed;
      (3) Elements vary with Rules fixed; (4) hence no aspect is fixed by the data held fixed above.
    Roles (L4): three witness-pairs of systems, each varying one aspect.
    Elements (L1+P4): the domains bool / unit; the relations eq / the full relation; the
      constitutions Trivial / Equivalence.
    P4 diagnostic (could it be otherwise?):
      "none omittable" is formalized as variation: Rules and Roles each vary under the other two fixed;
      Elements vary under Rules fixed, shown by a CHANGE OF TYPE (unit /= bool), equality on each side.
    Honesty wall:
      "irreducible" here = these three variations, NOT the philosophical "a distinction logically
      requires all three".  The witnesses are concrete (so the types align); the third comparison
      fixes the constitution only, since get_Roles depends on get_Elements.
      0 axioms.

    STATUS: 4 Qed, 0 Admitted, 0 axioms
    Author: Horsocrates | Date: June 2026
*)

From ToS Require Import TheoryOfSystems_Core_ERR.
From ToS Require Import foundation.ERRRankAsymmetry.  (* BoolEqTrivial, BoolEqEquiv, same_elements, same_roles, different_rules *)

Arguments fs_constitution {L}.
Arguments fs_domain {L}.
Arguments fs_relations {L}.
Arguments fs_functional {L}.
Arguments fs_element_level {L}.
Arguments fs_level_valid {L}.

(* Two more witnesses (BoolEqTrivial = (bool, eq, Trivial) is reused from Кирпич 1). *)

(** Same Elements (bool) and same Rules (Trivial) as BoolEqTrivial, but Roles = the full relation. *)
Definition S_full : FunctionalSystem L2.
Proof.
  refine {| fs_constitution := TrivialConstitution; fs_domain := bool;
            fs_relations := (fun _ _ => True); fs_functional := I;
            fs_element_level := fun _ => L1; fs_level_valid := fun _ => _ |}.
  exact L1_lt_L2.
Defined.

(** Same Rules (Trivial) as BoolEqTrivial, but Elements = unit (a different TYPE). *)
Definition S_unit : FunctionalSystem L2.
Proof.
  refine {| fs_constitution := TrivialConstitution; fs_domain := unit;
            fs_relations := (@eq unit); fs_functional := I;
            fs_element_level := fun _ => L1; fs_level_valid := fun _ => _ |}.
  exact L1_lt_L2.
Defined.

(* ===================================================================== *)
(*  THE THREE INDEPENDENCES                                                *)
(* ===================================================================== *)

(** ★ RULES vary independently: Elements & Roles fixed, Rules differ (Кирпич 1). *)
Lemma rules_independent :
  get_Elements BoolEqTrivial = get_Elements BoolEqEquiv
  /\ get_Roles BoolEqTrivial = get_Roles BoolEqEquiv
  /\ fs_constitution BoolEqTrivial <> fs_constitution BoolEqEquiv.
Proof. split; [ exact same_elements | split; [ exact same_roles | exact different_rules ] ]. Qed.

(** ★ ROLES vary independently: Elements (bool) & Rules (Trivial) fixed, Roles differ (eq vs the full
    relation — they disagree at (false,true)). *)
Lemma roles_independent :
  get_Elements BoolEqTrivial = get_Elements S_full
  /\ fs_constitution BoolEqTrivial = fs_constitution S_full
  /\ get_Roles BoolEqTrivial <> get_Roles S_full.
Proof.
  split; [ reflexivity | split; [ reflexivity | ] ].
  intro H. pose proof (f_equal (fun R : bool -> bool -> Prop => R false true) H) as E.
  cbn in E. assert (Hft : false = true) by (rewrite E; exact I). discriminate Hft.
Qed.

(** ★ ELEMENTS vary: Rules (Trivial) fixed, Elements differ — unit vs bool, a different TYPE (unit is
    a subsingleton, bool is not).  Roles are equality on each side, typed over its own domain. *)
Lemma elements_independent :
  fs_constitution S_unit = fs_constitution BoolEqTrivial
  /\ get_Elements S_unit <> get_Elements BoolEqTrivial.
Proof.
  split; [ reflexivity | ].
  intro H.
  assert (Hb : exists a b : get_Elements BoolEqTrivial, a <> b).
  { exists true, false. discriminate. }
  rewrite <- H in Hb.
  destruct Hb as [a [b Hab]]. destruct a, b. apply Hab. reflexivity.
Qed.

(* ===================================================================== *)
(*  CAPSTONE                                                               *)
(* ===================================================================== *)

(** ★★★ The E/R/R triad in three comparisons: each aspect varies —
      (Rules)    Elements & Roles fixed, Rules differ;
      (Roles)    Elements & Rules fixed, Roles differ;
      (Elements) Rules fixed, Elements differ (a different type).
    Rules and Roles are each not determined by the other two; Elements are not determined by Rules;
    "none omittable" is made precise in this sense. *)
Theorem err_triad_irreducible :
  (get_Elements BoolEqTrivial = get_Elements BoolEqEquiv
     /\ get_Roles BoolEqTrivial = get_Roles BoolEqEquiv
     /\ fs_constitution BoolEqTrivial <> fs_constitution BoolEqEquiv)
  /\ (get_Elements BoolEqTrivial = get_Elements S_full
     /\ fs_constitution BoolEqTrivial = fs_constitution S_full
     /\ get_Roles BoolEqTrivial <> get_Roles S_full)
  /\ (fs_constitution S_unit = fs_constitution BoolEqTrivial
     /\ get_Elements S_unit <> get_Elements BoolEqTrivial).
Proof.
  split; [ exact rules_independent | ].
  split; [ exact roles_independent | exact elements_independent ].
Qed.

Print Assumptions err_triad_irreducible.

(* ========================================================================= *)
(*  SUMMARY                                                                    *)
(*  4 Qed, 0 Admitted, 0 axioms.                                             *)
(*  The E/R/R triad in three comparisons: rules_independent (Кирпич 1 BoolEq  *)
(*  systems), roles_independent (eq vs full relation), elements_independent           *)
(*  (unit vs bool, a different type).  Rules and Roles each vary with the      *)
(*  other two fixed; Elements vary with Rules fixed (Roles are typed over      *)
(*  Elements).  Capstone err_triad_irreducible.  Formalizes the paper claim    *)
(*  three aspects none omittable as variation.  HONEST: variation, not         *)
(*  logical necessity; concrete witnesses (types aligned).                    *)
(* ========================================================================= *)
