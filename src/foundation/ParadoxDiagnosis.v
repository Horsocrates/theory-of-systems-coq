(** * ParadoxDiagnosis.v — Paradox tables of the E/R/R model fail the criterion (diagnosis: the text)
    Elements: ParadoxType, paradox_violation, paradox_solution
    Roles:    a table for each paradox (three tables for five names); two lookup tables
    Rules:    from Law of Order paper §9.2-9.3 / ERR Framework §6
    STATUS:   11 Qed, 0 Admitted, 0 axioms
    Author:   Horsocrates | Date: April 2026

    THE UNIFIED TABLE (from both papers):
    Paradox      | E/R/R Violation        | Level Violation | Solution
    -------------|------------------------|-----------------|------------------
    Russell      | Element = Rule         | Ln in Ln        | Type theory
    Liar         | Element applies Rule   | Object = Meta   | Tarski hierarchy
    Grelling     | Rule = Element         | Predicate level | Type stratification
    Cantor       | System = Element self  | U in U          | No universal set
    Burali-Forti | Totality = Element     | Omega in Omega  | Proper classes

    Columns 2 and 4 are written down here as lookup functions; what is proved: the closing note.
*)

From Stdlib Require Import QArith Lia ZArith List PeanoNat Bool.
From Stdlib Require Import Lqa.
Import ListNotations.

From ToS Require Import foundation.ERRWellFormedness.

Open Scope Q_scope.

(* ================================================================ *)
(*  PARADOX CLASSIFICATION                                           *)
(* ================================================================ *)

Inductive ParadoxType :=
  | Paradox_Russell        (* Element tries to be its own Rule *)
  | Paradox_Liar           (* Element applies Rule to itself *)
  | Paradox_Grelling       (* Rule tries to be its own Element *)
  | Paradox_Cantor         (* System is Element of itself *)
  | Paradox_BuraliForti.   (* Totality is Element of itself *)

Inductive ViolationType :=
  | Violation_ElementIsRule     (* E = R confusion *)
  | Violation_SelfApplication   (* E applies R to self *)
  | Violation_RuleIsElement     (* R = E confusion *)
  | Violation_SystemSelfMember  (* S in S *)
  | Violation_TotalitySelfMember. (* Omega in Omega *)

Inductive SolutionType :=
  | Solution_TypeTheory
  | Solution_TarskiHierarchy
  | Solution_TypeStratification
  | Solution_NoUniversalSet
  | Solution_ProperClasses.

(* ================================================================ *)
(*  PARADOX → VIOLATION → SOLUTION MAPPING                          *)
(* ================================================================ *)

Definition paradox_violation (p : ParadoxType) : ViolationType :=
  match p with
  | Paradox_Russell => Violation_ElementIsRule
  | Paradox_Liar => Violation_SelfApplication
  | Paradox_Grelling => Violation_RuleIsElement
  | Paradox_Cantor => Violation_SystemSelfMember
  | Paradox_BuraliForti => Violation_TotalitySelfMember
  end.

Definition paradox_solution (p : ParadoxType) : SolutionType :=
  match p with
  | Paradox_Russell => Solution_TypeTheory
  | Paradox_Liar => Solution_TarskiHierarchy
  | Paradox_Grelling => Solution_TypeStratification
  | Paradox_Cantor => Solution_NoUniversalSet
  | Paradox_BuraliForti => Solution_ProperClasses
  end.

(* ================================================================ *)
(*  ALL PARADOXES ARE E/R/R ILL-FORMED                               *)
(* ================================================================ *)

Definition paradox_system (p : ParadoxType) : ERRSystem :=
  match p with
  | Paradox_Russell => russell_system
  | Paradox_Liar => liar_system
  | Paradox_Grelling => grelling_system
  | Paradox_Cantor => russell_system   (* same structure as Russell *)
  | Paradox_BuraliForti => grelling_system  (* same structure as Grelling *)
  end.

Lemma russell_is_ill_formed :
  is_well_formed (paradox_system Paradox_Russell) = false.
Proof. vm_compute. reflexivity. Qed.

Lemma liar_is_ill_formed :
  is_well_formed (paradox_system Paradox_Liar) = false.
Proof. vm_compute. reflexivity. Qed.

Lemma grelling_is_ill_formed :
  is_well_formed (paradox_system Paradox_Grelling) = false.
Proof. vm_compute. reflexivity. Qed.

Lemma cantor_is_ill_formed :
  is_well_formed (paradox_system Paradox_Cantor) = false.
Proof. vm_compute. reflexivity. Qed.

Lemma buraliforti_is_ill_formed :
  is_well_formed (paradox_system Paradox_BuraliForti) = false.
Proof. vm_compute. reflexivity. Qed.

(** The five names of ParadoxType: the table of each fails the criterion (three tables in all) *)
Theorem all_paradoxes_ill_formed : forall p : ParadoxType,
  is_well_formed (paradox_system p) = false.
Proof.
  intro p. destruct p; vm_compute; reflexivity.
Qed.

(* ================================================================ *)
(*  A WELL-FORMED TABLE IS NONE OF THE PARADOX TABLES               *)
(* ================================================================ *)

(** A table that passes the criterion is not equal to any paradox table (true is not false) *)
Theorem well_formed_paradox_free : forall S,
  is_well_formed S = true ->
  forall p : ParadoxType, S <> paradox_system p.
Proof.
  intros S HS p Heq. subst S.
  rewrite all_paradoxes_ill_formed in HS. discriminate.
Qed.

(* ================================================================ *)
(*  THREE ROWS OF THE LOOKUP TABLE paradox_violation                 *)
(* ================================================================ *)

Lemma russell_violation :
  paradox_violation Paradox_Russell = Violation_ElementIsRule.
Proof. reflexivity. Qed.

Lemma liar_violation :
  paradox_violation Paradox_Liar = Violation_SelfApplication.
Proof. reflexivity. Qed.

Lemma grelling_violation :
  paradox_violation Paradox_Grelling = Violation_RuleIsElement.
Proof. reflexivity. Qed.

(* ================================================================ *)
(*  SYNTHESIS                                                        *)
(* ================================================================ *)

Theorem paradox_diagnosis_synthesis :
  (* the table of each of the five names fails the criterion *)
  (forall p, is_well_formed (paradox_system p) = false) /\
  (* a well-formed table is none of them *)
  (forall S, is_well_formed S = true ->
    forall p, S <> paradox_system p) /\
  (* a row of the lookup table, by definition *)
  paradox_violation Paradox_Russell = Violation_ElementIsRule /\
  (* a row of the lookup table, by definition *)
  paradox_violation Paradox_Liar = Violation_SelfApplication /\
  (* a row of the lookup table, by definition *)
  paradox_violation Paradox_Grelling = Violation_RuleIsElement.
Proof.
  split; [exact all_paradoxes_ill_formed |
  split; [exact well_formed_paradox_free |
  split; [exact russell_violation |
  split; [exact liar_violation |
  exact grelling_violation]]]].
Qed.

(**
  BOOK REFERENCE:
  This file formalizes §6 of ERR_Framework_Draft.md and §9.2-9.3 of Law_of_Order.

  Key theorems:
  - all_paradoxes_ill_formed: the table of each of the five names fails the criterion
  - well_formed_paradox_free: a well-formed table is not equal to a paradox table
  - paradox_violation, paradox_solution: lookup tables written after the text;
    no statement connects them with the tables paradox_system

  What of the unified table is machine-checked: the closing note below.
*)

(* ================================================================ *)
(*  CLOSING NOTE: WHAT THE FORMULAS OF THIS FILE HOLD                *)
(* ================================================================ *)

(** (December 2026.  The note stands at the end so that the lines above
    keep their numbers.)

    1. The tables.  Five names, three tables: paradox_system gives Cantor
       the table of Russell and Burali-Forti the table of Grelling.  The
       three tables (ERRWellFormedness.v) are written by hand; each has
       the reference 0 -> 0 written in.  russell_is_ill_formed,
       liar_is_ill_formed, grelling_is_ill_formed repeat the lemmas of
       ERRWellFormedness.v; cantor_is_ill_formed and
       buraliforti_is_ill_formed repeat the first and the third.

    2. Why the criterion rejects them.  In all three tables is_well_formed
       is false already at no_self_reference, because of the written-in
       reference of row 0 to itself.  The categories of the rows take no
       part in that check: with any categories the verdict is the same.
       "Category confusion" (Element = Rule and the like) is the
       diagnosis of the text; ERRSystem cannot express it -- the category
       is a function of the row (every_ERRSystem_unmixed,
       ERRStratification.v).  In a record where a row may carry several
       categories it can be expressed, and Russell's "Element = Rule" is
       a mixing there (russell_mixed_is_mixed, ERRStratification.v).

    3. well_formed_paradox_free says: a table on which the criterion gives
       true is not equal to a table on which it gives false.  The same
       holds for any boolean function in place of is_well_formed.  The
       statement about the property -- a table whose references go
       strictly down in rank has no reference cycle of any length, and
       every paradox table has a row that refers to itself -- is in
       ERRStratification.v (stratified_no_reference_cycle,
       paradox_tables_self_referential, paradox_tables_not_stratified).
       With levels of the kernel and P1 as the lemma: PrinciplesToERR.v
       (P1_gives_criterion_conditions, russell_descends_along_no_levels).

    4. The lookup tables.  paradox_violation and paradox_solution are
       columns 2 and 4 of the table of the header, written after the
       text.  russell_violation, liar_violation, grelling_violation are
       true by definition (reflexivity unfolds the match).  No statement
       connects paradox_violation with paradox_system; no statement is
       about paradox_solution; column 3 ("Level Violation") is not in
       the file -- no formula here mentions a level.

    PRICE (by Print Assumptions): every statement of the file is closed. *)
