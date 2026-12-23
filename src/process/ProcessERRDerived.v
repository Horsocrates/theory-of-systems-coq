(** * ProcessERRDerived.v — E/R/R Derived from P1+P2+P3

    Theory of Systems — Phase 17.5: E/R/R from First Principles

    Elements: HasParts, HasInteractions, HasAspects, err_from_principles
    Roles:    P1 -> Elements+Rules, P2 -> Roles, P3 -> recursive E/R/R
    Rules:    an ERRSystem is assembled from parts, interaction and aspects
    Status:   complete

    Premises: the records HasParts, HasInteractions, HasAspects.
    They are a reading of P1 (parts, interaction) and P2 (aspects);
    the principles P1-P4 themselves do not occur in the statements.

    STATUS: 16 Qed, 0 Admitted
    Author: Horsocrates | Date: March 2026
*)

From Stdlib Require Import QArith QArith.Qabs Lia ZArith.
From Stdlib Require Import Lqa.
From Stdlib Require Import List.
Import ListNotations.

Open Scope Q_scope.

From ToS Require Import process.ProcessCore.
From ToS Require Import process.ProcessERRSymmetry.
From ToS Require Import process.ProcessFourPrinciples.

(* ================================================================== *)
(*  Part I: P1 -> Elements + Rules  (~6 lemmas)                       *)
(* ================================================================== *)

(** P1: a system is a whole greater than the sum of its parts.
    "Parts" must exist for this to be meaningful. *)

(** A "system with parts" = a set of components *)
Record HasParts := mkHasParts {
  hp_nparts : nat;
  hp_parts_exist : (0 < hp_nparts)%nat
}.

(** "Greater than sum" = interactions exist between parts *)
Record HasInteractions (hp : HasParts) := mkHasInter {
  hi_interaction : nat -> nat -> Q;
  hi_nontrivial : exists i j,
    (i < hp_nparts hp)%nat /\ (j < hp_nparts hp)%nat /\
    ~ hi_interaction i j == 0
}.

(** P1 implies parts + interactions *)
Theorem P1_gives_elements_and_rules :
  (* Any system satisfying P1 (wholeness) has: *)
  (* - Parts (= Elements): otherwise "sum of parts" is meaningless *)
  (* - Nontrivial interactions (= Rules): otherwise whole = sum *)
  forall hp, (0 < hp_nparts hp)%nat.
Proof. intros. exact (hp_parts_exist hp). Qed.

(** The parts ARE Elements *)
Definition elements_from_P1 (hp : HasParts) : nat := hp_nparts hp.

(** The interactions ARE Rules *)
Definition rules_from_P1 (hp : HasParts) (hi : HasInteractions hp)
  : nat -> nat -> Q := hi_interaction hp hi.

(** Elements are nonempty *)
Lemma elements_nonempty : forall hp,
  (0 < elements_from_P1 hp)%nat.
Proof. intros. exact (hp_parts_exist hp). Qed.

(** Rules are nontrivial *)
Lemma rules_nontrivial : forall hp (hi : HasInteractions hp),
  exists i j,
    (i < elements_from_P1 hp)%nat /\
    (j < elements_from_P1 hp)%nat /\
    ~ rules_from_P1 hp hi i j == 0.
Proof. intros. exact (hi_nontrivial hp hi). Qed.

(* ================================================================== *)
(*  Part II: P2 -> Roles  (~5 lemmas)                                 *)
(* ================================================================== *)

(** P2: every system has complementary aspects.
    Each part/Element has an "aspect" = what it does in the system.
    This aspect = its ROLE. *)

Record HasAspects (hp : HasParts) := mkHasAsp {
  ha_aspect : nat -> nat;
  ha_naspects : nat;
  ha_at_least_two : (2 <= ha_naspects)%nat;
  ha_valid : forall i, (i < hp_nparts hp)%nat ->
    (ha_aspect i < ha_naspects)%nat
}.

(** P2 implies aspects *)
Theorem P2_gives_roles :
  (* Any system satisfying P2 (complementarity) has: *)
  (* - Aspects for each part (= Roles in E/R/R) *)
  (* - A declared number of aspects that is at least 2 *)
  forall hp (ha : HasAspects hp), (2 <= ha_naspects hp ha)%nat.
Proof. intros. exact (ha_at_least_two hp ha). Qed.

(** The aspects ARE Roles *)
Definition roles_from_P2 (hp : HasParts) (ha : HasAspects hp)
  : nat -> nat := ha_aspect hp ha.

(** Roles have complementarity *)
Lemma roles_complementary : forall hp (ha : HasAspects hp),
  (2 <= ha_naspects hp ha)%nat.
Proof. intros. exact (ha_at_least_two hp ha). Qed.

(** Role assignment is valid *)
Lemma roles_valid : forall hp (ha : HasAspects hp) i,
  (i < hp_nparts hp)%nat ->
  (roles_from_P2 hp ha i < ha_naspects hp ha)%nat.
Proof. intros. apply (ha_valid hp ha). auto. Qed.

(* ================================================================== *)
(*  Part III: P1+P2 -> E/R/R  (~5 lemmas)                             *)
(* ================================================================== *)

(** Combine: Elements (P1) + Roles (P2) + Rules (P1) = E/R/R *)

Definition err_from_principles (hp : HasParts) (hi : HasInteractions hp)
  (ha : HasAspects hp) : ERRSystem :=
  mkERR
    (hp_nparts hp)
    (ha_naspects hp ha)
    (ha_aspect hp ha)
    (hi_interaction hp hi)
    (ha_valid hp ha).

(** The assembled system keeps the counts: nodes = parts, roles = aspects *)
Theorem assembled_err_counts :
  forall (hp : HasParts) (hi : HasInteractions hp) (ha : HasAspects hp),
    let sys := err_from_principles hp hi ha in
    err_nsites sys = hp_nparts hp /\
    err_nroles sys = ha_naspects hp ha /\
    (0 < err_nsites sys)%nat /\
    (2 <= err_nroles sys)%nat.
Proof.
  intros hp hi ha. simpl. repeat split.
  - exact (hp_parts_exist hp).
  - exact (ha_at_least_two hp ha).
Qed.

(** The derived ERR has nonempty Elements *)
Lemma derived_err_nonempty : forall hp hi ha,
  (0 < err_nsites (err_from_principles hp hi ha))%nat.
Proof. intros. simpl. exact (hp_parts_exist hp). Qed.

(** The derived ERR has complementary Roles *)
Lemma derived_err_complementary : forall hp hi ha,
  (2 <= err_nroles (err_from_principles hp hi ha))%nat.
Proof. intros. simpl. exact (ha_at_least_two hp ha). Qed.

(** The derived ERR has nontrivial Rules *)
Lemma derived_err_nontrivial : forall hp hi ha,
  exists i j,
    (i < err_nsites (err_from_principles hp hi ha))%nat /\
    (j < err_nsites (err_from_principles hp hi ha))%nat /\
    ~ err_rule (err_from_principles hp hi ha) i j == 0.
Proof. intros. simpl. exact (hi_nontrivial hp hi). Qed.

(* ================================================================== *)
(*  Part IV: P3 -> E/R/R is Recursive + P4 -> Finite  (~4 lemmas)     *)
(* ================================================================== *)

(** P3 adds: E/R/R at level L becomes an Element at level L+1 *)
(** Built here: the number of systems in a list, as a number of parts *)

Definition meta_err_nparts (systems : list ERRSystem) : nat := length systems.

(** Meta-system: a nonempty list of systems gives a record HasParts *)
Lemma meta_system_has_parts : forall (systems : list ERRSystem),
  (0 < length systems)%nat ->
  exists hp : HasParts, hp_nparts hp = length systems.
Proof.
  intros systems Hlen.
  exists (mkHasParts (length systems) Hlen).
  reflexivity.
Qed.

(** Towards P3: a nonempty list of ERRSystems gives a record HasParts *)
Theorem err_list_has_parts :
  (* Stated: its number of parts is the length of the list *)
  (* Roles and Rules of the next level are not built here *)
  (* Reading: the P3 hierarchy applied to E/R/R *)
  forall (systems : list ERRSystem),
  (0 < length systems)%nat ->
  exists hp : HasParts, hp_nparts hp = length systems.
Proof. intros. apply meta_system_has_parts. auto. Qed.

(** P4: at each level, E/R/R is finite *)
Theorem err_is_finite_process :
  (* At process step n: finitely many Elements, finitely many Roles *)
  (* ERRSystem uses nat for nsites and nroles -> always finite *)
  (* The E/R/R framework IS a process of finite decompositions *)
  forall hp hi ha,
  (0 < err_nsites (err_from_principles hp hi ha))%nat /\
  (2 <= err_nroles (err_from_principles hp hi ha))%nat.
Proof.
  intros. split; [apply derived_err_nonempty | apply derived_err_complementary].
Qed.

(* ================================================================== *)
(*  Part V: The Complete Chain  (~4 lemmas)                            *)
(* ================================================================== *)

(** The rule of the assembled system takes a nonzero value *)
Theorem assembled_err_rule_nonzero :
  (* Stated: some pair of nodes has err_rule <> 0 *)
  (* It is the field hi_nontrivial of the premise hi *)
  (*                                                    *)
  (* Reading, outside the statement: *)
  (*   A = exists -> distinction (A/not-A) -> L1-L5 *)
  (*   -> P1: parts and interaction -> Elements + Rules *)
  (*   -> P2: complementary aspects -> Roles *)
  (*   -> P3: hierarchy; P4: finite at each stage *)
  (*                                                    *)
  (* Gauge, fermions, gravity and SM *)
  (* belong to other files *)
  forall hp hi ha,
  exists i j,
    (i < err_nsites (err_from_principles hp hi ha))%nat /\
    (j < err_nsites (err_from_principles hp hi ha))%nat /\
    ~ err_rule (err_from_principles hp hi ha) i j == 0.
Proof. intros. apply derived_err_nontrivial. Qed.

(** What each principle contributes to E/R/R *)
Theorem principle_to_err_map :
  (* P1 -> Elements (parts exist) *)
  (* P1 -> Rules (interactions exist, "greater than sum") *)
  (* P2 -> Roles (complementary aspects/functions) *)
  (* P3 -> Recursion (E/R/R at each level) *)
  (* P4 -> Finiteness (finite at each step) *)
  forall hp hi ha,
  let sys := err_from_principles hp hi ha in
  err_nsites sys = hp_nparts hp /\
  err_nroles sys = ha_naspects hp ha /\
  (0 < err_nsites sys)%nat /\
  (2 <= err_nroles sys)%nat.
Proof. intros. apply assembled_err_counts. Qed.

(** Summary: three properties of the assembled system *)
(** nodes > 0, roles >= 2, a nonzero value of the rule. *)
(** Each one is a field of a premise: hp, ha or hi. *)
Theorem assembled_err_summary :
  (* Related statements of the file: *)
  (* assembled_err_counts: the counts of nodes and roles *)
  (* err_list_has_parts: a HasParts record for a list of systems *)
  (* err_is_finite_process: nodes > 0 and roles >= 2 *)
  (*                                              *)
  (* Related statements of other files: *)
  (* six_layer_facts, fermions_from_first_principles, *)
  (* lorentzian_from_first_principles, *)
  (* sm_anomaly_cancels *)
  (*                                              *)
  (* Programme: A = exists -> P1-P4 -> E/R/R -> physics; *)
  (* no statement of this file asserts that chain *)
  forall hp hi ha,
  let sys := err_from_principles hp hi ha in
  (0 < err_nsites sys)%nat /\
  (2 <= err_nroles sys)%nat /\
  (exists i j, (i < err_nsites sys)%nat /\ (j < err_nsites sys)%nat /\
    ~ err_rule sys i j == 0).
Proof.
  intros. repeat split.
  - apply derived_err_nonempty.
  - apply derived_err_complementary.
  - apply derived_err_nontrivial.
Qed.
