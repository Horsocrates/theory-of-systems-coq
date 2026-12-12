(** * ERRKnowledgeBase.v — Ten places of the Knowledge Base, each set next to a formula
    Elements: generative order, role types, status preservation, constitution, L2/L3, levels
    Roles:    each section sets one place of the Knowledge Base next to a formula
    Rules:    from ERR_Knowledge_Base.md (discussions with author)
    STATUS:   46 Qed, 0 Admitted, 0 new axioms (what the formulas hold: the last sections)
    Author:   Horsocrates | Date: April 2026

    THE FIRST SIX PLACES (the reading: six divergences resolved; fixes 7-10 follow below):
    1. Generative order: Rules → Roles → Elements (ontological, not epistemic)
    2. Two types of roles: deterministic (many elements) vs status (unique)
    3. Status preservation: equal weight = no reason to update (L4)
    4. Constitution = Rules of previous level (not 4th component)
    5. L2/L3 separate E/R/R categories (exclusive + exhaustive)
    6. Three-level interpretation (Logic → Generation → Concrete)
*)

From Stdlib Require Import QArith Lia ZArith List PeanoNat Bool.
From Stdlib Require Import Lqa.
Import ListNotations.
Open Scope Q_scope.

From ToS Require Import foundation.ERRProcess.
From ToS Require Import foundation.ERRWellFormedness.

(* ================================================================ *)
(*  FIX 1: GENERATIVE ORDER  R → R → E                              *)
(*  KB: "Онтологический порядок: Rules → Roles → Elements"          *)
(*  Epistemic order (how we discover): E → R → R                    *)
(*  Ontological order (how they exist): R → R → E                   *)
(* ================================================================ *)

(** The reading: the generative chain — Rules determine Roles, Roles establish Elements.
    In the formulas: compute_gate is read as the Rule, Status as the Role,
    Entity as the Element; gate → weight → status is the order inside process_entity. *)

(** If the gate fails, process_entity gives the status Invalid (the reading: no Rules, no Roles) *)
Lemma no_rules_no_roles : forall sig scores,
  gate_valid (compute_gate sig) = false ->
  ent_status (process_entity 0 0 sig scores) = Invalid.
Proof. intros. unfold process_entity. rewrite H. reflexivity. Qed.

(** If the gate fails, the weight is 0 (weight 0 with a passed gate: StructuralPath.v) *)
Lemma invalid_has_no_weight : forall sig scores,
  gate_valid (compute_gate sig) = false ->
  ent_weight (process_entity 0 0 sig scores) = 0%nat.
Proof.
  intros. unfold process_entity, compute_weight. rewrite H. reflexivity.
Qed.

(** The two facts above side by side (the reading: Rules precede Roles precede Elements) *)
Theorem generative_order :
  (* Without Rules → no Roles *)
  (forall sig scores, gate_valid (compute_gate sig) = false ->
    ent_status (process_entity 0 0 sig scores) = Invalid) /\
  (* Without Roles → Element has no weight *)
  (forall sig scores, gate_valid (compute_gate sig) = false ->
    ent_weight (process_entity 0 0 sig scores) = 0%nat).
Proof.
  split; [exact no_rules_no_roles | exact invalid_has_no_weight].
Qed.

(* ================================================================ *)
(*  FIX 2: TWO TYPES OF ROLES                                       *)
(*  KB: "Детерминированные роли — множество элементов.              *)
(*       Статус — уникальная роль, один элемент."                   *)
(* ================================================================ *)

Inductive RoleType :=
  | Deterministic   (* many elements can have this role simultaneously *)
  | UniqueStatus.   (* exactly one element has this role at a time *)

Definition role_type_of (s : Status) : RoleType :=
  match s with
  | PrimaryMax => UniqueStatus    (* exactly one PrimaryMax *)
  | SecondaryMax => Deterministic  (* multiple can be SecondaryMax *)
  | HistoricalMax => Deterministic (* multiple can be Historical *)
  | Candidate => Deterministic     (* multiple can be Candidate *)
  | Invalid => Deterministic       (* multiple can be Invalid *)
  end.

Definition is_unique_status (s : Status) : bool :=
  match role_type_of s with UniqueStatus => true | Deterministic => false end.

Lemma primary_is_unique : is_unique_status PrimaryMax = true.
Proof. reflexivity. Qed.

Lemma candidate_is_deterministic : is_unique_status Candidate = false.
Proof. reflexivity. Qed.

Lemma invalid_is_deterministic : is_unique_status Invalid = false.
Proof. reflexivity. Qed.

(** In the written-in table role_type_of, PrimaryMax is the only status marked UniqueStatus *)
Theorem only_primary_is_unique : forall s,
  is_unique_status s = true -> s = PrimaryMax.
Proof.
  intro s. destruct s; simpl; intro H; try discriminate. reflexivity.
Qed.

(* ================================================================ *)
(*  FIX 3: STATUS PRESERVATION (L4 sufficient reason)                *)
(*  KB: "Статус, однажды присвоенный с достаточным основанием,      *)
(*       СОХРАНЯЕТСЯ до появления НОВОГО достаточного основания."   *)
(*  Equal weight = NO new sufficient reason = NO update.             *)
(* ================================================================ *)

(** Status preservation principle:
    If current holder has weight W and new challenger also has weight W,
    the current holder KEEPS the status.
    Reason: equal weight provides NO new sufficient reason (L4). *)

(** In compare_entities (StatusFromERR.v): the weights are compared by strict <.
    Equal weight → falls to legacy_idx tiebreak → earlier wins.
    Since current holder was processed FIRST (lower legacy_idx),
    current holder keeps status on equal weight.

    The reading: this IS the status preservation principle (the tie as a formula: last sections). *)

Definition has_sufficient_reason_to_update (w_new w_current : nat) : bool :=
  (w_current <? w_new)%nat.   (* STRICT: only if strictly better *)

Lemma equal_weight_no_update :
  has_sufficient_reason_to_update 45 45 = false.
Proof. vm_compute. reflexivity. Qed.

Lemma higher_weight_updates :
  has_sufficient_reason_to_update 50 45 = true.
Proof. vm_compute. reflexivity. Qed.

Lemma lower_weight_no_update :
  has_sufficient_reason_to_update 40 45 = false.
Proof. vm_compute. reflexivity. Qed.

(** The specification of the boolean test: true iff strictly greater (the reading: the principle) *)
Theorem status_preservation : forall w_old w_new,
  has_sufficient_reason_to_update w_new w_old = true <-> (w_old < w_new)%nat.
Proof.
  intros. unfold has_sufficient_reason_to_update.
  rewrite Nat.ltb_lt. tauto.
Qed.

(* ================================================================ *)
(*  FIX 4: CONSTITUTION = RULES OF PREVIOUS LEVEL                   *)
(*  KB: "Constitution — не четвёртый компонент, а Rules предыдущего  *)
(*       уровня, рассматриваемые с точки зрения текущего."          *)
(* ================================================================ *)

(** Three-level hierarchy:
    Level 0: Logic (L1-L5) — self-grounding
    Level 1: System generation — Constitution = L1-L5
    Level 2: Concrete systems — Constitution = Rules from Level 1 *)

Record SystemLevel := mkSL {
  sl_level : nat;
  sl_constitution : nat;  (* which level's Rules serve as Constitution *)
  sl_has_rules : bool;
  sl_has_roles : bool;
  sl_has_elements : bool;
}.

Definition level_0_logic : SystemLevel :=
  mkSL 0 0 true true true.   (* self-grounding: constitution = own rules *)

Definition level_1_generation : SystemLevel :=
  mkSL 1 0 true true true.   (* constitution = rules of level 0 *)

Definition level_2_concrete : SystemLevel :=
  mkSL 2 1 true true true.   (* constitution = rules of level 1 *)

(** Written-in numbers: 0 at level 1, 1 at level 2 (the reading: Constitution = previous Rules) *)
Lemma constitution_from_previous :
  sl_constitution level_1_generation = sl_level level_0_logic /\
  sl_constitution level_2_concrete = sl_level level_1_generation.
Proof. vm_compute. split; reflexivity. Qed.

(** Level 0 is self-grounding *)
Lemma level_0_self_grounding :
  sl_constitution level_0_logic = sl_level level_0_logic.
Proof. vm_compute. reflexivity. Qed.

(** The three written-in numbers again (the reading: Constitution is NOT a 4th component) *)
Theorem constitution_is_not_fourth_component :
  (* Constitution = Rules of previous level *)
  sl_constitution level_1_generation = 0%nat /\
  sl_constitution level_2_concrete = 1%nat /\
  (* Level 0 self-grounds *)
  sl_constitution level_0_logic = 0%nat.
Proof. vm_compute. repeat split; reflexivity. Qed.

(* ================================================================ *)
(*  FIX 5: L2/L3 SEPARATE E/R/R CATEGORIES                          *)
(*  KB: "L2 запрещает элементу быть одновременно Rule и Element.    *)
(*       L3 гарантирует, что каждая сущность принадлежит ровно      *)
(*       одной категории."                                          *)
(* ================================================================ *)

(** The reading: L2 (Non-contradiction) — an entity CANNOT occupy two categories.  The formula:
    nothing equals two different things (June 2026: was `cat1 <> cat2 -> True`, vacuous). *)
Definition L2_exclusive (cat1 cat2 : ERRCategory) : Prop :=
  cat1 <> cat2 -> forall c : ERRCategory, ~ (c = cat1 /\ c = cat2).

Lemma L2_exclusive_holds : forall cat1 cat2 : ERRCategory,
  L2_exclusive cat1 cat2.
Proof.
  intros cat1 cat2 Hneq c [H1 H2]. apply Hneq.
  rewrite <- H1, <- H2. reflexivity.
Qed.

(** The reading: L3 (Excluded middle).  The formula: a category is one of the three constructors *)
Definition L3_exhaustive (c : ERRCategory) : Prop :=
  c = Cat_Element \/ c = Cat_Role \/ c = Cat_Rule.

Lemma L3_every_category_covered : forall c : ERRCategory,
  L3_exhaustive c.
Proof.
  intro c. destruct c.
  - left. reflexivity.
  - right. left. reflexivity.
  - right. right. reflexivity.
Qed.

(** Two constructors are different (the reading: L2 — an Element is not ALSO a Rule) *)
Lemma L2_element_not_rule :
  Cat_Element <> Cat_Rule.
Proof. discriminate. Qed.

Lemma L2_role_not_element :
  Cat_Role <> Cat_Element.
Proof. discriminate. Qed.

(** Three constructors, pairwise different (the reading: L2 and L3 ground well-formedness) *)
Theorem L2_L3_ground_well_formedness :
  (* L3: every category exists *)
  (forall c, L3_exhaustive c) /\
  (* L2: categories are distinct *)
  Cat_Element <> Cat_Rule /\
  Cat_Role <> Cat_Element /\
  Cat_Rule <> Cat_Role.
Proof.
  split; [exact L3_every_category_covered |
  split; [exact L2_element_not_rule |
  split; [exact L2_role_not_element |
  discriminate]]].
Qed.

(* ================================================================ *)
(*  FIX 6: THREE-LEVEL INTERPRETATION                                *)
(*  KB: "Level 0: Логика. Level 1: Система порождения систем.       *)
(*       Level 2: Конкретные системы."                              *)
(* ================================================================ *)

(** Named levels with interpretation *)
Definition Logic_Level := 0%nat.
Definition Generation_Level := 1%nat.
Definition Concrete_Level := 2%nat.

(** Interpretation *)
Lemma logic_is_foundation :
  Logic_Level = sl_level level_0_logic.
Proof. reflexivity. Qed.

Lemma generation_depends_on_logic :
  sl_constitution level_1_generation = Logic_Level.
Proof. reflexivity. Qed.

Lemma concrete_depends_on_generation :
  sl_constitution level_2_concrete = Generation_Level.
Proof. reflexivity. Qed.

(** 0 < 1 < 2 and the two written-in numbers (the reading: each level depends on the previous) *)
Theorem three_level_hierarchy :
  (Logic_Level < Generation_Level)%nat /\
  (Generation_Level < Concrete_Level)%nat /\
  sl_constitution level_1_generation = Logic_Level /\
  sl_constitution level_2_concrete = Generation_Level.
Proof.
  unfold Logic_Level, Generation_Level, Concrete_Level.
  split. { lia. }
  split. { lia. }
  split. { reflexivity. }
  reflexivity.
Qed.

(* ================================================================ *)
(*  SIX FACTS SIDE BY SIDE (THE READING: SYNTHESIS OF 6 FIXES)       *)
(* ================================================================ *)

Theorem err_knowledge_base_synthesis :
  (* Fix 1: Generative order — no rules → no roles *)
  (forall sig scores, gate_valid (compute_gate sig) = false ->
    ent_status (process_entity 0 0 sig scores) = Invalid) /\
  (* Fix 2: Only PrimaryMax is unique status *)
  (forall s, is_unique_status s = true -> s = PrimaryMax) /\
  (* Fix 3: Equal weight → no update (strict comparison) *)
  has_sufficient_reason_to_update 45 45 = false /\
  (* Fix 4: Constitution = Rules of previous level *)
  sl_constitution level_1_generation = Logic_Level /\
  (* Fix 5: L2/L3 ground category separation *)
  Cat_Element <> Cat_Rule /\
  (* Fix 6: Three levels with strict hierarchy *)
  (Logic_Level < Generation_Level)%nat /\
  (Generation_Level < Concrete_Level)%nat.
Proof.
  split; [exact no_rules_no_roles |
  split; [exact only_primary_is_unique |
  split; [exact equal_weight_no_update |
  split; [exact generation_depends_on_logic |
  split; [exact L2_element_not_rule |
  unfold Logic_Level, Generation_Level, Concrete_Level;
  split; lia]]]]].
Qed.

(* ================================================================ *)
(*  FIX 7: E/R/R = Structure / Function / Agent                      *)
(*  KB v2 Результат 4:                                              *)
(*  "Rules = Структура = Как"                                        *)
(*  "Roles = Функция (действие) = Зачем"                            *)
(*  "Elements = Агент = Кто/Что"                                    *)
(*  Element принадлежит системе АКТИВНО — выполняет функцию.        *)
(* ================================================================ *)

Inductive ERRAspect :=
  | Aspect_Structure   (* Rules = HOW the system is organized *)
  | Aspect_Function    (* Roles = WHAT must be done (action) *)
  | Aspect_Agent.      (* Elements = WHO performs the function *)

Definition category_to_aspect (c : ERRCategory) : ERRAspect :=
  match c with
  | Cat_Rule => Aspect_Structure
  | Cat_Role => Aspect_Function
  | Cat_Element => Aspect_Agent
  end.

Definition aspect_to_category (a : ERRAspect) : ERRCategory :=
  match a with
  | Aspect_Structure => Cat_Rule
  | Aspect_Function => Cat_Role
  | Aspect_Agent => Cat_Element
  end.

Lemma aspect_roundtrip : forall c,
  aspect_to_category (category_to_aspect c) = c.
Proof. intro c. destruct c; reflexivity. Qed.

Lemma aspect_roundtrip_inv : forall a,
  category_to_aspect (aspect_to_category a) = a.
Proof. intro a. destruct a; reflexivity. Qed.

(** The reading: Element is ACTIVE (agent).  The formulas above: two tables that rename three names *)
(** An agent PERFORMS a function according to structure.
    "Принадлежность — следствие выполнения функции." *)

(* ================================================================ *)
(*  FIX 8: NUMBERS AS SYSTEMS                                        *)
(*  KB v2 Результат 5:                                              *)
(*  "Каждое число — система из N единиц, а не абстрактный объект"   *)
(*  "2 < 5 потому что невозможно построить 5, не построив сначала 2" *)
(* ================================================================ *)

(** Numbers as ERR systems:
    Rules = counting (iterate unit)
    Roles = "system of N units" for each N
    Elements = 1, 2, 3, ... (agents of these functions) *)

Definition nat_rules_count : nat := 1%nat.   (* one rule: add unit *)
Definition nat_roles_for (n : nat) : nat := n. (* n-th role = "system of n units" *)

(** n < m gives n <= m (the reading: order from the generative process; the construction: below) *)
Lemma order_from_generation : forall n m : nat,
  (n < m)%nat -> (n <= m)%nat.
Proof. lia. Qed.

(** S n = n + 1 (the reading: successor is APPLICATION of the rule, not the rule itself) *)
(** Rule = counting. S(n) = applying the rule to system-of-n-units *)
Lemma successor_is_application :
  forall n, Datatypes.S n = (n + 1)%nat.
Proof. lia. Qed.

(** The same statement as order_from_generation (the reading: a number CONTAINS all previous) *)
(** 5 contains 4 contains 3 contains 2 contains 1 *)
Lemma number_contains_predecessors : forall n m,
  (m < n)%nat -> (m <= n)%nat.
Proof. lia. Qed.

(* ================================================================ *)
(*  FIX 9: NO COMMON FUNCTION → NO SYSTEM                           *)
(*  KB v2: "Нет общей функции — нет системы"                        *)
(*  A collection without a common function (Role) is not a system.   *)
(* ================================================================ *)

(** The reading: a system needs ALL three.  has_common_function asks one thing: is some component
    of the category Role (the reading: without Roles — not a system, just a collection). *)

Definition has_common_function (S : ERRSystem) : bool :=
  existsb (fun i => err_cat_eqb (errs_category S i) Cat_Role)
    (seq 0 (errs_n_components S)).

(** A written-in record without a Role component (the reading: a collection, NOT a system) *)
Definition mere_collection : ERRSystem := mkERRSys 3
  (fun i => match i with
    | 0%nat => Cat_Element | 1%nat => Cat_Element
    | _ => Cat_Rule
    end)
  (fun _ _ => false).

Definition proper_system : ERRSystem := mkERRSys 3
  (fun i => match i with
    | 0%nat => Cat_Element | 1%nat => Cat_Role
    | _ => Cat_Rule
    end)
  (fun _ _ => false).

Lemma collection_no_function :
  has_common_function mere_collection = false.
Proof. vm_compute. reflexivity. Qed.

Lemma system_has_function :
  has_common_function proper_system = true.
Proof. vm_compute. reflexivity. Qed.

(** The two instances side by side (the reading: no function → no system) *)
Theorem no_function_no_system :
  has_common_function mere_collection = false /\
  has_common_function proper_system = true.
Proof.
  split; [exact collection_no_function | exact system_has_function].
Qed.

(* ================================================================ *)
(*  FIX 10: MATHEMATICS, PHYSICS, AND E/R/R                          *)
(*  KB v3 Результат 6:                                              *)
(*  "Математика — язык логических правил. Выводится из логики."     *)
(*  "Физика — вложенная система, Constitution = математика."        *)
(*  "E/R/R — механизм вывода математики из логики."                 *)
(*  Hierarchy: L1-L5 → Mathematics → Physics                        *)
(* ================================================================ *)

(** Three-level interpretation with KB v3 names:
    Level 0 = Logic (L1-L5), self-grounding
    Level 1 = Mathematics (language of logical rules)
    Level 2 = Physics (embedded system, form = external appearance) *)

Definition Mathematics_Level := Generation_Level.  (* = 1 *)
Definition Physics_Level := Concrete_Level.        (* = 2 *)

(** Mathematics: Constitution = Logic *)
Lemma math_constitution_is_logic :
  sl_constitution level_1_generation = Logic_Level.
Proof. exact generation_depends_on_logic. Qed.

(** Physics: Constitution = Mathematics *)
Lemma physics_constitution_is_math :
  sl_constitution level_2_concrete = Mathematics_Level.
Proof. exact concrete_depends_on_generation. Qed.

(** The numbers of Fix 6 under new names (the reading: the chain Logic → Mathematics → Physics) *)
Theorem logic_math_physics_chain :
  sl_constitution level_1_generation = Logic_Level /\
  sl_constitution level_2_concrete = Mathematics_Level /\
  (Logic_Level < Mathematics_Level)%nat /\
  (Mathematics_Level < Physics_Level)%nat.
Proof.
  unfold Logic_Level, Mathematics_Level, Physics_Level,
    Generation_Level, Concrete_Level.
  split. { reflexivity. }
  split. { reflexivity. }
  split; lia.
Qed.

(** The reading: E/R/R is the MECHANISM by which logic generates mathematics:
    L1-L5 → Rules → Roles → Elements = mathematical structures *)

(** The reading: physics is EMBEDDED in mathematics:
    Physical laws are written in mathematics not by choice
    but because physics IS an embedded system within its Constitution. *)

(** Form = external appearance of system for observer.
    Physics describes form. Mathematics describes rules (internal structure).
    Two views of one system: inside (structure) and outside (form). *)

(* ================================================================ *)
(*  TEN FACTS SIDE BY SIDE (THE READING: SYNTHESIS OF 10 FIXES)      *)
(* ================================================================ *)

Theorem err_knowledge_base_full_synthesis :
  (* Fix 1: Generative order *)
  (forall sig scores, gate_valid (compute_gate sig) = false ->
    ent_status (process_entity 0 0 sig scores) = Invalid) /\
  (* Fix 2: Only PrimaryMax is unique *)
  (forall s, is_unique_status s = true -> s = PrimaryMax) /\
  (* Fix 3: Equal weight = no update *)
  has_sufficient_reason_to_update 45 45 = false /\
  (* Fix 4: Constitution = Rules(n-1) *)
  sl_constitution level_1_generation = Logic_Level /\
  (* Fix 5: L2 separates categories *)
  Cat_Element <> Cat_Rule /\
  (* Fix 6: Three levels *)
  (Logic_Level < Generation_Level)%nat /\
  (* Fix 7: Aspect bijection *)
  (forall c, aspect_to_category (category_to_aspect c) = c) /\
  (* Fix 8: Order from generation *)
  (forall n m : nat, (n < m)%nat -> (n <= m)%nat) /\
  (* Fix 9: No function -> no system *)
  has_common_function mere_collection = false /\
  (* Fix 10: Logic -> Mathematics -> Physics *)
  sl_constitution level_1_generation = Logic_Level /\
  sl_constitution level_2_concrete = Mathematics_Level.
Proof.
  split; [exact no_rules_no_roles |
  split; [exact only_primary_is_unique |
  split; [exact equal_weight_no_update |
  split; [exact generation_depends_on_logic |
  split; [exact L2_element_not_rule |
  unfold Logic_Level, Generation_Level;
  split; [lia |
  split; [exact aspect_roundtrip |
  split; [exact order_from_generation |
  split; [exact collection_no_function |
  split; [exact math_constitution_is_logic |
  exact physics_constitution_is_math]]]]]]]]]].
Qed.

(**
  BOOK REFERENCE:
  The reading: this file resolves ALL 10 divergences between ERR_Knowledge_Base.md (v3)
  and the Coq formalization.  What the formulas hold: the closing note at the end.

  Fixes 1-6: from original KB
  Fix 7: E/R/R = Structure / Function / Agent (active, not passive)
  Fix 8: Numbers as systems -- order from generative process
  Fix 9: "No common function -- no system"
  Fix 10: Logic -> Mathematics -> Physics hierarchy (KB v3)
          Mathematics = language of logical rules (Level 1)
          Physics = embedded system, Constitution = mathematics (Level 2)
          E/R/R = mechanism by which logic generates mathematics

  COMPLETE HIERARCHY:
    L1-L5 (Logic, self-grounding)
      -> Mathematics (language of logical rules, Constitution = L1-L5)
        -> Physics (embedded system, Constitution = Mathematics)
          -> Form (external appearance for observer)
*)

(* ================================================================ *)
(*  WHAT THE DEFINITIONS OF FIXES 3, 4, 5, 8, 9 HOLD                *)
(* ================================================================ *)

(** (December 2026.)  The file of the status machine is named without Import: the first theorem
    ties the test of Fix 3 to its comparison. *)
From ToS Require foundation.StatusFromERR.

(** Fix 3 as a formula: compare_entities is the strict test of this file, or equal weights and the
    earlier creation index. *)
Theorem compare_entities_is_the_strict_test_with_a_tie_break : forall e1 e2 : ERREntity,
  StatusFromERR.compare_entities e1 e2 =
  (has_sufficient_reason_to_update (ent_weight e1) (ent_weight e2)
   || ((ent_weight e1 =? ent_weight e2)%nat && (ent_legacy_idx e1 <=? ent_legacy_idx e2)%nat)).
Proof.
  intros e1 e2. unfold StatusFromERR.compare_entities, has_sufficient_reason_to_update.
  destruct (ent_weight e2 <? ent_weight e1)%nat eqn:A; [ reflexivity | ].
  destruct (ent_weight e1 <? ent_weight e2)%nat eqn:B.
  - apply Nat.ltb_lt in B.
    assert (N : (ent_weight e1 =? ent_weight e2)%nat = false) by (apply Nat.eqb_neq; lia).
    rewrite N. reflexivity.
  - apply Nat.ltb_ge in A. apply Nat.ltb_ge in B.
    assert (N : (ent_weight e1 =? ent_weight e2)%nat = true) by (apply Nat.eqb_eq; lia).
    rewrite N. reflexivity.
Qed.

(** Fix 4: the three written-in records are three values of one rule — the constitution of level
    n is the number n - 1 (0 for n = 0).  The rule is written in; the three flags are all true. *)
Definition level_by_the_predecessor_rule (n : nat) : SystemLevel :=
  mkSL n (Nat.pred n) true true true.

Theorem the_three_written_in_levels_are_values_of_the_predecessor_rule :
  level_0_logic = level_by_the_predecessor_rule 0
  /\ level_1_generation = level_by_the_predecessor_rule 1
  /\ level_2_concrete = level_by_the_predecessor_rule 2.
Proof. repeat split; reflexivity. Qed.

(** Under this rule level 0 is the only level whose constitution is its own number. *)
Theorem under_the_predecessor_rule_only_level_zero_is_its_own_constitution : forall n : nat,
  sl_constitution (level_by_the_predecessor_rule n) = sl_level (level_by_the_predecessor_rule n)
  <-> n = 0%nat.
Proof.
  intro n. unfold level_by_the_predecessor_rule. simpl. destruct n; simpl; split; intro H; lia.
Qed.

(** Fix 5: the statement of L2_exclusive holds in every type; it reads nothing of the categories. *)
Theorem the_exclusion_statement_holds_in_every_type : forall (A : Type) (a b c : A),
  a <> b -> ~ (c = a /\ c = b).
Proof. intros A a b c Hne [H1 H2]. apply Hne. rewrite <- H1, <- H2. reflexivity. Qed.

(** Fix 5 in one statement: a category is exactly one of the three. *)
Theorem every_category_is_exactly_one_of_three : forall c : ERRCategory,
  (c = Cat_Element /\ c <> Cat_Role /\ c <> Cat_Rule)
  \/ (c = Cat_Role /\ c <> Cat_Element /\ c <> Cat_Rule)
  \/ (c = Cat_Rule /\ c <> Cat_Element /\ c <> Cat_Role).
Proof.
  intro c. destruct c.
  - left. repeat split; discriminate.
  - right. left. repeat split; discriminate.
  - right. right. repeat split; discriminate.
Qed.

(** Fix 8 as a construction: the number n is the unit rule applied n times ... *)
Theorem iterating_the_unit_n_times_gives_n : forall n : nat, Nat.iter n Datatypes.S 0%nat = n.
Proof. induction n as [| n IH]; simpl; [ reflexivity | rewrite IH; reflexivity ]. Qed.

(** ... and the construction of m passes through every n not above it: m is built from n by the
    remaining m - n applications. *)
Theorem the_construction_of_m_passes_through_every_n_not_above : forall n m : nat,
  (n <= m)%nat ->
  Nat.iter m Datatypes.S 0%nat = Nat.iter (m - n) Datatypes.S (Nat.iter n Datatypes.S 0%nat).
Proof.
  intros n m H.
  assert (G : forall k x : nat, Nat.iter k Datatypes.S x = (k + x)%nat).
  { induction k as [| k IH]; intro x; simpl; [ reflexivity | rewrite IH; reflexivity ]. }
  rewrite !G. lia.
Qed.

Lemma err_cat_eqb_role : forall c : ERRCategory, err_cat_eqb c Cat_Role = true <-> c = Cat_Role.
Proof. intro c. destruct c; simpl; split; intro H; try reflexivity; discriminate. Qed.

(** Fix 9: what has_common_function asks — some component among the first n has the category
    Role. *)
Theorem has_common_function_iff_some_component_is_a_role : forall S : ERRSystem,
  has_common_function S = true <->
  exists i : nat, (i < errs_n_components S)%nat /\ errs_category S i = Cat_Role.
Proof.
  intro S. unfold has_common_function. rewrite existsb_exists. split.
  - intros [i [Hin Hc]]. exists i. apply in_seq in Hin. split; [ lia | ].
    apply err_cat_eqb_role. exact Hc.
  - intros [i [Hlt Hc]]. exists i. split; [ apply in_seq; lia | ].
    apply err_cat_eqb_role. exact Hc.
Qed.

(** It does not ask for Rules or Elements: a record of one Role component passes. *)
Theorem a_system_of_one_role_has_a_common_function :
  has_common_function (mkERRSys 1 (fun _ => Cat_Role) (fun _ _ => false)) = true.
Proof. vm_compute. reflexivity. Qed.

(* ================================================================ *)
(*  CLOSING NOTE: WHAT THE FORMULAS OF THIS FILE HOLD               *)
(* ================================================================ *)

(** (Audit of foundation, second reading, step 45, December 2026.)
    1. Fix 1: two facts about process_entity with a failed gate — the status is Invalid and the
       weight is 0.  The general facts (the status is decided by the gate; weight 0 with a passed
       gate) are in StructuralPath.v.  That the gate is the Rule, the status the Role and the entity
       the Element is the reading; the order is the order of the computation in the definition.
    2. Fix 2: role_type_of is a written-in table; only_primary_is_unique reads it.  That at most
       one entity is PrimaryMax is a matter of StatusFromERR.v (it holds with distinct ids).
    3. Fix 3: has_sufficient_reason_to_update is the boolean strict order; status_preservation is
       its specification.  compare_entities is this test with a tie-break
       (compare_entities_is_the_strict_test_with_a_tie_break).
    4. Fix 4: three written-in records; the lemmas read their numbers 0, 0, 1.  They are values of
       one rule (the_three_written_in_levels_are_values_of_the_predecessor_rule), under which only
       level 0 is its own constitution
       (under_the_predecessor_rule_only_level_zero_is_its_own_constitution).  The three flags
       sl_has_* are read by no statement.
    5. Fix 5: L2_exclusive holds in every type (the_exclusion_statement_holds_in_every_type);
       L3_exhaustive is the case analysis of a type with three constructors; together
       (every_category_is_exactly_one_of_three).  That a component has one category is the
       functionality of errs_category.  The laws L2 and L3 are in no formula: they are the reading.
    6. Fixes 6 and 10: the numbers 0, 1, 2 under names; the lemmas of Fix 10 are the lemmas of Fixes
       4 and 6 under new names.  Fix 7: two tables that rename three constructors.
    7. Fix 8: order_from_generation and number_contains_predecessors are one statement, n < m
       gives n <= m.  The construction itself: iterating_the_unit_n_times_gives_n and
       the_construction_of_m_passes_through_every_n_not_above.
    8. Fix 9: has_common_function asks whether some component is a Role
       (has_common_function_iff_some_component_is_a_role); it does not ask for Rules or Elements
       (a_system_of_one_role_has_a_common_function).
    9. The two syntheses put the facts above side by side.  The reading: the file closes ten
       divergences between the Knowledge Base and the formalization.
    PRICE: all 46 statements are closed under the global context. *)
