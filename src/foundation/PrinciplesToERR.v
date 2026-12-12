(** * PrinciplesToERR.v — Architecture: principles <-> E/R/R, E/R/R self-well-formedness,
      Distinction typed by E/R/R at its own level  (F-2, F-3, F-4)

    Только СВЯЗУЮЩИЕ теоремы поверх уже доказанного; ЯДРО НЕ ТРОГАЕТСЯ. Итоговая заметка — в конце.

    ===== F-3: E/R/R, применённая к себе — само-ПРИМЕНЕНИЕ, не само-ЧЛЕНСТВО =====
    Граница: само-ЧЛЕНСТВО (x e x; level(S) < level(S)) запрещено P1 (Рассел/лжец);
    само-ПРИМЕНЕНИЕ (критерий E/R/R применён к описанию СВОЕЙ триады) — благое, ибо
    СТРАТИФИЦИРОВАНО: схема (мета) организует своё-описание (объект уровнем ниже),
    уровни сохранены. E/R/R само-применима И P1-СОВМЕСТИМА (не исключение, а соблюдение).
    Различитель — no_self_reference: у Рассела ребро i->i (членство) -> ill-formed;
    у E/R/R его нет -> well-formed. err_self_well_formed = булева проверка таблицы из трёх
    узлов; стратификация и уровни формулой — ERRStratification.v (итоговая заметка, п. 2).

    ===== F-2: P1-P4 <-> E/R/R — СООТВЕТСТВИЕ, не вывод =====
    Чтение текста: E/R/R и принципы — два параллельных следствия законов; «принципы -> E/R/R»
    = СООТВЕТСТВИЕ (P1 <-> no_self_reference; L5-иерархия <-> rules_above_elements), а НЕ
    строгий вывод E/R/R из принципов. Не подделываем энтейлмент, которого нет. Формулой
    здесь: P1 и проверка таблицы — рядом; P1 как лемма — в конце файла (итоговая заметка, п. 3).

    ===== F-4: Distinction типизируется E/R/R на СВОЁМ уровне (вариант B) =====
    Distinction (генеративный АКТ границы; positive/negative=Roles, exclusive/exhaustive=
    Rules, стороны=Elements) ПЕРВИЧНЕЕ, чем System L (организованный ПРОДУКТ, параметризован
    Level, который derived). Втиснуть Distinction в System L (вариант A) = ИНВЕРСИЯ уровней
    (основание как продукт) — категориальная ошибка семейства P4. Поэтому B: типизируем
    Distinction его РОДНЫМ E/R/R на его уровне (well-formed), НЕ embed как System L.

    STATUS: 12 Qed, 0 Admitted, 0 axioms (Print Assumptions: Closed under the global context)
    Author: Horsocrates | Date: May 2026
*)

From Stdlib Require Import Bool PeanoNat.
From ToS Require Import TheoryOfSystems_Core_ERR.
From ToS Require Import foundation.Distinction.
From ToS Require Import foundation.PrinciplesFromLaws.
From ToS Require Import foundation.ERRWellFormedness.

(* ===================================================================== *)
(*  F-3: E/R/R as a system passes its OWN well-formedness criterion       *)
(* ===================================================================== *)

(** E/R/R's own triad, as an ERRSystem: three components — the Element-, Role-,
    Rule-category themselves — with the generative order Rule -> Role -> Element
    (strictly downward, NO self-reference). *)
Definition err_meta_system : ERRSystem := mkERRSys 3
  (fun i => match i with
            | 0%nat => Cat_Element
            | 1%nat => Cat_Role
            | _     => Cat_Rule
            end)
  (fun i j => (Nat.eqb i 2 && Nat.eqb j 1) || (Nat.eqb i 1 && Nat.eqb j 0)).

Theorem err_self_well_formed : is_well_formed err_meta_system = true.
Proof. vm_compute. reflexivity. Qed.

(** Two computed values: the three-row table passes the criterion; Russell's
    table, with the reference 0 -> 0 written in, does not.  The property that
    separates the two kinds is stratification: ERRStratification.v. *)
Theorem self_application_not_self_membership :
  is_well_formed err_meta_system = true /\ is_well_formed russell_system = false.
Proof. split; [ exact err_self_well_formed | exact russell_ill_formed ]. Qed.

(** The three-row table has a row of each category (read back from its definition). *)
Theorem err_meta_has_all_three : exists i j k,
  errs_category err_meta_system i = Cat_Element /\
  errs_category err_meta_system j = Cat_Role /\
  errs_category err_meta_system k = Cat_Rule.
Proof. exists 0%nat, 1%nat, 2%nat. vm_compute. auto. Qed.

(* ===================================================================== *)
(*  F-2: principles <-> E/R/R  (correspondence, not derivation)           *)
(* ===================================================================== *)

(** Three facts side by side: no level is below itself (P1); the three-row
    table has no self-reference; the table passes the criterion (the second
    follows from the third: well_formed_no_self_ref).  No conjunct is derived
    from P1 in this proof; P1 as the lemma: P1_gives_criterion_conditions, below. *)
Theorem principles_err_correspondence :
  (forall l : Level, ~ (l << l)) /\
  no_self_reference err_meta_system = true /\
  is_well_formed err_meta_system = true.
Proof.
  split; [| split].
  - exact P1_no_self_membership.
  - vm_compute. reflexivity.
  - exact err_self_well_formed.
Qed.

(* ===================================================================== *)
(*  F-4 (variant B): Distinction typed by E/R/R at its OWN level           *)
(*  (NOT embedded as System L — that would invert levels)                 *)
(* ===================================================================== *)

(** The native E/R/R triad of a Distinction: two actualized sides (Elements),
    positive/negative (Roles), exclusive/exhaustive (Rules), generative order
    Rule -> Role -> Element.  One table for all distinctions: it does not read D. *)
Definition distinction_meta_system : ERRSystem := mkERRSys 6
  (fun i => match i with
            | 0%nat | 1%nat => Cat_Element   (* the two sides, actualized *)
            | 2%nat | 3%nat => Cat_Role      (* positive / negative *)
            | _             => Cat_Rule      (* exclusive (L2) / exhaustive (L3) *)
            end)
  (fun i j =>
     ((Nat.eqb i 4 || Nat.eqb i 5) && (Nat.eqb j 2 || Nat.eqb j 3))
     || ((Nat.eqb i 2 || Nat.eqb i 3) && (Nat.eqb j 0 || Nat.eqb j 1))).

Theorem distinction_err_well_formed : is_well_formed distinction_meta_system = true.
Proof. vm_compute. reflexivity. Qed.

(** What the components of the table stand for in a GIVEN distinction:
    0, 1 — its two sides; 4, 5 — its two rules; 2, 3 — the two positions
    (a role carries no proposition of its own). *)
Definition distinction_content (D : Distinction) (i : nat) : Prop :=
  match i with
  | 0%nat => Distinction.positive D
  | 1%nat => negative D
  | 4%nat => ~ (Distinction.positive D /\ negative D)
  | 5%nat => Distinction.positive D \/ negative D
  | _ => True
  end.

(** For every distinction D: the table is well-formed (this conjunct does not
    read D); rows 0 and 1 stand for the two sides of D (by the definition of
    distinction_content); every Rule row is a statement that holds of D -- its
    two fields, exclusive and exhaustive. (2026-11-13: the former statement,
       forall _ : Distinction, is_well_formed distinction_meta_system = true,
    did not mention its bound variable and repeated
    distinction_err_well_formed.) *)
Theorem every_distinction_err_well_formed : forall D : Distinction,
  is_well_formed distinction_meta_system = true /\
  (distinction_content D 0 = Distinction.positive D /\
   distinction_content D 1 = negative D) /\
  (forall i : nat,
     errs_category distinction_meta_system i = Cat_Rule ->
     distinction_content D i).
Proof.
  intro D. split; [exact distinction_err_well_formed | split; [split; reflexivity |]].
  intros i Hc.
  destruct i as [|[|[|[|[|[|i]]]]]]; simpl in *; try discriminate Hc.
  - exact (exclusive D).
  - exact (exhaustive D).
  - exact I.
Qed.

Theorem distinction_has_all_three : exists i j k,
  errs_category distinction_meta_system i = Cat_Element /\
  errs_category distinction_meta_system j = Cat_Role /\
  errs_category distinction_meta_system k = Cat_Rule.
Proof. exists 0%nat, 2%nat, 4%nat. vm_compute. auto. Qed.

Print Assumptions principles_err_correspondence.
Print Assumptions distinction_err_well_formed.

(* ===================================================================== *)
(*  F-2: P1 AS THE LEMMA (December 2026)                                  *)
(* ===================================================================== *)

From Stdlib Require Import Lia.

(** The references of a table descend along lvl when every reference between
    its rows goes strictly down in the level that lvl gives to the category
    of the row. *)
Definition references_descend (lvl : ERRCategory -> Level) (S : ERRSystem) : Prop :=
  forall i j : nat,
    (i < errs_n_components S)%nat -> (j < errs_n_components S)%nat ->
    errs_references S i j = true ->
    lvl (errs_category S j) << lvl (errs_category S i).

(** From P1: in such a table no row refers to itself and no Rule refers to a
    Rule.  These are the two conditions of the criterion (is_well_formed_spec,
    ERRStratification.v).  The same argument with ranks in nat instead of
    levels: stratified_well_formed (ERRStratification.v). *)
Theorem P1_gives_criterion_conditions :
  forall (lvl : ERRCategory -> Level) (S : ERRSystem),
    references_descend lvl S ->
    (forall i : nat, (i < errs_n_components S)%nat -> errs_references S i i = false) /\
    (forall i j : nat,
       (i < errs_n_components S)%nat -> (j < errs_n_components S)%nat ->
       errs_category S i = Cat_Rule -> errs_category S j = Cat_Rule ->
       errs_references S i j = false).
Proof.
  intros lvl S H. split.
  - intros i Hi. destruct (errs_references S i i) eqn:E; [| reflexivity].
    exfalso. exact (P1_no_self_membership _ (H i i Hi Hi E)).
  - intros i j Hi Hj Hci Hcj. destruct (errs_references S i j) eqn:E; [| reflexivity].
    exfalso. specialize (H i j Hi Hj E). rewrite Hci, Hcj in H.
    exact (P1_no_self_membership _ H).
Qed.

(** The references of the three-row table descend along lvl exactly when lvl
    puts Element below Role and Role below Rule. *)
Theorem err_meta_descends_iff :
  forall lvl : ERRCategory -> Level,
    references_descend lvl err_meta_system <->
    (lvl Cat_Element << lvl Cat_Role /\ lvl Cat_Role << lvl Cat_Rule).
Proof.
  intro lvl. split.
  - intro H. split.
    + apply (H 1%nat 0%nat); [simpl; lia | simpl; lia | reflexivity].
    + apply (H 2%nat 1%nat); [simpl; lia | simpl; lia | reflexivity].
  - intros [H1 H2] i j Hi Hj E.
    destruct i as [|[|[|i]]]; destruct j as [|[|[|j]]]; simpl in *;
      try discriminate E; assumption.
Qed.

(** The same for the six-row table of a distinction. *)
Theorem distinction_meta_descends_iff :
  forall lvl : ERRCategory -> Level,
    references_descend lvl distinction_meta_system <->
    (lvl Cat_Element << lvl Cat_Role /\ lvl Cat_Role << lvl Cat_Rule).
Proof.
  intro lvl. split.
  - intro H. split.
    + apply (H 2%nat 0%nat); [simpl; lia | simpl; lia | reflexivity].
    + apply (H 4%nat 2%nat); [simpl; lia | simpl; lia | reflexivity].
  - intros [H1 H2] i j Hi Hj E.
    destruct i as [|[|[|[|[|[|i]]]]]]; destruct j as [|[|[|[|[|[|j]]]]]]; simpl in *;
      try discriminate E; try assumption; lia.
Qed.

(** The condition is met in the type Level: the three levels L1 << L2 << L3. *)
Theorem triad_tables_descend_along_some_levels :
  exists lvl : ERRCategory -> Level,
    references_descend lvl err_meta_system /\
    references_descend lvl distinction_meta_system.
Proof.
  exists (fun c => match c with Cat_Element => L1 | Cat_Role => L2 | Cat_Rule => L3 end).
  split; [apply err_meta_descends_iff | apply distinction_meta_descends_iff];
    (split; [exact L1_lt_L2 | exact L2_lt_L3]).
Qed.

(** Russell's table: its references descend along no assignment of levels. *)
Theorem russell_descends_along_no_levels :
  forall lvl : ERRCategory -> Level, ~ references_descend lvl russell_system.
Proof.
  intros lvl H.
  destruct (P1_gives_criterion_conditions lvl russell_system H) as [Hs _].
  assert (H0 : (0 < errs_n_components russell_system)%nat) by (simpl; lia).
  specialize (Hs 0%nat H0). simpl in Hs. discriminate Hs.
Qed.

Print Assumptions P1_gives_criterion_conditions.
Print Assumptions russell_descends_along_no_levels.

(* ===================================================================== *)
(*  CLOSING NOTE: WHAT THE FORMULAS OF THIS FILE HOLD                     *)
(* ===================================================================== *)

(** (December 2026.  The note stands at the end so that the lines above
    keep their numbers.)

    1. The two tables.  err_meta_system (three rows) and
       distinction_meta_system (six rows) are written by hand after the
       analysis of the text.  err_self_well_formed and
       distinction_err_well_formed are computed values of the boolean
       criterion is_well_formed on them; err_meta_has_all_three and
       distinction_has_all_three read the categories back from the
       definitions.

    2. Self-application and self-membership (F-3).
       self_application_not_self_membership holds two computed values:
       the three-row table passes the criterion, Russell's table does
       not.  Levels and stratification are not in these formulas.  The
       criterion itself accepts a mutual reference of two rows
       (two_cycle_well_formed, ERRStratification.v); the property that
       separates the two kinds is stratification -- every reference goes
       strictly down in rank, hence no reference cycle of any length:
       ERRStratification.v (stratified_no_reference_cycle,
       err_meta_stratified, self_application_vs_self_membership, and the
       nine-row table of E/R/R applied to itself,
       err_self_application_stratified).

    3. The correspondence (F-2).  principles_err_correspondence holds
       three facts side by side: no level is below itself; the three-row
       table has no self-reference; the table passes the criterion.  Of
       the four principles one, P1, is in the statements of the file;
       P2, P3, P4 and rules_above_elements are in none, and no law is a
       premise.  "Two parallel consequences of the laws" is the reading
       of the text.
       P1 as the lemma: P1_gives_criterion_conditions -- a table whose
       references go strictly down in the level of the category has no
       self-reference and no reference of a Rule to a Rule.  For the two
       tables of this file "the references descend" is exactly
       "Element below Role and Role below Rule" (err_meta_descends_iff,
       distinction_meta_descends_iff); the three levels L1 << L2 << L3
       meet the condition (triad_tables_descend_along_some_levels); the
       references of Russell's table descend along no levels
       (russell_descends_along_no_levels).  This is a derivation of two
       properties of a table from P1 and a premise about its references,
       not a derivation of the triad from the principles.  The same
       argument with ranks in nat: ERRStratification.v.
       Where the derivations from the laws stand: P1 from L1 and L5 as
       premises -- PrinciplesFromLawsDerived.v (P1_from_L1_and_L5); the
       triad of one act of distinction, read off its record --
       ERRFromDistinction.v (distinction_gives_ERR).

    4. Distinction typed at its own level (F-4).  The six-row table is
       one for all distinctions.  every_distinction_err_well_formed says
       of a given D what its two fields say (exclusive, exhaustive); the
       link between the rows and D is the definition distinction_content.
       The statement that reads D -- the roles listed without repetition,
       one element per role, exactly one role occupied -- is
       distinction_gives_ERR (ERRFromDistinction.v).  That a distinction
       is not embedded as a System L is a decision of the text (the
       header, F-4), not a theorem of this file.

    PRICE (by Print Assumptions): every statement of the file is closed. *)
