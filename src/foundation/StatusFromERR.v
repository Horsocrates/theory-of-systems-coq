(** * StatusFromERR.v — Status Machine: L5-resolution assigns PrimaryMax
    Elements: compare_entities, find_primary, assign_all_statuses
    Roles:    PrimaryMax = the entity whose id equals the id of the selected one (the reading: L5)
    Rules:    weight comparison + legacy_idx tie-breaking (the reading: L5-Resolution)
    STATUS:   17 Qed, 0 Admitted, 0 new axioms
    Author:   Horsocrates | Date: April 2026

    THE STATUS MACHINE:
    Given N entities with weights: find the ONE PrimaryMax.

    Step 1: Filter to valid entities (gate_valid = true)
    Step 2: Find maximum weight among valid
    Step 3: If tie: L5-Resolution = leftmost (minimum legacy_idx)
    Step 4: Winner = PrimaryMax. Equal weight = SecondaryMax. Rest = Candidate.

    THREE INVARIANTS (what each formula holds: the closing note at the end):
    1. Uniqueness: at most one PrimaryMax — with distinct ids (the last section)
    2. Stability: Invalid cannot become PrimaryMax
    3. Zero-Gate Law: gate=0 → status Invalid (gate=0 → weight=0: ERRProcess.v)

    Written after regulus/core/status_machine.py (the correspondence is not in the formulas).
*)

From Stdlib Require Import QArith Lia ZArith List PeanoNat Bool.
From Stdlib Require Import Lqa.
Import ListNotations.
Open Scope Q_scope.

From ToS Require Import foundation.ERRProcess.

(* ================================================================ *)
(*  COMPARISON: weight then legacy_idx (L5-Resolution)               *)
(* ================================================================ *)

(** Compare two entities: higher weight wins. On tie: lower legacy_idx wins. *)
Definition compare_entities (e1 e2 : ERREntity) : bool :=
  if (ent_weight e2 <? ent_weight e1)%nat then true    (* e1 heavier → e1 wins *)
  else if (ent_weight e1 <? ent_weight e2)%nat then false (* e2 heavier → e2 wins *)
  else (ent_legacy_idx e1 <=? ent_legacy_idx e2)%nat.    (* tie → earlier wins (L5) *)

(* ================================================================ *)
(*  FIND PRIMARY: fold over list with comparison                     *)
(* ================================================================ *)

(** Find entity with maximum weight, L5-resolved *)
Fixpoint find_primary (entities : list ERREntity) : option ERREntity :=
  match entities with
  | nil => None
  | e :: rest =>
    match find_primary rest with
    | None => if gate_valid (ent_gate e) then Some e else None
    | Some best =>
      if gate_valid (ent_gate e) then
        if compare_entities e best then Some e else Some best
      else Some best
    end
  end.

(* ================================================================ *)
(*  ASSIGN STATUS TO ALL ENTITIES                                    *)
(* ================================================================ *)

Definition assign_status (e : ERREntity) (primary : option ERREntity) : Status :=
  if negb (gate_valid (ent_gate e)) then Invalid
  else match primary with
  | None => Candidate
  | Some p =>
    if (ent_id e =? ent_id p)%nat then PrimaryMax
    else if (ent_weight e =? ent_weight p)%nat then SecondaryMax
    else Candidate
  end.

(* ================================================================ *)
(*  CONCRETE EXAMPLE: 3 entities, one wins                           *)
(* ================================================================ *)

Definition entity_A := process_entity 0 0 valid_signals (mkRS 8 7 3).
Definition entity_B := process_entity 1 1 valid_signals (mkRS 5 3 2).
Definition entity_C := process_entity 2 2 invalid_signals (mkRS 10 9 5).

Definition test_entities : list ERREntity := entity_A :: entity_B :: entity_C :: nil.

(** A has weight 45, B has weight 28, C has weight 0 (invalid) *)
Lemma weight_A : ent_weight entity_A = 45%nat.
Proof. vm_compute. reflexivity. Qed.

Lemma weight_B : ent_weight entity_B = 28%nat.
Proof. vm_compute. reflexivity. Qed.

Lemma weight_C : ent_weight entity_C = 0%nat.
Proof. vm_compute. reflexivity. Qed.

(** A wins (highest valid weight) *)
Lemma primary_is_A :
  match find_primary test_entities with
  | Some p => ent_id p = 0%nat
  | None => False
  end.
Proof. vm_compute. reflexivity. Qed.

(** Status assignments *)
Lemma A_is_primary :
  assign_status entity_A (find_primary test_entities) = PrimaryMax.
Proof. vm_compute. reflexivity. Qed.

Lemma B_is_candidate :
  assign_status entity_B (find_primary test_entities) = Candidate.
Proof. vm_compute. reflexivity. Qed.

Lemma C_is_invalid :
  assign_status entity_C (find_primary test_entities) = Invalid.
Proof. vm_compute. reflexivity. Qed.

(* ================================================================ *)
(*  INVARIANT 1: UNIQUENESS (at most one PrimaryMax)                 *)
(* ================================================================ *)

(** An entity with another id is not PrimaryMax (the two premises on the list are not used) *)
Theorem uniqueness : forall entities p,
  find_primary entities = Some p ->
  forall e, In e entities -> ent_id e <> ent_id p ->
    assign_status e (Some p) <> PrimaryMax.
Proof.
  intros entities p Hfind e Hin Hne.
  unfold assign_status.
  destruct (negb (gate_valid (ent_gate e))); [discriminate |].
  destruct (ent_id e =? ent_id p)%nat eqn:E.
  - apply Nat.eqb_eq in E. contradiction.
  - destruct (ent_weight e =? ent_weight p)%nat; discriminate.
Qed.

(* ================================================================ *)
(*  INVARIANT 2: STABILITY (Invalid cannot be PrimaryMax)            *)
(* ================================================================ *)

Theorem stability : forall e primary,
  gate_valid (ent_gate e) = false ->
  assign_status e primary <> PrimaryMax.
Proof.
  intros e primary Hgate.
  unfold assign_status. rewrite Hgate. simpl. discriminate.
Qed.

(* ================================================================ *)
(*  INVARIANT 3: A FAILED GATE GIVES THE STATUS Invalid              *)
(* ================================================================ *)

Theorem zero_gate_implies_invalid : forall e primary,
  gate_valid (ent_gate e) = false ->
  assign_status e primary = Invalid.
Proof.
  intros e primary Hgate.
  unfold assign_status. rewrite Hgate. simpl. reflexivity.
Qed.

(* ================================================================ *)
(*  SYNTHESIS                                                        *)
(* ================================================================ *)

Theorem status_from_err_synthesis :
  (* Entity A (valid, weight 45) is PrimaryMax *)
  assign_status entity_A (find_primary test_entities) = PrimaryMax /\
  (* Entity B (valid, weight 28) is Candidate *)
  assign_status entity_B (find_primary test_entities) = Candidate /\
  (* Entity C (invalid) is Invalid *)
  assign_status entity_C (find_primary test_entities) = Invalid /\
  (* stability: an entity with a failed gate is not PrimaryMax *)
  (forall e p, gate_valid (ent_gate e) = false ->
    assign_status e p <> PrimaryMax) /\
  (* the same premise gives the status Invalid *)
  (forall e p, gate_valid (ent_gate e) = false ->
    assign_status e p = Invalid).
Proof.
  split; [exact A_is_primary |
  split; [exact B_is_candidate |
  split; [exact C_is_invalid |
  split; [exact stability |
  exact zero_gate_implies_invalid]]]].
Qed.

(**
  BOOK REFERENCE:
  This file formalizes the STATUS MACHINE from regulus/core/status_machine.py.

  The chain (general theorems about find_primary: StructuralPath.v):
    ERRProcess.v:    Element(properties) → Rule(gate check) → weight
    StatusFromERR.v: weight comparison + L5-Resolution → Status(role)

  Three invariants MACHINE-VERIFIED:
  1. Uniqueness: with distinct ids exactly one admitted entity is PrimaryMax (the last section)
  2. Stability: Invalid → never PrimaryMax
  3. Zero-Gate: gate=0 → Invalid (the weight: ERRProcess.v)

  The reading: E/R/R IS NOT A STATIC TRIPLE.
  E/R/R IS THE PROCESS: properties → gate → weight → status.
  Rules DETERMINE Roles. Roles DISTINGUISH Elements.
  DERIVED, not postulated. COMPUTED, not classified.
*)

(* ================================================================ *)
(*  WHAT assign_status HOLDS                                        *)
(* ================================================================ *)

(** (December 2026.)  The status HistoricalMax is given by no branch of assign_status. *)
Theorem assign_status_gives_four_statuses_of_five :
  forall (e : ERREntity) (primary : option ERREntity),
  assign_status e primary <> HistoricalMax.
Proof.
  intros e primary. unfold assign_status.
  destruct (negb (gate_valid (ent_gate e))); [ discriminate | ].
  destruct primary as [p | ]; [ | discriminate ].
  destruct (ent_id e =? ent_id p)%nat; [ discriminate | ].
  destruct (ent_weight e =? ent_weight p)%nat; discriminate.
Qed.

(** SecondaryMax: an admitted entity with another id and the weight of the selected one. *)
Theorem an_admitted_entity_of_equal_weight_and_another_id_is_secondary :
  forall e p : ERREntity,
  gate_valid (ent_gate e) = true -> ent_id e <> ent_id p -> ent_weight e = ent_weight p ->
  assign_status e (Some p) = SecondaryMax.
Proof.
  intros e p Hg Hid Hw. unfold assign_status. rewrite Hg. simpl.
  destruct (ent_id e =? ent_id p)%nat eqn:E.
  - apply Nat.eqb_eq in E. contradiction.
  - rewrite Hw. rewrite Nat.eqb_refl. reflexivity.
Qed.

Lemma distinct_ids_make_the_id_decide_the_entity :
  forall (es : list ERREntity) (a b : ERREntity),
  NoDup (map ent_id es) -> In a es -> In b es -> ent_id a = ent_id b -> a = b.
Proof.
  induction es as [| x es IH]; intros a b Hnd Ha Hb Hid.
  - destruct Ha.
  - simpl in Hnd. inversion Hnd as [| y l Hnotin Hnd' ]; subst.
    destruct Ha as [Ha | Ha]; destruct Hb as [Hb | Hb].
    + subst. reflexivity.
    + subst a. exfalso. apply Hnotin. rewrite Hid. apply in_map. exact Hb.
    + subst b. exfalso. apply Hnotin. rewrite <- Hid. apply in_map. exact Ha.
    + apply IH; assumption.
Qed.

(** Uniqueness with its premise: in a list with distinct ids an admitted entity is PrimaryMax
    exactly when it is the selected one.  (That find_primary returns an admitted entity of the
    list: find_primary_spec in StructuralPath.v.) *)
Theorem with_distinct_ids_the_primary_status_singles_out_one_entity :
  forall (es : list ERREntity) (p e : ERREntity),
  NoDup (map ent_id es) -> In p es -> In e es -> gate_valid (ent_gate e) = true ->
  (assign_status e (Some p) = PrimaryMax <-> e = p).
Proof.
  intros es p e Hnd Hp He Hg. unfold assign_status. rewrite Hg. simpl. split.
  - destruct (ent_id e =? ent_id p)%nat eqn:E.
    + intros _. apply Nat.eqb_eq in E.
      apply (distinct_ids_make_the_id_decide_the_entity es e p Hnd He Hp E).
    + destruct (ent_weight e =? ent_weight p)%nat; discriminate.
  - intros ->. rewrite Nat.eqb_refl. reflexivity.
Qed.

(** Without that premise: two entities with one id and different creation indices are both
    PrimaryMax. *)
Theorem with_equal_ids_two_entities_are_primary :
  let e1 := process_entity 0 0 valid_signals (mkRS 8 7 3) in
  let e2 := process_entity 0 1 valid_signals (mkRS 5 3 2) in
  ent_legacy_idx e1 <> ent_legacy_idx e2
  /\ assign_status e1 (find_primary [e1; e2]) = PrimaryMax
  /\ assign_status e2 (find_primary [e1; e2]) = PrimaryMax.
Proof.
  cbv zeta. split; [ | split ]; vm_compute; [ discriminate | reflexivity | reflexivity ].
Qed.

(** The status reads the other entities: alone, entity_B is PrimaryMax; next to entity_A it is
    a Candidate. *)
Theorem the_status_of_an_entity_depends_on_the_other_entities :
  assign_status entity_B (find_primary [entity_B]) = PrimaryMax
  /\ assign_status entity_B (find_primary test_entities) = Candidate.
Proof. split; vm_compute; reflexivity. Qed.

(* ================================================================ *)
(*  CLOSING NOTE: WHAT THE FORMULAS OF THIS FILE HOLD               *)
(* ================================================================ *)

(** (Audit of foundation, second reading, step 45, December 2026.)
    1. compare_entities: the greater weight, on equal weights the smaller creation index.
       find_primary folds the list with it over the admitted entities; what it returns (an
       admitted entity of the list with the greatest weight, among the equal the earliest
       created) is proved in StructuralPath.v (find_primary_spec, find_primary_none,
       find_primary_exists).
    2. assign_status reads the gate of the entity, then the id and the weight of the selected
       one.  It gives four statuses of five (assign_status_gives_four_statuses_of_five);
       SecondaryMax: an_admitted_entity_of_equal_weight_and_another_id_is_secondary.
    3. uniqueness does not use its premises on the list and on find_primary: it says that an
       entity with another id is not PrimaryMax.  At most one — with distinct ids
       (with_distinct_ids_the_primary_status_singles_out_one_entity); with equal ids two
       entities are PrimaryMax (with_equal_ids_two_entities_are_primary).
    4. stability and zero_gate_implies_invalid have one premise, a failed gate; in the synthesis
       the conjunct marked Uniqueness was stability.  The weight under a failed gate:
       zero_gate_law in ERRProcess.v.
    5. The status of an entity reads the other entities of the list
       (the_status_of_an_entity_depends_on_the_other_entities).
    6. The reading: weight and creation index are the L5-Resolution; Rules determine Roles, Roles
       distinguish Elements; E/R/R is the process.  L5 is in no formula of this file; the
       correspondence with the Python file is not in the formulas.
    PRICE: all 17 statements are closed under the global context. *)
