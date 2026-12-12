(** * GaugeLevelSeparation.v -- a table of three levels: the two ends mix, the middle does not
    Elements: DistinctionLevel, is_endpoint, participates_in_mixing
    Roles:    the middle level stands apart by the table; no energy is in the formulas
    Rules:    is_endpoint is a written-in table; mixing := is_endpoint (a definition)
    Status:   Foundation
    STATUS: 12 Qed, 0 Admitted, 0 new axioms; what the formulas hold: the closing note at the end
    Author: Horsocrates | Date: March 2026
*)

From Stdlib Require Import QArith Qabs Lia ZArith List.
From Stdlib Require Import Lqa.
Import ListNotations.
Open Scope Q_scope.

(* ================================================================== *)
(*  THREE LEVELS AND THE TABLE OF ENDPOINTS                            *)
(* ================================================================== *)

(** The reading (the groups are in no formula): three gauge groups, three levels of distinction:
    - Level0 (SU(2)): binary distinction, intrinsic, endpoint
    - Level1 (SU(3)): ternary distinction, intrinsic, intermediate
    - Level2 (U(1)):  reflexive distinction, geometric, endpoint *)

Inductive DistinctionLevel := Level0 | Level1 | Level2.

Definition is_endpoint (l : DistinctionLevel) : bool :=
  match l with Level0 => true | Level1 => false | Level2 => true end.

(** The rule of the reading: mixing occurs between the ENDPOINTS of the hierarchy.
    Level0 (intrinsic gauge) and Level2 (geometric/metric) mix.
    Level1 is intermediate.  In the formulas: participates_in_mixing := is_endpoint. *)

Definition participates_in_mixing (l : DistinctionLevel) : bool := is_endpoint l.

Definition all_levels : list DistinctionLevel := [Level0; Level1; Level2].

(* ================================================================== *)
(*  ENDPOINT PROPERTIES                                                *)
(* ================================================================== *)

Lemma SU2_endpoint : is_endpoint Level0 = true.
Proof. reflexivity. Qed.

Lemma SU3_not_endpoint : is_endpoint Level1 = false.
Proof. reflexivity. Qed.

Lemma U1_endpoint : is_endpoint Level2 = true.
Proof. reflexivity. Qed.

(* ================================================================== *)
(*  MIXING PARTICIPATION                                               *)
(* ================================================================== *)

Lemma SU2_mixes : participates_in_mixing Level0 = true.
Proof. reflexivity. Qed.

Lemma SU3_separated : participates_in_mixing Level1 = false.
Proof. reflexivity. Qed.

Lemma U1_mixes : participates_in_mixing Level2 = true.
Proof. reflexivity. Qed.

(** Exactly two of three levels participate in mixing *)
Lemma exactly_two_mix :
  length (filter (fun l => participates_in_mixing l) all_levels) = 2%nat.
Proof. reflexivity. Qed.

(* ================================================================== *)
(*  THE MIDDLE LEVEL: NO ENERGY IN THE FORMULAS                        *)
(* ================================================================== *)

(** The reading: level separation is structural (from the L5 hierarchy), not energy-dependent;
    confinement is energy-dependent (weakens at high energy: asymptotic freedom).
    In the formulas there is no energy: the statement below has a variable energy
    that its conclusion does not read (intros energy _).

    The statement is SU3_separated under a premise the proof drops; "energy scale" is a name. *)

Lemma separation_not_confinement :
  forall (energy : Q), energy > 0 ->
    participates_in_mixing Level1 = false.
Proof.
  intros energy _. reflexivity.
Qed.

(** Level1 is the only level of the table that does not mix *)
Lemma separation_is_structural :
  forall l : DistinctionLevel,
    participates_in_mixing l = false <-> l = Level1.
Proof.
  intro l. split.
  - destruct l; simpl; intro H; try discriminate. reflexivity.
  - intro H. subst. reflexivity.
Qed.

(** The facts of the table side by side *)
Theorem gauge_level_separation_synthesis :
  (* SU(2) and U(1) are endpoints that mix *)
  participates_in_mixing Level0 = true /\
  participates_in_mixing Level2 = true /\
  (* SU(3) is structurally separated *)
  participates_in_mixing Level1 = false /\
  (* Exactly two groups mix *)
  length (filter (fun l => participates_in_mixing l) all_levels) = 2%nat /\
  (* The same fact under a premise about a variable that is not read *)
  (forall e : Q, e > 0 -> participates_in_mixing Level1 = false).
Proof.
  split; [exact SU2_mixes|].
  split; [exact U1_mixes|].
  split; [exact SU3_separated|].
  split; [exact exactly_two_mix|].
  exact separation_not_confinement.
Qed.

(* ================================================================== *)
(*  WHAT THE TABLE STANDS ON                                          *)
(* ================================================================== *)

(** (December 2026.)  The position of a level in the hierarchy. *)
Definition level_position (l : DistinctionLevel) : nat :=
  match l with Level0 => 0%nat | Level1 => 1%nat | Level2 => 2%nat end.

(** With content: the table of endpoints is the first and the last position
    of the order of the three levels. *)
Theorem endpoint_iff_first_or_last : forall l : DistinctionLevel,
  is_endpoint l = true <->
  ((forall l', (level_position l <= level_position l')%nat) \/
   (forall l', (level_position l' <= level_position l)%nat)).
Proof.
  intro l. split.
  - destruct l; simpl; intro H; try discriminate H.
    + left. intro l'. destruct l'; simpl; lia.
    + right. intro l'. destruct l'; simpl; lia.
  - intros [H | H]; destruct l; try reflexivity.
    + specialize (H Level0). simpl in H. lia.
    + specialize (H Level2). simpl in H. lia.
Qed.

(** The premise about the energy is not read: the statement with it and the
    statement without it are the same. *)
Theorem separation_not_confinement_does_not_read_the_energy :
  (forall energy : Q, energy > 0 -> participates_in_mixing Level1 = false) <->
  participates_in_mixing Level1 = false.
Proof.
  split.
  - intro H. apply (H 1). reflexivity.
  - intros H energy _. exact H.
Qed.

(* ================================================================== *)
(*  CLOSING NOTE: WHAT THE FORMULAS OF THIS FILE HOLD                 *)
(* ================================================================== *)

(** (Audit of foundation, second reading, step 41, December 2026.)
    1. DistinctionLevel has three constructors.  is_endpoint is a
       written-in table: true, false, true.
       It is the first and the last position of the order of the three
       levels (endpoint_iff_first_or_last).
    2. participates_in_mixing := is_endpoint is a definition: that mixing
       occurs between the ends of the hierarchy is the rule of the
       reading, written in as this definition.
    3. The gauge groups SU(2), SU(3), U(1) are in the comments and in the
       names of the lemmas; no group is in a formula.  The order SU(2),
       SU(3), U(1) is that of the depths of NestedDistinction.v (the role
       counts 2, 3, 1; the map to the groups is a posit there).  These are
       not the levels of LevelStructure.v, where U(1) is put at
       Level0_Pointwise: two tables under one word.
    4. separation_not_confinement: the variable energy is not read
       (separation_not_confinement_does_not_read_the_energy);
       the statement is SU3_separated.  Energy, confinement and
       asymptotic freedom are in no formula.
    5. separation_is_structural: Level1 is the only level of the table
       that does not mix -- a fact about the table.
    6. That level separation replaces confinement and that the L5
       hierarchy determines which groups mix is the reading of the
       header and of the comments.
    PRICE: all 12 statements are closed under the global context. *)
