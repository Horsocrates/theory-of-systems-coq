(** * AsymmetricDistinction.v — Distinction is structurally asymmetric
    Elements: swap_distinction, mark/unmark, distinction_direction
    Roles:    co-constitution with structural asymmetry
    Rules:    asymmetry_inherent (D ≠ swap D for every D), way_back_is_excluded_middle (the canonical pair)
    Status:   Foundation File 5 of 9; what the formulas hold -- the closing note at the end of the file
    STATUS: 18 Qed, 1 Defined, 0 Admitted (classic stands only under the summary, through distinction_of)
    Author: Horsocrates | Date: March 2026
*)

From Stdlib Require Import QArith.
From Stdlib Require Import Qabs.
From Stdlib Require Import Lia.
From Stdlib Require Import List.
Import ListNotations.

From ToS Require Import foundation.Distinction.

(** ★★★ CO-CONSTITUTION AND STRUCTURAL ASYMMETRY ★★★  (the reading; what the formulas hold -- the closing note)

  A and ¬A are CO-CONSTITUTED by the act of distinction.
  Neither exists without the other:
  - A without ¬A = undetermined (indistinguishable from nothing)
  - ¬A without A = undefined (nothing to negate)

  The asymmetry is STRUCTURAL, not temporal:
  - ¬A is DEFINED as "not-A" (logical operation on A)
  - A depends on ¬A for determination, not definition
  - Definition-dependency > determination-dependency
  - D ≠ swap(D): the roles are not interchangeable (proved for every D, from the two fields of the record)

  The "mark" (1 vs 0) reflects this structural precedence:
  the marked side is the one through which the other is defined.

  Readings developed in other files (no statement about them here): matter/antimatter (η > 0) --
  MatterAsymmetry.v (removed on 2027-01-01); time (arrow) -- ArrowFromDistinction.v (removed on 2027-01-01); counting (1 before 0) -- CountingPresence.v. *)

(* ================================================================== *)
(*  ASYMMETRIC DISTINCTION                                            *)
(* ================================================================== *)

(** In distinction_of the positive side is the MARKED side: it is given first.
    The negative side is DERIVED: defined as ~positive. *)

(** Key insight: in distinction_of P, negative = ~P.
    The negative is literally defined IN TERMS OF the positive. *)

Theorem negative_depends_on_positive : forall P : Prop,
  negative (distinction_of P) = (~P).
Proof. reflexivity. Qed.

Theorem positive_is_given : forall P : Prop,
  positive (distinction_of P) = P.
Proof. reflexivity. Qed.

(** Reading: ¬A is defined through A (not vice versa) -- structural precedence, not temporal
    priority.  The formula: from A the negation of ¬A follows freely; the way back, from the
    negation of ¬A to A, is open where A is decided.  For every A at once the way back is
    exactly the excluded middle: way_back_is_excluded_middle (closing section). *)
Theorem negation_presupposes_affirmation : forall (A : Prop),
  (A -> ~ ~ A) /\ (A \/ ~ A -> ~ ~ A -> A).
Proof. intros A. split; [intros a na; exact (na a) | intros [a | na] nna; [exact a | exfalso; exact (nna na)]]. Qed.

(** Asymmetry: the roles of positive and negative are NOT interchangeable.
    Swapping them gives a DIFFERENT distinction. *)

Definition swap_distinction (D : Distinction) : Distinction.
Proof.
  exact (mkDistinction (negative D) (positive D)
    (fun H => exclusive D (conj (proj2 H) (proj1 H)))
    (match exhaustive D with
     | or_introl p => or_intror p
     | or_intror n => or_introl n
     end)).
Defined.

(** Swapping changes the positive side *)
Theorem swap_changes_positive : forall P : Prop,
  positive (swap_distinction (distinction_of P)) = (~P).
Proof. reflexivity. Qed.

(** Swapping is an involution *)
Theorem swap_involution_positive : forall D : Distinction,
  positive (swap_distinction (swap_distinction D)) = positive D.
Proof. reflexivity. Qed.

Theorem swap_involution_negative : forall D : Distinction,
  negative (swap_distinction (swap_distinction D)) = negative D.
Proof. reflexivity. Qed.

(** ★ ASYMMETRY: a Distinction is NOT the same as its swap.
    The positive of D is the negative of swap(D). *)
Theorem distinction_asymmetric : forall P : Prop,
  positive (distinction_of P) <> positive (swap_distinction (distinction_of P)).
Proof.
  (* The statement is P <> ~P, and it needs no axiom (audit of Part II of
     the Mathematics volume, 2026-11-13; before that the proof went through
     classic P): from P = ~P one gets ~P — if P, then ~P by the equality —
     and then P by the same equality. *)
  intro P. change (P <> ~ P). intro H.
  assert (np : ~ P).
  { intro p. assert (np : ~ P) by (rewrite <- H; exact p). exact (np p). }
  apply np. rewrite H. exact np.
Qed.

(** The general form — for ANY distinction, not only the canonical one:
    swapping the sides changes the positive side. It follows from the two
    rules of the record, exclusive and exhaustive. *)
Theorem swap_changes_positive_of_any : forall D : Distinction,
  positive D <> positive (swap_distinction D).
Proof.
  intros D H. change (positive D = negative D) in H.
  destruct (exhaustive D) as [p | n].
  - apply (exclusive D). split; [exact p | rewrite <- H; exact p].
  - apply (exclusive D). split; [rewrite H; exact n | exact n].
Qed.

(* ================================================================== *)
(*  MARKED vs UNMARKED: 1 vs 0                                       *)
(* ================================================================== *)

(** Reading: the marked side maps to 1, the unmarked to 0 -- the origin of binary.  In the formulas the
    two values are assigned by definition (the arguments are not read); the roles: DistinctionSideRole.v. *)

Definition mark (D : Distinction) (holds_positive : positive D) : nat := 1.
Definition unmark (D : Distinction) (holds_negative : negative D) : nat := 0.

(** 0 < 1; the premises p and n never hold together (DistinctionSideRole.v, mark_unmark_premises_incompatible) *)
Theorem marked_greater_than_unmarked : forall D p n,
  (unmark D n < mark D p)%nat.
Proof. intros. unfold mark, unmark. lia. Qed.

(** ★ Reading: 1 PRECEDES 0 in the order of distinction.
    "Something" (1, marked) is prior to "nothing" (0, unmarked) -- not the
    usual ordering of numbers (0 < 1) but the DISTINCTION ordering.  In the
    formulas this order is RECORDED as the pair below, not derived. *)

Definition distinction_order := (1%nat, 0%nat).  (* marked first, unmarked second *)

Theorem one_precedes_zero_in_distinction :
  fst distinction_order = 1%nat /\ snd distinction_order = 0%nat.
Proof. split; reflexivity. Qed.

(** (December 2026: the lemma positive_has_content stood here.  Its formula,
    `positive D -> exists witness : positive D, True`, holds of any proposition,
    the negative side included, and compares nothing; nothing used it.  What
    tells the sides apart: way_back_is_excluded_middle, closing section.) *)

(** When the positive side holds the negative does not: the field `exclusive` curried (= L4_self_grounding) *)
Theorem negative_vacuous_when_positive : forall D : Distinction,
  positive D -> (negative D -> False).
Proof. intros D Hp Hn. exact (exclusive D (conj Hp Hn)). Qed.

(* ================================================================== *)
(*  STRUCTURAL CONSEQUENCES                                           *)
(* ================================================================== *)

(** ★ Reading: from asymmetry there is a natural orientation, from marked to unmarked.
    In the formulas the direction of D is another name of its positive side. *)

Definition distinction_direction (D : Distinction) : Prop :=
  positive D.  (** The direction points to the marked side *)

(** Orientation is stable under a double swap and is changed by a single one *)
Theorem direction_stable : forall D : Distinction,
  distinction_direction (swap_distinction (swap_distinction D)) = distinction_direction D /\ distinction_direction (swap_distinction D) <> distinction_direction D.
Proof. intro D. split; [reflexivity | intro E; exact (swap_changes_positive_of_any D (eq_sym E))]. Qed.

(** Orientation is reversed by swap (the same fact as swap_changes_positive) *)
Theorem direction_reversed_by_swap : forall P : Prop,
  distinction_direction (swap_distinction (distinction_of P)) = (~P).
Proof. reflexivity. Qed.

(** ★ Reading: the asymmetry generates an ARROW.  No order relation is a formula of this file;
    the arrow as formulas: ArrowFromDistinction.v (removed on 2027-01-01), L5_Arrow.v. *)

(** `before` and `after` are other names of the two sides; the two theorems below are the two fields *)
Definition before (D : Distinction) : Prop := positive D.
Definition after (D : Distinction) : Prop := negative D.

Theorem before_after_exclusive : forall D : Distinction,
  ~ (before D /\ after D).
Proof. intro D. unfold before, after. exact (exclusive D). Qed.

Theorem before_after_exhaustive : forall D : Distinction,
  before D \/ after D.
Proof. intro D. unfold before, after. exact (exhaustive D). Qed.

(** ★ Asymmetry is inherent, not imposed: NO distinction coincides with its mirror (from the two fields) *)
Theorem asymmetry_inherent : forall D : Distinction,
  swap_distinction D <> D /\
  positive D <> positive (swap_distinction D) /\
  negative D <> negative (swap_distinction D).
Proof. intro D. assert (H := swap_changes_positive_of_any D). split; [intro E; apply H; rewrite E; reflexivity | split; [exact H | intro E; apply H; exact (eq_sym E)]]. Qed.

(** ★ SUMMARY of five statements above (what each of them holds: the closing note) *)
Theorem asymmetric_distinction_summary :
  (* 1. Structural asymmetry: negative defined through positive *)
  (forall P, positive (distinction_of P) = P /\
             negative (distinction_of P) = ~P) /\
  (* 2. Distinction is asymmetric *)
  (forall P, positive (distinction_of P) <>
             positive (swap_distinction (distinction_of P))) /\
  (* 3. Swap is involution *)
  (forall D, positive (swap_distinction (swap_distinction D)) = positive D) /\
  (* 4. Before/after are exclusive and exhaustive *)
  (forall D, ~ (before D /\ after D) /\ (before D \/ after D)) /\
  (* 5. 0 < 1: the values of unmark and mark *)
  (forall D p n, (unmark D n < mark D p)%nat).
Proof.
  split; [|split; [|split; [|split]]].
  - intro P. split; reflexivity.
  - exact distinction_asymmetric.
  - intro D. reflexivity.
  - intro D. split; [exact (before_after_exclusive D) | exact (before_after_exhaustive D)].
  - intros D p n. exact (marked_greater_than_unmarked D p n).
Qed.

Definition asymmetric_distinction_theorem_count := 18%nat.

(* ================================================================== *)
(*  THE ASYMMETRY OF THE CANONICAL PAIR: THE WAY BACK COSTS L3        *)
(* ================================================================== *)

(** (December 2026.)  The record Distinction is symmetric in its sides:
    its two rules, exclusive and exhaustive, do not tell the sides apart,
    the mirror of a distinction is a distinction, and in a distinction
    each side is the negation of the other, without axioms
    (DistinctionCoDefinition.v, sides_codetermined).  What tells the
    sides apart is the way the canonical pair (P, ~P) is written:

      the negative side is the negation of the positive -- by
      definition, nothing is to be proved;

      the positive side is the negation of the negative -- P <-> ~ ~ P
      -- where P is decided; for every P at once this is exactly the
      excluded middle.

    The theorem uses no axiom: it names the price of the way back and
    does not pay it. *)
Theorem way_back_is_excluded_middle :
  (forall P : Prop, P <-> ~ ~ P) <-> (forall P : Prop, P \/ ~ P).
Proof.
  split.
  - intros back P. apply (proj2 (back (P \/ ~ P))).
    intro k. apply k. right. intro p. apply k. left. exact p.
  - intros em P. split.
    + intros p np. exact (np p).
    + intros nnp. destruct (em P) as [p | np]; [exact p | exfalso; exact (nnp np)].
Qed.

(* ================================================================== *)
(*  CLOSING NOTE: WHAT THE FORMULAS OF THIS FILE HOLD                 *)
(* ================================================================== *)

(** (The notes stand at the end so that the lines above keep their
    numbers: the tome cites them.)

    1. A distinction differs from its mirror, for every D:
       asymmetry_inherent, swap_changes_positive_of_any; for the
       canonical distinction -- distinction_asymmetric (P <> ~P).  The
       proofs stand on the two fields of the record.  It is the same
       fact as "the sides are different" (DistinctionCoDefinition.v,
       sides_distinct).

    2. "The negative is defined through the positive" holds of the
       constructor distinction_of, by its definition:
       negative_depends_on_positive, positive_is_given.  The price of
       the way back: way_back_is_excluded_middle; point by point --
       negation_presupposes_affirmation.

    3. mark and unmark are the constants 1 and 0: they do not read their
       arguments.  marked_greater_than_unmarked is 0 < 1, and its two
       premises never hold together.  The values as values of roles, and
       "exactly one side holds": DistinctionSideRole.v.

    4. distinction_order is the pair (1, 0) written by hand;
       one_precedes_zero_in_distinction reads its components.  The order
       is recorded, not derived.

    5. before, after and distinction_direction are other names of the
       sides; before_after_exclusive and before_after_exhaustive are the
       two fields under these names.  No order relation and no arrow is
       a formula of this file.

    6. Matter and antimatter, time, counting: no statement here (the
       files are named in the block at the head of the file).

    PRICE (by Print Assumptions).  The compiler names the axiom classic
    under asymmetric_distinction_summary only (through distinction_of);
    every other statement of the file is closed under the global
    context.  Print Assumptions walks the proof, not the statement: five
    closed theorems (negative_depends_on_positive, positive_is_given,
    swap_changes_positive, distinction_asymmetric,
    direction_reversed_by_swap) name distinction_of in their statements,
    and distinction_of itself is built with classic (its field
    exhaustive).  swap_changes_positive_of_any states the asymmetry for
    an arbitrary Distinction and does not name it. *)
