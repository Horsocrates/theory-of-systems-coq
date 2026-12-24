(** * ProcessDerivationScale.v — Two Scales of Derivation Strength as a ToS System

    Elements: DerivationStrength (five grades), IFStrength (three kinds of
              condition), DerivationRecord
    Roles:    meta-level analysis, honest assessment
    Rules:    classify each result by derivation strength; the grades are
              linearly ordered by strength_rank
    Status:   the two scales, the order of the grades and counting over a
              list of records; no result is classified in this file

    The scales are instruments. A ledger that applies them to particular
    results imports this file; this file imports no ledger.

    STATUS: 6 Qed, 0 Admitted, 0 axioms
    Author: Horsocrates | Date: December 2026
*)

From Stdlib Require Import PeanoNat Lia List.
Import ListNotations.

(* ================================================================== *)
(*  Part I: the scale of derivation strength                          *)
(* ================================================================== *)

Inductive DerivationStrength :=
  | FullyDerived      (* follows from P1-P4 alone, no choices *)
  | DerivedWithInput   (* derived given a parameter choice *)
  | Constrained        (* P1-P4 constrain to finite options *)
  | ConsistentWith     (* compatible with P1-P4 but not forced *)
  | ExternalInput.     (* postulated, not derived *)

(** The order of the grades: a larger rank is a stronger derivation. *)
Definition strength_rank (s : DerivationStrength) : nat :=
  match s with
  | FullyDerived => 4
  | DerivedWithInput => 3
  | Constrained => 2
  | ConsistentWith => 1
  | ExternalInput => 0
  end.

Lemma fully_derived_is_strongest : forall s,
  strength_rank s <= strength_rank FullyDerived.
Proof. intros []; simpl; lia. Qed.

Lemma external_input_is_weakest : forall s,
  strength_rank ExternalInput <= strength_rank s.
Proof. intros []; simpl; lia. Qed.

(** Different grades have different ranks: the order is linear. *)
Lemma strength_rank_injective : forall a b,
  strength_rank a = strength_rank b -> a = b.
Proof. intros [] []; simpl; intro H; try reflexivity; discriminate. Qed.

(** Only FullyDerived reaches the top rank. *)
Lemma top_rank_is_fully_derived : forall s,
  strength_rank FullyDerived <= strength_rank s -> s = FullyDerived.
Proof. intros []; simpl; intro H; try reflexivity; lia. Qed.

(* ================================================================== *)
(*  Part II: the scale of IF-conditions and the derivation record     *)
(* ================================================================== *)

(** Each derivation has an IF-condition with a certain strength *)
Inductive IFStrength :=
  | Forced    (* follows from P1-P4 alone, no choice *)
  | Natural   (* the simplest/generic case, not forced *)
  | Chosen.   (* specific choice among multiple options *)

(** Each derivation: result, IF-condition, derivation strength *)
Record DerivationRecord := mkDerRec {
  dr_result : nat;
  dr_if_strength : IFStrength;
  dr_derivation_strength : DerivationStrength
}.

(** IF-strength decidability *)
Definition if_strength_eqb (a b : IFStrength) : bool :=
  match a, b with
  | Forced, Forced => true
  | Natural, Natural => true
  | Chosen, Chosen => true
  | _, _ => false
  end.

Lemma if_strength_eqb_correct : forall a b,
  if_strength_eqb a b = true <-> a = b.
Proof.
  intros [| |] [| |]; simpl; split; intros H; try reflexivity; try discriminate.
Qed.

(* ================================================================== *)
(*  Part III: counting records of one kind                            *)
(* ================================================================== *)

Definition count_if_strength (s : IFStrength) (l : list DerivationRecord) : nat :=
  length (filter (fun d => if_strength_eqb (dr_if_strength d) s) l).

(** The three kinds split any list of records: every record is counted
    exactly once. *)
Theorem count_if_strength_partition : forall l,
  count_if_strength Forced l + count_if_strength Natural l
    + count_if_strength Chosen l = length l.
Proof.
  induction l as [| d l IH]; [reflexivity |].
  unfold count_if_strength in *. simpl.
  destruct (dr_if_strength d); simpl; lia.
Qed.
