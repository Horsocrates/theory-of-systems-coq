(** * MinkowskiFromDistinction.v — Sorting of event pairs next to the interval dt² - dx²
    Elements: IntervalType, classify_interval, minkowski_sign
    Roles:    Causal → timelike (>0), Spacelike → (<0), Lightlike (=0)
    Rules:    ds² = dt² - dx² is a definition; its link with causes is a horizon
    STATUS:   7 Qed, 0 Admitted, 0 new axioms
    Author:   Horsocrates | Date: March 2026

    TWO DEFINITIONS SIDE BY SIDE
    1. classify_interval sorts pairs of events by a list of causes:
       linked, unlinked, coinciding (one example of 3 events)
    2. minkowski_sign dt dx = dt² - dx² for natural dt, dx:
       dx = 0 < dt gives > 0, dt = 0 < dx gives < 0,
       dt = dx gives 0
    Intended reading: a causal order suggests a cone and a Lorentzian signature.

    NOT IN THE FILE: observers, dt and dx of an event, the value of c, metric, curvature.
    NOT PROVED: that the sorting agrees with the sign of dt² - dx².
*)

From Stdlib Require Import List Lia ZArith Bool PeanoNat.
Import ListNotations.

Definition Distinction := nat.
Definition CausalGraph := Distinction -> list Distinction.

Fixpoint is_ancestor (cg : CausalGraph) (e1 e2 : Distinction) (fuel : nat) : bool :=
  match fuel with
  | O => Nat.eqb e1 e2
  | S fuel' =>
    Nat.eqb e1 e2 ||
    existsb (fun p => is_ancestor cg e1 p fuel') (cg e2)
  end.

(* ================================================================== *)
(*  INTERVAL CLASSIFICATION                                            *)
(* ================================================================== *)

Inductive IntervalType : Set :=
  | Timelike
  | Spacelike_
  | Lightlike.

Definition classify_interval (cg : CausalGraph) (e1 e2 : Distinction) (fuel : nat)
  : IntervalType :=
  if Nat.eqb e1 e2 then Lightlike
  else if is_ancestor cg e1 e2 fuel || is_ancestor cg e2 e1 fuel
  then Timelike
  else Spacelike_.

(** Minkowski-type interval: ds² = dt² - dx² *)
Definition minkowski_sign (dt dx : nat) : Z :=
  (Z.of_nat (dt * dt) - Z.of_nat (dx * dx))%Z.

(** Concrete causal graph *)
Definition cg_ex (e : Distinction) : list Distinction :=
  match e with S (S (S O)) => [S O; S (S O)] | _ => [] end.

(* ================================================================== *)
(*  PROOFS                                                             *)
(* ================================================================== *)

(** 1→3 is timelike *)
Lemma timelike_example : classify_interval cg_ex 1 3 10 = Timelike.
Proof. simpl. reflexivity. Qed.

(** 1~2 is spacelike *)
Lemma spacelike_example : classify_interval cg_ex 1 2 10 = Spacelike_.
Proof. simpl. reflexivity. Qed.

(** The same event: put into the class Lightlike by definition *)
Lemma lightlike_example : classify_interval cg_ex 1 1 10 = Lightlike.
Proof. simpl. reflexivity. Qed.

(** Timelike: dt > 0, dx = 0 → ds² > 0 *)
Lemma timelike_positive : forall dt,
  (dt > 0)%nat -> (minkowski_sign dt 0 > 0)%Z.
Proof.
  intros dt Hdt. unfold minkowski_sign. simpl. lia.
Qed.

(** Spacelike: dt = 0, dx > 0 → ds² < 0 *)
Lemma spacelike_negative : forall dx,
  (dx > 0)%nat -> (minkowski_sign 0 dx < 0)%Z.
Proof.
  intros dx Hdx. unfold minkowski_sign. simpl. lia.
Qed.

(** Lightlike: dt = dx → ds² = 0 *)
Lemma lightlike_zero : forall d, minkowski_sign d d = 0%Z.
Proof.
  intros d. unfold minkowski_sign. lia.
Qed.

(* ================================================================== *)
(*  GRAND SYNTHESIS                                                    *)
(* ================================================================== *)

(** SUMMARY of the two definitions:
    three examples of the sorting and
    three signs of dt² - dx²
    (dx = 0, dt = 0, dt = dx).
    No implication between them is stated. *)
Theorem minkowski_from_distinction :
  classify_interval cg_ex 1 3 10 = Timelike /\
  classify_interval cg_ex 1 2 10 = Spacelike_ /\
  classify_interval cg_ex 1 1 10 = Lightlike /\
  (forall dt, (dt > 0)%nat -> (minkowski_sign dt 0 > 0)%Z) /\
  (forall dx, (dx > 0)%nat -> (minkowski_sign 0 dx < 0)%Z) /\
  (forall d, minkowski_sign d d = 0%Z).
Proof.
  split; [exact timelike_example |
  split; [exact spacelike_example |
  split; [exact lightlike_example |
  split; [exact timelike_positive |
  split; [exact spacelike_negative |
  exact lightlike_zero]]]]].
Qed.
