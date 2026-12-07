(* L5_ResolutionGeneral.v *)
(* E/R/R: Elements = candidate lists, Roles = the bearer of the role (the first candidate),
   Rules = the bearer is the first candidate; the role is assigned exactly for a
   non-empty list; the order decides, not the set of candidates *)
(* A model on lists of numbers: the order is the order in which the list is given.
   Resolution over an arbitrary decidable total order: L5Resolution.v (l5_resolve_gen). *)
(* Standalone — only Stdlib imports *)
(* STATUS: 15 Qed, 0 Admitted, 0 axioms *)
(* Author: Horsocrates | Date: March 2026 *)

From Stdlib Require Import List.
From Stdlib Require Import Nat.
From Stdlib Require Import Arith.
From Stdlib Require Import Lia.
Import ListNotations.

(** * L5 Status Assignment: L5 order defines which position carries each role.
      The first position in L5 sequence is not "chosen" — it IS the role-bearer
      by virtue of L5 constituting the order. *)

Definition L5_resolve (candidates : list nat) : option nat :=
  match candidates with
  | [] => None
  | x :: _ => Some x
  end.

(** * Totality: non-empty list always resolves *)

Lemma L5_total : forall x xs,
  L5_resolve (x :: xs) = Some x.
Proof. intros. simpl. reflexivity. Qed.

(** The role is assigned exactly when the list is non-empty. *)
Lemma L5_defined_iff_nonempty : forall l : list nat,
  (exists x, L5_resolve l = Some x) <-> l <> [].
Proof.
  intro l. split.
  - intros [x H] Hnil. subst l. discriminate H.
  - intro Hne. destruct l as [| y ys].
    + exfalso. apply Hne. reflexivity.
    + exists y. reflexivity.
Qed.

(** * One bearer: the role goes to the candidate standing first, and to no other *)

Lemma L5_resolve_spec : forall (l : list nat) (x : nat),
  L5_resolve l = Some x <-> exists xs, l = x :: xs.
Proof.
  intros l x. split.
  - destruct l as [| y ys]; simpl; intro H.
    + discriminate H.
    + injection H as H. subst y. exists ys. reflexivity.
  - intros [xs H]. subst l. reflexivity.
Qed.

Lemma L5_bearer_unique : forall (l : list nat) (x y : nat),
  L5_resolve l = Some x -> L5_resolve l = Some y -> x = y.
Proof. intros l x y Hx Hy. rewrite Hx in Hy. injection Hy as Hy. exact Hy. Qed.

(** * The order decides, not the set of candidates: the same two candidates
      in the other order give the other bearer; the tail does not matter *)

Lemma L5_order_decides : forall x y : nat,
  x <> y -> L5_resolve [x; y] <> L5_resolve [y; x].
Proof. intros x y Hne H. simpl in H. injection H as H. exact (Hne H). Qed.

Lemma L5_tail_irrelevant : forall (x : nat) (xs ys : list nat),
  L5_resolve (x :: xs) = L5_resolve (x :: ys).
Proof. intros. reflexivity. Qed.

(** * Constructive: result is always an element of the list *)

Lemma L5_constructive : forall x xs,
  In (match L5_resolve (x :: xs) with Some v => v | None => x end) (x :: xs).
Proof. intros. simpl. left. reflexivity. Qed.

(** * Empty list: no resolution *)

Lemma L5_empty : L5_resolve [] = None.
Proof. reflexivity. Qed.

(** * Concrete examples *)

Lemma L5_example_1 : L5_resolve [3%nat; 1%nat; 4%nat] = Some 3%nat.
Proof. reflexivity. Qed.

Lemma L5_example_2 : L5_resolve [7%nat] = Some 7%nat.
Proof. reflexivity. Qed.

Lemma L5_example_3 : L5_resolve [5%nat; 5%nat] = Some 5%nat.
Proof. reflexivity. Qed.

(** * Nothing from the empty list: no candidate, no bearer *)

Lemma L5_nothing_from_empty : forall x : nat, L5_resolve [] <> Some x.
Proof. intros x H. discriminate H. Qed.

(** * A new first candidate takes the role (a special case of L5_total) *)

Lemma L5_prepend : forall y x xs,
  L5_resolve (y :: x :: xs) = Some y.
Proof. intros. reflexivity. Qed.

(** * A single candidate carries the role (a special case of L5_total) *)

Lemma L5_singleton_idem : forall x,
  L5_resolve [x] = Some x.
Proof. intros. reflexivity. Qed.

(** * The same statement as L5_total, kept under its former name *)

Lemma L5_resolve_cons : forall x l,
  L5_resolve (x :: l) = Some x.
Proof. intros. reflexivity. Qed.
