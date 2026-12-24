(** * TopologicalDistinction.v — Topology as Distinction
    Elements: Topological vs trivial phases, boundary detection
    Roles:    Compare the parity flag of ChernNumber.v at two mass values
    Rules:    Different flags = different phases; checked for three pairs of m
    Status:   Stdlib
    STATUS: 7 Qed, 0 Admitted, 0 new axioms
    Author: Horsocrates | Date: March 2026
*)

From Stdlib Require Import QArith Qabs.
From Stdlib Require Import Lqa.
From Stdlib Require Import Bool.
From ToS Require Import stdlib.ChernNumber.
Open Scope Q_scope.

(* ================================================================== *)
(*  TOPOLOGICAL DISTINCTION                                            *)
(*  Two values of m are distinct iff their is_topological flags differ*)
(* ================================================================== *)

Definition phases_distinct (m1 m2 : Q) : bool :=
  negb (Bool.eqb (is_topological m1) (is_topological m2)).

(* m=1 (topological) vs m=5 (trivial): distinct *)
Lemma distinct_1_5 : phases_distinct 1 5 = true.
Proof. reflexivity. Qed.

(* m=1 vs m=3: both topological, not distinct *)
Lemma same_1_3 : phases_distinct 1 3 = false.
Proof. reflexivity. Qed.

(* m=-1 vs m=5: both trivial *)
Lemma same_n1_5 : phases_distinct (-(1)) 5 = false.
Proof. reflexivity. Qed.

(* ================================================================== *)
(*  BOUNDARY DETECTION                                                 *)
(*  has_boundary m1 m2: the two flags differ; the place is not located*)
(* ================================================================== *)

Definition has_boundary (m1 m2 : Q) : Prop :=
  is_topological m1 <> is_topological m2.

Lemma boundary_1_5 : has_boundary 1 5.
Proof.
  unfold has_boundary. simpl. discriminate.
Qed.

Lemma no_boundary_1_3 : ~ has_boundary 1 3.
Proof.
  unfold has_boundary. simpl. intro H. apply H. reflexivity.
Qed.

(* ================================================================== *)
(*  THE FLAG IS TWO-VALUED                                            *)
(*  is_topological m is a bool, so it is true or false for every m    *)
(*  (true of any function to bool; the type Distinction is not used)  *)
(* ================================================================== *)

Lemma classification_complete :
  forall m, is_topological m = true \/ is_topological m = false.
Proof.
  intro m. destruct (is_topological m); [left|right]; reflexivity.
Qed.

Theorem topological_is_distinction :
  (* Two example phases are distinguishable *)
  phases_distinct 1 5 = true /\
  (* Same-phase pairs are not *)
  phases_distinct 1 3 = false /\
  (* The flag is true or false for every m *)
  (forall m, is_topological m = true \/ is_topological m = false).
Proof.
  split; [exact distinct_1_5|].
  split; [exact same_1_3|].
  exact classification_complete.
Qed.
