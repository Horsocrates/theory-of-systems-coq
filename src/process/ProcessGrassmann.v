(** * ProcessGrassmann.v — Antisymmetric Algebra over Q

    Theory of Systems — Step 4 Phase 21: Fermions from E/R/R (File 3)

    Elements: GrassmannBasis, GrassmannElement, has_overlap, merge_sign
    Roles:    overlap of indices (nilpotency), sign of a merge (anticommutativity)
    Rules:    merge signs of [i],[j] and [j],[i] are opposite; [i] overlaps with itself
    Status:   complete

    Model in view: theta_i * theta_j = -theta_j * theta_i
    In particular: theta_i * theta_i = 0 (nilpotent, read as Pauli exclusion)

    Over Q: elements are lists of coefficients with index lists. The product
    of elements and the Berezin integral are not defined in this file.

    STATUS: 15 Qed, 0 Admitted
    Author: Horsocrates | Date: March 2026
*)

From Stdlib Require Import QArith QArith.Qabs Lia ZArith.
From Stdlib Require Import Lqa.
From Stdlib Require Import List Bool.
Import ListNotations.

Open Scope Q_scope.

From ToS Require Import process.ProcessCore.
From ToS Require Import process.ProcessERRSymmetry.
From ToS Require Import process.ProcessERRFermion.

(* ================================================================== *)
(*  Part I: Grassmann Elements  (~6 lemmas)                           *)
(* ================================================================== *)

(** A Grassmann basis element: list of generator indices (order is not required) *)
Definition GrassmannBasis := list nat.

(** A Grassmann element: linear combination of basis elements *)
Record GrassmannElement := mkGrass {
  grass_terms : list (Q * GrassmannBasis);
}.

(** The zero element *)
Definition grass_zero : GrassmannElement := mkGrass [].

(** A single generator theta_i *)
Definition grass_gen (i : nat) : GrassmannElement :=
  mkGrass [(1, [i])].

(** A scalar *)
Definition grass_scalar (q : Q) : GrassmannElement :=
  mkGrass [(q, [])].

(** Number of terms *)
Definition grass_nterms (g : GrassmannElement) : nat :=
  length (grass_terms g).

(** Zero has no terms *)
Lemma grass_zero_nterms : grass_nterms grass_zero = 0%nat.
Proof. reflexivity. Qed.

(** Generator has one term *)
Lemma grass_gen_nterms : forall i, grass_nterms (grass_gen i) = 1%nat.
Proof. intros. reflexivity. Qed.

(** Scalar has one term *)
Lemma grass_scalar_nterms : forall q, grass_nterms (grass_scalar q) = 1%nat.
Proof. intros. reflexivity. Qed.

(* ================================================================== *)
(*  Part II: Overlap and Nilpotency  (~6 lemmas)                      *)
(* ================================================================== *)

(** Check if two basis elements share an index *)
Definition has_overlap (I J : GrassmannBasis) : bool :=
  existsb (fun i => existsb (Nat.eqb i) J) I.

(** Self-overlap: [i] and [i] always overlap *)
Lemma self_overlap : forall i,
  has_overlap [i] [i] = true.
Proof.
  intros i. unfold has_overlap. simpl.
  rewrite Nat.eqb_refl. simpl. reflexivity.
Qed.

(** Empty has no overlap with anything *)
Lemma empty_no_overlap : forall J,
  has_overlap [] J = false.
Proof.
  intros. reflexivity.
Qed.

(** Distinct singletons don't overlap *)
Lemma distinct_no_overlap : forall i j,
  (i <> j)%nat ->
  has_overlap [i] [j] = false.
Proof.
  intros i j Hne.
  unfold has_overlap. simpl.
  assert (H : Nat.eqb i j = false).
  { apply Nat.eqb_neq. exact Hne. }
  rewrite H. simpl. reflexivity.
Qed.

(** Overlap of [i] with itself is detected (reading: theta_i wedge theta_i = 0) *)
Theorem wedge_nilpotent : forall i,
  has_overlap [i] [i] = true.
Proof. apply self_overlap. Qed.

(** The same overlap fact; reading: Pauli exclusion in algebraic form *)
Theorem singleton_self_overlap_again :
  (* Reading: theta_i ^ theta_i = 0 *)
  (* = "two identical fermions at same site -> zero" *)
  (* = Pauli exclusion; the product is not defined in this file *)
  forall i, has_overlap [i] [i] = true.
Proof. intros. apply self_overlap. Qed.

(* ================================================================== *)
(*  Part III: Merge Sign and Anticommutativity  (~6 lemmas)           *)
(* ================================================================== *)

(** Count inversions: number of pairs (a,b) with a in I, b in J, a > b *)
Definition count_inversions (I J : GrassmannBasis) : nat :=
  fold_left (fun acc i =>
    (acc + length (filter (fun j => Nat.ltb j i) J))%nat) I 0%nat.

(** The sign from merging: (-1)^inversions *)
Definition merge_sign (I J : GrassmannBasis) : Z :=
  if Nat.even (count_inversions I J) then 1%Z else (-1)%Z.

(** Swapping two singletons: [i],[j] vs [j],[i] *)
(** If i > j: inversions([i],[j]) = 1, inversions([j],[i]) = 0 *)
(** If i < j: inversions([i],[j]) = 0, inversions([j],[i]) = 1 *)
(** Either way: signs differ *)

(** Inversions of [i] and [j] when i > j *)
Lemma inversions_gt : forall i j,
  (j < i)%nat ->
  count_inversions [i] [j] = 1%nat.
Proof.
  intros i j Hlt. unfold count_inversions. simpl.
  assert (H : Nat.ltb j i = true) by (apply Nat.ltb_lt; exact Hlt).
  rewrite H. simpl. reflexivity.
Qed.

(** Inversions of [j] and [i] when j < i *)
Lemma inversions_lt : forall i j,
  (j < i)%nat ->
  count_inversions [j] [i] = 0%nat.
Proof.
  intros i j Hlt. unfold count_inversions. simpl.
  assert (H : Nat.ltb i j = false) by (apply Nat.ltb_ge; lia).
  rewrite H. simpl. reflexivity.
Qed.

(** Signs differ for swap *)
Lemma swap_sign_differs : forall i j,
  (j < i)%nat ->
  merge_sign [i] [j] = (-1)%Z /\ merge_sign [j] [i] = 1%Z.
Proof.
  intros i j Hlt. unfold merge_sign.
  rewrite inversions_gt by exact Hlt.
  rewrite inversions_lt by exact Hlt.
  simpl. split; reflexivity.
Qed.

(** Opposite merge signs (reading: theta_i ^ theta_j = -(theta_j ^ theta_i)) *)
Theorem wedge_anticommutative : forall i j,
  (i <> j)%nat ->
  (* The merge signs of [i],[j] and [j],[i] are opposite *)
  (merge_sign [i] [j] * merge_sign [j] [i] = -1)%Z.
Proof.
  intros i j Hne.
  destruct (Nat.lt_ge_cases j i) as [Hlt | Hge].
  - destruct (swap_sign_differs i j Hlt) as [H1 H2].
    rewrite H1. rewrite H2. reflexivity.
  - assert (Hlt : (i < j)%nat) by lia.
    destruct (swap_sign_differs j i Hlt) as [H1 H2].
    rewrite H1. rewrite H2. reflexivity.
Qed.

(* ================================================================== *)
(*  Part IV: Connection to E/R/R  (~4 lemmas)                         *)
(* ================================================================== *)

(** Opposite merge signs again; the E/R/R Rules are not in the statement *)
Theorem swap_merge_signs_opposite_again :
  (* Reading: the fermionic Rules of an ERR system correspond to *)
  (* Grassmann products of generators at each site *)
  (* R(i,j) = coeff * theta_i ^ theta_j = -coeff * theta_j ^ theta_i = -R(j,i) *)
  forall i j, (i <> j)%nat ->
  (merge_sign [i] [j] * merge_sign [j] [i] = -1)%Z.
Proof. intros. apply wedge_anticommutative. exact H. Qed.

(** The antisymmetric part of a Rule changes sign when i and j are exchanged *)
Theorem antisymmetric_part_sign_change :
  (* Reading (horizon): the path sum over fermionic configurations *)
  (* = a Grassmann integral over Q; *)
  (* no integral is defined in this file *)
  forall sys i j, rule_antisymmetric sys i j == - rule_antisymmetric sys j i.
Proof. intros. apply antisymmetric_is_antisymmetric. Qed.

(** Powers of two for n = 0, 1, 2, 3 (reading: Grassmann dimension) *)
Theorem grassmann_dimension :
  (* Known count: n generators -> 2^n basis elements *)
  (* (each generator either present or absent) *)
  (* The algebra and a general n are not in the statement *)
  (Nat.pow 2 0 = 1)%nat /\ (Nat.pow 2 1 = 2)%nat /\
  (Nat.pow 2 2 = 4)%nat /\ (Nat.pow 2 3 = 8)%nat.
Proof. repeat split; reflexivity. Qed.
