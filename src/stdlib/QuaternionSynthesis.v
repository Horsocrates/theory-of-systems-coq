(** * QuaternionSynthesis.v -- Entries of products of three typed-in 4x4 matrices i, j, k
    Elements: i^2, j^2, k^2, ij, ji verifications in separate entries
    Roles (intended): three planes of rotation → Hamilton's quaternion relations
    Rules (intended): ij ≠ ji reflects direction of connection; in the file: one entry differs
    Status:   Stdlib
    STATUS: 8 Qed, 0 Admitted, 0 axioms
    Author: Horsocrates | Date: March 2026
*)

From Stdlib Require Import QArith Qabs Lia ZArith List.
From Stdlib Require Import Lqa.
Import ListNotations.
From ToS Require Import stdlib.DistinctionConnection.
From ToS Require Import stdlib.QuaternionFromDistinction.
Open Scope Q_scope.

(* ================================================================== *)
(*  PART I: MORE DIAGONAL CHECKS                                       *)
(* ================================================================== *)

Lemma i_sq_full_22 : mat4_mul quat_i quat_i (S (S O)) (S (S O)) == -(1).
Proof. vm_compute. reflexivity. Qed.

Lemma i_sq_full_33 : mat4_mul quat_i quat_i (S (S (S O))) (S (S (S O))) == -(1).
Proof. vm_compute. reflexivity. Qed.

Lemma j_sq_11 : mat4_mul quat_j quat_j (S O) (S O) == -(1).
Proof. vm_compute. reflexivity. Qed.

Lemma k_sq_22 : mat4_mul quat_k quat_k (S (S O)) (S (S O)) == -(1).
Proof. vm_compute. reflexivity. Qed.

(* ================================================================== *)
(*  PART II: the entry 00 of ij and ji (both sides are 0)             *)
(* ================================================================== *)

Lemma ij_eq_k_00 : mat4_mul quat_i quat_j O O == quat_k O O.
Proof. vm_compute. reflexivity. Qed.

Lemma ji_eq_neg_k_00 : mat4_mul quat_j quat_i O O == -(quat_k O O).
Proof. vm_compute. reflexivity. Qed.

(* ================================================================== *)
(*  PART III: NONCOMMUTATIVITY                                          *)
(* ================================================================== *)

Lemma ij_ne_ji :
  mat4_mul quat_i quat_j O (S (S (S O))) <>
  mat4_mul quat_j quat_i O (S (S (S O))).
Proof.
  intro H. vm_compute in H. discriminate.
Qed.

(* ================================================================== *)
(*  GRAND SYNTHESIS                                                     *)
(* ================================================================== *)

Theorem quaternion_grand_synthesis :
  (* The formula n(n-1)/2 gives 3 at n = 3 *)
  planes_from_sides 3 = 3%nat /\
  (* The entry 00 of i^2, j^2 and k^2 is -1 *)
  mat4_mul quat_i quat_i O O == -(1) /\
  mat4_mul quat_j quat_j O O == -(1) /\
  mat4_mul quat_k quat_k O O == -(1) /\
  (* ij = k (entry 03) *)
  mat4_mul quat_i quat_j O (S (S (S O))) == quat_k O (S (S (S O))) /\
  (* ji = -k (entry 03): k_{03} = -1, so -k_{03} = 1, and (ji)_{03} = 1 *)
  mat4_mul quat_j quat_i O (S (S (S O))) == 1.
Proof.
  split. { reflexivity. }
  split. { vm_compute. reflexivity. }
  split. { vm_compute. reflexivity. }
  split. { vm_compute. reflexivity. }
  split. { vm_compute. reflexivity. }
  vm_compute. reflexivity.
Qed.
