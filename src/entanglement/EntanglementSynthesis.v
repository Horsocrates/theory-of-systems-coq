(** * EntanglementSynthesis.v — Determinants of five 2x2 matrices
    E/R/R (intended): Elements = EntanglementFromModes results; Roles = entanglement as
    irreducible correlation, nonzero determinant; Rules = Bell entangled, product separable,
    Schmidt rank; in the file: det2 of five 2x2 matrices, schmidt_rank_2x2 of two
    STATUS:   7 Qed, 0 Admitted, 0 new axioms
    Author:   Horsocrates | Date: April 2026

    READING: the matrix entries are meant as amplitudes of two two-level systems.
    A product A_ij = a_i * b_j has determinant 0; this file takes the determinant
    as the definition of the two classes and evaluates it on examples.
    The equivalence with factorization is not stated here.
*)

From Stdlib Require Import QArith Qabs Lia ZArith List.
From Stdlib Require Import Lqa.
Import ListNotations.
Open Scope Q_scope.

From ToS Require Import entanglement.EntanglementFromModes.

(* ================================================================ *)
(*  ENTANGLEMENT DEGREE                                              *)
(* ================================================================ *)

(** Partial entanglement: [[2, 1], [1, 1]] has det = 1 *)
Definition partial_ent : ProductState :=
  ((2:Q) :: (1:Q) :: nil) :: ((1:Q) :: (1:Q) :: nil) :: nil.

Lemma partial_ent_det : det2 partial_ent == 1.
Proof. vm_compute. reflexivity. Qed.

Lemma partial_ent_entangled : is_entangled partial_ent.
Proof. unfold is_entangled. vm_compute. intro H. discriminate H. Qed.

(** Exactly rank 1: [[4, 2], [2, 1]] has det = 0 *)
Definition nearly_sep : ProductState :=
  ((4:Q) :: (2:Q) :: nil) :: ((2:Q) :: (1:Q) :: nil) :: nil.

Lemma nearly_sep_det : det2 nearly_sep == 0.
Proof. vm_compute. reflexivity. Qed.

Lemma nearly_sep_separable : is_rank1 nearly_sep.
Proof. unfold is_rank1. vm_compute. reflexivity. Qed.

(* ================================================================ *)
(*  ENTANGLEMENT AND OBSERVATION                                     *)
(* ================================================================ *)

(** Two values of schmidt_rank_2x2: 2 for the Bell matrix, 1 for product_00.
    Observation as a map between states is not defined here (horizon) *)
Lemma observation_collapses :
  (* Bell matrix: rank 2 *)
  schmidt_rank_2x2 bell_state = 2%nat /\
  (* product_00: rank 1 *)
  schmidt_rank_2x2 product_00 = 1%nat.
Proof.
  split; [exact schmidt_rank_bell | exact schmidt_rank_product].
Qed.

(** Determinant is the entanglement witness *)
Lemma det_is_witness :
  det2 bell_state == 1 /\
  det2 product_00 == 0 /\
  det2 product_plus == 0 /\
  det2 partial_ent == 1.
Proof.
  split; [exact bell_det |
  split; [exact product_00_det |
  split; [exact product_plus_det |
  exact partial_ent_det]]].
Qed.

(* ================================================================ *)
(*  GRAND SYNTHESIS                                                  *)
(* ================================================================ *)

Theorem entanglement_grand_synthesis :
  (* 1. Bell state is entangled (det = 1) *)
  det2 bell_state == 1 /\
  (* 2. Product state is separable (det = 0) *)
  det2 product_00 == 0 /\
  (* 3. Schmidt rank distinguishes them *)
  schmidt_rank_2x2 bell_state = 2%nat /\
  schmidt_rank_2x2 product_00 = 1%nat /\
  (* 4. [[4,2],[2,1]] is exactly rank 1 *)
  is_rank1 nearly_sep /\
  (* 5. Determinant is the entanglement witness *)
  det2 partial_ent == 1.
Proof.
  split; [exact bell_det |
  split; [exact product_00_det |
  split; [exact schmidt_rank_bell |
  split; [exact schmidt_rank_product |
  split; [exact nearly_sep_separable |
  exact partial_ent_det]]]]].
Qed.
