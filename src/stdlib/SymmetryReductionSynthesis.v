(** * SymmetryReductionSynthesis.v -- Two symmetries of 8 states, one 2×2 table
    Elements: spin_flip, reflect, block_ee_a, block_ee_b, block_ee_c
    Roles:    symmetries of the states; a table from the pairs (0,7), (2,5), all exact Q
    Rules (intended): Z₂ × Z₂ splits the 8×8 matrix; in the file: one table at β = 1/2
    Status:   Stdlib
    STATUS: 6 Qed, 0 Admitted, 0 new axioms
    Author: Horsocrates | Date: March 2026
*)

From Stdlib Require Import QArith Qabs Lia ZArith.
From Stdlib Require Import Lqa.
From ToS Require Import stdlib.MatN.
From ToS Require Import stdlib.SymmetryReduction.
From ToS Require Import stdlib.Ising2DWidth3Reduced.
From ToS Require Import stdlib.Ising2DWidth3Onsager.

Open Scope Q_scope.

(* ================================================================== *)
(*  TWO SYMMETRIES AND ONE 2×2 TABLE                                  *)
(* ================================================================== *)

(** The 8×8 matrix over Q is not built here.
    By hand, not a theorem: Z₂ × Z₂ splits the 8 states into sectors of sizes 3, 1, 3, 1.
    The table of this file takes the pairs (0,7) and (2,5) only;
    the states 1, 3, 4, 6 of the first sector are left out,
    so its discriminant is not the gap of the 8×8 matrix.
    W=4 and W=5 (16 and 32 states) are a horizon. *)

(** The two diagonal entries of the table are equal (β=1/2, M=3) *)
Lemma blocks_symmetric : block_ee_a (1#2) 3 == block_ee_c (1#2) 3.
Proof. exact block_symmetry. Qed.

Lemma blocks_b_positive : 0 < block_ee_b (1#2) 3.
Proof. exact b_positive. Qed.

(** The discriminant of the table is positive at β=1/2 *)
Lemma gap_exists_at_half : 0 < w3_block_disc (1#2) 3.
Proof. exact w3_disc_positive. Qed.

(** The same equality a = c at β=1/2 as in blocks_symmetric *)
Lemma block_a_eq_c : block_ee_a (1#2) 3 == block_ee_c (1#2) 3.
Proof. exact block_symmetry. Qed.

(** Discriminant of the table for W=3 is greater than for W=2 at β=1/2: 81/4 > 16 *)
Lemma w3_larger_gap : w2_block_disc (1#2) 3 < w3_block_disc (1#2) 3.
Proof. exact w3_vs_w2_at_half. Qed.

(** The symmetries on 8 states and two facts about the table *)
Theorem symmetry_reduction_grand_synthesis :
  (* Symmetry works: involutions + commutativity *)
  (forall s, (s <= 7)%nat -> spin_flip (spin_flip s) = s) /\
  (forall s, (s <= 7)%nat -> reflect (reflect s) = s) /\
  (forall s, (s <= 7)%nat -> spin_flip (reflect s) = reflect (spin_flip s)) /\
  (* Block disc > 0 at β=1/2 *)
  0 < w3_block_disc (1#2) 3 /\
  (* Block a = c (symmetry) *)
  block_ee_a (1#2) 3 == block_ee_c (1#2) 3.
Proof.
  split; [|split; [|split; [|split]]].
  - exact flip_involution.
  - exact reflect_involution.
  - exact flip_reflect_commute.
  - exact gap_exists_at_half.
  - exact block_symmetry.
Qed.
