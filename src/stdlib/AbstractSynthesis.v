(** * AbstractSynthesis.v -- Summary of facts from five imported files
    Elements: w3_block_disc, trace_sq_test, shift_op, spin_flip, reflect
    Roles:    Path A (a 2×2 table) + Path B (trace test, eigenprocess), side by side
    Rules:    Each statement is an imported lemma; no gap theorem for any size
    Status:   Stdlib
    STATUS: 7 Qed, 0 Admitted, 0 new axioms
    Author: Horsocrates | Date: March 2026
*)

From Stdlib Require Import QArith Qabs Lia ZArith.
From Stdlib Require Import Lqa.
From ToS Require Import stdlib.MatN.
From ToS Require Import stdlib.SymmetryReduction.
From ToS Require Import stdlib.Ising2DWidth3Reduced.
From ToS Require Import stdlib.TransferAlgebra.
From ToS Require Import stdlib.AbstractGap.
From ToS Require Import stdlib.OperatorProcess.

Open Scope Q_scope.

(* ================================================================== *)
(*  PATH A RESULTS (concrete)                                          *)
(* ================================================================== *)

(** Path A, as proved in Ising2DWidth3Reduced.v:
    1. a 2×2 table with entries a, b, c; the 8×8 matrix is not built
    2. its discriminant 4b² is > 0 at β=1/2 (Taylor order 3)
    3. at β=0: a = b = c = 2, so the discriminant is 16, not 0
    4. no comparison with the strip of width 2 is proved *)

Lemma path_a_disc : 0 < w3_block_disc (1#2) 3.
Proof. exact w3_disc_positive. Qed.

Lemma path_a_symmetry : block_ee_a (1#2) 3 == block_ee_c (1#2) 3.
Proof. exact block_symmetry. Qed.

(* ================================================================== *)
(*  PATH B RESULTS (abstract)                                          *)
(* ================================================================== *)

(** Path B, as proved in the imported files:
    1. Positive matrix → trace > 0 (for sizes 2 and 3)
    2. The test tr(M²)·N > tr(M)² holds for four small matrices
    3. It holds for ising_2x2 at β=1/2, Taylor order 3
    4. It fails for the identity (all eigenvalues equal)
    5. Shift eigenprocess = geometric sequence *)

Lemma path_b_gap : trace_sq_test 2 (ising_2x2 (1#2) 3).
Proof. exact ising_has_gap_half. Qed.

Lemma path_b_no_gap : ~ trace_sq_test 2 (matN_id 2).
Proof. exact id2_no_gap. Qed.

Lemma path_b_eigenprocess :
  is_eigenprocess shift_op (geometric_process (8#5)) (8#5).
Proof. exact (geometric_is_eigen (8#5)). Qed.

(* ================================================================== *)
(*  COMBINED: the discriminant of the concrete block (path_a_disc again) *)
(* ================================================================== *)

(** The same statement as path_a_disc *)
Lemma w3_block_gap_confirmed :
  0 < w3_block_disc (1#2) 3.
Proof. exact w3_disc_positive. Qed.

(** SUMMARY *)
Theorem path_ab_grand_synthesis :
  (* Path A: discriminant of the 2×2 table > 0 *)
  0 < w3_block_disc (1#2) 3 /\
  block_ee_a (1#2) 3 == block_ee_c (1#2) 3 /\
  (* Path B: the trace test, holds and fails *)
  trace_sq_test 2 (ising_2x2 (1#2) 3) /\
  ~ trace_sq_test 2 (matN_id 2) /\
  (* Operator theory: eigenprocess *)
  is_eigenprocess shift_op (geometric_process (8#5)) (8#5) /\
  (* Symmetry: involutions *)
  (forall s, (s <= 7)%nat -> spin_flip (spin_flip s) = s) /\
  (forall s, (s <= 7)%nat -> reflect (reflect s) = s).
Proof.
  split; [|split; [|split; [|split; [|split; [|split]]]]].
  - exact path_a_disc.
  - exact path_a_symmetry.
  - exact path_b_gap.
  - exact path_b_no_gap.
  - exact path_b_eigenprocess.
  - exact flip_involution.
  - exact reflect_involution.
Qed.
