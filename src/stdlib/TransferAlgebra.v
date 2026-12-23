(** * TransferAlgebra.v -- A trace test for matrices, checked on three examples
    Elements: is_positive, is_symmetric, traceN, trace_sq_test
    Roles:    trace_sq_test compares tr(M²)·N with tr(M)²; eigenvalues do not occur
    Rules:    positivity gives tr > 0 for N = 2, 3; positivity => gap is not proved here
    Status:   Stdlib
    STATUS: 17 Qed, 0 Admitted, 0 new axioms
    Author: Horsocrates | Date: March 2026
*)

From Stdlib Require Import QArith Qabs Lia ZArith List.
From Stdlib Require Import Lqa.
Import ListNotations.
From ToS Require Import stdlib.MatN.

Open Scope Q_scope.

(* ================================================================== *)
(*  POSITIVE MATRIX DEFINITION                                         *)
(* ================================================================== *)

(** A positive N×N matrix: all entries > 0 *)
Definition is_positive (N : nat) (M : MatN) : Prop :=
  forall i j, (i < N)%nat -> (j < N)%nat -> 0 < M i j.

(** A symmetric matrix: M_{ij} = M_{ji} *)
Definition is_symmetric (M : MatN) : Prop :=
  forall i j, M i j == M j i.

(** An entry-unequal matrix: not all entries are the same *)
Definition is_unequal (N : nat) (M : MatN) : Prop :=
  exists i j, (i < N)%nat /\ (j < N)%nat /\ ~ (M 0%nat 0%nat == M i j).

(* ================================================================== *)
(*  CONCRETE VERIFICATION: golden_N is positive                        *)
(* ================================================================== *)

Lemma golden_entry_00 : golden_N 0%nat 0%nat == 1.
Proof. vm_compute. reflexivity. Qed.

Lemma golden_entry_01 : golden_N 0%nat 1%nat == 1.
Proof. vm_compute. reflexivity. Qed.

Lemma golden_entry_10 : golden_N 1%nat 0%nat == 1.
Proof. vm_compute. reflexivity. Qed.

Lemma golden_entry_11 : golden_N 1%nat 1%nat == 0.
Proof. vm_compute. reflexivity. Qed.

(** Golden mean is NOT a positive matrix (has a zero entry).
    Use all_ones_3 as a positive example instead. *)

Lemma ones3_positive : is_positive 3 all_ones_3.
Proof.
  unfold is_positive, all_ones_3.
  intros i j Hi Hj. lra.
Qed.

Lemma ones3_symmetric : is_symmetric all_ones_3.
Proof.
  unfold is_symmetric, all_ones_3.
  intros i j. lra.
Qed.

(* ================================================================== *)
(*  TRACE PROPERTIES (abstract)                                        *)
(* ================================================================== *)

(** For 2×2: trace = M(0,0) + M(1,1) *)
Lemma trace2_def : forall M : MatN,
  traceN 2 M == M 0%nat 0%nat + M 1%nat 1%nat.
Proof.
  intro M. unfold traceN. simpl. lra.
Qed.

(** For 3×3: trace = M(0,0) + M(1,1) + M(2,2) *)
Lemma trace3_def : forall M : MatN,
  traceN 3 M == M 0%nat 0%nat + M 1%nat 1%nat + M 2%nat 2%nat.
Proof.
  intro M. unfold traceN. simpl. lra.
Qed.

(** Positive matrix → trace > 0 (for N = 2 and N = 3) *)
Lemma positive_trace_2 : forall M : MatN,
  is_positive 2 M -> 0 < traceN 2 M.
Proof.
  intros M Hpos.
  rewrite trace2_def.
  assert (H0 := Hpos 0%nat 0%nat ltac:(lia) ltac:(lia)).
  assert (H1 := Hpos 1%nat 1%nat ltac:(lia) ltac:(lia)).
  lra.
Qed.

Lemma positive_trace_3 : forall M : MatN,
  is_positive 3 M -> 0 < traceN 3 M.
Proof.
  intros M Hpos.
  rewrite trace3_def.
  assert (H0 := Hpos 0%nat 0%nat ltac:(lia) ltac:(lia)).
  assert (H1 := Hpos 1%nat 1%nat ltac:(lia) ltac:(lia)).
  assert (H2 := Hpos 2%nat 2%nat ltac:(lia) ltac:(lia)).
  lra.
Qed.

(* ================================================================== *)
(*  HAS_GAP: A COMPARISON OF TWO TRACES                               *)
(* ================================================================== *)

(** tr(M²)·N > tr(M)², taken as a definition. That it holds iff the
    eigenvalues are not all equal is not proved here. *)

Definition trace_sq_test (N : nat) (M : MatN) : Prop :=
  traceN N (matN_mul N M M) * inject_Z (Z.of_nat N) >
  traceN N M * traceN N M.

(** Concrete: all_ones_3, the matrix of nine ones, passes the test. *)
(** Its eigenvalues 3, 0, 0 are not used and not proved here. *)
(** tr(M²) = tr(3·ones) = 3·3 = 9 (ones3_trace_sq). tr(M) = 3. tr(M)² = 9.
    9 · 3 = 27 > 9 = tr² → trace_sq_test. ✓ *)

Lemma ones3_trace_sq : traceN 3 (matN_mul 3 all_ones_3 all_ones_3) == 9.
Proof. vm_compute. reflexivity. Qed.

Lemma ones3_has_gap : trace_sq_test 3 all_ones_3.
Proof.
  unfold trace_sq_test.
  assert (Ht : traceN 3 all_ones_3 == 3) by (vm_compute; reflexivity).
  assert (Hs : traceN 3 (matN_mul 3 all_ones_3 all_ones_3) == 9) by (vm_compute; reflexivity).
  rewrite Hs, Ht. simpl. unfold Qlt. simpl. lia.
Qed.

(** Golden mean has gap (eigenvalues φ and -1/φ) *)
Lemma golden_trace_sq : traceN 2 (matN_mul 2 golden_N golden_N) == 3.
Proof. vm_compute. reflexivity. Qed.

Lemma golden_has_gap : trace_sq_test 2 golden_N.
Proof.
  unfold trace_sq_test. rewrite golden_trace_sq.
  assert (Ht : traceN 2 golden_N == 1) by (vm_compute; reflexivity).
  rewrite Ht. simpl. unfold Qlt. simpl. lia.
Qed.

(** Identity does NOT have gap *)
Lemma id2_trace_sq : traceN 2 (matN_mul 2 (matN_id 2) (matN_id 2)) == 2.
Proof. vm_compute. reflexivity. Qed.

Lemma id2_no_gap : ~ trace_sq_test 2 (matN_id 2).
Proof.
  unfold trace_sq_test.
  rewrite id2_trace_sq.
  assert (Ht : traceN 2 (matN_id 2) == 2) by (vm_compute; reflexivity).
  rewrite Ht. simpl. unfold Qlt. simpl. lia.
Qed.

(** SYNTHESIS *)
Theorem transfer_algebra_synthesis :
  (* Positive 3×3 → trace > 0 *)
  0 < traceN 3 all_ones_3 /\
  (* Golden has gap *)
  trace_sq_test 2 golden_N /\
  (* Identity does not *)
  ~ trace_sq_test 2 (matN_id 2) /\
  (* ones_3 has gap *)
  trace_sq_test 3 all_ones_3.
Proof.
  split; [|split; [|split]].
  - apply positive_trace_3. exact ones3_positive.
  - exact golden_has_gap.
  - exact id2_no_gap.
  - exact ones3_has_gap.
Qed.
