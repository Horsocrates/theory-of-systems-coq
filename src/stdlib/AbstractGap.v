(** * AbstractGap.v -- The trace test trace_sq_test on four small matrices
    Elements: diag_equal, diag_unequal, ising_2x2, gap_exists_positive
    Roles:    trace_sq_test compares tr(M²)·N with tr(M)²; eigenvalues do not occur
    Rules:    2x2 and 3x3 examples; positive => gap for every N > 1 is not proved here
    Status:   Stdlib
    STATUS: 10 Qed, 0 Admitted, 0 new axioms
    Author: Horsocrates | Date: March 2026
*)

From Stdlib Require Import QArith Qabs Lia ZArith List.
From Stdlib Require Import Lqa.
Import ListNotations.
From ToS Require Import stdlib.MatN.
From ToS Require Import stdlib.TransferAlgebra.

Open Scope Q_scope.

(* ================================================================== *)
(*  GAP FROM TRACE RATIO                                               *)
(* ================================================================== *)

(** trace_sq_test says tr(M²)·N > tr(M)²; for tr(M) <> 0 this is
    tr(M²)/tr(M)² > 1/N.

    Idea, not proved here: if all eigenvalues λ_i = λ, then
    tr(M²) = N·λ², tr(M) = N·λ, so tr(M²)·N = N²·λ² = tr(M)².
    A strict inequality then means that the λ_i are not all equal. *)

(** Concrete demonstration with 2×2 matrices *)

(** Matrix with equal diagonal → no gap *)
Definition diag_equal : MatN := fun i j =>
  if Nat.eqb i j then 3 else 0.

Lemma diag_equal_trace : traceN 2 diag_equal == 6.
Proof. vm_compute. reflexivity. Qed.

Lemma diag_equal_trace_sq : traceN 2 (matN_mul 2 diag_equal diag_equal) == 18.
Proof. vm_compute. reflexivity. Qed.

(** tr(M²)·N = 18·2 = 36 = 6² = tr(M)² → no gap *)
Lemma diag_equal_no_gap : ~ trace_sq_test 2 diag_equal.
Proof.
  unfold trace_sq_test.
  rewrite diag_equal_trace_sq, diag_equal_trace.
  simpl. unfold Qlt. simpl. lia.
Qed.

(** Matrix with unequal diagonal → has gap *)
Definition diag_unequal : MatN := fun i j =>
  match i, j with
  | O, O => 4
  | S O, S O => 2
  | _, _ => 0
  end.

Lemma diag_unequal_trace : traceN 2 diag_unequal == 6.
Proof. vm_compute. reflexivity. Qed.

Lemma diag_unequal_trace_sq : traceN 2 (matN_mul 2 diag_unequal diag_unequal) == 20.
Proof. vm_compute. reflexivity. Qed.

(** tr(M²)·N = 20·2 = 40 > 36 = 6² = tr(M)² → HAS gap *)
Lemma diag_unequal_has_gap : trace_sq_test 2 diag_unequal.
Proof.
  unfold trace_sq_test.
  rewrite diag_unequal_trace_sq, diag_unequal_trace.
  simpl. unfold Qlt. simpl. lia.
Qed.

(* ================================================================== *)
(*  ISING MODEL: abstract gap argument                                 *)
(* ================================================================== *)

(** That ising_2x2 beta M satisfies trace_sq_test for every β > 0
    is not proved here. Unequal entries alone do not give trace_sq_test:
    see diag_equal_no_gap above.

    Two concrete checks:
    β=1, M=3: the entries differ; β=1/2, M=3: trace_sq_test holds *)

Definition ising_2x2 (beta : Q) (M : nat) : MatN :=
  fun i j =>
  match i, j with
  | O, O => exp_QN beta M
  | O, S O => exp_QN (- beta) M
  | S O, O => exp_QN (- beta) M
  | S O, S O => exp_QN beta M
  | _, _ => 0
  end.

(** ising at β=1, M=3: the diagonal entry differs from the off-diagonal one *)
Lemma ising_entry_diff : ~ (ising_2x2 1 3 0%nat 0%nat == ising_2x2 1 3 0%nat 1%nat).
Proof.
  intro H. vm_compute in H. unfold Qeq in H. simpl in H. lia.
Qed.

(** Direct gap check for ising_2x2 at β=1/2, M=3 (smaller numbers) *)
Lemma ising_has_gap_half : trace_sq_test 2 (ising_2x2 (1#2) 3).
Proof.
  unfold trace_sq_test, ising_2x2.
  assert (Hs : traceN 2 (matN_mul 2
    (fun i j => match i, j with O, O => exp_QN (1#2) 3 | O, S O => exp_QN (-(1#2)) 3 | S O, O => exp_QN (-(1#2)) 3 | S O, S O => exp_QN (1#2) 3 | _, _ => 0 end)
    (fun i j => match i, j with O, O => exp_QN (1#2) 3 | O, S O => exp_QN (-(1#2)) 3 | S O, O => exp_QN (-(1#2)) 3 | S O, S O => exp_QN (1#2) 3 | _, _ => 0 end)) ==
    (79#48) * (79#48) + (29#48) * (29#48) + (29#48) * (29#48) + (79#48) * (79#48)) by (vm_compute; reflexivity).
  assert (Ht : traceN 2
    (fun i j : nat => match i, j with O, O => exp_QN (1#2) 3 | O, S O => exp_QN (-(1#2)) 3 | S O, O => exp_QN (-(1#2)) 3 | S O, S O => exp_QN (1#2) 3 | _, _ => 0 end) ==
    (79#48) + (79#48)) by (vm_compute; reflexivity).
  rewrite Hs, Ht. simpl. unfold Qlt. simpl. lia.
Qed.

(** At β=0 every entry of ising_2x2 is exp(0) = 1, as in the all-ones matrix. *)
(** There tr(M²) = 4 and tr(M) = 2, *)
(** so tr(M²)·2 = 8 > 4 = tr(M)²: the test holds at β=0 too. *)
(** This is a computation in a comment; no lemma of this file states it. *)

(* ================================================================== *)
(*  GAP PROCESS: {gap(W, β)}_W                                        *)
(* ================================================================== *)

(** For fixed β, the spectral gap of the width-W transfer matrix
    would be a process in W. How it behaves as W → ∞
    for β < β_c, β = β_c and β > β_c is not proved here:
    neither the width-W matrix nor β_c is defined in this file.
    This remains a horizon. *)

(** A property of one matrix M: if M is positive, then trace_sq_test N M *)
Definition gap_exists_positive (N : nat) (M : MatN) : Prop :=
  is_positive N M -> trace_sq_test N M.

(** Demonstrated for concrete examples *)
Lemma ones3_gap_from_positive : gap_exists_positive 3 all_ones_3.
Proof.
  unfold gap_exists_positive. intros _. exact ones3_has_gap.
Qed.

(** SYNTHESIS *)
Theorem trace_sq_test_four_examples :
  (* Equal diagonal → no gap *)
  ~ trace_sq_test 2 diag_equal /\
  (* Unequal diagonal → has gap *)
  trace_sq_test 2 diag_unequal /\
  (* Ising at β=1/2, M=3 has gap *)
  trace_sq_test 2 (ising_2x2 (1#2) 3) /\
  (* The positive matrix all_ones_3 has gap *)
  gap_exists_positive 3 all_ones_3.
Proof.
  split; [|split; [|split]].
  - exact diag_equal_no_gap.
  - exact diag_unequal_has_gap.
  - exact ising_has_gap_half.
  - exact ones3_gap_from_positive.
Qed.
