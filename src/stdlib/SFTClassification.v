(** * SFTClassification.v -- Traces of powers of three matrices; determinant from two traces
    Elements: det_from_traces, no_repeat_sft, traces of powers 1-4
    Roles:    traces -> data, det_from_traces -> number computed from the first two
    Rules:    for golden_sft and full_sft the number (tr(M)² - tr(M²))/2 equals det(M)
    Status:   Stdlib
    STATUS: 10 Qed, 0 Admitted, 0 new axioms
    Author: Horsocrates | Date: March 2026
*)

From Stdlib Require Import QArith Qabs Lia ZArith List.
From Stdlib Require Import Lqa.
Import ListNotations.
From ToS Require Import LinearAlgebra.
From ToS Require Import CauchyReal.
From ToS Require Import physics.InnerProductSpace.
From ToS Require Import physics.QState.
From ToS Require Import physics.QObservable.
From ToS Require Import physics.Orthogonality.
From ToS Require Import physics.SpinChain.
From ToS Require Import linalg.MatrixOps.
From ToS Require Import linalg.EigenvalueTheory.
From ToS Require Import stdlib.SFTEntropyGeneral.

Open Scope Q_scope.

(* ================================================================== *)
(*  NEWTON'S IDENTITIES FOR 2×2                                       *)
(* ================================================================== *)

(** For 2×2 matrix with eigenvalues λ₁, λ₂:
    p₁ = λ₁ + λ₂ = tr(M)
    p₂ = λ₁² + λ₂² = tr(M²)

    Elementary symmetric polynomials:
    e₁ = λ₁ + λ₂ = p₁ = tr(M)
    e₂ = λ₁·λ₂ = (p₁² - p₂)/2 = (tr(M)² - tr(M²))/2 = det(M)

    Classical, not proved here: the characteristic polynomial is λ² - tr(M)·λ + det(M).
    The file checks (p₁² - p₂)/2 = det(M) on two matrices (newton_golden, newton_full) *)

(** det from trace data *)
Definition det_from_traces (p1 p2 : Q) : Q :=
  (p1 * p1 - p2) / 2.

(** Verify Newton's identity for golden mean *)
Lemma newton_golden :
  det_from_traces (tr_pow golden_sft 1) (tr_pow golden_sft 2) ==
  det_2x2 golden_sft.
Proof.
  unfold det_from_traces, tr_pow, mat_pow, det_2x2,
         golden_sft, mat_trace, sum_Q, mat_entry, mat_row, qmat2x2, qvec2.
  vm_compute. reflexivity.
Qed.

(** Verify Newton's identity for full shift *)
Lemma newton_full :
  det_from_traces (tr_pow full_sft 1) (tr_pow full_sft 2) ==
  det_2x2 full_sft.
Proof.
  unfold det_from_traces, tr_pow, mat_pow, det_2x2,
         full_sft, mat_trace, sum_Q, mat_entry, mat_row, qmat2x2, qvec2.
  vm_compute. reflexivity.
Qed.

(* ================================================================== *)
(*  3×3 EXAMPLE: NO SYMBOL FOLLOWS ITSELF                             *)
(* ================================================================== *)

(** 3-symbol shift in which no symbol follows itself (named no_repeat_sft below).
    Transition matrix: [[0,1,1],[1,0,1],[1,1,0]]
    = J - I where J = all-ones matrix.
    Its first trace differs from that of golden_sft (even_different_from_golden). *)

Definition qvec3 (a b c : Q) : QVec 3.
Proof. refine (mkQVec [a; b; c] _). reflexivity. Defined.

Definition qmat3x3 (a00 a01 a02 a10 a11 a12 a20 a21 a22 : Q) : QMat 3 3.
Proof.
  refine (mkQMat [qvec3 a00 a01 a02; qvec3 a10 a11 a12; qvec3 a20 a21 a22] _).
  reflexivity.
Defined.

Definition no_repeat_sft : QMat 3 3 := qmat3x3 0 1 1 1 0 1 1 1 0.

(** tr(even^K) *)
Lemma even_tr_1 : tr_pow no_repeat_sft 1 == 0.
Proof. unfold tr_pow, mat_pow, no_repeat_sft. vm_compute. reflexivity. Qed.

Lemma even_tr_2 : tr_pow no_repeat_sft 2 == 6.
Proof. unfold tr_pow, mat_pow, no_repeat_sft. vm_compute. reflexivity. Qed.

Lemma even_tr_3 : tr_pow no_repeat_sft 3 == 6.
Proof. unfold tr_pow, mat_pow, no_repeat_sft. vm_compute. reflexivity. Qed.

Lemma even_tr_4 : tr_pow no_repeat_sft 4 == 18.
Proof. unfold tr_pow, mat_pow, no_repeat_sft. vm_compute. reflexivity. Qed.

(* ================================================================== *)
(*  STRICTLY FINER CLASSIFICATION                                      *)
(* ================================================================== *)

(** TRACES AS A TEST OF DIFFERENCE:
    golden_sft [[1,1],[1,0]]: trace 1, trace of the square 3
    full_sft   [[1,1],[1,1]]: trace 2, trace of the square 4
    no_repeat_sft   (3×3):         trace 0, trace of the square 6

    golden_sft and full_sft differ at K=2 (golden_full_tr2_differ),
    no_repeat_sft and golden_sft differ at K=1 (even_different_from_golden).
    Equal traces at K=1 and K=2 give equal values of det_from_traces.

    The two matrices below take part in no statement of this file:
    mat_A is diag(2,1),
    mat_B has the same entries as golden_sft.
    By hand, not a theorem: matrices with eigenvalues {2,1} and {2,-1} share the largest
    eigenvalue, with traces 3 and 1 and traces of squares 5 and 5; mat_B is not such a matrix. *)

Definition mat_A : QMat 2 2 := qmat2x2 2 0 0 1.  (* diag(2,1), λ_max=2 *)
Definition mat_B : QMat 2 2 := qmat2x2 1 1 1 0.  (* golden, λ_max≈1.618 *)

(** What is checked instead: det_from_traces equals det_2x2
    for golden_sft and full_sft (newton_golden, newton_full).
    That the traces of all powers form a complete invariant is a horizon. *)

(** If two 2×2 matrices have same tr(M) and tr(M²),
    then det_from_traces gives the same number for both. *)
Theorem same_traces_same_det_from_traces : forall (M N : QMat 2 2),
  tr_pow M 1 == tr_pow N 1 ->
  tr_pow M 2 == tr_pow N 2 ->
  det_from_traces (tr_pow M 1) (tr_pow M 2) ==
  det_from_traces (tr_pow N 1) (tr_pow N 2).
Proof.
  intros M N Htr1 Htr2.
  unfold det_from_traces.
  rewrite Htr1, Htr2. reflexivity.
Qed.

(** The traces of the squares of golden_sft and full_sft are different *)
Theorem golden_full_tr2_differ :
  ~ (tr_pow golden_sft 2 == tr_pow full_sft 2).
Proof.
  rewrite golden_tr_2, full_tr_2.
  unfold Qeq. simpl. lia.
Qed.

(** no_repeat_sft and golden_sft differ already in the trace of the first power *)
Theorem even_different_from_golden :
  ~ (tr_pow no_repeat_sft 1 == tr_pow golden_sft 1).
Proof.
  rewrite even_tr_1, golden_tr_1.
  unfold Qeq. simpl. lia.
Qed.

(** PROCESS DECIDES: we only needed K=1 or K=2 *)
Theorem finite_step_classification :
  (* golden ≠ full: decided at K=2 *)
  ~ (tr_pow golden_sft 2 == tr_pow full_sft 2) /\
  (* even ≠ golden: decided at K=1 *)
  ~ (tr_pow no_repeat_sft 1 == tr_pow golden_sft 1) /\
  (* Newton identity: trace data → det *)
  det_from_traces (tr_pow golden_sft 1) (tr_pow golden_sft 2) ==
  det_2x2 golden_sft.
Proof.
  split; [|split].
  - exact golden_full_tr2_differ.
  - exact even_different_from_golden.
  - exact newton_golden.
Qed.
