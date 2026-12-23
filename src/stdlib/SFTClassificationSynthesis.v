(** * SFTClassificationSynthesis.v -- Traces of powers for five concrete matrices
    Elements: three_sft_classification, diag_traces_differ_same_top_entry
    Roles:    traces tell apart two diagonal matrices with the same top entry 2
    Rules:    tr(M^K) for K up to 4; that {tr(M^K)}_K fixes the spectrum is not proved here
    Status:   Stdlib
    STATUS: 9 Qed, 0 Admitted, 0 new axioms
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
From ToS Require Import stdlib.LyapunovProcess.
From ToS Require Import stdlib.EntropyProcess.
From ToS Require Import stdlib.SFTEntropyGeneral.
From ToS Require Import stdlib.SFTClassification.

Open Scope Q_scope.

(* ================================================================== *)
(*  THE SAME TOP ENTRY, DIFFERENT TRACES                               *)
(* ================================================================== *)

(** Two 2×2 diagonal matrices with SAME largest eigenvalue but
    DIFFERENT second eigenvalue. h_top = same, process = different. *)

(** diag(2,1): eigenvalues 2, 1 *)
Definition diag_21 : QMat 2 2 := qmat2x2 2 0 0 1.

(** diag(2,-1): eigenvalues 2, -1 *)
Definition diag_2m1 : QMat 2 2 := qmat2x2 2 0 0 (-(1)).

(** The larger diagonal entry is 2 in both; λ_max and h_top are not defined in this file *)

(** tr(M^1): 2+1=3 vs 2+(-1)=1. DIFFERENT at K=1! *)
Lemma diag_21_tr_1 : tr_pow diag_21 1 == 3.
Proof. unfold tr_pow, mat_pow, diag_21. vm_compute. reflexivity. Qed.

Lemma diag_2m1_tr_1 : tr_pow diag_2m1 1 == 1.
Proof. unfold tr_pow, mat_pow, diag_2m1. vm_compute. reflexivity. Qed.

(** tr(M^2): 4+1=5 vs 4+1=5. Same at K=2! *)
Lemma diag_21_tr_2 : tr_pow diag_21 2 == 5.
Proof. unfold tr_pow, mat_pow, diag_21. vm_compute. reflexivity. Qed.

Lemma diag_2m1_tr_2 : tr_pow diag_2m1 2 == 5.
Proof. unfold tr_pow, mat_pow, diag_2m1. vm_compute. reflexivity. Qed.

(** tr(M^3): 8+1=9 vs 8+(-1)=7. Different again! *)
Lemma diag_21_tr_3 : tr_pow diag_21 3 == 9.
Proof. unfold tr_pow, mat_pow, diag_21. vm_compute. reflexivity. Qed.

Lemma diag_2m1_tr_3 : tr_pow diag_2m1 3 == 7.
Proof. unfold tr_pow, mat_pow, diag_2m1. vm_compute. reflexivity. Qed.

(** The same top left entry 2, different traces at K=1.
    λ_max and h_top do not occur in the statement.
    diag(2,-1) has a negative entry, so it is not a matrix of an SFT. *)
Theorem diag_traces_differ_same_top_entry :
  (* The same top left entry 2 *)
  mat_entry diag_21 0 0 == 2 /\
  mat_entry diag_2m1 0 0 == 2 /\
  (* Different processes at K=1 *)
  ~ (tr_pow diag_21 1 == tr_pow diag_2m1 1).
Proof.
  split; [|split].
  - unfold diag_21, mat_entry, mat_row, qmat2x2, qvec2. vm_compute. reflexivity.
  - unfold diag_2m1, mat_entry, mat_row, qmat2x2, qvec2. vm_compute. reflexivity.
  - rewrite diag_21_tr_1, diag_2m1_tr_1. unfold Qeq. simpl. lia.
Qed.

(* ================================================================== *)
(*  THREE SFT CLASSIFICATION                                          *)
(* ================================================================== *)

(** Three SFTs, all distinguishable by process at FINITE step.
    Golden ≠ Full ≠ Even ≠ Golden. *)
Theorem three_sft_classification :
  (* All have different tr(M^1) *)
  tr_pow golden_sft 1 == 1 /\
  tr_pow full_sft 1 == 2 /\
  tr_pow no_repeat_sft 1 == 0 /\
  (* Newton identity verified *)
  det_from_traces (tr_pow golden_sft 1) (tr_pow golden_sft 2) ==
  det_2x2 golden_sft /\
  (* The traces of diag_21 and diag_2m1 differ at K=1 *)
  ~ (tr_pow diag_21 1 == tr_pow diag_2m1 1).
Proof.
  split; [|split; [|split; [|split]]].
  - exact golden_tr_1.
  - exact full_tr_1.
  - exact even_tr_1.
  - exact newton_golden.
  - rewrite diag_21_tr_1, diag_2m1_tr_1. unfold Qeq. simpl. lia.
Qed.

(** ★★★ GRAND SYNTHESIS ★★★

    The theorem below collects three facts about concrete matrices.
    Not proved here:
    1. {tr(M^K)}_K determines the spectrum of a finite matrix
    2. the link between tr(M^K) and the topological entropy h_top
    3. Newton's identities beyond the 2×2 determinant
    4. a procedure that compares two matrices at a finite step K

    Every trace computed in this file is an exact rational number,
    and no limit is used. *)

Theorem no_repeat_tr_4_and_full_det :
  (* 3×3 exact *)
  tr_pow no_repeat_sft 4 == 18 /\
  (* The traces of diag_21 and diag_2m1 differ *)
  ~ (tr_pow diag_21 1 == tr_pow diag_2m1 1) /\
  (* Newton's identity works *)
  det_from_traces (tr_pow full_sft 1) (tr_pow full_sft 2) ==
  det_2x2 full_sft.
Proof.
  split; [|split].
  - exact even_tr_4.
  - rewrite diag_21_tr_1, diag_2m1_tr_1. unfold Qeq. simpl. lia.
  - exact newton_full.
Qed.
