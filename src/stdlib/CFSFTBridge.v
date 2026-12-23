(** * CFSFTBridge.v -- CF ↔ SFT formal bridge
    Elements: golden_period, sqrt2_period, sqrt3_period, golden_sft
    Roles:    period matrix of a CF and transfer matrix of an SFT, compared by traces
    Rules:    golden: equal trace, determinant, tr(M^2); √2 and √3: tr(M^K) computed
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
From ToS Require Import stdlib.CFMatrixProduct.
From ToS Require Import stdlib.LagrangeTheorem.

Open Scope Q_scope.

(* ================================================================== *)
(*  CF → SFT: period matrix = transfer matrix                         *)
(* ================================================================== *)

(** Compared below for the golden mean: trace, determinant and tr(M^2) of the
    period matrix and of the transfer matrix golden_sft.

    Not proved here for a periodic CF with period (a₁,...,a_p), M = A(a₁)·...·A(a_p):
    - tr(M^K) = number of K-periodic words in the SFT with matrix M
    - topological entropy of that SFT = ln(λ_max)
    Taking the period matrix as the transfer matrix is a definition,
    not a theorem. *)

(** Golden: period matrix = A(1) = golden_sft *)
(** The two matrices have equal traces *)
Lemma golden_cf_trace : mat_trace golden_period == mat_trace golden_sft.
Proof. unfold golden_period, cf_period_matrix, cf_product, cf_matrix, golden_sft.
  vm_compute. reflexivity. Qed.

Lemma golden_cf_det : det_2x2 golden_period == det_2x2 golden_sft.
Proof. unfold golden_period, cf_period_matrix, cf_product, cf_matrix, golden_sft.
  vm_compute. reflexivity. Qed.

(** Therefore golden CF traces = golden SFT traces *)
Lemma golden_bridge_tr_2 :
  tr_pow golden_period 2 == tr_pow golden_sft 2.
Proof. unfold tr_pow, mat_pow, golden_period, cf_period_matrix, cf_product, cf_matrix, golden_sft.
  vm_compute. reflexivity. Qed.

(** √2: period matrix = A(2) *)
(** tr(A(2)^K) for K = 1, 2, 3; the count of words is not proved here *)
Lemma sqrt2_tr_1 : tr_pow sqrt2_period 1 == 2.
Proof. unfold tr_pow, mat_pow, sqrt2_period, cf_period_matrix, cf_product, cf_matrix.
  vm_compute. reflexivity. Qed.

Lemma sqrt2_tr_2 : tr_pow sqrt2_period 2 == 6.
Proof. unfold tr_pow, mat_pow, sqrt2_period, cf_period_matrix, cf_product, cf_matrix.
  vm_compute. reflexivity. Qed.

Lemma sqrt2_tr_3 : tr_pow sqrt2_period 3 == 14.
Proof. unfold tr_pow, mat_pow, sqrt2_period, cf_period_matrix, cf_product, cf_matrix.
  vm_compute. reflexivity. Qed.

(** √3: period matrix = A(1)·A(2) = [[3,1],[2,1]] *)
Lemma sqrt3_tr_1 : tr_pow sqrt3_period 1 == 4.
Proof. unfold tr_pow, mat_pow, sqrt3_period, cf_period_matrix, cf_product, cf_matrix.
  vm_compute. reflexivity. Qed.

Lemma sqrt3_tr_2 : tr_pow sqrt3_period 2 == 14.
Proof. unfold tr_pow, mat_pow, sqrt3_period, cf_period_matrix, cf_product, cf_matrix.
  vm_compute. reflexivity. Qed.

(** All three SFTs distinguishable at K=1 *)
Theorem cf_sft_all_different :
  tr_pow golden_period 1 == 1 /\
  tr_pow sqrt2_period 1 == 2 /\
  tr_pow sqrt3_period 1 == 4 /\
  ~ (tr_pow golden_period 1 == tr_pow sqrt2_period 1).
Proof.
  split; [|split; [|split]].
  - unfold tr_pow, mat_pow, golden_period, cf_period_matrix, cf_product, cf_matrix.
    vm_compute. reflexivity.
  - exact sqrt2_tr_1.
  - exact sqrt3_tr_1.
  - intro H.
    assert (H1 : tr_pow golden_period 1 == 1).
    { unfold tr_pow, mat_pow, golden_period, cf_period_matrix, cf_product, cf_matrix.
      vm_compute. reflexivity. }
    rewrite H1, sqrt2_tr_1 in H.
    unfold Qeq in H. simpl in H. lia.
Qed.

(** SYNTHESIS *)
Theorem cf_sft_bridge_synthesis :
  (* Golden CF and golden SFT have equal traces *)
  mat_trace golden_period == mat_trace golden_sft /\
  (* √2 traces: 2, 6, 14 (= (1+√2)^K + (1-√2)^K) *)
  tr_pow sqrt2_period 2 == 6 /\
  tr_pow sqrt2_period 3 == 14 /\
  (* √3 traces: 4, 14 (= (2+√3)^K + (2-√3)^K) *)
  tr_pow sqrt3_period 2 == 14.
Proof.
  split; [|split; [|split]].
  - exact golden_cf_trace.
  - exact sqrt2_tr_2.
  - exact sqrt2_tr_3.
  - exact sqrt3_tr_2.
Qed.
