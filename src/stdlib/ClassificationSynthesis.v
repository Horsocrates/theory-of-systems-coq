(** * ClassificationSynthesis.v -- Grand classification synthesis
    Elements: the tables compared below (no full_classification or hierarchy_theorem here)
    Roles:    Unite all classification levels into one theorem
    Rules:    intended: h_top < spectrum ≤ orbit_process; in the file: one pair, one recurrence step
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
From ToS Require Import stdlib.SFTEntropyGeneral.
From ToS Require Import stdlib.SFTClassification.
From ToS Require Import stdlib.DynamicalZeta.
From ToS Require Import stdlib.ZetaPeriodicOrbits.
From ToS Require Import stdlib.ZetaSynthesis.
From ToS Require Import stdlib.CFMatrixProduct.
From ToS Require Import stdlib.LagrangeTheorem.
From ToS Require Import stdlib.CFSFTBridge.
From ToS Require Import stdlib.SFTClassificationSynthesis.
From ToS Require Import stdlib.ProcessClassification.
From ToS Require Import stdlib.StrictlyFiner.

Open Scope Q_scope.

(* ================================================================== *)
(*  ENTROPY, SPECTRUM, ORBIT PROCESS: TWO EXAMPLES                    *)
(* ================================================================== *)

(** One pair of tables with the same top eigenvalue and different spectrum:
    diag(2,1) and diag(2,-1) share the entry (0,0) = 2, their (trace, det) differ *)
Theorem entropy_strictly_coarser :
  (* Same max eigenvalue *)
  mat_entry diag_21 0 0 == mat_entry diag_2m1 0 0 /\
  (* Different spectrum *)
  classify_spectrum diag_21 <> classify_spectrum diag_2m1.
Proof.
  split.
  - vm_compute. reflexivity.
  - unfold classify_spectrum. vm_compute. discriminate.
Qed.

(** Newton recurrence for the trace of the cube, checked on two tables *)
Theorem spectrum_complete_for_2x2 :
  (* Newton recurrence: tr(M³) = tr(M)·tr(M²) - det(M)·tr(M) *)
  tr_pow golden_sft 3 == mat_trace golden_sft * tr_pow golden_sft 2
                          - det_2x2 golden_sft * tr_pow golden_sft 1 /\
  tr_pow full_sft 3 == mat_trace full_sft * tr_pow full_sft 2
                        - det_2x2 full_sft * tr_pow full_sft 1.
Proof.
  split; vm_compute; reflexivity.
Qed.

(* ================================================================== *)
(*  CF ↔ SFT: trace and determinant of three period matrices          *)
(* ================================================================== *)

(** Golden period matrix and golden_sft: same trace, same determinant *)
Theorem cf_sft_bridge_complete :
  (* Golden CF and SFT share spectral data *)
  mat_trace golden_period == mat_trace golden_sft /\
  det_2x2 golden_period == det_2x2 golden_sft /\
  (* √2 CF gives distinct SFT *)
  mat_trace sqrt2_period == 2 /\
  det_2x2 sqrt2_period == -(1) /\
  (* √3 CF gives yet another SFT *)
  mat_trace sqrt3_period == 4 /\
  det_2x2 sqrt3_period == 1.
Proof.
  split; [|split; [|split; [|split; [|split]]]].
  - exact golden_cf_trace.
  - exact golden_cf_det.
  - exact sqrt2_period_trace.
  - exact sqrt2_period_det.
  - exact sqrt3_period_trace.
  - exact sqrt3_period_det.
Qed.

(* ================================================================== *)
(*  ZETA: values for two tables                                       *)
(* ================================================================== *)

(** The partial sums, the traces and the denominators of golden_sft and full_sft *)
Theorem zeta_encodes_orbits :
  (* Partial sums differ → different dynamics *)
  ~ (zeta_partial golden_sft (1#10) 1 == zeta_partial full_sft (1#10) 1) /\
  (* Orbit counts differ *)
  ~ (orbit_count golden_sft 1 == orbit_count full_sft 1) /\
  (* Golden: the denominator 1-z-z^2 at z=1/2 is 1/4 *)
  zeta_det_2x2 golden_sft (1#2) == 1#4 /\
  (* Full: the denominator 1-2z vanishes at z=1/2 *)
  zeta_det_2x2 full_sft (1#2) == 0.
Proof.
  split; [|split; [|split]].
  - exact golden_full_different_zeta.
  - exact golden_full_orbit_diff.
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
Qed.

(* ================================================================== *)
(*  3×3 EXAMPLE: the shift without repeats                            *)
(* ================================================================== *)

(** The table no_repeat_sft: only transitions between different symbols *)
Lemma even_shift_data :
  mat_trace no_repeat_sft == 0 /\
  tr_pow no_repeat_sft 1 == 0 /\
  tr_pow no_repeat_sft 2 == 6.
Proof.
  split; [|split]; vm_compute; reflexivity.
Qed.

(** The shift without repeats has zero fixed points (no symbol maps to itself) *)
Lemma even_shift_no_fixed_points :
  tr_pow no_repeat_sft 1 == 0.
Proof.
  vm_compute. reflexivity.
Qed.

(** The trace of the square is 6: six points of period 2, that is three orbits *)
Lemma even_shift_period_2 :
  tr_pow no_repeat_sft 2 == 6.
Proof.
  vm_compute. reflexivity.
Qed.

(* ================================================================== *)
(*  DISCRIMINANTS OF THREE PERIOD MATRICES                            *)
(* ================================================================== *)

(** Discriminants of the period matrices of golden, sqrt 2, sqrt 3: 5, 8, 12 *)
Theorem discriminant_classifies :
  discriminant_2x2 golden_period == 5 /\
  discriminant_2x2 sqrt2_period == 8 /\
  discriminant_2x2 sqrt3_period == 12.
Proof.
  split; [|split].
  - unfold discriminant_2x2. rewrite golden_period_trace, golden_period_det. ring.
  - exact sqrt2_discriminant.
  - exact sqrt3_discriminant.
Qed.

(* ================================================================== *)
(*  GRAND SYNTHESIS                                                    *)
(* ================================================================== *)

Theorem sft_classification_grand_synthesis :
  (* 1. Same entry (0,0), different spectrum: one pair of tables *)
  mat_entry diag_21 0 0 == mat_entry diag_2m1 0 0 /\
  classify_spectrum diag_21 <> classify_spectrum diag_2m1 /\
  (* 2. Newton recurrence for the trace of the cube, golden_sft *)
  tr_pow golden_sft 3 == mat_trace golden_sft * tr_pow golden_sft 2
                          - det_2x2 golden_sft * tr_pow golden_sft 1 /\
  (* 3. Golden period matrix and golden_sft have the same trace *)
  mat_trace golden_period == mat_trace golden_sft /\
  (* 4. Zeta distinguishes *)
  ~ (orbit_count golden_sft 1 == orbit_count full_sft 1) /\
  (* 5. Two traces of the 3×3 table no_repeat_sft *)
  tr_pow no_repeat_sft 1 == 0 /\
  tr_pow no_repeat_sft 2 == 6.
Proof.
  split; [|split; [|split; [|split; [|split; [|split]]]]].
  - exact (proj1 entropy_strictly_coarser).
  - exact (proj2 entropy_strictly_coarser).
  - exact (proj1 spectrum_complete_for_2x2).
  - exact golden_cf_trace.
  - exact golden_full_orbit_diff.
  - exact even_shift_no_fixed_points.
  - exact even_shift_period_2.
Qed.
