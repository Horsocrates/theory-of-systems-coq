(** * QuantizationTrialResults.v — Numbers of the quantization trial, computed by the kernel as ToS System
    Elements: the trial network, seven quantization steps, 200 trial inputs, 256 boxes.
    Roles:    for every step: the proved bound, the measured deviation, the number of
              certified inputs, of agreeing inputs, of certified boxes and of correct
              answers.
    Rules:    every number is an equality checked by vm_compute; at every step the measured
              deviation is within the proved bound (trial_deviation_within_bound).
    Status:   Step K4 of the plan "compression with a machine-checked guarantee".  The
              numbers describe this network and these inputs only.
    STATUS: 48 Qed, 0 Admitted, 0 axioms
    Author: Horsocrates | Date: December 2026
*)

From Stdlib Require Import QArith Qabs Qminmax Lqa Lia PeanoNat ZArith List Bool.
From ToS Require Import stdlib.NeuralNet.
From ToS Require Import stdlib.compression.WeightPerturbationBound.
From ToS Require Import stdlib.compression.WeightQuantizationBound.
From ToS Require Import stdlib.compression.AnswerPreservation.
From ToS Require Import stdlib.compression.QuantizationTrial.
From ToS Require Import stdlib.compression.QuantizationTrialData.
Import ListNotations.
Open Scope Q_scope.

(* ========================================================================= *)
(* DEFINITIONS AND GENERAL STATEMENTS (fixed by the audit, verbatim)         *)
(* ========================================================================= *)

Definition trial_inputs : list (list Q) := map fst trial_labelled.

Definition trial_steps : list Q := [1 # 16; 1 # 32; 1 # 64; 1 # 128; 1 # 256; 1 # 512; 1 # 1024].

Example trial_points_count : length trial_labelled = 200%nat.
Proof. vm_compute. reflexivity. Qed.

Example trial_points_ok : points_ok trial_R trial_dim trial_inputs = true.
Proof. vm_compute. reflexivity. Qed.

Example trial_labels_ok : forallb (fun p => Nat.ltb (snd p) trial_classes) trial_labelled = true.
Proof. vm_compute. reflexivity. Qed.

Example trial_net_shape : map (fun L : Layer => length L) trial_net = [8%nat; 3%nat].
Proof. vm_compute. reflexivity. Qed.

(** From the general theorem max_deviation_le_bound: the inputs pass points_ok, the steps are
    positive; nothing is counted step by step. *)
Theorem trial_deviation_within_bound : forall s : Q, In s trial_steps -> max_deviation [s; s] trial_net trial_inputs <= net_bound (half_steps [s; s]) trial_net trial_dim trial_R 0.
Proof.
  intros s Hs.
  assert (Hall : forallb (fun t => ltb_Q 0 t) trial_steps = true) by (vm_compute; reflexivity).
  assert (Hpos : 0 < s) by exact (ltb_Q_true 0 s (proj1 (forallb_forall _ trial_steps) Hall s Hs)).
  apply max_deviation_le_bound.
  - apply Qle_bool_iff. vm_compute. reflexivity.
  - reflexivity.
  - constructor; [exact Hpos | constructor; [exact Hpos | constructor]].
  - apply points_ok_sound. exact trial_points_ok.
Qed.

(* ========================================================================= *)
(* THE NUMBERS OF THE TRIAL (computed by the kernel)                         *)
(* ========================================================================= *)

Example trial_correct_original : correct_points trial_net trial_labelled = 197%nat.
Proof. vm_compute. reflexivity. Qed.

(* ---- step 1/16 on both layers ---- *)

Example trial_bound_16 : Qred (net_bound (half_steps [1 # 16; 1 # 16]) trial_net trial_dim trial_R 0) = 399253 # 131072.
Proof. vm_compute. reflexivity. Qed.

Example trial_deviation_16 : Qred (max_deviation [1 # 16; 1 # 16] trial_net trial_inputs) = 92274695 # 268435456.
Proof. vm_compute. reflexivity. Qed.

Example trial_certified_points_16 : certified_points [1 # 16; 1 # 16] trial_net trial_R trial_inputs = 96%nat.
Proof. vm_compute. reflexivity. Qed.

Example trial_agreeing_points_16 : agreeing_points [1 # 16; 1 # 16] trial_net trial_inputs = 199%nat.
Proof. vm_compute. reflexivity. Qed.

Example trial_certified_boxes_16 : certified_boxes [1 # 16; 1 # 16] trial_net trial_R trial_classes trial_boxes = 102%nat.
Proof. vm_compute. reflexivity. Qed.

Example trial_correct_quantized_16 : correct_points (quantize_net [1 # 16; 1 # 16] trial_net) trial_labelled = 198%nat.
Proof. vm_compute. reflexivity. Qed.

(* ---- step 1/32 on both layers ---- *)

Example trial_bound_32 : Qred (net_bound (half_steps [1 # 32; 1 # 32]) trial_net trial_dim trial_R 0) = 397717 # 262144.
Proof. vm_compute. reflexivity. Qed.

Example trial_deviation_32 : Qred (max_deviation [1 # 32; 1 # 32] trial_net trial_inputs) = 104682023 # 1073741824.
Proof. vm_compute. reflexivity. Qed.

Example trial_certified_points_32 : certified_points [1 # 32; 1 # 32] trial_net trial_R trial_inputs = 110%nat.
Proof. vm_compute. reflexivity. Qed.

Example trial_agreeing_points_32 : agreeing_points [1 # 32; 1 # 32] trial_net trial_inputs = 200%nat.
Proof. vm_compute. reflexivity. Qed.

Example trial_certified_boxes_32 : certified_boxes [1 # 32; 1 # 32] trial_net trial_R trial_classes trial_boxes = 120%nat.
Proof. vm_compute. reflexivity. Qed.

Example trial_correct_quantized_32 : correct_points (quantize_net [1 # 32; 1 # 32] trial_net) trial_labelled = 197%nat.
Proof. vm_compute. reflexivity. Qed.

(* ---- step 1/64 on both layers ---- *)

Example trial_bound_64 : Qred (net_bound (half_steps [1 # 64; 1 # 64]) trial_net trial_dim trial_R 0) = 396949 # 524288.
Proof. vm_compute. reflexivity. Qed.

Example trial_deviation_64 : Qred (max_deviation [1 # 64; 1 # 64] trial_net trial_inputs) = 76472487 # 1073741824.
Proof. vm_compute. reflexivity. Qed.

Example trial_certified_points_64 : certified_points [1 # 64; 1 # 64] trial_net trial_R trial_inputs = 192%nat.
Proof. vm_compute. reflexivity. Qed.

Example trial_agreeing_points_64 : agreeing_points [1 # 64; 1 # 64] trial_net trial_inputs = 199%nat.
Proof. vm_compute. reflexivity. Qed.

Example trial_certified_boxes_64 : certified_boxes [1 # 64; 1 # 64] trial_net trial_R trial_classes trial_boxes = 194%nat.
Proof. vm_compute. reflexivity. Qed.

Example trial_correct_quantized_64 : correct_points (quantize_net [1 # 64; 1 # 64] trial_net) trial_labelled = 198%nat.
Proof. vm_compute. reflexivity. Qed.

(* ---- step 1/128 on both layers ---- *)

Example trial_bound_128 : Qred (net_bound (half_steps [1 # 128; 1 # 128]) trial_net trial_dim trial_R 0) = 396565 # 1048576.
Proof. vm_compute. reflexivity. Qed.

Example trial_deviation_128 : Qred (max_deviation [1 # 128; 1 # 128] trial_net trial_inputs) = 41912953 # 1073741824.
Proof. vm_compute. reflexivity. Qed.

Example trial_certified_points_128 : certified_points [1 # 128; 1 # 128] trial_net trial_R trial_inputs = 197%nat.
Proof. vm_compute. reflexivity. Qed.

Example trial_agreeing_points_128 : agreeing_points [1 # 128; 1 # 128] trial_net trial_inputs = 200%nat.
Proof. vm_compute. reflexivity. Qed.

Example trial_certified_boxes_128 : certified_boxes [1 # 128; 1 # 128] trial_net trial_R trial_classes trial_boxes = 210%nat.
Proof. vm_compute. reflexivity. Qed.

Example trial_correct_quantized_128 : correct_points (quantize_net [1 # 128; 1 # 128] trial_net) trial_labelled = 197%nat.
Proof. vm_compute. reflexivity. Qed.

(* ---- step 1/256 on both layers ---- *)

Example trial_bound_256 : Qred (net_bound (half_steps [1 # 256; 1 # 256]) trial_net trial_dim trial_R 0) = 396373 # 2097152.
Proof. vm_compute. reflexivity. Qed.

Example trial_deviation_256 : Qred (max_deviation [1 # 256; 1 # 256] trial_net trial_inputs) = 3797655 # 268435456.
Proof. vm_compute. reflexivity. Qed.

Example trial_certified_points_256 : certified_points [1 # 256; 1 # 256] trial_net trial_R trial_inputs = 198%nat.
Proof. vm_compute. reflexivity. Qed.

Example trial_agreeing_points_256 : agreeing_points [1 # 256; 1 # 256] trial_net trial_inputs = 200%nat.
Proof. vm_compute. reflexivity. Qed.

Example trial_certified_boxes_256 : certified_boxes [1 # 256; 1 # 256] trial_net trial_R trial_classes trial_boxes = 212%nat.
Proof. vm_compute. reflexivity. Qed.

Example trial_correct_quantized_256 : correct_points (quantize_net [1 # 256; 1 # 256] trial_net) trial_labelled = 197%nat.
Proof. vm_compute. reflexivity. Qed.

(* ---- step 1/512 on both layers ---- *)

Example trial_bound_512 : Qred (net_bound (half_steps [1 # 512; 1 # 512]) trial_net trial_dim trial_R 0) = 396277 # 4194304.
Proof. vm_compute. reflexivity. Qed.

Example trial_deviation_512 : Qred (max_deviation [1 # 512; 1 # 512] trial_net trial_inputs) = 8238637 # 1073741824.
Proof. vm_compute. reflexivity. Qed.

Example trial_certified_points_512 : certified_points [1 # 512; 1 # 512] trial_net trial_R trial_inputs = 198%nat.
Proof. vm_compute. reflexivity. Qed.

Example trial_agreeing_points_512 : agreeing_points [1 # 512; 1 # 512] trial_net trial_inputs = 200%nat.
Proof. vm_compute. reflexivity. Qed.

Example trial_certified_boxes_512 : certified_boxes [1 # 512; 1 # 512] trial_net trial_R trial_classes trial_boxes = 212%nat.
Proof. vm_compute. reflexivity. Qed.

Example trial_correct_quantized_512 : correct_points (quantize_net [1 # 512; 1 # 512] trial_net) trial_labelled = 197%nat.
Proof. vm_compute. reflexivity. Qed.

(* ---- step 1/1024 on both layers ---- *)

Example trial_bound_1024 : Qred (net_bound (half_steps [1 # 1024; 1 # 1024]) trial_net trial_dim trial_R 0) = 396229 # 8388608.
Proof. vm_compute. reflexivity. Qed.

Example trial_deviation_1024 : Qred (max_deviation [1 # 1024; 1 # 1024] trial_net trial_inputs) = 3422055 # 1073741824.
Proof. vm_compute. reflexivity. Qed.

Example trial_certified_points_1024 : certified_points [1 # 1024; 1 # 1024] trial_net trial_R trial_inputs = 199%nat.
Proof. vm_compute. reflexivity. Qed.

Example trial_agreeing_points_1024 : agreeing_points [1 # 1024; 1 # 1024] trial_net trial_inputs = 200%nat.
Proof. vm_compute. reflexivity. Qed.

Example trial_certified_boxes_1024 : certified_boxes [1 # 1024; 1 # 1024] trial_net trial_R trial_classes trial_boxes = 212%nat.
Proof. vm_compute. reflexivity. Qed.

Example trial_correct_quantized_1024 : correct_points (quantize_net [1 # 1024; 1 # 1024] trial_net) trial_labelled = 197%nat.
Proof. vm_compute. reflexivity. Qed.
