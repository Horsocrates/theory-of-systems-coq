(** * IrisTrialResults.v — Numbers of the second quantization trial (Iris data), computed by the kernel as ToS System
    Elements: the trial network 4-8-3, seven quantization steps, 150 inputs, 150 boxes of
              the measurement tolerance.
    Roles:    box_around — the box of all inputs within a tolerance of a recorded input;
              for every step: the proved bound, the measured deviation, the number of
              certified inputs, of agreeing inputs, of certified tolerance boxes and of
              correct answers on the held-out rows.
    Rules:    every number is an equality checked by vm_compute; at every step the measured
              deviation is within the proved bound (iris_deviation_within_bound); every
              recorded input lies in its tolerance box (iris_boxes_contain).
    Status:   Second trial of step K4 of the plan "compression with a machine-checked
              guarantee".  The numbers describe this network and these data only.
    STATUS: 53 Qed, 0 Admitted, 0 axioms
    Author: Horsocrates | Date: December 2026
*)

From Stdlib Require Import QArith Qabs Qminmax Lqa Lia PeanoNat ZArith List Bool.
From ToS Require Import stdlib.NeuralNet.
From ToS Require Import stdlib.compression.WeightPerturbationBound.
From ToS Require Import stdlib.compression.WeightQuantizationBound.
From ToS Require Import stdlib.compression.AnswerPreservation.
From ToS Require Import stdlib.compression.QuantizationTrial.
From ToS Require Import stdlib.compression.IrisTrialData.
Import ListNotations.
Open Scope Q_scope.

(* ========================================================================= *)
(* DEFINITIONS AND GENERAL STATEMENTS (fixed by the audit, verbatim)         *)
(* ========================================================================= *)

Fixpoint box_around (r x : list Q) : IBox :=
  match r, x with
  | ri :: r', a :: x' => (a - ri, a + ri) :: box_around r' x'
  | _, _ => nil
  end.

Definition iris_R : Q := 11 # 10.
Definition iris_dim : nat := 4.
Definition iris_classes : nat := 3.
Definition iris_tolerance : list Q := [1 # 40; 1 # 30; 1 # 60; 1 # 25].
Definition iris_inputs : list (list Q) := map fst (iris_test ++ iris_train).
Definition iris_steps : list Q := [1 # 16; 1 # 32; 1 # 64; 1 # 128; 1 # 256; 1 # 512; 1 # 1024].
Definition iris_boxes : list IBox := map (box_around iris_tolerance) iris_inputs.

(** A recorded input lies in the box of its tolerance (the tolerances are nonnegative and
    there is one for every coordinate). *)
Lemma box_around_contains : forall r x : list Q, Forall (fun ri => 0 <= ri) r -> length r = length x -> in_ibox (box_around r x) x.
Proof.
  induction r as [|ri r IH]; intros x Hr Hlen;
    destruct x as [|a x]; cbn [length] in Hlen; try discriminate.
  - constructor.
  - inversion Hr as [|ri0 r0 Hri Hr0]; subst.
    cbn [box_around]. unfold in_ibox. constructor.
    + cbn [fst snd]. split; lra.
    + exact (IH x Hr0 ltac:(lia)).
Qed.

Example iris_test_count : length iris_test = 50%nat.
Proof. vm_compute. reflexivity. Qed.

Example iris_train_count : length iris_train = 100%nat.
Proof. vm_compute. reflexivity. Qed.

Example iris_points_ok : points_ok iris_R iris_dim iris_inputs = true.
Proof. vm_compute. reflexivity. Qed.

Example iris_labels_ok : forallb (fun p => Nat.ltb (snd p) iris_classes) (iris_test ++ iris_train) = true.
Proof. vm_compute. reflexivity. Qed.

Example iris_net_shape : map (fun L : Layer => length L) iris_net = [8%nat; 3%nat].
Proof. vm_compute. reflexivity. Qed.

Example iris_boxes_within : forallb (ibox_within_check iris_R) iris_boxes = true.
Proof. vm_compute. reflexivity. Qed.

(** From box_around_contains: every input has length iris_dim (points_ok_sound and
    iris_points_ok), the tolerances are nonnegative; no input is examined one by one. *)
Theorem iris_boxes_contain : forall x : list Q, In x iris_inputs -> in_ibox (box_around iris_tolerance x) x.
Proof.
  intros x Hx.
  pose proof (proj1 (Forall_forall _ iris_inputs)
                (points_ok_sound iris_R iris_dim iris_inputs iris_points_ok) x Hx) as [_ Hlen].
  apply box_around_contains.
  - assert (Htol : forallb (fun t => Qle_bool 0 t) iris_tolerance = true) by (vm_compute; reflexivity).
    apply Forall_forall. intros ri Hri.
    apply Qle_bool_iff. exact (proj1 (forallb_forall _ iris_tolerance) Htol ri Hri).
  - rewrite Hlen. reflexivity.
Qed.

(** From the general theorem max_deviation_le_bound: the inputs pass points_ok, the steps are
    positive; nothing is counted step by step. *)
Theorem iris_deviation_within_bound : forall s : Q, In s iris_steps -> max_deviation [s; s] iris_net iris_inputs <= net_bound (half_steps [s; s]) iris_net iris_dim iris_R 0.
Proof.
  intros s Hs.
  assert (Hall : forallb (fun t => ltb_Q 0 t) iris_steps = true) by (vm_compute; reflexivity).
  assert (Hpos : 0 < s) by exact (ltb_Q_true 0 s (proj1 (forallb_forall _ iris_steps) Hall s Hs)).
  apply max_deviation_le_bound.
  - apply Qle_bool_iff. vm_compute. reflexivity.
  - reflexivity.
  - constructor; [exact Hpos | constructor; [exact Hpos | constructor]].
  - apply points_ok_sound. exact iris_points_ok.
Qed.

(* ========================================================================= *)
(* THE NUMBERS OF THE TRIAL (computed by the kernel)                         *)
(* ========================================================================= *)

Example iris_correct_test_original : correct_points iris_net iris_test = 49%nat.
Proof. vm_compute. reflexivity. Qed.

Example iris_correct_train_original : correct_points iris_net iris_train = 97%nat.
Proof. vm_compute. reflexivity. Qed.

(* ---- step 1/16 on both layers ---- *)

Example iris_bound_16 : Qred (net_bound (half_steps [1 # 16; 1 # 16]) iris_net iris_dim iris_R 0) = 349259 # 131072.
Proof. vm_compute. reflexivity. Qed.

Example iris_deviation_16 : Qred (max_deviation [1 # 16; 1 # 16] iris_net iris_inputs) = 120285403 # 1258291200.
Proof. vm_compute. reflexivity. Qed.

Example iris_certified_points_16 : certified_points [1 # 16; 1 # 16] iris_net iris_R iris_inputs = 15%nat.
Proof. vm_compute. reflexivity. Qed.

Example iris_agreeing_points_16 : agreeing_points [1 # 16; 1 # 16] iris_net iris_inputs = 150%nat.
Proof. vm_compute. reflexivity. Qed.

Example iris_certified_boxes_16 : certified_boxes [1 # 16; 1 # 16] iris_net iris_R iris_classes iris_boxes = 8%nat.
Proof. vm_compute. reflexivity. Qed.

Example iris_correct_test_16 : correct_points (quantize_net [1 # 16; 1 # 16] iris_net) iris_test = 49%nat.
Proof. vm_compute. reflexivity. Qed.

(* ---- step 1/32 on both layers ---- *)

Example iris_bound_32 : Qred (net_bound (half_steps [1 # 32; 1 # 32]) iris_net iris_dim iris_R 0) = 1732471 # 1310720.
Proof. vm_compute. reflexivity. Qed.

Example iris_deviation_32 : Qred (max_deviation [1 # 32; 1 # 32] iris_net iris_inputs) = 2234167 # 33554432.
Proof. vm_compute. reflexivity. Qed.

Example iris_certified_points_32 : certified_points [1 # 32; 1 # 32] iris_net iris_R iris_inputs = 34%nat.
Proof. vm_compute. reflexivity. Qed.

Example iris_agreeing_points_32 : agreeing_points [1 # 32; 1 # 32] iris_net iris_inputs = 150%nat.
Proof. vm_compute. reflexivity. Qed.

Example iris_certified_boxes_32 : certified_boxes [1 # 32; 1 # 32] iris_net iris_R iris_classes iris_boxes = 26%nat.
Proof. vm_compute. reflexivity. Qed.

Example iris_correct_test_32 : correct_points (quantize_net [1 # 32; 1 # 32] iris_net) iris_test = 49%nat.
Proof. vm_compute. reflexivity. Qed.

(* ---- step 1/64 on both layers ---- *)

Example iris_bound_64 : Qred (net_bound (half_steps [1 # 64; 1 # 64]) iris_net iris_dim iris_R 0) = 1725559 # 2621440.
Proof. vm_compute. reflexivity. Qed.

Example iris_deviation_64 : Qred (max_deviation [1 # 64; 1 # 64] iris_net iris_inputs) = 54973219 # 1006632960.
Proof. vm_compute. reflexivity. Qed.

Example iris_certified_points_64 : certified_points [1 # 64; 1 # 64] iris_net iris_R iris_inputs = 106%nat.
Proof. vm_compute. reflexivity. Qed.

Example iris_agreeing_points_64 : agreeing_points [1 # 64; 1 # 64] iris_net iris_inputs = 150%nat.
Proof. vm_compute. reflexivity. Qed.

Example iris_certified_boxes_64 : certified_boxes [1 # 64; 1 # 64] iris_net iris_R iris_classes iris_boxes = 83%nat.
Proof. vm_compute. reflexivity. Qed.

Example iris_correct_test_64 : correct_points (quantize_net [1 # 64; 1 # 64] iris_net) iris_test = 49%nat.
Proof. vm_compute. reflexivity. Qed.

(* ---- step 1/128 on both layers ---- *)

Example iris_bound_128 : Qred (net_bound (half_steps [1 # 128; 1 # 128]) iris_net iris_dim iris_R 0) = 1722103 # 5242880.
Proof. vm_compute. reflexivity. Qed.

Example iris_deviation_128 : Qred (max_deviation [1 # 128; 1 # 128] iris_net iris_inputs) = 140611501 # 5033164800.
Proof. vm_compute. reflexivity. Qed.

Example iris_certified_points_128 : certified_points [1 # 128; 1 # 128] iris_net iris_R iris_inputs = 145%nat.
Proof. vm_compute. reflexivity. Qed.

Example iris_agreeing_points_128 : agreeing_points [1 # 128; 1 # 128] iris_net iris_inputs = 150%nat.
Proof. vm_compute. reflexivity. Qed.

Example iris_certified_boxes_128 : certified_boxes [1 # 128; 1 # 128] iris_net iris_R iris_classes iris_boxes = 135%nat.
Proof. vm_compute. reflexivity. Qed.

Example iris_correct_test_128 : correct_points (quantize_net [1 # 128; 1 # 128] iris_net) iris_test = 49%nat.
Proof. vm_compute. reflexivity. Qed.

(* ---- step 1/256 on both layers ---- *)

Example iris_bound_256 : Qred (net_bound (half_steps [1 # 256; 1 # 256]) iris_net iris_dim iris_R 0) = 344075 # 2097152.
Proof. vm_compute. reflexivity. Qed.

Example iris_deviation_256 : Qred (max_deviation [1 # 256; 1 # 256] iris_net iris_inputs) = 2062729 # 251658240.
Proof. vm_compute. reflexivity. Qed.

Example iris_certified_points_256 : certified_points [1 # 256; 1 # 256] iris_net iris_R iris_inputs = 148%nat.
Proof. vm_compute. reflexivity. Qed.

Example iris_agreeing_points_256 : agreeing_points [1 # 256; 1 # 256] iris_net iris_inputs = 150%nat.
Proof. vm_compute. reflexivity. Qed.

Example iris_certified_boxes_256 : certified_boxes [1 # 256; 1 # 256] iris_net iris_R iris_classes iris_boxes = 138%nat.
Proof. vm_compute. reflexivity. Qed.

Example iris_correct_test_256 : correct_points (quantize_net [1 # 256; 1 # 256] iris_net) iris_test = 49%nat.
Proof. vm_compute. reflexivity. Qed.

(* ---- step 1/512 on both layers ---- *)

Example iris_bound_512 : Qred (net_bound (half_steps [1 # 512; 1 # 512]) iris_net iris_dim iris_R 0) = 1719511 # 20971520.
Proof. vm_compute. reflexivity. Qed.

Example iris_deviation_512 : Qred (max_deviation [1 # 512; 1 # 512] iris_net iris_inputs) = 1694309 # 503316480.
Proof. vm_compute. reflexivity. Qed.

Example iris_certified_points_512 : certified_points [1 # 512; 1 # 512] iris_net iris_R iris_inputs = 148%nat.
Proof. vm_compute. reflexivity. Qed.

Example iris_agreeing_points_512 : agreeing_points [1 # 512; 1 # 512] iris_net iris_inputs = 150%nat.
Proof. vm_compute. reflexivity. Qed.

Example iris_certified_boxes_512 : certified_boxes [1 # 512; 1 # 512] iris_net iris_R iris_classes iris_boxes = 141%nat.
Proof. vm_compute. reflexivity. Qed.

Example iris_correct_test_512 : correct_points (quantize_net [1 # 512; 1 # 512] iris_net) iris_test = 49%nat.
Proof. vm_compute. reflexivity. Qed.

(* ---- step 1/1024 on both layers ---- *)

Example iris_bound_1024 : Qred (net_bound (half_steps [1 # 1024; 1 # 1024]) iris_net iris_dim iris_R 0) = 1719079 # 41943040.
Proof. vm_compute. reflexivity. Qed.

Example iris_deviation_1024 : Qred (max_deviation [1 # 1024; 1 # 1024] iris_net iris_inputs) = 5772859 # 1677721600.
Proof. vm_compute. reflexivity. Qed.

Example iris_certified_points_1024 : certified_points [1 # 1024; 1 # 1024] iris_net iris_R iris_inputs = 149%nat.
Proof. vm_compute. reflexivity. Qed.

Example iris_agreeing_points_1024 : agreeing_points [1 # 1024; 1 # 1024] iris_net iris_inputs = 150%nat.
Proof. vm_compute. reflexivity. Qed.

Example iris_certified_boxes_1024 : certified_boxes [1 # 1024; 1 # 1024] iris_net iris_R iris_classes iris_boxes = 143%nat.
Proof. vm_compute. reflexivity. Qed.

Example iris_correct_test_1024 : correct_points (quantize_net [1 # 1024; 1 # 1024] iris_net) iris_test = 49%nat.
Proof. vm_compute. reflexivity. Qed.
