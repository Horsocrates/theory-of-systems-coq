(** * WeightQuantizationBound.v — Output deviation of a network with quantized weights as ToS System
    Elements: networks with rational weights; quantization steps, one for every layer.
    Roles:    quantize_net steps net — the network whose weights and biases are rounded
              to multiples of the step of their layer; half_steps — the tolerances.
    Rules:    rounding to a multiple of the step moves a number by at most half a step
              (quantize_error_le_half_step); hence the quantized network is within
              net_bound (half_steps steps) of the original on the whole box
              (quantized_net_bound).  Mixed precision is the general case: every layer
              has its own step.
    Status:   Step K2 of the plan "compression with a machine-checked guarantee"
              (Книги/PLAN-Сжатие-и-квантование-с-гарантией.md, 3.2).  Rounding during
              the execution of the network in a machine is not covered: the forward
              pass is exact rational arithmetic.
    STATUS: 11 Qed, 0 Admitted, 0 axioms
    Author: Horsocrates | Date: December 2026
*)

From Stdlib Require Import QArith Qabs Qminmax Lqa Lia PeanoNat ZArith List.
From ToS Require Import stdlib.NeuralNet.
From ToS Require Import stdlib.compression.VerifiedQuantization.
From ToS Require Import stdlib.compression.WeightPerturbationBound.
Import ListNotations.
Open Scope Q_scope.

(* ========================================================================= *)
(* DEFINITIONS (fixed by the audit, verbatim)                                *)
(* ========================================================================= *)

Definition quantize_neuron (step : Q) (n : list Q * Q) : list Q * Q :=
  (map (fun w => quantize w step) (fst n), quantize (snd n) step).

Definition quantize_layer (step : Q) (L : Layer) : Layer := map (quantize_neuron step) L.

Fixpoint quantize_net (steps : list Q) (net : list Layer) : list Layer :=
  match steps, net with
  | s :: ss, L :: rest => quantize_layer s L :: quantize_net ss rest
  | _, _ => nil
  end.

Definition half_steps (steps : list Q) : list Q := map (fun s => s * (1 # 2)) steps.

Definition demo_hidden : Layer := [([3#10; -7#10], 1#5); ([9#20; 1#3], -1#4)].
Definition demo_output : Layer := [([5#7; -2#3], 1#10)].

(* ========================================================================= *)
(* Rounding to a multiple of the step: error at most half a step             *)
(* ========================================================================= *)

(** Replicated from src/process/ProcessCyclotomicFFTCompression.v (q_floor_spec):
    that file is not imported here (heavy, another directory). *)
Lemma q_floor_bounds : forall y : Q,
  inject_Z (q_floor y) <= y /\ y < inject_Z (q_floor y) + 1.
Proof.
  intros [n d]; unfold q_floor.
  set (q := (n / Z.pos d)%Z); set (r := (n mod Z.pos d)%Z).
  pose proof (Z.div_mod n (Z.pos d) ltac:(lia)) as Hdm; fold q r in Hdm.
  pose proof (Z.mod_pos_bound n (Z.pos d) ltac:(lia)) as Hrb; fold r in Hrb.
  split.
  - unfold Qle, inject_Z; simpl; nia.
  - assert (Heq : inject_Z q + 1 == inject_Z (q + 1)%Z)
      by (rewrite inject_Z_plus; reflexivity).
    rewrite Heq; unfold Qlt, inject_Z; simpl; nia.
Qed.

(** Proof replicated from src/process/ProcessCyclotomicFFTCompression.v
    (quant_error_le_half_step), stated here without [quant_error]. *)
Theorem quantize_error_le_half_step : forall x step : Q, 0 < step -> Qabs (x - quantize x step) <= step * (1 # 2).
Proof.
  intros x step Hstep; unfold quantize, quantize_index.
  set (m := q_floor (x / step + (1 # 2))).
  destruct (q_floor_bounds (x / step + (1 # 2))) as [Hlo Hhi]; fold m in Hlo, Hhi.
  assert (Hx : x == (x / step) * step) by (field; lra).
  assert (Hdiff_lo : - (step * (1 # 2)) <= x - inject_Z m * step) by (rewrite Hx; nra).
  assert (Hdiff_hi : x - inject_Z m * step <= step * (1 # 2)) by (rewrite Hx; nra).
  destruct (Qlt_le_dec (x - inject_Z m * step) 0) as [Hneg | Hpos].
  - rewrite (Qabs_neg (x - inject_Z m * step) ltac:(lra)); lra.
  - rewrite (Qabs_pos _ Hpos); lra.
Qed.

(* ========================================================================= *)
(* A quantized layer and a quantized network are close to the original      *)
(* ========================================================================= *)

Lemma close_vec_quantize : forall (step : Q) (l : list Q), 0 < step ->
  close_vec (step * (1 # 2)) l (map (fun w => quantize w step) l).
Proof.
  intros step l Hs. unfold close_vec.
  induction l as [|a l IH]; cbn [map]; constructor.
  - apply quantize_error_le_half_step. exact Hs.
  - exact IH.
Qed.

Theorem quantize_layer_close : forall (step : Q) (L : Layer), 0 < step -> close_layer (step * (1 # 2)) L (quantize_layer step L).
Proof.
  intros step L Hs. unfold close_layer, quantize_layer.
  induction L as [|n L IH]; cbn [map]; constructor.
  - unfold quantize_neuron. cbn [fst snd]. split.
    + apply close_vec_quantize. exact Hs.
    + apply quantize_error_le_half_step. exact Hs.
  - exact IH.
Qed.

Theorem quantize_net_close : forall (steps : list Q) (net : list Layer), length steps = length net -> Forall (fun s => 0 < s) steps -> close_net (half_steps steps) net (quantize_net steps net).
Proof.
  induction steps as [|s ss IH]; intros net Hlen Hpos;
    destruct net as [|L rest]; cbn [length] in Hlen; try discriminate.
  - exact I.
  - inversion Hpos as [|s0 ss0 Hs Hss]; subst.
    change (half_steps (s :: ss)) with (s * (1 # 2) :: half_steps ss).
    cbn [quantize_net close_net].
    split; [| split].
    + lra.
    + apply quantize_layer_close. exact Hs.
    + apply IH; [lia | exact Hss].
Qed.

(* ========================================================================= *)
(* The bound for the quantized network                                       *)
(* ========================================================================= *)

Theorem quantized_net_bound : forall (steps : list Q) (net : list Layer) (x : list Q) (R : Q), 0 <= R -> length steps = length net -> Forall (fun s => 0 < s) steps -> in_box R x -> close_vec (net_bound (half_steps steps) net (length x) R 0) (net_forward net x) (net_forward (quantize_net steps net) x).
Proof.
  intros steps net x R HR Hlen Hpos HB.
  apply net_perturbation; [exact HR | apply quantize_net_close; assumption | exact HB].
Qed.

Theorem quantized_net_bound_uniform : forall (step : Q) (net : list Layer) (x : list Q) (R : Q), 0 <= R -> 0 < step -> in_box R x -> close_vec (net_bound (repeat (step * (1 # 2)) (length net)) net (length x) R 0) (net_forward net x) (net_forward (quantize_net (repeat step (length net)) net) x).
Proof.
  intros step net x R HR Hs HB.
  assert (Hh : half_steps (repeat step (length net)) = repeat (step * (1 # 2)) (length net)).
  { unfold half_steps. rewrite map_repeat. reflexivity. }
  rewrite <- Hh.
  apply quantized_net_bound; [exact HR | apply repeat_length | | exact HB].
  apply Forall_forall. intros s Hin. apply repeat_spec in Hin. subst s. exact Hs.
Qed.

Theorem quantized_two_layer_bound : forall (s1 s2 : Q) (hidden output : Layer) (x : list Q) (R : Q), 0 <= R -> 0 < s1 -> 0 < s2 -> in_box R x -> close_vec (net_bound [s1 * (1 # 2); s2 * (1 # 2)] [hidden; output] (length x) R 0) (two_layer_forward hidden output x) (two_layer_forward (quantize_layer s1 hidden) (quantize_layer s2 output) x).
Proof.
  intros s1 s2 hidden output x R HR H1 H2 HB.
  assert (Hpos : Forall (fun s => 0 < s) [s1; s2])
    by (constructor; [exact H1 | constructor; [exact H2 | constructor]]).
  exact (quantized_net_bound [s1; s2] [hidden; output] x R HR eq_refl Hpos HB).
Qed.

(* ========================================================================= *)
(* A worked example: network 2-2-1, step 1/8, box 1                          *)
(* ========================================================================= *)

Example demo_bound_value : net_bound [(1#8) * (1#2); (1#8) * (1#2)] [demo_hidden; demo_output] 2 1 0 == 449 # 896.
Proof. vm_compute. reflexivity. Qed.

Example demo_actual_deviation : Qabs (nth 0 (two_layer_forward demo_hidden demo_output [1; -1]) 0 - nth 0 (two_layer_forward (quantize_layer (1#8) demo_hidden) (quantize_layer (1#8) demo_output) [1; -1]) 0) == 59 # 560.
Proof. vm_compute. reflexivity. Qed.

Example demo_within_bound : 59 # 560 <= 449 # 896.
Proof. unfold Qle. simpl. lia. Qed.
