(** * QuantizationTrial.v — Measures of a quantization trial and their link to the proved bound as ToS System
    Elements: networks (lists of layers), lists of steps, finite lists of trial inputs,
              labelled inputs, interval boxes of inputs.
    Roles:    deviation / max_deviation — the measured distance between the outputs of a
              network and of its quantized copy; certified_points, certified_boxes — how
              often the checkers of AnswerPreservation.v issue the certificate;
              agreeing_points, correct_points — what is observed without a certificate.
    Rules:    the measured deviation never exceeds the proved bound
              (max_deviation_le_bound); a certified point is an agreeing point
              (certified_le_agreeing); a certified box has one answer of both networks at
              every input of the box (box_certified_sound); the 256 boxes of the trial
              cover the square of inputs (trial_boxes_cover).
    Status:   Step K4 of the plan "compression with a machine-checked guarantee"
              (Книги/PLAN-Сжатие-и-квантование-с-гарантией.md, 3.2).  The checkers run
              inside the kernel (vm_compute); extraction to OCaml is not part of this step.
    STATUS: 17 Qed, 0 Admitted, 0 axioms
    Author: Horsocrates | Date: December 2026
*)

From Stdlib Require Import QArith Qabs Qminmax Lqa Lia PeanoNat ZArith List Bool.
From ToS Require Import stdlib.NeuralNet.
From ToS Require Import stdlib.compression.WeightPerturbationBound.
From ToS Require Import stdlib.compression.WeightQuantizationBound.
From ToS Require Import stdlib.compression.AnswerPreservation.
Import ListNotations.
Open Scope Q_scope.

(* ========================================================================= *)
(* DEFINITIONS (fixed by the audit, verbatim)                                *)
(* ========================================================================= *)

Fixpoint deviation (y y' : list Q) : Q :=
  match y, y' with
  | a :: r, a' :: r' => Qmax (Qabs (a - a')) (deviation r r')
  | _, _ => 0
  end.

Definition answer (net : list Layer) (x : list Q) : nat := top_index (net_forward net x).

Definition max_deviation (steps : list Q) (net : list Layer) (pts : list (list Q)) : Q :=
  fold_right (fun x acc => Qmax (deviation (net_forward net x) (net_forward (quantize_net steps net) x)) acc) 0 pts.

Definition certified_points (steps : list Q) (net : list Layer) (R : Q) (pts : list (list Q)) : nat :=
  length (filter (fun x => certify_point steps net x R (answer net x)) pts).

Definition agreeing_points (steps : list Q) (net : list Layer) (pts : list (list Q)) : nat :=
  length (filter (fun x => Nat.eqb (answer (quantize_net steps net) x) (answer net x)) pts).

Definition correct_points (net : list Layer) (labelled : list (list Q * nat)) : nat :=
  length (filter (fun p => Nat.eqb (answer net (fst p)) (snd p)) labelled).

Definition box_certified (steps : list Q) (net : list Layer) (R : Q) (classes : nat) (b : IBox) : bool :=
  existsb (fun i => certify steps net b R i) (seq 0 classes).

Definition certified_boxes (steps : list Q) (net : list Layer) (R : Q) (classes : nat) (boxes : list IBox) : nat :=
  length (filter (box_certified steps net R classes) boxes).

Definition points_ok (R : Q) (n : nat) (pts : list (list Q)) : bool :=
  forallb (fun x => forallb (fun a => Qle_bool (Qabs a) R) x && Nat.eqb (length x) n) pts.

Definition trial_R : Q := 1.
Definition trial_dim : nat := 2.
Definition trial_classes : nat := 3.
Definition grid_lo (k : nat) : Q := -1 + inject_Z (Z.of_nat k) * (1 # 8).
Definition grid_hi (k : nat) : Q := -1 + inject_Z (Z.of_nat (S k)) * (1 # 8).
Definition trial_boxes : list IBox :=
  flat_map (fun i => map (fun j => [(grid_lo i, grid_hi i); (grid_lo j, grid_hi j)]) (seq 0 16)) (seq 0 16).

(* ========================================================================= *)
(* AUXILIARY: counting with filter                                           *)
(* ========================================================================= *)

(** A filter by a stronger test keeps no more elements than a filter by a weaker one. *)
Lemma filter_length_mono : forall (A : Type) (f g : A -> bool) (l : list A),
  (forall a, f a = true -> g a = true) ->
  (length (filter f l) <= length (filter g l))%nat.
Proof.
  intros A f g l Hfg.
  induction l as [|a l IH]; cbn [filter].
  - apply Nat.le_refl.
  - destruct (f a) eqn:Hf.
    + rewrite (Hfg a Hf). cbn [length]. lia.
    + destruct (g a); cbn [length]; lia.
Qed.

Lemma filter_length_le_length : forall (A : Type) (f : A -> bool) (l : list A),
  (length (filter f l) <= length l)%nat.
Proof.
  intros A f l.
  induction l as [|a l IH]; cbn [filter].
  - apply Nat.le_refl.
  - destruct (f a); cbn [length]; lia.
Qed.

(* ========================================================================= *)
(* The measured deviation and the proved bound                               *)
(* ========================================================================= *)

Lemma deviation_nonneg : forall y y' : list Q, 0 <= deviation y y'.
Proof.
  induction y as [|a r IH]; intros y'.
  - apply Qle_refl.
  - destruct y' as [|a' r'].
    + apply Qle_refl.
    + cbn [deviation].
      eapply Qle_trans; [exact (IH r') | apply Q.le_max_r].
Qed.

Theorem deviation_le : forall (B : Q) (y y' : list Q), 0 <= B -> close_vec B y y' -> deviation y y' <= B.
Proof.
  intros B y y' HB Hc. unfold close_vec in Hc.
  induction Hc as [|a a' r r' Ha Hr IH]; cbn [deviation].
  - exact HB.
  - apply Q.max_lub; assumption.
Qed.

Lemma net_bound_nonneg : forall (deltas : list Q) (net : list Layer) (n : nat) (R eps : Q), Forall (fun d => 0 <= d) deltas -> 0 <= R -> 0 <= eps -> 0 <= net_bound deltas net n R eps.
Proof.
  induction deltas as [|d ds IH]; intros net n R eps Hd HR He.
  - destruct net; exact He.
  - destruct net as [|L rest].
    + exact He.
    + cbn [net_bound].
      inversion Hd as [|d0 ds0 Hd0 Hds]; subst.
      apply IH.
      * exact Hds.
      * apply step_box_nonneg. exact HR.
      * apply step_eps_nonneg; assumption.
Qed.

Lemma half_steps_nonneg : forall steps : list Q,
  Forall (fun s => 0 < s) steps -> Forall (fun d => 0 <= d) (half_steps steps).
Proof.
  intros steps H. unfold half_steps.
  induction H as [|s ss Hs Hss IH]; cbn [map]; constructor.
  - lra.
  - exact IH.
Qed.

Theorem max_deviation_le_bound : forall (steps : list Q) (net : list Layer) (pts : list (list Q)) (R : Q) (n : nat), 0 <= R -> length steps = length net -> Forall (fun s => 0 < s) steps -> Forall (fun x => in_box R x /\ length x = n) pts -> max_deviation steps net pts <= net_bound (half_steps steps) net n R 0.
Proof.
  intros steps net pts R n HR Hlen Hpos Hpts.
  assert (HB : 0 <= net_bound (half_steps steps) net n R 0).
  { apply net_bound_nonneg; [apply half_steps_nonneg; exact Hpos | exact HR | apply Qle_refl]. }
  induction Hpts as [|x pts [Hx Hn] Hpts IH].
  - exact HB.
  - change (Qmax (deviation (net_forward net x) (net_forward (quantize_net steps net) x))
                 (max_deviation steps net pts)
              <= net_bound (half_steps steps) net n R 0).
    apply Q.max_lub; [| exact IH].
    apply deviation_le; [exact HB |].
    rewrite <- Hn.
    apply quantized_net_bound; assumption.
Qed.

(* ========================================================================= *)
(* Certified points and boxes                                                *)
(* ========================================================================= *)

Theorem certified_point_agrees : forall (steps : list Q) (net : list Layer) (x : list Q) (R : Q), certify_point steps net x R (answer net x) = true -> answer (quantize_net steps net) x = answer net x.
Proof.
  intros steps net x R H.
  destruct (certify_point_sound steps net x R (answer net x) H) as [_ H2].
  exact H2.
Qed.

Theorem certified_le_agreeing : forall (steps : list Q) (net : list Layer) (R : Q) (pts : list (list Q)), (certified_points steps net R pts <= agreeing_points steps net pts)%nat.
Proof.
  intros steps net R pts. unfold certified_points, agreeing_points.
  apply filter_length_mono.
  intros x Hx. apply Nat.eqb_eq.
  exact (certified_point_agrees steps net x R Hx).
Qed.

Lemma agreeing_le_length : forall (steps : list Q) (net : list Layer) (pts : list (list Q)), (agreeing_points steps net pts <= length pts)%nat.
Proof.
  intros steps net pts. unfold agreeing_points. apply filter_length_le_length.
Qed.

Theorem box_certified_sound : forall (steps : list Q) (net : list Layer) (R : Q) (classes : nat) (b : IBox), box_certified steps net R classes b = true -> forall x : list Q, in_ibox b x -> answer (quantize_net steps net) x = answer net x.
Proof.
  intros steps net R classes b H x Hx. unfold box_certified in H.
  apply existsb_exists in H. destruct H as [i [_ Hi]].
  destruct (certify_sound steps net b R i Hi x Hx) as [H1 H2].
  unfold answer. rewrite H1, H2. reflexivity.
Qed.

Lemma certified_boxes_le_length : forall (steps : list Q) (net : list Layer) (R : Q) (classes : nat) (boxes : list IBox), (certified_boxes steps net R classes boxes <= length boxes)%nat.
Proof.
  intros steps net R classes boxes. unfold certified_boxes. apply filter_length_le_length.
Qed.

Lemma points_ok_sound : forall (R : Q) (n : nat) (pts : list (list Q)), points_ok R n pts = true -> Forall (fun x => in_box R x /\ length x = n) pts.
Proof.
  intros R n pts H. unfold points_ok in H.
  apply Forall_forall. intros x Hx.
  pose proof (proj1 (forallb_forall _ pts) H x Hx) as Hc. cbv beta in Hc.
  apply andb_true_iff in Hc. destruct Hc as [H1 H2].
  split.
  - unfold in_box. apply Forall_forall. intros a Ha.
    apply Qle_bool_iff. exact (proj1 (forallb_forall _ x) H1 a Ha).
  - apply Nat.eqb_eq. exact H2.
Qed.

(* ========================================================================= *)
(* The boxes of the trial                                                    *)
(* ========================================================================= *)

Example trial_boxes_count : length trial_boxes = 256%nat.
Proof. vm_compute. reflexivity. Qed.

Example trial_boxes_within : forallb (ibox_within_check trial_R) trial_boxes = true.
Proof. vm_compute. reflexivity. Qed.

(** One axis: the cell of x is the integer part of (x + 1) * 8, cut down to 15 (the point 1
    lies in the last cell). *)
Lemma grid_cell : forall x : Q, -1 <= x -> x <= 1 ->
  exists k : nat, (k < 16)%nat /\ grid_lo k <= x /\ x <= grid_hi k.
Proof.
  intros x H1 H2.
  (* q_floor_bounds (WeightQuantizationBound.v): the integer part of a rational. *)
  destruct (q_floor_bounds ((x + 1) * 8)) as [Hz1 Hz2].
  match type of Hz1 with inject_Z ?t <= _ => set (z := t) in * end.
  assert (Hz0 : (0 <= z)%Z).
  { assert (Hlt : inject_Z (-1) < inject_Z z).
    { change (inject_Z (-1)) with (-1 # 1). lra. }
    rewrite <- Zlt_Qlt in Hlt. lia. }
  assert (Hz16 : (z <= 16)%Z).
  { assert (Hle : inject_Z z <= inject_Z 16).
    { change (inject_Z 16) with (16 # 1). lra. }
    rewrite <- Zle_Qle in Hle. exact Hle. }
  destruct (Z.eq_dec z 16) as [Heq | Hne].
  - exists 15%nat. split; [lia |].
    rewrite Heq in Hz1. change (inject_Z 16) with (16 # 1) in Hz1.
    unfold grid_lo, grid_hi.
    change (inject_Z (Z.of_nat 15)) with (15 # 1).
    change (inject_Z (Z.of_nat 16)) with (16 # 1).
    split; lra.
  - exists (Z.to_nat z). split; [lia |].
    unfold grid_lo, grid_hi.
    rewrite Nat2Z.inj_succ, Z2Nat.id by lia.
    rewrite <- Z.add_1_r, inject_Z_plus.
    change (inject_Z 1) with (1 # 1) in *.
    split; lra.
Qed.

Theorem trial_boxes_cover : forall x1 x2 : Q, -1 <= x1 -> x1 <= 1 -> -1 <= x2 -> x2 <= 1 -> exists b : IBox, In b trial_boxes /\ in_ibox b [x1; x2].
Proof.
  intros x1 x2 H1 H2 H3 H4.
  destruct (grid_cell x1 H1 H2) as [i [Hi [Hl1 Hh1]]].
  destruct (grid_cell x2 H3 H4) as [j [Hj [Hl2 Hh2]]].
  exists [(grid_lo i, grid_hi i); (grid_lo j, grid_hi j)]. split.
  - unfold trial_boxes. apply in_flat_map. exists i. split.
    + apply in_seq. lia.
    + apply in_map_iff. exists j. split; [reflexivity |]. apply in_seq. lia.
  - unfold in_ibox.
    constructor; [cbn [fst snd]; split; assumption |].
    constructor; [cbn [fst snd]; split; assumption |].
    constructor.
Qed.
