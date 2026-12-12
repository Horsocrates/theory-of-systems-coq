(** * BoundedErrorCodec.v — End-to-end codec with a proved pointwise error bound as ToS System
    Elements: finite lists of rational numbers (the data); the tolerance eps, a positive
              rational number; bit strings (the record).
    Roles:    compress_eps p eps writes the record: the step 2 * eps of the grid, then the
              lossless record (LosslessCodec.v) of the grid indices of the data;
              decompress_eps reads the record back with no knowledge from outside;
              indices sends every number to the nearest node of the grid, restore sends a
              node back to a number.
    Rules:    every restored number is within eps of the original — for every list of
              rationals of any length, every eps > 0 and every code parameter
              (bounded_error_roundtrip).  The bound is attained (bound_attained) and a
              coarser grid breaks it (coarser_step_breaks_bound).  Restored data are a
              fixed point: compressing them again returns them exactly
              (recompress_stable).  Data that lie on the grid return exactly
              (grid_data_exact); integers at eps = 1/2 are the lossless mode
              (integer_data_exact).  The sum of squared errors is at most n * eps^2
              (bounded_sq_error).  The length of the record is bounded through the
              ratio of the range of the data to the step (compress_eps_length_le).
              P4: finite lists and rational numbers only; no limit and no role-limit
              enters.
    Status:   Step S4, second half, of the plan "compression with a machine-checked
              guarantee" (Книги/PLAN-Сжатие-и-квантование-с-гарантией.md, 2.2): the
              second of the two proved promises of the program.
              Forced by the theorem: for a uniform grid anchored at zero with rounding
              to the nearest node, the step 2 * eps is the largest step that keeps the
              promise.  Chosen, not forced: the uniform grid itself, its anchor at zero,
              rounding BEFORE the transform (the promise is then pointwise by
              construction), one tolerance for the whole series.
              What the file does not say: nothing about speed or about the ratio of
              compression on real data; no relative-error mode; data are rational
              numbers — reading a machine float as a rational is exact, but that
              conversion lies outside the file; the exact energy equality of the scheme
              "Walsh transform + mask + quantization of coefficients"
              (process/ProcessCyclotomicFFTCompression.v) is another scheme, where a
              pointwise bound does not come by construction.
    STATUS: 32 Qed, 0 Admitted, 0 axioms
    Author: Horsocrates | Date: December 2026
*)

From Stdlib Require Import QArith Qabs Lqa Lia PeanoNat ZArith List Bool.
From ToS Require Import stdlib.compression.PrefixCodeRoundtrip.
From ToS Require Import stdlib.compression.LosslessCodec.
From ToS Require Import stdlib.compression.VerifiedQuantization.
From ToS Require Import stdlib.compression.WeightPerturbationBound.
From ToS Require Import stdlib.compression.WeightQuantizationBound.
Import ListNotations.
Open Scope Q_scope.

(* ========================================================================= *)
(* 1. The grid: the integer part is unique, nodes are fixed points           *)
(* ========================================================================= *)

(** The integer part is the only integer z with z <= y < z + 1. *)
Lemma q_floor_unique : forall (y : Q) (z : Z),
  inject_Z z <= y -> y < inject_Z z + 1 -> q_floor y = z.
Proof.
  intros y z Hlo Hhi.
  destruct (q_floor_bounds y) as [Mlo Mhi].
  remember (q_floor y) as m eqn:Hm. clear Hm.
  destruct (Z.lt_trichotomy m z) as [Hlt | [Heq | Hgt]].
  - exfalso.
    assert (H : inject_Z (m + 1) <= inject_Z z) by (rewrite <- Zle_Qle; lia).
    rewrite inject_Z_plus in H. change (inject_Z 1) with 1 in H. lra.
  - exact Heq.
  - exfalso.
    assert (H : inject_Z (z + 1) <= inject_Z m) by (rewrite <- Zle_Qle; lia).
    rewrite inject_Z_plus in H. change (inject_Z 1) with 1 in H. lra.
Qed.

(** A node of the grid has itself as the nearest node. *)
Lemma quantize_index_grid : forall (s x : Q) (z : Z),
  0 < s -> x == inject_Z z * s -> quantize_index x s = z.
Proof.
  intros s x z Hs Hx. unfold quantize_index.
  assert (Hq : x / s == inject_Z z) by (rewrite Hx; field; lra).
  remember (x / s) as q eqn:Eq. clear Eq.
  apply q_floor_unique; lra.
Qed.

(** The midpoint between the nodes 0 and s is sent to the node s. *)
Lemma quantize_index_half : forall s x : Q,
  0 < s -> x == s * (1 # 2) -> quantize_index x s = 1%Z.
Proof.
  intros s x Hs Hx. unfold quantize_index.
  assert (Hq : x / s == 1 # 2) by (rewrite Hx; field; lra).
  remember (x / s) as q eqn:Eq. clear Eq.
  apply q_floor_unique; change (inject_Z 1) with 1; lra.
Qed.

Theorem quantize_idempotent : forall s x : Q,
  0 < s -> quantize (quantize x s) s = quantize x s.
Proof.
  intros s x Hs. unfold quantize at 1.
  rewrite (quantize_index_grid s (quantize x s) (quantize_index x s) Hs).
  - reflexivity.
  - unfold quantize. reflexivity.
Qed.

(** The promise for one number: the grid with step 2 * eps keeps it within eps. *)
Theorem quantize_within_eps : forall eps x : Q,
  0 < eps -> Qabs (x - quantize x (2 * eps)) <= eps.
Proof.
  intros eps x He.
  eapply Qle_trans; [apply quantize_error_le_half_step; lra |]. lra.
Qed.

(** At the midpoint the error is exactly half a step. *)
Theorem midpoint_error : forall s : Q, 0 < s ->
  Qabs (s * (1 # 2) - quantize (s * (1 # 2)) s) == s * (1 # 2).
Proof.
  intros s Hs. unfold quantize.
  rewrite (quantize_index_half s (s * (1 # 2)) Hs (Qeq_refl _)).
  assert (H : s * (1 # 2) - inject_Z 1 * s == - (s * (1 # 2)))
    by (change (inject_Z 1) with 1; ring).
  rewrite H, Qabs_opp. apply Qabs_pos. lra.
Qed.

(** The bound eps is attained: for the datum x = eps the error equals eps. *)
Theorem bound_attained : forall eps : Q, 0 < eps ->
  Qabs (eps - quantize eps (2 * eps)) == eps.
Proof.
  intros eps He. unfold quantize.
  assert (Hs : 0 < 2 * eps) by lra.
  assert (Hx : eps == 2 * eps * (1 # 2)) by ring.
  rewrite (quantize_index_half (2 * eps) eps Hs Hx).
  assert (H : eps - inject_Z 1 * (2 * eps) == - eps)
    by (change (inject_Z 1) with 1; ring).
  rewrite H, Qabs_opp. apply Qabs_pos. lra.
Qed.

(** A grid coarser than 2 * eps breaks the promise at its midpoint. *)
Theorem coarser_step_breaks_bound : forall eps s : Q, 0 < eps -> 2 * eps < s ->
  eps < Qabs (s * (1 # 2) - quantize (s * (1 # 2)) s).
Proof.
  intros eps s He Hs. rewrite midpoint_error by lra. lra.
Qed.

(* ========================================================================= *)
(* 2. The record                                                             *)
(* ========================================================================= *)

Definition indices (s : Q) (d : list Q) : list Z := map (fun x => quantize_index x s) d.

Definition restore (s : Q) (idx : list Z) : list Q := map (fun z => inject_Z z * s) idx.

(** The step in the record: its numerator and its denominator, each by the length code. *)
Definition step_code (s : Q) : list bool :=
  len_code (Z.to_nat (Qnum s)) ++ len_code (Pos.to_nat (Qden s)).

Definition dec_step (bits : list bool) : option (Q * list bool) :=
  match dec_len bits with
  | None => None
  | Some (a, s1) =>
      match dec_len s1 with
      | None => None
      | Some (b, s2) => Some (Z.of_nat a # Pos.of_nat b, s2)
      end
  end.

Definition step_header_length (s : Q) : nat :=
  (header_length (Z.to_nat (Qnum s)) + header_length (Pos.to_nat (Qden s)))%nat.

(** The record: the step 2 * eps, then the lossless record of the grid indices. *)
Definition compress_eps (p : nat) (eps : Q) (d : list Q) : list bool :=
  step_code (2 * eps) ++ compress p (indices (2 * eps) d).

(** The reader takes the record alone: the step, the code parameter, the length and the
    number of levels are read off the record. *)
Definition decompress_eps (bits : list bool) : option (list Q) :=
  match dec_step bits with
  | None => None
  | Some (s, rest) =>
      match decompress rest with
      | None => None
      | Some idx => Some (restore s idx)
      end
  end.

Lemma restore_indices : forall (s : Q) (d : list Q),
  restore s (indices s d) = map (fun x => quantize x s) d.
Proof.
  intros s d. unfold restore, indices. rewrite map_map. reflexivity.
Qed.

Lemma indices_restore : forall (s : Q) (idx : list Z),
  0 < s -> indices s (restore s idx) = idx.
Proof.
  intros s idx Hs. unfold indices, restore. rewrite map_map.
  induction idx as [|z r IH]; cbn [map]; [reflexivity |].
  rewrite IH. f_equal. apply quantize_index_grid; [exact Hs | reflexivity].
Qed.

Lemma indices_length : forall (s : Q) (d : list Q), length (indices s d) = length d.
Proof.
  intros s d. unfold indices. apply length_map.
Qed.

Lemma dec_step_step_code : forall (s : Q) (rest : list bool),
  0 < s -> dec_step (step_code s ++ rest) = Some (s, rest).
Proof.
  intros [n d] rest Hs. unfold dec_step, step_code. cbn [Qnum Qden].
  rewrite <- app_assoc, dec_len_len_code. cbv beta iota.
  rewrite dec_len_len_code. cbv beta iota.
  rewrite Pos2Nat.id. rewrite Z2Nat.id; [reflexivity |].
  unfold Qlt in Hs. cbn in Hs. lia.
Qed.

Lemma step_code_length : forall s : Q, length (step_code s) = step_header_length s.
Proof.
  intro s. unfold step_code, step_header_length.
  rewrite length_app, !len_code_length. reflexivity.
Qed.

(* ========================================================================= *)
(* 3. The promise: every restored number is within eps of the original       *)
(* ========================================================================= *)

(** What the reader returns, explicitly: every number moved to its nearest node. *)
Theorem decompress_eps_compress_eps : forall (p : nat) (eps : Q) (d : list Q),
  0 < eps ->
  decompress_eps (compress_eps p eps d) = Some (map (fun x => quantize x (2 * eps)) d).
Proof.
  intros p eps d He. unfold decompress_eps, compress_eps.
  rewrite dec_step_step_code by lra. cbv beta iota.
  rewrite decompress_compress. cbv beta iota.
  rewrite restore_indices. reflexivity.
Qed.

Theorem pointwise_within_eps : forall (eps : Q) (d : list Q), 0 < eps ->
  close_vec eps d (map (fun x => quantize x (2 * eps)) d).
Proof.
  intros eps d He. unfold close_vec.
  induction d as [|x r IH]; cbn [map]; constructor.
  - apply quantize_within_eps. exact He.
  - exact IH.
Qed.

(** ★ The second promise of the program: for every list of rational numbers, every
    tolerance eps > 0 and every code parameter, the reader returns a list of the same
    length in which every number is within eps of the original. *)
Theorem bounded_error_roundtrip : forall (p : nat) (eps : Q) (d : list Q),
  0 < eps ->
  exists d' : list Q,
    decompress_eps (compress_eps p eps d) = Some d' /\ close_vec eps d d'.
Proof.
  intros p eps d He. exists (map (fun x => quantize x (2 * eps)) d). split.
  - apply decompress_eps_compress_eps. exact He.
  - apply pointwise_within_eps. exact He.
Qed.

(** The same promise in the form used by a checker: whatever the reader returned. *)
Theorem decoded_within_eps : forall (p : nat) (eps : Q) (d d' : list Q),
  0 < eps -> decompress_eps (compress_eps p eps d) = Some d' -> close_vec eps d d'.
Proof.
  intros p eps d d' He H.
  rewrite decompress_eps_compress_eps in H by exact He. injection H as <-.
  apply pointwise_within_eps. exact He.
Qed.

Theorem decoded_length : forall (p : nat) (eps : Q) (d d' : list Q),
  0 < eps -> decompress_eps (compress_eps p eps d) = Some d' -> length d' = length d.
Proof.
  intros p eps d d' He H.
  rewrite decompress_eps_compress_eps in H by exact He. injection H as <-.
  apply length_map.
Qed.

(** Two series with one record are restored to one series. *)
Theorem same_record_same_restored : forall (p : nat) (eps : Q) (d1 d2 : list Q),
  0 < eps -> compress_eps p eps d1 = compress_eps p eps d2 ->
  map (fun x => quantize x (2 * eps)) d1 = map (fun x => quantize x (2 * eps)) d2.
Proof.
  intros p eps d1 d2 He H.
  pose proof (decompress_eps_compress_eps p eps d1 He) as H1.
  pose proof (decompress_eps_compress_eps p eps d2 He) as H2.
  rewrite H in H1. rewrite H1 in H2. injection H2 as H2. exact H2.
Qed.

(* ========================================================================= *)
(* 4. No loss on the second pass; data on the grid return exactly            *)
(* ========================================================================= *)

(** Restored data are a fixed point: compressing them again, with any code parameter,
    returns them exactly — the error does not accumulate over generations. *)
Theorem recompress_stable : forall (p p' : nat) (eps : Q) (d d' : list Q),
  0 < eps ->
  decompress_eps (compress_eps p eps d) = Some d' ->
  decompress_eps (compress_eps p' eps d') = Some d'.
Proof.
  intros p p' eps d d' He H.
  rewrite decompress_eps_compress_eps in H by exact He. injection H as <-.
  rewrite decompress_eps_compress_eps by exact He. f_equal.
  rewrite map_map. apply map_ext. intro x. apply quantize_idempotent. lra.
Qed.

Definition on_grid (s x : Q) : Prop := exists z : Z, x == inject_Z z * s.

(** Data that lie on the grid are returned exactly (as rational numbers). *)
Theorem grid_data_exact : forall (p : nat) (eps : Q) (d : list Q),
  0 < eps -> Forall (on_grid (2 * eps)) d ->
  exists d' : list Q,
    decompress_eps (compress_eps p eps d) = Some d' /\ Forall2 Qeq d d'.
Proof.
  intros p eps d He Hg. exists (map (fun x => quantize x (2 * eps)) d). split.
  - apply decompress_eps_compress_eps. exact He.
  - assert (Hs : 0 < 2 * eps) by lra.
    induction Hg as [|x r [z Hz] Hr IH]; cbn [map]; constructor; [| exact IH].
    unfold quantize. rewrite (quantize_index_grid (2 * eps) x z Hs Hz). exact Hz.
Qed.

(** Integers at eps = 1/2: the lossless mode is a special case of the bounded one. *)
Theorem integer_data_exact : forall (p : nat) (l : list Z),
  exists d' : list Q,
    decompress_eps (compress_eps p (1 # 2) (map inject_Z l)) = Some d' /\
    Forall2 Qeq (map inject_Z l) d'.
Proof.
  intros p l. apply grid_data_exact; [reflexivity |].
  apply Forall_forall. intros x Hx. apply in_map_iff in Hx. destruct Hx as [z [<- _]].
  exists z. ring.
Qed.

(* ========================================================================= *)
(* 5. The sum of squared errors                                              *)
(* ========================================================================= *)

Fixpoint sq_error (d d' : list Q) : Q :=
  match d, d' with
  | x :: r, x' :: r' => (x - x') * (x - x') + sq_error r r'
  | _, _ => 0
  end.

Lemma square_le : forall a e : Q, Qabs a <= e -> a * a <= e * e.
Proof.
  intros a e H. apply Qabs_Qle_condition in H. destruct H as [H1 H2]. nra.
Qed.

Theorem sq_error_le : forall (eps : Q) (d d' : list Q), close_vec eps d d' ->
  sq_error d d' <= inject_Z (Z.of_nat (length d)) * (eps * eps).
Proof.
  intros eps d d' H. unfold close_vec in H.
  induction H as [|x x' r r' Hx Hr IH].
  - cbn [sq_error length]. change (inject_Z (Z.of_nat 0)) with 0. lra.
  - cbn [sq_error]. rewrite inject_len_cons.
    pose proof (square_le (x - x') eps Hx) as Hs.
    remember (eps * eps) as E eqn:EE. clear EE.
    remember ((x - x') * (x - x')) as A eqn:EA. clear EA.
    lra.
Qed.

Theorem bounded_sq_error : forall (p : nat) (eps : Q) (d d' : list Q),
  0 < eps -> decompress_eps (compress_eps p eps d) = Some d' ->
  sq_error d d' <= inject_Z (Z.of_nat (length d)) * (eps * eps).
Proof.
  intros p eps d d' He H. apply sq_error_le.
  exact (decoded_within_eps p eps d d' He H).
Qed.

(* ========================================================================= *)
(* 6. The length of the record                                               *)
(* ========================================================================= *)

Theorem compress_eps_length : forall (p : nat) (eps : Q) (d : list Q),
  length (compress_eps p eps d) =
    (step_header_length (2 * eps) + length (compress p (indices (2 * eps) d)))%nat.
Proof.
  intros p eps d. unfold compress_eps.
  rewrite length_app, step_code_length. reflexivity.
Qed.

(** A number within M steps of zero has its node within M steps of zero. *)
Lemma quantize_index_bound : forall (s x : Q) (M : Z), 0 < s ->
  Qabs x <= inject_Z M * s -> (Z.abs (quantize_index x s) <= M)%Z.
Proof.
  intros s x M Hs Hx. unfold quantize_index.
  apply Qabs_Qle_condition in Hx. destruct Hx as [Hlo Hhi].
  assert (Hq1 : x / s <= inject_Z M) by (apply Qle_shift_div_r; assumption).
  assert (Hq2 : - inject_Z M <= x / s).
  { apply Qle_shift_div_l; [exact Hs |]. lra. }
  remember (x / s) as q eqn:Eq. clear Eq.
  destruct (q_floor_bounds (q + (1 # 2))) as [Flo Fhi].
  remember (q_floor (q + (1 # 2))) as m eqn:Em. clear Em.
  apply Z.abs_le. split.
  - destruct (Z_le_gt_dec (- M) m) as [H | H]; [exact H | exfalso].
    assert (H' : inject_Z (m + 1) <= inject_Z (- M)) by (rewrite <- Zle_Qle; lia).
    rewrite inject_Z_plus, inject_Z_opp in H'. change (inject_Z 1) with 1 in H'. lra.
  - destruct (Z_le_gt_dec m M) as [H | H]; [exact H | exfalso].
    assert (H' : inject_Z (M + 1) <= inject_Z m) by (rewrite <- Zle_Qle; lia).
    rewrite inject_Z_plus in H'. change (inject_Z 1) with 1 in H'. lra.
Qed.

(** The length of the record through the ratio of the range of the data to the step:
    if every number is within M steps of zero, the record is no longer than the header
    of the step plus the worst case of the lossless record for integers up to M. *)
Theorem compress_eps_length_le : forall (p : nat) (eps : Q) (d : list Q) (M : Z),
  0 < eps -> (0 <= M)%Z ->
  (forall x, In x d -> Qabs x <= inject_Z M * (2 * eps)) ->
  (length (compress_eps p eps d) <=
     step_header_length (2 * eps)
     + (S p + header_length (length d) + header_length (2 ^ levels (length d))
        + 2 ^ levels (length d) * (4 * Z.to_nat M / 2 ^ p + 1 + p)))%nat.
Proof.
  intros p eps d M He HM Hd. rewrite compress_eps_length.
  apply Nat.add_le_mono_l.
  rewrite <- (indices_length (2 * eps) d).
  apply compress_length_le; [exact HM |].
  intros z Hz. unfold indices in Hz. apply in_map_iff in Hz.
  destruct Hz as [x [<- Hx]].
  apply quantize_index_bound; [lra | apply Hd; exact Hx].
Qed.

(* ========================================================================= *)
(* 7. Executable examples                                                    *)
(* ========================================================================= *)

Definition demo_series : list Q := [1 # 3; 22 # 7; -5 # 2; 7 # 10; 0; 314 # 100; -1 # 8].

(** Tolerance 1/20: the grid has step 1/10; the reader returns the nodes. *)
Example bounded_example :
  decompress_eps (compress_eps 2 (1 # 20) demo_series)
  = Some (map (fun z => inject_Z z * (2 * (1 # 20))) [3; 31; -25; 7; 0; 31; -1]%Z).
Proof. vm_compute. reflexivity. Qed.

(** The same series at three tolerances (the code parameter is named in every line):
    a looser tolerance gives a shorter record. *)
Example tolerance_and_length :
  (length (compress_eps 1 (1 # 2) demo_series),
   length (compress_eps 4 (1 # 20) demo_series),
   length (compress_eps 6 (1 # 200) demo_series)) = (49, 87, 138)%nat.
Proof. vm_compute. reflexivity. Qed.

(** The sum of squared errors at tolerance 1/20 is known exactly; the bound of
    bounded_sq_error for seven numbers is 7 * (1/20)^2 = 7/400. *)
Example bounded_example_sq_error :
  sq_error demo_series (map (fun x => quantize x (2 * (1 # 20))) demo_series)
  == 91249 # 17640000.
Proof. vm_compute. reflexivity. Qed.

(** Integers at tolerance 1/2 come back as the same integers. *)
Example integer_example :
  decompress_eps (compress_eps 1 (1 # 2) (map inject_Z [5; 3; -5; 2; 0; 0; 10]%Z))
  = Some (map (fun z => inject_Z z * (2 * (1 # 2))) [5; 3; -5; 2; 0; 0; 10]%Z).
Proof. vm_compute. reflexivity. Qed.
