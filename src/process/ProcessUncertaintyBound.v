(* ========================================================================= *)
(*  UNCERTAINTY BOUND — Defect of a Single Edge, Numbers Named hbar         *)
(*                                                                          *)
(*  The defect of one edge of length l is |l - 1/2|: it is 0 at l = 1/2,    *)
(*  1/2 at l = 1 and at least 1/2 for l >= 1. The least value is 0.         *)
(*  Every example computed in this file is a single edge.                   *)
(*                                                                          *)
(*  STATUS: 22 Qed, 0 Admitted                                              *)
(*  AXIOMS: none                                                            *)
(* ========================================================================= *)

From Stdlib Require Import QArith QArith_base Qabs.
From Stdlib Require Import Lqa.
From Stdlib Require Import List.
Import ListNotations.
From ToS Require Import process.ProcessCore process.ProcessBounds.
From ToS Require Import process.ProcessGeomCategory.
From ToS Require Import process.ProcessGaugeCategory.
From ToS Require Import process.ProcessGeomGaugeFunctor.
From ToS Require Import process.ProcessUniversalAdjunction.
From ToS Require Import process.ProcessIntrinsicDefect.
From ToS Require Import process.ProcessHeisenberg.

Open Scope Q_scope.

(* ================================================================== *)
(*  Part I: Defect for Single Edges  (9 lemmas)                        *)
(* ================================================================== *)

(** For single edge of length l: defect = |l - 1/2| *)
(** l = 1: defect = 1/2 *)
(** l = 2: defect = 3/2 (larger) *)
(** l = 1/2: defect = 0 (minimum!) *)

(** Helper: 2 > 0 *)
Lemma q_two_pos : 0 < (2 : Q).
Proof. reflexivity. Qed.

(** Helper: 1/2 > 0 *)
Lemma q_half_pos : 0 < (1 # 2 : Q).
Proof. reflexivity. Qed.

(** Helper: 3 > 0 *)
Lemma q_three_pos : 0 < (3 : Q).
Proof. reflexivity. Qed.

(** Defect for edge of length 2 *)
Lemma defect_length_2 :
  round_trip_length_defect (single_edge_geom 2 q_two_pos) == 3 # 2.
Proof.
  unfold round_trip_length_defect.
  rewrite defect_single_edge.
  assert (H : 2 - (1 # 2) == 3 # 2) by ring.
  rewrite H. rewrite Qabs_pos; lra.
Qed.

(** Defect for edge of length 1/2: the MINIMUM *)
Lemma defect_length_half :
  round_trip_length_defect (single_edge_geom (1 # 2) q_half_pos) == 0.
Proof.
  unfold round_trip_length_defect.
  rewrite defect_single_edge.
  assert (H : (1 # 2) - (1 # 2) == 0) by ring.
  rewrite H. rewrite Qabs_pos; lra.
Qed.

(** Defect for edge of length 3 *)
Lemma defect_length_3 :
  round_trip_length_defect (single_edge_geom 3 q_three_pos) == 5 # 2.
Proof.
  unfold round_trip_length_defect.
  rewrite defect_single_edge.
  assert (H : 3 - (1 # 2) == 5 # 2) by ring.
  rewrite H. rewrite Qabs_pos; lra.
Qed.

(** Defect INCREASES with edge length for l > 1/2 *)
Lemma defect_increases_above_half : forall l1 l2 H1 H2,
  1 # 2 <= l1 -> l1 <= l2 ->
  round_trip_length_defect (single_edge_geom l1 H1) <=
  round_trip_length_defect (single_edge_geom l2 H2).
Proof.
  intros l1 l2 H1 H2 Hl1 Hle.
  unfold round_trip_length_defect.
  rewrite defect_single_edge. rewrite defect_single_edge.
  rewrite Qabs_pos; [| lra].
  rewrite Qabs_pos; [| lra].
  lra.
Qed.

(** The minimum defect for single edges is 0, achieved at l = 1/2 *)
Lemma minimum_defect_at_half : forall len Hpos,
  0 <= round_trip_length_defect (single_edge_geom len Hpos).
Proof.
  intros. unfold round_trip_length_defect. apply intrinsic_defect_nonneg.
Qed.

(** For l != 1/2, defect is strictly positive *)
Lemma defect_positive_away_from_half : forall len Hpos,
  ~(len == 1 # 2) ->
  0 < round_trip_length_defect (single_edge_geom len Hpos).
Proof.
  intros len Hpos Hne.
  unfold round_trip_length_defect.
  rewrite defect_single_edge.
  destruct (Qlt_le_dec len (1 # 2)) as [Hlt | Hge].
  - rewrite Qabs_neg; lra.
  - assert (Hgt : len > 1 # 2).
    { destruct (Qeq_dec len (1 # 2)) as [Heq | Hneq].
      - contradiction.
      - lra. }
    rewrite Qabs_pos; lra.
Qed.

(* ================================================================== *)
(*  Part II: The Numbers Named hbar  (4 lemmas)                        *)
(* ================================================================== *)

(** h_bar_full is set to 1 by definition, not obtained from a defect *)
(** The least defect of a single edge is 0 (defect_length_half) *)
(** At length 1 the defect is 1/2, and 1 = 2 * (1/2) *)

Definition h_bar_full : Q := 1.

Theorem h_bar_full_eq_2_lattice :
  h_bar_full == 2 * h_bar_lattice.
Proof.
  unfold h_bar_full, h_bar_lattice. ring.
Qed.

(** 1/2 = 1/2: both sides are definitions, no minimum is stated *)
Theorem h_bar_full_half_eq_lattice :
  h_bar_full / 2 == h_bar_lattice.
Proof.
  unfold h_bar_full, h_bar_lattice. vm_compute. reflexivity.
Qed.

(** The defect of the edge of length 1 is at least 1/2 (it equals 1/2) *)
Theorem unit_edge_defect_ge_half :
  round_trip_length_defect (single_edge_geom 1 q_one_pos) >= h_bar_full / 2.
Proof.
  rewrite h_bar_full_half_eq_lattice.
  rewrite uncertainty_unit_edge.
  unfold h_bar_lattice. apply Qle_refl.
Qed.

(** For any edge >= 1, uncertainty >= hbar/2 *)
Lemma uncertainty_ge_hbar_half : forall len Hpos,
  1 <= len ->
  round_trip_length_defect (single_edge_geom len Hpos) >= h_bar_lattice.
Proof.
  intros len Hpos Hge.
  unfold round_trip_length_defect. rewrite defect_single_edge.
  unfold h_bar_lattice.
  rewrite Qabs_pos; [| lra].
  lra.
Qed.

(* ================================================================== *)
(*  Part III: Uncertainty as Process  (5 lemmas)                       *)
(* ================================================================== *)

(** The uncertainty at each resolution K *)
Definition uncertainty_process
  (geom_family : nat -> QGeometry) : RealProcess :=
  fun K => round_trip_length_defect (geom_family K).

(** Uncertainty process is well-defined *)
Lemma uncertainty_process_at : forall geom_family K,
  process_at (uncertainty_process geom_family) K =
  round_trip_length_defect (geom_family K).
Proof.
  intros. unfold process_at, uncertainty_process. reflexivity.
Qed.

(** Uncertainty is nonneg at every scale *)
Lemma uncertainty_nonneg_at_every_K : forall geom_family K,
  0 <= uncertainty_process geom_family K.
Proof.
  intros. unfold uncertainty_process. apply uncertainty_nonneg.
Qed.

(** Constant geometry family: constant uncertainty *)
Lemma uncertainty_const_family : forall G K1 K2,
  uncertainty_process (fun _ => G) K1 ==
  uncertainty_process (fun _ => G) K2.
Proof.
  intros. unfold uncertainty_process. reflexivity.
Qed.

(** Constant family is Cauchy *)
Lemma uncertainty_const_cauchy : forall G,
  is_Cauchy (uncertainty_process (fun _ => G)).
Proof.
  intros G.
  (* uncertainty_process (fun _ => G) is, by computation, const_process (round_trip_length_defect G) *)
  exact (const_is_Cauchy (round_trip_length_defect G)).
Qed.

(** A constant family: the single edge of length 1 at every K *)
(** Its defect is positive at every K *)
(** The edge of length 1/2 has defect 0 (defect_length_half) *)
Lemma unit_edge_const_family_defect_pos : forall K,
  0 < uncertainty_process (fun _ => single_edge_geom 1 q_one_pos) K.
Proof.
  intros K. unfold uncertainty_process.
  apply unit_edge_defect_positive.
Qed.

(* ================================================================== *)
(*  Part IV: Readings beside Standard QM  (4 lemmas)                   *)
(* ================================================================== *)

(** Standard QM: Dx*Dp >= hbar/2 from [x,p] = ihbar (commutator) *)
(** Here: the defect of every geometry is >= 0 (uncertainty_nonneg) *)

(** Reading (horizon), not a statement of this file: *)
(** x and p that do not commute are set beside *)
(** a round trip that does not close *)
(** Neither a commutator nor a linearization is defined here *)

Theorem h_bar_full_is_1 :
  (* The statement is h_bar_full == 1, true by definition *)
  (* The slope of |l - 1/2| *)
  (* and the relation [x,p] = ihbar *)
  (* are not stated in this file: *)
  (* neither a derivative nor a commutator is defined here *)
  h_bar_full == 1.
Proof.
  unfold h_bar_full. reflexivity.
Qed.

(** The next theorem states three facts: 1/2 is positive, the defect of *)
(** the edge of length 1 is 1/2, the defect of any geometry is >= 0 *)
(** Motive (horizon): P2 -> complementarity -> adjunction -> defect *)
(** This path is not proved here, *)
(** and no commutator relation is obtained in this file *)

Theorem unit_edge_defect_value_and_nonneg :
  (* Standard QM: [x,p] = ihbar (POSTULATED) -> DxDp >= hbar/2 *)
  (* Here: three facts about the defect, listed below *)
  (* The commutator, position and momentum *)
  (* do not occur in the statement; *)
  (* the comparison is a reading (horizon) *)
  (0 < h_bar_lattice) /\
  (round_trip_length_defect (single_edge_geom 1 q_one_pos) == h_bar_lattice) /\
  (forall G, 0 <= round_trip_length_defect G).
Proof.
  split; [| split].
  - unfold h_bar_lattice. lra.
  - apply heisenberg_concrete.
  - apply uncertainty_nonneg.
Qed.

(** The inequality 0 < 1/2; no connection of the phases is stated *)
Theorem half_pos_restated :
  (* The statement is 0 < 1/2 and nothing more *)
  (* Phase 44 (defect) and Phase 45 (Born rule) *)
  (* are not connected by it *)
  (* Reading through P2 and L3: horizon *)
  0 < 1#2.
Proof. vm_compute. reflexivity. Qed.

Theorem phase_44_uncertainty_complete :
  (* The edge of length 1 has defect 1/2 *)
  (* 1 = 2 * (1/2), both numbers are definitions *)
  (* 1/2 is positive *)
  (* The defect of any geometry is >= 0 *)
  (* Not a member: defect > 0 for l != 1/2 (defect_positive_away_from_half) *)
  (round_trip_length_defect (single_edge_geom 1 q_one_pos) == h_bar_lattice) /\
  (h_bar_full == 2 * h_bar_lattice) /\
  (0 < h_bar_lattice) /\
  (forall G, 0 <= round_trip_length_defect G).
Proof.
  split; [| split; [| split]].
  - apply heisenberg_concrete.
  - apply h_bar_full_eq_2_lattice.
  - unfold h_bar_lattice. lra.
  - apply uncertainty_nonneg.
Qed.
