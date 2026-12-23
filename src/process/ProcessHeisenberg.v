(* ========================================================================= *)
(*  HEISENBERG — Uncertainty Principle from P2 Complementarity              *)
(*                                                                          *)
(*  P2: complementary aspects cannot be simultaneously known.               *)
(*  Position (Geom) and momentum (Gauge) are complementary.                 *)
(*  The adjunction defect between them = uncertainty bound.                 *)
(*                                                                          *)
(*  Proved: defect >= 0 always, and 1/2 for one edge of length 1.          *)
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
From ToS Require Import process.ProcessGGAdjProcess.
From ToS Require Import process.ProcessUniversalAdjunction.
From ToS Require Import process.ProcessIntrinsicDefect.

Open Scope Q_scope.

(* ================================================================== *)
(*  Part I: Position and Momentum as Complementary  (~8 lemmas)        *)
(* ================================================================== *)

(** Position description = geometry: edge lengths encode distances *)
(** An edge of length l = a position measurement with precision l *)
Definition position_info (G : QGeometry) : Q :=
  geom_total_length G.

(** Momentum description = gauge: link variables encode field strengths *)
(** A link variable lv = a momentum measurement *)
Fixpoint sum_link_abs (links : list Q) : Q :=
  match links with
  | nil => 0
  | l :: rest => Qabs l + sum_link_abs rest
  end.

Definition gauge_total_strength (gc : GaugeConfig) : Q :=
  sum_link_abs (gc_links gc).

Definition momentum_info (gc : GaugeConfig) : Q :=
  gauge_total_strength gc.

(** Position info is nonneg *)
Lemma position_info_nonneg : forall G,
  0 <= position_info G.
Proof.
  intro G. unfold position_info. apply geom_total_length_nonneg.
Qed.

(** Empty geometry = no position info *)
Lemma position_info_empty : forall n,
  position_info (empty_geom n) == 0.
Proof.
  intro n. unfold position_info. apply empty_geom_length.
Qed.

(** Single edge = unit of position info *)
Lemma position_info_single : forall len Hpos,
  position_info (single_edge_geom len Hpos) == len.
Proof.
  intros. unfold position_info. apply single_edge_length.
Qed.

(** Round trip loses position info: G -> F(G) -> G(F(G)) *)
(** All edges become 1/2 regardless of original length *)
Lemma round_trip_loses_info : forall Geo e,
  In e (geom_edges (G_obj (F_obj Geo))) ->
  edge_length e == effective_length 1.
Proof.
  intros Geo e Hin. exact (GF_all_lengths_half Geo e Hin).
Qed.

(** Round trip preserves vertices but not lengths *)
Lemma round_trip_preserves_structure : forall G,
  geom_nvertices (G_obj (F_obj G)) = geom_nvertices G.
Proof.
  intro G. apply GF_nvertices.
Qed.

(** Effective length at 1 = 1/2: the fundamental compression *)
Lemma fundamental_compression :
  effective_length 1 == 1 # 2.
Proof.
  apply effective_length_one.
Qed.

(** Position and momentum are COMPLEMENTARY (P2):
    Going position -> momentum -> position loses information.
    The amount lost = intrinsic_defect. *)
Lemma complementarity_means_loss : forall G,
  intrinsic_defect G == Qabs (geom_total_length G -
    geom_total_length (round_trip_geom G)).
Proof.
  intro G. apply defect_characterization.
Qed.

(* ================================================================== *)
(*  Part II: The Uncertainty Product  (~10 lemmas)                     *)
(* ================================================================== *)

(** round_trip_length_defect is another name for intrinsic_defect *)
(** defect = |length G - length round_trip(G)| = info lost in the round trip *)
(** Reading: the counterpart of Dx * Dp; no product of two quantities is formed *)
Definition round_trip_length_defect (G : QGeometry) : Q :=
  intrinsic_defect G.

(** The uncertainty product is BOUNDED BELOW *)
Theorem uncertainty_nonneg : forall G,
  0 <= round_trip_length_defect G.
Proof.
  intro G. unfold round_trip_length_defect. apply intrinsic_defect_nonneg.
Qed.

(** Trivial geometry: no position info = no uncertainty *)
(** Empty geometry = no measurement = trivially consistent *)
Theorem uncertainty_zero_trivial : forall n,
  round_trip_length_defect (empty_geom n) == 0.
Proof.
  intro n. unfold round_trip_length_defect. apply defect_empty.
Qed.

(** For unit edge: uncertainty = |1 - 1/2| = 1/2 *)
Lemma uncertainty_unit_edge :
  round_trip_length_defect (single_edge_geom 1 q_one_pos) == 1 # 2.
Proof.
  unfold round_trip_length_defect.
  rewrite defect_single_edge.
  assert (H : 1 - (1 # 2) == 1 # 2) by ring.
  rewrite H. rewrite Qabs_pos; lra.
Qed.

(** For any single edge: uncertainty = |len - 1/2| *)
Lemma uncertainty_single_edge : forall len Hpos,
  round_trip_length_defect (single_edge_geom len Hpos) == Qabs (len - (1 # 2)).
Proof.
  intros. unfold round_trip_length_defect. apply defect_single_edge.
Qed.

(** Uncertainty bounded by geometry size *)
Lemma uncertainty_bounded : forall G,
  round_trip_length_defect G <=
    geom_total_length G + geom_total_length (round_trip_geom G).
Proof.
  intro G. unfold round_trip_length_defect. apply defect_bounded_by_length.
Qed.

(** ★★★ THE HEISENBERG BOUND ★★★ *)
(** For one edge of length 1: round_trip_length_defect > 0 *)
(** The value depends on the geometry: for one edge of length 1/2 it is 0
    (uncertainty_single_edge), so there is no common positive minimum. *)
Theorem unit_edge_defect_positive :
  0 < round_trip_length_defect (single_edge_geom 1 q_one_pos).
Proof.
  unfold round_trip_length_defect. apply defect_nontrivial.
Qed.

(** For one edge of length 1 the value is 1/2 in lattice units (it is not a minimum) *)
(** Reading (horizon): the counterpart of hbar/2 in Dx * Dp >= hbar/2 *)
Definition h_bar_lattice : Q := 1 # 2.

Theorem heisenberg_concrete :
  round_trip_length_defect (single_edge_geom 1 q_one_pos) == h_bar_lattice.
Proof.
  unfold h_bar_lattice. apply uncertainty_unit_edge.
Qed.

(** The uncertainty is a metric: satisfies triangle inequality *)
Lemma uncertainty_triangle : forall G1 G2,
  round_trip_length_defect G1 <=
    geom_distance G1 G2 + geom_distance G2 (round_trip_geom G1).
Proof.
  intros G1 G2. unfold round_trip_length_defect, intrinsic_defect.
  apply geom_distance_triangle.
Qed.

(* ================================================================== *)
(*  Part III: Why This Is Heisenberg  (~5 lemmas)                      *)
(* ================================================================== *)

(** Standard Heisenberg: Dx * Dp >= hbar/2
    Our version:         defect(G) = 1/2 for one edge of length 1

    The correspondence (a reading, not a statement of this file):
    Dx = position imprecision = info in Geom not recoverable from Gauge
    Dp = momentum imprecision = info in Gauge not recoverable from Geom
    Dx * Dp ~ info lost in round trip = intrinsic_defect
    hbar/2 ~ 1/2, which comes from effective_length v = 1/(1 + |v|) at v = 1 *)

Theorem heisenberg_interpretation :
  (* Geom = position space *)
  (* Gauge = momentum space *)
  (* F: Geom -> Gauge = extract momentum from geometry *)
  (* G: Gauge -> Geom = reconstruct position from momentum *)
  (* G(F(G)) != G = information lost = uncertainty *)
  (* Proved: for one edge of length 1 the info lost is 1/2 *)
  (*                                                    *)
  (* That this loss is the uncertainty of quantum mechanics is a reading: *)
  (* the statement contains only the defect, *)
  (* without Dx, Dp and their product. *)
  (0 < intrinsic_defect (single_edge_geom 1 q_one_pos)) /\
  (intrinsic_defect (single_edge_geom 1 q_one_pos) == 1 # 2).
Proof.
  split.
  - apply defect_nontrivial.
  - rewrite defect_single_edge.
    assert (H : 1 - (1 # 2) == 1 # 2) by ring.
    rewrite H. rewrite Qabs_pos; lra.
Qed.

(** What is proved and what is chosen *)
(** P2 -> complementary aspects exist (principle, not in the statement) *)
(** Complementary = adjunction (reading) *)
(** Adjunction has defect >= 0 (proven, Phase 14A) *)
(** Defect > 0 for one edge of length 1 (proven, Phase 37) *)
(** Defect = uncertainty (interpretation) *)
(** Chosen: effective_length v = 1/(1 + |v|); the value 1/2 comes from this formula. *)

Theorem defect_sign_and_zero_facts :
  (* Proved: defect >= 0, = 0 on empty geometries, > 0 for one edge of length 1 *)
  (* P2 is not in the statement; the link to it is a reading *)
  (forall G, 0 <= intrinsic_defect G) /\
  (forall n, intrinsic_defect (empty_geom n) == 0) /\
  (0 < intrinsic_defect (single_edge_geom 1 q_one_pos)).
Proof.
  split; [| split].
  - apply intrinsic_defect_nonneg.
  - apply defect_empty.
  - apply defect_nontrivial.
Qed.

(* ================================================================== *)
(*  Part IV: Connection to Physics  (~5 lemmas)                        *)
(* ================================================================== *)

(** Energy-time uncertainty: a reading by analogy, not formalized here *)
(** E and t are complementary (P2) *)
(** An adjunction between energy-space and time-space is not built in this file *)
(** Expected relation: DE * Dt >= hbar/2 *)

(** Programme: position-momentum and energy-time, both read from P2 *)
(** Different complementary PAIRS; the same adjunction structure is expected *)
(** Proved below: only the value for one edge of length 1 *)

Theorem unit_edge_defect_half :
  (* In view (horizon): Dx*Dp >= hbar/2 -- position/momentum complementarity *)
  (* DE*Dt >= hbar/2 -- energy/time complementarity *)
  (* DJ_x*DJ_y >= 1/2|<J_z>| -- angular momentum complementarity *)
  (* Proved here: 1/2 is positive and equals the defect *)
  (* of one edge of length 1; *)
  (* the other pairs and a common minimum are not stated *)
  (0 < h_bar_lattice) /\
  (round_trip_length_defect (single_edge_geom 1 q_one_pos) == h_bar_lattice).
Proof.
  split.
  - unfold h_bar_lattice. lra.
  - apply heisenberg_concrete.
Qed.

(** Round trip defect is stable under vertex count change *)
Lemma defect_preserves_vertices : forall G,
  geom_nvertices (round_trip_geom G) = geom_nvertices G.
Proof.
  intro G. apply round_trip_nvertices.
Qed.

(** Adjunction defect for unit is already zero = F,G are exact on round trips *)
Lemma adjunction_exact_on_round_trip : forall G,
  adj_defect_unit (G_obj (F_obj G)) == 0.
Proof.
  intro G. apply defect_unit_GF.
Qed.

(** The INTRINSIC defect is what matters: non-zero for one edge of length 1 *)
Lemma intrinsic_vs_adjunction :
  (* adj_defect_unit measures distance of edges from 1/2 *)
  (* intrinsic_defect measures distance G vs round_trip(G) *)
  (* For round_trip(G): adj_defect = 0 (edges already 1/2) *)
  (* For one edge of length 1: intrinsic_defect > 0 (original != round trip) *)
  (* The INTRINSIC defect captures the P2 complementarity *)
  (adj_defect_unit (G_obj (F_obj (single_edge_geom 1 q_one_pos))) == 0) /\
  (0 < intrinsic_defect (single_edge_geom 1 q_one_pos)).
Proof.
  split.
  - apply defect_unit_GF.
  - apply defect_nontrivial.
Qed.

Theorem phase_44_heisenberg_complete :
  (* Reading: Heisenberg uncertainty = adjunction defect *)
  (* Proved: 1/2 for one edge of length 1, >= 0 always, 0 on empty geometries *)
  (* P2 is not in the statement *)
  (0 < round_trip_length_defect (single_edge_geom 1 q_one_pos)) /\
  (round_trip_length_defect (single_edge_geom 1 q_one_pos) == h_bar_lattice) /\
  (forall G, 0 <= round_trip_length_defect G) /\
  (forall n, round_trip_length_defect (empty_geom n) == 0).
Proof.
  split; [| split; [| split]].
  - apply unit_edge_defect_positive.
  - apply heisenberg_concrete.
  - apply uncertainty_nonneg.
  - apply uncertainty_zero_trivial.
Qed.
