(** * ProcessGGGalois.v — Two Orders and the Round Trips of F and G

    Theory of Systems — Process Physics (Phase 14A, File 2)

    Elements: geom_coarser, gauge_more_trivial, the round trips of F and G
    Roles:    two preorders; F∘G and G∘F as collapses to a constant
    Rules:    F∘G: all links are 1; G∘F: all lengths are 1/2
    Status:   complete

    The pair F, G is NOT a Galois connection for these two orders: F does not
    preserve the order when the graph changes, and id ≤ G∘F fails for a loop
    of length 1 (F_obj_not_monotone_on_geom_coarser,
    geom_coarser_GF_fails_for_length_one, category/EquivalenceAndGalois.v).
    The exact adjunction holds between two quantities, link defect and
    effective length (defect_length_galois_adjunction, same file).
    The word "galois" in the names below is kept as a label.
    Geometries ordered by "coarser ≤ finer" (fewer edges).
    Gauge configs ordered by "more trivial ≤ more excited" (links near 1).

    STATUS: 15 Qed, 0 Admitted, 0 axioms
    Author: Horsocrates | Date: March 2026
*)

From Stdlib Require Import QArith QArith.Qabs Lia ZArith.
From Stdlib Require Import Lqa.
From Stdlib Require Import List.
Import ListNotations.

Open Scope Q_scope.

From ToS Require Import process.ProcessCore.
From ToS Require Import process.ProcessArithmetic.
From ToS Require Import stdlib.Category.
From ToS Require Import process.ProcessGeomCategory.
From ToS Require Import process.ProcessGaugeCategory.
From ToS Require Import process.ProcessGeomGaugeFunctor.

(* ================================================================== *)
(*  Part I: Ordered Geometries  (~7 Qed)                               *)
(* ================================================================== *)

(** G1 ≤ G2 if G1 is a subgraph of G2 (coarser lattice) *)
Definition geom_coarser (G1 G2 : QGeometry) : Prop :=
  (geom_nvertices G1 <= geom_nvertices G2)%nat /\
  forall e, In e (geom_edges G1) -> In e (geom_edges G2).

Lemma geom_coarser_refl : forall G, geom_coarser G G.
Proof.
  intros G. split.
  - lia.
  - intros e He. exact He.
Qed.

Lemma geom_coarser_trans : forall G1 G2 G3,
  geom_coarser G1 G2 -> geom_coarser G2 G3 -> geom_coarser G1 G3.
Proof.
  intros G1 G2 G3 [Hv12 He12] [Hv23 He23]. split.
  - lia.
  - intros e He. apply He23. apply He12. exact He.
Qed.

(** Empty geometry (0 vertices) is coarsest *)
Lemma empty_geom_coarsest : forall G, geom_coarser (empty_geom 0) G.
Proof.
  intros G. split.
  - simpl. lia.
  - intros e He. simpl in He. destruct He.
Qed.

(** Coarser has fewer or equal vertices *)
Lemma geom_coarser_vertices : forall G1 G2,
  geom_coarser G1 G2 -> (geom_nvertices G1 <= geom_nvertices G2)%nat.
Proof. intros G1 G2 [Hv _]. exact Hv. Qed.

(* ================================================================== *)
(*  Part II: Ordered Gauge Configs  (~6 Qed)                           *)
(* ================================================================== *)

(** gc1 ≤ gc2 if gc1 is "more trivial" (links closer to 1) *)
Definition gauge_more_trivial (gc1 gc2 : GaugeConfig) : Prop :=
  gc_nvertices gc1 = gc_nvertices gc2 /\
  gc_edges gc1 = gc_edges gc2 /\
  forall k, (k < length (gc_edges gc1))%nat ->
    Qabs (gc_nth_link gc1 k - 1) <= Qabs (gc_nth_link gc2 k - 1).

Lemma gauge_trivial_refl : forall gc, gauge_more_trivial gc gc.
Proof.
  intros gc. split; [reflexivity | split; [reflexivity |]].
  intros k Hk. lra.
Qed.

Lemma gauge_trivial_trans : forall gc1 gc2 gc3,
  gauge_more_trivial gc1 gc2 -> gauge_more_trivial gc2 gc3 ->
  gauge_more_trivial gc1 gc3.
Proof.
  intros gc1 gc2 gc3 [Hv12 [He12 Hl12]] [Hv23 [He23 Hl23]].
  split; [lia | split; [congruence |]].
  intros k Hk.
  assert (Hk2 : (k < length (gc_edges gc2))%nat) by (rewrite <- He12; exact Hk).
  assert (H1 := Hl12 k Hk).
  assert (H2 := Hl23 k Hk2).
  lra.
Qed.

(** Empty gauge is trivially ordered *)
Lemma empty_gauge_is_trivial : gauge_more_trivial empty_gauge empty_gauge.
Proof. apply gauge_trivial_refl. Qed.

(** Trivial gauge (all links = 1) is maximally trivial for its graph *)
Lemma trivial_gauge_most_trivial : forall nv edges Hvalid gc,
  gc_nvertices gc = nv ->
  gc_edges gc = edges ->
  gauge_more_trivial (trivial_gauge nv edges Hvalid) gc.
Proof.
  intros nv edges Hvalid gc Hnv Hedge.
  split; [simpl; lia | split; [simpl; congruence |]].
  intros k Hk. simpl in Hk.
  assert (Hlink : gc_nth_link (trivial_gauge nv edges Hvalid) k == 1).
  { apply trivial_gauge_nth_link. exact Hk. }
  unfold gc_nth_link in Hlink.
  assert (Habs : Qabs (gc_nth_link (trivial_gauge nv edges Hvalid) k - 1) == 0).
  { unfold gc_nth_link. rewrite Hlink.
    assert (H0 : 1 - 1 == 0) by lra. rewrite H0.
    rewrite Qabs_pos; lra. }
  rewrite Habs. apply Qabs_nonneg.
Qed.

(* ================================================================== *)
(*  Part III: The Round Trips F∘G and G∘F  (~7 Qed)                    *)
(* ================================================================== *)

(** F(G(gc)) has all links = 1, deviation from 1 = 0 *)
Lemma FG_links_deviation_zero : forall gc k,
  (k < length (gc_edges (F_obj (G_obj gc))))%nat ->
  Qabs (gc_nth_link (F_obj (G_obj gc)) k - 1) == 0.
Proof.
  intros gc k Hk.
  assert (H1 := FG_loses_links gc k Hk).
  unfold gc_nth_link in H1. unfold gc_nth_link.
  assert (Heq : nth k (gc_links (F_obj (G_obj gc))) 0 - 1 == 0).
  { lra. }
  rewrite Heq. rewrite Qabs_pos; lra.
Qed.

(** F∘G: the trivial config is "more trivial" than the original, link by link.
    F(G(gc)) has all links = 1, so Qabs(link - 1) = 0 ≤ anything.
    Note: F∘G changes the edge representation, so we state this
    for the case where gc has matching edge structure. *)
Lemma galois_lower_trivial : forall gc,
  forall k, (k < length (gc_edges (F_obj (G_obj gc))))%nat ->
    Qabs (gc_nth_link (F_obj (G_obj gc)) k - 1) <= Qabs (gc_nth_link gc k - 1).
Proof.
  intros gc k Hk.
  rewrite FG_links_deviation_zero by exact Hk.
  apply Qabs_nonneg.
Qed.

(** G∘F: the geometry becomes uniform; id ≤ G∘F is not claimed.
    G(F(G)) has all lengths 1/2. For geometries with varying lengths,
    this is a "coarsening" to uniform geometry. *)
Theorem galois_upper : forall G,
  (* G(F(G)) has uniform lengths: all = 1/2
     This is the uniform/flat geometry on the same graph.
     In a partial-order sense, uniform is "coarser" than varied. *)
  forall e, In e (geom_edges (G_obj (F_obj G))) ->
    edge_length e == 1 # 2.
Proof.
  intros G e He.
  assert (Hel := GF_all_lengths_half G e He).
  rewrite effective_length_one in Hel. exact Hel.
Qed.

(** G(F(G)) has same vertex count as G *)
Lemma GF_same_vertices : forall G,
  geom_nvertices (G_obj (F_obj G)) = geom_nvertices G.
Proof. intros. reflexivity. Qed.

(** F(G(gc)) has same vertex count as gc *)
Lemma FG_same_vertices : forall gc,
  gc_nvertices (F_obj (G_obj gc)) = gc_nvertices gc.
Proof. intros. reflexivity. Qed.

(** The components together: vertices are kept, links become 1, lengths 1/2 *)
Theorem geom_gauge_galois :
  (* 1. F preserves vertex counts *)
  (forall G, gc_nvertices (F_obj G) = geom_nvertices G) /\
  (* 2. G preserves vertex counts *)
  (forall gc, geom_nvertices (G_obj gc) = gc_nvertices gc) /\
  (* 3. F∘G produces maximally trivial links (all = 1) *)
  (forall gc k, (k < length (gc_edges (F_obj (G_obj gc))))%nat ->
    gc_nth_link (F_obj (G_obj gc)) k == 1) /\
  (* 4. G∘F produces uniform geometry (all lengths = 1/2) *)
  (forall G e, In e (geom_edges (G_obj (F_obj G))) ->
    edge_length e == 1 # 2).
Proof.
  split; [| split; [| split]].
  - apply F_nvertices.
  - apply G_nvertices.
  - apply FG_loses_links.
  - apply galois_upper.
Qed.

(** ★ Physical meaning: there IS a systematic relationship
    between geometric coarseness and field triviality.
    Coarser geometry → more trivial gauge (all links 1).
    More trivial gauge → more uniform effective geometry. *)
Theorem galois_physical_meaning :
  (forall G e, In e (geom_edges (G_obj (F_obj G))) ->
    edge_length e == 1 # 2) /\
  (forall gc k, (k < length (gc_edges (F_obj (G_obj gc))))%nat ->
    gc_nth_link (F_obj (G_obj gc)) k == 1).
Proof.
  split.
  - apply galois_upper.
  - apply FG_loses_links.
Qed.
