(** * L5_as_Theorem.v — Preservation in distinction histories: what is proved

    Theory of Systems — E/R/R framework:
    - Elements: DistinctionHistory (nat -> FTree); pairs i < j with D i
                embedded into D j; monotone subsequences
    - Roles:    the growth premise (every step preserves); the families
                with a proved well-quasi-order (chains, forks, depth <= 1)
    - Rules:    growing history -> the identity subsequence is monotone;
                well-foundedness of nat -> a preservation pair in ANY
                history of chains / forks / trees of depth <= 1

    ★★★★ THE READING THIS FILE SERVES: ORDER vs PRESERVATION ★★★★

    L5 (Law of Order) has TWO ASPECTS:

    L5-ORDER: "Logic has sequence and hierarchy."
      — Acts of distinction are sequential (one at a time).
      — Levels form a hierarchy (P1).
      — This is a POSTULATE, derived from the structure of distinction itself.
      — It is what makes "first," "last," "min," "max" meaningful.

    L5-PRESERVATION: "D(K) ⊆ D(K+1). Distinctions persist."
      — What has been distinguished does not un-distinguish.
      — This was ALSO treated as a postulate (Reading B of L5).

    THE INTENDED DERIVATION:
      L5-ORDER → acts sequential → at any moment, finitely many completed
      → P4 (finite actuality)
      → each D(K) is a finite tree (FTree inductive = always finite)
      → infinite sequence of finite trees
      → Kruskal: an earlier tree embeds into a later one
      → L5-PRESERVATION along a subsequence.

    WHAT IS PROVED HERE (audit of the foundation layer, 2026-12-06,
    author's decision 100-a):

    (a) With the premise "every step preserves"
        ([forall k, tree_embed (D k) (D (S k))]) a monotone subsequence
        exists — the identity one: [L5_from_consecutive],
        [growing_history_has_monotone_subsequence],
        [growing_history_has_pair], [L5_resolution_exists].  The premise
        IS step-by-step preservation: these theorems return what they take.
    (b) With NO premise of growth: any history whose trees are chains, in
        any order ([preservation_pair_any_chains]), forks
        ([preservation_pair_any_forks]) or trees of depth <= 1
        ([preservation_pair_depth_le1]) contains an earlier tree embedded
        into a later one.  This rests on the well-foundedness of nat
        (settheory/KruskalTree.v, settheory/KruskalFull.v).
    (c) THE GENERAL CASE — Kruskal's theorem for ARBITRARY finite trees
        (settheory/KruskalTheorem.v, 2026-12-06): ANY history contains an
        earlier tree embedded into a later one
        ([preservation_pair_any_history]; price: classic) and has a
        monotone subsequence ([any_history_has_monotone_subsequence]:
        as a rule — classic; as a function nat -> nat — classic and
        L4_witness).  In place of choice stands L5: one fixed order on
        trees makes every step of the minimal bad history single-valued.
        NOT derived: preservation at EVERY step
        ([forall k, tree_embed (D k) (D (S k))]); it stays the premise
        of item (a).

    WHAT REMAINS A LAW:
      L5-ORDER. "Logic has sequence and hierarchy."
      This cannot be derived — it IS the structure of distinction.

    STATUS: 15 Qed, 0 Admitted; 13 closed, 1 on classic, 1 on classic and L4_witness
    Author: Horsocrates | Date: March 2026
*)

From Stdlib Require Import List Lia Bool PeanoNat.
Import ListNotations.

From ToS Require Import settheory.FiniteTreeEmbedding.
From ToS Require Import settheory.KruskalTree.
From ToS Require Import settheory.KruskalFull.
From ToS Require Import settheory.KruskalTheorem.

(* ================================================================== *)
(** ** Distinction histories                                           *)
(* ================================================================== *)

(** A distinction history is an infinite sequence of finite trees,
    representing the evolving structure of distinctions over time.
    Each tree captures the current state of all distinctions made
    by an observer at that moment. *)
Definition DistinctionHistory := nat -> FTree.

(** A distinction history has a monotone subsequence if there is a
    strictly increasing index sequence along which trees embed. *)
Definition has_monotone_subsequence (D : DistinctionHistory) : Prop :=
  has_monotone_subseq tree_embed D.

(* ================================================================== *)
(** ** L5 from consecutive embedding (the main case)                   *)
(* ================================================================== *)

(** If each distinction refines the previous (consecutive embedding),
    then the identity is a monotone subsequence. This is the PRIMARY
    case: in ToS, each observation step adds structure to the tree. *)
Lemma L5_from_consecutive :
  forall D : DistinctionHistory,
  (forall k, tree_embed (D k) (D (S k))) ->
  has_monotone_subsequence D.
Proof.
  intros D Hconsec.
  apply consec_embed_monotone.
  exact Hconsec.
Qed.

(* ================================================================== *)
(** ** L5 from specific families                                       *)
(* ================================================================== *)

(** L5 holds when distinctions form a chain sequence *)
Lemma L5_from_chains :
  forall D : DistinctionHistory,
  (forall k, D k = chain k) ->
  has_monotone_subsequence D.
Proof.
  intros D Hchain.
  exists (fun k => k). split.
  - intro k. lia.
  - intro k. rewrite Hchain. rewrite Hchain.
    apply chain_embed_succ.
Qed.

(** L5 holds when distinctions form a fork sequence *)
Lemma L5_from_forks :
  forall D : DistinctionHistory,
  (forall k, D k = fork k) ->
  has_monotone_subsequence D.
Proof.
  intros D Hfork.
  exists (fun k => k). split.
  - intro k. lia.
  - intro k. rewrite Hfork. rewrite Hfork.
    unfold fork. apply fork_embed_succ.
Qed.

(* ================================================================== *)
(** ** Growing histories: the pair and the subsequence                 *)
(* ================================================================== *)

(** The history of chains taken in their order: steps 0 and 1 give the
    pair.  (Until 2026-12-06 the name was P4_implies_L5_chain; the
    formula is unchanged.) *)
Theorem growing_chain_has_pair :
  forall D : DistinctionHistory,
  (forall k, D k = chain k) ->
  exists i j : nat, (i < j)%nat /\ tree_embed (D i) (D j).
Proof.
  intros D Hchain.
  exists 0, 1. split.
  - lia.
  - rewrite Hchain. rewrite Hchain.
    apply chain_embed_succ.
Qed.

(** With the premise of growth the pair is steps 0 and 1: the conclusion
    is an instance of the premise.  (Until 2026-12-06 the name was
    P4_implies_L5_tree; the formula is unchanged.) *)
Theorem growing_history_has_pair :
  forall D : DistinctionHistory,
  (forall k, tree_embed (D k) (D (S k))) ->
  exists i j : nat, (i < j)%nat /\ tree_embed (D i) (D j).
Proof.
  intros D Hgrow.
  exists 0, 1. split.
  - lia.
  - apply Hgrow.
Qed.

(** The monotone-subsequence form for a growing history: the identity
    subsequence.  (Until 2026-12-06 the name was P4_implies_L5_full; the
    formula is unchanged.) *)
Theorem growing_history_has_monotone_subsequence :
  forall D : DistinctionHistory,
  (forall k, tree_embed (D k) (D (S k))) ->
  has_monotone_subsequence D.
Proof.
  exact L5_from_consecutive.
Qed.

(* ================================================================== *)
(** ** Preservation with NO premise of growth                          *)
(* ================================================================== *)

(** Any history whose trees are chains, taken in ANY order, contains an
    earlier tree that embeds into a later one. *)
Theorem preservation_pair_any_chains :
  forall (D : DistinctionHistory) (h : nat -> nat),
  (forall k, D k = chain (h k)) ->
  exists i j : nat, (i < j)%nat /\ tree_embed (D i) (D j).
Proof.
  intros D h HD. destruct (kruskal_chains h) as [i [j [Hij He]]].
  exists i, j. split; [exact Hij |]. rewrite !HD. exact He.
Qed.

(** The same for forks. *)
Theorem preservation_pair_any_forks :
  forall (D : DistinctionHistory) (h : nat -> nat),
  (forall k, D k = fork (h k)) ->
  exists i j : nat, (i < j)%nat /\ tree_embed (D i) (D j).
Proof.
  intros D h HD. destruct (kruskal_forks h) as [i [j [Hij He]]].
  exists i, j. split; [exact Hij |]. rewrite !HD. exact He.
Qed.

(** The same for any history of trees of depth at most one. *)
Theorem preservation_pair_depth_le1 :
  forall D : DistinctionHistory,
  (forall k, depth_le1 (D k)) ->
  exists i j : nat, (i < j)%nat /\ tree_embed (D i) (D j).
Proof. exact depth_le1_wqo. Qed.

(* ================================================================== *)
(** ** The general case: Kruskal's theorem                             *)
(* ================================================================== *)

(** With NO premise at all: ANY history of finite trees contains an
    earlier tree embedded into a later one.  This is Kruskal's theorem
    ([kruskal_full], settheory/KruskalTheorem.v).  Price: [classic]. *)
Theorem preservation_pair_any_history : forall D : DistinctionHistory,
  exists i j : nat, (i < j)%nat /\ tree_embed (D i) (D j).
Proof. intro D. exact (kruskal_full D). Qed.

(** ANY history has a monotone subsequence.  As a RULE the sub-history
    exists on [classic] alone ([kruskal_ascending_functions]); handed over
    as a function [nat -> nat] it costs [L4_witness] as well. *)
Theorem any_history_has_monotone_subsequence : forall D : DistinctionHistory,
  has_monotone_subsequence D.
Proof. intro D. exact (kruskal_monotone_subseq D). Qed.

(* ================================================================== *)
(** ** Constant histories: trivial resolution                          *)
(* ================================================================== *)

(** A constant distinction history trivially resolves *)
Lemma L5_constant :
  forall t : FTree,
  has_monotone_subsequence (fun _ => t).
Proof.
  intro t.
  apply const_seq_monotone.
Qed.

(* ================================================================== *)
(** ** Embedding pair extraction                                       *)
(* ================================================================== *)

(** From a monotone subsequence, extract a concrete embedding pair *)
Lemma monotone_gives_pair :
  forall D : DistinctionHistory,
  has_monotone_subsequence D ->
  exists i j : nat, (i < j)%nat /\ tree_embed (D i) (D j).
Proof.
  intros D [sub [Hstr Hmon]].
  exists (sub 0), (sub 1). split.
  - apply Hstr.
  - apply Hmon.
Qed.

(** L5 resolution exists for any growing history (pair form) *)
Lemma L5_resolution_exists :
  forall D : DistinctionHistory,
  (forall k, tree_embed (D k) (D (S k))) ->
  exists i j : nat, (i < j)%nat /\ tree_embed (D i) (D j).
Proof.
  intros D Hgrow.
  apply monotone_gives_pair.
  apply L5_from_consecutive.
  exact Hgrow.
Qed.

(* ================================================================== *)
(** ** Synthesis: the growing-history cases                            *)
(* ================================================================== *)

(** Synthesis of the cases with a premise of growth: a growing history,
    the chains in their order, the forks in their order — each has a
    monotone subsequence (the identity one).  The cases with no premise
    of growth are the three theorems [preservation_pair_any_*] above;
    the general case is [preservation_pair_any_history] above (item (c)
    of the header). *)
Theorem l5_as_theorem_synthesis :
  (forall D : DistinctionHistory,
   (forall k, tree_embed (D k) (D (S k))) ->
   has_monotone_subsequence D) /\
  (forall D : DistinctionHistory,
   (forall k, D k = chain k) ->
   has_monotone_subsequence D) /\
  (forall D : DistinctionHistory,
   (forall k, D k = fork k) ->
   has_monotone_subsequence D).
Proof.
  split; [| split].
  - exact L5_from_consecutive.
  - exact L5_from_chains.
  - exact L5_from_forks.
Qed.

(* ================================================================== *)
(** ** The reading and the status of its steps                         *)
(* ================================================================== *)

(** ★★★★ THE READING AND THE STATUS OF ITS STEPS ★★★★

    L5 (Law of Order) has TWO ASPECTS:

    L5-ORDER: "Logic has sequence and hierarchy."
      — Acts of distinction are sequential (one at a time).
      — Levels form a hierarchy (P1).
      — This is a POSTULATE, derived from the structure of distinction itself.
      — It is what makes "first," "last," "min," "max" meaningful.

    L5-PRESERVATION: "D(K) ⊆ D(K+1). Distinctions persist."
      — What has been distinguished does not un-distinguish.
      — This was ALSO treated as a postulate (Reading B of L5).

    THE INTENDED DERIVATION:
      L5-ORDER → P4 → Kruskal → L5-PRESERVATION.
      ORDER is the postulate. PRESERVATION is to be derived FROM order.
      The derivation goes THROUGH finiteness (P4),
      which is itself a consequence of ORDER (sequential acts).

    STATUS OF ITS STEPS IN THIS FILE:
      — proved with the premise of growth: the identity subsequence
        (header, item (a));
      — proved with no premise of growth: every history of chains, of
        forks, of trees of depth <= 1 (item (b)) — from wqo_nat_le in
        KruskalTree.v, by well-founded induction on nat, without axioms;
      — proved: Kruskal's theorem for arbitrary finite trees (item (c),
        settheory/KruskalTheorem.v; price: classic).  "Persistence is
        inevitable given finiteness + tree structure" is a theorem for
        every history — along a sub-history; preservation at every step
        is the premise of item (a).

    WHAT REMAINS A LAW:
      L5-ORDER. "Logic has sequence and hierarchy."
      This cannot be derived — it IS the structure of distinction.
      Without order, there is no "first act," no "next act," no sequence.

    SUBTLETY:
      Kruskal gives: ∃ SUBSEQUENCE with monotone embeddings.
      Full L5-PRESERVATION: EVERY step preserves (identity subsequence).
      The gap between the two is not closed in this file: no statement here
      connects the choice of a subsequence with preservation at every step;
      preservation at every step stays a premise (item (c) of the header).

      A reading, not a theorem of this file:
      L5-PRESERVATION = Kruskal (existence) + L5-Resolution (selection).
*)
