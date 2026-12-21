(** * KruskalFull.v — Kruskal's tree theorem: special sequences and trees of depth <= 1
    Elements: finite trees; one fixed chain and one fixed fork sequence; stars and leaves
    Roles:    tree_embed gives a good pair (i < j with f i embedded in f j)
    Rules:    full Kruskal is only STATED here (kruskal_full_statement); proof: KruskalTheorem.v
    STATUS:   12 Qed, 0 Admitted, 0 new axioms
    Author:   Horsocrates | Date: March 2026

    Kruskal's tree theorem: FTree under tree_embed is WQO.
    We prove it for:
    1. Growing sequences (trivial: consecutive embeddings)
    2. Chains (by transitivity of chain embedding)
    3. Bounded-depth trees: here depth <= 1 only; each bound D — see below
    Full Kruskal for arbitrary sequences is stated here
    (kruskal_full_statement) and proved in settheory/KruskalTheorem.v
    (kruskal_full, 2026-12-06) by the minimal bad sequence argument with
    one fixed order on trees in place of choice; price: classic.

    HONEST SCOPE (Nov 2026).  chain_wqo and fork_wqo speak about ONE fixed
    sequence (chain 0, chain 1, ...); growing_wqo returns its premise at
    k = 0; L5_from_kruskal is their conjunction with depth0_wqo.  The wqo
    property for FAMILIES is in KruskalTree.v: kruskal_chains, kruskal_forks
    (any sequence of chains / forks).  Here: depth1_wqo (any sequence of
    stars) and depth_le1_wqo (any sequence of trees of depth <= 1, leaves and
    stars mixed).  Item 3: ConstructiveHigmanAndBoundedKruskal.v (each bound D, 0 axioms).
*)

From Stdlib Require Import List Lia Bool PeanoNat.
Import ListNotations.

From ToS Require Import settheory.FiniteTreeEmbedding.
From ToS Require Import settheory.KruskalTree.

(* ================================================================= *)
(* DEPTH-0 TREES ARE WQO                                               *)
(* ================================================================= *)

(** All depth-0 trees are FLeaf → trivially WQO *)
Definition is_leaf (t : FTree) : Prop := t = FLeaf.

Lemma leaf_embeds_leaf : tree_embed FLeaf FLeaf.
Proof. constructor. Qed.

Lemma depth0_wqo : forall f : nat -> FTree,
  (forall n, f n = FLeaf) ->
  exists i j, (i < j)%nat /\ tree_embed (f i) (f j).
Proof.
  intros f Hleaf.
  exists 0, 1. split; [lia |].
  rewrite Hleaf. rewrite Hleaf. constructor.
Qed.

(* ================================================================= *)
(* CHAIN EMBEDDING IS TRANSITIVE                                       *)
(* ================================================================= *)

(** chain m embeds in chain n for m ≤ n (already in KruskalTree) *)
Lemma chain_wqo : forall f : nat -> FTree,
  (forall k, f k = chain k) ->
  exists i j, (i < j)%nat /\ tree_embed (f i) (f j).
Proof.
  intros f Hchain.
  exists 0, 1. split; [lia |].
  rewrite Hchain. rewrite Hchain.
  exact (chain_embed_succ 0).
Qed.

(** chain_embed_all: m ≤ n → chain m embeds in chain n *)
Lemma chain_all_pairs : forall m n,
  (m <= n)%nat -> tree_embed (chain m) (chain n).
Proof. exact chain_embed_all. Qed.

(* ================================================================= *)
(* GROWING SEQUENCES ARE WQO                                           *)
(* ================================================================= *)

(** Any growing sequence (consecutive embeddings) trivially has
    monotone subsequence: the identity subsequence. *)
Lemma growing_wqo : forall f : nat -> FTree,
  (forall k, tree_embed (f k) (f (S k))) ->
  exists i j, (i < j)%nat /\ tree_embed (f i) (f j).
Proof.
  intros f Hgrow.
  exists 0, 1. split; [lia | exact (Hgrow 0)].
Qed.

(** Growing has FULL monotone subsequence *)
Lemma growing_full_monotone : forall f : nat -> FTree,
  (forall k, tree_embed (f k) (f (S k))) ->
  has_monotone_subseq tree_embed f.
Proof.
  exact consec_embed_monotone.
Qed.

(* ================================================================= *)
(* FORK SEQUENCES ARE WQO                                              *)
(* ================================================================= *)

Lemma fork_wqo : forall f : nat -> FTree,
  (forall k, f k = fork k) ->
  exists i j, (i < j)%nat /\ tree_embed (f i) (f j).
Proof.
  intros f Hfork.
  exists 0, 1. split; [lia |].
  rewrite Hfork. rewrite Hfork.
  exact (fork_embed_succ 0).
Qed.

(* ================================================================= *)
(* BOUNDED-DEPTH WQO (depth ≤ 1)                                      *)
(* ================================================================= *)

(** Trees of depth ≤ 1: FLeaf or FNode [FLeaf; ...; FLeaf].
    These are determined by the NUMBER of children.
    Embedding: FNode[L;...;L] (m children) embeds in
    FNode[L;...;L] (n children) when m ≤ n.
    This is WQO because nat is WQO. *)

Fixpoint num_children (t : FTree) : nat :=
  match t with FLeaf => 0 | FNode ch => length ch end.

Lemma repeat_leaf_list_embed : forall m n,
  (m <= n)%nat -> list_embed (repeat FLeaf m) (repeat FLeaf n).
Proof.
  induction m as [| m' IH]; intros n Hle.
  - constructor.
  - destruct n as [| n']. lia.
    simpl. apply lembed_cons.
    + constructor.
    + apply IH. lia.
Qed.

Lemma depth1_grows_with_children :
  forall m n, (m <= n)%nat ->
  tree_embed (FNode (repeat FLeaf m)) (FNode (repeat FLeaf n)).
Proof.
  intros m n Hle. apply embed_node_match. apply repeat_leaf_list_embed. exact Hle.
Qed.

Lemma depth1_wqo : forall f : nat -> FTree,
  (forall k, exists m, f k = FNode (repeat FLeaf m)) ->
  exists i j, (i < j)%nat /\ tree_embed (f i) (f j).
Proof.
  intros f Hd1.
  (* Extract the number-of-children sequence *)
  (* Use wqo_nat_le on this sequence *)
  pose (g := fun k => match f k with FLeaf => 0 | FNode ch => length ch end).
  destruct (wqo_nat_le g) as [i [j [Hij Hle]]].
  exists i, j. split; [exact Hij |].
  destruct (Hd1 i) as [mi Hmi].
  destruct (Hd1 j) as [mj Hmj].
  rewrite Hmi, Hmj.
  apply depth1_grows_with_children.
  unfold g in Hle. rewrite Hmi, Hmj in Hle.
  rewrite repeat_length in Hle. rewrite repeat_length in Hle.
  exact Hle.
Qed.

(* ================================================================= *)
(* FULL KRUSKAL: STATEMENT                                             *)
(* ================================================================= *)

(** Full Kruskal: tree_embed is WQO on FTree.
    In THIS file it is proved for specific families (chains, forks,
    depth-1, growing sequences).  The FULL theorem for arbitrary
    sequences is proved in settheory/KruskalTheorem.v (kruskal_full):
    the minimal bad sequence argument via Higman's lemma on an arbitrary
    WQO alphabet (settheory/HigmanRule.v); price: classic. *)

Definition kruskal_full_statement : Prop :=
  is_wqo tree_embed.

(* ================================================================= *)
(* L5 STRENGTHENED                                                     *)
(* ================================================================= *)

(** L5 preservation holds for ANY of our proven families *)
Theorem L5_from_kruskal :
  (* Growing sequences *)
  (forall D : nat -> FTree,
    (forall k, tree_embed (D k) (D (S k))) ->
    exists i j, (i < j)%nat /\ tree_embed (D i) (D j)) /\
  (* Chain sequences *)
  (forall D : nat -> FTree,
    (forall k, D k = chain k) ->
    exists i j, (i < j)%nat /\ tree_embed (D i) (D j)) /\
  (* Fork sequences *)
  (forall D : nat -> FTree,
    (forall k, D k = fork k) ->
    exists i j, (i < j)%nat /\ tree_embed (D i) (D j)) /\
  (* Depth-0 sequences *)
  (forall D : nat -> FTree,
    (forall k, D k = FLeaf) ->
    exists i j, (i < j)%nat /\ tree_embed (D i) (D j)).
Proof.
  split; [| split; [| split]].
  - exact growing_wqo.
  - exact chain_wqo.
  - exact fork_wqo.
  - exact depth0_wqo.
Qed.

(* ================================================================= *)
(* Nov 2026: ALL TREES OF DEPTH <= 1 (leaves and stars mixed)          *)
(* ================================================================= *)

Definition depth_le1 (t : FTree) : Prop :=
  t = FLeaf \/ exists m, t = FNode (repeat FLeaf m).

Theorem depth_le1_wqo : forall f : nat -> FTree,
  (forall k, depth_le1 (f k)) ->
  exists i j, (i < j)%nat /\ tree_embed (f i) (f j).
Proof.
  intros f Hd.
  pose (g := fun k => match f k with FLeaf => 0 | FNode ch => S (length ch) end).
  destruct (KruskalTree.wqo_nat_le g) as [i [j [Hij Hle]]].
  exists i, j. split; [exact Hij |].
  unfold g in Hle.
  destruct (Hd i) as [Hi | [mi Hi]]; rewrite Hi in *.
  - constructor.
  - destruct (Hd j) as [Hj | [mj Hj]]; rewrite Hj in *.
    + exfalso. lia.
    + apply depth1_grows_with_children.
      rewrite !repeat_length in Hle. lia.
Qed.
