(** * TreeEmbedOrder.v — One fixed order on finite trees; the embedding is transitive
    Elements: finite trees [FTree]; their codes in nat
    Roles:    the code of a tree — its place in ONE fixed order (L5); a child
              of a node as its proper part; the embedding [tree_embed] as the
              relation "the earlier structure is preserved in the later one"
    Rules:    the code is injective and every child comes earlier than its
              node; the embedding is transitive, and an embedding into a child
              is an embedding into the node
    Status:   second brick of the line "Kruskal's theorem with L5 in place of
              choice" (author's decision 100-a, 2026-12-06).  Supplies, for
              trees, what [settheory/MinimalBadRule.v] asks for: the fixed
              order, the proper part, and the transitivity used by the
              ascending-subsequence step.
    STATUS: 13 Qed, 0 Admitted, 0 axioms
    Author: Horsocrates | Date: December 2026

    All statements are closed under the global context.
    P4 reading: codes and embeddings are rules on finite objects; nothing is
    chosen and no completed infinity is used.
*)

From Stdlib Require Import Arith Lia List.
From ToS Require Import settheory.FiniteTreeEmbedding.
From ToS Require Import settheory.WordFixedOrder.
Import ListNotations.

(* ================================================================== *)
(** ** Induction over a tree through the list of its children          *)
(* ================================================================== *)

Lemma FTree_ind_children : forall P : FTree -> Prop,
  P FLeaf ->
  (forall l, (forall x, In x l -> P x) -> P (FNode l)) ->
  forall t, P t.
Proof.
  intros P Hleaf Hnode. fix IH 1. intro t. destruct t as [|l].
  - exact Hleaf.
  - apply Hnode. induction l as [|x xs IHl].
    + intros y Hy. destruct Hy.
    + intros y Hy. destruct Hy as [E | Hin].
      * subst y. apply IH.
      * apply IHl. exact Hin.
Qed.

(* ================================================================== *)
(** ** The code of a tree                                              *)
(* ================================================================== *)

Fixpoint tree_code (t : FTree) : nat :=
  match t with
  | FLeaf => 0
  | FNode l => S (lcode FTree tree_code l)
  end.

Lemma tree_code_leaf : tree_code FLeaf = 0.
Proof. reflexivity. Qed.

Lemma tree_code_node : forall l, tree_code (FNode l) = S (lcode FTree tree_code l).
Proof. reflexivity. Qed.

(** one fixed order: different trees have different places *)
Theorem tree_code_inj : forall t s, tree_code t = tree_code s -> t = s.
Proof.
  intro t. induction t as [|l IH] using FTree_ind_children; intros s H.
  - destruct s as [|m]; [reflexivity|].
    rewrite tree_code_leaf, tree_code_node in H. discriminate H.
  - destruct s as [|m].
    + rewrite tree_code_leaf, tree_code_node in H. discriminate H.
    + rewrite !tree_code_node in H. injection H as H. f_equal.
      apply (lcode_inj_on FTree tree_code); [ | exact H].
      intros x y Hin Hxy. apply IH; assumption.
Qed.

(** a child comes earlier than its node *)
Theorem tree_code_child_lt : forall l c, In c l -> tree_code c < tree_code (FNode l).
Proof.
  intros l c Hin. rewrite tree_code_node.
  pose proof (lcode_elem_lt FTree tree_code l c Hin). lia.
Qed.

(* ================================================================== *)
(** ** Reading an embedding backwards                                  *)
(* ================================================================== *)

Lemma tree_embed_leaf_inv : forall s, tree_embed s FLeaf -> s = FLeaf.
Proof. intros s H. inversion H. reflexivity. Qed.

Lemma tree_embed_node_inv : forall s ts, tree_embed s (FNode ts) ->
  s = FLeaf
  \/ (exists ls, s = FNode ls /\ list_embed ls ts)
  \/ (exists t, In t ts /\ tree_embed s t).
Proof.
  intros s ts H. inversion H as [u Eu Ev | ls ss Hl Eu Ev | t u ss Hin Ht Eu Ev].
  - left. reflexivity.
  - right. left. exists ls. split; [reflexivity | exact Hl].
  - right. right. exists u. split; assumption.
Qed.

Lemma list_embed_nil_r_inv : forall l, list_embed l [] -> l = [].
Proof. intros l H. inversion H. reflexivity. Qed.

Lemma list_embed_cons_r_inv : forall l t ts, list_embed l (t :: ts) ->
  l = []
  \/ (exists a l', l = a :: l' /\ tree_embed a t /\ list_embed l' ts)
  \/ list_embed l ts.
Proof.
  intros l t ts H.
  inversion H as [ss El Em | a l' b ss Ha Hl El Em | l' b ss Hl El Em].
  - left. reflexivity.
  - right. left. exists a, l'. split; [reflexivity | split; assumption].
  - right. right. exact Hl.
Qed.

(* ================================================================== *)
(** ** Transitivity                                                    *)
(* ================================================================== *)

Scheme tree_embed_mut := Minimality for tree_embed Sort Prop
  with list_embed_mut := Minimality for list_embed Sort Prop.
Combined Scheme tree_list_embed_mut from tree_embed_mut, list_embed_mut.

(** the list part carries a second clause: what embeds into a member of the
    smaller list embeds into a member of the larger one *)
Lemma embed_trans_both :
  (forall t u, tree_embed t u -> forall s, tree_embed s t -> tree_embed s u)
  /\ (forall m n, list_embed m n ->
        (forall l, list_embed l m -> list_embed l n)
        /\ (forall s t, In t m -> tree_embed s t ->
              exists u, In u n /\ tree_embed s u)).
Proof.
  apply tree_list_embed_mut.
  - (* embed_leaf *)
    intros u s Hs. apply tree_embed_leaf_inv in Hs. subst s. apply embed_leaf.
  - (* embed_node_match *)
    intros ts ss Hl IH s Hs. destruct IH as [IH1 IH2].
    apply tree_embed_node_inv in Hs.
    destruct Hs as [E | [[ls [E Hls]] | [t [Hin Ht]]]].
    + subst s. apply embed_leaf.
    + subst s. apply embed_node_match. apply IH1. exact Hls.
    + destruct (IH2 s t Hin Ht) as [u [Hu Hsu]].
      apply embed_node_skip with (s := u); assumption.
  - (* embed_node_skip *)
    intros t u ss Hin Htu IH s Hs.
    apply embed_node_skip with (s := u); [exact Hin | apply IH; exact Hs].
  - (* lembed_nil *)
    intros ss. split.
    + intros l Hl. apply list_embed_nil_r_inv in Hl. subst l. apply lembed_nil.
    + intros s t Hin. destruct Hin.
  - (* lembed_cons *)
    intros t ts u ss Htu IHt Hl IH. destruct IH as [IH1 IH2]. split.
    + intros l Hlm. apply list_embed_cons_r_inv in Hlm.
      destruct Hlm as [E | [[a [l' [E [Ha Hl']]]] | Hskip]].
      * subst l. apply lembed_nil.
      * subst l. apply lembed_cons; [apply IHt; exact Ha | apply IH1; exact Hl'].
      * apply lembed_skip. apply IH1. exact Hskip.
    + intros s t' Hin Hs. destruct Hin as [E | Hin].
      * subst t'. exists u. split; [left; reflexivity | apply IHt; exact Hs].
      * destruct (IH2 s t' Hin Hs) as [u' [Hu' Hsu']].
        exists u'. split; [right; exact Hu' | exact Hsu'].
  - (* lembed_skip *)
    intros ts u ss Hl IH. destruct IH as [IH1 IH2]. split.
    + intros l Hlm. apply lembed_skip. apply IH1. exact Hlm.
    + intros s t Hin Hs. destruct (IH2 s t Hin Hs) as [u' [Hu' Hsu']].
      exists u'. split; [right; exact Hu' | exact Hsu'].
Qed.

Theorem tree_embed_trans : forall s t u,
  tree_embed s t -> tree_embed t u -> tree_embed s u.
Proof.
  intros s t u Hst Htu. exact (proj1 embed_trans_both t u Htu s Hst).
Qed.

Theorem list_embed_trans : forall l m n,
  list_embed l m -> list_embed m n -> list_embed l n.
Proof.
  intros l m n Hlm Hmn. exact (proj1 (proj2 embed_trans_both m n Hmn) l Hlm).
Qed.

(** an embedding into a child is an embedding into the node *)
Theorem tree_embed_into_child : forall x c l,
  tree_embed x c -> In c l -> tree_embed x (FNode l).
Proof.
  intros x c l Hx Hin. apply embed_node_skip with (s := c); assumption.
Qed.
