(** * KruskalTheorem.v — Kruskal's tree theorem with L5 in place of choice
    Elements: finite trees [FTree]; histories of trees
    Roles:    the embedding [tree_embed] — "the earlier structure is preserved
              in the later one"; a child of a node — its proper part; a
              history — a rule over finite beginnings (a role-limit)
    Rules:    every history of finite trees has a pair "earlier embeds into
              later" ([kruskal_rule], [kruskal_full]); moreover it has an
              ascending sub-history ([kruskal_ascending_rule])
    Status:   fifth, closing brick of the line "Kruskal's theorem with L5 in
              place of choice" (author's decision 100-a, 2026-12-06).  Proves
              [kruskal_full_statement] of [settheory/KruskalFull.v] for
              ARBITRARY histories of arbitrary finite trees.
    STATUS: 9 Qed, 0 Admitted, 0 axioms beyond classic and L4_witness
            (L4_witness: one theorem only, see below)
    Author: Horsocrates | Date: December 2026

    The argument (Nash-Williams): take the minimal bad history of trees
    ([settheory/MinimalBadRule.v]; the fixed order on trees is
    [settheory/TreeEmbedOrder.v]).  No element of it is a leaf.  The children
    of its elements are well-quasi-ordered ([parts_rwqo]); by Higman's lemma
    ([settheory/HigmanRule.v]) so are the lists of children; a pair of lists
    gives a pair of nodes — against badness.

    WHAT STANDS IN PLACE OF CHOICE.  The classical proof forms the minimal
    bad sequence by dependent choice.  Here the order on trees is fixed once
    (L5: an injective code into nat), so every step "the least tree that
    still continues to a history without a pair" is single-valued WITHOUT
    axioms; the history is kept as a rule over finite beginnings, and no
    function [nat -> FTree] is formed.

    PRICE by [Print Assumptions]:
    - [child_code], [child_embed], [lemb_list_embed], [list_embed_lemb]:
      closed under the global context;
    - [kruskal_rule], [kruskal_full], [kruskal_ascending_rule],
      [kruskal_ascending_functions]: [classic] alone (L3: the question
      "does this finite beginning continue to a history without a pair"
      concerns the whole unfolding);
    - [kruskal_monotone_subseq]: [classic] and [L4_witness].  The ascending
      sub-history exists as a RULE on [classic] alone; to hand it over as a
      FUNCTION [nat -> nat] (the form [has_monotone_subseq]) is to turn
      "exists" into a witness at every position — exactly [L4_witness].
      This is the boundary between a rule and an element-function.

    The theorem is classical (Kruskal 1960; the proof by a minimal bad
    sequence is Nash-Williams 1963), and its provability without choice is
    known.  What is recorded here is the proof in the terms of the Theory of
    Systems and its price by the compiler.
*)

From Stdlib Require Import Arith Lia List.
From ToS Require Import ToS_Axioms.
From ToS Require Import settheory.FiniteTreeEmbedding.
From ToS Require Import settheory.KruskalTree.
From ToS Require Import settheory.KruskalFull.
From ToS Require Import settheory.MinimalBadRule.
From ToS Require Import settheory.WordFixedOrder.
From ToS Require Import settheory.TreeEmbedOrder.
From ToS Require Import settheory.RuleSubsequence.
From ToS Require Import settheory.HigmanRule.
Import ListNotations.

(* ================================================================== *)
(** ** The proper part of a tree: a child                              *)
(* ================================================================== *)

Definition child (b a : FTree) : Prop := exists l, a = FNode l /\ In b l.

Lemma child_code : forall b a, child b a -> tree_code b < tree_code a.
Proof. intros b a [l [E Hin]]. subst a. apply tree_code_child_lt. exact Hin. Qed.

Lemma child_embed : forall x b a, tree_embed x b -> child b a -> tree_embed x a.
Proof.
  intros x b a Hx [l [E Hin]]. subst a.
  apply tree_embed_into_child with (c := b); assumption.
Qed.

(* ================================================================== *)
(** ** The embedding of lists of trees is the embedding of words       *)
(* ================================================================== *)

Lemma lemb_list_embed : forall l m, lemb tree_embed l m -> list_embed l m.
Proof.
  intros l m H. induction H as [m | a l b m Hab Hlm IH | l b m Hlm IH].
  - apply lembed_nil.
  - apply lembed_cons; assumption.
  - apply lembed_skip; assumption.
Qed.

Lemma list_embed_lemb : forall l m, list_embed l m -> lemb tree_embed l m.
Proof.
  intros l m H. induction H as [m | a l b m Hab Hlm IH | l b m Hlm IH].
  - apply lemb_nil.
  - apply lemb_cons; assumption.
  - apply lemb_skip; assumption.
Qed.

(* ================================================================== *)
(** ** Kruskal's theorem                                               *)
(* ================================================================== *)

(** every history of finite trees, kept as a rule, has a pair *)
Theorem kruskal_rule : rwqo (fun _ : FTree => True) tree_embed.
Proof.
  intros s0 Hs0 Hd0.
  destruct (classic (rgood tree_embed s0)) as [Hg | Hb]; [exact Hg | exfalso].
  assert (Hbad : extendable FTree (fun _ : FTree => True) tree_embed []).
  { apply extendable_nil. exists s0.
    split; [exact Hs0 | split; [exact Hd0 | exact Hb]]. }
  pose proof (min_bad_is_rseq FTree tree_code tree_code_inj
                (fun _ : FTree => True) tree_embed Hbad) as Hmb.
  pose proof (min_bad_is_bad FTree tree_code tree_code_inj
                (fun _ : FTree => True) tree_embed Hbad) as Hmbad.
  pose proof (parts_rwqo FTree tree_code tree_code_inj
                (fun _ : FTree => True) tree_embed Hbad
                child child_code child_embed (fun _ _ _ _ => I)) as Hparts.
  remember (min_bad FTree tree_code (fun _ : FTree => True) tree_embed) as mb eqn:Emb.
  destruct Hmb as [Hmtot Hmfun].
  (* no element of the minimal bad history is a leaf *)
  assert (Hnode : forall n t, mb n t -> exists l, t = FNode l).
  { intros n t Ht. destruct t as [|l]; [exfalso | exists l; reflexivity].
    destruct (Hmtot (S n)) as [t' Ht'].
    apply Hmbad. unfold rgood. exists n, (S n), FLeaf, t'.
    split; [lia | split; [exact Ht | split; [exact Ht' | apply embed_leaf]]]. }
  (* the history of the lists of children *)
  assert (Hch : is_rseq (fun (n : nat) (l : list FTree) => mb n (FNode l))).
  { split.
    - intro n. destruct (Hmtot n) as [t Ht].
      destruct (Hnode n t Ht) as [l E]. subst t. exists l. exact Ht.
    - intros n l m Hl Hm. pose proof (Hmfun n _ _ Hl Hm) as E.
      injection E as E. exact E. }
  assert (Hch_dom : forall n l, mb n (FNode l) ->
            Forall (part FTree tree_code (fun _ : FTree => True) tree_embed child) l).
  { intros n l Hl. apply Forall_forall. intros x Hx. exists n, (FNode l).
    split; [rewrite <- Emb; exact Hl | exists l; split; [reflexivity | exact Hx]]. }
  pose proof (higman_rule FTree tree_code tree_code_inj
                (part FTree tree_code (fun _ : FTree => True) tree_embed child)
                tree_embed tree_embed_trans Hparts) as Hhig.
  destruct (Hhig _ Hch Hch_dom) as [i [j [l [m [Hij [Hl [Hm Hemb]]]]]]].
  apply Hmbad. unfold rgood. exists i, j, (FNode l), (FNode m).
  split; [exact Hij | split; [exact Hl | split; [exact Hm | ]]].
  apply embed_node_match. apply lemb_list_embed. exact Hemb.
Qed.

(** the statement of [settheory/KruskalFull.v]: finite trees under the
    embedding are well-quasi-ordered — every sequence has a pair *)
Theorem kruskal_full : kruskal_full_statement.
Proof.
  unfold kruskal_full_statement, is_wqo. intro f.
  apply (rwqo_functions FTree (fun _ : FTree => True) tree_embed kruskal_rule f).
  intro n. exact I.
Qed.

(** every history of finite trees has an ascending sub-history, as a rule *)
Theorem kruskal_ascending_rule : forall s : rseq FTree, is_rseq s ->
  exists idx : rseq nat,
    is_rseq idx
    /\ (forall k l i j, k < l -> idx k i -> idx l j -> i < j)
    /\ (forall k l i j a b,
          k < l -> idx k i -> idx l j -> s i a -> s j b -> tree_embed a b).
Proof.
  intros s Hs.
  apply (rwqo_ascending FTree (fun _ : FTree => True) tree_embed
           tree_embed_trans kruskal_rule s Hs).
  intros n a _. exact I.
Qed.

(** the same for a history given by a function; the sub-history is a rule *)
Theorem kruskal_ascending_functions : forall f : nat -> FTree,
  exists idx : rseq nat,
    is_rseq idx
    /\ (forall k l i j, k < l -> idx k i -> idx l j -> i < j)
    /\ (forall k l i j,
          k < l -> idx k i -> idx l j -> tree_embed (f i) (f j)).
Proof.
  intro f.
  destruct (kruskal_ascending_rule (of_fun f) (of_fun_is_rseq FTree f))
    as [idx [Hidx [Hmono Hasc]]].
  exists idx. split; [exact Hidx | split; [exact Hmono | ]].
  intros k l i j Hkl Hi Hj.
  exact (Hasc k l i j (f i) (f j) Hkl Hi Hj eq_refl eq_refl).
Qed.

(** the sub-history handed over as a function: here [L4_witness] enters *)
Theorem kruskal_monotone_subseq : forall f : nat -> FTree,
  has_monotone_subseq tree_embed f.
Proof.
  intro f.
  destruct (kruskal_ascending_functions f) as [idx [[Htot Hfun] [Hmono Hasc]]].
  set (w := fun k : nat => L4_witness (idx k) (Htot k)).
  assert (Hw : forall k, idx k (proj1_sig (w k))).
  { intro k. exact (proj2_sig (w k)). }
  exists (fun k => proj1_sig (w k)). split.
  - intro k. exact (Hmono k (S k) _ _ (Nat.lt_succ_diag_r k) (Hw k) (Hw (S k))).
  - intro k. exact (Hasc k (S k) _ _ (Nat.lt_succ_diag_r k) (Hw k) (Hw (S k))).
Qed.
