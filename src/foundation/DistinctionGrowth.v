(** * DistinctionGrowth.v — two variants of a new distinction on trees: in width and in depth

    Слово автора (08.12.2026): «Два варианта нового различения: новое в
    рамках данной системы (различие новой планеты в рамках Солнечной
    Системы) или различие внутри уже различенного (различие внутри атома
    выводит на новый уровень)».

    The reading of the audit (not the author's formula): on a tree of
    distinctions the first variant is one more part at the same node, the
    second variant is a leaf that gets an inside with two sides.

    Elements: FTree (a tree of distinctions, no labels); wide_step, deep_step;
              the counts tree_parts, tree_insides, tree_levels, width_at
    Roles:    wide_step -- a new distinction within the given system;
              deep_step -- a distinction inside the already distinguished;
              grown -- a tree obtained from one leaf by such steps
    Rules:    each step adds exactly one part; only the deep step adds a thing
              with an inside; a wide step keeps the number of levels; both
              steps embed the old tree into the new one, so a history made of
              such steps preserves at every step; the trees grown from one
              leaf are exactly those in which every node has at least two parts
    Status:   Foundation (direction 7 of the audit plan)

    ============ E/R/R разбор ============
      Elements : деревья различений без меток (FTree); два шага роста.
      Roles    : шаг вширь — новая часть у того же узла (тот же уровень);
                 шаг вглубь — у листа появляется внутреннее с двумя сторонами
                 (новый уровень в этом месте).
      Rules    : оба шага добавляют ровно одну часть; число имеющих
                 внутреннее растёт только при шаге вглубь; прежнее дерево
                 вкладывается в новое.
      ДИАГНОСТИКА (P4, «могло ли быть иначе»): чтение двух вариантов как двух
      шагов на дереве — чтение аудита; две стороны у нового внутреннего — по
      ERRFromDistinction.roles_are_exactly_two (ролей у различения две);
      чтение «число ролей уровня = ширина уровня дерева» — тоже чтение
      аудита; шага с одной стороной (рефлексивного) среди двух вариантов
      нет — в NestedDistinction.v рефлексивный уровень назван постулатом.

    STATUS: 37 Qed, 0 Admitted, 0 axioms; what the formulas hold: the closing note at the end
    Author: Horsocrates | Date: December 2026
*)

From Stdlib Require Import List Lia PeanoNat.
Import ListNotations.

From ToS Require Import settheory.FiniteTreeEmbedding.
From ToS Require Import settheory.TreeEmbedOrder.
From ToS Require Import foundation.L5_as_Theorem.
From ToS Require Import foundation.NestedDistinction.

(* ================================================================== *)
(*  THE TWO STEPS                                                      *)
(* ================================================================== *)

(** Variant 1, in width: a node (a system with its parts) gets one more
    part.  The place of the new part among the others is free. *)
Inductive wide_step : FTree -> FTree -> Prop :=
  | wide_here : forall pre post,
      wide_step (FNode (pre ++ post)) (FNode (pre ++ FLeaf :: post))
  | wide_inside : forall pre t t' post,
      wide_step t t' ->
      wide_step (FNode (pre ++ t :: post)) (FNode (pre ++ t' :: post)).

(** Variant 2, in depth: a leaf (a part with no inside) gets an inside --
    a distinction with two sides. *)
Inductive deep_step : FTree -> FTree -> Prop :=
  | deep_here : deep_step FLeaf (FNode [FLeaf; FLeaf])
  | deep_inside : forall pre t t' post,
      deep_step t t' ->
      deep_step (FNode (pre ++ t :: post)) (FNode (pre ++ t' :: post)).

(** A new distinction: one of the two variants. *)
Definition distinction_step (t t' : FTree) : Prop :=
  wide_step t t' \/ deep_step t t'.

(* ================================================================== *)
(*  THREE COUNTS                                                       *)
(* ================================================================== *)

(** The number of parts with no inside (leaves). *)
Fixpoint tree_parts (t : FTree) : nat :=
  match t with
  | FLeaf => 1
  | FNode ch => list_sum (map tree_parts ch)
  end.

(** The number of things that have an inside (nodes). *)
Fixpoint tree_insides (t : FTree) : nat :=
  match t with
  | FLeaf => 0
  | FNode ch => S (list_sum (map tree_insides ch))
  end.

(** The number of levels. *)
Fixpoint tree_levels (t : FTree) : nat :=
  match t with
  | FLeaf => 0
  | FNode ch => S (list_max (map tree_levels ch))
  end.

Lemma list_sum_map_split : forall (f : FTree -> nat) pre t post,
  list_sum (map f (pre ++ t :: post)) =
  list_sum (map f pre) + f t + list_sum (map f post).
Proof. intros. rewrite map_app, list_sum_app. simpl. lia. Qed.

Lemma list_max_map_split : forall (f : FTree -> nat) pre t post,
  list_max (map f (pre ++ t :: post)) =
  Nat.max (list_max (map f pre)) (Nat.max (f t) (list_max (map f post))).
Proof. intros. rewrite map_app, list_max_app. reflexivity. Qed.

(** Links to the counts of FiniteTreeEmbedding.v: the number of levels is
    tree_depth; tree_size is the number of parts plus the number of things
    with an inside. *)
Lemma fold_left_max_is_list_max : forall (f : FTree -> nat) ch a,
  fold_left (fun acc c => Nat.max acc (f c)) ch a = Nat.max a (list_max (map f ch)).
Proof.
  intros f ch. induction ch as [| c ch IH]; intro a.
  - simpl. lia.
  - cbn [fold_left map]. rewrite IH.
    change (list_max (f c :: map f ch)) with (Nat.max (f c) (list_max (map f ch))). lia.
Qed.

Lemma fold_left_add_is_list_sum : forall (f : FTree -> nat) ch a,
  fold_left (fun acc c => acc + f c) ch a = a + list_sum (map f ch).
Proof.
  intros f ch. induction ch as [| c ch IH]; intro a.
  - simpl. lia.
  - cbn [fold_left map]. rewrite IH.
    change (list_sum (f c :: map f ch)) with (f c + list_sum (map f ch)). lia.
Qed.

Lemma list_sum_map_add : forall (f g h : FTree -> nat) l,
  (forall x, In x l -> f x = g x + h x) ->
  list_sum (map f l) = list_sum (map g l) + list_sum (map h l).
Proof.
  intros f g h l. induction l as [| c l IH]; intro H.
  - reflexivity.
  - cbn [map].
    change (list_sum (f c :: map f l)) with (f c + list_sum (map f l)).
    change (list_sum (g c :: map g l)) with (g c + list_sum (map g l)).
    change (list_sum (h c :: map h l)) with (h c + list_sum (map h l)).
    rewrite (H c (or_introl eq_refl)).
    rewrite IH by (intros x Hx; apply H; right; exact Hx). lia.
Qed.

Theorem tree_levels_is_tree_depth : forall t, tree_levels t = tree_depth t.
Proof.
  intro t. induction t as [| l IH] using FTree_ind_children.
  - reflexivity.
  - cbn [tree_levels tree_depth].
    rewrite (fold_left_max_is_list_max tree_depth), Nat.max_0_l.
    f_equal. f_equal. apply map_ext_in. exact IH.
Qed.

Theorem tree_size_is_parts_plus_insides : forall t,
  tree_size t = tree_parts t + tree_insides t.
Proof.
  intro t. induction t as [| l IH] using FTree_ind_children.
  - reflexivity.
  - cbn [tree_size tree_parts tree_insides].
    rewrite (fold_left_add_is_list_sum tree_size).
    rewrite (list_sum_map_add tree_size tree_parts tree_insides l IH). lia.
Qed.

(** In width: one more part; the same number of things with an inside;
    the same number of levels. *)
Theorem wide_step_counts : forall t t', wide_step t t' ->
  tree_parts t' = S (tree_parts t) /\ tree_insides t' = tree_insides t /\
  tree_levels t' = tree_levels t.
Proof.
  intros t t' H. induction H as [pre post | pre t t' post H [IHp [IHi IHl]]].
  - cbn [tree_parts tree_insides tree_levels].
    rewrite (list_sum_map_split tree_parts), (list_sum_map_split tree_insides).
    rewrite (list_max_map_split tree_levels).
    rewrite !map_app, !list_sum_app, !list_max_app. simpl. lia.
  - cbn [tree_parts tree_insides tree_levels].
    rewrite !(list_sum_map_split tree_parts), !(list_sum_map_split tree_insides).
    rewrite !(list_max_map_split tree_levels). lia.
Qed.

(** In depth: one more part; one more thing with an inside; the number of
    levels does not fall and grows by at most one. *)
Theorem deep_step_counts : forall t t', deep_step t t' ->
  tree_parts t' = S (tree_parts t) /\ tree_insides t' = S (tree_insides t) /\
  tree_levels t <= tree_levels t' <= S (tree_levels t).
Proof.
  intros t t' H. induction H as [| pre t t' post H [IHp [IHi IHl]]].
  - simpl. lia.
  - cbn [tree_parts tree_insides tree_levels].
    rewrite !(list_sum_map_split tree_parts), !(list_sum_map_split tree_insides).
    rewrite !(list_max_map_split tree_levels). lia.
Qed.

(** The two variants are different steps: no pair of trees is both. *)
Theorem the_two_variants_are_different : forall t t',
  wide_step t t' -> deep_step t t' -> False.
Proof.
  intros t t' Hw Hd.
  destruct (wide_step_counts _ _ Hw) as [_ [Hi _]].
  destruct (deep_step_counts _ _ Hd) as [_ [Hi' _]]. lia.
Qed.

(** Each new distinction adds exactly one part. *)
Theorem each_new_distinction_adds_one_part : forall t t',
  distinction_step t t' -> tree_parts t' = S (tree_parts t).
Proof.
  intros t t' [H | H].
  - destruct (wide_step_counts _ _ H) as [Hp _]. exact Hp.
  - destruct (deep_step_counts _ _ H) as [Hp _]. exact Hp.
Qed.

(** No new distinction leads back. *)
Theorem no_distinction_step_goes_back : forall t t',
  distinction_step t t' -> ~ distinction_step t' t.
Proof.
  intros t t' H H'.
  pose proof (each_new_distinction_adds_one_part _ _ H).
  pose proof (each_new_distinction_adds_one_part _ _ H'). lia.
Qed.

(* ================================================================== *)
(*  BOTH STEPS PRESERVE: THE OLD TREE EMBEDS INTO THE NEW ONE          *)
(* ================================================================== *)

Lemma list_embed_insert : forall pre post,
  list_embed (pre ++ post) (pre ++ FLeaf :: post).
Proof.
  induction pre as [| a pre IH]; intro post; simpl.
  - apply lembed_skip. apply list_embed_refl.
  - apply lembed_cons; [ apply tree_embed_refl | apply IH ].
Qed.

Lemma list_embed_replace : forall pre t t' post,
  tree_embed t t' -> list_embed (pre ++ t :: post) (pre ++ t' :: post).
Proof.
  induction pre as [| a pre IH]; intros t t' post H; simpl.
  - apply lembed_cons; [ exact H | apply list_embed_refl ].
  - apply lembed_cons; [ apply tree_embed_refl | apply IH; exact H ].
Qed.

Theorem wide_step_embeds : forall t t', wide_step t t' -> tree_embed t t'.
Proof.
  intros t t' H. induction H as [pre post | pre t t' post H IH].
  - apply embed_node_match. apply list_embed_insert.
  - apply embed_node_match. apply list_embed_replace. exact IH.
Qed.

Theorem deep_step_embeds : forall t t', deep_step t t' -> tree_embed t t'.
Proof.
  intros t t' H. induction H as [| pre t t' post H IH].
  - apply embed_leaf.
  - apply embed_node_match. apply list_embed_replace. exact IH.
Qed.

(** A history of distinctions: at every step either nothing is done or a
    new distinction of one of the two variants is made. *)
Definition grows_by_distinctions (D : DistinctionHistory) : Prop :=
  forall k, D (S k) = D k \/ distinction_step (D k) (D (S k)).

(** Such a history preserves at every step: this is the premise of item (a)
    of L5_as_Theorem.v, obtained from what a step of distinction does. *)
Theorem history_of_distinctions_preserves_every_step : forall D,
  grows_by_distinctions D -> forall k, tree_embed (D k) (D (S k)).
Proof.
  intros D HD k. destruct (HD k) as [E | [Hw | Hd]].
  - rewrite E. apply tree_embed_refl.
  - apply wide_step_embeds. exact Hw.
  - apply deep_step_embeds. exact Hd.
Qed.

(** A link to L5_from_consecutive. *)
Corollary history_of_distinctions_has_monotone_subsequence : forall D,
  grows_by_distinctions D -> has_monotone_subsequence D.
Proof.
  intros D HD. apply L5_from_consecutive.
  apply history_of_distinctions_preserves_every_step. exact HD.
Qed.

(** A link to FiniteTreeEmbedding.v: the family fork grows in width. *)
Theorem fork_grows_in_width : forall n, wide_step (fork n) (fork (S n)).
Proof. intro n. exact (wide_here [] (repeat FLeaf n)). Qed.

(* ================================================================== *)
(*  A GROWN TREE: EVERY NODE HAS AT LEAST TWO PARTS                    *)
(* ================================================================== *)

Inductive two_sided : FTree -> Prop :=
  | two_sided_leaf : two_sided FLeaf
  | two_sided_node : forall ch,
      2 <= length ch -> (forall c, In c ch -> two_sided c) ->
      two_sided (FNode ch).

(** A tree obtained from one leaf by new distinctions. *)
Inductive grown : FTree -> Prop :=
  | grown_leaf : grown FLeaf
  | grown_step : forall t t', grown t -> distinction_step t t' -> grown t'.

Lemma wide_step_two_sided : forall t t',
  wide_step t t' -> two_sided t -> two_sided t'.
Proof.
  intros t t' H. induction H as [pre post | pre t t' post H IH]; intro Hts.
  - inversion Hts as [| ch Hlen Hall]; subst.
    apply two_sided_node.
    + rewrite length_app in Hlen. rewrite length_app. simpl. lia.
    + intros c Hc. apply in_app_iff in Hc. destruct Hc as [Hc | [Hc | Hc]].
      * apply Hall. apply in_app_iff. left. exact Hc.
      * subst c. apply two_sided_leaf.
      * apply Hall. apply in_app_iff. right. exact Hc.
  - inversion Hts as [| ch Hlen Hall]; subst.
    apply two_sided_node.
    + rewrite length_app in Hlen. rewrite length_app. simpl in Hlen |- *. lia.
    + intros c Hc. apply in_app_iff in Hc. destruct Hc as [Hc | [Hc | Hc]].
      * apply Hall. apply in_app_iff. left. exact Hc.
      * subst c. apply IH. apply Hall. apply in_app_iff. right. left. reflexivity.
      * apply Hall. apply in_app_iff. right. right. exact Hc.
Qed.

Lemma deep_step_two_sided : forall t t',
  deep_step t t' -> two_sided t -> two_sided t'.
Proof.
  intros t t' H. induction H as [| pre t t' post H IH]; intro Hts.
  - apply two_sided_node; [ simpl; lia | ].
    intros c [Hc | [Hc | []]]; subst c; apply two_sided_leaf.
  - inversion Hts as [| ch Hlen Hall]; subst.
    apply two_sided_node.
    + rewrite length_app in Hlen. rewrite length_app. simpl in Hlen |- *. lia.
    + intros c Hc. apply in_app_iff in Hc. destruct Hc as [Hc | [Hc | Hc]].
      * apply Hall. apply in_app_iff. left. exact Hc.
      * subst c. apply IH. apply Hall. apply in_app_iff. right. left. reflexivity.
      * apply Hall. apply in_app_iff. right. right. exact Hc.
Qed.

(** Every node of a grown tree has at least two parts. *)
Theorem grown_is_two_sided : forall t, grown t -> two_sided t.
Proof.
  intros t H. induction H as [| t t' Hg IH [Hw | Hd]].
  - apply two_sided_leaf.
  - exact (wide_step_two_sided _ _ Hw IH).
  - exact (deep_step_two_sided _ _ Hd IH).
Qed.

(** The converse: every tree in which each node has at least two parts is
    grown from one leaf.  First the node with its parts as leaves (one step
    in depth, then steps in width), then each part in its place. *)
Lemma grown_in_place : forall c, grown c -> forall pre post,
  grown (FNode (pre ++ FLeaf :: post)) -> grown (FNode (pre ++ c :: post)).
Proof.
  intros c Hc. induction Hc as [| t t' Hg IH Hstep]; intros pre post H.
  - exact H.
  - apply grown_step with (t := FNode (pre ++ t :: post)).
    + apply IH. exact H.
    + destruct Hstep as [Hw | Hd].
      * left. apply wide_inside. exact Hw.
      * right. apply deep_inside. exact Hd.
Qed.

Lemma grown_fork : forall n, 2 <= n -> grown (fork n).
Proof.
  intros n H. induction H as [| m Hm IH].
  - apply grown_step with (t := FLeaf); [ apply grown_leaf | right; apply deep_here ].
  - apply grown_step with (t := fork m); [ exact IH | left; apply fork_grows_in_width ].
Qed.

Lemma grown_children : forall rest ready,
  (forall c, In c rest -> grown c) ->
  grown (FNode (ready ++ repeat FLeaf (length rest))) -> grown (FNode (ready ++ rest)).
Proof.
  induction rest as [| c rest IH]; intros ready Hall H.
  - exact H.
  - assert (H1 : grown (FNode (ready ++ c :: repeat FLeaf (length rest)))).
    { apply grown_in_place; [ apply Hall; left; reflexivity | exact H ]. }
    replace (ready ++ c :: rest) with ((ready ++ [c]) ++ rest)
      by (rewrite <- app_assoc; reflexivity).
    apply IH.
    + intros x Hx. apply Hall. right. exact Hx.
    + rewrite <- app_assoc. exact H1.
Qed.

Theorem two_sided_is_grown : forall t, two_sided t -> grown t.
Proof.
  intro t. induction t as [| l IH] using FTree_ind_children; intro Hts.
  - apply grown_leaf.
  - inversion Hts as [| ch Hlen Hall]; subst.
    apply (grown_children l []).
    + intros c Hc. apply IH; [ exact Hc | apply Hall; exact Hc ].
    + apply (grown_fork (length l)). exact Hlen.
Qed.

(** What the two variants give from one leaf: exactly the trees in which
    every thing with an inside has at least two parts. *)
Theorem grown_iff_two_sided : forall t, grown t <-> two_sided t.
Proof.
  intro t. split; [ apply grown_is_two_sided | apply two_sided_is_grown ].
Qed.

Lemma two_sided_node_of_Forall : forall ch,
  2 <= length ch -> Forall two_sided ch -> two_sided (FNode ch).
Proof.
  intros ch H F. apply two_sided_node; [ exact H | apply Forall_forall; exact F ].
Qed.

Ltac two_sided_tac :=
  repeat first [ apply two_sided_leaf
               | apply two_sided_node_of_Forall; [ simpl; lia | ]
               | apply Forall_cons | apply Forall_nil ].

(** A link to FiniteTreeEmbedding.v: a chain (one part at each node) is not
    grown by the two variants. *)
Theorem chain_is_not_grown : forall n, ~ grown (chain (S n)).
Proof.
  intros n H. apply grown_is_two_sided in H. simpl in H.
  inversion H as [| ch Hlen Hall]; subst. simpl in Hlen. lia.
Qed.

(* ================================================================== *)
(*  WIDTHS OF THE LEVELS AND THE RECORD OF ROLE COUNTS                 *)
(* ================================================================== *)

(** The number of parts at level d (level 0: the parts of the root). *)
Fixpoint width_at (d : nat) (t : FTree) {struct d} : nat :=
  match t with
  | FLeaf => 0
  | FNode ch =>
      match d with
      | O => length ch
      | S d' => list_sum (map (width_at d') ch)
      end
  end.

Definition level_widths (t : FTree) : list nat :=
  map (fun d => width_at d t) (seq 0 (tree_levels t)).

Lemma list_sum_not_one : forall l,
  (forall x, In x l -> x <> 1) -> list_sum l <> 1.
Proof.
  induction l as [| a l IH]; intro H; simpl.
  - discriminate.
  - assert (Ha : a <> 1) by (apply H; left; reflexivity).
    assert (Hl : list_sum l <> 1) by (apply IH; intros x Hx; apply H; right; exact Hx).
    lia.
Qed.

(** No level of a two-sided tree has exactly one part. *)
Theorem two_sided_has_no_level_of_width_one : forall d t,
  two_sided t -> width_at d t <> 1.
Proof.
  induction d as [| d IH]; intros t Hts; destruct Hts as [| ch Hlen Hall]; simpl.
  - discriminate.
  - lia.
  - discriminate.
  - apply list_sum_not_one. intros x Hx. apply in_map_iff in Hx.
    destruct Hx as [c [E Hc]]. subst x. apply IH. apply Hall. exact Hc.
Qed.

Corollary grown_has_no_level_of_width_one : forall t d,
  grown t -> width_at d t <> 1.
Proof.
  intros t d H. apply two_sided_has_no_level_of_width_one.
  apply grown_is_two_sided. exact H.
Qed.

(** A record of one number per level does not determine the tree, also among
    grown trees.  The widths 2, 4: the four parts of the second level are
    the sides of two distinctions (one inside each side), or the parts of
    one inside.  The numbers of things with an inside differ: 3 and 2. *)
Definition tree_24_two_insides : FTree :=
  FNode [FNode [FLeaf; FLeaf]; FNode [FLeaf; FLeaf]].
Definition tree_24_one_inside : FTree :=
  FNode [FNode [FLeaf; FLeaf; FLeaf; FLeaf]; FLeaf].

Theorem level_widths_do_not_determine_the_tree :
  grown tree_24_two_insides /\ grown tree_24_one_inside /\
  level_widths tree_24_two_insides = [2; 4] /\
  level_widths tree_24_one_inside = [2; 4] /\
  tree_insides tree_24_two_insides = 3 /\ tree_insides tree_24_one_inside = 2.
Proof.
  split; [ apply two_sided_is_grown; unfold tree_24_two_insides; two_sided_tac | ].
  split; [ apply two_sided_is_grown; unfold tree_24_one_inside; two_sided_tac | ].
  repeat split; reflexivity.
Qed.

(** The first two numbers of the record of NestedDistinction.v, 2 and 3, are
    the widths of a grown tree, in two ways: the inside with three parts is
    at the first side or at the second.  The record does not keep which. *)
Definition tree_23_first : FTree := FNode [FNode [FLeaf; FLeaf; FLeaf]; FLeaf].
Definition tree_23_second : FTree := FNode [FLeaf; FNode [FLeaf; FLeaf; FLeaf]].

Theorem widths_23_are_grown_in_two_ways :
  grown tree_23_first /\ grown tree_23_second /\
  level_widths tree_23_first = [2; 3] /\ level_widths tree_23_second = [2; 3] /\
  tree_23_first <> tree_23_second.
Proof.
  split; [ apply two_sided_is_grown; unfold tree_23_first; two_sided_tac | ].
  split; [ apply two_sided_is_grown; unfold tree_23_second; two_sided_tac | ].
  split; [ reflexivity | split; [ reflexivity | ] ].
  intro H. discriminate H.
Qed.

(** The whole record 2, 3, 1: there is a tree with these widths, and it has
    a node with one part; no grown tree has these widths -- the two variants
    give every node at least two parts. *)
Definition tree_231 : FTree :=
  FNode [FNode [FNode [FLeaf]; FLeaf; FLeaf]; FLeaf].

Theorem the_record_231_as_widths :
  level_widths tree_231 = nd_decomposition sm_distinction /\
  (forall t, grown t -> level_widths t <> nd_decomposition sm_distinction).
Proof.
  split; [ reflexivity | ].
  intros t Hg H. rewrite sm_decomp_is_231 in H. unfold level_widths in H.
  assert (Hn : tree_levels t = 3).
  { apply (f_equal (@length nat)) in H.
    rewrite length_map, length_seq in H. exact H. }
  rewrite Hn in H. simpl in H. injection H as _ _ H2.
  exact (grown_has_no_level_of_width_one t 2 Hg H2).
Qed.

(* ================================================================== *)
(*  TWO EXAMPLES                                                       *)
(* ================================================================== *)

(** Variant 1: a system with two parts gets a third part.  The number of
    levels is the same; the one level has three parts. *)
Theorem example_a_new_part_in_the_system :
  wide_step (FNode [FLeaf; FLeaf]) (FNode [FLeaf; FLeaf; FLeaf]) /\
  tree_levels (FNode [FLeaf; FLeaf; FLeaf]) = tree_levels (FNode [FLeaf; FLeaf]) /\
  level_widths (FNode [FLeaf; FLeaf; FLeaf]) = [3].
Proof.
  split; [ exact (wide_here [FLeaf] [FLeaf]) | split; reflexivity ].
Qed.

(** Variant 2: one of the two parts gets an inside.  A new level is opened;
    both levels have two parts; the tree is grown from one leaf. *)
Theorem example_a_distinction_inside_a_part :
  deep_step (FNode [FLeaf; FLeaf]) (FNode [FNode [FLeaf; FLeaf]; FLeaf]) /\
  tree_levels (FNode [FNode [FLeaf; FLeaf]; FLeaf]) =
    S (tree_levels (FNode [FLeaf; FLeaf])) /\
  level_widths (FNode [FNode [FLeaf; FLeaf]; FLeaf]) = [2; 2] /\
  grown (FNode [FNode [FLeaf; FLeaf]; FLeaf]).
Proof.
  assert (Hd : deep_step (FNode [FLeaf; FLeaf]) (FNode [FNode [FLeaf; FLeaf]; FLeaf])).
  { exact (deep_inside [] FLeaf (FNode [FLeaf; FLeaf]) [FLeaf] deep_here). }
  split; [ exact Hd | split; [ reflexivity | split; [ reflexivity | ] ] ].
  apply grown_step with (t := FNode [FLeaf; FLeaf]); [ | right; exact Hd ].
  apply grown_step with (t := FLeaf); [ apply grown_leaf | right; apply deep_here ].
Qed.

(* ================================================================== *)
(*  CLOSING NOTE: WHAT THE FORMULAS OF THIS FILE HOLD                  *)
(* ================================================================== *)

(** (Audit of foundation, direction 7, December 2026.)
    1. wide_step and deep_step are the reading of the audit of the author's
       two variants of a new distinction; the trees have no labels.  The
       counts are tied to those of FiniteTreeEmbedding.v
       (tree_levels_is_tree_depth, tree_size_is_parts_plus_insides).
    2. Each step adds exactly one part (each_new_distinction_adds_one_part).
       A wide step keeps the number of things with an inside and the number
       of levels (wide_step_counts); a deep step adds one thing with an
       inside (deep_step_counts).  No pair of trees is a step of both kinds
       (the_two_variants_are_different); no step leads back
       (no_distinction_step_goes_back).
    3. Both steps embed the old tree into the new one (wide_step_embeds,
       deep_step_embeds).  So a history in which every step is a new
       distinction, or nothing, preserves at every step
       (history_of_distinctions_preserves_every_step): the premise of item
       (a) of L5_as_Theorem.v follows from the premise grows_by_distinctions.
       history_of_distinctions_has_monotone_subsequence and
       fork_grows_in_width are links to proved facts.
    4. The trees grown from one leaf are exactly the trees in which every
       node has at least two parts (grown_iff_two_sided).  A chain of
       FiniteTreeEmbedding.v is not grown (chain_is_not_grown): the history
       of L5_from_chains is not a history of these two steps.
    5. Reading the role count of a level as the width of the level of a tree
       is the reading of the audit.  Under it: no level of a grown tree has
       exactly one part (grown_has_no_level_of_width_one); the widths 2, 3
       of the record of NestedDistinction.v are the widths of a grown tree,
       in two ways (widths_23_are_grown_in_two_ways); the widths 2, 3, 1 are
       not (the_record_231_as_widths): a level with one part needs a node
       with one part, a step that the two variants do not contain.  In
       NestedDistinction.v the reflexive level is a posit.
    6. One number per level does not determine the tree
       (level_widths_do_not_determine_the_tree).
    7. Two levels may both have two parts
       (example_a_distinction_inside_a_part).
    PRICE: all 37 statements are closed under the global context. *)
