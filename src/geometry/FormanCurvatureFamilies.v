(** * FormanCurvatureFamilies.v — Forman curvature on EVERY path graph and on
      EVERY complete graph
      (Part XII, chapter 2: "Curvature as angular defect", the combinatorial face)

    Elements: vertices — natural numbers; a graph — the function giving the
              list of neighbours of a vertex; an edge (u, v).
    Roles:    the degree of an end and the number of common neighbours =
              role-local data of an edge; the Forman curvature
              4 - deg u - deg v + 3 |common neighbours| = role-combinatorial
              curvature of the edge ([GraphCurvature.forman_curvature]).
    Rules:    the path graph 0 - 1 - ... - (n-1); the complete graph K_n.

    ============ E/R/R разбор ============
      Rules (L5): правило смежности (цепь; полный граф) и формула Формана для
                  ребра.
      Roles (L4): степень вершины и число общих соседей — роли-данные ребра;
                  кривизна Формана — роль-мера ребра.
      Elements  : конечные данные (L1 + P4): номера вершин и списки соседей.
    ДИАГНОСТИКА P4: слова «на цепи кривизна нулевая, на полном графе —
    положительная» стали утверждениями о ВСЕХ рёбрах ВСЕХ графов семейства, а
    не об одном ребре одного выписанного графа. При этом обнаружилась граница:
    на крайнем ребре цепи кривизна равна 1, нулевая она только на внутренних
    рёбрах.

    PROVED (all closed under the global context):
      - the 4-node chain, the triangle and K4 of [GraphCurvature.v] are
        members of the families ([chain_adj_is_path_4], [tri_is_complete_3],
        [k4_is_complete_4]);
      - ★ every interior edge of every path graph has curvature 0
        ([path_interior_flat]);
      - the boundary edge of every path graph with at least 3 vertices has
        curvature 1 ([path_boundary_curved]);
      - ★ every edge of every complete graph K_n has curvature n
        ([complete_graph_curvature]), hence positive
        ([complete_graph_positive]).

    NOT claimed: Forman curvature of an arbitrary graph; any relation between
    the Forman curvature and the angular defect; Ollivier curvature.

    STATUS: 10 Qed, 0 Admitted, 0 axioms
    Author: Horsocrates | Date: December 2026
*)

From Stdlib Require Import ZArith Lia List Bool PeanoNat.
Import ListNotations.
From ToS Require Import geometry.GraphCurvature.

(* the path graph 0 - 1 - ... - (n-1) *)
Definition path_graph_adj (n v : nat) : list nat :=
  (if (1 <=? v)%nat && (v <? n)%nat then [(v - 1)%nat] else [])
  ++ (if (S v <? n)%nat then [S v] else []).

(* the 4-node chain of the file is the path graph on 4 nodes *)
Lemma chain_adj_is_path_4 : forall v, path_graph_adj 4 v = chain_adj v.
Proof. intro v. do 5 (destruct v as [ | v ]; [ reflexivity | ]). reflexivity. Qed.

(* every INTERIOR edge of every path graph is flat *)
Theorem path_interior_flat : forall n u, (1 <= u)%nat -> (u + 2 < n)%nat ->
  forman_curvature (path_graph_adj n) u (S u) = 0%Z.
Proof.
  intros n u H1 H2. unfold forman_curvature, degree, common_neighbors, path_graph_adj.
  replace (1 <=? u)%nat with true by (symmetry; apply Nat.leb_le; lia).
  replace (u <? n)%nat with true by (symmetry; apply Nat.ltb_lt; lia).
  replace (S u <? n)%nat with true by (symmetry; apply Nat.ltb_lt; lia).
  replace (1 <=? S u)%nat with true by (symmetry; apply Nat.leb_le; lia).
  replace (S (S u) <? n)%nat with true by (symmetry; apply Nat.ltb_lt; lia).
  cbn [andb app length filter existsb].
  repeat match goal with
         | |- context [Nat.eqb ?a ?b] => rewrite (proj2 (Nat.eqb_neq a b)) by lia
         end.
  reflexivity.
Qed.

(* the BOUNDARY edge of every path graph (n >= 3) has curvature 1, not 0 *)
Theorem path_boundary_curved : forall n, (3 <= n)%nat ->
  forman_curvature (path_graph_adj n) 0 1 = 1%Z.
Proof.
  intros n H. unfold forman_curvature, degree, common_neighbors, path_graph_adj.
  replace (0 <? n)%nat with true by (symmetry; apply Nat.ltb_lt; lia).
  replace (1 <? n)%nat with true by (symmetry; apply Nat.ltb_lt; lia).
  replace (2 <? n)%nat with true by (symmetry; apply Nat.ltb_lt; lia).
  simpl. reflexivity.
Qed.

(* the complete graph K_n *)
Definition complete_graph_adj (n v : nat) : list nat :=
  if (v <? n)%nat then filter (fun w => negb (Nat.eqb w v)) (seq 0 n) else [].

Lemma k4_is_complete_4 : forall v, complete_graph_adj 4 v = k4_adj v.
Proof. intro v. do 5 (destruct v as [ | v ]; [ reflexivity | ]). reflexivity. Qed.
Lemma tri_is_complete_3 : forall v, complete_graph_adj 3 v = tri_adj v.
Proof. intro v. do 4 (destruct v as [ | v ]; [ reflexivity | ]). reflexivity. Qed.

Lemma filter_neq_length : forall (l : list nat) v, NoDup l -> In v l ->
  S (length (filter (fun w => negb (Nat.eqb w v)) l)) = length l.
Proof.
  induction l as [ | x l IH ]; intros v Hnd Hin.
  - contradiction.
  - inversion Hnd as [ | x' l' Hx Hl ]; subst. simpl.
    destruct (Nat.eqb_spec x v) as [ E | NE ]; simpl.
    + subst x. f_equal.
      assert (F : filter (fun w => negb (Nat.eqb w v)) l = l).
      { clear - Hx. induction l as [ | y l IHl ]; simpl; [ reflexivity | ].
        destruct (Nat.eqb_spec y v) as [ E | NE ]; simpl.
        - subst y. exfalso. apply Hx. left. reflexivity.
        - f_equal. apply IHl. intro H. apply Hx. right. exact H. }
      rewrite F. reflexivity.
    + f_equal. apply IH; [ exact Hl | ]. destruct Hin as [ H | H ]; [ congruence | exact H ].
Qed.

Lemma complete_degree : forall n v, (v < n)%nat -> S (degree (complete_graph_adj n) v) = n.
Proof.
  intros n v H. unfold degree, complete_graph_adj. rewrite (proj2 (Nat.ltb_lt v n) H).
  rewrite filter_neq_length; [ apply length_seq | apply seq_NoDup | apply in_seq; lia ].
Qed.

Lemma complete_common : forall n u v, (u < n)%nat -> (v < n)%nat -> u <> v ->
  S (S (common_neighbors (complete_graph_adj n) u v)) = n.
Proof.
  intros n u v Hu Hv Huv. unfold common_neighbors, complete_graph_adj.
  rewrite (proj2 (Nat.ltb_lt u n) Hu), (proj2 (Nat.ltb_lt v n) Hv).
  set (Lu := filter (fun w => negb (Nat.eqb w u)) (seq 0 n)).
  set (Lv := filter (fun w => negb (Nat.eqb w v)) (seq 0 n)).
  assert (E : filter (fun w => existsb (Nat.eqb w) Lv) Lu
              = filter (fun w => negb (Nat.eqb w v)) Lu).
  { apply filter_ext_in. intros w Hw. unfold Lu in Hw. apply filter_In in Hw.
    destruct Hw as [Hw1 Hw2].
    destruct (Nat.eqb_spec w v) as [ Ewv | Nwv ]; simpl.
    - apply not_true_is_false. intro Hex. apply existsb_exists in Hex.
      destruct Hex as [x [Hx Hwx]]. apply Nat.eqb_eq in Hwx. subst x.
      unfold Lv in Hx. apply filter_In in Hx. destruct Hx as [_ Hx]. subst w.
      rewrite Nat.eqb_refl in Hx. discriminate Hx.
    - apply existsb_exists. exists w. split; [ | apply Nat.eqb_refl ].
      unfold Lv. apply filter_In. split; [ exact Hw1 | ].
      apply negb_true_iff. apply Nat.eqb_neq. exact Nwv. }
  rewrite E.
  assert (L1 : S (length Lu) = n).
  { unfold Lu. rewrite filter_neq_length;
      [ apply length_seq | apply seq_NoDup | apply in_seq; lia ]. }
  assert (L2 : S (length (filter (fun w => negb (Nat.eqb w v)) Lu)) = length Lu).
  { apply filter_neq_length.
    - unfold Lu. apply NoDup_filter. apply seq_NoDup.
    - unfold Lu. apply filter_In. split; [ apply in_seq; lia | ].
      apply negb_true_iff. apply Nat.eqb_neq. intro Hc. apply Huv. symmetry. exact Hc. }
  lia.
Qed.

(* ★ every edge of every complete graph K_n has Forman curvature n > 0 *)
Theorem complete_graph_curvature : forall n u v, (u < n)%nat -> (v < n)%nat -> u <> v ->
  forman_curvature (complete_graph_adj n) u v = Z.of_nat n.
Proof.
  intros n u v Hu Hv Huv. unfold forman_curvature.
  pose proof (complete_degree n u Hu). pose proof (complete_degree n v Hv).
  pose proof (complete_common n u v Hu Hv Huv). lia.
Qed.

Corollary complete_graph_positive : forall n u v, (u < n)%nat -> (v < n)%nat -> u <> v ->
  (0 < forman_curvature (complete_graph_adj n) u v)%Z.
Proof. intros n u v Hu Hv Huv. rewrite complete_graph_curvature by assumption. lia. Qed.
