(** * GraphReachability.v — the search of Graph.v answers the question it is asked

    WHAT IS PROVED
      Graph.v defines [is_reachable] and [is_acyclic_bool] as searches with a limit of fuel (the
      number of vertices).  Here it is proved that on a well-formed graph the limit loses nothing:
        is_reachable g u v = true      <-> there is a path from u to v     [is_reachable_correct]
        is_acyclic_bool g = true       <-> no vertex lies on a cycle       [is_acyclic_correct]
      so "there is a path" and "there is a cycle" are decided for every finite graph, without the
      excluded middle.  The reason is the place of finiteness: a path may be freed of repetitions
      ([path_without_repetition]), and a list of distinct vertices is not longer than the list of all
      vertices.

    E/R/R
      Rules    the relation of adjacency; the rule of search: go along an edge to a vertex not yet met
      Roles    "path from u to v", "cycle through v": roles of a list of vertices under the relation
      Elements the list of vertices, the list of edges, the list of vertices already met
      P4       the search ends because the list of vertices is finite; on an endless path the same
               question costs LPO            [reachability_on_infinite_paths_is_LPO]

    STATUS: 13 Qed, 0 Admitted, 0 axioms
    Author: Horsocrates (audit of the tome, Part XVII) | Date: December 2026 *)

From Stdlib Require Import List Arith Lia Bool.
From ToS Require Import foundation.RoleLimitLadder.
From ToS Require Import stdlib.Graph.
Import ListNotations.

(** [walk g u p v]: from u along the edges through the vertices of p, the last of which is v;
    the empty walk stays at u. *)
Inductive walk (g : Graph) : nat -> list nat -> nat -> Prop :=
| walk_stay : forall u, walk g u [] u
| walk_step : forall u w p v, In (u, w) (g_edges g) -> walk g w p v -> walk g u (w :: p) v.

Definition path (g : Graph) (u v : nat) : Prop := exists p, walk g u p v.

(** A cycle through v: at least one edge out of v and a way back. *)
Definition cycle_through (g : Graph) (v : nat) : Prop := exists p, p <> [] /\ walk g v p v.

Lemma neighbors_spec : forall g u w, In w (neighbors u g) <-> In (u, w) (g_edges g).
Proof.
  intros g u w. unfold neighbors. rewrite in_map_iff. split.
  - intros [[a b] [E H]]. simpl in E. subst b. apply filter_In in H. destruct H as [H E].
    simpl in E. apply Nat.eqb_eq in E. subst a. exact H.
  - intro H. exists (u, w). split; [ reflexivity | ]. apply filter_In. split; [ exact H | ].
    simpl. apply Nat.eqb_refl.
Qed.

Lemma met_spec : forall x l, existsb (Nat.eqb x) l = true <-> In x l.
Proof.
  intros x l. rewrite existsb_exists. split.
  - intros [y [Hy E]]. apply Nat.eqb_eq in E. subst y. exact Hy.
  - intro H. exists x. split; [ exact H | apply Nat.eqb_refl ].
Qed.

(** What the search finds is a path. *)
Lemma search_sound : forall n g met u v, reachable_fuel n g met u v = true -> path g u v.
Proof.
  induction n as [| n IH]; intros g met u v H; simpl in H.
  - apply Nat.eqb_eq in H. subst v. exists []. constructor.
  - destruct (Nat.eqb u v) eqn:E.
    + apply Nat.eqb_eq in E. subst v. exists []. constructor.
    + destruct (existsb (Nat.eqb u) met); [ discriminate | ].
      apply existsb_exists in H. destruct H as [w [Hw H]].
      apply neighbors_spec in Hw. destruct (IH _ _ _ _ H) as [p Hp].
      exists (w :: p). econstructor; eassumption.
Qed.

(** The tail of a walk after the last place where x stands. *)
Lemma walk_from_last : forall g x p u v, walk g u p v -> In x (u :: p) ->
  exists q, walk g x q v /\ ~ In x q /\ incl q p /\ length q <= length p.
Proof.
  intros g x p. induction p as [| w p IH]; intros u v H Hx.
  - inversion H; subst. destruct Hx as [<- | []]. exists [].
    split; [ constructor | split; [ intros [] | split; [ apply incl_refl | simpl; lia ] ] ].
  - inversion H as [ | u' w' p' v' He Hw ]; subst.
    destruct (in_dec Nat.eq_dec x (w :: p)) as [Hin | Hout].
    + destruct (IH w v Hw Hin) as [q [Hq [Hn [Hi Hl]]]]. exists q.
      split; [ exact Hq | split; [ exact Hn | split; [ intros y Hy; right; auto | simpl; lia ] ] ].
    + destruct Hx as [<- | Hx]; [ | contradiction ].
      exists (w :: p). split; [ exact H | split; [ exact Hout | split; [ apply incl_refl | simpl; lia ] ] ].
Qed.

(** A walk may be freed of repetitions. *)
Lemma path_without_repetition : forall g n p u v, length p <= n -> walk g u p v ->
  exists q, walk g u q v /\ NoDup (u :: q) /\ incl q p.
Proof.
  intros g. induction n as [| n IH]; intros p u v Hl H.
  - destruct p; [ | simpl in Hl; lia ]. exists []. split; [ exact H | ].
    split; [ constructor; [ intros [] | constructor ] | apply incl_refl ].
  - destruct (walk_from_last g u p u v H (or_introl eq_refl)) as [q [Hq [Hn [Hi Hlq]]]].
    destruct q as [| w q].
    + exists []. split; [ exact Hq | split; [ constructor; [ intros [] | constructor ] | intros y [] ] ].
    + inversion Hq as [ | u' w' q' v' He Hw ]; subst.
      destruct (IH q w v) as [r [Hr [Hrn Hri]]]; [ simpl in Hlq; lia | exact Hw | ].
      exists (w :: r). split; [ econstructor; eassumption | ].
      assert (Hwr : incl (w :: r) (w :: q)).
      { intros y [<- | Hy]; [ left; reflexivity | right; auto ]. }
      split; [ constructor; [ intro K; apply Hn, Hwr, K | exact Hrn ] | ].
      eapply incl_tran; [ exact Hwr | exact Hi ].
Qed.

(** A walk without repetitions that avoids the vertices already met is found. *)
Lemma search_complete : forall g p n met u v, walk g u p v -> NoDup (u :: p) ->
  (forall x, In x (u :: p) -> x <> v -> ~ In x met) -> length p <= n ->
  reachable_fuel n g met u v = true.
Proof.
  intros g p. induction p as [| w p IH]; intros n met u v H Hn Hm Hl.
  - inversion H; subst. destruct n; simpl; rewrite Nat.eqb_refl; reflexivity.
  - inversion H as [ | u' w' p' v' He Hw ]; subst.
    destruct n as [| n]; [ simpl in Hl; lia | ]. simpl.
    destruct (Nat.eqb u v) eqn:E; [ reflexivity | ]. apply Nat.eqb_neq in E.
    destruct (existsb (Nat.eqb u) met) eqn:Em.
    { exfalso. apply met_spec in Em. exact (Hm u (or_introl eq_refl) E Em). }
    apply existsb_exists. exists w. split; [ apply neighbors_spec; exact He | ].
    inversion Hn as [ | x l Hx Hn' ]; subst.
    apply IH; [ exact Hw | exact Hn' | | simpl in Hl; lia ].
    intros x Hx' Hxv [<- | Hin]; [ contradiction | ].
    exact (Hm x (or_intror Hx') Hxv Hin).
Qed.

Lemma walk_in_nodes : forall g, well_formed g -> forall p u v, walk g u p v -> incl p (g_nodes g).
Proof.
  intros g Hg p. induction p as [| w p IH]; intros u v H x Hx; [ destruct Hx | ].
  inversion H as [ | u' w' p' v' He Hw ]; subst.
  destruct Hx as [<- | Hx]; [ exact (proj2 (Hg _ _ He)) | exact (IH _ _ Hw x Hx) ].
Qed.

(** THE SEARCH IS EXACT for reachability. *)
Theorem is_reachable_correct : forall g u v, well_formed g ->
  (is_reachable g u v = true <-> path g u v).
Proof.
  intros g u v Hg. split; [ apply search_sound | ]. intros [p Hp].
  destruct (path_without_repetition g (length p) p u v (le_n _) Hp) as [q [Hq [Hn _]]].
  unfold is_reachable. eapply search_complete; [ exact Hq | exact Hn | intros x _ _ [] | ].
  inversion Hn as [ | x l _ Hnq ]; subst. unfold num_nodes.
  apply NoDup_incl_length; [ exact Hnq | eapply walk_in_nodes; eassumption ].
Qed.

Corollary reachability_is_decided : forall g u v, well_formed g -> {path g u v} + {~ path g u v}.
Proof.
  intros g u v Hg. destruct (is_reachable g u v) eqn:E.
  - left. apply is_reachable_correct; assumption.
  - right. intro H. apply (is_reachable_correct g u v Hg) in H. rewrite H in E. discriminate.
Qed.

(** THE SEARCH IS EXACT for cycles. *)
Theorem is_acyclic_correct : forall g, well_formed g ->
  (is_acyclic_bool g = true <-> forall v, ~ cycle_through g v).
Proof.
  intros g Hg. unfold is_acyclic_bool. rewrite forallb_forall. split.
  - intros H v [p [Hne Hp]]. destruct p as [| w p]; [ contradiction | ].
    inversion Hp as [ | u' w' p' v' He Hw ]; subst.
    specialize (H v (proj1 (Hg _ _ He))). apply negb_true_iff in H.
    assert (K : existsb (fun nxt => reachable_fuel (num_nodes g) g [v] nxt v) (neighbors v g) = true).
    { apply existsb_exists. exists w. split; [ apply neighbors_spec; exact He | ].
      destruct (path_without_repetition g (length p) p w v (le_n _) Hw) as [q [Hq [Hn _]]].
      eapply search_complete; [ exact Hq | exact Hn | | ].
      - intros x _ Hxv [<- | []]. apply Hxv. reflexivity.
      - inversion Hn as [ | x l _ Hnq ]; subst. unfold num_nodes.
        apply NoDup_incl_length; [ exact Hnq | eapply walk_in_nodes; eassumption ]. }
    rewrite K in H. discriminate.
  - intros H v _. apply negb_true_iff. destruct (existsb _ _) eqn:E; [ exfalso | reflexivity ].
    apply existsb_exists in E. destruct E as [w [Hw E]]. apply neighbors_spec in Hw.
    destruct (search_sound _ _ _ _ _ E) as [p Hp]. apply (H v).
    exists (w :: p). split; [ discriminate | econstructor; eassumption ].
Qed.

Corollary cycles_are_decided : forall g, well_formed g ->
  {forall v, ~ cycle_through g v} + {~ forall v, ~ cycle_through g v}.
Proof.
  intros g Hg. destruct (is_acyclic_bool g) eqn:E.
  - left. apply is_acyclic_correct; assumption.
  - right. intro H. apply (is_acyclic_correct g Hg) in H. rewrite H in E. discriminate.
Qed.

(* ===================================================================== *)
(*  Where the finiteness works: the same rule on an infinite graph         *)
(* ===================================================================== *)

(** An infinite graph is given by its rule of neighbours.  Over the places of a yes/no process g the
    rule is: from (n, waiting) step to (n+1, waiting), and to the goal when g says yes at n. *)
Inductive arrives (g : nat -> bool) : nat -> Prop :=
| arrive_now : forall n, g n = true -> arrives g n
| arrive_later : forall n, arrives g (S n) -> arrives g n.

Lemma arrives_spec : forall g n, arrives g n <-> exists m, n <= m /\ g m = true.
Proof.
  intros g n. split.
  - induction 1 as [n H | n H [m [Hm Hg]]]; [ exists n; split; [ lia | exact H ] | exists m; split; [ lia | exact Hg ] ].
  - intros [m [Hm Hg]]. remember (m - n) as d eqn:Ed. revert n Hm Ed.
    induction d as [| d IH]; intros n Hm Ed.
    + replace n with m by lia. apply arrive_now. exact Hg.
    + apply arrive_later. apply IH; lia.
Qed.

(** On this infinite path "is the goal reachable from the first place" is the question LPO answers:
    a verdict for all such graphs is LPO itself. *)

Theorem reachability_on_infinite_paths_is_LPO :
  (forall g : nat -> bool, arrives g 0 \/ ~ arrives g 0) <-> LPO.
Proof.
  split.
  - intros H g. destruct (H g) as [Y | N].
    + left. apply arrives_spec in Y. destruct Y as [m [_ Hm]]. exists m. exact Hm.
    + right. intro m. destruct (g m) eqn:E; [ exfalso | reflexivity ].
      apply N. apply arrives_spec. exists m. split; [ lia | exact E ].
  - intros H g. destruct (H g) as [[m Hm] | Hn].
    + left. apply arrives_spec. exists m. split; [ lia | exact Hm ].
    + right. intro Y. apply arrives_spec in Y. destruct Y as [m [_ Hm]]. rewrite Hn in Hm. discriminate.
Qed.
