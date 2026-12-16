(** * DichotomyOfCollections.v -- "enumerable or with a perfect part" asked about ALL closed
      collections of processes: the lower bound of its price.

    Part XX, Chapter 1 says that the dichotomy of closed collections ("a closed collection of binary
    processes is enumerable or has a perfect part; there is nothing between") lies on the classical
    side.  The proof in ProcessContinuumHypothesis.v uses excluded middle and extraction, and this
    shows that they are enough.  Here the other bound is proved: the statement about all trees gives
    LPO.  The tree is the one on which "yes" is allowed only after a given search has fired; its paths
    are one process while the search is silent and all processes from some step on when it has fired.

    ============ E/R/R ============
      Rules (L5): "yes" at place i is allowed only if the search has fired by step i.
      Roles (L4): the tree -- a finitely given law of growth; the collection of its paths -- the whole
                  about which the question is asked.
      Elements  : finite sequences of "yes" and "no".
    P4: every node is decided at once; the question is about all paths together.

    KNOWN: in reverse mathematics the theorem "a tree whose paths are not enumerated has a perfect
    subtree" is calibrated much higher (ATR_0, Simpson, V.5.5); LPO is only the first floor of its
    price.
    NEW in this library: the lower bound itself, and the exact reading of enumerability on one family.

    STATUS: 12 Qed, 0 Admitted, 0 axioms
    Author: Horsocrates | Date: December 2026
*)

From Stdlib Require Import List Arith Lia Bool.
From ToS Require Import ProcessTypes.
From ToS Require Import foundation.RoleLimitLadder.
Import ListNotations.

(* ===================================================================== *)
(** ** Part I: the tree of a search                                       *)
(* ===================================================================== *)

Fixpoint fired (g : nat -> bool) (i : nat) : bool :=
  match i with O => g O | S k => fired g k || g (S k) end.

Lemma fired_witness : forall g i, fired g i = true -> exists k, (k <= i)%nat /\ g k = true.
Proof.
  intros g i. induction i as [ | i IH ]; simpl; intros H.
  - exists O. split; [ lia | exact H ].
  - apply orb_true_iff in H. destruct H as [H | H].
    + destruct (IH H) as [k [Hk Hg]]. exists k. split; [ lia | exact Hg ].
    + exists (S i). split; [ lia | exact H ].
Qed.

Lemma fired_from : forall g n i, (n <= i)%nat -> g n = true -> fired g i = true.
Proof.
  intros g n i H Hg. induction H as [ | i H IH ].
  - destruct n; simpl; [ exact Hg | rewrite Hg; apply orb_true_r ].
  - simpl. rewrite IH. reflexivity.
Qed.

Definition search_tree (g : nat -> bool) : PrunedTree :=
  fun sigma => forallb (fun i => negb (nth i sigma false) || fired g i) (seq 0 (length sigma)).

Lemma search_tree_spec : forall g sigma, search_tree g sigma = true <->
  forall i, (i < length sigma)%nat -> nth i sigma false = true -> fired g i = true.
Proof.
  intros g sigma. unfold search_tree. rewrite forallb_forall. split.
  - intros H i Hi Hn. specialize (H i ltac:(apply in_seq; lia)). rewrite Hn in H. exact H.
  - intros H i Hi. apply in_seq in Hi. destruct (nth i sigma false) eqn:E; [ | reflexivity ].
    simpl. apply H; [ lia | exact E ].
Qed.

Lemma search_tree_is_tree : forall g, is_tree (search_tree g).
Proof.
  intros g. split; [ reflexivity | ].
  intros sigma H. rewrite search_tree_spec in *. intros i Hi Hn.
  destruct sigma as [ | b sigma ] using rev_ind; [ simpl in Hi; lia | ].
  clear IHsigma. rewrite removelast_last in Hi, Hn. apply H.
  - rewrite length_app. simpl. lia.
  - rewrite app_nth1; assumption.
Qed.

Lemma search_path_spec : forall g p, is_path (search_tree g) p <-> forall i, p i = true -> fired g i = true.
Proof.
  intros g p. split.
  - intros H i Hi. specialize (H (S i)). rewrite search_tree_spec in H. apply H.
    + rewrite bp_prefix_length. lia.
    + rewrite bp_prefix_nth; [ exact Hi | lia ].
  - intros H n. rewrite search_tree_spec. intros i Hi Hn. rewrite bp_prefix_length in Hi.
    rewrite bp_prefix_nth in Hn; [ | exact Hi ]. apply H. exact Hn.
Qed.

(* ===================================================================== *)
(** ** Part II: enumerability of the paths reads the search               *)
(* ===================================================================== *)

Theorem enumerable_exactly_when_silent : forall g,
  is_enumerable (is_path (search_tree g)) <-> (forall n, g n = false).
Proof.
  intros g. split.
  - intros [f Hf] n. destruct (g n) eqn:E; [ exfalso | reflexivity ].
    set (p := fun i => if i <? n then false else negb (f (i - n) i)).
    assert (Hp : is_path (search_tree g) p).
    { apply search_path_spec. intros i Hi. unfold p in Hi. destruct (Nat.ltb_spec i n); [ discriminate Hi | ].
      exact (fired_from g n i H E). }
    destruct (Hf p Hp) as [m Hm]. specialize (Hm (n + m)). unfold p in Hm.
    destruct (Nat.ltb_spec (n + m) n); [ lia | ].
    replace (n + m - n) with m in Hm by lia. destruct (f m (n + m)); discriminate Hm.
  - intros H. exists (fun _ _ => false). intros p Hp. exists O. intros i.
    rewrite search_path_spec in Hp. destruct (p i) eqn:E; [ exfalso | reflexivity ].
    destruct (fired_witness g i (Hp i E)) as [k [_ Hk]]. rewrite H in Hk. discriminate Hk.
Qed.

(** "Is the collection enumerable?" -- already on this family the question is WLPO. *)
Corollary enumerability_question_is_WLPO :
  (forall g, is_enumerable (is_path (search_tree g)) \/ ~ is_enumerable (is_path (search_tree g))) <-> WLPO.
Proof.
  split; intros H g.
  - destruct (H g) as [C | C].
    + left. apply enumerable_exactly_when_silent. exact C.
    + right. intros A. apply C. apply enumerable_exactly_when_silent. exact A.
  - destruct (H g) as [C | C].
    + left. apply enumerable_exactly_when_silent. exact C.
    + right. intros A. apply C. apply enumerable_exactly_when_silent. exact A.
Qed.

(* ===================================================================== *)
(** ** Part III: the dichotomy gives LPO                                  *)
(* ===================================================================== *)

(** a perfect part, as the proof of the dichotomy builds it: nodes of the tree, with a split above
    each of them *)
Definition has_perfect_subtree (T : PrunedTree) : Prop :=
  exists mem : list bool -> Prop,
    mem [] /\
    (forall sigma, mem sigma -> T sigma = true) /\
    (forall sigma, mem sigma -> mem (removelast sigma)) /\
    (forall sigma, mem sigma -> exists tau,
       mem (sigma ++ tau) /\ mem (sigma ++ tau ++ [false]) /\ mem (sigma ++ tau ++ [true])).

Definition dichotomy_of_trees : Prop :=
  forall T : PrunedTree, is_tree T -> is_enumerable (is_path T) \/ has_perfect_subtree T.

Lemma perfect_part_shows_the_firing : forall g, has_perfect_subtree (search_tree g) -> exists n, g n = true.
Proof.
  intros g [mem [H0 [HT [_ HS]]]]. destruct (HS [] H0) as [tau [_ [_ Ht]]]. simpl in Ht.
  apply HT in Ht. rewrite search_tree_spec in Ht.
  destruct (fired_witness g (length tau)) as [k [_ Hk]].
  - apply Ht.
    + rewrite length_app. simpl. lia.
    + rewrite app_nth2; [ | lia ]. rewrite Nat.sub_diag. reflexivity.
  - exists k. exact Hk.
Qed.

(** once the search has fired, the perfect part is there *)
Lemma the_firing_gives_a_perfect_part : forall g n, g n = true -> has_perfect_subtree (search_tree g).
Proof.
  intros g n Hn. exists (fun sigma => search_tree g sigma = true).
  split; [ reflexivity | split; [ intros sigma H; exact H | split ] ].
  - intros sigma H. exact (proj2 (search_tree_is_tree g) sigma H).
  - intros sigma H. exists (repeat false n).
    assert (K : forall b, search_tree g (sigma ++ repeat false n ++ [b]) = true).
    { intros b. rewrite search_tree_spec in *. intros i Hi Hb.
      rewrite !length_app, repeat_length in Hi. simpl in Hi.
      destruct (Nat.lt_ge_cases i (length sigma)) as [C | C].
      - rewrite app_nth1 in Hb by exact C. exact (H i C Hb).
      - rewrite app_nth2 in Hb by exact C.
        destruct (Nat.lt_ge_cases (i - length sigma) n) as [C2 | C2].
        + rewrite app_nth1 in Hb by (rewrite repeat_length; exact C2).
          rewrite nth_repeat in Hb. discriminate Hb.
        + apply (fired_from g n); [ lia | exact Hn ]. }
    split; [ | split; [ exact (K false) | exact (K true) ] ].
    pose proof (proj2 (search_tree_is_tree g) _ (K false)) as R.
    rewrite app_assoc, removelast_last in R. exact R.
Qed.

Theorem the_dichotomy_costs_LPO : dichotomy_of_trees -> LPO.
Proof.
  intros H g. destruct (H (search_tree g) (search_tree_is_tree g)) as [C | C].
  - right. apply enumerable_exactly_when_silent. exact C.
  - left. exact (perfect_part_shows_the_firing g C).
Qed.

(** On this family the dichotomy is LPO exactly. *)
Theorem the_dichotomy_on_search_trees_is_LPO :
  (forall g, is_enumerable (is_path (search_tree g)) \/ has_perfect_subtree (search_tree g)) <-> LPO.
Proof.
  split.
  - intros H g. destruct (H g) as [C | C].
    + right. apply enumerable_exactly_when_silent. exact C.
    + left. exact (perfect_part_shows_the_firing g C).
  - intros H g. destruct (H g) as [[n Hn] | C].
    + right. exact (the_firing_gives_a_perfect_part g n Hn).
    + left. apply enumerable_exactly_when_silent. exact C.
Qed.

(** The two sides exclude each other on every single tree of the family, without any price. *)
Theorem the_sides_exclude_each_other : forall g,
  ~ (is_enumerable (is_path (search_tree g)) /\ has_perfect_subtree (search_tree g)).
Proof.
  intros g [A B]. destruct (perfect_part_shows_the_firing g B) as [n Hn].
  rewrite (proj1 (enumerable_exactly_when_silent g) A n) in Hn. discriminate Hn.
Qed.
