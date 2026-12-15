(** * CodeTreeLimit.v — every code tree: Kraft's equality and the entropy as the bound of its length

    WHAT IS PROVED
      VerifiedHuffman.v computes one tree of four symbols.  Here for every tree:
        kraft_equality_every_tree     the sum of 2^(-depth) over the leaves is exactly 1
        tree_is_not_shorter_than_entropy   whatever the counts of the symbols at the leaves,
                                      N^N <= 2^(sum of count * depth) * prod count^count,
                                      that is, N * H is at most the length of the record
        tree_reaches_entropy          when every count is N / 2^depth the two sides are equal
      The existence of a tree within one bit of the entropy is not stated here.

    E/R/R
      Rules    "to the left — 0, to the right — 1"; the code of a symbol is the way to its leaf
      Roles    "code", "length of the record"
      Elements the tree, the depths of its leaves, the counts of the symbols

    STATUS: 8 Qed, 0 Admitted, 0 axioms
    Author: Horsocrates (audit of the tome, Part XVII) | Date: December 2026 *)

From Stdlib Require Import PeanoNat ZArith QArith Lqa Lia List.
From ToS Require Import stdlib.compression.VerifiedHuffman.
From ToS Require Import stdlib.compression.CompressionLimit.
From ToS Require Import stdlib.FiniteSums.
Import ListNotations.
Open Scope Q_scope.

Lemma fold_is_lsum : forall (f : nat -> Q) l a, fold_left (fun acc d => acc + f d) l a == a + lsum f l.
Proof. intros f l. induction l as [| x l IH]; intro a; simpl; [ ring | rewrite IH; ring ]. Qed.

Lemma kraft_from_depth : forall t d, lsum two_pow_neg (leaf_depths t d) == two_pow_neg d.
Proof.
  induction t as [s | l IHl r IHr]; intro d; cbn [leaf_depths].
  - cbn [lsum]. ring.
  - rewrite lsum_app, IHl, IHr. cbn [two_pow_neg]. field.
Qed.

(** KRAFT'S EQUALITY for every tree. *)
Theorem kraft_equality_every_tree : forall t, kraft_sum t == 1.
Proof. intro t. unfold kraft_sum. rewrite fold_is_lsum, kraft_from_depth. cbn [two_pow_neg]. ring. Qed.

(** The same in whole numbers: M is any common depth. *)
Fixpoint height (t : CodeTree) : nat :=
  match t with CTLeaf _ => 0%nat | CTNode l r => S (Nat.max (height l) (height r)) end.

Lemma depth_bound : forall t d e, In e (leaf_depths t d) -> (e <= d + height t)%nat.
Proof.
  induction t as [s | l IHl r IHr]; intros d e H; cbn [leaf_depths height] in *.
  - destruct H as [<- | []]. lia.
  - apply in_app_iff in H. destruct H as [H | H]; [ specialize (IHl _ _ H) | specialize (IHr _ _ H) ]; lia.
Qed.

Lemma kraft_whole : forall t d M, (d + height t <= M)%nat ->
  list_sum (map (fun e => 2 ^ (M - e)) (leaf_depths t d))%nat = (2 ^ (M - d))%nat.
Proof.
  induction t as [s | l IHl r IHr]; intros d M H; cbn [leaf_depths height] in *.
  - cbn. lia.
  - rewrite map_app, list_sum_app, IHl, IHr by lia.
    replace (M - d)%nat with (S (M - S d)) by lia. cbn [Nat.pow]. lia.
Qed.

(** The counts of the symbols, one for each leaf in the order of the leaves. *)
Definition leaves (t : CodeTree) (cs : list nat) : list (nat * nat) := combine cs (leaf_depths t 0).

Definition record_length (t : CodeTree) (cs : list nat) : nat :=
  list_sum (map (fun cl => (fst cl * snd cl)%nat) (leaves t cs)).

Lemma leaves_counts : forall t cs, length cs = length (leaf_depths t 0) -> map fst (leaves t cs) = cs.
Proof. intros t cs H. unfold leaves. revert H. generalize (leaf_depths t 0). induction cs as [| c cs IH]; intros [| d l] H; try discriminate; [ reflexivity | ]. cbn. f_equal. apply IH. cbn in H. lia. Qed.

(** THE ENTROPY IS THE BOUND for every tree and every counts: N^N <= 2^(length) * prod c^c. *)
Theorem tree_is_not_shorter_than_entropy : forall t cs, length cs = length (leaf_depths t 0) ->
  (list_sum cs ^ list_sum cs <= 2 ^ record_length t cs * prod_list (map (fun c => c ^ c) cs))%nat.
Proof.
  intros t cs H. pose proof (kraft_code_limit (height t) (leaves t cs)) as K. cbv zeta in K.
  rewrite (leaves_counts t cs H) in K.
  assert (E : map (fun cl => (fst cl ^ fst cl)%nat) (leaves t cs) = map (fun c => (c ^ c)%nat) cs).
  { rewrite <- (leaves_counts t cs H) at 2. rewrite map_map. reflexivity. }
  rewrite E in K. apply K.
  - intros c l Hcl. apply in_combine_r in Hcl. pose proof (depth_bound t 0 l Hcl). lia.
  - assert (S2 : map snd (leaves t cs) = leaf_depths t 0).
    { unfold leaves. clear K E. revert H. generalize (leaf_depths t 0). induction cs as [| c cs IH]; intros [| d l] H; try discriminate; [ reflexivity | ].
      cbn. f_equal. apply IH. cbn in H. lia. }
    rewrite <- (map_map snd (fun e => 2 ^ (height t - e))%nat), S2, kraft_whole by lia.
    rewrite Nat.sub_0_r. apply le_n.
Qed.

(** AND IT IS REACHED when every count is the share 1/2^depth of the whole. *)
Theorem tree_reaches_entropy : forall t cs, length cs = length (leaf_depths t 0) ->
  (forall c l, In (c, l) (leaves t cs) -> (c * 2 ^ l)%nat = list_sum cs) ->
  (list_sum cs ^ list_sum cs = 2 ^ record_length t cs * prod_list (map (fun c => c ^ c) cs))%nat.
Proof.
  intros t cs H Hd. pose proof (limit_attained_dyadic (list_sum cs) (leaves t cs)) as K.
  rewrite (leaves_counts t cs H) in K. specialize (K eq_refl Hd). rewrite K at 1.
  unfold record_length. f_equal. rewrite <- (leaves_counts t cs H) at 2. rewrite map_map. reflexivity.
Qed.
