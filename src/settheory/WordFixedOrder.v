(** * WordFixedOrder.v — One fixed order on words: an injective code into nat
    Elements: natural numbers 2^a * (2b+1); words (lists) over a coded alphabet
    Roles:    the code of a word — its place in ONE fixed order (L5); the head
              and the tail of a word as its proper parts
    Rules:    the pairing (a, b) -> 2^a * (2b+1) is injective and exceeds both
              components; hence the code of a word is injective, and the tail
              and every letter of a word come earlier than the word
    Status:   second brick of the line "Kruskal's theorem with L5 in place of
              choice" (author's decision 100-a, 2026-12-06).  Supplies the
              fixed order that [settheory/MinimalBadRule.v] asks for, on words.
    STATUS: 10 Qed, 0 Admitted, 0 axioms
    Author: Horsocrates | Date: December 2026

    All statements are closed under the global context.
    P4 reading: the order is given by a computable rule on finite objects;
    nothing is chosen.
*)

From Stdlib Require Import Arith Lia List.
Import ListNotations.

(* ================================================================== *)
(** ** The pairing 2^a * (2b+1)                                        *)
(* ================================================================== *)

Lemma pow2_pair_inj : forall a b c d : nat,
  2 ^ a * (2 * b + 1) = 2 ^ c * (2 * d + 1) -> a = c /\ b = d.
Proof.
  induction a as [|a IH]; intros b c d H.
  - destruct c as [|c].
    + change (2 ^ 0) with 1 in H. split; [reflexivity | lia].
    + exfalso. change (2 ^ 0) with 1 in H.
      rewrite Nat.pow_succ_r' in H. rewrite <- Nat.mul_assoc in H.
      remember (2 ^ c * (2 * d + 1)) as X. lia.
  - destruct c as [|c].
    + exfalso. change (2 ^ 0) with 1 in H.
      rewrite Nat.pow_succ_r' in H. rewrite <- Nat.mul_assoc in H.
      remember (2 ^ a * (2 * b + 1)) as X. lia.
    + rewrite !Nat.pow_succ_r' in H. rewrite <- !Nat.mul_assoc in H.
      assert (H' : 2 ^ a * (2 * b + 1) = 2 ^ c * (2 * d + 1)).
      { remember (2 ^ a * (2 * b + 1)) as X.
        remember (2 ^ c * (2 * d + 1)) as Y. lia. }
      destruct (IH b c d H') as [Ea Eb]. subst c d. split; reflexivity.
Qed.

Lemma pow2_pos : forall a : nat, 0 < 2 ^ a.
Proof. intro a. apply Nat.neq_0_lt_0. apply Nat.pow_nonzero. lia. Qed.

Lemma pow2_pair_gt_left : forall a b : nat, a < 2 ^ a * (2 * b + 1).
Proof.
  intros a b.
  assert (H : a < 2 ^ a) by (apply Nat.pow_gt_lin_r; lia).
  assert (H1 : 2 ^ a * 1 <= 2 ^ a * (2 * b + 1)) by (apply Nat.mul_le_mono_l; lia).
  lia.
Qed.

Lemma pow2_pair_gt_right : forall a b : nat, b < 2 ^ a * (2 * b + 1).
Proof.
  intros a b. pose proof (pow2_pos a) as H.
  assert (H1 : 1 * (2 * b + 1) <= 2 ^ a * (2 * b + 1)) by (apply Nat.mul_le_mono_r; lia).
  lia.
Qed.

(* ================================================================== *)
(** ** The code of a word                                              *)
(* ================================================================== *)

Section ListCode.
  Variable A : Type.
  Variable code : A -> nat.

  Fixpoint lcode (l : list A) : nat :=
    match l with
    | [] => 0
    | x :: xs => 2 ^ code x * (2 * lcode xs + 1)
    end.

  Lemma lcode_cons :
    forall x xs, lcode (x :: xs) = 2 ^ code x * (2 * lcode xs + 1).
  Proof. reflexivity. Qed.

  Lemma lcode_cons_pos : forall x xs, 0 < lcode (x :: xs).
  Proof.
    intros x xs. rewrite lcode_cons.
    pose proof (pow2_pair_gt_right (code x) (lcode xs)). lia.
  Qed.

  (** the tail of a word comes earlier than the word *)
  Lemma lcode_tail_lt : forall x xs, lcode xs < lcode (x :: xs).
  Proof. intros x xs. rewrite lcode_cons. apply pow2_pair_gt_right. Qed.

  (** every letter of a word comes earlier than the word *)
  Lemma lcode_elem_lt : forall l x, In x l -> code x < lcode l.
  Proof.
    induction l as [|y ys IH]; intros x Hin.
    - destruct Hin.
    - destruct Hin as [E | Hin].
      + subst y. rewrite lcode_cons. apply pow2_pair_gt_left.
      + pose proof (IH x Hin). pose proof (lcode_tail_lt y ys). lia.
  Qed.

  (** the code of a word is injective as far as the code of its letters is *)
  Lemma lcode_inj_on : forall l m,
    (forall x y, In x l -> code x = code y -> x = y) ->
    lcode l = lcode m -> l = m.
  Proof.
    induction l as [|x xs IH]; intros m Hinj H.
    - destruct m as [|y ys]; [reflexivity|].
      exfalso. pose proof (lcode_cons_pos y ys) as Hp.
      change (lcode []) with 0 in H. lia.
    - destruct m as [|y ys].
      + exfalso. pose proof (lcode_cons_pos x xs) as Hp.
        change (lcode []) with 0 in H. lia.
      + rewrite !lcode_cons in H. apply pow2_pair_inj in H. destruct H as [Hc Hl].
        assert (E : x = y) by (apply Hinj; [left; reflexivity | exact Hc]).
        subst y. f_equal. apply IH; [ | exact Hl].
        intros a b Ha. apply Hinj. right. exact Ha.
  Qed.

  Hypothesis code_inj : forall x y, code x = code y -> x = y.

  Lemma lcode_inj : forall l m, lcode l = lcode m -> l = m.
  Proof. intros l m. apply lcode_inj_on. intros x y _. apply code_inj. Qed.
End ListCode.
