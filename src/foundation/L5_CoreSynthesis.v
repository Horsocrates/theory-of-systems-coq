(* L5_CoreSynthesis.v — seventeen computations on one written-in chain of five records *)
(* E/R/R: Elements = records (lists of numbers); Roles = the chain Ds 0..4; Rules = subset, count *)
(* Standalone — only Stdlib imports; the definitions repeat those of L5_Preservation.v *)
(* STATUS: 19 Qed, 0 Admitted, 0 axioms; what the formulas hold: the closing note at the end *)

From Stdlib Require Import List.
From Stdlib Require Import Nat.
From Stdlib Require Import Arith.
From Stdlib Require Import Lia.
Import ListNotations.

(** * All definitions inline for standalone synthesis *)

Definition DS := list nat.

Definition has_d (D : DS) (d : nat) : bool :=
  existsb (Nat.eqb d) D.

Definition ds_subset (D1 D2 : DS) : Prop :=
  forall d, has_d D1 d = true -> has_d D2 d = true.

Definition L5_pres' (D : nat -> DS) : Prop :=
  forall K, ds_subset (D K) (D (S K)).

(** * Concrete chain: Ds 0 through Ds 4 (written in; from the step 4 on it stands still) *)

Definition Ds (n : nat) : DS :=
  match n with
  | O => []
  | S O => [1]
  | S (S O) => [1; 3]
  | S (S (S O)) => [1; 3; 5]
  | _ => [1; 3; 5; 7]
  end.

(** * Permanence of a member under the premise L5_pres' *)

Lemma perm' : forall D K d,
  L5_pres' D ->
  has_d (D K) d = true ->
  forall K', (K <= K')%nat -> has_d (D K') d = true.
Proof.
  intros D K d HL5 Hd K' Hle.
  induction Hle.
  - exact Hd.
  - apply HL5. exact IHHle.
Qed.

(** * Concrete subset proofs *)

Lemma sub_01 : ds_subset (Ds 0) (Ds 1).
Proof. unfold ds_subset, has_d, Ds. intros d H. simpl in H. discriminate. Qed.

Lemma sub_12 : ds_subset (Ds 1) (Ds 2).
Proof.
  unfold ds_subset, has_d, Ds. intros d H.
  simpl in H. destruct (Nat.eqb d 1) eqn:E1.
  - simpl. rewrite E1. reflexivity.
  - simpl in H. discriminate.
Qed.

Lemma sub_23 : ds_subset (Ds 2) (Ds 3).
Proof.
  unfold ds_subset, has_d, Ds. intros d H.
  simpl in H. destruct (Nat.eqb d 1) eqn:E1.
  - simpl. rewrite E1. reflexivity.
  - simpl in H. destruct (Nat.eqb d 3) eqn:E3.
    + simpl. rewrite E1. simpl. rewrite E3. reflexivity.
    + simpl in H. discriminate.
Qed.

Lemma sub_34 : ds_subset (Ds 3) (Ds 4).
Proof.
  unfold ds_subset, has_d, Ds. intros d H.
  simpl in H. destruct (Nat.eqb d 1) eqn:E1.
  - simpl. rewrite E1. reflexivity.
  - simpl in H. destruct (Nat.eqb d 3) eqn:E3.
    + simpl. rewrite E1. simpl. rewrite E3. reflexivity.
    + simpl in H. destruct (Nat.eqb d 5) eqn:E5.
      * simpl. rewrite E1. simpl. rewrite E3. simpl. rewrite E5. reflexivity.
      * simpl in H. discriminate.
Qed.

(** * has_d concrete checks *)

Lemma has_d_1_in_1 : has_d (Ds 1) 1 = true.
Proof. simpl. reflexivity. Qed.

Lemma has_d_1_in_2 : has_d (Ds 2) 1 = true.
Proof. simpl. reflexivity. Qed.

Lemma has_d_3_in_2 : has_d (Ds 2) 3 = true.
Proof. simpl. reflexivity. Qed.

Lemma has_d_5_in_3 : has_d (Ds 3) 5 = true.
Proof. simpl. reflexivity. Qed.

Lemma has_d_7_in_4 : has_d (Ds 4) 7 = true.
Proof. simpl. reflexivity. Qed.

(** * Length chain *)

Lemma len_01 : (length (Ds 0) <= length (Ds 1))%nat.
Proof. simpl. lia. Qed.

Lemma len_12 : (length (Ds 1) <= length (Ds 2))%nat.
Proof. simpl. lia. Qed.

Lemma len_23 : (length (Ds 2) <= length (Ds 3))%nat.
Proof. simpl. lia. Qed.

Lemma len_34 : (length (Ds 3) <= length (Ds 4))%nat.
Proof. simpl. lia. Qed.

(** * The synthesis: computations on the chain *)

(* Wolpert-Rovelli commentary (the reading):
   distinction-making is irreversible: once an observer draws a distinction, it stays.
   In the formulas this is the premise L5_pres' (D K is a subset of D (S K)) and its
   consequence perm'; a history that drops a member does not satisfy the premise.
   The reading takes this as the formal content of the arrow of time, and the second
   law as its consequence.  The count can drop under the premise when a record has
   repeats (count_can_drop_with_repeats, L5_Preservation.v). *)

Theorem L5_grand_synthesis :
  (* Subset chain *)
  ds_subset (Ds 0) (Ds 1) /\
  ds_subset (Ds 1) (Ds 2) /\
  ds_subset (Ds 2) (Ds 3) /\
  ds_subset (Ds 3) (Ds 4) /\
  (* Count chain *)
  (length (Ds 0) <= length (Ds 1))%nat /\
  (length (Ds 1) <= length (Ds 2))%nat /\
  (length (Ds 2) <= length (Ds 3))%nat /\
  (length (Ds 3) <= length (Ds 4))%nat /\
  (* Membership witnesses *)
  has_d (Ds 1) 1 = true /\
  has_d (Ds 2) 3 = true /\
  has_d (Ds 3) 5 = true /\
  has_d (Ds 4) 7 = true /\
  (* Concrete counts *)
  length (Ds 0) = 0%nat /\
  length (Ds 1) = 1%nat /\
  length (Ds 2) = 2%nat /\
  length (Ds 3) = 3%nat /\
  length (Ds 4) = 4%nat.
Proof.
  refine (conj sub_01 (conj sub_12 (conj sub_23 (conj sub_34
    (conj len_01 (conj len_12 (conj len_23 (conj len_34
    (conj has_d_1_in_1 (conj has_d_3_in_2 (conj has_d_5_in_3
    (conj has_d_7_in_4 (conj _ (conj _ (conj _ (conj _ _)))))))))))))))); simpl; reflexivity.
Qed.

(** * What the formulas hold about the chain *)

(** (December 2026.)  The chain satisfies the premise L5_pres' at every
    step.  The synthesis lists the first four steps; from the step 4 on the
    chain stands still. *)
Theorem Ds_is_L5_preserving : L5_pres' Ds.
Proof.
  intro K. destruct K as [| [| [| [| K]]]].
  - exact sub_01.
  - exact sub_12.
  - exact sub_23.
  - exact sub_34.
  - intros d H. exact H.
Qed.

(** perm' applied to the chain (a link): a member of Ds K is a member of
    every later Ds K'. *)
Theorem every_member_of_the_chain_stays : forall K d,
  has_d (Ds K) d = true ->
  forall K', (K <= K')%nat -> has_d (Ds K') d = true.
Proof.
  intros K d H K' Hle. exact (perm' Ds K d Ds_is_L5_preserving H K' Hle).
Qed.

(** From the step 4 on the chain is one and the same record. *)
Theorem the_chain_stands_still_from_step_four : forall K,
  (4 <= K)%nat -> Ds K = Ds 4.
Proof.
  intros K H.
  destruct K as [| [| [| [| K]]]]; [ lia | lia | lia | lia | reflexivity ].
Qed.

(** L5_pres' is a premise about a given history: a history that drops a
    member does not satisfy it. *)
Theorem a_history_that_drops_a_member_is_not_L5_preserving :
  ~ L5_pres' (fun K => match K with O => [1] | S _ => [] end).
Proof.
  intro H. specialize (H 0 1). simpl in H.
  assert (E : has_d [1] 1 = true) by reflexivity.
  specialize (H E). discriminate H.
Qed.

(** * Closing note: what the formulas of this file hold *)

(** (Audit of foundation, second reading, step 40, December 2026.)
    1. DS, has_d, ds_subset, L5_pres' repeat DistSet, has_dist,
       dist_subset, L5_preservation of L5_Preservation.v under other
       names; the chain Ds is its D0 ... D4 as one function.
    2. L5_grand_synthesis: seventeen computations on that chain -- four
       subset steps, four comparisons of lengths, four membership checks,
       five lengths.  perm' is not among its conjuncts.
    3. The chain satisfies the premise at every step
       (Ds_is_L5_preserving), so perm' applies to it
       (every_member_of_the_chain_stays, a link).  From the step 4 on
       the chain stands still (the_chain_stands_still_from_step_four).
    4. L5_pres' is a premise about a given history: a history that drops
       a member does not satisfy it
       (a_history_that_drops_a_member_is_not_L5_preserving).
       That a distinction once drawn stays is this premise; it is not
       derived here.  What is derived: L5_as_Theorem.v and
       settheory/KruskalTheorem.v -- for trees, along a sub-history;
       price: classic.
    5. The count: the lengths 0 ... 4 are computed for the chain.  For a
       general history the count does not decrease under the premise when
       the earlier record has no repeats, and can drop with repeats
       (count_nondecreasing_from_L5, count_can_drop_with_repeats in
       L5_Preservation.v).
    6. Arrow of time and second law: the reading of the commentary.
    PRICE: all 19 statements are closed under the global context. *)
