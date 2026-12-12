(* L5_Preservation.v *)
(* E/R/R: Elements = DistSets, Roles = L5_preservation, Rules = monotonicity laws *)
(* Standalone — only Stdlib imports *)
(* STATUS: 29 Qed, 0 Admitted, 0 axioms *)
(* NOTE: L5-PRESERVATION (D(K)⊆D(K+1)) is a premise of the theorems of this file.
   Derived (settheory/KruskalTheorem.v, 2026-12-06): every history of finite
   TREES preserves along a sub-history — Kruskal's theorem (tree embedding);
   price: classic.  For the list records of this file no such statement
   holds: the history D K := [K] has no pair i < j with D(i)⊆D(j)
   (list_history_without_preserving_pair, end of the file).
   Preservation at every step is not derived.
   L5-ORDER (sequence + hierarchy) remains a postulate. *)

From Stdlib Require Import List.
From Stdlib Require Import Nat.
From Stdlib Require Import Arith.
From Stdlib Require Import Lia.
Import ListNotations.

(** * Core Definitions *)

Definition DistSet := list nat.

Definition dist_count (D : DistSet) : nat := length D.

Definition has_dist (D : DistSet) (d : nat) : bool :=
  existsb (Nat.eqb d) D.

Definition dist_subset (D1 D2 : DistSet) : Prop :=
  forall d, has_dist D1 d = true -> has_dist D2 d = true.

(** L5 preservation: at each step, distinctions are preserved *)
Definition L5_preservation (D : nat -> DistSet) : Prop :=
  forall K, dist_subset (D K) (D (S K)).

(** * Consequence 1: Distinction Permanence *)

Lemma distinction_permanent : forall D K d,
  L5_preservation D ->
  has_dist (D K) d = true ->
  forall K', (K <= K')%nat ->
  has_dist (D K') d = true.
Proof.
  intros D K d HL5 Hd K' Hle.
  induction Hle.
  - exact Hd.
  - apply HL5. exact IHHle.
Qed.

(** * Concrete Example: D0 <= D1 <= D2 <= D3 <= D4 *)

Definition D0 : DistSet := [].
Definition D1 : DistSet := [1].
Definition D2 : DistSet := [1; 3].
Definition D3 : DistSet := [1; 3; 5].
Definition D4 : DistSet := [1; 3; 5; 7].

Lemma L5_concrete_01 : dist_subset D0 D1.
Proof.
  unfold dist_subset, has_dist, D0, D1. intros d H. simpl in H. discriminate.
Qed.

Lemma L5_concrete_12 : dist_subset D1 D2.
Proof.
  unfold dist_subset, has_dist, D1, D2. intros d H.
  simpl in H. destruct (Nat.eqb d 1) eqn:E1.
  - simpl. rewrite E1. reflexivity.
  - simpl in H. discriminate.
Qed.

Lemma L5_concrete_23 : dist_subset D2 D3.
Proof.
  unfold dist_subset, has_dist, D2, D3. intros d H.
  simpl in H. destruct (Nat.eqb d 1) eqn:E1.
  - simpl. rewrite E1. reflexivity.
  - simpl in H. destruct (Nat.eqb d 3) eqn:E3.
    + simpl. rewrite E1. simpl. rewrite E3. reflexivity.
    + simpl in H. discriminate.
Qed.

Lemma L5_concrete_34 : dist_subset D3 D4.
Proof.
  unfold dist_subset, has_dist, D3, D4. intros d H.
  simpl in H. destruct (Nat.eqb d 1) eqn:E1.
  - simpl. rewrite E1. reflexivity.
  - simpl in H. destruct (Nat.eqb d 3) eqn:E3.
    + simpl. rewrite E1. simpl. rewrite E3. reflexivity.
    + simpl in H. destruct (Nat.eqb d 5) eqn:E5.
      * simpl. rewrite E1. simpl. rewrite E3. simpl. rewrite E5. reflexivity.
      * simpl in H. discriminate.
Qed.

(** * Consequence 2: Count Non-Decrease *)

Lemma count_nondecr_01 : (dist_count D0 <= dist_count D1)%nat.
Proof. simpl. lia. Qed.

Lemma count_nondecr_12 : (dist_count D1 <= dist_count D2)%nat.
Proof. simpl. lia. Qed.

Lemma count_nondecr_23 : (dist_count D2 <= dist_count D3)%nat.
Proof. simpl. lia. Qed.

Lemma count_nondecr_34 : (dist_count D3 <= dist_count D4)%nat.
Proof. simpl. lia. Qed.

(** * Consequence 3: Second Law — a worked example (the general law is at
    the end of the file) *)

From Stdlib Require Import QArith.
Open Scope Q_scope.

Definition entropy (D : DistSet) : Q :=
  inject_Z (Z.of_nat (dist_count D)).

Lemma entropy_nondecr_01 : entropy D0 <= entropy D1.
Proof. unfold entropy, dist_count, D0, D1. simpl. discriminate. Qed.

Lemma entropy_nondecr_12 : entropy D1 <= entropy D2.
Proof. unfold entropy, dist_count, D1, D2. simpl. discriminate. Qed.

Lemma entropy_nondecr_23 : entropy D2 <= entropy D3.
Proof. unfold entropy, dist_count, D2, D3. simpl. discriminate. Qed.

Lemma entropy_nondecr_34 : entropy D3 <= entropy D4.
Proof. unfold entropy, dist_count, D3, D4. simpl. discriminate. Qed.

Lemma entropy_chain_example :
  entropy D0 <= entropy D1 /\
  entropy D1 <= entropy D2 /\
  entropy D2 <= entropy D3 /\
  entropy D3 <= entropy D4.
Proof.
  split. { exact entropy_nondecr_01. }
  split. { exact entropy_nondecr_12. }
  split. { exact entropy_nondecr_23. }
  exact entropy_nondecr_34.
Qed.

Close Scope Q_scope.

(** * Consequence 4: Reliability *)

Lemma L5_implies_reliable : forall D K,
  L5_preservation D ->
  dist_subset (D K) (D (S K)).
Proof.
  intros D K HL5. unfold L5_preservation in HL5. apply HL5.
Qed.

Lemma L5_implies_reliable_forever : forall D K d,
  L5_preservation D ->
  has_dist (D K) d = true ->
  forall K', (K <= K')%nat ->
  has_dist (D K') d = true.
Proof.
  exact distinction_permanent.
Qed.

(** * Consequence 5: Information Conservation *)

Lemma info_conservation :
  (dist_count D0 <= dist_count D1)%nat /\
  (dist_count D1 <= dist_count D3)%nat /\
  (dist_count D0 <= dist_count D4)%nat.
Proof.
  unfold dist_count, D0, D1, D3, D4. simpl. lia.
Qed.

Lemma L5_all_conserved : forall D K d,
  L5_preservation D ->
  has_dist (D K) d = true ->
  forall K', (K <= K')%nat ->
  has_dist (D K') d = true.
Proof.
  intros D K d HL5 Hd K' Hle.
  apply (distinction_permanent D K d HL5 Hd K' Hle).
Qed.

(** * Subset is Reflexive and Transitive *)

Lemma dist_subset_refl : forall D, dist_subset D D.
Proof. unfold dist_subset. auto. Qed.

Lemma dist_subset_trans : forall D1 D2 D3,
  dist_subset D1 D2 -> dist_subset D2 D3 -> dist_subset D1 D3.
Proof.
  unfold dist_subset. intros D1' D2' D3' H12 H23 d Hd.
  apply H23. apply H12. exact Hd.
Qed.

(** * L5 implies multi-step subset *)

Lemma L5_multi_step : forall D K1 K2,
  L5_preservation D ->
  (K1 <= K2)%nat ->
  dist_subset (D K1) (D K2).
Proof.
  intros D K1 K2 HL5 Hle.
  unfold dist_subset. intros d Hd.
  apply (distinction_permanent D K1 d HL5 Hd K2 Hle).
Qed.

(** * Empty set is subset of everything *)

Lemma empty_subset : forall D, dist_subset [] D.
Proof. unfold dist_subset, has_dist. intros D d H. simpl in H. discriminate. Qed.

(** * Count monotone under subset for concrete sets *)

Lemma count_chain :
  (dist_count D0 <= dist_count D1)%nat /\
  (dist_count D1 <= dist_count D2)%nat /\
  (dist_count D2 <= dist_count D3)%nat /\
  (dist_count D3 <= dist_count D4)%nat.
Proof.
  unfold dist_count, D0, D1, D2, D3, D4. simpl. lia.
Qed.

(** * The general law: under preservation the count does not decrease *)

Lemma has_dist_In : forall (D : DistSet) (d : nat), has_dist D d = true <-> In d D.
Proof.
  intros D d. unfold has_dist. rewrite existsb_exists. split.
  - intros [x [Hin Heq]]. apply Nat.eqb_eq in Heq. subst x. exact Hin.
  - intro H. exists d. split; [ exact H | apply Nat.eqb_refl ].
Qed.

Lemma dist_subset_incl : forall E1 E2 : DistSet, dist_subset E1 E2 -> incl E1 E2.
Proof.
  intros E1 E2 H d Hd. apply has_dist_In. apply H. apply has_dist_In. exact Hd.
Qed.

(** The count is the length of the record, so the earlier record is taken
    without repeats (NoDup). *)
Theorem count_nondecreasing_from_L5 : forall (D : nat -> DistSet) (K K' : nat),
  L5_preservation D -> NoDup (D K) -> (K <= K')%nat ->
  (dist_count (D K) <= dist_count (D K'))%nat.
Proof.
  intros D K K' HL5 Hnd Hle. unfold dist_count.
  apply NoDup_incl_length; [ exact Hnd | ].
  apply dist_subset_incl. exact (L5_multi_step D K K' HL5 Hle).
Qed.

Theorem second_law_from_L5 : forall (D : nat -> DistSet) (K K' : nat),
  L5_preservation D -> NoDup (D K) -> (K <= K')%nat ->
  (entropy (D K) <= entropy (D K'))%Q.
Proof.
  intros D K K' HL5 Hnd Hle. unfold entropy.
  rewrite <- Zle_Qle.
  pose proof (count_nondecreasing_from_L5 D K K' HL5 Hnd Hle) as Hc. lia.
Qed.

(** The premise "without repeats" is needed: a record with a repeat is
    preserved while its count drops. *)
Definition D_repeat (K : nat) : DistSet :=
  match K with O => [1; 1]%nat | S _ => [1]%nat end.

Theorem count_can_drop_with_repeats :
  L5_preservation D_repeat /\ (dist_count (D_repeat 1) < dist_count (D_repeat 0))%nat.
Proof.
  split.
  - intros K d. destruct K as [| K']; simpl.
    + unfold has_dist. simpl. intro H. destruct (Nat.eqb d 1); [ reflexivity | discriminate ].
    + intro H. exact H.
  - simpl. lia.
Qed.

(** For list records preservation along a sub-history is not a theorem:
    a history of ever-new records has no preserving pair. *)
Definition D_fresh (K : nat) : DistSet := [K].

Theorem list_history_without_preserving_pair :
  forall i j : nat, (i < j)%nat -> ~ dist_subset (D_fresh i) (D_fresh j).
Proof.
  intros i j Hlt H. specialize (H i).
  assert (Hi : has_dist (D_fresh i) i = true).
  { unfold has_dist, D_fresh. simpl. rewrite Nat.eqb_refl. reflexivity. }
  specialize (H Hi). unfold has_dist, D_fresh in H. simpl in H.
  rewrite Bool.orb_false_r in H. apply Nat.eqb_eq in H. lia.
Qed.
