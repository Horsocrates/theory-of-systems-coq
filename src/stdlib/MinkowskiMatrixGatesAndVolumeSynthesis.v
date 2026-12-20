(** * MinkowskiMatrixGatesAndVolumeSynthesis.v — exact 2x2 matrix orders, Minkowski's
      mod-3 torsion-free theorem for GL(n, Z), decidability of BOTH matrix gates at every
      dimension n x n, and a closing conjunction of the results of Part XX.

    Elements: 2x2 integer matrices M2Z; n x n integer matrices ZMatrix = (n, A); mod-3
              base-3 matrix codes below 3^(n^2); finite partial quotients, rated reals,
              pruned trees, and c00(Q) vectors.
    Roles:    exact minimal order in {1, 2, 3, 4, 6} and universal exponent 12 in GL(2, Z);
              3-adic congruence kernel I + 3^r C; eigenvalue gate and return gate at size n;
              the five synthesizing pillars of Part XX.
    Rules:    3-adic lifting of (I + 3^r C)^t = I (for 3 \nmid t and for t = 3) forces C = 0,
              proving Minkowski's theorem (finite-order n x n integer matrix congruent to I
              mod 3 equals I); pigeonhole over 3^(n^2) + 1 powers bounds every returning
              n x n integer matrix by 3^(n^2), making Gate 2 (returns_nxn) ElementDrawn at
              every size n alongside Gate 1 (RationalSpectrumDecidable).
    P4:       no infinite orbit is run to completion: matrix return at size n is decided by a
              finite certificate <= 3^(n^2), and each boundary gathered in the closing theorem
              is given by a finite certificate or by an omniscience principle.

    KNOWN:    Minkowski (1887) torsion-free congruence subgroup ker(GL(n, Z) -> GL(n, Z/3Z));
              crystallographic orders {1,2,3,4,6} and exponent 12 of GL(2, Z) torsion.
    NEW in this library:
      (1) exact minimal-order classifier exact_order_2x2 and exponent-12 equivalence
          returns A <-> M_pow A 12 = M_id for 2x2 integer matrices;
      (2) 0-axiom formalization of Minkowski's mod-3 torsion-free theorem for GL(n, Z) at
          arbitrary dimension n via prime-free 3-adic lifting;
      (3) ElementDrawn decidability of Gate 2 (returns_nxn) and of BOTH matrix gates at every
          dimension n x n, lifting TwoGatesOfTheMatrix.v from 2x2 to all n;
      (4) volume_matematika_final_synthesis_0ax: a conjunction of theorems of the four
          modules of this pass and of earlier files (five groups of Part XX); it does not
          cover the other parts of the volume.

    STATUS: 53 Qed, 0 Admitted, 0 axioms
    Author: Horsocrates | Date: December 2026
*)

From Stdlib Require Import ZArith Lia Znumtheory QArith Qabs List Arith Bool.
From ToS Require Import CauchyReal.
From ToS Require Import ProcessTypes.
From ToS Require Import cs.BoundaryDecidability.
From ToS Require Import stdlib.CrystallographicOrders.
From ToS Require Import stdlib.TwoGatesOfTheMatrix.
From ToS Require Import foundation.DeterminantModB.
From ToS Require Import foundation.RationalSpectrumDecidable.
From ToS Require Import foundation.RoleLimitLadder.
From ToS Require Import foundation.QuantifierDepthLadder.
From ToS Require Import foundation.Ordinal.
From ToS Require Import foundation.QuestionsAboutANumber.
From ToS Require Import foundation.DichotomyOfCollections.
From ToS Require Import settheory.CantorBendixsonFull.
From ToS Require Import analysis.ElementByEquality.
From ToS Require Import numbertheory.PellEveryNonSquare.
From ToS Require Import nonstandard.OneSeedFourFaces.
From ToS Require nonstandard.StandardPart.
From ToS Require Import analysis.ConstructiveBaireHahnBanachAndTychonoff.
From ToS Require Import foundation.QuestionPriceHierarchyAndCantorBendixson.
From ToS Require Import numbertheory.ContinuedFractionTerminationAndLagrange.
Import ListNotations.

Open Scope Z_scope.

(* ========================================================================= *)
(** ** Part I: Exact Minimal Order & Universal Exponent 12 in GL(2, Z)       *)
(* ========================================================================= *)

Lemma M_pow_id_2x2 : forall k : nat, M_pow M_id k = M_id.
Proof.
  induction k as [| k IH]; simpl; [ reflexivity | ].
  rewrite IH. apply M_mul_id_l.
Qed.

Lemma M_pow_mult_id_2x2 : forall (A : M2Z) (d q : nat),
  M_pow A d = M_id -> M_pow A (q * d) = M_id.
Proof.
  intros A d q Hd.
  induction q as [| q IH]; simpl; [ reflexivity | ].
  rewrite M_pow_add, Hd, IH.
  apply M_mul_id_l.
Qed.

(** ★ Universal Exponent 12 for 2x2 Returning Integer Matrices (0 axioms):
      an integer 2x2 matrix has finite multiplicative order if and only if A^12 = I! *)
Theorem gl2z_returns_iff_pow12_0ax : forall A : M2Z,
  returns A <-> M_pow A 12 = M_id.
Proof.
  intro A. split.
  - intro Hret.
    apply the_return_gate in Hret.
    destruct Hret as [[Hd [Ht | [-> | ->]]] | [Hd Ht]].
    + assert (Hcases : M_tr A = -1 \/ M_tr A = 0 \/ M_tr A = 1) by lia.
      destruct Hcases as [Hm1 | [Hz | Hp1]].
      * change 12%nat with (4 * 3)%nat.
        apply M_pow_mult_id_2x2, (trace_minus_one_returns A Hd Hm1).
      * change 12%nat with (3 * 4)%nat.
        apply M_pow_mult_id_2x2, (trace_zero_returns A Hd Hz).
      * change 12%nat with (2 * 6)%nat.
        apply M_pow_mult_id_2x2, (trace_one_returns A Hd Hp1).
    + apply M_pow_id_2x2.
    + change 12%nat with (6 * 2)%nat.
      apply M_pow_mult_id_2x2. reflexivity.
    + change 12%nat with (6 * 2)%nat.
      apply M_pow_mult_id_2x2.
      change (M_pow A 2) with (M_mul A (M_mul A M_id)).
      rewrite M_mul_id_r, cayley_hamilton, Hd, Ht.
      apply matrix_eq; unfold M_id; cbn [m11 m12 m21 m22]; ring_simplify; reflexivity.
  - intro H12. exists 12%nat. split; [ lia | exact H12 ].
Qed.

Definition exact_order_2x2 (A : M2Z) : option nat :=
  if same_matrix A M_id then Some 1%nat
  else if same_matrix (M_pow A 2) M_id then Some 2%nat
  else if same_matrix (M_pow A 3) M_id then Some 3%nat
  else if same_matrix (M_pow A 4) M_id then Some 4%nat
  else if same_matrix (M_pow A 6) M_id then Some 6%nat
  else None.

Lemma same_matrix_false_iff : forall A B : M2Z,
  same_matrix A B = false <-> A <> B.
Proof.
  intros A B.
  destruct (same_matrix A B) eqn:E.
  - apply same_matrix_spec in E. split; [ intro H; discriminate H | intro Hne; contradiction ].
  - split; [ intros _ Heq; apply same_matrix_spec in Heq; congruence | intro; reflexivity ].
Qed.

(** ★ Soundness and minimality of the computable 2x2 order classifier (0 axioms). *)
Theorem exact_order_2x2_spec_0ax : forall A : M2Z,
  (exact_order_2x2 A = None <-> ~ returns A) /\
  (forall d : nat,
    exact_order_2x2 A = Some d ->
    (d = 1%nat \/ d = 2%nat \/ d = 3%nat \/ d = 4%nat \/ d = 6%nat) /\
    M_pow A d = M_id /\
    forall k : nat, (1 <= k)%nat -> (k < d)%nat -> M_pow A k <> M_id).
Proof.
  intro A. unfold exact_order_2x2.
  split.
  - destruct (same_matrix A M_id) eqn:E1;
      [ split; [ intro H; discriminate H | intro Hnr; exfalso; apply Hnr;
          apply same_matrix_spec in E1; exists 1%nat; split; [ lia | simpl; rewrite M_mul_id_r; exact E1 ] ] | ].
    destruct (same_matrix (M_pow A 2) M_id) eqn:E2;
      [ split; [ intro H; discriminate H | intro Hnr; exfalso; apply Hnr;
          apply same_matrix_spec in E2; exists 2%nat; split; [ lia | exact E2 ] ] | ].
    destruct (same_matrix (M_pow A 3) M_id) eqn:E3;
      [ split; [ intro H; discriminate H | intro Hnr; exfalso; apply Hnr;
          apply same_matrix_spec in E3; exists 3%nat; split; [ lia | exact E3 ] ] | ].
    destruct (same_matrix (M_pow A 4) M_id) eqn:E4;
      [ split; [ intro H; discriminate H | intro Hnr; exfalso; apply Hnr;
          apply same_matrix_spec in E4; exists 4%nat; split; [ lia | exact E4 ] ] | ].
    destruct (same_matrix (M_pow A 6) M_id) eqn:E6;
      [ split; [ intro H; discriminate H | intro Hnr; exfalso; apply Hnr;
          apply same_matrix_spec in E6; exists 6%nat; split; [ lia | exact E6 ] ] | ].
    split; [ intros _ Hret | intro; reflexivity ].
    apply same_matrix_false_iff in E1.
    apply same_matrix_false_iff in E2.
    apply same_matrix_false_iff in E3.
    apply same_matrix_false_iff in E4.
    apply same_matrix_false_iff in E6.
    apply the_return_gate in Hret.
    destruct Hret as [[Hd [Ht | [Hid | Hr2]]] | [Hd Ht]].
    + assert (Hcases : M_tr A = -1 \/ M_tr A = 0 \/ M_tr A = 1) by lia.
      destruct Hcases as [Hm1 | [Hz | Hp1]].
      * exact (E3 (trace_minus_one_returns A Hd Hm1)).
      * exact (E4 (trace_zero_returns A Hd Hz)).
      * exact (E6 (trace_one_returns A Hd Hp1)).
    + exact (E1 Hid).
    + apply E2. rewrite Hr2. reflexivity.
    + apply E2.
      change (M_pow A 2) with (M_mul A (M_mul A M_id)).
      rewrite M_mul_id_r, cayley_hamilton, Hd, Ht.
      apply matrix_eq; unfold M_id; cbn [m11 m12 m21 m22]; ring_simplify; reflexivity.
  - intros d Hsome.
    assert (Hpow1 : M_pow A 1 = A) by (simpl; apply M_mul_id_r).
    destruct (same_matrix A M_id) eqn:E1.
    + injection Hsome as <-. apply same_matrix_spec in E1.
      split; [ left; reflexivity | split; [ rewrite Hpow1; exact E1 | intros k H1 H2; lia ] ].
    + apply same_matrix_false_iff in E1.
      destruct (same_matrix (M_pow A 2) M_id) eqn:E2.
      * injection Hsome as <-. apply same_matrix_spec in E2.
        split; [ right; left; reflexivity | split; [ exact E2 | ] ].
        intros k H1 H2. replace k with 1%nat by lia. rewrite Hpow1. exact E1.
      * apply same_matrix_false_iff in E2.
        destruct (same_matrix (M_pow A 3) M_id) eqn:E3.
        -- injection Hsome as <-. apply same_matrix_spec in E3.
           split; [ right; right; left; reflexivity | split; [ exact E3 | ] ].
           intros k H1 H2.
           assert (k = 1%nat \/ k = 2%nat) by lia.
           destruct H as [-> | ->]; [ rewrite Hpow1; exact E1 | exact E2 ].
        -- apply same_matrix_false_iff in E3.
           destruct (same_matrix (M_pow A 4) M_id) eqn:E4.
           ++ injection Hsome as <-. apply same_matrix_spec in E4.
              split; [ right; right; right; left; reflexivity | split; [ exact E4 | ] ].
              intros k H1 H2.
              assert (k = 1%nat \/ k = 2%nat \/ k = 3%nat) by lia.
              destruct H as [-> | [-> | ->]]; [ rewrite Hpow1; exact E1 | exact E2 | exact E3 ].
           ++ apply same_matrix_false_iff in E4.
              destruct (same_matrix (M_pow A 6) M_id) eqn:E6; [ | discriminate Hsome ].
              injection Hsome as <-. apply same_matrix_spec in E6.
              split; [ right; right; right; right; reflexivity | split; [ exact E6 | ] ].
              intros k H1 H2.
              assert (k = 1%nat \/ k = 2%nat \/ k = 3%nat \/ k = 4%nat \/ k = 5%nat) by lia.
              destruct H as [-> | [-> | [-> | [-> | ->]]]];
                [ rewrite Hpow1; exact E1 | exact E2 | exact E3 | exact E4 | ].
              intro H5. apply E1.
              change (M_pow A 6) with (M_mul A (M_pow A 5)) in E6.
              rewrite H5, M_mul_id_r in E6. exact E6.
Qed.

(* ========================================================================= *)
(** ** Part II: n x n Integer Matrix Algebra & Minkowski's Theorem mod 3     *)
(* ========================================================================= *)

Fixpoint sum_z (n : nat) (f : nat -> Z) : Z :=
  match n with
  | O => 0
  | S m => sum_z m f + f m
  end.

Lemma sum_z_ext : forall (n : nat) (f g : nat -> Z),
  (forall k : nat, (k < n)%nat -> f k = g k) ->
  sum_z n f = sum_z n g.
Proof.
  induction n as [| n IH]; intros f g Hfg; simpl; [ reflexivity | ].
  rewrite (IH f g (fun k Hk => Hfg k ltac:(lia))), (Hfg n ltac:(lia)).
  reflexivity.
Qed.

Lemma sum_z_zero : forall n : nat, sum_z n (fun _ => 0) = 0.
Proof.
  induction n as [| n IH]; simpl; [ reflexivity | lia ].
Qed.

Lemma sum_z_add : forall (n : nat) (f g : nat -> Z),
  sum_z n (fun k => f k + g k) = sum_z n f + sum_z n g.
Proof.
  induction n as [| n IH]; intros f g; simpl; [ reflexivity | ].
  rewrite IH. ring.
Qed.

Lemma sum_z_scale_l : forall (n : nat) (c : Z) (f : nat -> Z),
  sum_z n (fun k => c * f k) = c * sum_z n f.
Proof.
  induction n as [| n IH]; intros c f; simpl; [ ring | ].
  rewrite IH. ring.
Qed.

Lemma sum_z_scale_r : forall (n : nat) (c : Z) (f : nat -> Z),
  sum_z n (fun k => f k * c) = sum_z n f * c.
Proof.
  induction n as [| n IH]; intros c f; simpl; [ ring | ].
  rewrite IH. ring.
Qed.

Lemma sum_z_swap : forall (m n : nat) (h : nat -> nat -> Z),
  sum_z m (fun i => sum_z n (fun j => h i j)) =
  sum_z n (fun j => sum_z m (fun i => h i j)).
Proof.
  induction m as [| m IH]; intros n h; simpl.
  - symmetry. apply sum_z_zero.
  - rewrite IH, <- sum_z_add. reflexivity.
Qed.

Lemma sum_z_delta_l : forall (n i : nat) (f : nat -> Z),
  (i < n)%nat ->
  sum_z n (fun k => (if Nat.eqb i k then 1 else 0) * f k) = f i.
Proof.
  induction n as [| n IH]; intros i f Hi; [ lia | ].
  simpl. destruct (Nat.eq_dec i n) as [-> | Hne].
  - rewrite Nat.eqb_refl.
    assert (Hz : sum_z n (fun k => (if Nat.eqb n k then 1 else 0) * f k) = 0).
    { transitivity (sum_z n (fun _ => 0)); [ | apply sum_z_zero ].
      apply sum_z_ext. intros k Hk.
      destruct (Nat.eqb_spec n k); [ lia | ring ]. }
    rewrite Hz. ring.
  - destruct (Nat.eqb_spec i n); [ congruence | ].
    rewrite (IH i f ltac:(lia)). ring.
Qed.

Lemma sum_z_delta_r : forall (n j : nat) (f : nat -> Z),
  (j < n)%nat ->
  sum_z n (fun k => f k * (if Nat.eqb k j then 1 else 0)) = f j.
Proof.
  induction n as [| n IH]; intros j f Hj; [ lia | ].
  simpl. destruct (Nat.eq_dec j n) as [-> | Hne].
  - rewrite Nat.eqb_refl.
    assert (Hz : sum_z n (fun k => f k * (if Nat.eqb k n then 1 else 0)) = 0).
    { transitivity (sum_z n (fun _ => 0)); [ | apply sum_z_zero ].
      apply sum_z_ext. intros k Hk.
      destruct (Nat.eqb_spec k n); [ lia | ring ]. }
    rewrite Hz. ring.
  - destruct (Nat.eqb_spec n j); [ lia | ].
    rewrite (IH j f ltac:(lia)). ring.
Qed.

Definition mat_zero_nxn : nat -> nat -> Z := fun _ _ => 0.
Definition mat_id_nxn : nat -> nat -> Z := fun i j => if Nat.eqb i j then 1 else 0.
Definition mat_add_nxn (A B : nat -> nat -> Z) : nat -> nat -> Z := fun i j => A i j + B i j.
Definition mat_sub_nxn (A B : nat -> nat -> Z) : nat -> nat -> Z := fun i j => A i j - B i j.
Definition mat_scale_nxn (c : Z) (A : nat -> nat -> Z) : nat -> nat -> Z := fun i j => c * A i j.
Definition mat_mul_nxn (n : nat) (A B : nat -> nat -> Z) : nat -> nat -> Z :=
  fun i j => sum_z n (fun k => A i k * B k j).

Fixpoint mat_pow_nxn (n : nat) (A : nat -> nat -> Z) (k : nat) : nat -> nat -> Z :=
  match k with
  | O => mat_id_nxn
  | S m => mat_mul_nxn n A (mat_pow_nxn n A m)
  end.

Definition mat_eq_nxn (n : nat) (A B : nat -> nat -> Z) : Prop :=
  forall i j : nat, (i < n)%nat -> (j < n)%nat -> A i j = B i j.

Lemma mat_eq_nxn_refl : forall n A, mat_eq_nxn n A A.
Proof. intros n A i j _ _. reflexivity. Qed.

Lemma mat_eq_nxn_sym : forall n A B, mat_eq_nxn n A B -> mat_eq_nxn n B A.
Proof. intros n A B H i j Hi Hj. symmetry. exact (H i j Hi Hj). Qed.

Lemma mat_eq_nxn_trans : forall n A B C,
  mat_eq_nxn n A B -> mat_eq_nxn n B C -> mat_eq_nxn n A C.
Proof.
  intros n A B C H1 H2 i j Hi Hj.
  transitivity (B i j); [ exact (H1 i j Hi Hj) | exact (H2 i j Hi Hj) ].
Qed.

Lemma mat_mul_nxn_ext : forall n A A' B B',
  mat_eq_nxn n A A' -> mat_eq_nxn n B B' ->
  mat_eq_nxn n (mat_mul_nxn n A B) (mat_mul_nxn n A' B').
Proof.
  intros n A A' B B' HA HB i j Hi Hj.
  unfold mat_mul_nxn. apply sum_z_ext.
  intros k Hk. rewrite (HA i k Hi Hk), (HB k j Hk Hj). reflexivity.
Qed.

Lemma mat_pow_nxn_ext : forall n A B k,
  mat_eq_nxn n A B -> mat_eq_nxn n (mat_pow_nxn n A k) (mat_pow_nxn n B k).
Proof.
  intros n A B k HAB.
  induction k as [| k IH]; simpl; [ apply mat_eq_nxn_refl | ].
  exact (mat_mul_nxn_ext n A B _ _ HAB IH).
Qed.

Lemma mat_mul_id_l_nxn : forall n A, mat_eq_nxn n (mat_mul_nxn n mat_id_nxn A) A.
Proof.
  intros n A i j Hi _. unfold mat_mul_nxn, mat_id_nxn.
  exact (sum_z_delta_l n i (fun k => A k j) Hi).
Qed.

Lemma mat_mul_id_r_nxn : forall n A, mat_eq_nxn n (mat_mul_nxn n A mat_id_nxn) A.
Proof.
  intros n A i j _ Hj. unfold mat_mul_nxn, mat_id_nxn.
  exact (sum_z_delta_r n j (fun k => A i k) Hj).
Qed.

Lemma mat_mul_assoc_nxn : forall n A B C,
  mat_eq_nxn n (mat_mul_nxn n (mat_mul_nxn n A B) C)
               (mat_mul_nxn n A (mat_mul_nxn n B C)).
Proof.
  intros n A B C i j _ _.
  unfold mat_mul_nxn.
  transitivity (sum_z n (fun k => sum_z n (fun l => A i l * B l k * C k j))).
  - apply sum_z_ext. intros k _. rewrite sum_z_scale_r. reflexivity.
  - rewrite sum_z_swap.
    apply sum_z_ext. intros l _.
    rewrite <- sum_z_scale_l.
    apply sum_z_ext. intros k _. ring.
Qed.

Lemma mat_mul_add_l_nxn : forall n A B C,
  mat_eq_nxn n (mat_mul_nxn n (mat_add_nxn A B) C)
               (mat_add_nxn (mat_mul_nxn n A C) (mat_mul_nxn n B C)).
Proof.
  intros n A B C i j _ _.
  unfold mat_mul_nxn, mat_add_nxn.
  rewrite <- sum_z_add.
  apply sum_z_ext. intros k _. ring.
Qed.

Lemma mat_mul_add_r_nxn : forall n A B C,
  mat_eq_nxn n (mat_mul_nxn n A (mat_add_nxn B C))
               (mat_add_nxn (mat_mul_nxn n A B) (mat_mul_nxn n A C)).
Proof.
  intros n A B C i j _ _.
  unfold mat_mul_nxn, mat_add_nxn.
  rewrite <- sum_z_add.
  apply sum_z_ext. intros k _. ring.
Qed.

Lemma mat_mul_scale_l_nxn : forall n c A B,
  mat_eq_nxn n (mat_mul_nxn n (mat_scale_nxn c A) B)
               (mat_scale_nxn c (mat_mul_nxn n A B)).
Proof.
  intros n c A B i j _ _.
  unfold mat_mul_nxn, mat_scale_nxn.
  rewrite <- sum_z_scale_l.
  apply sum_z_ext. intros k _. ring.
Qed.

Lemma mat_mul_scale_r_nxn : forall n c A B,
  mat_eq_nxn n (mat_mul_nxn n A (mat_scale_nxn c B))
               (mat_scale_nxn c (mat_mul_nxn n A B)).
Proof.
  intros n c A B i j _ _.
  unfold mat_mul_nxn, mat_scale_nxn.
  rewrite <- sum_z_scale_l.
  apply sum_z_ext. intros k _. ring.
Qed.

Lemma mat_pow_id_nxn : forall n k, mat_eq_nxn n (mat_pow_nxn n mat_id_nxn k) mat_id_nxn.
Proof.
  intros n k. induction k as [| k IH]; simpl; [ apply mat_eq_nxn_refl | ].
  eapply mat_eq_nxn_trans; [ apply (mat_mul_nxn_ext n _ _ _ _ (mat_eq_nxn_refl _ _) IH) | ].
  apply mat_mul_id_l_nxn.
Qed.

Lemma mat_pow_add_nxn : forall n A a b,
  mat_eq_nxn n (mat_pow_nxn n A (a + b))
               (mat_mul_nxn n (mat_pow_nxn n A a) (mat_pow_nxn n A b)).
Proof.
  intros n A a b. induction a as [| a IH]; simpl.
  - apply mat_eq_nxn_sym, mat_mul_id_l_nxn.
  - eapply mat_eq_nxn_trans.
    + exact (mat_mul_nxn_ext n A A _ _ (mat_eq_nxn_refl _ _) IH).
    + apply mat_eq_nxn_sym, mat_mul_assoc_nxn.
Qed.

Lemma mat_pow_mul_nxn : forall n A a b,
  mat_eq_nxn n (mat_pow_nxn n A (a * b))
               (mat_pow_nxn n (mat_pow_nxn n A a) b).
Proof.
  intros n A a b.
  replace (a * b)%nat with (b * a)%nat by lia.
  induction b as [| b IH]; simpl; [ apply mat_eq_nxn_refl | ].
  eapply mat_eq_nxn_trans; [ apply mat_pow_add_nxn | ].
  exact (mat_mul_nxn_ext n _ _ _ _ (mat_eq_nxn_refl _ _) IH).
Qed.

(** Entrywise divisibility and congruence mod m on the n x n block. *)
Definition mat_div_all (n : nat) (m : Z) (C : nat -> nat -> Z) : Prop :=
  forall i j : nat, (i < n)%nat -> (j < n)%nat -> (m | C i j).

Definition mat_congr_nxn (n : nat) (m : Z) (A B : nat -> nat -> Z) : Prop :=
  mat_div_all n m (mat_sub_nxn A B).

Lemma sum_z_div : forall (n : nat) (m : Z) (f : nat -> Z),
  (forall k : nat, (k < n)%nat -> (m | f k)) ->
  (m | sum_z n f).
Proof.
  induction n as [| n IH]; intros m f Hdiv; simpl.
  - exists 0. ring.
  - destruct (IH m f (fun k Hk => Hdiv k ltac:(lia))) as [q1 Hq1].
    destruct (Hdiv n ltac:(lia)) as [q2 Hq2].
    exists (q1 + q2). lia.
Qed.

Lemma mat_congr_refl_nxn : forall n m A, mat_congr_nxn n m A A.
Proof.
  intros n m A i j _ _. unfold mat_sub_nxn. exists 0. lia.
Qed.

Lemma mat_congr_sym_nxn : forall n m A B,
  mat_congr_nxn n m A B -> mat_congr_nxn n m B A.
Proof.
  intros n m A B H i j Hi Hj.
  destruct (H i j Hi Hj) as [q Hq].
  unfold mat_sub_nxn in *. exists (- q). lia.
Qed.

Lemma mat_congr_trans_nxn : forall n m A B C,
  mat_congr_nxn n m A B -> mat_congr_nxn n m B C -> mat_congr_nxn n m A C.
Proof.
  intros n m A B C H1 H2 i j Hi Hj.
  destruct (H1 i j Hi Hj) as [q1 Hq1].
  destruct (H2 i j Hi Hj) as [q2 Hq2].
  unfold mat_sub_nxn in *. exists (q1 + q2). lia.
Qed.

Lemma mat_congr_of_eq_nxn : forall n m A B,
  mat_eq_nxn n A B -> mat_congr_nxn n m A B.
Proof.
  intros n m A B Heq i j Hi Hj.
  unfold mat_sub_nxn. rewrite (Heq i j Hi Hj). exists 0. lia.
Qed.

Lemma mat_congr_mul_nxn : forall n m A A' B B',
  mat_congr_nxn n m A A' -> mat_congr_nxn n m B B' ->
  mat_congr_nxn n m (mat_mul_nxn n A B) (mat_mul_nxn n A' B').
Proof.
  intros n m A A' B B' HA HB i j Hi Hj.
  unfold mat_sub_nxn, mat_mul_nxn.
  replace (sum_z n (fun k => A i k * B k j) - sum_z n (fun k => A' i k * B' k j))
    with (sum_z n (fun k => (A i k - A' i k) * B k j + A' i k * (B k j - B' k j))).
  - apply sum_z_div. intros k Hk.
    destruct (HA i k Hi Hk) as [qa Hqa].
    destruct (HB k j Hk Hj) as [qb Hqb].
    unfold mat_sub_nxn in Hqa, Hqb.
    exists (qa * B k j + A' i k * qb).
    rewrite Hqa, Hqb. ring.
  - assert (Hrew : sum_z n (fun k => (A i k - A' i k) * B k j + A' i k * (B k j - B' k j)) =
                   sum_z n (fun k => A i k * B k j + (-1) * (A' i k * B' k j))).
    { apply sum_z_ext. intros k _. ring. }
    rewrite Hrew, sum_z_add, sum_z_scale_l. ring.
Qed.

Lemma mat_congr_pow_nxn : forall n m A B k,
  mat_congr_nxn n m A B ->
  mat_congr_nxn n m (mat_pow_nxn n A k) (mat_pow_nxn n B k).
Proof.
  intros n m A B k HAB.
  induction k as [| k IH]; simpl; [ apply mat_congr_refl_nxn | ].
  exact (mat_congr_mul_nxn n m A B _ _ HAB IH).
Qed.

(** Linearization of (I + P * C)^t modulo P^2:
    (I + P * C)^t = I + (t * P) * C + P^2 * R_t on the n x n block. *)
Lemma one_plus_scaled_pow_expansion : forall (n : nat) (P : Z) (C : nat -> nat -> Z) (t : nat),
  exists R : nat -> nat -> Z,
    mat_eq_nxn n
      (mat_pow_nxn n (mat_add_nxn mat_id_nxn (mat_scale_nxn P C)) t)
      (mat_add_nxn
        (mat_add_nxn mat_id_nxn (mat_scale_nxn (Z.of_nat t * P) C))
        (mat_scale_nxn (P * P) R)).
Proof.
  intros n P C t.
  induction t as [| t [R IHR]].
  - exists mat_zero_nxn. intros i j _ _.
    simpl. unfold mat_add_nxn, mat_scale_nxn, mat_zero_nxn. ring.
  - set (CC := mat_mul_nxn n C C).
    set (CR := mat_mul_nxn n C R).
    exists (mat_add_nxn (mat_add_nxn (mat_scale_nxn (Z.of_nat t) CC) R)
                        (mat_scale_nxn P CR)).
    set (U := mat_add_nxn mat_id_nxn (mat_scale_nxn P C)).
    set (RHS_t := mat_add_nxn
                    (mat_add_nxn mat_id_nxn (mat_scale_nxn (Z.of_nat t * P) C))
                    (mat_scale_nxn (P * P) R)).
    eapply mat_eq_nxn_trans.
    + simpl. fold U.
      exact (mat_mul_nxn_ext n U U _ RHS_t (mat_eq_nxn_refl n U) IHR).
    + intros i j Hi Hj.
      pose proof (mat_mul_add_l_nxn n mat_id_nxn (mat_scale_nxn P C) RHS_t i j Hi Hj) as H1.
      pose proof (mat_mul_id_l_nxn n RHS_t i j Hi Hj) as H2.
      pose proof (mat_mul_add_r_nxn n (mat_scale_nxn P C)
                    (mat_add_nxn mat_id_nxn (mat_scale_nxn (Z.of_nat t * P) C))
                    (mat_scale_nxn (P * P) R) i j Hi Hj) as H3.
      pose proof (mat_mul_add_r_nxn n (mat_scale_nxn P C)
                    mat_id_nxn (mat_scale_nxn (Z.of_nat t * P) C) i j Hi Hj) as H4.
      pose proof (mat_mul_id_r_nxn n (mat_scale_nxn P C) i j Hi Hj) as H5.
      pose proof (mat_mul_scale_l_nxn n P C (mat_scale_nxn (Z.of_nat t * P) C) i j Hi Hj) as H6.
      pose proof (mat_mul_scale_r_nxn n (Z.of_nat t * P) C C i j Hi Hj) as H7.
      pose proof (mat_mul_scale_l_nxn n P C (mat_scale_nxn (P * P) R) i j Hi Hj) as H8.
      pose proof (mat_mul_scale_r_nxn n (P * P) C R i j Hi Hj) as H9.
      unfold U, RHS_t, CC, CR, mat_add_nxn, mat_scale_nxn in H1, H2, H3, H4, H5, H6, H7, H8, H9 |- *.
      rewrite H1, H2, H3, H4, H5, H6, H7, H8, H9.
      rewrite Nat2Z.inj_succ. unfold Z.succ. ring.
Qed.

(** Cube expansion of (I + P * C)^3:
    (I + P * C)^3 = I + 3 * P * C + 3 * P^2 * C^2 + P^3 * C^3 on the n x n block. *)
Lemma one_plus_scaled_cube_expansion : forall (n : nat) (P : Z) (C : nat -> nat -> Z),
  mat_eq_nxn n
    (mat_pow_nxn n (mat_add_nxn mat_id_nxn (mat_scale_nxn P C)) 3)
    (mat_add_nxn
      (mat_add_nxn mat_id_nxn (mat_scale_nxn (3 * P) C))
      (mat_add_nxn (mat_scale_nxn (3 * P * P) (mat_mul_nxn n C C))
                   (mat_scale_nxn (P * P * P) (mat_mul_nxn n C (mat_mul_nxn n C C))))).
Proof.
  intros n P C.
  set (U := mat_add_nxn mat_id_nxn (mat_scale_nxn P C)).
  set (C2 := mat_mul_nxn n C C).
  set (C3 := mat_mul_nxn n C C2).
  set (Sq := mat_add_nxn (mat_add_nxn mat_id_nxn (mat_scale_nxn (2 * P) C))
                         (mat_scale_nxn (P * P) C2)).
  assert (Hsq : mat_eq_nxn n (mat_pow_nxn n U 2) Sq).
  { simpl.
    eapply mat_eq_nxn_trans.
    - exact (mat_mul_nxn_ext n U U _ U (mat_eq_nxn_refl n U) (mat_mul_id_r_nxn n U)).
    - intros i j Hi Hj.
      pose proof (mat_mul_add_l_nxn n mat_id_nxn (mat_scale_nxn P C) U i j Hi Hj) as H1.
      pose proof (mat_mul_id_l_nxn n U i j Hi Hj) as H2.
      pose proof (mat_mul_add_r_nxn n (mat_scale_nxn P C) mat_id_nxn (mat_scale_nxn P C) i j Hi Hj) as H3.
      pose proof (mat_mul_id_r_nxn n (mat_scale_nxn P C) i j Hi Hj) as H4.
      pose proof (mat_mul_scale_l_nxn n P C (mat_scale_nxn P C) i j Hi Hj) as H5.
      pose proof (mat_mul_scale_r_nxn n P C C i j Hi Hj) as H6.
      unfold Sq, U, C2, mat_add_nxn, mat_scale_nxn in H1, H2, H3, H4, H5, H6 |- *.
      rewrite H1, H2, H3, H4, H5, H6. ring. }
  eapply mat_eq_nxn_trans.
  - change (mat_pow_nxn n U 3) with (mat_mul_nxn n U (mat_pow_nxn n U 2)).
    exact (mat_mul_nxn_ext n U U _ Sq (mat_eq_nxn_refl n U) Hsq).
  - intros i j Hi Hj.
    pose proof (mat_mul_add_l_nxn n mat_id_nxn (mat_scale_nxn P C) Sq i j Hi Hj) as H1.
    pose proof (mat_mul_id_l_nxn n Sq i j Hi Hj) as H2.
    pose proof (mat_mul_add_r_nxn n (mat_scale_nxn P C)
                  (mat_add_nxn mat_id_nxn (mat_scale_nxn (2 * P) C))
                  (mat_scale_nxn (P * P) C2) i j Hi Hj) as H3.
    pose proof (mat_mul_add_r_nxn n (mat_scale_nxn P C)
                  mat_id_nxn (mat_scale_nxn (2 * P) C) i j Hi Hj) as H4.
    pose proof (mat_mul_id_r_nxn n (mat_scale_nxn P C) i j Hi Hj) as H5.
    pose proof (mat_mul_scale_l_nxn n P C (mat_scale_nxn (2 * P) C) i j Hi Hj) as H6.
    pose proof (mat_mul_scale_r_nxn n (2 * P) C C i j Hi Hj) as H7.
    pose proof (mat_mul_scale_l_nxn n P C (mat_scale_nxn (P * P) C2) i j Hi Hj) as H8.
    pose proof (mat_mul_scale_r_nxn n (P * P) C C2 i j Hi Hj) as H9.
    unfold Sq, U, C3, C2, mat_add_nxn, mat_scale_nxn in H1, H2, H3, H4, H5, H6, H7, H8, H9 |- *.
    rewrite H1, H2, H3, H4, H5, H6, H7, H8, H9. ring.
Qed.

Lemma pow3_pos_ge : forall r : nat,
  1 <= 3 ^ Z.of_nat r /\ Z.of_nat r < 3 ^ Z.of_nat (S r).
Proof.
  induction r as [| r [IH1 IH2]].
  - simpl. split; lia.
  - assert (Hstep : forall m : nat, 3 ^ Z.of_nat (S m) = 3 * 3 ^ Z.of_nat m).
    { intro m. rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia. reflexivity. }
    rewrite (Hstep r) in IH2 |- *.
    rewrite (Hstep (S r)), (Hstep r).
    rewrite Nat2Z.inj_succ. lia.
Qed.

(** 3-adic lifting step: if B - I is divisible by 3^(r+1) and EITHER (3 \nmid t and B^t = I)
    OR B^3 = I, then B - I is divisible by 3^(r+2)! *)
Lemma minkowski_3adic_lift : forall (n : nat) (B : nat -> nat -> Z) (t r : nat),
  ((Z.of_nat t mod 3 <> 0 /\ mat_eq_nxn n (mat_pow_nxn n B t) mat_id_nxn) \/
   mat_eq_nxn n (mat_pow_nxn n B 3) mat_id_nxn) ->
  mat_div_all n (3 ^ Z.of_nat (S r)) (mat_sub_nxn B mat_id_nxn) ->
  mat_div_all n (3 ^ Z.of_nat (S (S r))) (mat_sub_nxn B mat_id_nxn).
Proof.
  intros n B t r Hcase Hdiv.
  set (Q := 3 ^ Z.of_nat r).
  set (P := 3 ^ Z.of_nat (S r)).
  assert (HPQ : P = 3 * Q).
  { unfold P, Q. rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia. reflexivity. }
  assert (HQ_pos : 1 <= Q) by (unfold Q; exact (proj1 (pow3_pos_ge r))).
  assert (HP_pos : 1 <= P) by lia.
  set (C := fun i j : nat => (B i j - mat_id_nxn i j) / P).
  assert (HB_decomp : mat_eq_nxn n B (mat_add_nxn mat_id_nxn (mat_scale_nxn P C))).
  { intros i j Hi Hj.
    destruct (Hdiv i j Hi Hj) as [q Hq].
    unfold mat_sub_nxn in Hq. fold P in Hq.
    unfold mat_add_nxn, mat_scale_nxn, C.
    assert (Hdiv_eq : (B i j - mat_id_nxn i j) / P = q).
    { rewrite Hq, Z.div_mul by lia. reflexivity. }
    rewrite Hdiv_eq. lia. }
  assert (HC_div3 : forall i j : nat, (i < n)%nat -> (j < n)%nat -> (3 | C i j)).
  { destruct Hcase as [[Ht_mod HBt] | HB3].
    - destruct (one_plus_scaled_pow_expansion n P C t) as [R HR].
      intros i j Hi Hj.
      assert (Heq_ij :
        mat_add_nxn (mat_add_nxn mat_id_nxn (mat_scale_nxn (Z.of_nat t * P) C))
                    (mat_scale_nxn (P * P) R) i j = mat_id_nxn i j).
      { symmetry.
        eapply mat_eq_nxn_trans with (B := mat_pow_nxn n B t);
          [ apply mat_eq_nxn_sym; exact HBt | | exact Hi | exact Hj ].
        eapply mat_eq_nxn_trans; [ exact (mat_pow_nxn_ext n B _ t HB_decomp) | exact HR ]. }
      unfold mat_add_nxn, mat_scale_nxn in Heq_ij.
      assert (Hcancel : Z.of_nat t * C i j + 3 * (Q * R i j) = 0).
      { assert (Hmul : P * (Z.of_nat t * C i j + 3 * (Q * R i j)) = 0) by nia.
        nia. }
      pose proof (Z.div_mod (Z.of_nat t) 3 ltac:(lia)) as Hdm.
      pose proof (Z.mod_pos_bound (Z.of_nat t) 3 ltac:(lia)) as Hmb.
      set (u := Z.of_nat t / 3) in Hdm.
      set (rem := Z.of_nat t mod 3) in Hdm, Hmb, Ht_mod.
      assert (Hrem : rem = 1 \/ rem = 2) by lia.
      destruct Hrem as [Hr1 | Hr2].
      + exists (- u * C i j - Q * R i j). nia.
      + exists ((u + 1) * C i j + Q * R i j). nia.
    - pose proof (one_plus_scaled_cube_expansion n P C) as Hcube.
      intros i j Hi Hj.
      set (C2 := mat_mul_nxn n C C).
      set (C3 := mat_mul_nxn n C C2).
      assert (Heq_ij :
        mat_add_nxn
          (mat_add_nxn mat_id_nxn (mat_scale_nxn (3 * P) C))
          (mat_add_nxn (mat_scale_nxn (3 * P * P) C2)
                       (mat_scale_nxn (P * P * P) C3)) i j = mat_id_nxn i j).
      { symmetry.
        eapply mat_eq_nxn_trans with (B := mat_pow_nxn n B 3);
          [ apply mat_eq_nxn_sym; exact HB3 | | exact Hi | exact Hj ].
        eapply mat_eq_nxn_trans; [ exact (mat_pow_nxn_ext n B _ 3 HB_decomp) | exact Hcube ]. }
      unfold mat_add_nxn, mat_scale_nxn in Heq_ij.
      assert (Hcancel : C i j + 3 * (Q * C2 i j + Q * Q * C3 i j) = 0).
      { assert (Hmul : (3 * P) * (C i j + 3 * (Q * C2 i j + Q * Q * C3 i j)) = 0) by nia.
        nia. }
      exists (- (Q * C2 i j + Q * Q * C3 i j)). lia. }
  intros i j Hi Hj.
  destruct (HC_div3 i j Hi Hj) as [w Hw].
  pose proof (HB_decomp i j Hi Hj) as HBij.
  unfold mat_add_nxn, mat_scale_nxn in HBij.
  unfold mat_sub_nxn.
  replace (3 ^ Z.of_nat (S (S r))) with (3 * P)
    by (unfold P; rewrite (Nat2Z.inj_succ (S r)), Z.pow_succ_r by lia; reflexivity).
  exists w. nia.
Qed.

Lemma minkowski_base_case_3adic : forall (n : nat) (B : nat -> nat -> Z) (t : nat),
  ((Z.of_nat t mod 3 <> 0 /\ mat_eq_nxn n (mat_pow_nxn n B t) mat_id_nxn) \/
   mat_eq_nxn n (mat_pow_nxn n B 3) mat_id_nxn) ->
  mat_congr_nxn n 3 B mat_id_nxn ->
  mat_eq_nxn n B mat_id_nxn.
Proof.
  intros n B t Hcase Hcongr.
  assert (Hall_r : forall r : nat,
    mat_div_all n (3 ^ Z.of_nat (S r)) (mat_sub_nxn B mat_id_nxn)).
  { induction r as [| r IH].
    - simpl. exact Hcongr.
    - exact (minkowski_3adic_lift n B t r Hcase IH). }
  intros i j Hi Hj.
  set (d := B i j - mat_id_nxn i j).
  destruct (Z.eq_dec d 0) as [Hd0 | Hdnz]; [ unfold d in Hd0; lia | exfalso ].
  set (r := Z.to_nat (Z.abs d)).
  destruct (Hall_r r i j Hi Hj) as [q Hq].
  unfold mat_sub_nxn in Hq. fold d in Hq.
  pose proof (proj2 (pow3_pos_ge r)) as Hgt.
  assert (Hzr : Z.of_nat r = Z.abs d) by (unfold r; apply Z2Nat.id; lia).
  rewrite Hzr in Hgt.
  pose proof (proj1 (pow3_pos_ge (S r))) as Hp_pos.
  assert (Habs_pos : 1 <= Z.abs q) by (destruct (Z.eq_dec q 0); [ subst; lia | lia ]).
  assert (Habs_eq : Z.abs d = 3 ^ Z.of_nat (S r) * Z.abs q).
  { rewrite Hq, Z.abs_mul, (Z.abs_eq (3 ^ Z.of_nat (S r))); [ ring | lia ]. }
  nia.
Qed.

(** ★ Minkowski's Congruence Torsion-Free Theorem for GL(n, Z) mod 3 (0 axioms):
      at EVERY dimension n, any n x n integer matrix B of finite multiplicative order
      (B^k = I for some k >= 1) that is congruent to I modulo 3 MUST equal I! *)
Theorem minkowski_glnz_torsion_free_mod3_0ax :
  forall (n : nat) (B : nat -> nat -> Z) (k : nat),
    (1 <= k)%nat ->
    mat_eq_nxn n (mat_pow_nxn n B k) mat_id_nxn ->
    mat_congr_nxn n 3 B mat_id_nxn ->
    mat_eq_nxn n B mat_id_nxn.
Proof.
  intros n B k. revert B.
  induction k as [k IH] using lt_wf_ind.
  intros B Hk1 HBk Hcongr.
  destruct (Z.eq_dec (Z.of_nat k mod 3) 0) as [Hdiv3 | Hndiv3].
  - set (m := Z.to_nat (Z.of_nat k / 3)).
    assert (Hk_eq : k = (m * 3)%nat).
    { pose proof (Z.div_mod (Z.of_nat k) 3 ltac:(lia)) as Hdm.
      pose proof (Z.div_pos (Z.of_nat k) 3 ltac:(lia) ltac:(lia)) as Hdpos.
      rewrite Hdiv3, Z.add_0_r in Hdm.
      assert (Hzm : Z.of_nat m = Z.of_nat k / 3) by (unfold m; apply Z2Nat.id, Hdpos).
      lia. }
    assert (Hm_bounds : (1 <= m /\ m < k)%nat) by lia.
    destruct Hm_bounds as [Hm1 Hmk].
    set (Bm := mat_pow_nxn n B m).
    assert (HBm3 : mat_eq_nxn n (mat_pow_nxn n Bm 3) mat_id_nxn).
    { unfold Bm.
      eapply mat_eq_nxn_trans; [ apply mat_eq_nxn_sym, mat_pow_mul_nxn | ].
      rewrite <- Hk_eq. exact HBk. }
    assert (HBm_congr : mat_congr_nxn n 3 Bm mat_id_nxn).
    { unfold Bm.
      eapply mat_congr_trans_nxn; [ exact (mat_congr_pow_nxn n 3 B mat_id_nxn m Hcongr) | ].
      apply mat_congr_of_eq_nxn, mat_pow_id_nxn. }
    assert (HBm_id : mat_eq_nxn n Bm mat_id_nxn).
    { apply (minkowski_base_case_3adic n Bm 3); [ right; exact HBm3 | exact HBm_congr ]. }
    exact (IH m Hmk B Hm1 HBm_id Hcongr).
  - apply (minkowski_base_case_3adic n B k); [ left; split; assumption | exact Hcongr ].
Qed.

(* ========================================================================= *)
(** ** Part III: Decidability (ElementDrawn) of Gate 2 & Both Gates at Size n *)
(* ========================================================================= *)

Definition returns_nxn (M : ZMatrix) : Prop :=
  exists k : nat,
    (1 <= k)%nat /\
    mat_eq_nxn (fst M) (mat_pow_nxn (fst M) (snd M) k) mat_id_nxn.

Definition entry_mod3 (x : Z) : nat := Z.to_nat (x mod 3).

Lemma entry_mod3_lt3 : forall x : Z, (entry_mod3 x < 3)%nat.
Proof.
  intro x. unfold entry_mod3.
  pose proof (Z.mod_pos_bound x 3 ltac:(lia)).
  lia.
Qed.

Lemma entry_mod3_eq_congr : forall x y : Z,
  entry_mod3 x = entry_mod3 y -> (3 | x - y).
Proof.
  intros x y Heq.
  unfold entry_mod3 in Heq.
  pose proof (Z.mod_pos_bound x 3 ltac:(lia)) as Hbx.
  pose proof (Z.mod_pos_bound y 3 ltac:(lia)) as Hby.
  assert (Hmod : x mod 3 = y mod 3) by lia.
  pose proof (Z.div_mod x 3 ltac:(lia)) as Hdx.
  pose proof (Z.div_mod y 3 ltac:(lia)) as Hdy.
  exists (x / 3 - y / 3). lia.
Qed.

Fixpoint encode_row_mod3 (A : nat -> nat -> Z) (i cols : nat) : nat :=
  match cols with
  | O => O
  | S c => (entry_mod3 (A i c) + 3 * encode_row_mod3 A i c)%nat
  end.

Lemma encode_row_mod3_bound : forall A i cols,
  (encode_row_mod3 A i cols < Nat.pow 3 cols)%nat.
Proof.
  intros A i cols. induction cols as [| c IH]; simpl; [ lia | ].
  pose proof (entry_mod3_lt3 (A i c)).
  nia.
Qed.

Lemma encode_row_mod3_inj : forall A B i cols,
  encode_row_mod3 A i cols = encode_row_mod3 B i cols ->
  forall j : nat, (j < cols)%nat -> entry_mod3 (A i j) = entry_mod3 (B i j).
Proof.
  intros A B i cols.
  induction cols as [| c IH]; intros Heq j Hj; [ lia | ].
  simpl in Heq.
  pose proof (entry_mod3_lt3 (A i c)) as Ha.
  pose proof (entry_mod3_lt3 (B i c)) as Hb.
  assert (Hsame : entry_mod3 (A i c) = entry_mod3 (B i c) /\
                  encode_row_mod3 A i c = encode_row_mod3 B i c) by nia.
  destruct (Nat.eq_dec j c) as [-> | Hne]; [ exact (proj1 Hsame) | ].
  apply (IH (proj2 Hsame) j ltac:(lia)).
Qed.

Fixpoint encode_mat_mod3 (A : nat -> nat -> Z) (rows cols : nat) : nat :=
  match rows with
  | O => O
  | S r => (encode_row_mod3 A r cols + Nat.pow 3 cols * encode_mat_mod3 A r cols)%nat
  end.

Lemma encode_mat_mod3_bound : forall A rows cols,
  (encode_mat_mod3 A rows cols < Nat.pow (Nat.pow 3 cols) rows)%nat.
Proof.
  intros A rows cols.
  induction rows as [| r IH]; simpl; [ lia | ].
  pose proof (encode_row_mod3_bound A r cols).
  nia.
Qed.

Lemma encode_mat_mod3_inj_congr : forall n A B,
  encode_mat_mod3 A n n = encode_mat_mod3 B n n ->
  mat_congr_nxn n 3 A B.
Proof.
  intros n A B Heq.
  assert (Hrows : forall rows : nat,
    encode_mat_mod3 A rows n = encode_mat_mod3 B rows n ->
    forall i j : nat, (i < rows)%nat -> (j < n)%nat ->
      entry_mod3 (A i j) = entry_mod3 (B i j)).
  { induction rows as [| r IH]; intros Hmr i j Hi Hj; [ lia | ].
    cbn [encode_mat_mod3] in Hmr.
    pose proof (encode_row_mod3_bound A r n) as Ha.
    pose proof (encode_row_mod3_bound B r n) as Hb.
    assert (Heq_m : encode_mat_mod3 A r n = encode_mat_mod3 B r n).
    { destruct (lt_eq_lt_dec (encode_mat_mod3 A r n) (encode_mat_mod3 B r n))
        as [[Hlt | E] | Hgt]; [ exfalso; nia | exact E | exfalso; nia ]. }
    assert (Heq_r : encode_row_mod3 A r n = encode_row_mod3 B r n) by nia.
    destruct (Nat.eq_dec i r) as [-> | Hne].
    - exact (encode_row_mod3_inj A B r n Heq_r j Hj).
    - exact (IH Heq_m i j ltac:(lia) Hj). }
  intros i j Hi Hj.
  apply entry_mod3_eq_congr.
  exact (Hrows n Heq i j Hi Hj).
Qed.

Definition minkowski_order_bound (n : nat) : nat :=
  Nat.pow (Nat.pow 3 n) n.

Lemma minkowski_order_bound_pos : forall n : nat, (1 <= minkowski_order_bound n)%nat.
Proof.
  intro n. unfold minkowski_order_bound.
  assert (Hp1 : forall a b : nat, (1 <= a)%nat -> (1 <= Nat.pow a b)%nat).
  { intros a b Ha. induction b as [| b IH]; simpl; nia. }
  apply Hp1, Hp1. lia.
Qed.

(** ★ Return bound 3^(n^2) for GL(n, Z) from Minkowski's theorem (0 axioms; not sharp):
      if an n x n integer matrix returns to I at ANY step k >= 1, it already returns to I
      at some step m with 1 <= m <= 3^(n^2)! *)
Theorem return_gate_nxn_bounded_0ax : forall (n : nat) (A : nat -> nat -> Z),
  returns_nxn (n, A) <->
  exists m : nat,
    (1 <= m)%nat /\
    (m <= minkowski_order_bound n)%nat /\
    mat_eq_nxn n (mat_pow_nxn n A m) mat_id_nxn.
Proof.
  intros n A. split.
  - intros [k [Hk1 HAk]].
    destruct (two_places_one_value (minkowski_order_bound n)
                (fun t => encode_mat_mod3 (mat_pow_nxn n A t) n n))
      as [i [j [Hij [Hj_le Hcode]]]].
    { intros t _. apply encode_mat_mod3_bound. }
    pose proof (encode_mat_mod3_inj_congr n (mat_pow_nxn n A i) (mat_pow_nxn n A j) Hcode) as Hcij.
    set (m := (j - i)%nat).
    assert (Hm_bounds : (1 <= m /\ m <= minkowski_order_bound n)%nat) by lia.
    exists m. split; [ exact (proj1 Hm_bounds) | split; [ exact (proj2 Hm_bounds) | ] ].
    (* Cancel A^i modulo 3 using A^(S i * k - i) * A^i = A^(S i * k) = (A^k)^(S i) = I *)
    set (inv_exp := (S i * k - i)%nat).
    assert (Hsum_exp : (inv_exp + i = k * S i)%nat) by (unfold inv_exp; nia).
    assert (Hleft_inv : mat_eq_nxn n
              (mat_mul_nxn n (mat_pow_nxn n A inv_exp) (mat_pow_nxn n A i))
              mat_id_nxn).
    { eapply mat_eq_nxn_trans; [ apply mat_eq_nxn_sym, mat_pow_add_nxn | ].
      rewrite Hsum_exp.
      eapply mat_eq_nxn_trans; [ apply mat_pow_mul_nxn | ].
      eapply mat_eq_nxn_trans; [ exact (mat_pow_nxn_ext n _ mat_id_nxn (S i) HAk) | ].
      apply mat_pow_id_nxn. }
    assert (Hj_split : mat_eq_nxn n
              (mat_mul_nxn n (mat_pow_nxn n A inv_exp) (mat_pow_nxn n A j))
              (mat_pow_nxn n A m)).
    { replace j with (i + m)%nat by lia.
      eapply mat_eq_nxn_trans.
      - exact (mat_mul_nxn_ext n _ _ _ _ (mat_eq_nxn_refl _ _) (mat_pow_add_nxn n A i m)).
      - eapply mat_eq_nxn_trans; [ apply mat_eq_nxn_sym, mat_mul_assoc_nxn | ].
        eapply mat_eq_nxn_trans.
        + exact (mat_mul_nxn_ext n _ _ _ _ Hleft_inv (mat_eq_nxn_refl _ _)).
        + apply mat_mul_id_l_nxn. }
    assert (Hm_congr : mat_congr_nxn n 3 (mat_pow_nxn n A m) mat_id_nxn).
    { apply mat_congr_sym_nxn.
      eapply mat_congr_trans_nxn;
        [ apply mat_congr_of_eq_nxn, mat_eq_nxn_sym, Hleft_inv | ].
      eapply mat_congr_trans_nxn.
      - exact (mat_congr_mul_nxn n 3 (mat_pow_nxn n A inv_exp) (mat_pow_nxn n A inv_exp)
                 (mat_pow_nxn n A i) (mat_pow_nxn n A j)
                 (mat_congr_refl_nxn _ _ _) Hcij).
      - apply mat_congr_of_eq_nxn, Hj_split. }
    assert (Hm_pow_k : mat_eq_nxn n (mat_pow_nxn n (mat_pow_nxn n A m) k) mat_id_nxn).
    { eapply mat_eq_nxn_trans; [ apply mat_eq_nxn_sym, mat_pow_mul_nxn | ].
      replace (m * k)%nat with (k * m)%nat by lia.
      eapply mat_eq_nxn_trans; [ apply mat_pow_mul_nxn | ].
      eapply mat_eq_nxn_trans; [ exact (mat_pow_nxn_ext n _ mat_id_nxn m HAk) | ].
      apply mat_pow_id_nxn. }
    exact (minkowski_glnz_torsion_free_mod3_0ax n (mat_pow_nxn n A m) k Hk1 Hm_pow_k Hm_congr).
  - intros [m [Hm1 [_ HAm]]].
    exists m. split; assumption.
Qed.

Definition mat_eqb_nxn (n : nat) (A B : nat -> nat -> Z) : bool :=
  forallb (fun i => forallb (fun j => Z.eqb (A i j) (B i j)) (seq 0 n)) (seq 0 n).

Lemma mat_eqb_nxn_spec : forall n A B,
  mat_eqb_nxn n A B = true <-> mat_eq_nxn n A B.
Proof.
  intros n A B. unfold mat_eqb_nxn, mat_eq_nxn.
  rewrite forallb_forall. split.
  - intros H i j Hi Hj.
    specialize (H i ltac:(apply in_seq; lia)).
    rewrite forallb_forall in H.
    specialize (H j ltac:(apply in_seq; lia)).
    apply Z.eqb_eq. exact H.
  - intros H i Hi. apply in_seq in Hi.
    apply forallb_forall. intros j Hj. apply in_seq in Hj.
    apply Z.eqb_eq. apply H; lia.
Qed.

Definition returns_nxn_dec (M : ZMatrix) : bool :=
  existsb
    (fun m => mat_eqb_nxn (fst M) (mat_pow_nxn (fst M) (snd M) m) mat_id_nxn)
    (seq 1 (minkowski_order_bound (fst M))).

(** ★ Gate 2 (whether powers of an n x n integer matrix return to I) is ElementDrawn
      at EVERY dimension n (0 axioms)! *)
Theorem return_gate_nxn_element_drawn_0ax :
  ElementDrawn returns_nxn.
Proof.
  exists returns_nxn_dec.
  intros [n A].
  unfold returns_nxn_dec. simpl fst. simpl snd.
  rewrite return_gate_nxn_bounded_0ax, existsb_exists.
  split.
  - intros [m [Hin Heqb]].
    apply in_seq in Hin.
    apply mat_eqb_nxn_spec in Heqb.
    exists m. split; [ lia | split; [ lia | exact Heqb ] ].
  - intros [m [Hm1 [Hm_le Heq]]].
    exists m. split; [ apply in_seq; lia | apply mat_eqb_nxn_spec; exact Heq ].
Qed.

(** ★ BOTH Matrix Gates Are ElementDrawn at EVERY Dimension n x n (0 axioms):
      lifts TwoGatesOfTheMatrix.v and WhatDecidesAQuestion.a_finite_datum_decides
      from 2x2 to all n in N! *)
Theorem both_matrix_gates_nxn_element_drawn_0ax :
  ElementDrawn RationalSpectrumDecidable.rational_eigenvalue /\
  ElementDrawn returns_nxn.
Proof.
  split.
  - exact rational_spectrum_element_drawn.
  - exact return_gate_nxn_element_drawn_0ax.
Qed.

(* ========================================================================= *)
(** ** Part IV: Closing conjunction of the results of Part XX                *)
(* ========================================================================= *)

Open Scope Q_scope.
Local Open Scope cauchy_scope.

Theorem volume_matematika_final_synthesis_0ax :
  (* Pillar 1 (Process Ontology & Euclidean Termination, Ch. XX.2 & XX.5):
     Element is defined by Cauchy equality, not record termination, while rational
     numbers coincide with terminating positive-tail continued fractions *)
  (forall q : Q,
    (exists P : CauchySeq, P ~~ cauchy_const q /\ stops P) /\
    (exists P : CauchySeq, P ~~ cauchy_const q /\ ~ stops P)) /\
  (forall x : Q,
    exists (a0 : Z) (tail : list Z),
      pos_cf_tail tail /\
      x == eval_finite_cf a0 tail /\
      x == ContinuedFractions.cf_value (cf_seq_of_list a0 tail) (length tail)) /\
  (* Pillar 2 (Both Matrix Gates at Every Dimension n x n & GL(2,Z) Exponent 12, Ch. XX.1 & XX.3):
     finite integer data decide both rational eigenvalues and multiplicative return *)
  (ElementDrawn RationalSpectrumDecidable.rational_eigenvalue /\
   ElementDrawn returns_nxn) /\
  (forall A : M2Z, returns A <-> M_pow A 12 = M_id) /\
  (* Pillar 3 (Six-Tier Question-Price Hierarchy & Transfinite Cantor-Bendixson, Ch. XX.1 & XX.6):
     rung 0; LLPO; WLPO and MP; LPO (rung 1); LPO_omega (rung 2); transfinite CB_ord.
     Proved: LPO_omega -> LPO -> WLPO -> LLPO; strictness of the steps is not proved here. *)
  ((forall (x : nat -> Q) (q : Q), rated x -> rated_le x q \/ rated_ge x q) <-> LLPO) /\
  ((forall (x : ModulatedCauchy) (q : Q), goes_to (mc_seq x) q \/ ~ goes_to (mc_seq x) q) <-> WLPO) /\
  ((forall (x : nat -> Q) (q : Q), rated x -> goes_to x q \/ rated_apart x q) <-> LPO) /\
  (dichotomy_of_trees -> LPO_omega) /\
  (forall (S P : PointSet) (alpha : Ord),
    subset P S -> is_perfect P -> subset P (CB_ord S alpha)) /\
  (* Pillar 4 (Two Distinct Role-Limit Mechanisms without Cutoff, Ch. XX.2, XX.3, XX.5):
     (a) anti-fixpoint negation seed; (b) non-terminating periodic CFs & Pell non-square surds *)
  (forall f : bool -> bool,
    (turns_every_answer f <-> forall b : bool, f b = negb b) /\
    (diagonal_is_no_row f <-> turns_every_answer f) /\
    (never_settles f <-> turns_every_answer f)) /\
  (forall (a : nat -> Z) (per : list Z) (K : nat)
    (Hne : per <> []) (Hpos : pos_cf_tail per) (Ha : pos_partial_quotients a),
    (forall n : nat, a (K + n)%nat = periodic_cf_seq per n) ->
    ~ (exists r : Q, cf_real a Ha ~~ cauchy_const r)) /\
  (* Pillar 5 (Constructive Functional-Analysis Trio, Ch. XX.6):
     Baire category, separable Hahn-Banach on c00(Q), and countable Tychonoff compactness *)
  (forall (U : nat -> CauchySeq -> Prop) (F : BaireIntervalFamily U) (a0 b0 : Q) (H0 : a0 < b0),
    exists x : CauchySeq, in_closed_qinterval a0 b0 x /\ forall n : nat, U n x) /\
  (forall u : c00_Q,
    is_linear_c00 (linf_dual_of u) /\
    linf_dual_of u u == linf_norm_c00 u /\
    (forall x : c00_Q, Qabs (linf_dual_of u x) <= linf_norm_c00 x)) /\
  (forall (b : nat -> nat) (P : list nat -> Prop),
    ProductBar b P [] ->
    exists L : list (list nat),
      (forall v, In v L -> P v) /\
      (forall alpha : nat -> nat,
        in_finite_product b alpha ->
        exists v, In v L /\ tuple_prefix alpha (length v) = v)).
Proof.
  split; [ exact both_records | ].
  split; [ exact (proj1 rational_iff_terminating_cf_0ax) | ].
  split; [ exact both_matrix_gates_nxn_element_drawn_0ax | ].
  split; [ exact gl2z_returns_iff_pow12_0ax | ].
  split; [ exact weak_comparison_of_rated_reals_iff_LLPO | ].
  split; [ exact equality_of_modulated_reals_iff_WLPO | ].
  split; [ exact zero_or_apartness_of_rated_reals_iff_LPO | ].
  split; [ exact dichotomy_of_trees_costs_LPO_omega | ].
  split; [ exact perfect_survives_all_ordinals_0ax | ].
  split.
  - intro f. destruct (one_seed f) as [H1 [H2 [_ [_ [_ H6]]]]].
    split; [ exact H1 | split; [ exact H2 | exact H6 ] ].
  - split; [ exact eventually_periodic_cf_is_irrational_0ax | ].
    split; [ exact baire_real_interval_0ax | ].
    split; [ exact linf_norm_attaining_hahn_banach_0ax | ].
    exact countable_tychonoff_finite_product_bar_compact_0ax.
Qed.
