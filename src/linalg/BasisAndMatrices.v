(** * BasisAndMatrices.v — Basis vectors, matrix entries, identity and diagonal matrices over Q
    Elements: vectors QVec and matrices QMat over Q (LinearAlgebra.v)
    Roles:    basis vector e_j; row and entry of a matrix; identity matrix;
              diagonal matrix of a vector
    Rules:    entries of e_j, of the identity and of a diagonal matrix; symmetry
              of both; (e_i, v) = v_i; the action of a diagonal matrix and of
              the identity on a vector
    Status:   linear algebra moved on 24.12.2026 from QState.v and QObservable.v
              (then in physics/, now in linalg/), physics/SpinChain.v (removed on 2027-01-01) and physics/BornRule.v (removed on 2027-01-01);
              names, statements and proofs are unchanged; those files import
              this one
    STATUS: 16 Qed, 0 Admitted, 0 axioms
    Author: Horsocrates | Date: December 2026
*)

From Stdlib Require Import QArith Qabs List Lia ZArith.
From Stdlib Require Import Lqa.
Import ListNotations.
Open Scope Q_scope.

From ToS Require Import LinearAlgebra.
From ToS Require Import linalg.InnerProductSpace.
From ToS Require Import linalg.Orthogonality.

(* ========================================================================= *)
(*  SECTION 1: Basis vectors                                                 *)
(* ========================================================================= *)

(** Standard basis vector: e_j has 1 at position j, 0 elsewhere *)
Definition basis_vec (dim j : nat) : QVec dim.
Proof.
  refine (mkQVec (map (fun i => if Nat.eq_dec i j then 1 else 0)
                      (seq 0 dim)) _).
  rewrite map_length, seq_length. reflexivity.
Defined.

(** Helper: nth of map over nat list *)
Lemma nth_map_nat_Q : forall (f : nat -> Q) (l : list nat) (i : nat),
  (i < length l)%nat ->
  nth i (map f l) 0 == f (nth i l 0%nat).
Proof.
  intros f l. induction l as [| x xs IH]; intros i Hi; simpl in *.
  - lia.
  - destruct i; [reflexivity | apply IH; lia].
Qed.

(** Basis vector component access *)
Lemma basis_vec_same : forall dim j,
  (j < dim)%nat -> qv_nth (basis_vec dim j) j == 1.
Proof.
  intros dim j Hj. unfold qv_nth, basis_vec. simpl.
  rewrite nth_map_nat_Q; [| rewrite seq_length; exact Hj].
  rewrite seq_nth; [| exact Hj]. simpl.
  destruct (Nat.eq_dec j j); [reflexivity | contradiction].
Qed.

Lemma basis_vec_diff : forall dim i j,
  (i < dim)%nat -> i <> j -> qv_nth (basis_vec dim j) i == 0.
Proof.
  intros dim i j Hi Hij. unfold qv_nth, basis_vec. simpl.
  rewrite nth_map_nat_Q; [| rewrite seq_length; exact Hi].
  rewrite seq_nth; [| exact Hi]. simpl.
  destruct (Nat.eq_dec i j); [contradiction | reflexivity].
Qed.

(* ========================================================================= *)
(*  SECTION 2: Sums with at most one nonzero term                            *)
(* ========================================================================= *)

(** Helper: fold_left Qplus of all-zero terms is 0 *)
Lemma fold_left_Qplus_zero_terms : forall (l : list Q),
  (forall idx, (idx < length l)%nat -> nth idx l 0 == 0) ->
  fold_left Qplus l 0 == 0.
Proof.
  induction l as [| x xs IH]; intros Hterms.
  - simpl. reflexivity.
  - simpl. rewrite fold_left_Qplus_init_shift.
    assert (Hx0 : x == 0).
    { specialize (Hterms 0%nat ltac:(simpl; lia)). simpl in Hterms. exact Hterms. }
    rewrite Hx0.
    assert (IHxs : fold_left Qplus xs 0 == 0).
    { apply IH. intros idx Hidx.
      specialize (Hterms (S idx) ltac:(simpl; lia)).
      simpl in Hterms. exact Hterms. }
    rewrite IHxs. ring.
Qed.

(** Helper: sum with exactly one nonzero term at position j *)
Lemma fold_left_Qplus_single_one : forall (l : list Q) (j : nat),
  (j < length l)%nat ->
  (forall idx, (idx < length l)%nat ->
    nth idx l 0 == (if Nat.eq_dec idx j then 1 else 0)) ->
  fold_left Qplus l 0 == 1.
Proof.
  intros l. induction l as [| x xs IH]; intros j Hj Hterms.
  - simpl in Hj. lia.
  - simpl. rewrite fold_left_Qplus_init_shift.
    assert (Hx : x == if Nat.eq_dec 0 j then 1 else 0).
    { specialize (Hterms 0%nat ltac:(simpl; lia)). simpl in Hterms. exact Hterms. }
    destruct (Nat.eq_dec 0 j) as [H0j | H0j].
    + subst j. rewrite Hx.
      assert (Hrest : fold_left Qplus xs 0 == 0).
      { apply fold_left_Qplus_zero_terms. intros idx Hidx.
        assert (Hs := Hterms (S idx) ltac:(simpl; lia)).
        simpl in Hs. destruct (Nat.eq_dec (S idx) 0); [lia |]. exact Hs. }
      rewrite Hrest. ring.
    + rewrite Hx. ring_simplify.
      assert (Hpred_j : (j - 1 < length xs)%nat) by (simpl in Hj; lia).
      assert (Hpred_terms : forall idx, (idx < length xs)%nat ->
        nth idx xs 0 == (if Nat.eq_dec idx (j - 1) then 1 else 0)).
      { intros idx Hidx.
        assert (Hs := Hterms (S idx) ltac:(simpl; lia)).
        change (nth (S idx) (x :: xs) 0) with (nth idx xs 0) in Hs.
        (* Hs : nth idx xs 0 == (if Nat.eq_dec (S idx) j then 1 else 0) *)
        destruct (Nat.eq_dec (S idx) j) as [HSj | HnSj];
          simpl in Hs;
          destruct (Nat.eq_dec idx (j - 1)) as [Hjm | Hnjm].
        - exact Hs.
        - exfalso. apply Hnjm. lia.
        - exfalso. apply HnSj. lia.
        - exact Hs. }
      exact (IH (j - 1)%nat Hpred_j Hpred_terms).
Qed.

(** Helper: sum of a list with exactly one nonzero term at position j *)
Lemma fold_left_Qplus_single_val : forall (l : list Q) (j : nat) (val : Q),
  (j < length l)%nat ->
  (forall idx, (idx < length l)%nat ->
    nth idx l 0 == (if Nat.eq_dec idx j then val else 0)) ->
  fold_left Qplus l 0 == val.
Proof.
  intros l. induction l as [| x xs IH]; intros j val Hj Hterms.
  - exfalso. change (length (@nil Q)) with 0%nat in Hj.
    exact (PeanoNat.Nat.nlt_0_r j Hj).
  - simpl. rewrite fold_left_Qplus_init_shift.
    assert (Hx : x == if Nat.eq_dec 0 j then val else 0).
    { specialize (Hterms 0%nat ltac:(simpl; lia)). simpl in Hterms. exact Hterms. }
    destruct (Nat.eq_dec 0 j) as [H0j | H0j].
    + subst j. rewrite Hx.
      assert (Hrest : fold_left Qplus xs 0 == 0).
      { apply fold_left_Qplus_zero_terms. intros idx Hidx.
        assert (Hs := Hterms (S idx) ltac:(simpl; lia)).
        simpl in Hs. destruct (Nat.eq_dec (S idx) 0); [lia | exact Hs]. }
      rewrite Hrest. ring.
    + rewrite Hx. ring_simplify.
      assert (Hpred_j : (j - 1 < length xs)%nat) by (simpl in Hj; lia).
      apply (IH (j - 1)%nat val Hpred_j).
      intros idx Hidx.
      assert (Hs := Hterms (S idx) ltac:(simpl; lia)).
      change (nth (S idx) (x :: xs) 0) with (nth idx xs 0) in Hs.
      destruct (Nat.eq_dec (S idx) j) as [HSj | HnSj];
        simpl in Hs;
        destruct (Nat.eq_dec idx (j - 1)) as [Hjm | Hnjm].
      * exact Hs.
      * exfalso. apply Hnjm. lia.
      * exfalso. apply HnSj. lia.
      * exact Hs.
Qed.

(* ========================================================================= *)
(*  SECTION 3: Matrix entry access                                           *)
(* ========================================================================= *)

(** Access row i of a matrix *)
Definition mat_row {r c} (M : QMat r c) (i : nat) : QVec c :=
  nth i (qm_rows M) (qv_zero c).

(** Access entry (i,j) of a matrix *)
Definition mat_entry {r c} (M : QMat r c) (i j : nat) : Q :=
  qv_nth (mat_row M i) j.

(** mat_vec_mul row access *)
(** General nth-map lemma: nth of map for any types *)
Lemma nth_map_general : forall {A B : Type} (f : A -> B) (l : list A)
    (dA : A) (dB : B) (i : nat),
  (i < length l)%nat -> nth i (map f l) dB = f (nth i l dA).
Proof.
  intros A B f l dA dB. induction l as [| x xs IH]; intros i Hi; simpl in *.
  - lia.
  - destruct i; [reflexivity | apply IH; lia].
Qed.

Lemma nth_map_vec_Q : forall {c} (f : QVec c -> Q) (l : list (QVec c)) (i : nat),
  (i < length l)%nat ->
  nth i (map f l) 0 = f (nth i l (qv_zero c)).
Proof.
  intros c f l. induction l as [| x xs IH]; intros i Hi; simpl in *.
  - lia.
  - destruct i; [reflexivity | apply IH; lia].
Qed.

Lemma mat_vec_mul_nth : forall {r c} (M : QMat r c) (v : QVec c) (i : nat),
  (i < r)%nat ->
  qv_nth (mat_vec_mul M v) i == dot_product (mat_row M i) v.
Proof.
  intros r c M v i Hi.
  unfold qv_nth, mat_row.
  change (qv_data (mat_vec_mul M v)) with
    (map (fun row : QVec c => dot_product row v) (qm_rows M)).
  rewrite nth_map_vec_Q.
  - reflexivity.
  - rewrite (qm_nrows M). exact Hi.
Qed.

(* ========================================================================= *)
(*  SECTION 4: Symmetric matrices                                            *)
(* ========================================================================= *)

(** A matrix is symmetric if M[i,j] == M[j,i] *)
Definition is_symmetric {n} (M : QMat n n) : Prop :=
  forall i j, (i < n)%nat -> (j < n)%nat -> mat_entry M i j == mat_entry M j i.

(* ========================================================================= *)
(*  SECTION 5: Identity matrix                                               *)
(* ========================================================================= *)

(** Identity matrix: diagonal with all 1s *)
Definition id_mat (n : nat) : QMat n n.
Proof.
  refine (mkQMat (map (fun i => basis_vec n i) (seq 0 n)) _).
  rewrite map_length, seq_length. reflexivity.
Defined.

(** Identity matrix entry *)
Lemma id_mat_entry : forall n i j,
  (i < n)%nat -> (j < n)%nat ->
  mat_entry (id_mat n) i j == (if Nat.eq_dec i j then 1 else 0).
Proof.
  intros n i j Hi Hj. unfold mat_entry, mat_row, id_mat. simpl.
  rewrite (nth_map_general (fun i => basis_vec n i) (seq 0 n) 0%nat (qv_zero n));
    [| rewrite seq_length; exact Hi].
  rewrite seq_nth; [| exact Hi]. simpl.
  destruct (Nat.eq_dec i j) as [Heq | Hneq].
  - subst i. apply basis_vec_same. exact Hj.
  - apply basis_vec_diff; [exact Hj | auto].
Qed.

(** Identity matrix is symmetric *)
Lemma id_mat_symmetric : forall n, is_symmetric (id_mat n).
Proof.
  intros n i j Hi Hj.
  rewrite !id_mat_entry; try assumption.
  destruct (Nat.eq_dec i j); destruct (Nat.eq_dec j i); try reflexivity;
    try (exfalso; lia).
Qed.

(** Dot product of basis vector extracts the i-th component *)
Lemma dot_basis_extracts : forall n (v : QVec n) i,
  (i < n)%nat -> dot_product (basis_vec n i) v == qv_nth v i.
Proof.
  intros n v i Hi. unfold dot_product.
  set (bv := qv_data (basis_vec n i)).
  set (vd := qv_data v).
  assert (Hblen : length bv = n) by (unfold bv; exact (qv_length (basis_vec n i))).
  assert (Hvlen : length vd = n) by (unfold vd; exact (qv_length v)).
  assert (Hlen : length bv = length vd) by (rewrite Hblen, Hvlen; reflexivity).
  set (prods := map2 Qmult bv vd).
  assert (Hplen : length prods = n)
    by (unfold prods; rewrite map2_length; [exact Hblen | exact Hlen]).
  apply (fold_left_Qplus_single_val prods i (qv_nth v i)).
  - rewrite Hplen. exact Hi.
  - intros idx Hidx. rewrite Hplen in Hidx.
    unfold prods.
    assert (Hidx_b : (idx < length bv)%nat) by (rewrite Hblen; exact Hidx).
    rewrite nth_map2_Qeq; [| exact Hidx_b | exact Hlen].
    unfold bv. change (nth idx (qv_data (basis_vec n i)) 0) with
      (qv_nth (basis_vec n i) idx).
    unfold vd. change (nth idx (qv_data v) 0) with (qv_nth v idx).
    destruct (Nat.eq_dec idx i) as [Heq | Hneq].
    + subst idx. rewrite basis_vec_same; [ring | exact Hi].
    + rewrite basis_vec_diff; [ring | exact Hidx | exact Hneq].
Qed.

(** Helper: identity action gives the same vector *)
Lemma id_mat_vec_mul : forall dim (v : QVec dim),
  qv_eq (mat_vec_mul (id_mat dim) v) v.
Proof.
  intros dim v i Hi.
  rewrite mat_vec_mul_nth; [| exact Hi].
  unfold mat_row, id_mat. simpl.
  rewrite (nth_map_general (fun i => basis_vec dim i) (seq 0 dim) 0%nat (qv_zero dim));
    [| rewrite seq_length; exact Hi].
  rewrite seq_nth; [| exact Hi]. simpl.
  apply dot_basis_extracts. exact Hi.
Qed.

(* ========================================================================= *)
(*  SECTION 6: Diagonal matrix                                               *)
(* ========================================================================= *)

(** Diagonal matrix from eigenvalue list *)
Definition diag_mat {n} (eigenvals : QVec n) : QMat n n.
Proof.
  refine (mkQMat
    (map (fun i => qv_scale (qv_nth eigenvals i) (basis_vec n i))
         (seq 0 n)) _).
  rewrite map_length, seq_length. reflexivity.
Defined.

(** Diagonal matrix entry *)
Lemma diag_mat_entry : forall {n} (eigenvals : QVec n) i j,
  (i < n)%nat -> (j < n)%nat ->
  mat_entry (diag_mat eigenvals) i j ==
    (if Nat.eq_dec i j then qv_nth eigenvals i else 0).
Proof.
  intros n eigenvals i j Hi Hj.
  unfold mat_entry, mat_row, diag_mat. simpl.
  rewrite (nth_map_general _ (seq 0 _) 0%nat _ i); [| rewrite seq_length; exact Hi].
  rewrite seq_nth; [| exact Hi]. simpl.
  (* Goal: qv_nth (qv_scale (qv_nth eigenvals i) (basis_vec n i)) j == ... *)
  rewrite qv_scale_nth; [| exact Hj].
  destruct (Nat.eq_dec i j) as [Heq | Hneq].
  - subst i. rewrite basis_vec_same; [ring | exact Hj].
  - rewrite basis_vec_diff; [ring | exact Hj | auto].
Qed.

(** Diagonal matrix is symmetric *)
Lemma diag_mat_symmetric : forall {n} (eigenvals : QVec n),
  is_symmetric (diag_mat eigenvals).
Proof.
  intros n eigenvals i j Hi Hj.
  rewrite !diag_mat_entry; try assumption.
  destruct (Nat.eq_dec i j) as [Heq | Hneq];
    destruct (Nat.eq_dec j i) as [Heq' | Hneq'].
  - subst. reflexivity.
  - exfalso. apply Hneq'. lia.
  - exfalso. apply Hneq. lia.
  - reflexivity.
Qed.

(** General diagonal matrix action: (diag(e)·v)_i = e_i * v_i *)
Lemma diag_mat_action : forall {dim} (eigenvals : QVec dim) (v : QVec dim) i,
  (i < dim)%nat ->
  qv_nth (mat_vec_mul (diag_mat eigenvals) v) i ==
  qv_nth eigenvals i * qv_nth v i.
Proof.
  intros dim eigenvals v i Hi.
  rewrite mat_vec_mul_nth; [| exact Hi].
  unfold mat_row, diag_mat. simpl.
  rewrite (nth_map_general _ (seq 0 dim) 0%nat _ i); [| rewrite seq_length; exact Hi].
  rewrite seq_nth; [| exact Hi]. simpl.
  rewrite dot_product_scale_l.
  rewrite dot_basis_extracts; [| exact Hi].
  reflexivity.
Qed.
