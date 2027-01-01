(* ========================================================================= *)
(*  L1_DoublyStochastic.v                                                    *)
(*                                                                           *)
(*  Uniform stationary -> doubly stochastic (reading of the premise: L1).    *)
(*                                                                           *)
(*  E/R/R: Elements = matrix entries; Roles = row/col stochastic;            *)
(*         Rules = stationary condition pi*T = pi.                           *)
(*  STATUS: 27 Qed, 0 Admitted, 0 axioms (see the closing note)              *)
(* ========================================================================= *)

From Stdlib Require Import QArith Qabs Lia ZArith List.
From Stdlib Require Import Lqa.
Import ListNotations.
Open Scope Q_scope.

(* ---- Matrix as function ---- *)
Definition Mat := nat -> nat -> Q.

(* ---- Row and column sums via fold_left ---- *)
Definition row_sum (T : Mat) (N : nat) (i : nat) : Q :=
  fold_left (fun acc j => acc + T i j) (seq 0 N) 0.

Definition col_sum (T : Mat) (N : nat) (j : nat) : Q :=
  fold_left (fun acc i => acc + T i j) (seq 0 N) 0.

(* ---- Stochasticity predicates ---- *)
Definition row_stochastic (T : Mat) (N : nat) : Prop :=
  forall i, (i < N)%nat -> row_sum T N i == 1.

Definition col_stochastic (T : Mat) (N : nat) : Prop :=
  forall j, (j < N)%nat -> col_sum T N j == 1.

Definition doubly_stochastic (T : Mat) (N : nat) : Prop :=
  row_stochastic T N /\ col_stochastic T N.

(* ---- Uniform distribution ---- *)
Definition uniform (N : nat) (i : nat) : Q := 1 / inject_Z (Z.of_nat N).

(* ---- Stationary condition: pi * T = pi ---- *)
Definition is_stationary (pi : nat -> Q) (T : Mat) (N : nat) : Prop :=
  forall j, (j < N)%nat ->
    fold_left (fun acc i => acc + pi i * T i j) (seq 0 N) 0 == pi j.

(* ======================================================================= *)
(*  Fold helpers                                                            *)
(* ======================================================================= *)

(* Scalar factoring out of fold_left *)
Lemma fold_left_scalar :
  forall (f : nat -> Q) (c : Q) (n : nat),
    fold_left (fun acc i => acc + c * f i) (seq 0 n) 0 ==
    c * fold_left (fun acc i => acc + f i) (seq 0 n) 0.
Proof.
  intros f c n.
  enough (H : forall m k init1 init2,
    init1 == c * init2 ->
    fold_left (fun acc i => acc + c * f i) (seq k m) init1 ==
    c * fold_left (fun acc i => acc + f i) (seq k m) init2).
  { apply H. ring. }
  induction m as [|m IH]; intros k init1 init2 Hinit; simpl.
  - exact Hinit.
  - apply IH. rewrite Hinit. ring.
Qed.

(* Cancellation: c * x == c * y with c <> 0 implies x == y *)
Lemma Qmult_cancel_l : forall c x y : Q,
  ~ c == 0 -> c * x == c * y -> x == y.
Proof.
  intros c x y Hc H.
  assert (Hic : /c * (c * x) == /c * (c * y)).
  { rewrite H. reflexivity. }
  setoid_rewrite Qmult_assoc in Hic.
  assert (Hcr : c * /c == 1) by (apply Qmult_inv_r; exact Hc).
  assert (Hcl : /c * c == 1).
  { setoid_rewrite Qmult_comm. exact Hcr. }
  setoid_rewrite Hcl in Hic.
  lra.
Qed.

(* ======================================================================= *)
(*  MAIN THEOREM (general N > 0)                                            *)
(*  uniform stationary -> col_stochastic (the row premise is not used)      *)
(* ======================================================================= *)

Theorem L1_doubly_stochastic : forall (T : Mat) (N : nat),
  (N > 0)%nat ->
  row_stochastic T N ->
  is_stationary (uniform N) T N ->
  col_stochastic T N.
Proof.
  intros T N HN Hrow Hstat j Hj.
  specialize (Hstat j Hj).
  unfold uniform in Hstat.
  unfold col_sum.
  rewrite fold_left_scalar in Hstat.
  apply Qmult_cancel_l with (1 / inject_Z (Z.of_nat N)).
  - intro Habs.
    assert (Hpos : 0 < inject_Z (Z.of_nat N)).
    { unfold Qlt. simpl. lia. }
    assert (Hpos2 : 0 < 1 / inject_Z (Z.of_nat N)).
    { unfold Qdiv. rewrite Qmult_1_l. apply Qinv_lt_0_compat. exact Hpos. }
    lra.
  - setoid_rewrite Qmult_1_r. exact Hstat.
Qed.

(* ---- Corollary: combined doubly_stochastic statement ---- *)
Theorem L1_implies_DS : forall (T : Mat) (N : nat),
  (N > 0)%nat ->
  row_stochastic T N ->
  is_stationary (uniform N) T N ->
  doubly_stochastic T N.
Proof.
  intros T N HN Hrow Hstat.
  split.
  - exact Hrow.
  - exact (L1_doubly_stochastic T N HN Hrow Hstat).
Qed.

(* ======================================================================= *)
(*  Concrete N=2 and N=3 corollaries                                        *)
(* ======================================================================= *)

Lemma L1_doubly_stochastic_2 : forall T : Mat,
  row_stochastic T 2 ->
  is_stationary (uniform 2) T 2 ->
  col_stochastic T 2.
Proof.
  intros T Hrow Hstat.
  exact (L1_doubly_stochastic T 2 ltac:(lia) Hrow Hstat).
Qed.

Lemma L1_doubly_stochastic_3 : forall T : Mat,
  row_stochastic T 3 ->
  is_stationary (uniform 3) T 3 ->
  col_stochastic T 3.
Proof.
  intros T Hrow Hstat.
  exact (L1_doubly_stochastic T 3 ltac:(lia) Hrow Hstat).
Qed.

(* ======================================================================= *)
(*  Concrete examples: 2x2 complete graph                                   *)
(* ======================================================================= *)

Definition T_2x2 (i j : nat) : Q := 1#2.

Lemma T_2x2_row_stochastic : row_stochastic T_2x2 2.
Proof.
  intros i Hi. unfold row_sum, T_2x2. simpl. ring.
Qed.

Lemma T_2x2_uniform_stationary : is_stationary (uniform 2) T_2x2 2.
Proof.
  intros j Hj. unfold uniform, T_2x2. simpl. ring.
Qed.

Lemma T_2x2_col_stochastic : col_stochastic T_2x2 2.
Proof.
  intros j Hj. unfold col_sum, T_2x2. simpl. ring.
Qed.

Lemma T_2x2_doubly_stochastic : doubly_stochastic T_2x2 2.
Proof.
  split; [exact T_2x2_row_stochastic | exact T_2x2_col_stochastic].
Qed.

Corollary L1_implies_DS_2x2 : doubly_stochastic T_2x2 2.
Proof.
  apply L1_implies_DS; [lia | exact T_2x2_row_stochastic | exact T_2x2_uniform_stationary].
Qed.

(* ======================================================================= *)
(*  Concrete examples: 3x3 complete graph                                   *)
(* ======================================================================= *)

Definition T_3x3 (i j : nat) : Q := 1#3.

Lemma T_3x3_row_stochastic : row_stochastic T_3x3 3.
Proof.
  intros i Hi. unfold row_sum, T_3x3. simpl. ring.
Qed.

Lemma T_3x3_uniform_stationary : is_stationary (uniform 3) T_3x3 3.
Proof.
  intros j Hj. unfold uniform, T_3x3. simpl. ring.
Qed.

Lemma T_3x3_col_stochastic : col_stochastic T_3x3 3.
Proof.
  intros j Hj. unfold col_sum, T_3x3. simpl. ring.
Qed.

Lemma T_3x3_doubly_stochastic : doubly_stochastic T_3x3 3.
Proof.
  split; [exact T_3x3_row_stochastic | exact T_3x3_col_stochastic].
Qed.

Corollary L1_implies_DS_3x3 : doubly_stochastic T_3x3 3.
Proof.
  apply L1_implies_DS; [lia | exact T_3x3_row_stochastic | exact T_3x3_uniform_stationary].
Qed.

(* ======================================================================= *)
(*  Symmetric 2x2: [[a, 1-a],[1-a, a]]                                     *)
(* ======================================================================= *)

Definition T_sym (a : Q) (i j : nat) : Q :=
  match i, j with
  | O, O => a
  | O, S O => 1 - a
  | S O, O => 1 - a
  | S O, S O => a
  | _, _ => 0
  end.

Lemma T_sym_row_stochastic : forall a, row_stochastic (T_sym a) 2.
Proof.
  intros a i Hi. unfold row_sum. simpl.
  destruct i as [|[|n]]; simpl; try ring; lia.
Qed.

Lemma T_sym_uniform_stationary : forall a,
  is_stationary (uniform 2) (T_sym a) 2.
Proof.
  intros a j Hj. unfold uniform. simpl.
  destruct j as [|[|n]]; simpl; try ring; lia.
Qed.

Lemma T_sym_col_stochastic : forall a, col_stochastic (T_sym a) 2.
Proof.
  intros a j Hj. unfold col_sum. simpl.
  destruct j as [|[|n]]; simpl; try ring; lia.
Qed.

Lemma T_sym_doubly_stochastic : forall a, doubly_stochastic (T_sym a) 2.
Proof.
  intro a. split; [exact (T_sym_row_stochastic a) | exact (T_sym_col_stochastic a)].
Qed.

(* ======================================================================= *)
(*  Counterexample: asymmetric [[9/10, 1/10],[3/10, 7/10]]                 *)
(* ======================================================================= *)

Definition T_asym (i j : nat) : Q :=
  match i, j with
  | O, O => 9#10
  | O, S O => 1#10
  | S O, O => 3#10
  | S O, S O => 7#10
  | _, _ => 0
  end.

Lemma T_asym_row_stochastic : row_stochastic T_asym 2.
Proof.
  intros i Hi. unfold row_sum, T_asym. simpl.
  destruct i as [|[|n]]; simpl; try ring; lia.
Qed.

Lemma T_asym_not_col_stochastic : ~ col_stochastic T_asym 2.
Proof.
  intro H. specialize (H 0%nat ltac:(lia)).
  unfold col_sum, T_asym in H. simpl in H.
  lra.
Qed.

(* ======================================================================= *)
(*  DECEMBER 2026: KEEPING THE UNIFORM IS EXACTLY THE COLUMN SUMS          *)
(* ======================================================================= *)

Lemma uniform_pos : forall (N i : nat), (N > 0)%nat -> 0 < uniform N i.
Proof.
  intros N i HN. unfold uniform.
  assert (Hpos : 0 < inject_Z (Z.of_nat N)) by (unfold Qlt; simpl; lia).
  unfold Qdiv. rewrite Qmult_1_l. apply Qinv_lt_0_compat. exact Hpos.
Qed.

(* With content: for N > 0 the uniform distribution is stationary exactly when the column *)
(* sums are 1.  No premise about the rows.                                              *)
Theorem keeping_the_uniform_is_exactly_column_sums_one : forall (T : Mat) (N : nat),
  (N > 0)%nat -> (is_stationary (uniform N) T N <-> col_stochastic T N).
Proof.
  intros T N HN. split.
  - intros Hstat j Hj. specialize (Hstat j Hj). unfold uniform in Hstat. unfold col_sum.
    rewrite fold_left_scalar in Hstat.
    apply Qmult_cancel_l with (1 / inject_Z (Z.of_nat N)).
    + intro Habs. pose proof (uniform_pos N 0%nat HN) as P. unfold uniform in P. lra.
    + setoid_rewrite Qmult_1_r. exact Hstat.
  - intros Hcol j Hj. unfold uniform. rewrite fold_left_scalar.
    specialize (Hcol j Hj). unfold col_sum in Hcol. rewrite Hcol. ring.
Qed.

(* So the theorem of the file is an equivalence. *)
Theorem doubly_stochastic_iff_rows_and_keeping_the_uniform : forall (T : Mat) (N : nat),
  (N > 0)%nat ->
  (doubly_stochastic T N <-> row_stochastic T N /\ is_stationary (uniform N) T N).
Proof.
  intros T N HN. unfold doubly_stochastic.
  pose proof (keeping_the_uniform_is_exactly_column_sums_one T N HN) as E. tauto.
Qed.

(* The two premises do not replace each other.  The rows without the uniform: *)
Theorem T_asym_does_not_keep_the_uniform : ~ is_stationary (uniform 2) T_asym 2.
Proof.
  intro H. apply T_asym_not_col_stochastic.
  apply (keeping_the_uniform_is_exactly_column_sums_one T_asym 2); [ lia | exact H ].
Qed.

(* The uniform without the rows: the transpose of T_asym. *)
Definition T_asym_t (i j : nat) : Q := T_asym j i.

Theorem keeping_the_uniform_does_not_give_the_rows :
  is_stationary (uniform 2) T_asym_t 2 /\ ~ row_stochastic T_asym_t 2.
Proof.
  split.
  - apply (keeping_the_uniform_is_exactly_column_sums_one T_asym_t 2); [ lia | ].
    intros j Hj. unfold col_sum, T_asym_t, T_asym. simpl.
    destruct j as [|[|n]]; simpl; try ring; lia.
  - intro H. specialize (H 0%nat ltac:(lia)).
    unfold row_sum, T_asym_t, T_asym in H. simpl in H. lra.
Qed.

(* ======================================================================= *)
(*  CLOSING NOTE: WHAT THE FORMULAS OF THIS FILE HOLD                      *)
(* ======================================================================= *)

(* (Audit of foundation, second reading, step 51, December 2026.)
   1. The theorem.  L1_doubly_stochastic: if the uniform distribution is stationary for T
      (N > 0), the column sums are 1.  The premise row_stochastic is not read by the proof.
      L1_implies_DS puts the row premise into the conclusion.
   2. Exactly (keeping_the_uniform_is_exactly_column_sums_one): for N > 0 the uniform
      distribution is stationary if and only if the column sums are 1.  So a matrix is doubly
      stochastic if and only if its rows sum to 1 and it keeps the uniform distribution
      (doubly_stochastic_iff_rows_and_keeping_the_uniform).
   3. The two premises do not replace each other.  T_asym has row sums 1 and does not keep the
      uniform distribution (T_asym_not_col_stochastic, T_asym_does_not_keep_the_uniform); its
      transpose keeps the uniform distribution and has row sums 12/10 and 8/10
      (keeping_the_uniform_does_not_give_the_rows).
   4. The examples.  T_2x2 and T_3x3 are doubly stochastic, each shown twice: directly and by
      the theorem.  T_sym a is doubly stochastic for every a.  L1_doubly_stochastic_2 and
      L1_doubly_stochastic_3 are the theorem at N = 2 and N = 3.
   5. The reading: L1, no site privileged, gives the stationarity of the uniform distribution.
      That step is in no formula of this file: the stationarity is the premise.  Neighbours:
      equal weights with total one are 1/N, under a premise read there as L4,
      EquipartitionFromL4.equipartition_of_undistinguished; the 2x2 case,
      ConnectionClosesGap.a_row_stochastic_2x2_table_that_keeps_the_uniform_is_doubly_stochastic (removed on 2027-01-01);
      the table of the fork passes through this theorem in DoublyStochasticForkBridge.v.
   PRICE: all 27 statements are closed under the global context. *)
