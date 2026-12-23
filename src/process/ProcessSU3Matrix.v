(** * ProcessSU3Matrix.v -- 3x3 Rational Matrix Arithmetic for SU(3)
    Theory of Systems - Phase 55: SU(3) from 3x3 Matrix E/R/R

    Elements: mat_mul_3, mat_trace_3, mat_det_3, gauge_conjugate_3
    Roles:    3x3 matrix algebra for color gauge theory
    Rules:    Tr(AB) = Tr(BA), Tr(PRP inv) = Tr(R) for one permutation P, det(I) = 1
    Status:   complete

    Extends non-abelian gauge from 2x2 (SU(2), Phase 32) to 3x3 (SU(3)).
    Uses existing QMatrix type (generic: QMatrix n = nat -> nat -> Q).
    Explicit 3x3 operations for efficiency and vm_compute.

    STATUS: 18 Qed, 0 Admitted, 0 axioms
    Author: Horsocrates | Date: March 2026
*)

From Stdlib Require Import QArith QArith.Qabs Lia ZArith.
From Stdlib Require Import Lqa.

Open Scope Q_scope.

From ToS Require Import process.ProcessCore.
From ToS Require Import process.ProcessNonAbelianERR.

(* ================================================================== *)
(*  Part I: 3x3 Matrix Operations  (~10 lemmas)                      *)
(* ================================================================== *)

(** 3x3 matrix multiplication *)
Definition mat_mul_3 (A B : QMatrix 3) : QMatrix 3 :=
  fun i j =>
    A i 0%nat * B 0%nat j + A i 1%nat * B 1%nat j + A i 2%nat * B 2%nat j.

(** 3x3 identity *)
Definition mat_id_3 : QMatrix 3 :=
  fun i j => if Nat.eqb i j then 1 else 0.

(** 3x3 trace *)
Definition mat_trace_3 (A : QMatrix 3) : Q :=
  A 0%nat 0%nat + A 1%nat 1%nat + A 2%nat 2%nat.

(** 3x3 determinant (cofactor expansion along row 0) *)
Definition mat_det_3 (A : QMatrix 3) : Q :=
  A 0%nat 0%nat * (A 1%nat 1%nat * A 2%nat 2%nat - A 1%nat 2%nat * A 2%nat 1%nat)
  - A 0%nat 1%nat * (A 1%nat 0%nat * A 2%nat 2%nat - A 1%nat 2%nat * A 2%nat 0%nat)
  + A 0%nat 2%nat * (A 1%nat 0%nat * A 2%nat 1%nat - A 1%nat 1%nat * A 2%nat 0%nat).

(** Identity: trace = 3 *)
Lemma trace_id_3 : mat_trace_3 mat_id_3 == 3.
Proof. vm_compute. reflexivity. Qed.

(** Identity: det = 1 *)
Lemma det_id_3 : mat_det_3 mat_id_3 == 1.
Proof. vm_compute. reflexivity. Qed.

(** Left identity for multiplication *)
Lemma mat_mul_3_id_left : forall (A : QMatrix 3) i j,
  (i < 3)%nat -> (j < 3)%nat ->
  mat_mul_3 mat_id_3 A i j == A i j.
Proof.
  intros A i j Hi Hj.
  unfold mat_mul_3, mat_id_3.
  destruct i as [|[|[|i']]]; try lia;
  destruct j as [|[|[|j']]]; try lia; simpl; ring.
Qed.

(** Right identity for multiplication *)
Lemma mat_mul_3_id_right : forall (A : QMatrix 3) i j,
  (i < 3)%nat -> (j < 3)%nat ->
  mat_mul_3 A mat_id_3 i j == A i j.
Proof.
  intros A i j Hi Hj.
  unfold mat_mul_3, mat_id_3.
  destruct i as [|[|[|i']]]; try lia;
  destruct j as [|[|[|j']]]; try lia; simpl; ring.
Qed.

(** Trace cyclicity: Tr(AB) = Tr(BA) for 3x3 *)
Theorem trace_cyclic_3 : forall (A B : QMatrix 3),
  mat_trace_3 (mat_mul_3 A B) == mat_trace_3 (mat_mul_3 B A).
Proof.
  intros A B.
  unfold mat_trace_3, mat_mul_3.
  ring.
Qed.

(** Concrete test matrices *)
Definition test_A3 : QMatrix 3 := fun i j =>
  match i, j with
  | 0%nat, 0%nat => 1 | 0%nat, 1%nat => 2 | 0%nat, 2%nat => 0
  | 1%nat, 0%nat => 0 | 1%nat, 1%nat => 1 | 1%nat, 2%nat => 3
  | 2%nat, 0%nat => 1 | 2%nat, 1%nat => 0 | 2%nat, 2%nat => 1
  | _, _ => 0
  end.

Definition test_B3 : QMatrix 3 := fun i j =>
  match i, j with
  | 0%nat, 0%nat => 1 | 0%nat, 1%nat => 0 | 0%nat, 2%nat => 1
  | 1%nat, 0%nat => 2 | 1%nat, 1%nat => 1 | 1%nat, 2%nat => 0
  | 2%nat, 0%nat => 0 | 2%nat, 1%nat => 1 | 2%nat, 2%nat => 2
  | _, _ => 0
  end.

Lemma test_trace_cyclic_3 :
  mat_trace_3 (mat_mul_3 test_A3 test_B3) ==
  mat_trace_3 (mat_mul_3 test_B3 test_A3).
Proof.
  vm_compute. reflexivity.
Qed.

(** Associativity of 3x3 multiplication *)
Lemma mat_mul_3_assoc : forall (A B C : QMatrix 3) i j,
  (i < 3)%nat -> (j < 3)%nat ->
  mat_mul_3 (mat_mul_3 A B) C i j == mat_mul_3 A (mat_mul_3 B C) i j.
Proof.
  intros A B C i j Hi Hj.
  unfold mat_mul_3.
  destruct i as [|[|[|i']]]; try lia;
  destruct j as [|[|[|j']]]; try lia; ring.
Qed.

(* ================================================================== *)
(*  Part II: Determinant Properties  (~8 lemmas)                     *)
(* ================================================================== *)

(** det of test matrices *)
Lemma det_test_A3 : mat_det_3 test_A3 == 7.
Proof. vm_compute. reflexivity. Qed.

Lemma det_test_B3 : mat_det_3 test_B3 == 4.
Proof. vm_compute. reflexivity. Qed.

Lemma det_product_test :
  mat_det_3 (mat_mul_3 test_A3 test_B3) ==
  mat_det_3 test_A3 * mat_det_3 test_B3.
Proof. vm_compute. reflexivity. Qed.

(** One of the two SU(3) conditions: det(U) = 1; unitarity is not required here *)
Definition has_det_one_3 (U : QMatrix 3) : Prop :=
  mat_det_3 U == 1.

(** Identity is in SU(3) *)
Lemma id_is_su3 : has_det_one_3 mat_id_3.
Proof. unfold has_det_one_3. exact det_id_3. Qed.

(** Cyclic permutation matrix (0->1->2->0) *)
Definition perm_cycle : QMatrix 3 := fun i j =>
  match i, j with
  | 0%nat, 1%nat => 1 | 1%nat, 2%nat => 1 | 2%nat, 0%nat => 1 | _, _ => 0
  end.

(** Permutation is in SU(3) *)
Lemma perm_is_su3 : has_det_one_3 perm_cycle.
Proof.
  unfold has_det_one_3. vm_compute. reflexivity.
Qed.

(** det multiplicativity check: det(A)*det(B) = 7*4 = 28 *)
Lemma det_multiplicative_check :
  mat_det_3 test_A3 * mat_det_3 test_B3 == 28.
Proof. vm_compute. reflexivity. Qed.

(* ================================================================== *)
(*  Part III: 3x3 Gauge Conjugation  (~7 lemmas)                     *)
(* ================================================================== *)

(** Gauge conjugation: G * R * Ginv *)
Definition gauge_conjugate_3 (G R Ginv : QMatrix 3) : QMatrix 3 :=
  mat_mul_3 (mat_mul_3 G R) Ginv.

(** Inverse of permutation *)
Definition perm_inv : QMatrix 3 := fun i j =>
  match i, j with
  | 0%nat, 2%nat => 1 | 1%nat, 0%nat => 1 | 2%nat, 1%nat => 1 | _, _ => 0
  end.

(** perm * perm_inv = I *)
Lemma perm_inv_correct : forall i j,
  (i < 3)%nat -> (j < 3)%nat ->
  mat_mul_3 perm_cycle perm_inv i j == mat_id_3 i j.
Proof.
  intros i j Hi Hj.
  unfold mat_mul_3, perm_cycle, perm_inv, mat_id_3.
  destruct i as [|[|[|i']]]; try lia;
  destruct j as [|[|[|j']]]; try lia; simpl; ring.
Qed.

(** perm_inv * perm_cycle = I *)
Lemma perm_inv_correct_rev : forall i j,
  (i < 3)%nat -> (j < 3)%nat ->
  mat_mul_3 perm_inv perm_cycle i j == mat_id_3 i j.
Proof.
  intros i j Hi Hj.
  unfold mat_mul_3, perm_cycle, perm_inv, mat_id_3.
  destruct i as [|[|[|i']]]; try lia;
  destruct j as [|[|[|j']]]; try lia; simpl; ring.
Qed.

(** Gauge invariance: Tr(perm * R * perm_inv) = Tr(R) for any R *)
Theorem trace_gauge_invariant_3 : forall (R : QMatrix 3),
  mat_trace_3 (gauge_conjugate_3 perm_cycle R perm_inv) == mat_trace_3 R.
Proof.
  intros R.
  unfold gauge_conjugate_3, mat_trace_3, mat_mul_3, perm_cycle, perm_inv.
  ring.
Qed.

(** Concrete gauge invariance with test_A3 *)
Lemma gauge_inv_concrete :
  mat_trace_3 (gauge_conjugate_3 perm_cycle test_A3 perm_inv) ==
  mat_trace_3 test_A3.
Proof. apply trace_gauge_invariant_3. Qed.

Theorem phase_55a_complete :
  (* Stated: Tr(I) = 3. Other results of the file: *)
  (* trace cyclicity Tr(AB) = Tr(BA) for 3x3; *)
  (* Tr(P R Pinv) = Tr(R) for every R and one permutation P; *)
  (* determinant: det(I)=1, det(perm)=1; *)
  (* associativity of 3x3 multiplication *)
  mat_trace_3 mat_id_3 == 3.
Proof. apply trace_id_3. Qed.
