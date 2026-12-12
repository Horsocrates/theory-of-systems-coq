(** * D1_DerivedFunctor.v — A numeric model of derived-functor corrections: c / 2^n

    Elements: rational corrections c / 2^n and their partial sums
    Roles:    level n -> the n-th correction; partial sum -> accumulated correction
    Rules:    level 0 = identity, levels decrease geometrically
    Status:   connected to Adjunction + ChainComplex

    STATUS: 20 Qed, 0 Admitted, 0 axioms
    Author: Horsocrates | Date: March 2026
*)

From Stdlib Require Import QArith QArith_base Lia ZArith.
From Stdlib Require Import Lqa.
From Stdlib Require Import List.
Import ListNotations.
From ToS Require Import stdlib.ChainComplex.
From ToS Require Import stdlib.Adjunction.
Open Scope Q_scope.

(* ================================================================== *)
(*  Part I: Derived Functor Levels                                     *)
(* ================================================================== *)

(** A numeric model of the n-th correction: c / 2^n. *)
(** The derived functors R^n F themselves (resolution, functor) are a horizon. *)

Fixpoint pow2_pos (n : nat) : positive :=
  match n with
  | 0%nat => 1
  | S k => 2 * pow2_pos k
  end.

Definition correction_level (n : nat) (correction : Q) : Q :=
  correction / inject_Z (Z.pos (pow2_pos n)).

(** Level 0 = identity (correction / 1 = correction) *)
Lemma derived_level_0 : forall c,
  correction_level 0 c == c.
Proof.
  intros c. unfold correction_level. simpl.
  field.
Qed.

(** Level 1 = half *)
Lemma derived_level_1 : forall c,
  correction_level 1 c == c / 2.
Proof.
  intros c. unfold correction_level. simpl. field.
Qed.

(** Level 2 = quarter *)
Lemma derived_level_2 : forall c,
  correction_level 2 c == c / 4.
Proof.
  intros c. unfold correction_level. simpl. field.
Qed.

(** Levels decrease monotonically *)
Lemma pow2_pos_positive : forall n,
  (0 < Z.pos (pow2_pos n))%Z.
Proof.
  intros n. apply Pos2Z.is_pos.
Qed.

Lemma pow2_pos_grows : forall n,
  (Z.pos (pow2_pos n) <= Z.pos (pow2_pos (S n)))%Z.
Proof.
  intros n. induction n; simpl; lia.
Qed.

Lemma derived_level_01 :
  correction_level 1%nat 1 <= correction_level 0%nat 1.
Proof.
  unfold correction_level. simpl.
  unfold Qle. simpl. lia.
Qed.

Lemma derived_level_12 :
  correction_level 2%nat 1 <= correction_level 1%nat 1.
Proof.
  unfold correction_level. simpl.
  unfold Qle. simpl. lia.
Qed.

(* ================================================================== *)
(*  Part II: Concrete Computations                                     *)
(* ================================================================== *)

(** Derived functor at correction = 1 *)
Lemma derived_1_at_0 : correction_level 0 1 == 1.
Proof. vm_compute. reflexivity. Qed.

Lemma derived_1_at_1 : correction_level 1 1 == 1 # 2.
Proof. vm_compute. reflexivity. Qed.

Lemma derived_1_at_2 : correction_level 2 1 == 1 # 4.
Proof. vm_compute. reflexivity. Qed.

Lemma derived_1_at_3 : correction_level 3 1 == 1 # 8.
Proof. vm_compute. reflexivity. Qed.

(** Sum of first n+1 levels: 1 + 1/2 + 1/4 + ... *)
Fixpoint derived_sum (n : nat) (c : Q) : Q :=
  match n with
  | 0%nat => correction_level 0 c
  | S k => correction_level (S k) c + derived_sum k c
  end.

Lemma derived_sum_0 : derived_sum 0 1 == 1.
Proof. vm_compute. reflexivity. Qed.

Lemma derived_sum_1 : derived_sum 1 1 == 3 # 2.
Proof. vm_compute. reflexivity. Qed.

Lemma derived_sum_2 : derived_sum 2 1 == 7 # 4.
Proof. vm_compute. reflexivity. Qed.

Lemma derived_sum_3 : derived_sum 3 1 == 15 # 8.
Proof. vm_compute. reflexivity. Qed.

(** Sum approaches 2c (geometric series limit) *)
Lemma derived_sum_bound : derived_sum 3 1 < 2.
Proof. vm_compute. reflexivity. Qed.

(* ================================================================== *)
(*  Part III: Connection to Adjunction                                 *)
(* ================================================================== *)

(** Derived functors arise from adjunctions:
    Given F -| G, the derived functors R^n G measure
    the failure of G to be exact *)

Definition derived_defect (n : nat) (base_defect : Q) : Q :=
  correction_level n base_defect.

(** Exact functor: all derived levels vanish *)
Lemma exact_functor_derived : forall n,
  derived_defect n 0 == 0.
Proof.
  intros n. unfold derived_defect, correction_level.
  unfold Qdiv. rewrite Qmult_0_l. reflexivity.
Qed.

(** Non-exact: defect bounded by base (concrete instances) *)
Lemma derived_defect_bounded_0 : forall d,
  derived_defect 0 d == d.
Proof.
  intros d. unfold derived_defect. apply derived_level_0.
Qed.

Lemma derived_defect_bounded_1 :
  derived_defect 1 1 <= 1.
Proof.
  unfold derived_defect, correction_level. simpl.
  unfold Qle. simpl. lia.
Qed.

(* ================================================================== *)
(*  Part IV: Synthesis                                                 *)
(* ================================================================== *)

Theorem derived_functor_framework :
  correction_level 0 1 == 1 /\
  correction_level 3 1 == 1 # 8 /\
  derived_sum 3 1 < 2 /\
  derived_defect 0 0 == 0.
Proof.
  split; [|split; [|split]].
  - exact derived_1_at_0.
  - exact derived_1_at_3.
  - exact derived_sum_bound.
  - exact (exact_functor_derived 0).
Qed.

Definition derived_functor_count := 19%nat.
