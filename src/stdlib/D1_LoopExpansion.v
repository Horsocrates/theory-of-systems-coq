(** * D1_LoopExpansion.v — The numbers g^n/n!, named after the loop expansion

    Elements: the number n, the rational number g, factorial
    Roles:    loop_correction n g = term n of the exponential series in g
    Rules:    loop_correction(n,g) = g^n / n!; at g = 1/10 it decreases for n = 1, 2, 3
    Status:   a link to loop diagrams and to the adjunction is a horizon

    STATUS: 13 Qed, 0 Admitted, 0 axioms
    Author: Horsocrates | Date: March 2026
*)

From Stdlib Require Import QArith QArith_base Lia ZArith.
From Stdlib Require Import Lqa.
From Stdlib Require Import List.
Import ListNotations.
From ToS Require Import stdlib.D1_DerivedFunctor.
Open Scope Q_scope.

(* ================================================================== *)
(*  Part I: Factorial and Loop Corrections                             *)
(* ================================================================== *)

Fixpoint fact (n : nat) : nat :=
  match n with
  | 0%nat => 1%nat
  | S k => (S k * fact k)%nat
  end.

Lemma fact_pos : forall n, (0 < fact n)%nat.
Proof.
  induction n; simpl; lia.
Qed.

Fixpoint Qpow (q : Q) (n : nat) : Q :=
  match n with
  | 0%nat => 1
  | S k => q * Qpow q k
  end.

(** Loop correction: g^n / n! *)
Definition loop_correction (n : nat) (coupling : Q) : Q :=
  Qpow coupling n / inject_Z (Z.of_nat (fact n)).

(** Term 0: coupling^0 / 0! = 1 *)
Lemma loop_tree_level : forall g,
  loop_correction 0 g == 1.
Proof.
  intros g. unfold loop_correction. simpl. field.
Qed.

(** Term 1: g *)
Lemma loop_1_loop : forall g,
  loop_correction 1 g == g.
Proof.
  intros g. unfold loop_correction. simpl. field.
Qed.

(** Term 2: g^2/2 *)
Lemma loop_2_loop : forall g,
  loop_correction 2 g == g * g / 2.
Proof.
  intros g. unfold loop_correction. simpl. field.
Qed.

(* ================================================================== *)
(*  Part II: Concrete values at small coupling                         *)
(* ================================================================== *)

(** At g = 1/10: corrections decrease rapidly *)
Lemma loop_0_at_tenth : loop_correction 0 (1 # 10) == 1.
Proof. vm_compute. reflexivity. Qed.

Lemma loop_1_at_tenth : loop_correction 1 (1 # 10) == 1 # 10.
Proof. vm_compute. reflexivity. Qed.

Lemma loop_2_at_tenth : loop_correction 2 (1 # 10) == 1 # 200.
Proof. vm_compute. reflexivity. Qed.

Lemma loop_3_at_tenth : loop_correction 3 (1 # 10) == 1 # 6000.
Proof. vm_compute. reflexivity. Qed.

(** 2-loop < 1-loop at g=1/10 *)
Lemma loop_decreasing_12 :
  loop_correction 2 (1 # 10) < loop_correction 1 (1 # 10).
Proof. vm_compute. reflexivity. Qed.

(** 3-loop < 2-loop at g=1/10 *)
Lemma loop_decreasing_23 :
  loop_correction 3 (1 # 10) < loop_correction 2 (1 # 10).
Proof. vm_compute. reflexivity. Qed.

(* ================================================================== *)
(*  Part III: Connection to derived functors                           *)
(* ================================================================== *)

(** At level 0, with c = 1, the two sequences agree: both values are 1 *)
(** A link between loop_correction and derived functors is not proved here *)
(** correction_level n c = c/2^n, loop_correction n g = g^n/n! *)

Lemma derived_vs_loop_at_0 :
  correction_level 0 1 == loop_correction 0 (1 # 10).
Proof. vm_compute. reflexivity. Qed.

(** Term 1 at g = 1/10 is at most 1/10; a geometric bound for all n is not proved here *)
Lemma term_1_at_tenth_le_tenth :
  loop_correction 1 (1 # 10) <= 1 # 10.
Proof. rewrite loop_1_loop. lra. Qed.

(* ================================================================== *)
(*  Part IV: Synthesis                                                 *)
(* ================================================================== *)

Theorem loop_expansion_framework :
  loop_correction 0 (1 # 10) == 1 /\
  loop_correction 1 (1 # 10) == 1 # 10 /\
  loop_correction 2 (1 # 10) < loop_correction 1 (1 # 10) /\
  loop_correction 3 (1 # 10) < loop_correction 2 (1 # 10).
Proof.
  split; [|split; [|split]].
  - exact loop_0_at_tenth.
  - exact loop_1_at_tenth.
  - exact loop_decreasing_12.
  - exact loop_decreasing_23.
Qed.

(* 24.12.2026: the counter loop_expansion_count := 16 was removed: it did not equal the number of statements proved in this file (13). *)
