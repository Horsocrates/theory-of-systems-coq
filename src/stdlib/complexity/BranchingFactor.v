(** * BranchingFactor.v — Multiplicative vs Additive Branching as ToS System

    Theory of Systems — P vs NP Complexity Insights

    Elements: multiplicative cost (b^n), additive cost (c*m), IVT cost (n)
    Roles:    b^n and c*m are compared at single points;
              ivt_cost n := n by definition, no search is modelled
    Rules:    b^n does not decrease in n for b >= 1, c*m does not decrease in m;
              that b^n > c*n for all large n is not proved here
    Status:   multiplicative_dominant | additive_efficient | ivt_bridge

    STATUS: 13 Qed, 0 Admitted, 0 axioms
    Author: Horsocrates | Date: March 2026
*)

From Stdlib Require Import PeanoNat.
From Stdlib Require Import Lia.

(** Multiplicative cost: b^n — branching factor b, depth n *)
Definition multiplicative_cost (b n : nat) : nat := Nat.pow b n.

(** Additive cost: c * m — coefficient c, size m *)
Definition additive_cost (c m : nat) : nat := c * m.

(** ivt_cost n := n, read as the number of bisection steps; no search is modelled *)
Definition ivt_cost (n : nat) : nat := n.

(* ===== Concrete computations ===== *)

Lemma mult_cost_2_10 : multiplicative_cost 2 10 = 1024.
Proof. vm_compute. reflexivity. Qed.

Lemma add_cost_15_10 : additive_cost 15 10 = 150.
Proof. vm_compute. reflexivity. Qed.

(** Product (exponential) dominates sum (linear) *)
Lemma product_dominates : multiplicative_cost 2 10 > additive_cost 15 10.
Proof. vm_compute. lia. Qed.

(** IVT as bridge: log2(1024) = 10 steps instead of 1024 *)
Lemma ivt_cost_10_lt_1024 : ivt_cost 10 < multiplicative_cost 2 10.
Proof. vm_compute. lia. Qed.

(** Nat.log2 1024 = 10; ivt_cost does not occur in this lemma *)
Lemma ivt_matches_log : Nat.log2 1024 = 10.
Proof. vm_compute. reflexivity. Qed.

(** Branching factor 3 *)
Lemma mult_cost_3_5 : multiplicative_cost 3 5 = 243.
Proof. vm_compute. reflexivity. Qed.

(** Base case *)
Lemma mult_base : forall b, multiplicative_cost b 0 = 1.
Proof. intros. unfold multiplicative_cost. simpl. reflexivity. Qed.

(** Additive zero *)
Lemma add_zero : forall c, additive_cost c 0 = 0.
Proof. intros. unfold additive_cost. lia. Qed.

(** Multiplicative is monotone in depth *)
Lemma mult_mono_depth : forall b n,
  1 <= b -> multiplicative_cost b n <= multiplicative_cost b (S n).
Proof.
  intros. unfold multiplicative_cost. simpl.
  assert (1 <= Nat.pow b n).
  { induction n; simpl; nia. }
  nia.
Qed.

(** Additive is monotone in size *)
Lemma add_mono_size : forall c m,
  additive_cost c m <= additive_cost c (S m).
Proof. intros. unfold additive_cost. lia. Qed.

(** At n = 10 the difference 1024 - 150 is above 800 *)
Lemma mult_minus_add_at_10_gt_800 :
  multiplicative_cost 2 10 - additive_cost 15 10 > 800.
Proof. vm_compute. lia. Qed.

(** Two values: ivt_cost (Nat.log2 1024) = 10 and 2^10 = 1024 *)
Lemma ivt_cost_log2_1024_is_10 :
  ivt_cost (Nat.log2 1024) = 10 /\ multiplicative_cost 2 10 = 1024.
Proof. vm_compute. split; reflexivity. Qed.

(** 2^5 > 3*5 and 2^8 > 3*8; computational hardness is not defined in this file *)
Theorem pow2_gt_3n_at_5_and_8 :
  multiplicative_cost 2 5 > additive_cost 3 5 /\
  multiplicative_cost 2 8 > additive_cost 3 8.
Proof. vm_compute. lia. Qed.
