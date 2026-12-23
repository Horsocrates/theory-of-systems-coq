(** * SolutionClustering.v — Hamming distance, ball volume and two typed-in success rates

    Theory of Systems — P vs NP Complexity Insights

    Elements: Hamming distance, ball volume, near/far success rates
    Roles:    near_success_rate → 92/100, far_success_rate → 47/100 (no source named)
    Rules:    values and comparisons of the formulas at concrete lengths
    Status:   clustered | scattered

    Connection: clustering of SAT solutions in Hamming balls is the intended reading;
    solutions, search procedures and their success are not defined here
    (horizon).

    STATUS: 16 Qed, 0 Admitted, 0 axioms
    Author: Horsocrates | Date: March 2026
*)

From Stdlib Require Import PeanoNat.
From Stdlib Require Import Lia.
From Stdlib Require Import QArith.
From Stdlib Require Import Lqa.
From Stdlib Require Import List.
From Stdlib Require Import Bool.
Import ListNotations.

(** Hamming distance between two bit strings *)
Fixpoint hamming (xs ys : list bool) : nat :=
  match xs, ys with
  | nil, nil => O
  | x :: xs', y :: ys' =>
    (if Bool.eqb x y then O else S O) + hamming xs' ys'
  | _, _ => O
  end.

(** Ball volume for radius R=2 in {0,1}^n: 1 + n + n*(n-1)/2 *)
Definition ball_volume (n : nat) : nat :=
  1 + n + (n * (n - 1)) / 2.

(* ===== Hamming distance properties (nat scope) ===== *)

Lemma hamming_same : hamming [true; false; true] [true; false; true] = 0%nat.
Proof. vm_compute. reflexivity. Qed.

Lemma hamming_one_flip : hamming [true; false; true] [false; false; true] = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Lemma hamming_all_diff : hamming [true; true; true] [false; false; false] = 3%nat.
Proof. vm_compute. reflexivity. Qed.

Lemma hamming_nil : hamming [] [] = 0%nat.
Proof. reflexivity. Qed.

(* ===== Ball volume (nat scope) ===== *)

Lemma volume_n4 : ball_volume 4 = 11%nat.
Proof. vm_compute. reflexivity. Qed.

Lemma volume_n8 : ball_volume 8 = 37%nat.
Proof. vm_compute. reflexivity. Qed.

Lemma volume_n16 : ball_volume 16 = 137%nat.
Proof. vm_compute. reflexivity. Qed.

(** The volume at length 8 is below the volume at length 16 *)
Lemma volume_grows : (ball_volume 8 < ball_volume 16)%nat.
Proof. vm_compute. lia. Qed.

(** Volume fraction: ball_volume / 2^n shows how much of space is covered *)
Lemma volume_fraction_small :
  (ball_volume 16 < Nat.pow 2 16)%nat.
Proof.
  rewrite volume_n16. apply Nat.lt_le_trans with (Nat.pow 2 8).
  - vm_compute. lia.
  - apply Nat.pow_le_mono_r; lia.
Qed.

(** Hamming distance is symmetric (concrete example) *)
Lemma hamming_sym_example :
  hamming [true; false] [false; true] = hamming [false; true] [true; false].
Proof. vm_compute. reflexivity. Qed.

(* ===== Q-valued properties ===== *)

Open Scope Q_scope.

(** The number n/2, named the expected distance of random strings; no average is computed *)
Definition expected_random_distance (n : nat) : Q :=
  inject_Z (Z.of_nat n) / 2.

(** Near-solution success rate (within Hamming ball): a typed-in number, no source named *)
Definition near_success_rate : Q := 92 # 100.

(** Far-solution success rate (outside Hamming ball): a typed-in number, no source named *)
Definition far_success_rate : Q := 47 # 100.

Lemma near_beats_far : near_success_rate > far_success_rate.
Proof. unfold near_success_rate, far_success_rate. lra. Qed.

Lemma near_above_90 : near_success_rate > 90 # 100.
Proof. unfold near_success_rate. lra. Qed.

Lemma far_below_50 : far_success_rate < 50 # 100.
Proof. unfold far_success_rate. lra. Qed.

(** Near-far gap *)
Lemma near_far_gap : near_success_rate - far_success_rate == 45 # 100.
Proof. unfold near_success_rate, far_success_rate. lra. Qed.

(** Expected random distance for n=8 is 4 *)
Lemma expected_dist_8 : expected_random_distance 8 == 4.
Proof. unfold expected_random_distance. vm_compute. reflexivity. Qed.

(** E/R/R: the comparison of the two rates and the volume 37 < 2^8, gathered together *)
Theorem clustering_enables_search :
  near_success_rate > far_success_rate /\
  ball_volume 8 = 37%nat /\
  (ball_volume 8 < Nat.pow 2 8)%nat.
Proof.
  split; [| split].
  - unfold near_success_rate, far_success_rate. lra.
  - vm_compute. reflexivity.
  - vm_compute. lia.
Qed.
