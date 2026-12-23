(** * HydrogenSO4.v -- Dimension counts named after the SO(4) symmetry of hydrogen
    Elements: so4_dim, degeneracy, angular decomposition
    Roles:    6 = 3 + 3 as numbers; no groups and no embedding of groups are given
    Rules:    N(N-1)/2 = 6 at N=4; n² = Σ(2l+1), l=0..n-1, checked at n = 1, 2, 3
    Status:   Stdlib
    STATUS: 16 Qed, 0 Admitted, 0 new axioms
    Author: Horsocrates | Date: March 2026
*)

From Stdlib Require Import QArith Qabs Lia ZArith.
From Stdlib Require Import Lqa.

Open Scope Q_scope.

(* ================================================================== *)
(*  SO(4) DIMENSION                                                    *)
(* ================================================================== *)

(** dim SO(N) = N(N-1)/2 *)
Definition so_dim (N : nat) : nat := (N * (N - 1) / 2)%nat.

Lemma so3_dim : so_dim 3 = 3%nat.
Proof. reflexivity. Qed.

Lemma so4_dim : so_dim 4 = 6%nat.
Proof. reflexivity. Qed.

(** As numbers: 6 = 3 + 3 (read: angular momentum + Runge-Lenz); generators are not constructed here *)
Lemma so4_generators : so_dim 4 = (so_dim 3 + so_dim 3)%nat.
Proof. reflexivity. Qed.

(* ================================================================== *)
(*  DEGENERACY: n²                                                     *)
(* ================================================================== *)

(** Hydrogen degeneracy for principal quantum number n *)
Definition degeneracy (n : nat) : nat := (n * n)%nat.

Lemma deg_1 : degeneracy 1 = 1%nat.
Proof. reflexivity. Qed.

Lemma deg_2 : degeneracy 2 = 4%nat.
Proof. reflexivity. Qed.

Lemma deg_3 : degeneracy 3 = 9%nat.
Proof. reflexivity. Qed.

(* ================================================================== *)
(*  ANGULAR DECOMPOSITION: n² = Σ (2l+1), l=0..n-1                    *)
(* ================================================================== *)

(** Sum of (2l+1) for l = 0 to n-1 *)
Fixpoint angular_sum (n : nat) : nat :=
  match n with
  | O => 0%nat
  | S k => (angular_sum k + (2 * k + 1))%nat
  end.

Lemma angular_sum_1 : angular_sum 1 = 1%nat.
Proof. reflexivity. Qed.

Lemma angular_sum_2 : angular_sum 2 = 4%nat.
Proof. reflexivity. Qed.

Lemma angular_sum_3 : angular_sum 3 = 9%nat.
Proof. reflexivity. Qed.

(** The identity angular_sum n = n² is checked at n = 1, 2, 3 only *)
Lemma angular_is_degeneracy_1 : angular_sum 1 = degeneracy 1.
Proof. reflexivity. Qed.

Lemma angular_is_degeneracy_2 : angular_sum 2 = degeneracy 2.
Proof. reflexivity. Qed.

Lemma angular_is_degeneracy_3 : angular_sum 3 = degeneracy 3.
Proof. reflexivity. Qed.

(** 1+3+5 = 9 decomposition *)
Lemma angular_decomp_3 : angular_sum 3 = (1 + 3 + 5)%nat.
Proof. reflexivity. Qed.

(** Dimension 2l+1 of the SO(3) irreducible representation l, set by definition *)
Definition so3_irrep_dim (l : nat) : nat := (2 * l + 1)%nat.

Lemma so3_irrep_0 : so3_irrep_dim 0 = 1%nat.
Proof. reflexivity. Qed.

Lemma so3_irrep_1 : so3_irrep_dim 1 = 3%nat.
Proof. reflexivity. Qed.

Lemma so3_irrep_2 : so3_irrep_dim 2 = 5%nat.
Proof. reflexivity. Qed.
