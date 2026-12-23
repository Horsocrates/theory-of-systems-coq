(** * H1_LatticeDirac.v — Dirac Operator on Lattice

    Elements: matrices dirac_1d_2 and dirac_1d_3, two numbers named index
    Roles:    the matrices are antisymmetric differences; kernels are not defined
    Rules:    entries are computed; the index numbers 0 and 1 are set by definition
    Status:   connected to ChainComplex (QMat)

    STATUS: 12 Qed, 0 Admitted, 0 axioms
    Author: Horsocrates | Date: March 2026
*)

From Stdlib Require Import QArith QArith_base Lia ZArith.
From Stdlib Require Import Lqa.
From Stdlib Require Import List.
Import ListNotations.
From ToS Require Import stdlib.ChainComplex.
Open Scope Q_scope.

(* ================================================================== *)
(*  Part I: 1D Lattice Dirac Operator                                  *)
(* ================================================================== *)

(** Central difference without the factor 1/2: D_{ij} = delta_{j,i+1} - delta_{j,i-1}.
    For K=2 the open chain is taken: D = [[0, 1], [-1, 0]];
    with periodic BC the two terms cancel at K=2 (counted by hand, not a theorem). *)

Definition dirac_1d_2 : QMat :=
  [[0; 1]; [-(1); 0]].

(** For K=3: antisymmetric nearest-neighbor *)
Definition dirac_1d_3 : QMat :=
  [[0; 1; -(1)]; [-(1); 0; 1]; [1; -(1); 0]].

(** Antisymmetry is checked entry by entry, off the diagonal *)
(** Check: D(0,1) = 1, D(1,0) = -1 *)
Lemma dirac_2_antisym_01 :
  mat_entry dirac_1d_2 0 1 == -(mat_entry dirac_1d_2 1 0).
Proof. vm_compute. reflexivity. Qed.

Lemma dirac_3_antisym_01 :
  mat_entry dirac_1d_3 0 1 == -(mat_entry dirac_1d_3 1 0).
Proof. vm_compute. reflexivity. Qed.

Lemma dirac_3_antisym_02 :
  mat_entry dirac_1d_3 0 2 == -(mat_entry dirac_1d_3 2 0).
Proof. vm_compute. reflexivity. Qed.

Lemma dirac_3_antisym_12 :
  mat_entry dirac_1d_3 1 2 == -(mat_entry dirac_1d_3 2 1).
Proof. vm_compute. reflexivity. Qed.

(* ================================================================== *)
(*  Part II: D^2 and Laplacian                                         *)
(* ================================================================== *)

(** The relation of D^2 to the Laplacian on the lattice is not proved here *)
(** For K=2 the entries (0,0), (0,1), (1,1) of D^2 are -1, 0, -1 *)

Lemma dirac2_2x2_00 :
  mat_mul_entry dirac_1d_2 dirac_1d_2 0 0 == -(1).
Proof. vm_compute. reflexivity. Qed.

Lemma dirac2_2x2_01 :
  mat_mul_entry dirac_1d_2 dirac_1d_2 0 1 == 0.
Proof. vm_compute. reflexivity. Qed.

Lemma dirac2_2x2_11 :
  mat_mul_entry dirac_1d_2 dirac_1d_2 1 1 == -(1).
Proof. vm_compute. reflexivity. Qed.

(** The same three entries of D^2 together; the entry (1,0) is not checked *)
Lemma dirac2_is_neg_identity :
  mat_mul_entry dirac_1d_2 dirac_1d_2 0 0 == -(1) /\
  mat_mul_entry dirac_1d_2 dirac_1d_2 0 1 == 0 /\
  mat_mul_entry dirac_1d_2 dirac_1d_2 1 1 == -(1).
Proof.
  split; [|split].
  - exact dirac2_2x2_00.
  - exact dirac2_2x2_01.
  - exact dirac2_2x2_11.
Qed.

(* ================================================================== *)
(*  Part III: Index Computation                                        *)
(* ================================================================== *)

(** The number below is named an index and is set by definition.
    The blocks D+ and D- and their kernels are not defined in this file;
    no relation to dim(ker D+) - dim(ker D-) is proved here *)

(** The constant 0 for every K, read as the index of the 1D periodic lattice *)
Definition dirac_index_1d (K : nat) : Z := 0%Z.

Lemma index_1d_2 : dirac_index_1d 2 = 0%Z.
Proof. reflexivity. Qed.

Lemma index_1d_3 : dirac_index_1d 3 = 0%Z.
Proof. reflexivity. Qed.

(** The constant 1, read as the index of an interval with boundary;
    intervals and zero modes are not defined here *)
Definition dirac_index_interval : Z := 1%Z.

Lemma index_interval_nonzero : (dirac_index_interval <> 0)%Z.
Proof. unfold dirac_index_interval. lia. Qed.

(* ================================================================== *)
(*  Part IV: Synthesis                                                 *)
(* ================================================================== *)

Theorem lattice_dirac_framework :
  mat_entry dirac_1d_2 0 1 == -(mat_entry dirac_1d_2 1 0) /\
  mat_mul_entry dirac_1d_2 dirac_1d_2 0 0 == -(1) /\
  dirac_index_1d 2 = 0%Z /\
  (dirac_index_interval <> 0)%Z.
Proof.
  split; [|split; [|split]].
  - exact dirac_2_antisym_01.
  - exact dirac2_2x2_00.
  - exact index_1d_2.
  - exact index_interval_nonzero.
Qed.

Definition lattice_dirac_count := 15%nat.
