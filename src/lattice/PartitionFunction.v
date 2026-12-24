(* ========================================================================= *)
(*                     PARTITION FUNCTION                                    *)
(*           Product of shifted eigenvalues for three typed-in lists         *)
(*                                                                          *)
(*  Part of: Theory of Systems - Coq Formalization (E/R/R Framework)        *)
(*                                                                          *)
(*  Author:  Horsocrates | Version: 1.0 (E/R/R) | Date: March 2026         *)
(*                                                                          *)
(*  STATUS: 12 Qed, 0 Admitted, 0 axioms                                   *)
(*                                                                          *)
(* ========================================================================= *)
(*                                                                          *)
(*  E/R/R INTERPRETATION:                                                   *)
(*  =====================                                                   *)
(*                                                                          *)
(*  Intended triad; in the file: det(M) as a product over a list:            *)
(*                                                                          *)
(*    Elements = Laplacian eigenvalues (spectral decomposition)             *)
(*    Roles    = mass parameter m², shifted eigenvalues λ+m²               *)
(*    Rules    = det(M) = Π(λ_k + m²), zero mode ∈ spectrum                  *)
(*                                                                          *)
(*  PHYSICAL NOTE (P4):                                                     *)
(*    For a Gaussian field Z is proportional to det(M)^(-1/2), not           *)
(*    to det(M); Z itself is not defined in the file. Each eigenvalue        *)
(*    is a normal mode; λ=0 is the constant field (background remark).       *)
(*                                                                          *)
(* ========================================================================= *)

From Stdlib Require Import QArith Qabs Lia ZArith List.
From Stdlib Require Import Lqa.
Import ListNotations.
Open Scope Q_scope.

(* === Laplacian eigenvalues for small chain graphs === *)

(* Ring of 2 vertices (double link): eigenvalues; the path graph P2 has 0, 2 *)
Definition laplacian_eigs_2 : list Q := [0; 4].

(* Ring of 3 vertices: eigenvalues; the path graph P3 has 0, 1, 3 *)
Definition laplacian_eigs_3 : list Q := [0; 3; 3].

(* Ring of 4 vertices: eigenvalues *)
Definition laplacian_eigs_4 : list Q := [0; 2; 4; 2].

(* Shift eigenvalues by mass squared *)
Definition mass_matrix_eigs (eigs : list Q) (m_sq : Q) : list Q :=
  map (fun l => l + m_sq) eigs.

(* Product of a list of rationals *)
Fixpoint list_product (l : list Q) : Q :=
  match l with
  | [] => 1
  | x :: rest => x * list_product rest
  end.

(* Determinant of mass matrix = product of shifted eigenvalues *)
Definition det_mass_matrix (eigs : list Q) (m_sq : Q) : Q :=
  list_product (mass_matrix_eigs eigs m_sq).

(* === Theorems === *)

Lemma mass_eigs_2_m1 :
  mass_matrix_eigs laplacian_eigs_2 1 = [1; 5].
Proof. vm_compute. reflexivity. Qed.

Lemma mass_eigs_3_m1 :
  mass_matrix_eigs laplacian_eigs_3 1 = [1; 4; 4].
Proof. vm_compute. reflexivity. Qed.

Lemma det_chain2_m1 :
  det_mass_matrix laplacian_eigs_2 1 == 5.
Proof. vm_compute. reflexivity. Qed.

Lemma det_chain3_m1 :
  det_mass_matrix laplacian_eigs_3 1 == 16.
Proof. vm_compute. reflexivity. Qed.

Lemma det_chain4_m1 :
  det_mass_matrix laplacian_eigs_4 1 == 45.
Proof. vm_compute. reflexivity. Qed.

Lemma det_chain2_m2 :
  det_mass_matrix laplacian_eigs_2 2 == 12.
Proof. vm_compute. reflexivity. Qed.

Lemma zero_mode :
  In 0 laplacian_eigs_2.
Proof. left. reflexivity. Qed.

Lemma det_positive_m1 :
  0 < det_mass_matrix laplacian_eigs_2 1.
Proof. vm_compute. reflexivity. Qed.

Lemma det_grows_with_mass :
  det_mass_matrix laplacian_eigs_2 1 < det_mass_matrix laplacian_eigs_2 2.
Proof. vm_compute. reflexivity. Qed.

Lemma eigs_count_2 :
  length laplacian_eigs_2 = 2%nat.
Proof. reflexivity. Qed.

Lemma eigs_count_3 :
  length laplacian_eigs_3 = 3%nat.
Proof. reflexivity. Qed.

Lemma partition_synthesis :
  det_mass_matrix laplacian_eigs_2 1 == 5 /\
  det_mass_matrix laplacian_eigs_3 1 == 16 /\
  det_mass_matrix laplacian_eigs_4 1 == 45 /\
  In 0 laplacian_eigs_2 /\
  0 < det_mass_matrix laplacian_eigs_2 1 /\
  det_mass_matrix laplacian_eigs_2 1 < det_mass_matrix laplacian_eigs_2 2.
Proof.
  repeat split; try (vm_compute; reflexivity).
  left. reflexivity.
Qed.
