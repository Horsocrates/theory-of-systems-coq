(** * LaplacianPiDerivation.v — Arithmetic of two approximations to π²
    Elements: Boundary conditions, discrete eigenfunctions, eigenvalue formula
    Roles:    Known background: φ(0)=φ(K+1)=0 gives φ_j(n) = sin(jnπ/(K+1))
    Rules:    Values 9 and 39/4 for λ₁·(K+1)²; the role-limit π² is not proved here
    Status:   Stdlib
    STATUS: 9 Qed, 0 Admitted, 0 new axioms
    Author: Horsocrates | Date: March 2026
*)

From Stdlib Require Import QArith.
From Stdlib Require Import Lqa.
From ToS Require Import stdlib.LaplacianDistinction.
Open Scope Q_scope.

(* ================================================================== *)
(*  BACKGROUND (known, not proved in this file)                       *)
(*  Δ²φ(n) + λφ(n) = 0, φ(0) = 0, φ(K+1) = 0                        *)
(*  Solution: φ_j(n) = sin(jnπ/(K+1))                                 *)
(*  This is where π enters: the boundary conditions on [0,K+1]        *)
(*  select the waves sin(jnπ/(K+1)).                                  *)
(* ================================================================== *)

(** A discrete eigenfunction on K=2 nodes satisfying φ(0)=0, φ(3)=0.
    The eigenfunction is φ(n) for n=0,1,2,3.
    For j=1: φ₁(n) = sin(nπ/3). Values: 0, √3/2, √3/2, 0.
    Using rational approximation: √3/2 ≈ 26/30 = 13/15 *)

Definition eigen_K2_approx (n : nat) : Q :=
  match n with
  | O => 0
  | S O => 13#15
  | S (S O) => 13#15
  | _ => 0
  end.

(** Boundary conditions satisfied *)
Lemma eigen_K2_boundary_left : eigen_K2_approx O == 0.
Proof. vm_compute. reflexivity. Qed.

Lemma eigen_K2_boundary_right : eigen_K2_approx 3%nat == 0.
Proof. vm_compute. reflexivity. Qed.

(** Symmetry of eigenfunction *)
Lemma eigen_K2_symmetric : eigen_K2_approx 1%nat == eigen_K2_approx 2%nat.
Proof. vm_compute. reflexivity. Qed.

(* ================================================================== *)
(*  EIGENVALUE FORMULA: λ_j = 2 - 2cos(jπ/(K+1))                      *)
(*  For K=2, j=1: λ₁ = 2 - 2cos(π/3) = 2 - 2·(1/2) = 1              *)
(*  For K=4, j=1: λ₁ = 2 - 2cos(π/5) = 2 - (1+√5)/2 ≈ 2 - 1.618/1  *)
(* ================================================================== *)

(** K=2: λ₁ = 2 - 2·cos(π/3) = 2 - 2·(1/2) = 1 *)
Lemma eigenvalue_K2_j1 : 2 - 2 * (1#2) == 1.
Proof. vm_compute. reflexivity. Qed.

(** K=2: λ₂ = 2 - 2·cos(2π/3) = 2 - 2·(-1/2) = 3 *)
Lemma eigenvalue_K2_j2 : 2 - 2 * (-(1#2)) == 3.
Proof. vm_compute. reflexivity. Qed.

(* ================================================================== *)
(*  ROLE-LIMIT π²: λ₁(K) · (K+1)² for growing K (not proved here)     *)
(*  λ₁ = 2(1 - cos(π/(K+1))) ≈ π²/(K+1)² for large K                *)
(*  So λ₁·(K+1)² → π²                                                *)
(* ================================================================== *)

(** K=2: λ₁·(K+1)² = 1·9 = 9 (π² ≈ 9.87) *)
Lemma pi_sq_approx_K2 : 1 * (3 * 3) == 9.
Proof. vm_compute. reflexivity. Qed.

(** K=4: λ₁ = 2 - 2cos(π/5) = 0.38197, typed in roughly as 39/100;
    39/100 · 25 = 39/4 = 9.75, while 0.38197 · 25 = 9.549 (numerical) *)
Lemma pi_sq_approx_K4 : (39#100) * 25 == 39#4.
Proof. vm_compute. reflexivity. Qed.

(** One inequality: 9 < 39/4. By the exact formula the values are
    K=2: 9.000, K=4: 9.549, role-limit π² = 9.8696... (not proved) *)
Lemma pi_sq_convergence : 9 < 39#4.
Proof. lra. Qed.

(* ================================================================== *)
(*  THE KNOWN CHAIN (background) AND FOUR ARITHMETIC FACTS            *)
(* ================================================================== *)

(** How π enters the discrete Laplacian (known, not proved here):
    1. Boundary conditions φ(0) = φ(K+1) = 0
    2. Eigenproblem Δ²φ + λφ = 0
    3. Solution space: φ_j(n) = sin(jnπ/(K+1))
    4. sin requires π by definition
    5. Eigenvalues λ_j = 2 - 2cos(jπ/(K+1))
    6. For growing K: λ₁·(K+1)² has the role-limit π²

    The theorem below checks four arithmetic facts;
    π, sin and cos do not occur in its statement. *)
Theorem pi_from_boundary_conditions :
  (* Eigenvalue at K=2 is exactly 1 *)
  (2 - 2 * (1#2) == 1) /\
  (* λ₁·(K+1)² = 9 at K=2 *)
  (1 * 9 == 9) /\
  (* One comparison: 9 < 39/4 *)
  (9 < 39#4) /\
  (* Distinction² of quadratic is constant *)
  (distinction_2 f_quadratic 1%nat == 2).
Proof.
  refine (conj _ (conj _ (conj _ _))).
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
  - lra.
  - vm_compute. reflexivity.
Qed.
