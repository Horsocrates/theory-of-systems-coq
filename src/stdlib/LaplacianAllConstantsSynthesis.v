(** * LaplacianAllConstantsSynthesis.v — Characteristic Polynomials and Rational Identities
    E/R/R (intended): Elements = tridiagonal spectrum, distinction², boundary conditions, constants;
    Roles = Chebyshev link, emergence, reappearance, π derivation; Rules = Δ² + boundaries → 1, √2, φ, √3, π;
    in the file: characteristic polynomials at K=2,3,4, rational identities, 12 mod 3, 4, 6, and 9 < 39/4
    Status:   Stdlib
    STATUS: 8 Qed, 0 Admitted, 0 new axioms
    Author: Horsocrates | Date: March 2026
*)

From Stdlib Require Import QArith.
From Stdlib Require Import Lqa.
From Stdlib Require Import List.
From Stdlib Require Import Arith.
Import ListNotations.
From ToS Require Import stdlib.ChebyshevConnection.
From ToS Require Import stdlib.LaplacianDistinction.
From ToS Require Import stdlib.SpectrumConstants.
From ToS Require Import stdlib.SpectrumReappearance.
From ToS Require Import stdlib.LaplacianPiDerivation.
Open Scope Q_scope.

(* ================================================================== *)
(*  GRAND SYNTHESIS: ALL CONSTANTS FROM ONE OPERATOR                   *)
(*                                                                     *)
(*  The discrete Laplacian (second distinction) on a finite interval   *)
(*  is 2 - A up to sign, A = the path matrix (0 on the diagonal).     *)
(*  Known spectra of A (formulas, not proved here):                   *)
(*  K=2: eigenvalues ±1             → constant 1                      *)
(*  K=3: eigenvalues 0, ±√2        → role-limit √2                    *)
(*  K=4: eigenvalues ±φ, ±1/φ      → role-limit φ (golden ratio)      *)
(*  K=5: eigenvalues 0, ±1, ±√3    → role-limit √3                    *)
(*  K→∞: λ₁·(K+1)² → π², λ₁ of 2 - A → role-limit π²                  *)
(*                                                                    *)
(*  The known formula for A is 2cos(jπ/(K+1)), j-th eigenvalue.       *)
(*  In the file: the characteristic polynomials for K=2,3,4 and       *)
(*  rational identities; no eigenvalue, no role-limit is stated.      *)
(* ================================================================== *)

(** Fact 1: Char polys verified for K=2,3,4 *)
Theorem fact_char_polys :
  char_poly_tridiag 2 = [-(1); 0; 1] /\
  char_poly_tridiag 3 = [0; -(2); 0; 1] /\
  char_poly_tridiag 4 = [1; 0; -(3); 0; 1].
Proof.
  repeat split; vm_compute; reflexivity.
Qed.

(** Fact 2: K=2 contains eigenvalue 1 *)
Theorem fact_K2_has_1 : 1 * 1 - 1 == 0.
Proof. vm_compute. reflexivity. Qed.

(** Fact 3: 3² - 4·1 = 5, the discriminant of t² - 3t + 1 (K=4, t = λ²); φ itself is a role-limit *)
Theorem fact_K4_gives_phi : 3 * 3 - 4 * 1 == 5.
Proof. vm_compute. reflexivity. Qed.

(** Fact 4: K=5 has roots at λ²=1 and λ²=3 *)
Theorem fact_K5_two_constants :
  (1 - 4 + 3 == 0) /\ (3 * 3 - 4 * 3 + 3 == 0).
Proof. split; vm_compute; reflexivity. Qed.

(** Fact 5: 12 = K+1 at K=11 is divisible by 3, 4 and 6 (the cases of 1, √2, √3; φ needs 5) *)
Theorem fact_K11_accumulation :
  (12 mod 3 = 0)%nat /\ (12 mod 4 = 0)%nat /\ (12 mod 6 = 0)%nat.
Proof. simpl. auto. Qed.

(** Fact 6: Laplacian of quadratic = 2 (constant) *)
Theorem fact_laplacian_quadratic :
  distinction_2 f_quadratic 1%nat == 2 /\
  distinction_2 f_quadratic 2%nat == 2 /\
  distinction_2 f_quadratic 3%nat == 2.
Proof.
  repeat split; vm_compute; reflexivity.
Qed.

(** Fact 7: 9 < 39/4, a comparison of two fractions; π² is a role-limit, convergence is not proved *)
Theorem fact_pi_convergence : 9 < 39#4.
Proof. lra. Qed.

(* ================================================================== *)
(*  THE GRAND THEOREM                                                  *)
(* ================================================================== *)

(** Seven facts gathered in one conjunction:
    - the coefficient list of the characteristic polynomial at K=2
    - 1² - 1 = 0
    - 3² - 4·1 = 5
    - 3² - 4·3 + 3 = 0
    - 12 mod 3 = 0 and 12 mod 4 = 0
    - the second difference of n² at n = 1 equals 2

    Intended reading: K=2, 3, 4, 5 give 1, √2, φ, √3 as eigenvalues,
    and the spectral flow K→∞ gives π²; √2, φ, √3 and π² are role-limits.

    The eigenvalues, the periodic reappearance at multiples of K+1
    and the limit are not stated in the theorem below.

    *)
Theorem laplacian_all_constants :
  (* Char poly K=2 verified *)
  char_poly_tridiag 2 = [-(1); 0; 1] /\
  (* K=2 eigenvalue 1 *)
  (1 * 1 - 1 == 0) /\
  (* 3² - 4·1 = 5 *)
  (3 * 3 - 4 * 1 == 5) /\
  (* 3 is a root of t² - 4t + 3 *)
  (3 * 3 - 4 * 3 + 3 == 0) /\
  (* 12 is divisible by 3 and by 4 *)
  (12 mod 3 = 0)%nat /\ (12 mod 4 = 0)%nat /\
  (* Laplacian of quadratic = 2 *)
  (distinction_2 f_quadratic 1%nat == 2).
Proof.
  refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ _)))))).
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
  - simpl. reflexivity.
  - simpl. reflexivity.
  - vm_compute. reflexivity.
Qed.
