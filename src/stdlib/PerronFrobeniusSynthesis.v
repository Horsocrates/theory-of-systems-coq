(** * PerronFrobeniusSynthesis.v -- Unifying Rayleigh + Newton eigenvalue processes
    Elements: two_routes_agree, spectral_gap_process
    Roles:    Power method and Newton method: two processes compared at steps 1 and 2
    Rules:    The distance between them is 1/6, then 2/105; a common role-limit is not proved here
    Status:   Stdlib
    STATUS: 9 Qed, 0 Admitted, 0 new axioms
    Author: Horsocrates | Date: March 2026
*)

From Stdlib Require Import QArith Qabs Lia ZArith List.
From Stdlib Require Import Lqa.
Import ListNotations.
From ToS Require Import LinearAlgebra.
From ToS Require Import CauchyReal.
From ToS Require Import physics.InnerProductSpace.
From ToS Require Import physics.QState.
From ToS Require Import physics.QObservable.
From ToS Require Import physics.Orthogonality.
From ToS Require Import physics.SpinChain.
From ToS Require Import physics.BornRule.
From ToS Require Import SeriesConvergence.
From ToS Require Import linalg.MatrixOps.
From ToS Require Import linalg.EigenvalueTheory.
From ToS Require Import linalg.PowerMethod.
From ToS Require Import stdlib.PerronFrobenius.
From ToS Require Import stdlib.CharacteristicPolynomial.
From ToS Require Import stdlib.EntropyProcess.

Open Scope Q_scope.

(* ================================================================== *)
(*  TWO ROUTES TO φ: Power method vs Newton                           *)
(* ================================================================== *)

(** Two DIFFERENT computational processes for φ (first steps only).
    - Power method (Rayleigh quotient): R_K from M^K·v₀
    - Newton's method on char poly: x_K from x₀ via p(x)/p'(x)

    Not proved here: that both approach φ, and at what rate
    (quadratic for Newton is the textbook statement). *)

(** At step 1: Rayleigh gives 3/2, Newton gives 5/3 *)
Lemma route_comparison_step_1 :
  golden_pf_process 1 == 3#2 /\
  eigenvalue_newton_process golden_mat_pf 2 1 == 5#3.
Proof.
  split.
  - exact golden_pf_step_1.
  - exact golden_newton_1.
Qed.

(** At step 2: Rayleigh gives 8/5, Newton gives 34/21 *)
Lemma route_comparison_step_2 :
  golden_pf_process 2 == 8#5 /\
  eigenvalue_newton_process golden_mat_pf 2 2 == 34#21.
Proof.
  split.
  - exact golden_pf_step_2.
  - exact golden_newton_2.
Qed.

(** At step 2 the distance between the routes is exactly 2/105 *)
Lemma routes_converge :
  Qabs (golden_pf_process 2 - eigenvalue_newton_process golden_mat_pf 2 2) == 2#105.
Proof.
  rewrite golden_pf_step_2, golden_newton_2.
  vm_compute. reflexivity.
Qed.

(** Distance between the routes at step 1; the next lemma compares it with step 2 *)
Lemma routes_gap_1 :
  Qabs (golden_pf_process 1 - eigenvalue_newton_process golden_mat_pf 2 1) == 1#6.
Proof.
  rewrite golden_pf_step_1, golden_newton_1. vm_compute. reflexivity.
Qed.

Lemma routes_gap_shrinks :
  Qabs (golden_pf_process 2 - eigenvalue_newton_process golden_mat_pf 2 2) <
  Qabs (golden_pf_process 1 - eigenvalue_newton_process golden_mat_pf 2 1).
Proof.
  rewrite routes_converge, routes_gap_1. lra.
Qed.

(* ================================================================== *)
(*  SPECTRAL GAP AS PROCESS                                            *)
(* ================================================================== *)

(** For the golden matrix: char poly λ²-λ-1, eigenvalues φ and -1/φ
    (φ ≈ 1.618, -1/φ ≈ -0.618, both role-limits).
    λ_max - |λ_min| = φ - 1/φ = 1, whereas the discriminant below is
    (λ₁ - λ₂)² = (φ + 1/φ)² = 5: a different quantity.

    No process gap_K is defined in this file. *)

(** For the full matrix: eigenvalues 2 and 0, so (λ₁ - λ₂)² = 4,
    which is the value below. *)

(** The discriminant trace² - 4·det, the square of the difference of the eigenvalues *)
Definition spectral_gap_from_disc (M : QMat 2 2) : Q :=
  discriminant_2x2 M.

Lemma golden_spectral_gap_disc : spectral_gap_from_disc golden_mat == 5.
Proof.
  unfold spectral_gap_from_disc. exact golden_discriminant.
Qed.

Lemma full_spectral_gap_disc : spectral_gap_from_disc full_mat == 4.
Proof.
  unfold spectral_gap_from_disc. exact full_discriminant.
Qed.

(** Values of the Fibonacci ratios and of the power method at K = 0 and 2.
    No logarithm and no entropy occur in the statement. *)

Theorem pf_entropy_connection :
  (* The Fibonacci ratios and the Rayleigh quotients are different rows: 2 and 1 at K = 0 *)
  phi_process 0 == 2 /\
  golden_pf_process 0 == 1 /\
  (* At step 2 the values are 5/3 and 8/5 *)
  phi_process 2 == 5#3 /\
  golden_pf_process 2 == 8#5.
Proof.
  split; [|split; [|split]].
  - exact phi_0.
  - exact golden_pf_step_0.
  - exact phi_2.
  - exact golden_pf_step_2.
Qed.

(* ================================================================== *)
(*  GRAND SYNTHESIS                                                    *)
(* ================================================================== *)

(** THREE ROWS OF FRACTIONS FOR λ_max = φ

    1. Power method: R_K = <v_K, M·v_K> / <v_K, v_K>
       Textbook rate for a symmetric matrix: (λ₂/λ₁)², here about 0.146
       golden: 1, 3/2, 8/5, 21/13, ...

    2. Newton's method: x_{K+1} = x_K - p(x_K)/p'(x_K)
       Textbook rate: quadratic
       golden: 2, 5/3, 34/21, 1597/987, ...

    3. Fibonacci process: φ_K = fib(K+1)/fib(K)
       golden: 2, 3/2, 5/3, 8/5, 13/8, 21/13, ...

    Each step is an exact fraction; φ is the role-limit.
    The common role-limit and the rates are not proved in this file;
    the theorem below compares steps 0, 1 and 2. *)

Theorem perron_frobenius_grand_synthesis :
  (* Power method: step 1->2 is shorter than step 0->1 *)
  Qabs (golden_pf_process 2 - golden_pf_process 1) <
  Qabs (golden_pf_process 1 - golden_pf_process 0) /\
  (* Newton: step 1->2 is shorter than step 0->1 *)
  Qabs (eigenvalue_newton_process golden_mat_pf 2 2 -
        eigenvalue_newton_process golden_mat_pf 2 1) <
  Qabs (eigenvalue_newton_process golden_mat_pf 2 1 - 2) /\
  (* The distance between the routes is smaller at step 2 than at step 1 *)
  Qabs (golden_pf_process 2 - eigenvalue_newton_process golden_mat_pf 2 2) <
  Qabs (golden_pf_process 1 - eigenvalue_newton_process golden_mat_pf 2 1) /\
  (* Discriminants: full = 4, golden = 5 *)
  discriminant_2x2 golden_mat == 5 /\
  discriminant_2x2 full_mat == 4.
Proof.
  split; [|split; [|split; [|split]]].
  - exact golden_pf_converging.
  - exact golden_newton_converges.
  - exact routes_gap_shrinks.
  - exact golden_discriminant.
  - exact full_discriminant.
Qed.
