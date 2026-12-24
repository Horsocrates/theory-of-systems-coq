(** * SpectralGapBound.v -- Rate of convergence for the golden mean matrix, two steps
    Elements: rayleigh_osc, convergence_rate (no gap bound is stated in the file)
    Roles:    oscillation of trace ratios as a proxy for the ratio of eigenvalues
    Rules (intended): power method error ~ |λ₂/λ₁|^K; in the file: the values 5/12, 5/28, 3/7
    Status:   Stdlib
    STATUS: 9 Qed, 0 Admitted, 0 new axioms
    Author: Horsocrates | Date: March 2026
*)

From Stdlib Require Import QArith Qabs Lia ZArith List.
From Stdlib Require Import Lqa.
Import ListNotations.
From ToS Require Import stdlib.MatN.
From ToS Require Import stdlib.GreenFunction.

Open Scope Q_scope.

(* ================================================================== *)
(*  SPECTRAL GAP FROM RAYLEIGH QUOTIENT CONVERGENCE                    *)
(* ================================================================== *)

(** Textbook fact, not proved here: for a positive matrix M with λ₁ > |λ₂| ≥ ...
    R_K = tr(M^{K+1})/tr(M^K) → λ₁
    |R_K - λ₁| ≤ C · |λ₂/λ₁|^K
    Convergence rate = the ratio |λ₂/λ₁| *)

(** Concrete: golden mean. λ₁ = φ ≈ 1.618, λ₂ = -1/φ ≈ -0.618
    |λ₂/λ₁| = 1/φ² ≈ 0.382 (numerical values, not theorems). *)

(** Rayleigh oscillation as proxy for convergence rate *)
Definition rayleigh_osc (N : nat) (M : MatN) (K : nat) : Q :=
  Qabs (rayleigh_trace N M (S K) - rayleigh_trace N M K).

(** Golden: oscillation decreases *)
Lemma golden_rayleigh_2 : rayleigh_trace 2 golden_N 2 == 4#3.
Proof. vm_compute. reflexivity. Qed.

Lemma golden_rayleigh_3 : rayleigh_trace 2 golden_N 3 == 7#4.
Proof. vm_compute. reflexivity. Qed.

Lemma golden_rayleigh_4 : rayleigh_trace 2 golden_N 4 == 11#7.
Proof. vm_compute. reflexivity. Qed.

Lemma golden_osc_23 : rayleigh_osc 2 golden_N 2 == 5#12.
Proof.
  unfold rayleigh_osc. rewrite golden_rayleigh_3, golden_rayleigh_2.
  vm_compute. reflexivity.
Qed.

Lemma golden_osc_34 : rayleigh_osc 2 golden_N 3 == 5#28.
Proof.
  unfold rayleigh_osc. rewrite golden_rayleigh_4, golden_rayleigh_3.
  vm_compute. reflexivity.
Qed.

(** The second oscillation is less than the first *)
Lemma golden_osc_decreases :
  rayleigh_osc 2 golden_N 3 < rayleigh_osc 2 golden_N 2.
Proof. rewrite golden_osc_34, golden_osc_23. lra. Qed.

(* ================================================================== *)
(*  CONVERGENCE RATE ESTIMATION                                        *)
(* ================================================================== *)

(** Rate ≈ osc(K+1)/osc(K) → |λ₂/λ₁|
    For golden: (5/28)/(5/12) = 12/28 = 3/7 ≈ 0.429
    True |λ₂/λ₁| = 1/φ² = 1/2.618 ≈ 0.382
    The estimate from K = 2, 3, 4 is 3/7 ≈ 0.429, above the true ratio by 12% *)

Definition convergence_rate (N : nat) (M : MatN) (K : nat) : Q :=
  rayleigh_osc N M (S K) / rayleigh_osc N M K.

Lemma golden_rate : convergence_rate 2 golden_N 2 == 3#7.
Proof.
  unfold convergence_rate. rewrite golden_osc_34, golden_osc_23.
  vm_compute. reflexivity.
Qed.

(** The ratio of the first two oscillations is < 1 *)
Lemma golden_rate_lt_1 : convergence_rate 2 golden_N 2 < 1.
Proof. rewrite golden_rate. lra. Qed.

(** SYNTHESIS *)
Theorem spectral_gap_synthesis :
  (* The trace ratio at K = 3 *)
  rayleigh_trace 2 golden_N 3 == 7#4 /\
  (* Oscillation decreases *)
  rayleigh_osc 2 golden_N 3 < rayleigh_osc 2 golden_N 2 /\
  (* Rate < 1 *)
  convergence_rate 2 golden_N 2 < 1 /\
  (* Rate ≈ 3/7 (proxy for |λ₂/λ₁|) *)
  convergence_rate 2 golden_N 2 == 3#7.
Proof.
  split; [|split; [|split]].
  - exact golden_rayleigh_3.
  - exact golden_osc_decreases.
  - exact golden_rate_lt_1.
  - exact golden_rate.
Qed.
