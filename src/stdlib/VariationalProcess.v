(** * VariationalProcess.v -- h_μ and h_top compared on two examples
    Elements: ln_approx, bernoulli_entropy, h_mu_golden, h_mu_full
    Roles:    one measure per chain (probabilities 1/2, 1/2); sup over μ is not taken
    Rules:    ln is a role-limit; 2(x-1)/(x+1) stands for it; 4/9 <= 6/13, 2/3 = 2/3
    Status:   Stdlib
    STATUS: 12 Qed, 0 Admitted, 0 new axioms
    Author: Horsocrates | Date: March 2026
*)

From Stdlib Require Import QArith Qabs Lia ZArith List.
From Stdlib Require Import Lqa.
Import ListNotations.
From ToS Require Import stdlib.MatN.
From ToS Require Import stdlib.InvariantMeasureProcess.

Open Scope Q_scope.

(* ================================================================== *)
(*  ENTROPY COMPUTATION                                                *)
(* ================================================================== *)

(** ln is a role-limit; the fraction 2(x-1)/(x+1) stands for it near x = 1 *)
Definition ln_approx (x : Q) : Q := 2 * (x - 1) / (x + 1).

Lemma ln_approx_1 : ln_approx 1 == 0.
Proof. unfold ln_approx. vm_compute. reflexivity. Qed.

Lemma ln_approx_2 : ln_approx 2 == 2#3.
Proof. unfold ln_approx. vm_compute. reflexivity. Qed.

(** Bernoulli entropy: H(p) = -p·ln(p) - (1-p)·ln(1-p) *)
Definition bernoulli_entropy (p : Q) : Q :=
  - p * ln_approx p - (1 - p) * ln_approx (1 - p).

Lemma bernoulli_at_half : bernoulli_entropy (1#2) == 2#3.
Proof. unfold bernoulli_entropy, ln_approx. vm_compute. reflexivity. Qed.

Lemma bernoulli_at_third : bernoulli_entropy (1#3) == 3#5.
Proof. unfold bernoulli_entropy, ln_approx. vm_compute. reflexivity. Qed.

Lemma bernoulli_at_quarter : bernoulli_entropy (1#4) == 18#35.
Proof. unfold bernoulli_entropy, ln_approx. vm_compute. reflexivity. Qed.

(** Maximum at p=1/2: H(1/2) ≥ H(p) for tested p *)
Lemma bernoulli_max_half_third :
  bernoulli_entropy (1#3) < bernoulli_entropy (1#2).
Proof. rewrite bernoulli_at_half, bernoulli_at_third. lra. Qed.

Lemma bernoulli_max_half_quarter :
  bernoulli_entropy (1#4) < bernoulli_entropy (1#2).
Proof. rewrite bernoulli_at_half, bernoulli_at_quarter. lra. Qed.

(* ================================================================== *)
(*  MEASURE-THEORETIC ENTROPY                                          *)
(* ================================================================== *)

(** Golden chain with row 0 = (1/2, 1/2), row 1 = (1, 0), stationary (2/3, 1/3):
    Row 0: H = -1/2·ln(1/2) - 1/2·ln(1/2) = ln(2), here 2/3
    Row 1: H = 0 (one outcome)
    h_μ = 2/3 · 2/3 + 1/3 · 0 = 4/9; this is not the Parry measure *)

Definition h_mu_golden : Q := (2#3) * (2#3) + (1#3) * 0.

Lemma h_mu_golden_value : h_mu_golden == 4#9.
Proof. unfold h_mu_golden. lra. Qed.

(** For full shift (Bernoulli(1/2)):
    h_μ = ln(2) ≈ 2/3 *)

Definition h_mu_full : Q := bernoulli_entropy (1#2).

Lemma h_mu_full_value : h_mu_full == 2#3.
Proof. unfold h_mu_full. exact bernoulli_at_half. Qed.

(* ================================================================== *)
(*  h_μ ≤ h_top: TWO EXAMPLES WITH TYPED-IN h_top                      *)
(* ================================================================== *)

(** h_top(golden) = ln(φ) = lim ln(trace(M^K))/K: a role-limit (about 0.481),
    not proved here, and the traces are not used in this file. At K = 3 the
    term is ln(4)/3 = 0.462 (numerical value); with ln_approx it is 2/5.
    The constant below is ln_approx at the Fibonacci ratio 8/5, that is 6/13;
    the relation of 6/13 to h_top is not proved. *)

(** Comparison of h_μ with a typed-in value for h_top *)
(** ln(1.618) = 0.481, while the fraction gives 1.236/2.618 = 0.472 (numerical) *)
(** At 8/5 the fraction is (6/5)/(13/5) = 6/13 = 0.4615, and ln(8/5) = 0.470 *)
Definition h_top_golden_approx : Q := 6#13.

(** One inequality: 4/9 <= 6/13 *)
Lemma variational_golden :
  h_mu_golden <= h_top_golden_approx.
Proof.
  rewrite h_mu_golden_value. unfold h_top_golden_approx. lra.
Qed.

(** Full shift: both sides are the value 2/3 of the fraction at 2 *)
(** ln(2) = 0.693 (numerical value), a role-limit *)
Definition h_top_full_approx : Q := 2#3.

Lemma variational_full_equality :
  h_mu_full == h_top_full_approx.
Proof. unfold h_mu_full, h_top_full_approx. exact bernoulli_at_half. Qed.

(** The gap 4/9 < 6/13 is not an artifact of the fraction: the measure (1/2, 1/2)
    is not the Parry measure (its row 0 is 1/φ, 1/φ²). With the exact logarithm
    (2/3)·ln(2) = 0.462 < 0.481 = ln(φ) (numerical values, not theorems). *)

(** SYNTHESIS *)
Theorem variational_synthesis :
  (* Bernoulli: the value at 1/3 is below the value at 1/2 *)
  bernoulli_entropy (1#3) < bernoulli_entropy (1#2) /\
  (* Full shift: equality *)
  h_mu_full == h_top_full_approx /\
  (* Golden: inequality for the measure (1/2, 1/2) *)
  h_mu_golden <= h_top_golden_approx /\
  (* Concrete values *)
  h_mu_golden == 4#9 /\
  bernoulli_entropy (1#2) == 2#3.
Proof.
  split; [|split; [|split; [|split]]].
  - exact bernoulli_max_half_third.
  - exact variational_full_equality.
  - exact variational_golden.
  - exact h_mu_golden_value.
  - exact bernoulli_at_half.
Qed.
