(** * VariationalSynthesis.v -- Variational principle: status and synthesis
    Elements: variational_grand_synthesis
    Roles:    sup h_μ = h_top (intended); in the file: two chains, one fixed measure for each
    Rules:    ln replaced by the Padé fraction ln_pade; the golden gap stays with ln itself
    Status:   Stdlib
    STATUS: 8 Qed, 0 Admitted, 0 new axioms
    Author: Horsocrates | Date: March 2026
*)

From Stdlib Require Import QArith Qabs Lia ZArith.
From Stdlib Require Import Lqa.
From ToS Require Import stdlib.MatN.
From ToS Require Import stdlib.InvariantMeasureProcess.
From ToS Require Import stdlib.MeasureEntropy.
From ToS Require Import stdlib.VariationalProcess.

Open Scope Q_scope.

(* ================================================================== *)
(*  VARIATIONAL PRINCIPLE STATUS                                       *)
(* ================================================================== *)

(** PROVED, for two chains with one fixed rational measure each:
    1. Golden mean chain: 4/9 < 6/13, with 6/13 typed in for ln(φ)   ✓
    2. Full shift: the entropy is 2/3, the value of ln_pade at 2      ✓
    3. Bernoulli entropy at p=1/3 is below the one at p=1/2          ✓
    4. Measure process: step 3 is closer to 2/3 than step 1          ✓
    5. Entropies are exact over Q once ln is replaced by ln_pade     ✓

    GAP ANALYSIS:
    h_μ(golden) = (2/3)·ln_pade 2 = (2/3)·(2/3) = 4/9 ≈ 0.444
    h_top(golden) = ln(φ), taken here as ln_pade(8/5) = 6/13 ≈ 0.462
    Gap: 6/13 - 4/9 = 2/117 ≈ 0.017

    The gap is not a Padé artifact only (numerical values, not theorems; ln is a role-limit):
    ln(2) ≈ 0.6931, Padé value 2/3 ≈ 0.6667. Error: 3.8%.
    ln(φ) ≈ 0.4812, Padé value at 8/5 is 6/13 ≈ 0.4615. Error: 4.1%.
    With ln itself (2/3)·ln(2) ≈ 0.4621 < ln(φ): the Parry chain has other transitions. *)

(** Padé gap is exactly (6/13 - 4/9) *)
Lemma pade_gap : (6#13) - (4#9) == 2#117.
Proof. lra. Qed.

(** Gap is small (< 2%) *)
Lemma pade_gap_small : (6#13) - (4#9) < 1#50.
Proof. lra. Qed.

(* ================================================================== *)
(*  CONSISTENCY CHECKS                                                 *)
(* ================================================================== *)

(** h_μ from MeasureEntropy matches h_mu_golden from VariationalProcess *)
Lemma entropy_consistency :
  h_mu_computed == h_mu_golden.
Proof.
  rewrite h_mu_value. unfold h_mu_golden. lra.
Qed.

(** Full shift: both methods agree *)
Lemma full_consistency :
  h_mu_full_shift == h_mu_full.
Proof.
  rewrite kolmogorov_sinai_full. unfold h_mu_full, bernoulli_entropy.
  vm_compute. reflexivity.
Qed.

(** The chain golden_markov, with transitions 1/2, 1/2, 1, is not the Parry chain
    (transitions 1/φ, 1/φ², 1), so its measure is not the one of maximal entropy *)
(** Maximality of the Parry measure is classical, not proved here *)
(** The gap h_μ < h_top stays with ln itself: ≈ 0.019 (numerical value, not a theorem) *)

(** A closer fraction for ln does not remove this gap *)
(** Padé [2/2]: ln(x) ≈ 3(x² - 1)/(x² + 4x + 1); at x = 2 it gives 9/13 ≈ 0.692 *)

(* ================================================================== *)
(*  THREE-MODEL ENTROPY COMPARISON                                     *)
(* ================================================================== *)

(** Model       | h_top (Padé)  | h_μ (Padé)  | Gap
    Full shift  | ln(2) = 2/3   | 2/3          | 0 (exact equality)
    Golden mean | ln(φ) = 6/13  | 4/9          | 2/117 (see the gap analysis)
    Potts Q=3   | ln(3) ≈ 1     | ...          | ... *)

Lemma ln_pade_3 : ln_pade 3 == 1.
Proof. unfold ln_pade. vm_compute. reflexivity. Qed.

(** Three fractions in order: 4/9 (golden), 2/3 (full), 1 (the value of ln_pade at 3) *)
Lemma entropy_ordering :
  4#9 < 2#3 /\ 2#3 < 1.
Proof. split; lra. Qed.

(** Step 3 of the measure process is closer to 2/3 than step 1 *)
Lemma measure_converges :
  Qabs (measure_step_0 3 - (2#3)) < Qabs (measure_step_0 1 - (2#3)).
Proof. exact measure_convergence. Qed.

(** GRAND SYNTHESIS *)
Theorem variational_grand_synthesis :
  (* Full shift: h_μ = h_top (exact) *)
  h_mu_full_shift == 2#3 /\
  (* Golden: the entropy 4/9 is below the typed-in 6/13 *)
  h_mu_computed < 6#13 /\
  (6#13) - (4#9) == 2#117 /\
  (* Bernoulli: the value at 1/3 is below the value at 1/2 *)
  bernoulli_entropy (1#3) < bernoulli_entropy (1#2) /\
  (* Entropy ordering *)
  (4#9) < (2#3) /\
  (* Measure process: step 3 is closer to 2/3 than step 1 *)
  Qabs (measure_step_0 3 - (2#3)) < Qabs (measure_step_0 1 - (2#3)).
Proof.
  split; [|split; [|split; [|split; [|split]]]].
  - exact kolmogorov_sinai_full.
  - exact kolmogorov_sinai_golden.
  - exact pade_gap.
  - exact bernoulli_max_half_third.
  - lra.
  - exact measure_convergence.
Qed.
