(** * ClockSynthesis.v -- Clock vs Potts comparison + universality
    Elements (intended): Clock vs Potts comparison, universality classes, transition types
    Roles:    Z₃ clock = Potts Q=3 at 3β/2 times a common factor exp(-β/2) (not proved here)
    Rules:    in the file: the difference of the two eigenvalues for each table of weights
    Status:   Stdlib
    STATUS: 6 Qed, 0 Admitted, 0 new axioms
    Author: Horsocrates | Date: March 2026
*)

From Stdlib Require Import QArith Qabs Lia ZArith.
From Stdlib Require Import Lqa.
From ToS Require Import stdlib.MatN.
From ToS Require Import stdlib.PottsTransfer.
From ToS Require Import stdlib.ClockModel.

Open Scope Q_scope.

(* ================================================================== *)
(*  CLOCK VS POTTS: two choices of weights on three positions         *)
(* ================================================================== *)

(** Clock Z₃: T_{σ,σ'} = exp(β·cos(2π(σ-σ')/3))
    - aligned (Δ=0): exp(β)
    - misaligned (Δ=1,2): exp(-β/2) (REPULSION)

    Potts Q=3: T_{σ,σ'} = exp(β·δ(σ,σ'))
    - aligned: exp(β)
    - misaligned: 1 (NEUTRAL) *)

(** Both: aligned favored. But Clock PENALIZES misalignment. *)

(** Clock gap = 3·exp(-β/2), Potts gap = 3 *)
(** Clock gap at β=2 is smaller than at β=1 (two values compared) *)
(** Potts gap CONSTANT: lambda0 - lambda1 = 3 with mismatch weight 1 (depends on this choice) *)

(** At β=2: exp(-β/2) = exp(-1) ≈ 1/3 *)
Lemma exp_neg_beta2_half : exp_QN (-(2 * (1#2))) 3 == 1#3.
Proof. vm_compute. reflexivity. Qed.

Lemma clock_gap_concrete_beta2 :
  clock3_lambda0 2 3 - clock3_lambda1 2 3 == 1.
Proof.
  rewrite clock3_gap_formula, exp_neg_beta2_half. lra.
Qed.

(** At β=1: exp(-β/2) = exp(-1/2) ≈ 29/48 *)
Lemma exp_neg_beta1_half : exp_QN (-(1 * (1#2))) 3 == 29#48.
Proof. vm_compute. reflexivity. Qed.

Lemma clock_gap_concrete_beta1 :
  clock3_lambda0 1 3 - clock3_lambda1 1 3 == 29#16.
Proof.
  rewrite clock3_gap_formula, exp_neg_beta1_half. lra.
Qed.

(** gap(2) = 1 < gap(1) = 29/16: gap decreases with β *)
Lemma clock_gap_decrease_verified :
  clock3_lambda0 2 3 - clock3_lambda1 2 3 <
  clock3_lambda0 1 3 - clock3_lambda1 1 3.
Proof.
  rewrite clock_gap_concrete_beta2, clock_gap_concrete_beta1. lra.
Qed.

(* ================================================================== *)
(*  COMPARISON TABLE                                                   *)
(* ================================================================== *)

(** Model     | Gap (1D, β=1)  | Gap type      | 2D transition (known facts, not theorems)
    Ising     | 2·sinh(1)≈7/3  | β-dependent   | 2nd order, β_c=0.4407
    Potts Q=3 | 3 (constant)   | β-independent | 2nd order (1st order starts at Q=5), β_c=1.005
    Clock Z₃  | 3·e^{-1/2}≈29/16 | β-dependent | 2nd order (same as Potts Q=3), β_c=0.670

    The decimal numbers of the table are numerical values, not theorems. *)

(** SYNTHESIS *)
Theorem clock_potts_synthesis :
  (* Potts: constant gap *)
  potts3_lambda_plus 1 3 - potts3_lambda_minus 1 3 == 3 /\
  (* Clock at β=1: gap = 29/16 *)
  clock3_lambda0 1 3 - clock3_lambda1 1 3 == 29#16 /\
  (* Clock at β=2: gap = 1 (smaller) *)
  clock3_lambda0 2 3 - clock3_lambda1 2 3 == 1 /\
  (* Clock gap decreases with β *)
  clock3_lambda0 2 3 - clock3_lambda1 2 3 <
  clock3_lambda0 1 3 - clock3_lambda1 1 3.
Proof.
  split; [|split; [|split]].
  - exact (potts3_gap_constant 1 3).
  - exact clock_gap_concrete_beta1.
  - exact clock_gap_concrete_beta2.
  - exact clock_gap_decrease_verified.
Qed.
