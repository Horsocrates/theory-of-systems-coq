(** * PhaseTransitionSynthesis.v -- Two gaps at beta = 1 and typed-in critical exponents
    Elements: Potts and clock gaps, exponents of the Ising and three-state Potts models
    Roles:    gap = difference of two eigenvalues at width 1; exponents are typed-in numbers
    Rules:    comparison of the numbers; no phase transition is proved in this file
    Status:   Stdlib
    STATUS: 7 Qed, 0 Admitted, 0 new axioms
    Author: Horsocrates | Date: March 2026
*)

From Stdlib Require Import QArith Qabs Lia ZArith.
From Stdlib Require Import Lqa.
From ToS Require Import stdlib.MatN.
From ToS Require Import stdlib.PottsTransfer.
From ToS Require Import stdlib.ClockModel.
From ToS Require Import stdlib.FiniteSizeScaling.

Open Scope Q_scope.

(* ================================================================== *)
(*  MODEL COMPARISON                                                   *)
(* ================================================================== *)

(** Ising (width 1): eigenvalues 2·cosh(β) and 2·sinh(β), gap = 2·exp(-β) *)
(** Potts Q=3 (width 1): gap = 3, constant! Trivial 1D *)
(** Clock Z₃ (width 1): gap = 3·exp(-β/2), decays with β *)

(** Potts and clock at β=1: gap > 0 (width 1); Ising is not treated here *)
(** A strip of any finite width has no phase transition; it needs unbounded width *)

(** Gap comparison at β=1 *)
Lemma potts_gap_at_1 :
  potts3_lambda_plus 1 3 - potts3_lambda_minus 1 3 == 3.
Proof. exact (potts3_gap_constant 1 3). Qed.

Lemma clock_gap_at_1 :
  0 < clock3_lambda0 1 3 - clock3_lambda1 1 3 /\
  clock3_lambda0 1 3 - clock3_lambda1 1 3 < 3.
Proof.
  split.
  - exact clock3_gap_positive.
  - exact clock_gap_less_potts.
Qed.

(** Exponents of the planar models as listed in the literature, typed in as definitions:
    Ising ↔ Z₂ symmetry → ν=1, γ=7/4
    Potts Q=3 ↔ S₃ symmetry → ν=5/6, γ=13/9
    Clock Z₃ is the same model as Potts Q=3 up to a rescaling of β *)

Lemma ising_exponents_exact :
  ising_nu == 1 /\ ising_gamma == 7#4 /\ ising_beta_mag == 1#8.
Proof.
  unfold ising_nu, ising_gamma, ising_beta_mag.
  split; [|split]; reflexivity.
Qed.

Lemma potts3_exponents :
  potts3_nu == 5#6 /\ potts3_gamma == 13#9.
Proof.
  unfold potts3_nu, potts3_gamma.
  split; reflexivity.
Qed.

(** The typed-in ν of the Ising model is greater than that of Potts Q=3: 1 > 5/6 *)
Lemma different_convergence :
  ising_nu > potts3_nu.
Proof. unfold ising_nu, potts3_nu. lra. Qed.

(** Scaling relations verified for both models *)
Lemma both_rushbrooke :
  0 + 2 * ising_beta_mag + ising_gamma == 2 /\
  (1#3) + (2#1) * potts3_beta_mag + potts3_gamma == 2.
Proof.
  split.
  - exact rushbrooke.
  - exact potts3_rushbrooke.
Qed.

(** GRAND COMPARISON *)
Theorem phase_transition_zoo :
  (* Potts: constant gap *)
  potts3_lambda_plus 1 3 - potts3_lambda_minus 1 3 == 3 /\
  (* Clock: smaller, β-dependent gap *)
  clock3_lambda0 1 3 - clock3_lambda1 1 3 < 3 /\
  (* The typed-in exponents ν differ *)
  ising_nu > potts3_nu /\
  (* Rushbrooke satisfied *)
  0 + 2 * ising_beta_mag + ising_gamma == 2.
Proof.
  split; [|split; [|split]].
  - exact potts_gap_at_1.
  - exact clock_gap_less_potts.
  - exact different_convergence.
  - exact rushbrooke.
Qed.
