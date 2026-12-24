(** * UncertaintyBandSynthesis.v — Synthesis: values of three formulas in K
    Elements: band_grand, rms_convergence, gap_convergence
    Roles:    values at K = 4, 8, 10, 20, 100, 1000
    Rules:    (K-1)/2; (K-1)/(2K), whose role-limit is 1/2; 2/K; limits are not proved
    Status:   complete
    STATUS: 8 Qed, 0 Admitted, 0 axioms
    Author: Horsocrates | Date: March 2026
*)

From Stdlib Require Import QArith QArith_base Lia.
From Stdlib Require Import Lqa.
From ToS Require Import stdlib.heisenberg.UncertaintyBand.
Open Scope Q_scope.

(* ================================================================== *)
(*  Part I: Grand Synthesis                                            *)
(* ================================================================== *)

Theorem band_grand :
  tr_comm_sq 4 == 3#2 /\
  tr_comm_sq 8 == 7#2 /\
  tr_comm_sq 20 == 19#2 /\
  tr_comm_sq 100 == 99#2.
Proof.
  split; [exact tr_comm_sq_4|].
  split; [exact tr_comm_sq_8|].
  split; [exact tr_comm_sq_20|].
  exact tr_comm_sq_100.
Qed.

Theorem rms_convergence :
  mean_square_formula 4 == 3#8 /\
  mean_square_formula 10 == 9#20 /\
  mean_square_formula 100 == 99#200 /\
  mean_square_formula 1000 == 999#2000.
Proof.
  split; [exact mean_square_formula_4|].
  split; [exact mean_square_formula_10|].
  split; [exact mean_square_formula_100_value|].
  exact mean_square_formula_1000_value.
Qed.

Theorem monotone_approach :
  mean_square_formula 10 < mean_square_formula 100 /\
  mean_square_formula 100 < mean_square_formula 1000.
Proof.
  split; [exact mean_square_formula_10_lt_100|exact mean_square_formula_100_lt_1000].
Qed.

Theorem gap_convergence :
  eigenvalue_gap 10 == 1#5 /\
  eigenvalue_gap 100 == 1#50 /\
  eigenvalue_gap 100 < eigenvalue_gap 10.
Proof.
  split; [exact gap_10|].
  split; [exact gap_100|].
  exact gap_shrinks.
Qed.

(* ================================================================== *)
(*  Part II: Limit Interpretation                                      *)
(* ================================================================== *)

(** The value 1/2 is the role-limit of mean_square_formula (no limit theorem here).
    By algebra (K-1)/(2K) = 1/2 - 1/(2K).
    Checked below: 1/2 - value(K) = 1/(2K) at K = 10, 100, 1000 *)

Lemma half_minus_rms_10 : (1#2) - mean_square_formula 10 == 1#20.
Proof. vm_compute. reflexivity. Qed.

Lemma half_minus_rms_100 : (1#2) - mean_square_formula 100 == 1#200.
Proof. vm_compute. reflexivity. Qed.

Lemma half_minus_rms_1000 : (1#2) - mean_square_formula 1000 == 1#2000.
Proof. vm_compute. reflexivity. Qed.

(** The deficit shrinks: 1/(2·100) < 1/(2·10) *)
Lemma deficit_shrinks :
  (1#2) - mean_square_formula 100 < (1#2) - mean_square_formula 10.
Proof. vm_compute. reflexivity. Qed.
