(** * D1_LoopConvergence.v — partial sums of Σ g^n/n! at g = 1/10, N = 0..3

    Elements: partial sums, one-step differences, one upper bound
    Roles:    loop_partial_sum -> Accumulation, loop_cauchy_gap -> one-step difference
    Rules:    Convergence is not proved here; see exp_series_cauchy in PowerSeries.v
    Status:   connected to D1_LoopExpansion

    STATUS: 14 Qed, 0 Admitted, 0 axioms
    Author: Horsocrates | Date: March 2026
*)

From Stdlib Require Import QArith QArith_base Lia ZArith.
From Stdlib Require Import Lqa.
From Stdlib Require Import List.
Import ListNotations.
From ToS Require Import stdlib.D1_LoopExpansion.
Open Scope Q_scope.

(* ================================================================== *)
(*  Part I: Partial Sums of Loop Series                                *)
(* ================================================================== *)

(** S_N(g) = sum_{n=0}^{N} g^n / n! *)
Fixpoint loop_partial_sum (N : nat) (g : Q) : Q :=
  match N with
  | 0%nat => loop_correction 0 g
  | S k => loop_correction (S k) g + loop_partial_sum k g
  end.

Lemma lps_0 : forall g, loop_partial_sum 0 g == loop_correction 0 g.
Proof. intros. simpl. lra. Qed.

Lemma lps_1 : forall g, loop_partial_sum 1 g == loop_correction 1 g + loop_correction 0 g.
Proof. intros. simpl. lra. Qed.

(** Concrete values at g = 1/10 *)
Lemma lps_0_tenth : loop_partial_sum 0 (1 # 10) == 1.
Proof. vm_compute. reflexivity. Qed.

Lemma lps_1_tenth : loop_partial_sum 1 (1 # 10) == 11 # 10.
Proof. vm_compute. reflexivity. Qed.

Lemma lps_2_tenth : loop_partial_sum 2 (1 # 10) == 221 # 200.
Proof. vm_compute. reflexivity. Qed.

Lemma lps_3_tenth : loop_partial_sum 3 (1 # 10) == 6631 # 6000.
Proof. vm_compute. reflexivity. Qed.

(* ================================================================== *)
(*  Part II: Monotonicity and Bounds                                   *)
(* ================================================================== *)

(** The four partial sums at g = 1/10 do not decrease *)
Lemma lps_monotone_01 :
  loop_partial_sum 0 (1 # 10) <= loop_partial_sum 1 (1 # 10).
Proof. rewrite lps_0_tenth, lps_1_tenth. lra. Qed.

Lemma lps_monotone_12 :
  loop_partial_sum 1 (1 # 10) <= loop_partial_sum 2 (1 # 10).
Proof. rewrite lps_1_tenth, lps_2_tenth. lra. Qed.

Lemma lps_monotone_23 :
  loop_partial_sum 2 (1 # 10) <= loop_partial_sum 3 (1 # 10).
Proof. rewrite lps_2_tenth, lps_3_tenth. lra. Qed.

(** S_3 at g = 1/10 is below 1106/1000; e^(1/10) = 1.1052 (numerical value, not a theorem) *)
Lemma lps_bounded_3 :
  loop_partial_sum 3 (1 # 10) < 1106 # 1000.
Proof. vm_compute. reflexivity. Qed.

(* ================================================================== *)
(*  Part III: Cauchy-like Property                                     *)
(* ================================================================== *)

(** The difference S_{n+1} - S_n = loop_correction (n+1); compared here at n = 0 and 1 *)
(** The Cauchy property is not proved here; see exp_series_cauchy in PowerSeries.v *)

Definition loop_cauchy_gap (n : nat) (g : Q) : Q :=
  loop_correction (S n) g.

Lemma cauchy_gap_0 : loop_cauchy_gap 0 (1 # 10) == 1 # 10.
Proof. vm_compute. reflexivity. Qed.

Lemma cauchy_gap_1 : loop_cauchy_gap 1 (1 # 10) == 1 # 200.
Proof. vm_compute. reflexivity. Qed.

Lemma cauchy_gap_shrinks :
  loop_cauchy_gap 1 (1 # 10) < loop_cauchy_gap 0 (1 # 10).
Proof. vm_compute. reflexivity. Qed.

(* ================================================================== *)
(*  Part IV: Synthesis                                                 *)
(* ================================================================== *)

Theorem loop_sums_tenth_comparisons :
  loop_partial_sum 0 (1 # 10) <= loop_partial_sum 1 (1 # 10) /\
  loop_partial_sum 1 (1 # 10) <= loop_partial_sum 2 (1 # 10) /\
  loop_partial_sum 3 (1 # 10) < 1106 # 1000 /\
  loop_cauchy_gap 1 (1 # 10) < loop_cauchy_gap 0 (1 # 10).
Proof.
  split; [|split; [|split]].
  - exact lps_monotone_01.
  - exact lps_monotone_12.
  - exact lps_bounded_3.
  - exact cauchy_gap_shrinks.
Qed.

(* 24.12.2026: the counter loop_convergence_count := 15 was removed: it did not equal the number of statements proved in this file (14). *)
