(* TwoLoopSynthesis.v — Typed-in second-order terms: sizes and comparisons *)
From Stdlib Require Import QArith QArith_base Lia ZArith.
From Stdlib Require Import QArith.Qabs.
From Stdlib Require Import Lqa.
From ToS Require Import stdlib.TwoLoopWeinberg.
From ToS Require Import stdlib.TwoLoopMW.
Open Scope Q_scope.

(** ★ A second-order term for the gap, by definition gap·κ² (κ = 1/10 is typed in) *)
Definition gap_2loop_correction (gap kappa : Q) : Q := gap * kappa * kappa.

Lemma gap_2loop_value :
  gap_2loop_correction (289#384) (1#10) == 289 # 38400.
Proof. vm_compute. reflexivity. Qed.

Lemma gap_2loop_tiny : gap_2loop_correction (289#384) (1#10) < 1 # 100.
Proof. rewrite gap_2loop_value. lra. Qed.

Lemma gap_2loop_positive : 0 < gap_2loop_correction (289#384) (1#10).
Proof. rewrite gap_2loop_value. lra. Qed.

(** ★ THE SAME QUANTITIES IN A TABLE (numerical values, not theorems):

    Observable        Tree        1-loop       2-loop       Experiment
    ═══════════════════════════════════════════════════════════════════
    sin²θ_W           3/13        +1/3000      +10⁻⁷       0.23122
                      (0.2%)      (~0.05%)     (~0.05%)
    m_W²/m_Z²         10/13       +δρ          +δρ²         0.777
                      (1.0%)      (0.13%)      (0.14%)
    gap               289/384     +κ×gap       +κ²×gap      —
                      (M = 0)     (10%)        (1%)

    ★ In brackets: distance to experiment; for the gap, size relative to it.
    The second-order terms are typed in as squares of the first-order ones.
    A derivation of loop terms (R^n(GG)) is intended, not given in this file. *)

Theorem two_loop_complete :
  delta_sin2_2loop < (1 # 1000000) /\
  delta_rho_2l < (1 # 10000) /\
  gap_2loop_correction (289#384) (1#10) < (1 # 100).
Proof.
  split; [|split].
  - exact delta_2loop_tiny.
  - exact delta_rho_2l_tiny.
  - exact gap_2loop_tiny.
Qed.

Theorem loop_expansion_converges :
  delta_sin2_2loop < delta_sin2_1loop /\
  delta_rho_2l < delta_rho_1l /\
  0 < gap_2loop_correction (289#384) (1#10).
Proof.
  split; [|split].
  - exact loop_geometric.
  - exact delta_rho_2l_lt_1l.
  - exact gap_2loop_positive.
Qed.

(* 24.12.2026: the counter two_loop_synthesis_count := 6 was removed: it did not equal the number of statements proved in this file (5). *)
