(* ProcessQMSynthesis.v — Normalization check 9/25 + 16/25 = 1 *)
From Stdlib Require Import QArith QArith_base Lia.
From Stdlib Require Import Lqa.
From ToS Require Import process.ProcessCore.
Open Scope Q_scope.

(** INDEX OF QM TOPICS IN THE LIBRARY (a list, not a statement of this file):
   1. Heisenberg   P2
   2. Born rule    L3    — see also physics/BornRule
   3. Entanglement P1    — see also physics/Entanglement
   4. No-cloning   L2
   5. Measurement  L3+P4 — see also physics/MeasurementProcess
   6. Decoherence  P4    — see also physics/Decoherence
   7. Zeno effect  P4+L3
   8. Superposition P1
   9. Spin-stats   E/R/R
   The principle labels are readings; proved below: two equalities of fractions. *)

Theorem born_sum_check : (9 # 25) + (16 # 25) == 1.
Proof. unfold Qeq; simpl; lia. Qed.

Theorem born_example_square_and_sum : (3#5)*(3#5) == 9#25 /\ (9#25) + (16#25) == 1.
Proof. split; [ring | exact born_sum_check]. Qed.

Definition qm_synth_count := 2%nat.
