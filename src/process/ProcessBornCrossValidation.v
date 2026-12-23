(* ProcessBornCrossValidation.v — Born rule: one numerical example, 9/25 + 16/25 = 1 *)
From Stdlib Require Import QArith QArith_base Lia.
From Stdlib Require Import Lqa.
From ToS Require Import process.ProcessCore.
From ToS Require Import physics.BornRule.
From ToS Require Import physics.QState.
Open Scope Q_scope.

(** Construction 1 (process/ProcessBornRule) is not imported here *)
(** Construction 2 (physics/BornRule) is imported, but the statements do not use it *)

(** Test: |<0|psi>|^2 = 9/25 for psi = (3|0>+4|1>)/5 *)
Lemma born_9_25 : (3#5) * (3#5) + 0 * 0 == 9 # 25.
Proof. ring. Qed.

Lemma born_sum_to_1 : (9 # 25) + (16 # 25) == 1.
Proof. unfold Qeq; simpl; lia. Qed.

Lemma born_nonneg : 0 <= (3#5) * (3#5).
Proof. unfold Qle; simpl; lia. Qed.

Lemma born_le_1 : (9 # 25) <= 1.
Proof. unfold Qle; simpl; lia. Qed.

(** Agreement of the two constructions: not proved here. *)
(** physics/BornRule: born_prob_at is the square of state_ip_at; *)
(** process/ProcessBornRule: qi_norm2. No statement here compares them *)

Theorem born_example_9_25_16_25 :
  (3#5) * (3#5) == 9 # 25 /\
  (9 # 25) + (16 # 25) == 1.
Proof.
  split.
  - exact born_9_25.
  - exact born_sum_to_1.
Qed.

Definition born_xv_count := 5%nat.
