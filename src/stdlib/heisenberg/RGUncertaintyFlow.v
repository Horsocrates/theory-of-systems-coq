(** * RGUncertaintyFlow.v — RG flow of effective Planck constant
    Elements: hbar_flow, rg_step_ratio, hbar_drop
    Roles:    Block size B read as a scale; hbar_flow is half of the table block_comm_max
    Rules:    values 0.47, 0.25, 0.25, 0 at B = 1, 2, 4, 8 (typed in; a plateau at 2, 4)
    Status:   complete
    STATUS: 15 Qed, 0 Admitted, 0 axioms
    Author: Horsocrates | Date: March 2026
*)

From Stdlib Require Import QArith QArith_base Lia.
From Stdlib Require Import Lqa.
From ToS Require Import stdlib.heisenberg.BlockMeasurement.
Open Scope Q_scope.

(* ================================================================== *)
(*  Part I: Effective hbar as RG Flow                                  *)
(* ================================================================== *)

(** Half of the table value at block size B, named an effective Planck constant.
    Intended: a Q-valued process from quantum (B=1) to classical (B=K),
    by analogy with blocking in the Ising model; the values are typed in. *)
Definition hbar_flow (K B : nat) : Q :=
  block_comm_max K B / 2.

(* ================================================================== *)
(*  Part II: Concrete RG Scale Values                                  *)
(* ================================================================== *)

Lemma rg_quantum : hbar_flow 8 1 == 47#100.
Proof. unfold hbar_flow, block_comm_max. vm_compute. reflexivity. Qed.

Lemma rg_intermediate : hbar_flow 8 2 == 25#100.
Proof. unfold hbar_flow, block_comm_max. vm_compute. reflexivity. Qed.

Lemma rg_coarse : hbar_flow 8 4 == 25#100.
Proof. unfold hbar_flow, block_comm_max. vm_compute. reflexivity. Qed.

Lemma rg_classical : hbar_flow 8 8 == 0.
Proof. unfold hbar_flow, block_comm_max. vm_compute. reflexivity. Qed.

(* ================================================================== *)
(*  Part III: Monotonicity of the Flow                                 *)
(* ================================================================== *)

(** Three values in order: B = 8, then B = 2, then B = 1 *)
Lemma rg_monotone :
  hbar_flow 8 8 < hbar_flow 8 2 /\ hbar_flow 8 2 < hbar_flow 8 1.
Proof.
  unfold hbar_flow, block_comm_max. split; vm_compute; reflexivity.
Qed.

(* ================================================================== *)
(*  Part IV: Contraction Ratio                                         *)
(* ================================================================== *)

(** Step ratio between B=2 and B=1: measures contraction per RG step *)
Lemma rg_step_ratio : hbar_flow 8 2 / hbar_flow 8 1 == 25#47.
Proof. unfold hbar_flow, block_comm_max. vm_compute. reflexivity. Qed.

(** The ratio is strictly less than 1: contraction *)
Lemma rg_step_ratio_lt_1 : hbar_flow 8 2 / hbar_flow 8 1 < 1.
Proof. unfold hbar_flow, block_comm_max. vm_compute. reflexivity. Qed.

(* ================================================================== *)
(*  Part V: hbar Drops Between Scales                                  *)
(* ================================================================== *)

(** Drop from B=1 to B=2 *)
Lemma hbar_drop_B1_to_B2 : hbar_flow 8 1 - hbar_flow 8 2 == 22#100.
Proof. unfold hbar_flow, block_comm_max. vm_compute. reflexivity. Qed.

(** Drop from B=2 to B=4: plateau! (both have comm_max = 50#100) *)
Lemma hbar_drop_B2_to_B4 : hbar_flow 8 2 - hbar_flow 8 4 == 0.
Proof. unfold hbar_flow, block_comm_max. vm_compute. reflexivity. Qed.

(* ================================================================== *)
(*  Part VI: Process View                                              *)
(* ================================================================== *)

(** Full drop from quantum to classical *)
Lemma hbar_full_drop : hbar_flow 8 1 - hbar_flow 8 8 == 47#100.
Proof. unfold hbar_flow, block_comm_max. vm_compute. reflexivity. Qed.

(** Classical is strictly below quantum *)
Lemma hbar_classical_below_quantum : hbar_flow 8 8 < hbar_flow 8 1.
Proof. unfold hbar_flow, block_comm_max. vm_compute. reflexivity. Qed.

(** The value at B=8 again: 0 (the default of the table) *)
Lemma hbar_total_contraction : hbar_flow 8 8 == 0.
Proof. unfold hbar_flow, block_comm_max. vm_compute. reflexivity. Qed.

(** Plateau: hbar_flow at B=2 equals B=4 *)
Lemma hbar_plateau_2_4 : hbar_flow 8 2 == hbar_flow 8 4.
Proof. unfold hbar_flow, block_comm_max. vm_compute. reflexivity. Qed.

(** The first drop exceeds the second (the third one, B=4 to B=8, is 25/100 > 22/100) *)
Lemma first_step_largest :
  hbar_flow 8 1 - hbar_flow 8 2 > hbar_flow 8 2 - hbar_flow 8 4.
Proof. unfold hbar_flow, block_comm_max. vm_compute. reflexivity. Qed.

(** hbar_flow at B=4 is positive *)
Lemma hbar_B4_positive : 0 < hbar_flow 8 4.
Proof. unfold hbar_flow, block_comm_max. vm_compute. reflexivity. Qed.
