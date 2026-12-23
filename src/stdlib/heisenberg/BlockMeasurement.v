(** * BlockMeasurement.v — Block-averaged measurement on chain graph
    Elements: block_position, effective_sites, block_comm_max, block_dxdp
    Roles:    Coarse-graining groups B sites into one block; position becomes block index
    Rules:    8/B blocks remain; block_dxdp falls over B=1,2,4; both tables give 0 at every other B
    Status:   complete
    STATUS: 18 Qed, 0 Admitted, 0 axioms
    Author: Horsocrates | Date: March 2026
*)

From Stdlib Require Import QArith QArith_base Lia.
From Stdlib Require Import Lqa.
Open Scope Q_scope.

(* ================================================================== *)
(*  Part I: Block Position and Effective Sites                         *)
(* ================================================================== *)

(** Block position: site j in block of size B maps to block index floor(j/B) *)
Definition block_position (B : nat) (j : nat) : Q :=
  inject_Z (Z.of_nat (Nat.div j B)).

(** Effective number of distinguishable sites after blocking *)
Definition effective_sites (K B : nat) : nat := Nat.div K B.

(** Resolution drops with increasing block size *)
Lemma resolution_drops_8_1 : effective_sites 8 1 = 8%nat.
Proof. vm_compute. reflexivity. Qed.

Lemma resolution_drops_8_2 : effective_sites 8 2 = 4%nat.
Proof. vm_compute. reflexivity. Qed.

Lemma resolution_drops_8_4 : effective_sites 8 4 = 2%nat.
Proof. vm_compute. reflexivity. Qed.

(* ================================================================== *)
(*  Part II: Block Commutator Maximum                                  *)
(* ================================================================== *)

(** Table named after the maximum commutator entry, K=8, B = 1, 2, 4; every other B gives 0, K is not used.
    The commutator matrix is not defined or computed in this file. *)
Definition block_comm_max (K B : nat) : Q :=
  match B with
  | S O => 94#100
  | S (S O) => 50#100
  | S (S (S (S O))) => 50#100
  | _ => 0
  end.

(** Table of block uncertainty products dx*dp at B = 1, 2, 4; every other B gives 0 *)
Definition block_dxdp (K B : nat) : Q :=
  match B with
  | S O => 49#100
  | S (S O) => 26#100
  | S (S (S (S O))) => 15#100
  | _ => 0
  end.

(* ================================================================== *)
(*  Part III: Monotonicity of Uncertainty                              *)
(* ================================================================== *)

Lemma uncertainty_decreases_4_2 : block_dxdp 8 4 < block_dxdp 8 2.
Proof. vm_compute. reflexivity. Qed.

Lemma uncertainty_decreases_2_1 : block_dxdp 8 2 < block_dxdp 8 1.
Proof. vm_compute. reflexivity. Qed.

Lemma commutator_decreases_2_1 : block_comm_max 8 2 < block_comm_max 8 1.
Proof. vm_compute. reflexivity. Qed.

(* ================================================================== *)
(*  Part IV: Concrete Block Positions                                  *)
(* ================================================================== *)

(** Sites 0,1 map to block 0; sites 2,3 map to block 1 *)
Lemma block_position_2_0 : block_position 2 0 == 0.
Proof. vm_compute. reflexivity. Qed.

Lemma block_position_2_1 : block_position 2 1 == 0.
Proof. vm_compute. reflexivity. Qed.

Lemma block_position_2_2 : block_position 2 2 == 1.
Proof. vm_compute. reflexivity. Qed.

Lemma block_position_2_3 : block_position 2 3 == 1.
Proof. vm_compute. reflexivity. Qed.

(* ================================================================== *)
(*  Part V: Table Values at B=8 and B=1                               *)
(* ================================================================== *)

(** At B=8 the table gives 0, the value it gives at every B outside 1, 2, 4 *)
Lemma block_comm_max_8_8_zero : block_comm_max 8 8 == 0.
Proof. vm_compute. reflexivity. Qed.

(** At B=1 the value is positive; it exceeds the B=2 value by commutator_decreases_2_1 *)
Lemma block_comm_max_8_1_pos : 0 < block_comm_max 8 1.
Proof. vm_compute. reflexivity. Qed.

(* ================================================================== *)
(*  Part VI: Resolution x Effective-hbar Products                      *)
(* ================================================================== *)

(** Resolution * (comm_max/2) product for different block sizes *)
Lemma resolution_times_uncertainty_B1 :
  inject_Z (Z.of_nat (effective_sites 8 1)) * (block_comm_max 8 1 / 2) == 376#100.
Proof. vm_compute. reflexivity. Qed.

Lemma resolution_times_uncertainty_B2 :
  inject_Z (Z.of_nat (effective_sites 8 2)) * (block_comm_max 8 2 / 2) == 100#100.
Proof. vm_compute. reflexivity. Qed.

Lemma resolution_times_uncertainty_B4 :
  inject_Z (Z.of_nat (effective_sites 8 4)) * (block_comm_max 8 4 / 2) == 50#100.
Proof. vm_compute. reflexivity. Qed.

(** Commutator at B=4 equals B=2 (plateau) *)
Lemma comm_plateau_2_4 : block_comm_max 8 2 == block_comm_max 8 4.
Proof. vm_compute. reflexivity. Qed.

(** Block position for B=4: site 7 maps to block 1 *)
Lemma block_position_4_7 : block_position 4 7 == 1.
Proof. vm_compute. reflexivity. Qed.

(** Effective sites at B=8: everything collapses to 1 block *)
Lemma resolution_drops_8_8 : effective_sites 8 8 = 1%nat.
Proof. vm_compute. reflexivity. Qed.
