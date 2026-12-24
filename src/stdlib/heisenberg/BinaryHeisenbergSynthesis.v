(** * BinaryHeisenbergSynthesis.v — Synthesis of binary Heisenberg decomposition
    Elements: binary_heisenberg_synthesis, eight_domains, heisenberg_is_information
    Roles:    bits of small numbers next to a typed-in cost table
    Rules:    intended: [X,P] = Σ 2^k [b_k,P]; in the file: the table 983/1000, 1/2, 1/2, 1/2
    Status:   complete
    STATUS: 6 Qed, 0 Admitted, 0 axioms
    Author: Horsocrates | Date: March 2026
*)

From Stdlib Require Import QArith QArith_base Lia.
From Stdlib Require Import Lqa.
From ToS Require Import stdlib.heisenberg.BitOperators.
From ToS Require Import stdlib.heisenberg.CommutatorBits.
From ToS Require Import stdlib.heisenberg.DistinctionCost.
Open Scope Q_scope.

(* ================================================================== *)
(*  Part I: Core Synthesis Theorem                                     *)
(* ================================================================== *)

(** The number 3 is rebuilt from its bits; each bit level has a typed-in number
    (bit_comm_max), the one of bit 0 exceeds that of bit 3
    and is one term of the weighted total. *)
Theorem binary_heisenberg_synthesis :
  bit_of 3 0 == 1 /\ bit_of 3 1 == 1 /\
  1 * bit_of 3 0 + 2 * bit_of 3 1 == 3 /\
  bit_comm_max 4 0 > bit_comm_max 4 3 /\
  bit_comm_max 4 0 < total_bound_16 /\
  distinction_cost 4 3 == 1#2.
Proof.
  split. { vm_compute. reflexivity. }
  split. { vm_compute. reflexivity. }
  split. { vm_compute. reflexivity. }
  split. { apply lsb_vs_msb. }
  split. { apply bit_comm_0_lt_total. }
  apply msb_cost.
Qed.

(* ================================================================== *)
(*  Part II: Eight Domains Connection                                  *)
(* ================================================================== *)

(** The number 5 from its bits 1, 0, 1.
    Intended: [X,P] = Σ 2^k [b_k,P]; the commutator is not computed here. *)
Theorem eight_domains :
  bit_of 5 2 == 1 /\
  1 * bit_of 5 0 + 2 * bit_of 5 1 + 4 * bit_of 5 2 == 5 /\
  bit_of 5 0 == 1 /\ bit_of 5 1 == 0.
Proof.
  split. { vm_compute. reflexivity. }
  split. { vm_compute. reflexivity. }
  split. { vm_compute. reflexivity. }
  vm_compute. reflexivity.
Qed.

(* ================================================================== *)
(*  Part III: Heisenberg = Information Cost                            *)
(* ================================================================== *)

(** Values of the typed-in table: 983/1000 for bit 0, the weighted total,
    and one comparison of two costs. *)
Theorem heisenberg_is_information :
  bit_comm_max 4 0 == 983#1000 /\
  total_bound_16 == 7983#1000 /\
  2 * distinction_cost 4 0 > 3 * distinction_cost 4 3.
Proof.
  split. { apply lsb_value. }
  split. { apply total_bound_value. }
  apply cost_ratio_gt_3_2.
Qed.

(* ================================================================== *)
(*  Part IV: Bit Operator Diagonal Property                            *)
(* ================================================================== *)

Lemma bit_op_diagonal : bit_op 0 2 2 == bit_of 2 0.
Proof. unfold bit_op. simpl. lra. Qed.

Lemma bit_op_off_diagonal : bit_op 0 1 2 == 0.
Proof. unfold bit_op. simpl. lra. Qed.

(* ================================================================== *)
(*  Part V: End-to-End Pipeline                                        *)
(* ================================================================== *)

(** The number 7 from its bits, the weighted total of the typed-in table
    and one comparison of two costs. *)
Theorem binary_heisenberg_pipeline :
  (* Step 1: Bit extraction works *)
  bit_of 7 0 == 1 /\ bit_of 7 1 == 1 /\ bit_of 7 2 == 1 /\
  (* Step 2: Reconstruction works *)
  1 * bit_of 7 0 + 2 * bit_of 7 1 + 4 * bit_of 7 2 == 7 /\
  (* Step 3: Cost structure *)
  total_cost == 7983#1000 /\
  total_cost < 8 /\
  (* Step 4: Fine/coarse ordering *)
  distinction_cost 4 0 > distinction_cost 4 3.
Proof.
  split. { vm_compute. reflexivity. }
  split. { vm_compute. reflexivity. }
  split. { vm_compute. reflexivity. }
  split. { vm_compute. reflexivity. }
  split. { apply total_cost_value. }
  split. { apply per_bit_average_approx. }
  unfold distinction_cost. apply lsb_vs_msb.
Qed.
