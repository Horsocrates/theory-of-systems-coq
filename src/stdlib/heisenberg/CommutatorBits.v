(** * CommutatorBits.v — Per-bit commutator bounds for binary Heisenberg
    Elements: bit_comm_max, total_bound_16, per-bit commutator values
    Roles:    bit 0 has the tabulated value 983/1000; every higher bit has 1/2
    Rules:    Total bound = Σ 2^k · c_k; bit 0 gives 983 of 7983 thousandths
    Status:   complete
    STATUS: 12 Qed, 0 Admitted, 0 axioms
    Author: Horsocrates | Date: March 2026
*)

From Stdlib Require Import QArith QArith_base Lia.
From Stdlib Require Import Lqa.
Open Scope Q_scope.

(* ================================================================== *)
(*  Part I: Per-Bit Commutator Maximum                                 *)
(* ================================================================== *)

(** Table: 983/1000 for k = 0, 1/2 for every other k; n_bits is not used.
    The commutator matrix is not defined or computed in this file.
    983/1000 is close to cos(pi/17), about 0.98297: numerical value, not a theorem. *)
Definition bit_comm_max (n_bits k : nat) : Q :=
  match k with
  | O => 983#1000
  | _ => 1#2
  end.

(* ================================================================== *)
(*  Part II: LSB vs MSB Comparison                                     *)
(* ================================================================== *)

Lemma lsb_expensive : bit_comm_max 4 0 > bit_comm_max 4 1.
Proof. unfold bit_comm_max. lra. Qed.

Lemma lsb_vs_msb : bit_comm_max 4 0 > bit_comm_max 4 3.
Proof. unfold bit_comm_max. lra. Qed.

Lemma msb_is_half : bit_comm_max 4 3 == 1#2.
Proof. unfold bit_comm_max. lra. Qed.

Lemma lsb_value : bit_comm_max 4 0 == 983#1000.
Proof. unfold bit_comm_max. lra. Qed.

(* ================================================================== *)
(*  Part III: Total Bound for K=16 (4 bits)                            *)
(* ================================================================== *)

(** total_bound_16 = Σ_{k=0}^{3} 2^k · c_k
    = 1·(983/1000) + 2·(1/2) + 4·(1/2) + 8·(1/2)
    = 983/1000 + 1 + 2 + 4 = 7983/1000 *)
Definition total_bound_16 : Q :=
  1 * bit_comm_max 4 0 + 2 * bit_comm_max 4 1 +
  4 * bit_comm_max 4 2 + 8 * bit_comm_max 4 3.

Lemma total_bound_value : total_bound_16 == 7983#1000.
Proof. unfold total_bound_16, bit_comm_max. lra. Qed.

(* ================================================================== *)
(*  Part IV: Bit 0 against the Total                                   *)
(* ================================================================== *)

Lemma bit_comm_0_lt_total : bit_comm_max 4 0 < total_bound_16.
Proof. unfold total_bound_16, bit_comm_max. lra. Qed.

Lemma five_bit_comm_0_lt_total : 5 * bit_comm_max 4 0 < total_bound_16.
Proof.
  unfold total_bound_16, bit_comm_max.
  (* 5 * 983/1000 = 4915/1000 < 7983/1000 *)
  lra.
Qed.

(* ================================================================== *)
(*  Part V: Structural Properties                                      *)
(* ================================================================== *)

Lemma all_msb_equal : bit_comm_max 4 1 == bit_comm_max 4 2 /\
                      bit_comm_max 4 2 == bit_comm_max 4 3.
Proof. unfold bit_comm_max. lra. Qed.

Lemma lsb_ratio : bit_comm_max 4 0 / bit_comm_max 4 3 == 983#500.
Proof.
  unfold bit_comm_max.
  (* 983/1000 / (1/2) = 983/1000 * 2 = 983/500 *)
  field.
Qed.

(* ================================================================== *)
(*  Part VI: Positivity                                                *)
(* ================================================================== *)

Lemma lsb_positive : 0 < bit_comm_max 4 0.
Proof. unfold bit_comm_max. lra. Qed.

Lemma msb_positive : 0 < bit_comm_max 4 3.
Proof. unfold bit_comm_max. lra. Qed.

Lemma total_bound_positive : 0 < total_bound_16.
Proof. unfold total_bound_16, bit_comm_max. lra. Qed.
