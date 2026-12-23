(** * UncertaintyBand.v — Values of four formulas named after a commutator trace
    Elements: tr_comm_sq, mean_square_formula, bandwidth_chain, eigenvalue_gap
    Roles:    each is set by definition: (K-1)/2, (K-1)/(2K), 2, 2/K
    Rules:    values at single K and single comparisons; no matrix, no limit
    Status:   complete
    STATUS: 15 Qed, 0 Admitted, 0 axioms
    Author: Horsocrates | Date: March 2026
*)

From Stdlib Require Import QArith QArith_base Lia.
From Stdlib Require Import Lqa.
Open Scope Q_scope.

(* ================================================================== *)
(*  Part I: Trace of Commutator Squared                                *)
(* ================================================================== *)

(** Set by definition: (K-1)/2; the link to a matrix trace is not stated here *)
Definition tr_comm_sq (K : nat) : Q :=
  (inject_Z (Z.of_nat K) - 1) / 2.

Lemma tr_comm_sq_4 : tr_comm_sq 4 == 3#2.
Proof. vm_compute. reflexivity. Qed.

Lemma tr_comm_sq_8 : tr_comm_sq 8 == 7#2.
Proof. vm_compute. reflexivity. Qed.

Lemma tr_comm_sq_20 : tr_comm_sq 20 == 19#2.
Proof. vm_compute. reflexivity. Qed.

Lemma tr_comm_sq_100 : tr_comm_sq 100 == 99#2.
Proof. vm_compute. reflexivity. Qed.

(* ================================================================== *)
(*  Part II: RMS Eigenvalue                                            *)
(* ================================================================== *)

(** (K-1)/(2K) = tr_comm_sq K / K: a mean of squares, no square root is taken *)
Definition mean_square_formula (K : nat) : Q :=
  (inject_Z (Z.of_nat K) - 1) / (2 * inject_Z (Z.of_nat K)).

Lemma mean_square_formula_100_value : mean_square_formula 100 == 99#200.
Proof. vm_compute. reflexivity. Qed.

Lemma mean_square_formula_1000_value : mean_square_formula 1000 == 999#2000.
Proof. vm_compute. reflexivity. Qed.

Lemma mean_square_formula_10 : mean_square_formula 10 == 9#20.
Proof. vm_compute. reflexivity. Qed.

Lemma mean_square_formula_4 : mean_square_formula 4 == 3#8.
Proof. vm_compute. reflexivity. Qed.

(* ================================================================== *)
(*  Part III: Monotone Approach to 1/2                                 *)
(* ================================================================== *)

(** mean_square_formula at K=10 is below its value at K=100; the next lemma compares K=100 and K=1000 *)
Lemma mean_square_formula_10_lt_100 : mean_square_formula 10 < mean_square_formula 100.
Proof.
  unfold mean_square_formula. vm_compute. reflexivity.
Qed.

Lemma mean_square_formula_100_lt_1000 : mean_square_formula 100 < mean_square_formula 1000.
Proof.
  unfold mean_square_formula. vm_compute. reflexivity.
Qed.

(* ================================================================== *)
(*  Part IV: Bandwidth and Scaling                                     *)
(* ================================================================== *)

(** The number 2, set by definition; no eigenvalue distribution is given here *)
Definition bandwidth_chain : Q := 2.

Lemma bandwidth_is_2 : bandwidth_chain == 2.
Proof. unfold bandwidth_chain. lra. Qed.

(** The fraction 2/K, set by definition; no eigenvalues are given here *)
Definition eigenvalue_gap (K : nat) : Q :=
  2 / inject_Z (Z.of_nat K).

Lemma gap_10 : eigenvalue_gap 10 == 1#5.
Proof. vm_compute. reflexivity. Qed.

Lemma gap_100 : eigenvalue_gap 100 == 1#50.
Proof. vm_compute. reflexivity. Qed.

(** Gap shrinks: gap(10) > gap(100) *)
Lemma gap_shrinks : eigenvalue_gap 100 < eigenvalue_gap 10.
Proof.
  unfold eigenvalue_gap. vm_compute. reflexivity.
Qed.

(** tr_comm_sq K is (K-1)/2 by definition; one comparison: K=10 against K=20 *)
Lemma tr_comm_sq_monotone : tr_comm_sq 10 < tr_comm_sq 20.
Proof.
  unfold tr_comm_sq. vm_compute. reflexivity.
Qed.
