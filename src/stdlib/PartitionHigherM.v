(** * PartitionHigherM.v -- Higher-M partition function convergence
    Elements: Z_at_M, transfer eigenvalues, gap at higher M
    Roles:    Compare the two-term sum Z at M = 0, 1, 2 (beta = 1); convergence is not proved
    Rules:    Z grows from M=0 to M=2, the increment shrinks; the M=0 value is about 19% below the role-limit
    Status:   Stdlib
    STATUS: 14 Qed, 0 Admitted, 0 new axioms
    Author: Horsocrates | Date: March 2026
*)

From Stdlib Require Import QArith Lia ZArith.
From Stdlib Require Import Qabs.
From Stdlib Require Import Lqa.

Open Scope Q_scope.

(* ================================================================== *)
(*  REPLICATE BESSEL INFRASTRUCTURE (from CharacterTransfer.v (removed on 2027-01-01))          *)
(* ================================================================== *)

(** Replicated from SeriesConvergence.v *)
Fixpoint Qpow (q : Q) (n : nat) : Q :=
  match n with
  | O => 1
  | S n' => q * Qpow q n'
  end.

(** Replicated to avoid stale .vo chain *)
Definition fact_Q_local (n : nat) : Q := inject_Z (Z.of_nat (fact n)).
Definition fact_prod_local (m n : nat) : Q := fact_Q_local m * fact_Q_local n.

Definition bessel_term_local (n m : nat) (beta : Q) : Q :=
  Qpow (beta / 2) (n + 2 * m) / fact_prod_local m (n + m).

Fixpoint bessel_partial_local (n : nat) (beta : Q) (M : nat) : Q :=
  match M with
  | O => bessel_term_local n 0 beta
  | S M' => bessel_partial_local n beta M' + bessel_term_local n (S M') beta
  end.

Definition transfer_eig_local (j : nat) (beta : Q) (M : nat) : Q :=
  bessel_partial_local (2 * j) beta M - bessel_partial_local (2 * j + 2) beta M.

(* ================================================================== *)
(*  PARTITION FUNCTION AT VARIOUS M                                     *)
(* ================================================================== *)

(** Z(beta) = Σ_j (2j+1) * t_j(beta)
    For SU(2): Z = t0 + 3*t1 + 5*t2 + ...
    Truncated to first 2 terms (j=0,1) which captures most of the sum. *)

Definition Z_at_M (beta : Q) (M : nat) : Q :=
  transfer_eig_local 0 beta M + 3 * transfer_eig_local 1 beta M.

(** Z at M=0 (existing result, replicated) *)
Lemma Z_M0_at_1 : Z_at_M 1 0 == 159 # 128.
Proof. unfold Z_at_M, transfer_eig_local, bessel_partial_local,
       bessel_term_local, fact_prod_local, fact_Q_local.
       vm_compute. reflexivity. Qed.

(** Z_M0 > 0 *)
Lemma Z_M0_positive : 0 < Z_at_M 1 0.
Proof. rewrite Z_M0_at_1. lra. Qed.

(** Z_M1 > 1 *)
Lemma Z_M1_gt_1 : 1 < Z_at_M 1 1.
Proof.
  unfold Z_at_M, transfer_eig_local, bessel_partial_local,
         bessel_term_local, fact_prod_local, fact_Q_local.
  unfold Qlt. rewrite <- Z.ltb_lt. vm_compute. reflexivity.
Qed.

(* ================================================================== *)
(*  Z AT M = 0, 1, 2                                                  *)
(* ================================================================== *)

(** Z(M=1) > Z(M=0): adding Bessel terms increases partition function *)
Lemma Z_M1_gt_M0 : Z_at_M 1 0 < Z_at_M 1 1.
Proof.
  unfold Z_at_M, transfer_eig_local, bessel_partial_local,
         bessel_term_local, fact_prod_local, fact_Q_local.
  unfold Qlt. rewrite <- Z.ltb_lt. vm_compute. reflexivity.
Qed.

(** Z(M=2) > Z(M=1) *)
Lemma Z_M2_gt_M1 : Z_at_M 1 1 < Z_at_M 1 2.
Proof.
  unfold Z_at_M, transfer_eig_local, bessel_partial_local,
         bessel_term_local, fact_prod_local, fact_Q_local.
  unfold Qlt. rewrite <- Z.ltb_lt. vm_compute. reflexivity.
Qed.

(* ================================================================== *)
(*  IMPROVEMENT DIMINISHES                                              *)
(* ================================================================== *)

(** M0→M1 jump is larger than M1→M2 jump (diminishing returns) *)
Lemma improvements_diminish :
  Z_at_M 1 2 - Z_at_M 1 1 < Z_at_M 1 1 - Z_at_M 1 0.
Proof.
  unfold Z_at_M, transfer_eig_local, bessel_partial_local,
         bessel_term_local, fact_prod_local, fact_Q_local.
  unfold Qlt, Qminus, Qplus, Qopp. rewrite <- Z.ltb_lt. vm_compute. reflexivity.
Qed.

(* ================================================================== *)
(*  TRANSFER EIGENVALUES AT HIGHER M                                    *)
(* ================================================================== *)

(** t0 at M=0 (beta=1): replicated from CharacterTransfer (removed on 2027-01-01) *)
Lemma t0_M0 : transfer_eig_local 0 1 0 == 7 # 8.
Proof. unfold transfer_eig_local, bessel_partial_local,
       bessel_term_local, fact_prod_local, fact_Q_local.
       vm_compute. reflexivity. Qed.

(** t0 increases from M=0 to M=1 *)
Lemma t0_M1_gt_M0 : transfer_eig_local 0 1 0 < transfer_eig_local 0 1 1.
Proof.
  unfold transfer_eig_local, bessel_partial_local,
         bessel_term_local, fact_prod_local, fact_Q_local.
  unfold Qlt. rewrite <- Z.ltb_lt. vm_compute. reflexivity.
Qed.

(** t1 increases from M=0 to M=1 *)
Lemma t1_M1_gt_M0 : transfer_eig_local 1 1 0 < transfer_eig_local 1 1 1.
Proof.
  unfold transfer_eig_local, bessel_partial_local,
         bessel_term_local, fact_prod_local, fact_Q_local.
  unfold Qlt. rewrite <- Z.ltb_lt. vm_compute. reflexivity.
Qed.

(** Mass gap at M=0 is positive *)
Definition gap_M0 : Q := transfer_eig_local 0 1 0 - transfer_eig_local 1 1 0.

Lemma gap_M0_positive : 0 < gap_M0.
Proof.
  unfold gap_M0, transfer_eig_local, bessel_partial_local,
         bessel_term_local, fact_prod_local, fact_Q_local.
  unfold Qlt. rewrite <- Z.ltb_lt. vm_compute. reflexivity.
Qed.

(** Mass gap at M=1 is positive *)
Definition gap_M1 : Q := transfer_eig_local 0 1 1 - transfer_eig_local 1 1 1.

Lemma gap_M1_positive : 0 < gap_M1.
Proof.
  unfold gap_M1, transfer_eig_local, bessel_partial_local,
         bessel_term_local, fact_prod_local, fact_Q_local.
  unfold Qlt. rewrite <- Z.ltb_lt. vm_compute. reflexivity.
Qed.

(** Mass gap at M=2 is positive *)
Definition gap_M2 : Q := transfer_eig_local 0 1 2 - transfer_eig_local 1 1 2.

Lemma gap_M2_positive : 0 < gap_M2.
Proof.
  unfold gap_M2, transfer_eig_local, bessel_partial_local,
         bessel_term_local, fact_prod_local, fact_Q_local.
  unfold Qlt. rewrite <- Z.ltb_lt. vm_compute. reflexivity.
Qed.

(** The gap is positive at M = 0, 1 and 2 *)
Lemma gap_persistent :
  0 < gap_M0 /\ 0 < gap_M1 /\ 0 < gap_M2.
Proof.
  split; [|split].
  - exact gap_M0_positive.
  - exact gap_M1_positive.
  - exact gap_M2_positive.
Qed.

(* ================================================================== *)
(*  SYNTHESIS                                                           *)
(* ================================================================== *)

(** Numerical values, not theorems: at beta=1 the two-term sum is 1.2422, 1.5126, 1.5289
    at M = 0, 1, 2; its role-limit is about 1.5293, and the sum over all j, a role-limit
    too, is cosh(1), about 1.5431. So 159/128 is about 19% below, M=1 about 1% below.
    For larger beta more terms are needed.

    The gap t0 - t1 is a DIFFERENCE of two eigenvalues: 0.7526, 0.9819, 0.9969 at
    M = 0, 1, 2. Its relative error at M=0 (about 25%) is larger than that of Z.
    It is positive at M = 0, 1, 2 (gap_persistent). *)

Theorem partition_convergence_summary :
  (* Z increases with M *)
  Z_at_M 1 0 < Z_at_M 1 1 /\
  Z_at_M 1 1 < Z_at_M 1 2 /\
  (* Improvements diminish *)
  (Z_at_M 1 2 - Z_at_M 1 1 < Z_at_M 1 1 - Z_at_M 1 0) /\
  (* Mass gap positive at all M tested *)
  0 < gap_M0 /\
  0 < gap_M1 /\
  0 < gap_M2.
Proof.
  split; [|split; [|split; [|split; [|split]]]].
  - exact Z_M1_gt_M0.
  - exact Z_M2_gt_M1.
  - exact improvements_diminish.
  - exact gap_M0_positive.
  - exact gap_M1_positive.
  - exact gap_M2_positive.
Qed.
