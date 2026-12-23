(** * ProcessRGHigherOrder.v - Higher-Order RG Corrections

    Theory of Systems - Phase 31: Higher-Order RG (File 1)

    Elements: transfer_eigenvalue, spectral_gap, blocked_t1, rg_gap_chain
    Roles:    values at the cut-offs M=0 and M=1 compared at beta=1
    Rules:    gap at M=1 exceeds gap at M=0; t_1^2 < 1 at M=0 and M=1
    Status:   complete

    At M=0: t_1 = I_2 - I_4 (leading Bessel terms), crude RG.
    At M=1: additional Bessel terms increase t_1 and the gap.
    The cut-off M=2 is not treated in this file.
    An upper bound of the correction from M=0 to M=1 is not stated.

    STATUS: 17 Qed, 0 Admitted
    Author: Horsocrates | Date: March 2026
*)

From Stdlib Require Import QArith QArith.Qabs Lia ZArith.
From Stdlib Require Import Lqa.

Open Scope Q_scope.

From ToS Require Import process.ProcessCore.
From ToS Require Import process.ProcessBlocking.
From ToS Require Import process.ProcessRGFlow.
From ToS Require Import gauge.CharacterTransfer.
From ToS Require Import gauge.SpectralGapCorrect.

(* ================================================================== *)
(*  Part I: Eigenvalues at Higher M  (~6 lemmas)                      *)
(* ================================================================== *)

(** t_0(beta=1, M=0) = 7/8 *)
Lemma t0_M0_beta1 : transfer_eigenvalue 0 1 0 == 7 # 8.
Proof. vm_compute. reflexivity. Qed.

(** t_1(beta=1, M=0) = 47/384 *)
Lemma t1_M0_beta1 : transfer_eigenvalue 1 1 0 == 47 # 384.
Proof. vm_compute. reflexivity. Qed.

(** t_1 is positive at M=1 *)
Lemma t1_M1_positive : 0 < transfer_eigenvalue 1 1 1.
Proof. vm_compute. reflexivity. Qed.

(** t_0 is positive at M=1 *)
Lemma t0_M1_positive : 0 < transfer_eigenvalue 0 1 1.
Proof. vm_compute. reflexivity. Qed.

(** Adding Bessel terms increases t_1 (more positive corrections) *)
Lemma t1_increases_M0_M1 :
  transfer_eigenvalue 1 1 0 < transfer_eigenvalue 1 1 1.
Proof. vm_compute. reflexivity. Qed.

(** The spectral gap increases from M=0 to M=1 *)
Lemma gap_increases_M0_M1 :
  spectral_gap 1 1 0 < spectral_gap 1 1 1.
Proof. vm_compute. reflexivity. Qed.

(* ================================================================== *)
(*  Part II: Blocked Eigenvalues at Higher M  (~6 lemmas)             *)
(* ================================================================== *)

(** Squared eigenvalue: t_1 after one blocking step *)
Definition blocked_t1 (beta : Q) (M : nat) : Q :=
  transfer_eigenvalue 1 beta M * transfer_eigenvalue 1 beta M.

(** Blocked t_1 is nonneg (square) *)
Lemma blocked_t1_nonneg : forall beta M,
  0 <= blocked_t1 beta M.
Proof.
  intros beta M. unfold blocked_t1.
  destruct (Qlt_le_dec (transfer_eigenvalue 1 beta M) 0).
  - assert (Hneg : transfer_eigenvalue 1 beta M < 0) by lra.
    assert (Hprod : 0 < (-(transfer_eigenvalue 1 beta M)) *
                        (-(transfer_eigenvalue 1 beta M))).
    { apply Qmult_lt_0_compat; lra. }
    assert (Heq : (-(transfer_eigenvalue 1 beta M)) *
                  (-(transfer_eigenvalue 1 beta M)) ==
                  transfer_eigenvalue 1 beta M *
                  transfer_eigenvalue 1 beta M) by ring.
    lra.
  - apply Qmult_le_0_compat; lra.
Qed.

(** Blocked t_1 at M=0 is small *)
Lemma blocked_t1_M0_small : blocked_t1 1 0 < 1 # 50.
Proof. unfold blocked_t1. vm_compute. reflexivity. Qed.

(** Blocked t_1 at M=0 is less than 1 *)
Lemma blocked_t1_M0_lt_1 : blocked_t1 1 0 < 1.
Proof. unfold blocked_t1. vm_compute. reflexivity. Qed.

(** Blocked t_1 at M=1 is also less than 1 *)
Lemma blocked_t1_M1_lt_1 : blocked_t1 1 1 < 1.
Proof. unfold blocked_t1. vm_compute. reflexivity. Qed.

(** Higher M gives larger blocked eigenvalue (more terms) *)
Lemma blocked_t1_M0_lt_M1 : blocked_t1 1 0 < blocked_t1 1 1.
Proof. unfold blocked_t1. vm_compute. reflexivity. Qed.

(* ================================================================== *)
(*  Part III: RG Gap Chain at Higher M  (~3 lemmas)                   *)
(* ================================================================== *)

(** Gap chain: track |1 - t_1^(2^n)| through iterated blocking *)
Definition rg_gap_chain (beta : Q) (M : nat) (n : nat) : Q :=
  Qabs (1 - n_blocked_eigenvalue 1 beta M n).

(** Initial gap (n=0): |1 - t_1| *)
Lemma rg_gap_chain_0_M0 :
  rg_gap_chain 1 0 0%nat == Qabs (1 - transfer_eigenvalue 1 1 0).
Proof. unfold rg_gap_chain, n_blocked_eigenvalue. reflexivity. Qed.

(** After one blocking (n=1): gap grows (closer to 1) *)
Lemma rg_gap_chain_grows_M0 :
  rg_gap_chain 1 0 0%nat < rg_gap_chain 1 0 1%nat.
Proof. unfold rg_gap_chain, n_blocked_eigenvalue. vm_compute. reflexivity. Qed.

(** The gap chain at M=1 starts farther from the maximum (gap=1) than at M=0 *)
(** rg_gap_chain measures |1 - t_1^(2^n)|, larger = closer to gap=1 *)
Lemma rg_gap_chain_M1_vs_M0 :
  rg_gap_chain 1 1 0%nat < rg_gap_chain 1 0 0%nat.
Proof. unfold rg_gap_chain, n_blocked_eigenvalue. vm_compute. reflexivity. Qed.

(* ================================================================== *)
(*  Part IV: Physical Interpretation  (~3 lemmas)                     *)
(* ================================================================== *)

(** At beta=1 the gap at M=1 is greater than the gap at M=0 *)
(** (same statement as gap_increases_M0_M1) *)
(** The size of the difference is not bounded in this file *)
Theorem higher_order_perturbative :
  (* At beta=1: gap(M=1) - gap(M=0) is positive *)
  (* Whether M=0 is a good approximation is not stated; *)
  (* M >= 2 is not treated *)
  spectral_gap 1 1 0 < spectral_gap 1 1 1.
Proof. apply gap_increases_M0_M1. Qed.

(** At beta=1 the squares of t_1 at M=0 and M=1 are less than 1 *)
Theorem rg_chain_universal :
  (* Not proved here: for each M, t_1^(2^n) -> 0 *)
  (* and therefore gap chain -> 1 (a role-limit). *)
  (* At M=1 the chain starts farther from 1: rg_gap_chain_M1_vs_M0 *)
  blocked_t1 1 0 < 1 /\ blocked_t1 1 1 < 1.
Proof.
  split.
  - apply blocked_t1_M0_lt_1.
  - apply blocked_t1_M1_lt_1.
Qed.

(** Phase 31 File 1 complete *)
Theorem phase_31_file1 :
  (* The statement is only: rg_step 4 == 4. Proved above at beta=1: *)
  (* t_0 and t_1 at M=0 are exact fractions; *)
  (* the gap at M=1 is greater than at M=0; *)
  (* the squares of t_1 at M=0 and M=1 are below 1 *)
  rg_step 4 == 4.
Proof. apply rg_fixed_point_4. Qed.
