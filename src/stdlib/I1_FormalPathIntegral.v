(** * I1_FormalPathIntegral.v -- Finite sums of truncated exponentials as a process
    Elements: factorial_Q, exp_approx, partition_fn, action_process
    Roles:    Z(N) = sum of N+1 truncated exponentials; M is the order of truncation
    Rules:    partial sums of exp do not decrease for x >= 0; convergence of Z is not proved here
    Status:   complete
    STATUS: 17 Qed, 0 Admitted, 0 axioms
    Author: Horsocrates | Date: March 2026
*)

From Stdlib Require Import QArith QArith_base Lia ZArith.
From Stdlib Require Import QArith.Qabs.
From Stdlib Require Import Lqa.
From ToS Require Import process.ProcessCore.
From ToS Require Import stdlib.ProcessRing.
From ToS Require Import SeriesConvergence.
Open Scope Q_scope.

(* ================================================================== *)
(*  Part I: Factorial over Q                                           *)
(* ================================================================== *)

Fixpoint fact_nat (n : nat) : positive :=
  match n with
  | 0%nat => 1%positive
  | S k => Pos.mul (Pos.of_nat (S k)) (fact_nat k)
  end.

Definition factorial_Q (n : nat) : Q := Z.pos (fact_nat n) # 1.

Lemma factorial_Q_0 : factorial_Q 0 == 1.
Proof. vm_compute. reflexivity. Qed.

Lemma factorial_Q_1 : factorial_Q 1 == 1.
Proof. vm_compute. reflexivity. Qed.

Lemma factorial_Q_2 : factorial_Q 2 == 2.
Proof. vm_compute. reflexivity. Qed.

Lemma factorial_Q_3 : factorial_Q 3 == 6.
Proof. vm_compute. reflexivity. Qed.

Lemma factorial_Q_positive : forall n, 0 < factorial_Q n.
Proof.
  intros n. unfold factorial_Q. unfold Qlt. simpl. lia.
Qed.

(* ================================================================== *)
(*  Part II: Exponential Taylor Approximation                          *)
(* ================================================================== *)

(** exp_approx x N = sum_{k=0}^{N} x^k / k! *)
Definition exp_term (x : Q) (k : nat) : Q :=
  Qpow x k / factorial_Q k.

Fixpoint exp_approx (x : Q) (N : nat) : Q :=
  match N with
  | 0%nat => 1
  | S k => exp_approx x k + exp_term x (S k)
  end.

Lemma exp_approx_0 : forall x, exp_approx x 0 == 1.
Proof. intros. simpl. lra. Qed.

Lemma exp_approx_1 : forall x, exp_approx x 1 == 1 + x.
Proof.
  intros x. simpl. unfold exp_term. simpl.
  rewrite factorial_Q_1. field.
Qed.

Lemma exp_approx_monotone : forall x N,
  0 <= x ->
  exp_approx x N <= exp_approx x (S N).
Proof.
  intros x N Hx. simpl.
  assert (H : 0 <= exp_term x (S N)).
  { unfold exp_term.
    apply Qle_shift_div_l.
    - apply factorial_Q_positive.
    - rewrite Qmult_0_l. apply Qpow_nonneg. exact Hx. }
  lra.
Qed.

(** exp(0) = 1 at any order *)
Lemma exp_zero : forall N, exp_approx 0 N == 1.
Proof.
  intros N. induction N.
  - simpl. lra.
  - simpl. rewrite IHN. unfold exp_term.
    assert (HQ : Qpow 0 (S N) == 0).
    { simpl. ring. }
    rewrite HQ. field.
    assert (Hf := factorial_Q_positive (S N)). lra.
Qed.

(* ================================================================== *)
(*  Part III: Partition Function as Process                            *)
(* ================================================================== *)

(** Action process: S(K) gives the action at configuration K *)
Definition action_process := RealProcess.

(** Partition function: Z(N) = sum of exp(-S(k)) for k=0..N
    In Q we approximate: Z(N) = sum of exp_approx(-S(k), M) *)
Definition partition_fn_term (S_action : action_process) (M : nat) (k : nat) : Q :=
  exp_approx (- S_action k) M.

Fixpoint partition_fn (S_action : action_process) (M : nat) (N : nat) : Q :=
  match N with
  | 0%nat => partition_fn_term S_action M 0%nat
  | S k => partition_fn (S_action) M k + partition_fn_term S_action M (S k)
  end.

(** Z as a RealProcess: index N = number of the last configuration added *)
Definition Z_process (S_action : action_process) (M : nat) : RealProcess :=
  fun N => partition_fn S_action M N.

(** Z at N = 0 is the single term exp_approx(-S(0), M) *)
Lemma Z_single_config : forall S_action M,
  partition_fn S_action M 0 == exp_approx (- S_action 0%nat) M.
Proof. intros. unfold partition_fn, partition_fn_term. reflexivity. Qed.

(** The truncated exponential at 0 is positive at any order *)
Lemma exp_approx_positive_for_zero : forall M,
  0 < exp_approx 0 M.
Proof.
  intros M. rewrite exp_zero. lra.
Qed.

(** Two values for the zero action *)
(** Z grows: partition_fn(0,0) = 1 <= partition_fn(0,1) = 2 *)
Lemma Z_value_00 : partition_fn (fun _ => 0) 0%nat 0%nat == 1.
Proof. vm_compute. reflexivity. Qed.

Lemma Z_value_01 : partition_fn (fun _ => 0) 0%nat 1%nat == 2.
Proof. vm_compute. reflexivity. Qed.

Lemma Z_monotone_concrete :
  partition_fn (fun _ => 0) 0%nat 0%nat <= partition_fn (fun _ => 0) 0%nat 1%nat.
Proof. rewrite Z_value_00, Z_value_01. lra. Qed.

(* ================================================================== *)
(*  Part IV: Concrete values (the Cauchy property is not proved here)  *)
(* ================================================================== *)

(** Exp term at concrete values *)
Lemma exp_term_at_0_1 : exp_term 0 1%nat == 0.
Proof. vm_compute. reflexivity. Qed.

(** Concrete: exp_approx(1/2, 3) *)
Lemma exp_half_3 : exp_approx (1#2) 3 == 79 # 48.
Proof. vm_compute. reflexivity. Qed.

(** Concrete: Z for constant action S=1, one config, M=2 *)
Lemma Z_const_action_1_M2 :
  partition_fn (const_process 1) 2 0 == 1 # 2.
Proof.
  simpl. unfold partition_fn_term, const_process.
  vm_compute. reflexivity.
Qed.

(* 24.12.2026: the counter formal_path_integral_count := 20 was removed: it did not equal the number of statements proved in this file (17). *)
