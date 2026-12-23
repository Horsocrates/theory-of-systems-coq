(** * EntropyTransferConnection.v -- the number 1 - t1/t0 at beta = 1 and beta = 2
    Elements: gap_as_entropy, entropy_unifies_gauge_and_dynamics
    Roles:    gap_as_entropy is a name; equality with an entropy is not proved
    Rules:    1 - t1/t0 = 289/336 at beta = 1 and 1/12 at beta = 2
    Status:   Stdlib
    STATUS: 8 Qed, 0 Admitted, 0 new axioms
    Author: Horsocrates | Date: March 2026
*)

From Stdlib Require Import QArith Qabs Lia ZArith.
From Stdlib Require Import Lqa.
From ToS Require Import stdlib.LyapunovProcess.
From ToS Require Import stdlib.TopologicalEntropy.
From ToS Require Import stdlib.EntropyProcess.
From ToS Require Import gauge.CharacterTransfer.
From ToS Require Import gauge.ExactMassGap.

Open Scope Q_scope.

(* ================================================================== *)
(*  TRANSFER MATRIX ↔ ENTROPY                                         *)
(* ================================================================== *)

(** WHAT IS COMPUTED:
    Transfer matrix eigenvalues at M = 0: t0_M0 β and t1_M0 β
    gap_as_entropy β = 1 - t1_M0 β / t0_M0 β
    The usual mass gap is -ln(λ₁/λ₀), a role-limit

    The two differ: at β = 1 the first is 289/336 ≈ 0.8601,
    the second is 1.9670 (numerical value, not a theorem).

    No topological entropy of a system
    is attached to the gap in this file. *)

(** The number 1 - t1/t0, the first-order form of -ln(t1/t0) *)
Definition gap_as_entropy (beta : Q) : Q :=
  1 - t1_M0 beta / t0_M0 beta.

(** At β=1: t0 = 7/8, t1 = 47/384, ratio = 47/336 *)
Lemma gap_entropy_at_1 :
  gap_as_entropy 1 == 1 - (47#384) / (7#8).
Proof.
  unfold gap_as_entropy.
  rewrite t0_at_beta_1, t1_at_beta_1. reflexivity.
Qed.

Lemma gap_entropy_at_1_value :
  gap_as_entropy 1 == 289#336.
Proof.
  unfold gap_as_entropy, t0_M0, t1_M0, transfer_eigenvalue.
  vm_compute. reflexivity.
Qed.

Lemma gap_entropy_positive : 0 < gap_as_entropy 1.
Proof.
  rewrite gap_entropy_at_1_value. lra.
Qed.

(** Gap as entropy process: at each β, exact Q *)
Definition gap_entropy_process (K : nat) : Q :=
  gap_as_entropy (1 + inject_Z (Z.of_nat K) * (1#10)).

Lemma gap_entropy_process_0 : gap_entropy_process 0 == gap_as_entropy 1.
Proof.
  unfold gap_entropy_process, gap_as_entropy. simpl.
  reflexivity.
Qed.

(** STRING TENSION: not defined in this file
    and not compared with an entropy here;
    see string_tension in gauge/StrongCoupling.v *)

(** ENTROPY NUMBERS OF THE SUMMARY:
    tent_lyapunov, h_top_tent and h_full_process 0
    are one number, ln2_approx = 2/3,
    by definition, so their equality
    is not a theorem about systems.

    The number 289/336 is a different one.
    No equality between it and the entropies is stated.
    Gauge theory and interval maps
    are linked here by names only. *)

Theorem entropy_unifies_gauge_and_dynamics :
  (* Both sides are ln2_approx by definition *)
  tent_lyapunov == h_top_tent /\
  (* 1 - t1/t0 at beta = 1 is positive *)
  0 < gap_as_entropy 1 /\
  (* Both sides are ln2_approx by definition *)
  h_full_process 0 == tent_lyapunov.
Proof.
  split; [|split].
  - unfold tent_lyapunov, h_top_tent. reflexivity.
  - exact gap_entropy_positive.
  - unfold h_full_process. reflexivity.
Qed.

(** The value at beta = 2; it is below the value at beta = 1 (gap_entropy_decreases) *)
Lemma gap_entropy_at_2 :
  gap_as_entropy 2 == 1#12.
Proof.
  unfold gap_as_entropy, t0_M0, t1_M0, transfer_eigenvalue.
  vm_compute. reflexivity.
Qed.

Theorem gap_entropy_decreases :
  gap_as_entropy 2 < gap_as_entropy 1.
Proof.
  rewrite gap_entropy_at_1_value, gap_entropy_at_2. lra.
Qed.

(** Summary: the value at beta = 1, its sign, and the comparison with beta = 2 *)
Theorem transfer_entropy_synthesis :
  gap_as_entropy 1 == 289#336 /\
  0 < gap_as_entropy 1 /\
  gap_as_entropy 2 < gap_as_entropy 1.
Proof.
  split; [|split].
  - exact gap_entropy_at_1_value.
  - exact gap_entropy_positive.
  - exact gap_entropy_decreases.
Qed.
