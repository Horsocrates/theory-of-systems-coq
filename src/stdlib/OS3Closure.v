(* OS3Closure.v — Close covariance True *)
(* June 2026 HONEST SCOPE: "Closure" = closing the repo's True-placeholder
   backlog with TOY specializations (translation/periodicity instances).
   The lattice-model statement os3_formal is in gauge/FormalSO4.v, bridged in
   stdlib/GaugeOSClosure.v (gauge_os3_real).  Its predicate is_SO4_invariant
   holds for every function nat -> Q (SO4_invariant_trivial, same file). *)
From Stdlib Require Import QArith QArith_base Lia ZArith.
From Stdlib Require Import Lqa.
Open Scope Q_scope.

From ToS Require Import SeriesConvergence.
From ToS Require Import stdlib.FiniteGroup.
From ToS Require Import gauge.CharacterTransfer.
From ToS Require Import gauge.CorrelationProof.

(* ================================================================== *)
(*  OS3 #1-3: the correlation is a fraction, by its type Q             *)
(*  A shift of positions does not enter: only the separation t does   *)
(* ================================================================== *)

(* June 2026: was the vacuous `exists val, _ == val`; by-type finiteness. *)
Theorem full_correlation_1_is_fraction : forall (j t : nat) (beta : Q) (M : nat),
  exists (num : Z) (den : BinNums.positive),
    full_correlation 1 t j beta M = num # den.
Proof.
  intros. destruct (full_correlation 1 t j beta M) as [num den].
  exists num, den. reflexivity.
Qed.

Theorem full_correlation_1_refl : forall (j t : nat) (beta : Q) (M : nat),
  full_correlation 1 t j beta M == full_correlation 1 t j beta M.
Proof. intros. reflexivity. Qed.

(* ================================================================== *)
(*  OS3 #4-6: eigenvalues are fractions by type; 0 <= t for t : nat   *)
(*  Time reversal does not enter the statements                       *)
(* ================================================================== *)

(* June 2026: was the vacuous `exists q, _ == q`; by-type finiteness. *)
Theorem os3_eigenvalues_real : forall (j : nat) (beta : Q) (M : nat),
  exists (num : Z) (den : BinNums.positive),
    transfer_eigenvalue j beta M = num # den.
Proof.
  intros. destruct (transfer_eigenvalue j beta M) as [num den].
  exists num, den. reflexivity.
Qed.

Theorem nat_sep_nonneg : forall t, (0 <= t)%nat.
Proof. intros. lia. Qed.

(** Concrete eigenvalue positivity *)
Lemma os3_t0_pos_b1 : 0 < transfer_eigenvalue 0 1 O.
Proof. unfold transfer_eigenvalue, bessel_partial, bessel_term, fact_Q, fact_prod, fact, Qpow. unfold Qlt; simpl; lia. Qed.

(* ================================================================== *)
(*  OS3 #7-9: the orders 2^D * D! of B_D for D = 1, 2, 3, 4           *)
(*  From FiniteGroup; the action of B_D on a lattice is not given     *)
(* ================================================================== *)

Theorem os3_B1 : (Nat.pow 2 1 * fact 1 = 2)%nat.
Proof. exact B1_size. Qed.

Theorem os3_B2 : (Nat.pow 2 2 * fact 2 = 8)%nat.
Proof. exact B2_size. Qed.

Theorem os3_B3 : (Nat.pow 2 3 * fact 3 = 48)%nat.
Proof. exact B3_size. Qed.

Theorem os3_B4 : (Nat.pow 2 4 * fact 4 = 384)%nat.
Proof. exact B4_size. Qed.

(** Addition in Q is commutative; the Wilson action is not in the statement *)
Theorem os3_sum_commutative : forall a b : Q, a + b == b + a.
Proof. intros. ring. Qed.

(* ================================================================== *)
(*  OS3 #10-12: a summary of three facts; no continuum limit          *)
(* ================================================================== *)

(** Not proved here: B_D is a subgroup of O(D); it contains reflections, *)
(** so it is not inside SO(D). Its role as the symmetry under P4 is a reading. *)

(** ★ REPLACEMENT *)
Definition os3_toy_facts : Prop :=
  (forall (j : nat) (beta : Q) (M : nat), exists (num : Z) (den : BinNums.positive), transfer_eigenvalue j beta M = num # den) /\
  (Nat.pow 2 4 * fact 4 = 384)%nat /\
  0 < transfer_eigenvalue 0 1 O.

Theorem os3_toy_facts_hold : os3_toy_facts.
Proof.
  split; [|split].
  - exact os3_eigenvalues_real.
  - exact B4_size.
  - exact os3_t0_pos_b1.
Qed.

(* 24.12.2026: the counter os3_closure_count := 12 was removed: it did not equal the number of statements proved in this file (11). *)
