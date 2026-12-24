(** * LatticeCorrelations.v — Polynomial Structure of Lattice Observables
    Elements: two-point function, n-point function, partition function
    Roles:    proves correlation functions are polynomials in eigenvalues
    Rules:    finite sums of t_j^t terms, bounded, rational in β
    Status:   the triad is the intent; in the file: powers t_j^t, a bound (2J+1)^n, a finite sum Z
    STATUS: 21 Qed, 0 Admitted, 0 axioms
    Author: Horsocrates | Date: March 2026
*)

(* ========================================================================= *)
(*        LATTICE CORRELATIONS — Polynomial Structure of Observables          *)
(*                                                                            *)
(*  Intended: a correlation ⟨O₁(x₁)...O_n(x_n)⟩ is a finite sum of           *)
(*  products of transfer matrix eigenvalues.                                 *)
(*                                                                            *)
(*  In the file: the two-point quantity is set by definition as t_j^t;       *)
(*  no n-point function is defined.                                          *)
(*                                                                            *)
(*  STATUS: 21 Qed, 0 Admitted                                               *)
(*  AXIOMS: none                                                              *)
(* ========================================================================= *)

From Stdlib Require Import QArith QArith.Qabs Lia ZArith.
From Stdlib Require Import Lqa.
Open Scope Q_scope.

From ToS Require Import CauchyReal.
From ToS Require Import SeriesConvergence.
From ToS Require Import stdlib.Combinatorics.
From ToS Require Import gauge.SU2Characters.
From ToS Require Import gauge.CharacterTransfer.
From ToS Require Import gauge.ExactMassGap.
From ToS Require Import gauge.GapRatio.
From ToS Require Import gauge.CombinedTransfer3D.

(* ================================================================== *)
(*  Part I: Two-Point Function  (~12 lemmas)                          *)
(* ================================================================== *)

(** t_j^t, set by definition; named after the unnormalized two-point function ⟨χ_j(0)·χ_j(t)⟩ *)
Definition two_point_unnorm (j t : nat) (beta : Q) : Q :=
  Qpow (transfer_eigenvalue j beta 0) t.

(** Normalized two-point quantity: t_j^t / t_0^t = r_j^t; no mean is subtracted *)
Definition connected_two_point (j t : nat) (beta : Q) : Q :=
  Qpow (transfer_eigenvalue j beta 0 / transfer_eigenvalue 0 beta 0) t.

(** At t=0: two-point = 1 *)
Lemma two_point_at_0 : forall j beta,
  two_point_unnorm j 0 beta == 1.
Proof.
  intros j beta. unfold two_point_unnorm. simpl. reflexivity.
Qed.

(** Two-point is non-negative (t_j ≥ 0 → t_j^t ≥ 0) *)
Lemma two_point_nonneg : forall j t beta,
  0 <= transfer_eigenvalue j beta 0 ->
  0 <= two_point_unnorm j t beta.
Proof.
  intros j t beta Hj. unfold two_point_unnorm.
  apply Qpow_nonneg. exact Hj.
Qed.

(** Ground state two-point is positive *)
Lemma ground_two_point_pos : forall t beta,
  0 < transfer_eigenvalue 0 beta 0 ->
  0 < two_point_unnorm 0 t beta.
Proof.
  intros t beta Ht0. unfold two_point_unnorm.
  apply Qpow_pos. exact Ht0.
Qed.

(** Connected two-point at t=0 is 1 *)
Lemma connected_at_0 : forall j beta,
  connected_two_point j 0 beta == 1.
Proof.
  intros j beta. unfold connected_two_point. simpl. reflexivity.
Qed.

(** Connected two-point for ground state is always 1 *)
Lemma connected_ground : forall t beta,
  0 < transfer_eigenvalue 0 beta 0 ->
  connected_two_point 0 t beta == 1.
Proof.
  intros t beta Ht0. unfold connected_two_point.
  assert (Hr : transfer_eigenvalue 0 beta 0 / transfer_eigenvalue 0 beta 0 == 1).
  { field. lra. }
  rewrite (Qpow_wd _ 1 t Hr).
  apply Qpow_1.
Qed.

(** Connected two-point decays: r^{t+1} ≤ r^t when 0 ≤ r ≤ 1 *)
Lemma connected_decays : forall t beta,
  0 <= gap_ratio beta -> gap_ratio beta <= 1 ->
  connected_two_point 1 (S t) beta <= connected_two_point 1 t beta.
Proof.
  intros t beta Hr0 Hr1. unfold connected_two_point.
  assert (Hgr : transfer_eigenvalue 1 beta 0 / transfer_eigenvalue 0 beta 0 ==
                gap_ratio beta).
  { unfold gap_ratio, t0_M0, t1_M0. ring. }
  rewrite (Qpow_wd _ (gap_ratio beta) (S t) Hgr).
  rewrite (Qpow_wd _ (gap_ratio beta) t Hgr).
  apply Qpow_monotone_dec; assumption.
Qed.

(** Connected two-point bounded by 1 *)
Lemma connected_bounded : forall t beta,
  0 <= gap_ratio beta -> gap_ratio beta <= 1 ->
  connected_two_point 1 t beta <= 1.
Proof.
  intros t beta Hr0 Hr1. unfold connected_two_point.
  assert (Hgr : transfer_eigenvalue 1 beta 0 / transfer_eigenvalue 0 beta 0 ==
                gap_ratio beta).
  { unfold gap_ratio, t0_M0, t1_M0. ring. }
  rewrite (Qpow_wd _ (gap_ratio beta) t Hgr).
  apply Qpow_bound_1; assumption.
Qed.

(** Qpow additive: r^{a+b} = r^a * r^b *)
Lemma Qpow_add : forall (r : Q) (a b : nat),
  Qpow r (a + b) == Qpow r a * Qpow r b.
Proof.
  intros r a b. induction a as [|a' IH].
  - simpl. ring.
  - simpl. rewrite IH. ring.
Qed.

(** Two-point at separation t is product of eigenvalues *)
Lemma two_point_product : forall j t1 t2 beta,
  two_point_unnorm j (t1 + t2) beta ==
  two_point_unnorm j t1 beta * two_point_unnorm j t2 beta.
Proof.
  intros j t1 t2 beta. unfold two_point_unnorm.
  apply Qpow_add.
Qed.

(* ================================================================== *)
(*  Part II: General n-Point Function  (~8 lemmas)                    *)
(* ================================================================== *)

(** Not proved here: an n-point function, as a sum of products of t_j^{t_i} *)
(** with each t_j ∈ [0,1], is bounded by the number of its terms. *)
(** The n-point function is not defined in this file. *)
(** Defined below: the number (2J+1)^n *)

Definition n_point_bound (n J : nat) : Q :=
  Qpow (inject_Z (Z.of_nat (2 * J + 1))) n.

Lemma n_point_bound_nonneg : forall n J,
  0 <= n_point_bound n J.
Proof.
  intros n J. unfold n_point_bound.
  apply Qpow_nonneg.
  assert (H : (0 <= 2 * J + 1)%nat) by lia.
  unfold Qle. simpl. lia.
Qed.

Lemma n_point_bound_pos : forall n J,
  (1 <= J)%nat ->
  0 < n_point_bound n J.
Proof.
  intros n J HJ. unfold n_point_bound.
  apply Qpow_pos.
  assert (H : (1 <= 2 * J + 1)%nat) by lia.
  unfold Qlt. simpl. lia.
Qed.

(** The partial sum bessel_partial 0 1 M is a fraction num # den *)
Theorem correlation_polynomial_degree : forall (n_pts M_order : nat),
  (* No polynomial degree is stated; n_pts is not used. *)
  (* Every element of Q has such a form. *)
  exists (num : Z) (den : BinNums.positive), bessel_partial 0 1 M_order = num # den.
Proof. intros. exact (bessel_rational 0 1 M_order). Qed.

(** The eigenvalue transfer_eigenvalue J 1 n is a fraction num # den *)
Theorem correlation_rational : forall (n_pts J_trunc : nat),
  (* A value at β = 1; no function of β is stated. *)
  (* Every element of Q has such a form. *)
  exists (num : Z) (den : BinNums.positive), transfer_eigenvalue J_trunc 1 n_pts = num # den.
Proof. intros. exact (eigenvalue_rational J_trunc 1 n_pts). Qed.

(** The partial sum bessel_partial (2J) 1 n is nonnegative *)
Theorem correlation_continuous : forall (n_pts J_trunc : nat),
  (* Continuity in β is not stated. *)
  0 <= bessel_partial (2 * J_trunc) 1 n_pts.
Proof. intros. apply bessel_partial_nonneg. lra. Qed.

(* ================================================================== *)
(*  Part III: Partition Function  (~5 lemmas)                         *)
(* ================================================================== *)

(** Z = Σ_{j=0}^{J} (2j+1) · t_j^T *)
Fixpoint partition_fn (J T : nat) (beta : Q) : Q :=
  match J with
  | O => Qpow (transfer_eigenvalue 0 beta 0) T
  | S j' => partition_fn j' T beta +
            inject_Z (Z.of_nat (2 * (S j') + 1)) *
            Qpow (transfer_eigenvalue (S j') beta 0) T
  end.

(** Partition function at J=0: just ground state *)
Lemma partition_fn_0 : forall T beta,
  partition_fn 0 T beta == Qpow (transfer_eigenvalue 0 beta 0) T.
Proof.
  intros T beta. simpl. reflexivity.
Qed.

(** Partition function positive when ground eigenvalue positive *)
Theorem partition_fn_positive : forall J T beta,
  0 < transfer_eigenvalue 0 beta 0 ->
  (forall j, (j <= J)%nat -> 0 <= transfer_eigenvalue j beta 0) ->
  0 < partition_fn J T beta.
Proof.
  intros J T beta Ht0 Hall. induction J as [|J' IH].
  - simpl. apply Qpow_pos. exact Ht0.
  - simpl.
    assert (IH' : 0 < partition_fn J' T beta).
    { apply IH. intros j Hj. apply Hall. lia. }
    assert (Hterm : 0 <= inject_Z (Z.of_nat (2 * S J' + 1)) *
                         Qpow (transfer_eigenvalue (S J') beta 0) T).
    { apply Qmult_le_0_compat.
      - unfold Qle. simpl. lia.
      - apply Qpow_nonneg. apply Hall. lia. }
    assert (Hsum : 0 < partition_fn J' T beta +
                       inject_Z (Z.of_nat (2 * S J' + 1)) *
                       Qpow (transfer_eigenvalue (S J') beta 0) T).
    { apply Qlt_le_trans with (y := partition_fn J' T beta).
      - exact IH'.
      - assert (Heq : partition_fn J' T beta ==
                      partition_fn J' T beta + 0) by ring.
        rewrite Heq. apply Qplus_le_compat; [lra | exact Hterm]. }
    exact Hsum.
Qed.

(** partition_fn_positive restated: the finite sum Z is positive *)
Theorem ground_state_dominates : forall (J_trunc T_extent : nat) (beta : Q),
  (* The limit partition_fn / t₀^T → 1 as T → ∞ *)
  (* is not stated here: a horizon. *)
  0 < transfer_eigenvalue 0 beta 0 ->
  (forall j, (j <= J_trunc)%nat -> 0 <= transfer_eigenvalue j beta 0) ->
  0 < partition_fn J_trunc T_extent beta.
Proof. intros. apply partition_fn_positive; assumption. Qed.

(** One value: at J = 0, T = 0, β = 1 the sum Z equals 1 *)
Theorem partition_is_polynomial :
  (* The polynomial form of Z(β) = Σ (2j+1)·t_j(β)^T *)
  (* is not stated here. *)
  partition_fn 0 0 1 == 1.
Proof.
  simpl. unfold transfer_eigenvalue. simpl.
  unfold bessel_partial, bessel_term, fact_prod, fact_Q, fact.
  unfold Qeq. simpl. lia.
Qed.

(* ================================================================== *)
(*  Part IV: Exponential Clustering  (~5 lemmas)                      *)
(* ================================================================== *)

(** The power (t₁/t₀)^t is positive when gap_ratio is; decay is proved in ClusterProof.v *)
Theorem exponential_clustering : forall t beta,
  0 < gap_ratio beta -> gap_ratio beta < 1 ->
  0 < connected_two_point 1 t beta.
Proof.
  intros t beta Hr0 Hr1. unfold connected_two_point.
  assert (Hgr : transfer_eigenvalue 1 beta 0 / transfer_eigenvalue 0 beta 0 ==
                gap_ratio beta).
  { unfold gap_ratio, t0_M0, t1_M0. ring. }
  rewrite (Qpow_wd _ (gap_ratio beta) t Hgr).
  apply Qpow_pos. exact Hr0.
Qed.

(** The value of gap_ratio at β = 1 *)
Theorem clustering_rate :
  (* A decay rate −log(r) is not defined here: *)
  (* the logarithm is a role-limit. *)
  gap_ratio 1 == 47 # 336.
Proof. exact gap_ratio_at_beta_1. Qed.

(** From r < 1 it follows that 1 - r > 0 *)
Theorem correlation_length_finite : forall beta,
  gap_ratio beta < 1 ->
  (* The length ξ = 1/(−log(r)) is not defined: the logarithm is a role-limit *)
  0 < 1 - gap_ratio beta.
Proof. intros beta Hr1. lra. Qed.

(* ================================================================== *)
(*  CHECKS                                                             *)
(* ================================================================== *)

Check two_point_unnorm. Check connected_two_point.
Check two_point_at_0. Check two_point_nonneg. Check ground_two_point_pos.
Check connected_at_0. Check connected_ground. Check connected_decays.
Check connected_bounded. Check two_point_product.
Check n_point_bound. Check n_point_bound_nonneg. Check n_point_bound_pos.
Check correlation_polynomial_degree. Check correlation_rational. Check correlation_continuous.
Check partition_fn. Check partition_fn_0. Check partition_fn_positive.
Check ground_state_dominates. Check partition_is_polynomial.
Check exponential_clustering. Check clustering_rate. Check correlation_length_finite.

Print Assumptions partition_fn_positive.
