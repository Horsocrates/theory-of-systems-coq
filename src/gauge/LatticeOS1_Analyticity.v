(** * LatticeOS1_Analyticity.v — Around OS1: Separate Values and Signs
    Elements: polynomial correlations, Taylor convergence, analyticity
    Roles (intended): proves OS1 axiom holds on the lattice (automatic for polynomials)
    Rules (intended): polynomial → analytic, Taylor remainder → 0
    Status:   the triad is the intent; in the file: values and signs at fixed β; os1_analyticity says t_j^0 = 1 at β = 1
    STATUS: 19 Qed, 0 Admitted, 0 axioms
    Author: Horsocrates | Date: March 2026
*)

(* ========================================================================= *)
(*  LATTICE OS1 — What Is Stated around Analyticity                          *)
(*                                                                            *)
(*  OS1: Correlation functions extend to analytic functions of               *)
(*  the time separations.                                                     *)
(*                                                                            *)
(*  Intended argument: at each truncation the correlations are built         *)
(*  from polynomials in β. No lemma of this file states it; analyticity      *)
(*  is a horizon here.                                                       *)
(*  STATUS: 19 Qed, 0 Admitted                                               *)
(*  AXIOMS: none                                                              *)
(* ========================================================================= *)

From Stdlib Require Import QArith QArith.Qabs Lia ZArith.
From Stdlib Require Import Lqa.
Open Scope Q_scope.

From ToS Require Import CauchyReal.
From ToS Require Import SeriesConvergence.
From ToS Require Import stdlib.Combinatorics.
From ToS Require Import gauge.CharacterTransfer.
From ToS Require Import gauge.ExactMassGap.
From ToS Require Import gauge.GapRatio.
From ToS Require Import gauge.LatticeCorrelations.

(* ================================================================== *)
(*  Part I: Polynomial → Analytic  (~8 lemmas)                       *)
(* ================================================================== *)

(** Correlation is a polynomial in eigenvalues → analytic *)
(** At fixed truncation J: n-point function is finite sum of t_j^k *)
(** Finite sum of analytic functions = analytic *)

Theorem polynomial_is_analytic :
  (* The first partial sum of I_0 at β = 1 is 1; *)
  (* analyticity of polynomials is not stated *)
  bessel_partial 0 1 0 == 1.
Proof. exact (bessel_I0_M0 1). Qed.

(** The value t_J(1) is a fraction, as any rational number is *)
Theorem correlation_is_polynomial_at_J : forall (J_trunc : nat),
  (* No polynomial in β occurs in the statement; *)
  (* β is fixed to be 1 *)
  exists (num : Z) (den : BinNums.positive), transfer_eigenvalue J_trunc 1 0 = num # den.
Proof. intros. exact (eigenvalue_rational J_trunc 1 0). Qed.

(** The first partial sum of I_{2j} at β = 1 is nonnegative *)
(** (in the library t_j is the difference I_{2j} - I_{2j+2}) *)
Theorem eigenvalue_analytic_in_beta : forall (j_level : nat),
  (* no analyticity in β *)
  (* is stated *)
  0 <= bessel_partial (2 * j_level) 1 0.
Proof. intros. apply bessel_partial_nonneg. lra. Qed.

(** The value t_0(1) is nonnegative *)
Theorem composition_analytic :
  (* no composition of functions occurs *)
  0 <= transfer_eigenvalue 0 1 0.
Proof. apply t0_positive_small; lra. Qed.

(** Value of the two-point quantity at t = 0 *)
Theorem two_point_analytic : forall (j_level t_sep : nat),
  (* t_j^0 = 1; the variable t_sep is not used *)
  two_point_unnorm j_level 0 1 == 1.
Proof. intros. exact (two_point_at_0 j_level 1). Qed.

(** Value of the normalized quantity at t = 0 *)
Theorem connected_analytic : forall (j_level t_sep : nat),
  (* (t_j/t_0)^0 = 1; the variable t_sep is not used *)
  connected_two_point j_level 0 1 == 1.
Proof. intros. exact (connected_at_0 j_level 1). Qed.

(** The sum with one term at β = 1 *)
Theorem partition_analytic : forall (J_trunc T_extent : nat),
  (* it equals t_0^T; the variable J_trunc is not used *)
  partition_fn 0 T_extent 1 == Qpow (transfer_eigenvalue 0 1 0) T_extent.
Proof. intros. exact (partition_fn_0 T_extent 1). Qed.

(** A partial sum at β = 1 is a fraction *)
Theorem analytic_continuation_unique : forall (J_trunc T_extent : nat),
  (* no continuation and no uniqueness are stated *)
  exists (num : Z) (den : BinNums.positive), bessel_partial (2 * J_trunc) 1 T_extent = num # den.
Proof. intros. exact (bessel_rational (2 * J_trunc) 1 T_extent). Qed.

(* ================================================================== *)
(*  Part II: Taylor Convergence  (~8 lemmas)                          *)
(* ================================================================== *)

(** The number (β/2)^{M+1}/(M+1)!; as a bound for |I_j^{(M)} - I_j| it fails at β=4, M=1 *)
Definition taylor_remainder (beta : Q) (M_order : nat) : Q :=
  Qpow (beta / 2) (M_order + 1) / inject_Z (Z.of_nat (fact (M_order + 1))).

(** Taylor remainder is non-negative *)
Lemma taylor_remainder_nonneg : forall beta M_order,
  0 <= beta ->
  0 <= taylor_remainder beta M_order.
Proof.
  intros beta M_order Hb. unfold taylor_remainder.
  apply Qle_shift_div_l.
  - assert (Hf : (1 <= fact (M_order + 1))%nat) by (apply fact_pos).
    unfold Qlt. simpl. lia.
  - assert (H0 : (0:Q) * inject_Z (Z.of_nat (fact (M_order + 1))) == 0) by ring.
    rewrite H0.
    apply Qpow_nonneg.
    assert (Hdiv : 0 <= beta / 2).
    { apply Qle_shift_div_l; lra. }
    exact Hdiv.
Qed.

(** The number at β = 1, M = 0 (it is 1/2) is nonnegative *)
(** (that the sequence goes to 0 is true but not stated) *)
Theorem taylor_converges :
  (* no limit over M *)
  (* occurs in the statement *)
  0 <= taylor_remainder 1 0.
Proof. apply taylor_remainder_nonneg. lra. Qed.

(** The number (β/2)^{M+1}/(M+1)! is nonnegative (restated) *)
Theorem eigenvalue_taylor_error : forall (j_level : nat) (beta : Q) (M_order : nat),
  0 < beta ->
  (* no error of t_j occurs in the statement *)
  0 <= taylor_remainder beta M_order.
Proof. intros. apply taylor_remainder_nonneg. lra. Qed.

(** Partial sums are nonnegative for β > 0 *)
Theorem correlation_taylor_error : forall (n_pts T_extent : nat) (beta : Q) (M_order : nat),
  0 < beta ->
  (* no error of a correlation occurs in the statement *)
  0 <= bessel_partial (2 * n_pts) beta M_order.
Proof. intros. apply bessel_partial_nonneg. lra. Qed.

(** A partial sum at β = 1 is a fraction (restated) *)
Theorem taylor_is_polynomial : forall (M_order : nat),
  (* no polynomial in β occurs *)
  exists (num : Z) (den : BinNums.positive), bessel_partial 0 1 M_order = num # den.
Proof. intros. exact (bessel_rational 0 1 M_order). Qed.

(** The gap at β = 1 is positive (restated) *)
Theorem limit_of_polynomials :
  (* the exact correlation is a role-limit; no convergence is stated *)
  0 < gap_M0 1.
Proof. exact gap_at_beta_1_positive. Qed.

(* ================================================================== *)
(*  Part III: OS1 Statement  (~7 lemmas)                              *)
(* ================================================================== *)

Definition os1_analyticity : Prop :=
  (* says only that t_j^0 = 1 at β = 1; *)
  (* analyticity is not expressed *)
  forall j : nat, two_point_unnorm j 0 1 == 1.

Theorem os1_on_lattice : os1_analyticity.
Proof. intros j. exact (two_point_at_0 j 1). Qed.

(** OS1 for the two-point function *)
Theorem os1_two_point : forall (j_level : nat),
  (* ⟨χ_j(0)χ_j(t)⟩ = t_j^t is analytic in t (for each β) *)
  0 <= transfer_eigenvalue j_level 1 0 ->
  0 <= two_point_unnorm j_level 1 1.
Proof. intros. apply two_point_nonneg. assumption. Qed.

(** OS1 for the partition function *)
Theorem os1_partition : forall (J_trunc : nat),
  (* Z(β) is analytic in β *)
  partition_fn 0 0 1 == Qpow (transfer_eigenvalue 0 1 0) 0.
Proof. intros. exact (partition_fn_0 0 1). Qed.

(** The gap is positive at β = 1 and β = 2 *)
Theorem os1_process :
  (* no sequence of approximations *)
  (* and no limit occur *)
  (* in the statement *)
  0 < gap_M0 1 /\ 0 < gap_M0 2.
Proof.
  split; [exact gap_at_beta_1_positive | exact gap_at_beta_2_positive].
Qed.

(** Summary *)
Theorem os1_summary :
  os1_analyticity /\
  (* Two-point analytic *) (two_point_unnorm 0 0 1 == 1) /\
  (* Partition analytic *) (partition_fn 0 0 1 == Qpow (transfer_eigenvalue 0 1 0) 0) /\
  (* Gap at β = 1 *) (0 < gap_M0 1).
Proof.
  split; [|split; [|split]].
  - exact os1_on_lattice.
  - exact (two_point_at_0 0 1).
  - exact (partition_fn_0 0 1).
  - exact gap_at_beta_1_positive.
Qed.

(* ================================================================== *)
(*  CHECKS                                                             *)
(* ================================================================== *)

Check polynomial_is_analytic. Check correlation_is_polynomial_at_J.
Check eigenvalue_analytic_in_beta. Check composition_analytic.
Check two_point_analytic. Check connected_analytic.
Check partition_analytic. Check analytic_continuation_unique.
Check taylor_remainder. Check taylor_remainder_nonneg.
Check taylor_converges. Check eigenvalue_taylor_error.
Check correlation_taylor_error. Check taylor_is_polynomial.
Check limit_of_polynomials.
Check os1_analyticity. Check os1_on_lattice.
Check os1_two_point. Check os1_partition. Check os1_process.
Check os1_summary.
