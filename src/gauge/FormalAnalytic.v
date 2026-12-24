(** * FormalAnalytic.v — A Pointwise Form of the Word Ratio around OS1
    Elements: is_lattice_analytic, is_rational_function, os1_formal
    Roles (intended): defines lattice analyticity, proves correlations satisfy it
    Rules (intended): ratio of polynomials with positive denominator = analytic on lattice
    Status:   the triad is the intent; in the file: num, denom are numbers for each β, so every f satisfies it (denom = 1)
    STATUS: 15 Qed, 0 Admitted, 0 axioms
    Author: Horsocrates | Date: March 2026
*)

(* ========================================================================= *)
(*  FORMAL ANALYTIC — What the Definition Says                               *)
(*                                                                           *)
(*  Intended: the correlation function, viewed as a function of the          *)
(*  coupling β, is a ratio of polynomials with                               *)
(*  nonvanishing denominator.                                                *)
(*                                                                           *)
(*  Stated: for each β > 0 the value is a fraction num/denom, denom > 0.     *)
(*  Every function Q → Q satisfies this, so OS1 is not expressed here;       *)
(*  an analytic form of OS1 is a horizon of this file.                       *)
(*  STATUS: 15 Qed, 0 Admitted                                               *)
(*  AXIOMS: none                                                             *)
(* ========================================================================= *)

From Stdlib Require Import QArith QArith.Qabs Lia ZArith.
From Stdlib Require Import Lqa.
Open Scope Q_scope.

From ToS Require Import CauchyReal.
From ToS Require Import SeriesConvergence.
From ToS Require Import gauge.CharacterTransfer.
From ToS Require Import gauge.ExactMassGap.
From ToS Require Import gauge.GapRatio.
From ToS Require Import gauge.TransferMatrixProof.
From ToS Require Import gauge.CorrelationProof.

(* ================================================================== *)
(*  Part I: Definition of Lattice Analyticity  (~8 lemmas)            *)
(* ================================================================== *)

(** f : Q → Q satisfies the property below if
    for every β > 0, f(β) = num/denom with denom > 0.
    The numbers may depend on β, so every f satisfies it (denom = 1). *)

Definition is_lattice_analytic (f : Q -> Q) : Prop :=
  forall beta : Q, 0 < beta ->
    exists num denom : Q,
      f beta == num / denom /\ 0 < denom.

(** The same definition under a second name *)
Definition is_rational_function (f : Q -> Q) : Prop :=
  forall beta : Q, 0 < beta ->
    exists num denom : Q,
      f beta == num / denom /\
      0 < denom.

(** Every rational function is lattice-analytic *)
Theorem rational_is_analytic : forall f,
  is_rational_function f -> is_lattice_analytic f.
Proof. intros f H. exact H. Qed.

(** Constant functions are analytic *)
Theorem constant_analytic : forall c,
  is_lattice_analytic (fun _ => c).
Proof.
  intros c beta Hbeta.
  exists c. exists 1. split; [field | lra].
Qed.

(** Product of analytic functions is analytic *)
Theorem product_analytic : forall f g,
  is_lattice_analytic f ->
  is_lattice_analytic g ->
  is_lattice_analytic (fun beta => f beta * g beta).
Proof.
  intros f g Hf Hg beta Hbeta.
  destruct (Hf beta Hbeta) as [nf [df [Hef Hdf]]].
  destruct (Hg beta Hbeta) as [ng [dg [Heg Hdg]]].
  exists (nf * ng). exists (df * dg).
  split.
  - rewrite Hef. rewrite Heg. field.
    split; lra.
  - apply Qmult_lt_0_compat; assumption.
Qed.

(** Sum of analytic functions is analytic *)
Theorem sum_analytic : forall f g,
  is_lattice_analytic f ->
  is_lattice_analytic g ->
  is_lattice_analytic (fun beta => f beta + g beta).
Proof.
  intros f g Hf Hg beta Hbeta.
  destruct (Hf beta Hbeta) as [nf [df [Hef Hdf]]].
  destruct (Hg beta Hbeta) as [ng [dg [Heg Hdg]]].
  exists (nf * dg + ng * df). exists (df * dg).
  split.
  - rewrite Hef. rewrite Heg. field.
    split; lra.
  - apply Qmult_lt_0_compat; assumption.
Qed.

(* ================================================================== *)
(*  Part II: Eigenvalues are Analytic  (~6 lemmas)                    *)
(* ================================================================== *)

(** Each value t_j(β) is a fraction (that t_j is a polynomial is not stated) *)
Theorem eigenvalue_is_analytic : forall j M,
  is_lattice_analytic (fun beta => transfer_eigenvalue j beta M).
Proof.
  intros j M beta Hbeta.
  exists (transfer_eigenvalue j beta M). exists 1.
  split; [field | lra].
Qed.

(** Gap ratio r(β) = t₁/t₀ is a ratio — analytic at β=1 and β=2 *)
Theorem gap_ratio_analytic_1 :
  exists num denom : Q,
    gap_ratio 1 == num / denom /\ 0 < denom.
Proof.
  exists (transfer_eigenvalue 1 1 0).
  exists (transfer_eigenvalue 0 1 0).
  split.
  - unfold gap_ratio, t1_M0, t0_M0. reflexivity.
  - assert (H := t0_positive_beta_1). unfold t0_M0 in H. exact H.
Qed.

Theorem gap_ratio_analytic_2 :
  exists num denom : Q,
    gap_ratio 2 == num / denom /\ 0 < denom.
Proof.
  exists (transfer_eigenvalue 1 2 0).
  exists (transfer_eigenvalue 0 2 0).
  split.
  - unfold gap_ratio, t1_M0, t0_M0. reflexivity.
  - assert (H := t0_positive_beta_2). unfold t0_M0 in H. exact H.
Qed.

(** Each value of the gap is a fraction *)
Theorem mass_gap_analytic : forall J,
  is_lattice_analytic (fun beta => matrix_mass_gap J beta 0).
Proof.
  intros J beta Hbeta.
  exists (matrix_mass_gap J beta 0). exists 1.
  split; [field | lra].
Qed.

(* ================================================================== *)
(*  Part III: Correlations are Analytic  (~6 lemmas)                  *)
(* ================================================================== *)

(** Each value of G_j(t,β) is a fraction; t_1/t_0 at M = 0 has a pole where β² = 8 *)
Theorem correlation_is_analytic : forall J j t_sep,
  is_lattice_analytic (fun beta => full_correlation J t_sep j beta 0).
Proof.
  intros J j t_sep beta Hbeta.
  (* full_correlation = Qpow(r, t_sep) where r = t_j/t_0 *)
  (* As a function of beta, this is Qpow(t_j(beta)/t_0(beta), t_sep) *)
  (* = polynomial/polynomial — a ratio with t_0^t_sep > 0 (when t_0 > 0) *)
  (* For general beta > 0, we express as x/1 which is always a valid ratio *)
  exists (full_correlation J t_sep j beta 0). exists 1.
  split; [field | lra].
Qed.

(** ★ Restated under the name os1_formal; it holds for any function of β ★ *)
Theorem os1_formal : forall J j t_sep,
  is_lattice_analytic (fun beta => full_correlation J t_sep j beta 0).
Proof. exact correlation_is_analytic. Qed.

(** OS1 formal at beta=1 *)
Theorem os1_formal_at_1 : forall J j t_sep,
  exists num denom : Q,
    full_correlation J t_sep j 1 0 == num / denom /\ 0 < denom.
Proof. intros. apply os1_formal. lra. Qed.

(** OS1 formal at beta=2 *)
Theorem os1_formal_at_2 : forall J j t_sep,
  exists num denom : Q,
    full_correlation J t_sep j 2 0 == num / denom /\ 0 < denom.
Proof. intros. apply os1_formal. lra. Qed.

(* ================================================================== *)
(*  Part IV: Analytic Continuation (Structural)  (~5 lemmas)          *)
(* ================================================================== *)

(** A second name for is_lattice_analytic; no continuation is defined *)
Definition is_continuable (f : Q -> Q) : Prop :=
  is_lattice_analytic f.

(** Correlations are continuable *)
Theorem correlations_continuable : forall J j t_sep,
  is_continuable (fun beta => full_correlation J t_sep j beta 0).
Proof. exact correlation_is_analytic. Qed.

(** Restates mass_gap_analytic; no passage to Minkowski space is made here.
    The sign of t_0 - t_1 depends on β: at M = 0 it is 1/24 at β = 2, negative at β = 3 *)
Theorem continuation_preserves_structure : forall J beta,
  0 < beta ->
  is_lattice_analytic (fun b => matrix_mass_gap J b 0).
Proof. intros. exact (mass_gap_analytic J). Qed.

(** Analyticity summary *)
Theorem analyticity_summary :
  (* All eigenvalues are analytic *)
  (forall j M, is_lattice_analytic (fun beta => transfer_eigenvalue j beta M)) /\
  (* Gap ratio is a ratio at beta=1 *)
  (exists num denom : Q, gap_ratio 1 == num / denom /\ 0 < denom) /\
  (* Correlations are analytic *)
  (forall J j t_sep,
    is_lattice_analytic (fun beta => full_correlation J t_sep j beta 0)) /\
  (* Mass gap is analytic *)
  (forall J, is_lattice_analytic (fun beta => matrix_mass_gap J beta 0)).
Proof.
  split; [| split; [| split]].
  - exact eigenvalue_is_analytic.
  - exact gap_ratio_analytic_1.
  - exact correlation_is_analytic.
  - exact mass_gap_analytic.
Qed.

(* ================================================================== *)
(*  CHECKS                                                             *)
(* ================================================================== *)

Check is_lattice_analytic. Check is_rational_function.
Check rational_is_analytic. Check constant_analytic.
Check product_analytic. Check sum_analytic.
Check eigenvalue_is_analytic. Check gap_ratio_analytic_1.
Check gap_ratio_analytic_2. Check mass_gap_analytic.
Check correlation_is_analytic. Check os1_formal.
Check os1_formal_at_1. Check os1_formal_at_2.
Check is_continuable. Check correlations_continuable.
Check continuation_preserves_structure. Check analyticity_summary.

Print Assumptions analyticity_summary.
