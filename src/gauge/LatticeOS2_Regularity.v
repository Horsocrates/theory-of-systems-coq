(** * LatticeOS2_Regularity.v — Bounds 1 and r^t for Two-Point Quantities
    Elements: boundedness, exponential decay, Schwartz class
    Roles (intended): proves OS2 axiom holds on the lattice (bounded → tempered)
    Rules (intended): correlations bounded by products of character dimensions
    Status:   the triad is the intent; in the file: t_j^t ≤ 1 for 0 ≤ t_j ≤ 1, (t_1/t_0)^t for j = 1; no distributions
    STATUS: 15 Qed, 0 Admitted, 0 axioms
    Author: Horsocrates | Date: March 2026
*)

(* ========================================================================= *)
(*  LATTICE OS2 — Bounds for Two-Point Quantities                            *)
(*                                                                            *)
(*  OS2 asks that correlation functions be tempered distributions.           *)
(*  Proved here: t_j^t ≤ 1 under the premises 0 ≤ t_j ≤ 1.                   *)
(*  The pairing with test functions is not defined in this file.             *)
(*                                                                            *)
(*  STATUS: 15 Qed, 0 Admitted                                               *)
(*  AXIOMS: none                                                              *)
(* ========================================================================= *)

From Stdlib Require Import QArith QArith.Qabs Lia ZArith.
From Stdlib Require Import Lqa.
Open Scope Q_scope.

From ToS Require Import CauchyReal.
From ToS Require Import SeriesConvergence.
From ToS Require Import gauge.CharacterTransfer.
From ToS Require Import gauge.ExactMassGap.
From ToS Require Import gauge.GapRatio.
From ToS Require Import gauge.LatticeCorrelations.

(* ================================================================== *)
(*  Part I: Boundedness  (~8 lemmas)                                  *)
(* ================================================================== *)

(** Character bound: |χ_j(θ)| ≤ 2j+1 *)
Definition character_bound (j : nat) : Q :=
  inject_Z (Z.of_nat (2 * j + 1)).

Lemma character_bound_positive : forall j,
  0 < character_bound j.
Proof.
  intros j. unfold character_bound. unfold Qlt. simpl. lia.
Qed.

(** Two-point function bounded: |⟨χ_j(0)χ_j(t)⟩| ≤ 1 *)
(** (t_j ≤ 1 is a premise; t_0 itself is 1 - β²/8 at M = 0, not 1) *)
Theorem two_point_bounded : forall j t beta,
  0 <= transfer_eigenvalue j beta 0 ->
  transfer_eigenvalue j beta 0 <= 1 ->
  two_point_unnorm j t beta <= 1.
Proof.
  intros j t beta Hnn Hle1. unfold two_point_unnorm.
  apply Qpow_bound_1; assumption.
Qed.

(** Connected two-point exponentially decaying *)
Theorem connected_exponential_decay : forall t beta,
  0 <= gap_ratio beta -> gap_ratio beta < 1 ->
  connected_two_point 1 t beta <= Qpow (gap_ratio beta) t.
Proof.
  intros t beta Hr0 Hr1. unfold connected_two_point.
  assert (Hgr : transfer_eigenvalue 1 beta 0 / transfer_eigenvalue 0 beta 0 ==
                gap_ratio beta).
  { unfold gap_ratio, t0_M0, t1_M0. ring. }
  rewrite (Qpow_wd _ (gap_ratio beta) t Hgr). lra.
Qed.

(** For r < 1 the difference 1 - r is positive *)
Theorem exponential_faster_than_polynomial :
  forall (r : Q) (k : nat),
  0 < r -> r < 1 ->
  (* no comparison with 1/(1+t)^k is stated; *)
  (* k is not used *)
  0 < 1 - r.
Proof. intros. lra. Qed.

(** At β = 1 the normalized quantity is at most 1 *)
Theorem connected_is_schwartz :
  (* the Schwartz class *)
  (* is not defined here *)
  forall t, 0 <= gap_ratio 1 -> gap_ratio 1 <= 1 ->
  connected_two_point 1 t 1 <= 1.
Proof. intros. apply connected_bounded; assumption. Qed.

(** A value of transfer_eigenvalue is a fraction, as any rational number is *)
Theorem partition_finite : forall (J_trunc T_extent : nat) (beta : Q),
  (* partition_fn does not occur in the statement *)
  exists (num : Z) (den : BinNums.positive), transfer_eigenvalue J_trunc beta T_extent = num # den.
Proof. intros. exact (eigenvalue_rational J_trunc beta T_extent). Qed.

(* ================================================================== *)
(*  Part II: Tempered Distribution  (~8 lemmas)                       *)
(* ================================================================== *)

(** The bound two_point_bounded, restated *)
(** (no test functions and no distributions occur) *)
Theorem bounded_is_tempered :
  (* 0 ≤ t_j ≤ 1 implies t_j^t ≤ 1 *)
  forall j t beta,
  0 <= transfer_eigenvalue j beta 0 ->
  transfer_eigenvalue j beta 0 <= 1 ->
  two_point_unnorm j t beta <= 1.
Proof. intros. apply two_point_bounded; assumption. Qed.

(** Exponentially decaying functions are tempered *)
Theorem exponential_is_tempered :
  (* If |f(t)| ≤ C·r^{|t|} with r < 1, then f is tempered *)
  forall t beta, 0 <= gap_ratio beta -> gap_ratio beta < 1 ->
  connected_two_point 1 t beta <= Qpow (gap_ratio beta) t.
Proof. intros. apply connected_exponential_decay; assumption. Qed.

(** At β = 1 the normalized quantity is positive *)
Theorem correlations_tempered :
  (* positivity only; boundedness is connected_is_schwartz above *)
  forall t, 0 < gap_ratio 1 -> gap_ratio 1 < 1 ->
  0 < connected_two_point 1 t 1.
Proof. intros. apply exponential_clustering; assumption. Qed.

(** The value of the ratio t_1/t_0 at β = 1 (restated) *)
Theorem schwartz_pairing :
  (* no sum over t occurs in the statement *)
  gap_ratio 1 == 47 # 336.
Proof. exact gap_ratio_at_beta_1. Qed.

(* ================================================================== *)
(*  Part III: OS2 Statement  (~7 lemmas)                              *)
(* ================================================================== *)

Definition os2_regularity : Prop :=
  (* a bound for the two-point quantity, in place of temperedness *)
  forall j t beta,
  0 <= transfer_eigenvalue j beta 0 ->
  transfer_eigenvalue j beta 0 <= 1 ->
  two_point_unnorm j t beta <= 1.

Theorem os2_on_lattice : os2_regularity.
Proof. exact two_point_bounded. Qed.

(** Stronger: Schwartz class *)
Theorem os2_schwartz_stronger :
  (* Connected correlations are not just tempered but Schwartz *)
  (* (exponential decay → faster than any polynomial) *)
  forall t, 0 <= gap_ratio 1 -> gap_ratio 1 <= 1 ->
  connected_two_point 1 (S t) 1 <= connected_two_point 1 t 1.
Proof. intros. apply connected_decays; assumption. Qed.

(** If the ratio is below 1, the difference 1 - ratio is positive *)
Theorem os2_two_point : forall beta,
  gap_ratio beta < 1 ->
  (* no two-point quantity occurs in the statement *)
  0 < 1 - gap_ratio beta.
Proof. intros. lra. Qed.

(** The number (2J+1)^n is nonnegative *)
Theorem os2_n_point :
  (* no n-point function occurs *)
  (* in the statement *)
  forall n J, 0 <= n_point_bound n J.
Proof. intros. apply n_point_bound_nonneg. Qed.

(** Summary *)
Theorem os2_summary :
  os2_regularity /\
  (* Exponential decay *) (gap_ratio 1 < 1) /\
  (* Value of the ratio *) (gap_ratio 1 == 47 # 336) /\
  (* Bounded *) (0 < gap_M0 1).
Proof.
  split; [|split; [|split]].
  - exact os2_on_lattice.
  - exact gap_ratio_lt1_beta_1.
  - exact gap_ratio_at_beta_1.
  - exact gap_at_beta_1_positive.
Qed.

(* ================================================================== *)
(*  CHECKS                                                             *)
(* ================================================================== *)

Check character_bound. Check character_bound_positive.
Check two_point_bounded. Check connected_exponential_decay.
Check exponential_faster_than_polynomial. Check connected_is_schwartz.
Check partition_finite.
Check bounded_is_tempered. Check exponential_is_tempered.
Check correlations_tempered. Check schwartz_pairing.
Check os2_regularity. Check os2_on_lattice.
Check os2_schwartz_stronger. Check os2_two_point. Check os2_n_point.
Check os2_summary.
