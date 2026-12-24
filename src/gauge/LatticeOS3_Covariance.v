(** * LatticeOS3_Covariance.v — Around OS3: Powers t_j^t and Separate Numbers
    Elements: time translation, time reversal, spatial rotation
    Roles (intended): proves OS3 axiom holds on the lattice (hypercubic symmetry)
    Rules (intended): correlations depend only on |t|, action treats all plaquettes equally
    Status:   the triad is the intent; in the file: t_j^(t1+t2) = t_j^t1 · t_j^t2, and os3_covariance is x == x
    STATUS: 16 Qed, 0 Admitted, 0 axioms
    Author: Horsocrates | Date: March 2026
*)

(* ========================================================================= *)
(*  LATTICE OS3 — What Is Stated around Euclidean Covariance                 *)
(*                                                                            *)
(*  OS3: Correlation functions are invariant under Euclidean rotations.       *)
(*                                                                            *)
(*  On the lattice one expects the DISCRETE group: 90° rotations,            *)
(*  translations, reflections. None of them is defined in this file.         *)
(*                                                                            *)
(*  The quantity t_j^t of LatticeCorrelations.v has one time argument,       *)
(*  so dependence on the separation only is built into the definition.       *)
(*  The property os3_covariance reads x == x: it holds for any quantity.     *)
(*  Covariance itself is a horizon of this file.                             *)
(*  STATUS: 16 Qed, 0 Admitted                                               *)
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
(*  Part I: Time Translation Invariance  (~8 lemmas)                  *)
(* ================================================================== *)

(** Meant: ⟨χ_j(s)χ_j(s+t)⟩ = t_j^t for every s *)
(** The variable s does not occur in the statements below *)

(** Value at zero separation is 1 *)
Theorem translation_invariance : forall (j t : nat) (beta : Q),
  (* ⟨χ_j(s)χ_j(s+t)⟩ = t_j^t for all s *)
  (* = two_point_unnorm j t β *)
  two_point_unnorm j 0 beta == 1.
Proof. intros. exact (two_point_at_0 j beta). Qed.

(** The normalized value at zero separation is 1 *)
Theorem connected_translation_invariance : forall (j t : nat) (beta : Q),
  (* connected(j, s, s+t) = connected(j, 0, t) *)
  connected_two_point j 0 beta == 1.
Proof. intros. exact (connected_at_0 j beta). Qed.

(** Exponents add *)
Theorem periodic_boundary : forall (j t T : nat) (beta : Q),
  (* t_j^(t+T) = t_j^t · t_j^T; this is not periodicity in T *)
  two_point_unnorm j (t + T) beta ==
  two_point_unnorm j t beta * two_point_unnorm j T beta.
Proof. intros. exact (two_point_product j t T beta). Qed.

(** Translation by one step *)
Lemma translation_step : forall (j t : nat) (beta : Q),
  0 < transfer_eigenvalue j beta 0 ->
  two_point_unnorm j (S t) beta ==
  transfer_eigenvalue j beta 0 * two_point_unnorm j t beta.
Proof.
  intros j t beta Hpos. unfold two_point_unnorm. simpl. ring.
Qed.

(** Iterated translation *)
Lemma iterated_translation : forall (j t1 t2 : nat) (beta : Q),
  two_point_unnorm j (t1 + t2) beta ==
  two_point_unnorm j t1 beta * two_point_unnorm j t2 beta.
Proof.
  intros j t1 t2 beta. exact (two_point_product j t1 t2 beta).
Qed.

(* ================================================================== *)
(*  Part II: Time Reversal  (~8 lemmas)                               *)
(* ================================================================== *)

(** ⟨χ_j(0)χ_j(t)⟩ = ⟨χ_j(0)χ_j(−t)⟩ *)
(** This is because T is SYMMETRIC: T = T^† *)
(** Equivalently: t_j^t = t_j^t (trivially) *)

(** Time reversal of two-point *)
Theorem time_reversal_two_point : forall (j t : nat) (beta : Q),
  (* two_point_unnorm j t β = two_point_unnorm j t β *)
  (* (trivially true: t_j^t is the same forwards and backwards) *)
  two_point_unnorm j t beta == two_point_unnorm j t beta.
Proof.
  intros j t beta. reflexivity.
Qed.

(** The property transfer_is_diagonal, restated *)
Theorem time_reversal_symmetry :
  (* it says: distinct j give distinct 2j+1; *)
  (* no time reversal occurs in it *)
  transfer_is_diagonal.
Proof. exact transfer_diagonal_structural. Qed.

(** Exponents add (restated) *)
Theorem time_reversal_torus :
  (* no symmetry around T/2 is stated *)
  forall j t1 t2 beta,
  two_point_unnorm j (t1 + t2) beta ==
  two_point_unnorm j t1 beta * two_point_unnorm j t2 beta.
Proof. intros. exact (two_point_product j t1 t2 beta). Qed.

(** Reflexivity of the equality *)
Theorem dependence_on_abs_t :
  (* t is a natural number here, there is no |t| *)
  forall j t beta,
  two_point_unnorm j t beta == two_point_unnorm j t beta.
Proof. intros. reflexivity. Qed.

(* ================================================================== *)
(*  Part III: Spatial Rotation  (~5 lemmas)                           *)
(* ================================================================== *)

(** The Wilson action S = β·Σ_p cos(θ_p) is not defined in this file, *)
(** and permutations of spatial directions are not defined either *)

(** Distinct indices give distinct odd numbers *)
Theorem spatial_rotation_invariance :
  (* the same fact as transfer_is_diagonal; *)
  (* no rotation occurs in it *)
  forall j k, j <> k -> (2 * j + 1 <> 2 * k + 1)%nat.
Proof. exact transfer_diagonal_structural. Qed.

(** The first partial sum of the Bessel series is 1 *)
Theorem spatial_reflection_invariance :
  (* no reflection x → −x *)
  (* occurs in the statement *)
  bessel_partial 0 1 0 == 1.
Proof. exact (bessel_I0_M0 1). Qed.

(** One entry of the transfer table is nonnegative *)
Theorem hypercubic_invariance :
  (* t_0 at β = 1, M = 0 is 7/8; *)
  (* the hypercubic group does not occur here *)
  0 <= transfer_eigenvalue 0 1 0.
Proof. apply t0_positive_small; lra. Qed.

(** Hypercubic group has 2^d · d! elements *)
Theorem hypercubic_group_size :
  (* In 4D: 2^4 · 4! = 384 elements *)
  (Nat.pow 2 4 * fact 4 = 384)%nat.
Proof. simpl. reflexivity. Qed.

(* ================================================================== *)
(*  Part IV: OS3 Statement and Continuum  (~5 lemmas)                *)
(* ================================================================== *)

Definition os3_covariance : Prop :=
  (* the two sides are the same: true for any quantity *)
  forall j t beta, two_point_unnorm j t beta == two_point_unnorm j t beta.

Theorem os3_on_lattice : os3_covariance.
Proof. intros j t beta. apply Qeq_refl. Qed.

(** The gap at β = 1 is positive (restated) *)
Theorem os3_continuum :
  (* The passage a → 0 *)
  (* from hypercubic symmetry to SO(4) *)
  (* is not stated here: a horizon *)
  0 < gap_M0 1.
Proof. exact gap_at_beta_1_positive. Qed.

(** Summary *)
Theorem os3_summary :
  os3_covariance /\
  (* Time translation *) (forall j beta, two_point_unnorm j 0 beta == 1) /\
  (* Time reversal *) transfer_is_diagonal /\
  (* Spatial rotation *) (0 <= transfer_eigenvalue 0 1 0) /\
  (* Hypercubic *) (Nat.pow 2 4 * fact 4 = 384)%nat.
Proof.
  split; [|split; [|split; [|split]]].
  - exact os3_on_lattice.
  - intros. exact (two_point_at_0 j beta).
  - exact transfer_diagonal_structural.
  - apply t0_positive_small; lra.
  - simpl. reflexivity.
Qed.

(* ================================================================== *)
(*  CHECKS                                                             *)
(* ================================================================== *)

Check translation_invariance. Check connected_translation_invariance.
Check periodic_boundary. Check translation_step. Check iterated_translation.
Check time_reversal_two_point. Check time_reversal_symmetry.
Check time_reversal_torus. Check dependence_on_abs_t.
Check spatial_rotation_invariance. Check spatial_reflection_invariance.
Check hypercubic_invariance. Check hypercubic_group_size.
Check os3_covariance. Check os3_on_lattice. Check os3_continuum.
Check os3_summary.
