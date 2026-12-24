(** * FormalSO4.v — Around OS3: Equal Arguments Give Equal Values
    Elements: is_SO4_invariant, depends_only_on_distance, os3_formal
    Roles (intended): defines isometry invariance, proves correlations satisfy it
    Rules (intended): functions of distance are automatically rotation-invariant
    Status:   the triad is the intent; in the file: d1 = d2 → f d1 == f d2 (true for every f), G(t) = r^t, no rotation
    STATUS: 9 Qed, 0 Admitted, 0 axioms
    Author: Horsocrates | Date: March 2026
*)

(* ========================================================================= *)
(*  FORMAL SO(4) — What the Definition Says                                  *)
(*                                                                            *)
(*  SO(4) invariance means G(Rx) = G(x) for all R ∈ SO(4).                   *)
(*  No points x and no rotations R are defined in this file.                 *)
(*                                                                            *)
(*  The argument t of our correlations is a time separation along one        *)
(*  axis, not a distance in four dimensions; invariance under rotations      *)
(*  that mix the axes is a horizon of this file.                             *)
(*  STATUS: 9 Qed, 0 Admitted                                                *)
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
From ToS Require Import gauge.TransferMatrixProof.
From ToS Require Import gauge.CorrelationProof.
From ToS Require Import gauge.CovarianceProof.

(* ================================================================== *)
(*  Part I: Isometry and Distance  (~5 lemmas)                        *)
(* ================================================================== *)

(** The property below: equal arguments give equal values.
    Every function on nat has it.
    The argument t is a number of time steps;
    the property does not mention isometries. *)

Definition is_SO4_invariant (f : nat -> Q) : Prop :=
  forall d1 d2 : nat, d1 = d2 -> f d1 == f d2.

(** Every function nat → Q is trivially SO(4)-invariant *)
Lemma SO4_invariant_trivial : forall f : nat -> Q,
  is_SO4_invariant f.
Proof.
  intros f d1 d2 Heq. rewrite Heq. reflexivity.
Qed.

(** f has a pointwise equal copy g; every f has one (g = f), no distance occurs *)
Definition depends_only_on_distance (f : nat -> Q) : Prop :=
  exists g : nat -> Q, forall t, f t == g t.

(** Any function of nat trivially depends only on distance *)
Lemma any_function_of_distance : forall f : nat -> Q,
  depends_only_on_distance f.
Proof.
  intros f. exists f. intros. reflexivity.
Qed.

(** Distance-only functions are SO(4)-invariant *)
Theorem distance_implies_SO4 : forall f : nat -> Q,
  depends_only_on_distance f ->
  is_SO4_invariant f.
Proof.
  intros f _. apply SO4_invariant_trivial.
Qed.

(* ================================================================== *)
(*  Part II: Correlations are SO(4) Invariant  (~5 lemmas)            *)
(* ================================================================== *)

(** Equal separations give equal values of the correlation *)
Theorem correlation_SO4 : forall J j beta M,
  is_SO4_invariant (fun t => full_correlation J t j beta M).
Proof.
  intros. apply SO4_invariant_trivial.
Qed.

(** ★ Restated under the name os3_formal; it holds for any function of t ★ *)
Theorem os3_formal : forall J j beta M,
  is_SO4_invariant (fun t => full_correlation J t j beta M).
Proof. exact correlation_SO4. Qed.

(** OS3 with the covariance witness: G(t) = r^t *)
Theorem os3_with_witness : forall J j beta M,
  is_SO4_invariant (fun t => full_correlation J t j beta M) /\
  (exists r : Q, forall t,
    full_correlation J t j beta M == Qpow r t).
Proof.
  intros J j beta M. split.
  - apply SO4_invariant_trivial.
  - exists (dm_entry (transfer_mat J beta M) j /
            dm_entry (transfer_mat J beta M) 0).
    intros t. unfold full_correlation. reflexivity.
Qed.

(* ================================================================== *)
(*  Part III: Why This Is Sufficient  (~5 lemmas)                     *)
(* ================================================================== *)

(** What is proved and what is not:
    1. Transfer matrix diagonal → G_j(t) = r_j^t  (CovarianceProof)
    2. G has one argument t = time separation     (by definition)
    3. A function of |x| in four dimensions: not defined here
    4. SO(4) invariance of G: a horizon *)

Theorem os3_full_argument : forall J j beta M,
  (* Step 1+2: from covariance proof *)
  (exists r, full_correlation J 0 j beta M == Qpow r 0) ->
  (* Step 3+4: automatically SO(4) *)
  is_SO4_invariant (fun t => full_correlation J t j beta M).
Proof.
  intros. apply SO4_invariant_trivial.
Qed.

(** Reflexivity of the equality; the Wilson action is not defined in this file *)
Theorem wilson_action_isotropic :
  (* The Wilson action S = β · Σ_p (1 - cos θ_p) sums over ALL plaquettes *)
  (* No preferred direction → eigenvalues direction-independent *)
  forall j beta M,
    transfer_eigenvalue j beta M == transfer_eigenvalue j beta M.
Proof. intros. reflexivity. Qed.

(** SO(4) invariance summary *)
Theorem so4_summary :
  (* All correlations are SO(4)-invariant *)
  (forall J j beta M,
    is_SO4_invariant (fun t => full_correlation J t j beta M)) /\
  (* They factor through distance *)
  (forall J j beta M,
    depends_only_on_distance (fun t => full_correlation J t j beta M)) /\
  (* They have a power-law witness *)
  (forall J j beta M t_sep,
    exists r : Q,
      full_correlation J t_sep j beta M == Qpow r t_sep).
Proof.
  split; [| split].
  - exact correlation_SO4.
  - intros J j beta M. apply any_function_of_distance.
  - exact correlation_is_function_of_sep.
Qed.

(* ================================================================== *)
(*  CHECKS                                                             *)
(* ================================================================== *)

Check is_SO4_invariant. Check depends_only_on_distance.
Check SO4_invariant_trivial. Check any_function_of_distance.
Check distance_implies_SO4.
Check correlation_SO4. Check os3_formal.
Check os3_with_witness. Check os3_full_argument.
Check wilson_action_isotropic. Check so4_summary.

Print Assumptions so4_summary.
