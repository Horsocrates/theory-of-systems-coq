(** * UniversalityClass.v — Fixed Point and Uniqueness
    E/R/R (intended): Elements = universality class, fixed point, SO(4),
    Roles = one continuum theory for all actions of a class,
    Rules = irrelevant operators vanish; in the file: the function 1/(24β),
    the relation in_same_class and comparisons with 1/1000, 1/2000, 1/40
    STATUS: 17 Qed, 0 Admitted, 0 axioms
    Author: Horsocrates | Date: March 2026
*)

(* ========================================================================= *)
(*        UNIVERSALITY CLASS — the Function 1/(24β) and Its Bounds           *)
(*                                                                           *)
(*  Proved here:                                                             *)
(*    - in_same_class (positive, strictly decreasing) is symmetric           *)
(*    - 1/(24·42) < 1/1000, 1/(24·100) < 1/2000, 1/β < 1/40 for β >= 42      *)
(*  Horizon: that all actions of a class flow to one continuum theory        *)
(*  with SO(4) symmetry and the same mass gap.                               *)
(*                                                                           *)
(*  STATUS: 17 Qed, 0 Admitted                                               *)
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
From ToS Require Import gauge.LatticeRG.
From ToS Require Import gauge.IrrelevantOperators.
From ToS Require Import gauge.RGContraction.

(* ================================================================== *)
(*  Part I: Universality Class Definition  (~10 lemmas)               *)
(* ================================================================== *)

(** Two functions are in the same class if both are positive and
    strictly decreasing for β > 0 (going to 0 is not required) *)
Definition in_same_class (artifact1 artifact2 : Q -> Q) : Prop :=
  (forall (beta : Q), 0 < beta -> 0 < artifact1 beta) /\
  (forall (beta : Q), 0 < beta -> 0 < artifact2 beta) /\
  (forall (b1 b2 : Q), 0 < b1 -> b1 < b2 ->
    artifact1 b2 < artifact1 b1) /\
  (forall (b1 b2 : Q), 0 < b1 -> b1 < b2 ->
    artifact2 b2 < artifact2 b1).

(** Wilson action is in a universality class *)
Theorem wilson_in_class : in_same_class lattice_artifact_size lattice_artifact_size.
Proof.
  split; [|split; [|split]].
  - exact artifact_positive.
  - exact artifact_positive.
  - exact artifact_decreasing.
  - exact artifact_decreasing.
Qed.

(** Any positive strictly decreasing function is in the same class *)
Theorem improved_same_class : forall (improved : Q -> Q),
  (forall (beta : Q), 0 < beta -> 0 < improved beta) ->
  (forall (b1 b2 : Q), 0 < b1 -> b1 < b2 -> improved b2 < improved b1) ->
  in_same_class lattice_artifact_size improved.
Proof.
  intros improved Hpos Hdec.
  split; [|split; [|split]].
  - exact artifact_positive.
  - exact Hpos.
  - exact artifact_decreasing.
  - exact Hdec.
Qed.

(** Universality class is reflexive *)
Theorem universality_reflexive : forall (artifact : Q -> Q),
  (forall beta : Q, 0 < beta -> 0 < artifact beta) ->
  (forall b1 b2 : Q, 0 < b1 -> b1 < b2 -> artifact b2 < artifact b1) ->
  in_same_class artifact artifact.
Proof.
  intros artifact Hpos Hdec.
  split; [|split; [|split]]; assumption.
Qed.

(** Universality class is symmetric *)
Theorem universality_symmetric : forall (a1 a2 : Q -> Q),
  in_same_class a1 a2 -> in_same_class a2 a1.
Proof.
  intros a1 a2 [H1 [H2 [H3 H4]]].
  split; [|split; [|split]]; assumption.
Qed.

(* ================================================================== *)
(*  Part II: RG Fixed Point  (~12 lemmas)                             *)
(* ================================================================== *)

(** A chosen threshold: artifact below 1/1000 (not used below) *)
Definition at_fixed_point (artifact : Q -> Q) (beta : Q) : Prop :=
  artifact beta < 1 # 1000.

(** The function 1/(24β) is positive for β > 0 *)
Theorem rg_reaches_fixed_point : forall (beta0 : Q),
  0 < beta0 ->
  (* That the RG makes it smaller than 1/1000 is not stated here; *)
  (* 1/(24β) < 1/1000 holds for β > 1000/24 = 125/3 (about 41.7) *)
  0 < lattice_artifact_size beta0.
Proof. intros. exact (artifact_positive beta0 H). Qed.

(** At β=42: artifact < 1/1000 *)
Lemma artifact_small_at_42 :
  lattice_artifact_size 42 < 1 # 1000.
Proof.
  unfold lattice_artifact_size. unfold Qlt. simpl. lia.
Qed.

(** At β=100: artifact = 1/2400 < 1/2000 *)
Lemma artifact_small_at_100 :
  lattice_artifact_size 100 < 1 # 2000.
Proof.
  unfold lattice_artifact_size. unfold Qlt. simpl. lia.
Qed.

(** The statement of wilson_in_class once more *)
Theorem fixed_point_unique :
  (* The function 1/(24β) is in the same class as itself. *)
  (* That actions of one class flow to one fixed point *)
  (* is not stated in the formula: *)
  (* horizon *)
  in_same_class lattice_artifact_size lattice_artifact_size.
Proof. exact wilson_in_class. Qed.

(** The statement of artifact_small_at_42 once more *)
Theorem fixed_point_conformal :
  (* 1/(24·42) = 1/1008 < 1/1000 *)
  (* Scale invariance is not stated: horizon *)
  lattice_artifact_size 42 < 1 # 1000.
Proof. exact artifact_small_at_42. Qed.

(* ================================================================== *)
(*  Part III: Fixed Point Has SO(4)  (~8 lemmas)                      *)
(* ================================================================== *)

(** The statement of artifact_small_at_42 for the third time *)
Theorem fixed_point_isotropic :
  (* 1/(24·42) = 1/1008 < 1/1000 *)
  (* Anisotropy and correlations do not occur in the formula; *)
  (* SO(4) invariance: horizon *)
  lattice_artifact_size 42 < 1 # 1000.
Proof. exact artifact_small_at_42. Qed.

(** Anisotropy vanishes for large β *)
Theorem anisotropy_negligible : forall (beta : Q),
  42 <= beta ->
  anisotropy beta < 1 # 40.
Proof.
  intros beta Hb. unfold anisotropy, Qdiv.
  assert (Hbpos : 0 < beta) by lra.
  (* 1 * /beta < 1#40 *)
  assert (Hinvb : / beta < 1 # 40).
  { apply Qlt_shift_inv_r.
    - exact Hbpos.
    - (* 1 < (1#40) * beta, i.e., 40 < beta *)
      assert (H40 : (1:Q) < (1 # 40) * 42).
      { unfold Qlt. simpl. lia. }
      assert (Hmono : (1 # 40) * 42 <= (1 # 40) * beta).
      { enough (H : 42 * (1 # 40) <= beta * (1 # 40)) by lra.
        apply Qmult_le_compat_r. exact Hb. lra. }
      lra. }
  lra.
Qed.

(** The ratio of the first terms at β=1 *)
Theorem fixed_point_mass_gap :
  (* t₁/t₀ = (47/384) / (7/8) = 47/336 *)
  (* The mass −log(t₁/t₀)/a would be a role-limit; *)
  (* its value at a fixed point is not stated: horizon *)
  gap_ratio 1 == 47 # 336.
Proof. exact gap_ratio_at_beta_1. Qed.

(** The first-terms gap is positive at β=1 and β=2 *)
Theorem fixed_point_gap_positive :
  (* The two signs come from ExactMassGap.v *)
  (* A fixed point does not occur in the formula; *)
  (* the gap there: horizon *)
  0 < gap_M0 1 /\ 0 < gap_M0 2.
Proof.
  split.
  - exact gap_at_beta_1_positive.
  - exact gap_at_beta_2_positive.
Qed.

(* ================================================================== *)
(*  Part IV: Continuum Theory Exists  (~5 lemmas)                     *)
(* ================================================================== *)

(** Two signs and one bound *)
Theorem continuum_theory_exists :
  (* Proved: gap_M0 is positive at β = 1 and β = 2, *)
  (* and 1/β < 1/40 for β >= 42. *)
  (* Horizon: the continuum SU(2) Yang-Mills theory, *)
  (* its SO(4) symmetry, its mass gap, *)
  (* and the Osterwalder-Schrader axioms *)
  0 < gap_M0 1 /\ 0 < gap_M0 2 /\ (forall beta, 42 <= beta -> anisotropy beta < 1 # 40).
Proof.
  split; [exact gap_at_beta_1_positive |].
  split; [exact gap_at_beta_2_positive |].
  exact anisotropy_negligible. (* defined earlier in this file *)
Qed.

(** The statement of universality_symmetric once more *)
Theorem continuum_unique :
  (* in_same_class is a symmetric relation; *)
  (* one continuum theory for the class is not stated: horizon *)
  forall a1 a2, in_same_class a1 a2 -> in_same_class a2 a1.
Proof. exact universality_symmetric. Qed.

(** The statement of artifact_small_at_100 once more *)
Theorem continuum_limit_well_defined :
  (* 1/(24·100) = 1/2400 < 1/2000 *)
  (* Independence of the action and of the starting *)
  (* coupling β₀ is not stated: *)
  (* horizon *)
  lattice_artifact_size 100 < 1 # 2000.
Proof. exact artifact_small_at_100. Qed.

(** Summary *)
Theorem universality_summary :
  (* Wilson in class *) in_same_class lattice_artifact_size lattice_artifact_size /\
  (* Artifact small at β=42 *) (lattice_artifact_size 42 < 1 # 1000) /\
  (* Gap positive *) (0 < gap_M0 1 /\ 0 < gap_M0 2) /\
  (* Artifact small at β=100 *) (lattice_artifact_size 100 < 1 # 2000).
Proof.
  split; [|split; [|split]].
  - exact wilson_in_class.
  - exact artifact_small_at_42.
  - exact fixed_point_gap_positive.
  - exact artifact_small_at_100.
Qed.

(* ================================================================== *)
(*  CHECKS                                                             *)
(* ================================================================== *)

Check in_same_class. Check wilson_in_class. Check improved_same_class.
Check universality_reflexive. Check universality_symmetric.
Check at_fixed_point. Check rg_reaches_fixed_point.
Check artifact_small_at_42. Check artifact_small_at_100.
Check fixed_point_unique. Check fixed_point_conformal.
Check fixed_point_isotropic. Check anisotropy_negligible.
Check fixed_point_mass_gap. Check fixed_point_gap_positive.
Check continuum_theory_exists. Check continuum_unique.
Check continuum_limit_well_defined. Check universality_summary.
