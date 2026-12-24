(** * I1_PathIntegralSynthesis.v -- Three quantities from four given numbers
    Elements: sigma_from_Z, gap_from_eigenvalues, extract_physics
    Roles:    intended: sigma, <P>, mass gap read off a partition function Z
    Rules:    in the file: I1/I0, 1 - I1/I0, 1 - lam1/lam0 for input numbers; Z is not built
    Status:   complete
    STATUS: 6 Qed, 0 Admitted, 0 axioms
    Author: Horsocrates | Date: March 2026
*)

From Stdlib Require Import QArith QArith_base Lia ZArith.
From Stdlib Require Import QArith.Qabs.
From Stdlib Require Import Lqa.
From ToS Require Import process.ProcessCore.
From ToS Require Import stdlib.ProcessRing.
From ToS Require Import SeriesConvergence.
From ToS Require Import stdlib.I1_FormalPathIntegral.
From ToS Require Import stdlib.I1_CorrelationFromZ.
Open Scope Q_scope.

(* ================================================================== *)
(*  Part I: All Observables from Z                                     *)
(* ================================================================== *)

(** Named string tension; it unfolds to 2 - Z_J/Z_0 (-ln x would be 1 - x to first order) *)
Definition sigma_from_Z (Z_J Z_0 : Q) : Q :=
  one_minus_obs (plaquette_as_observable Z_0 (Z_J - Z_0)).

(** Gap from the ratio of two given eigenvalues: 1 - lambda_1/lambda_0,
    the first-order form of -ln(lambda_1/lambda_0) *)
Definition gap_from_eigenvalues (lam0 lam1 : Q) : Q :=
  1 - lam1 / lam0.

(** Gap is positive when lambda_1 < lambda_0 *)
Lemma gap_positive : forall lam0 lam1,
  0 < lam0 -> 0 < lam1 -> lam1 < lam0 ->
  0 < gap_from_eigenvalues lam0 lam1.
Proof.
  intros lam0 lam1 H0 H1 Hlt.
  unfold gap_from_eigenvalues.
  assert (Hq : lam1 / lam0 < 1).
  { apply Qlt_shift_div_r; lra. }
  lra.
Qed.

(** The gap decreases when the ratio lambda_1/lambda_0 increases *)
Lemma gap_from_Z_monotone : forall lam0 lam1 lam0' lam1',
  0 < lam0 -> 0 < lam1 -> lam1 < lam0 ->
  0 < lam0' -> 0 < lam1' -> lam1' < lam0' ->
  lam1 / lam0 < lam1' / lam0' ->
  gap_from_eigenvalues lam0' lam1' < gap_from_eigenvalues lam0 lam1.
Proof.
  intros. unfold gap_from_eigenvalues. lra.
Qed.

(* ================================================================== *)
(*  Part II: Synthesis — Everything from Z                             *)
(* ================================================================== *)

(** A record of three rational numbers *)
Record PhysicsFromZ : Type := mkPhysicsFromZ {
  pf_plaquette : Q;     (* I1/I0, read as <P> *)
  pf_sigma : Q;         (* 1 - I1/I0, first order of -ln(<P>) *)
  pf_gap : Q            (* 1 - lam1/lam0, first order of -ln(lam1/lam0) *)
}.

Definition extract_physics (I0 I1 lam0 lam1 : Q) : PhysicsFromZ :=
  mkPhysicsFromZ
    (plaquette_as_observable I0 I1)
    (one_minus_obs (plaquette_as_observable I0 I1))
    (gap_from_eigenvalues lam0 lam1).

(** At beta=1: <P> = 9/20, sigma = 11/20, gap from eigenvalues *)
Lemma physics_b1 :
  let ph := extract_physics (5#4) (9#16) 1 (1#2) in
  pf_plaquette ph == 9#20 /\
  pf_sigma ph == 11#20 /\
  pf_gap ph == 1#2.
Proof.
  simpl. split; [|split].
  - unfold plaquette_as_observable. field.
  - unfold one_minus_obs, plaquette_as_observable. field.
  - unfold gap_from_eigenvalues. field.
Qed.

(** Sigma and plaquette are complementary: sigma + <P> = 1 (first order) *)
Lemma sigma_plaquette_complement : forall obs,
  one_minus_obs obs + obs == 1.
Proof.
  intros obs. unfold one_minus_obs. ring.
Qed.

(** The gap is at most 1 *)
Lemma gap_bounded_by_one : forall lam0 lam1,
  0 < lam0 -> 0 <= lam1 -> lam1 <= lam0 ->
  gap_from_eigenvalues lam0 lam1 <= 1.
Proof.
  intros lam0 lam1 H0 H1 Hle.
  unfold gap_from_eigenvalues.
  assert (H : 0 <= lam1 / lam0).
  { apply Qle_shift_div_l; lra. }
  lra.
Qed.

(** Summary: sigma + <P> = 1 and gap <= 1 for any admissible four numbers *)
Theorem all_physics_from_Z :
  forall I0 I1 lam0 lam1,
  0 < I0 -> 0 < lam0 -> 0 <= lam1 -> lam1 <= lam0 ->
  let ph := extract_physics I0 I1 lam0 lam1 in
  pf_sigma ph + pf_plaquette ph == 1 /\
  pf_gap ph <= 1.
Proof.
  intros I0 I1 lam0 lam1 HI0 Hlam0 Hlam1 Hle. simpl.
  split.
  - apply sigma_plaquette_complement.
  - apply gap_bounded_by_one; assumption.
Qed.

Definition path_integral_synthesis_count := 10%nat.
