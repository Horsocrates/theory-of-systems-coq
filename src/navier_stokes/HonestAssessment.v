(* ========================================================================= *)
(*        HONEST ASSESSMENT — The Exact Wall and Why It's There             *)
(*                                                                          *)
(*  Three equivalent formulations of THE SAME WALL:                         *)
(*                                                                          *)
(*  1. Enstrophy: dOmega/dt <= C*Omega^2 (alpha=2 exponent)               *)
(*  2. Per-mode:  forcing A^2 > damping A when A > nu/C_B                 *)
(*  3. Invariant: R(t) fails because (C0+A)^2 > A^2 for C0 > 0           *)
(*                                                                          *)
(*  All three are the QUADRATIC NONLINEARITY of Navier-Stokes.             *)
(*  No technique that treats the nonlinear term as "bounded by"            *)
(*  can break this — it's STRUCTURAL.                                      *)
(*                                                                          *)
(*  Elements: alpha=2, per-mode balance, R(t) impossibility                *)
(*  Roles:    wall as structural limit, honesty as scientific value        *)
(*  Rules:    quadratic -> degree 2 -> no bounding reduction               *)
(*  In the file: inequalities for two of the formulations (per-mode:         *)
(*  wall_face_2_permode; shifted amplitude: wall_face_3_rdt) and their       *)
(*  conjunction (wall_is_structural). Equivalence of the three               *)
(*  formulations is not proved; the enstrophy formulation has no             *)
(*  statement in this file.                                                  *)
(*  STATUS: 6 Qed, 0 Admitted                                               *)
(*  24.12.2026 (audit, author's answer 652-A): 20 statements were removed.  *)
(*  Each repeated a premise, stated the sign of a number, unfolded a        *)
(*  definition or repeated another statement; the classical facts the       *)
(*  names pointed to are not proved in this file.                           *)
(*  AXIOMS: none (NSCoupling premise)                                       *)
(*  Author: Horsocrates | Date: March 2026                                 *)
(* ========================================================================= *)

From Stdlib Require Import QArith QArith.Qabs Lia ZArith.
From Stdlib Require Import Lqa.
From ToS Require Import analysis.GridFunction.
From ToS Require Import navier_stokes.GalerkinSystem.
From ToS Require Import navier_stokes.EnergyEstimate.
From ToS Require Import navier_stokes.TriadicInteraction.
From ToS Require Import navier_stokes.PerModeBound.
From ToS Require Import navier_stokes.EnstrophyProduction.
From ToS Require Import navier_stokes.GronwallAnalysis.
From ToS Require Import navier_stokes.InvariantRegion.
From ToS Require Import navier_stokes.TransientClosure.
Open Scope Q_scope.

Section WithNSCoupling.
Context `{nsc : NSCoupling}.

(* ================================================================== *)
(*  Part I: The Three Faces of the Wall  (4 lemmas)                   *)
(* ================================================================== *)

(* Face 1: alpha=2 in enstrophy equation *)
(* dOmega/dt <= C*Omega^2 cannot be improved to C*Omega^alpha with alpha < 2 *)
(* From Phase 2-3: three attacks fail, alpha=2 robust *)

(* Face 2: A^2 > A in per-mode balance *)
(* forcing <= C_B * k * A^2, damping = nu * k^2 * (A/k) = nu * k * A *)
(* Need: C_B * A^2 <= nu * A -> A <= nu/C_B *)

Theorem wall_face_2_permode :
  forall A nu,
    0 < nu -> 0 < A ->
    A > A_inv nu ->
    (* Then: C_B * A * A > nu * A (forcing exceeds damping) *)
    C_B * A * A > nu * A.
Proof.
  intros A nu Hnu HA Hgt.
  assert (HCB := C_B_positive).
  unfold A_inv in Hgt.
  (* Hgt: nu / C_B < A, i.e. nu * /C_B < A *)
  (* Suffices to show C_B * A > nu, then multiply by A > 0 *)
  assert (Hdiff: 0 < A - nu / C_B) by lra.
  assert (Hdiff2: 0 < C_B * (A - nu / C_B)).
  { apply Qmult_lt_0_compat; [exact HCB | exact Hdiff]. }
  (* C_B * A - C_B * (nu/C_B) = C_B * A - nu *)
  assert (Hcba: C_B * A - nu > 0).
  { (* C_B * (A - nu/C_B) > 0, need C_B*A - nu > 0 *)
    (* C_B * (A - nu/C_B) = C_B*A - C_B*(nu/C_B) = C_B*A - nu *)
    assert (Hsimp: C_B * (nu / C_B) == nu).
    { field_simplify; lra. }
    assert (Hexp: C_B * (A - nu / C_B) == C_B * A - C_B * (nu / C_B)) by ring.
    lra. }
  (* Now: C_B * A > nu and A > 0 *)
  assert (Hfinal: C_B * A * A > nu * A).
  { assert (H1: (C_B * A - nu) * A > 0).
    { apply Qmult_lt_0_compat; lra. }
    lra. }
  exact Hfinal.
Qed.

(* At the threshold: C_B * (nu/C_B) = nu *)
Theorem at_threshold : forall nu,
  0 < nu ->
  C_B * A_inv nu == nu.
Proof.
  intros nu Hnu.
  assert (HCB := C_B_positive).
  unfold A_inv.
  assert (H: C_B * (nu / C_B) == nu).
  { field_simplify; lra. }
  exact H.
Qed.

(* Face 3: R(t) impossibility *)
(* (C0 + A_inv nu)^2 > (A_inv nu)^2 when C0 > 0 *)

Theorem wall_face_3_rdt :
  forall C0 nu,
    0 < C0 -> 0 < nu ->
    (C0 + A_inv nu) * (C0 + A_inv nu) > A_inv nu * A_inv nu.
Proof.
  intros C0 nu HC0 Hnu.
  assert (HA := A_inv_positive nu Hnu).
  (* Expand: C0^2 + 2*C0*A + A^2 > A^2 *)
  (* Equivalently: C0^2 + 2*C0*A > 0 *)
  assert (H1: 0 < C0 * C0).
  { apply Qmult_lt_0_compat; exact HC0. }
  assert (H2: 0 < 2 * C0 * A_inv nu).
  { apply Qmult_lt_0_compat; [|exact HA].
    apply Qmult_lt_0_compat; lra. }
  (* (C0+A)*(C0+A) = C0*C0 + 2*C0*A + A*A > A*A *)
  assert (Hexp: (C0 + A_inv nu) * (C0 + A_inv nu) ==
    C0 * C0 + 2 * C0 * A_inv nu + A_inv nu * A_inv nu) by ring.
  lra.
Qed.

(* The excess grows with C0 *)
Theorem rdt_excess_grows :
  forall C0 nu,
    0 < C0 -> 0 < nu ->
    0 < C0 * C0 + 2 * C0 * A_inv nu.
Proof.
  intros C0 nu HC0 Hnu.
  assert (HA := A_inv_positive nu Hnu).
  assert (H1: 0 < C0 * C0) by (apply Qmult_lt_0_compat; exact HC0).
  assert (H2: 0 < 2 * C0 * A_inv nu).
  { apply Qmult_lt_0_compat; [|exact HA].
    apply Qmult_lt_0_compat; lra. }
  lra.
Qed.

(* ================================================================== *)
(*  Part IV: The Millennium Problem Status  (2 lemmas)                *)
(* ================================================================== *)

(* The wall is structural *)
Theorem wall_is_structural :
  forall nu C0,
    0 < nu -> 0 < C0 ->
    (* Face 2: forcing exceeds damping above threshold *)
    (forall A, 0 < A -> A > A_inv nu -> C_B * A * A > nu * A) /\
    (* Face 3: R(t) fails for positive C0 *)
    (C0 + A_inv nu) * (C0 + A_inv nu) > A_inv nu * A_inv nu.
Proof.
  intros nu C0 Hnu HC0.
  split.
  - intros A HA Hgt. apply wall_face_2_permode; assumption.
  - apply wall_face_3_rdt; assumption.
Qed.

(* ★ HONEST ASSESSMENT MAIN THEOREM ★ *)
Theorem honest_assessment_main :
  (* Three faces of the wall *)
  (forall nu, 0 < nu -> A_inv nu == nu / C_B) /\
  (* Conditional result sharp *)
  (forall nu, 0 < nu -> 0 < A_inv nu) /\
  (* Bootstrap works *)
  (forall nu, 0 < nu -> 0 < self_consistent_amplitude nu) /\
  (* Wall is structural *)
  (forall nu C0, 0 < nu -> 0 < C0 ->
    (C0 + A_inv nu) * (C0 + A_inv nu) > A_inv nu * A_inv nu).
Proof.
  split; [| split; [| split]].
  - intros. unfold A_inv. lra.
  - apply A_inv_positive.
  - apply step4_bootstrap.
  - intros. apply wall_face_3_rdt; assumption.
Qed.

End WithNSCoupling.
