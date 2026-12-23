(** * Process2DPhysics.v -- 2D String Tension and Confinement
    Theory of Systems - Phase 51: Connect gauge/2D to Physics

    Elements: sigma_2d from eigenvalue ratio, correlation length
    Roles:    2D confinement from spatial plaquettes
    Rules:    sigma_2D > 0 at beta = 1, 2, 4, 8 (first order)
    Status:   complete

    Connects existing gauge/2D infrastructure (125 Qed in 7 files)
    to physical observables. Proved: at beta=8 the 1D gap is 0 and
    the 2D gap is 3/4. Reading: confinement in 2D where 1D has none.

    sigma_2D(beta) = -ln(gamma^2) where gamma = 1 - beta/16
    First order, proved: sigma_2D(8) = 3/4, sigma_2D(1) = 31/256

    STATUS: ~35 Qed, 0 Admitted, 0 axioms
    Author: Horsocrates | Date: March 2026
*)

From Stdlib Require Import QArith QArith.Qabs Lia ZArith.
From Stdlib Require Import Lqa.

Open Scope Q_scope.

From ToS Require Import process.ProcessCore.
From ToS Require Import process.ProcessArithmetic.
From ToS Require Import process.ProcessBounds.
From ToS Require Import process.ProcessStringTension.
From ToS Require Import gauge.Coupled2D.
From ToS Require Import gauge.BlockDiagonal2D.
From ToS Require Import gauge.Gap2D.
From ToS Require Import gauge.TransferMatrix.

(* ================================================================== *)
(*  Part I: 2D String Tension  (~12 lemmas)                           *)
(* ================================================================== *)

(** 2D eigenvalue structure:
    eigenvalue_minus(beta) = 1 - alpha^2 = 1 - (1-beta/8)^2  (antisymmetric)
    eigenvalue_q(beta) = gamma^2 * eigenvalue_minus              (mixed)

    Physical sigma_2D = -ln(eigenvalue_q / eigenvalue_minus) = -ln(gamma^2)
    where gamma = 1 - beta/16 *)

Definition sigma_2d (beta : Q) (order : nat) : Q :=
  let gamma := gamma_2d beta in
  let gamma_sq := gamma * gamma in
  neg_ln_taylor (1 - gamma_sq) order.

(** gamma^2 at key beta values *)
Lemma gamma_sq_at_8 : gamma_2d 8 * gamma_2d 8 == 1 # 4.
Proof.
  rewrite gamma_at_8. unfold Qeq. simpl. lia.
Qed.

Lemma gamma_sq_at_1 : gamma_2d 1 * gamma_2d 1 == 225 # 256.
Proof.
  unfold gamma_2d, Qeq. simpl. lia.
Qed.

Lemma gamma_sq_at_2 : gamma_2d 2 * gamma_2d 2 == 49 # 64.
Proof.
  unfold gamma_2d, Qeq. simpl. lia.
Qed.

Lemma gamma_sq_at_4 : gamma_2d 4 * gamma_2d 4 == 9 # 16.
Proof.
  unfold gamma_2d, Qeq. simpl. lia.
Qed.

(** 1 - gamma^2 at key points (argument to neg_ln_taylor) *)
Lemma one_minus_gamma_sq_8 : 1 - gamma_2d 8 * gamma_2d 8 == 3 # 4.
Proof. assert (H := gamma_sq_at_8). lra. Qed.

Lemma one_minus_gamma_sq_1 : 1 - gamma_2d 1 * gamma_2d 1 == 31 # 256.
Proof. assert (H := gamma_sq_at_1). lra. Qed.

Lemma one_minus_gamma_sq_2 : 1 - gamma_2d 2 * gamma_2d 2 == 15 # 64.
Proof. assert (H := gamma_sq_at_2). lra. Qed.

Lemma one_minus_gamma_sq_4 : 1 - gamma_2d 4 * gamma_2d 4 == 7 # 16.
Proof. assert (H := gamma_sq_at_4). lra. Qed.

(** sigma_2D at beta=8, order 1: 3/4 ~ 0.750
    Full: ln(4) = 2*ln(2) ~ 1.386 *)
Lemma sigma_2d_at_8_order1 : sigma_2d 8 1 == 3 # 4.
Proof.
  unfold sigma_2d.
  assert (Hx := one_minus_gamma_sq_8).
  assert (Htlr := taylor_order_1 (1 - gamma_2d 8 * gamma_2d 8)).
  lra.
Qed.

(** sigma_2D at beta=1, order 1: 31/256 ~ 0.121 *)
Lemma sigma_2d_at_1_order1 : sigma_2d 1 1 == 31 # 256.
Proof.
  unfold sigma_2d.
  assert (Hx := one_minus_gamma_sq_1).
  assert (Htlr := taylor_order_1 (1 - gamma_2d 1 * gamma_2d 1)).
  lra.
Qed.

(** sigma_2D at beta=2, order 1: 15/64 ~ 0.234 *)
Lemma sigma_2d_at_2_order1 : sigma_2d 2 1 == 15 # 64.
Proof.
  unfold sigma_2d.
  assert (Hx := one_minus_gamma_sq_2).
  assert (Htlr := taylor_order_1 (1 - gamma_2d 2 * gamma_2d 2)).
  lra.
Qed.

(** sigma_2D at beta=4, order 1: 7/16 ~ 0.438 *)
Lemma sigma_2d_at_4_order1 : sigma_2d 4 1 == 7 # 16.
Proof.
  unfold sigma_2d.
  assert (Hx := one_minus_gamma_sq_4).
  assert (Htlr := taylor_order_1 (1 - gamma_2d 4 * gamma_2d 4)).
  lra.
Qed.

(* ================================================================== *)
(*  Part II: sigma_2D Positivity and Monotonicity  (~6 lemmas)        *)
(* ================================================================== *)

Lemma sigma_2d_positive_8 : 0 < sigma_2d 8 1.
Proof. rewrite sigma_2d_at_8_order1. lra. Qed.

Lemma sigma_2d_positive_1 : 0 < sigma_2d 1 1.
Proof. rewrite sigma_2d_at_1_order1. lra. Qed.

Lemma sigma_2d_positive_2 : 0 < sigma_2d 2 1.
Proof. rewrite sigma_2d_at_2_order1. lra. Qed.

Lemma sigma_2d_positive_4 : 0 < sigma_2d 4 1.
Proof. rewrite sigma_2d_at_4_order1. lra. Qed.

(** sigma_2D at beta=1 is below sigma_2D at beta=8 (first order) *)
Lemma sigma_2d_increases : sigma_2d 1 1 < sigma_2d 8 1.
Proof.
  rewrite sigma_2d_at_1_order1. rewrite sigma_2d_at_8_order1. lra.
Qed.

(** sigma_2D monotone at 4 points *)
Theorem sigma_2d_monotone :
  sigma_2d 1 1 < sigma_2d 2 1 /\
  sigma_2d 2 1 < sigma_2d 4 1 /\
  sigma_2d 4 1 < sigma_2d 8 1.
Proof.
  rewrite sigma_2d_at_1_order1. rewrite sigma_2d_at_2_order1.
  rewrite sigma_2d_at_4_order1. rewrite sigma_2d_at_8_order1.
  split; [lra | split; lra].
Qed.

(* ================================================================== *)
(*  Part III: Dimension Comparison  (~5 lemmas)                       *)
(* ================================================================== *)

(** THE KEY RESULT: at beta=8 the 1D gap is zero and sigma_2D is positive

    1D at beta=8: mass_gap_2x2 8 = 0 (reading: deconfined)
    2D at beta=8: gap_antisymmetric 8 = 3/4 > 0 (reading: confined)
    That the spatial plaquette term is the cause is a reading, not a statement. *)

Theorem dimension_upgrade_sigma :
  (* 1D: gap = 0 at beta=8 -> sigma_1D = 0 *)
  (* 2D: gap = 3/4 > 0 at beta=8 -> sigma_2D > 0 *)
  mass_gap_2x2 8 == 0 /\ 0 < sigma_2d 8 1.
Proof.
  split.
  - exact gap_vanishes_at_8.
  - exact sigma_2d_positive_8.
Qed.

(** sigma_2D > 0 at the four computed beta values, first order (reading: confinement) *)
Theorem confinement_2d_always :
  0 < sigma_2d 1 1 /\ 0 < sigma_2d 2 1 /\
  0 < sigma_2d 4 1 /\ 0 < sigma_2d 8 1.
Proof.
  split; [exact sigma_2d_positive_1 |
  split; [exact sigma_2d_positive_2 |
  split; [exact sigma_2d_positive_4 | exact sigma_2d_positive_8]]].
Qed.

(** Gap comparison: 2D gap at beta=8 from existing Gap2D *)
Theorem gap_2d_vs_1d :
  (* 1D: gap vanishes *)
  mass_gap_2x2 8 == 0 /\
  (* 2D: gap = 3/4 *)
  gap_antisymmetric 8 == 3 # 4 /\
  (* 2D gap is positive *)
  0 < gap_antisymmetric 8.
Proof.
  split; [exact gap_vanishes_at_8 |
  split; [exact gap_anti_at_8 |
          assert (H := gap_anti_at_8); lra]].
Qed.

(** At beta=1 the 2D gap and sigma_2D are positive (the 1D gap is not in the statement) *)
Theorem gap_and_sigma_2d_positive_at_1 :
  0 < gap_antisymmetric 1 /\ 0 < sigma_2d 1 1.
Proof.
  split; [exact gap_anti_positive_at_1 | exact sigma_2d_positive_1].
Qed.

(* ================================================================== *)
(*  Part IV: Correlation Length  (~5 lemmas)                          *)
(* ================================================================== *)

(** Correlation length: xi = 1/sigma
    Short xi = deep confinement, long xi = near deconfinement *)

Definition corr_length_inv_2d (beta : Q) (order : nat) : Q :=
  sigma_2d beta order.

(** xi = 1/sigma at first order, beta=8: 4/3 ~ 1.33 lattice units *)
(** xi = 1/sigma at first order, beta=1: 256/31 ~ 8.26 lattice units *)

(** Inverse correlation length at beta=8 > at beta=1 *)
Lemma corr_length_inv_comparison :
  corr_length_inv_2d 1 1 < corr_length_inv_2d 8 1.
Proof.
  unfold corr_length_inv_2d. exact sigma_2d_increases.
Qed.

(** All inverse correlation lengths positive *)
Lemma corr_length_inv_positive :
  0 < corr_length_inv_2d 1 1 /\ 0 < corr_length_inv_2d 8 1.
Proof.
  split; [exact sigma_2d_positive_1 | exact sigma_2d_positive_8].
Qed.

(* ================================================================== *)
(*  Part V: sigma_2D Curve  (~5 lemmas)                               *)
(* ================================================================== *)

(** sigma_2D as process in beta (at fixed order) *)
Definition sigma_2d_curve_point (beta : Q) : Q := sigma_2d beta 1.

(** The 4-point curve *)
Theorem sigma_2d_curve :
  sigma_2d_curve_point 1 == 31 # 256 /\
  sigma_2d_curve_point 2 == 15 # 64 /\
  sigma_2d_curve_point 4 == 7 # 16 /\
  sigma_2d_curve_point 8 == 3 # 4.
Proof.
  unfold sigma_2d_curve_point.
  split; [exact sigma_2d_at_1_order1 |
  split; [exact sigma_2d_at_2_order1 |
  split; [exact sigma_2d_at_4_order1 | exact sigma_2d_at_8_order1]]].
Qed.

(** 1 - gamma^2 is in (0,1) at beta=1 and beta=8 (convergence is not stated) *)
Lemma taylor_arg_in_unit :
  0 < 1 - gamma_2d 1 * gamma_2d 1 < 1 /\
  0 < 1 - gamma_2d 8 * gamma_2d 8 < 1.
Proof.
  split.
  - assert (H := one_minus_gamma_sq_1). lra.
  - assert (H := one_minus_gamma_sq_8). lra.
Qed.

(** Phase 51 summary *)
Theorem three_quarters_positive :
  (* The statement itself is only 0 < 3/4; elsewhere in the file: *)
  (* sigma_2D = -ln(gamma^2) where gamma = 1-beta/16, taken to first order *)
  (* sigma_2d_curve: 31/256, 15/64, 7/16, 3/4 at beta = 1, 2, 4, 8 *)
  (* confinement_2d_always: all four are positive; phase transition is not stated *)
  (* dimension_upgrade_sigma: at beta=8 the 1D gap is 0, sigma_2D is positive *)
  (* corr_length_inv_comparison: 1/xi at beta=1 is below 1/xi at beta=8 *)
  (* sigma_2d_monotone: the four values increase with beta *)
  0 < 3#4.
Proof. vm_compute. reflexivity. Qed.
