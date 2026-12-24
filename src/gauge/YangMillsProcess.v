(** * YangMillsProcess.v — The gap at β = 1 as a process in the number of terms
    Elements: process mass gap, spectral gap, two readings of mass gap
    Roles:    P4 (process) interpretation of the SU(2) lattice gap at β = 1
    Rules:    the property is stated for the sequence gap_M (terms 0..M of the series)
    Status:   complete
    STATUS: 12 Qed, 0 Admitted, 0 axioms
    Author: Horsocrates | Date: March 2026
*)

(* ========================================================================= *)
(*        YANG-MILLS PROCESS — Partial sums of the gap at β = 1              *)
(*                                                                           *)
(*  The sequence gap_M: the terms 0..M of the Bessel series are kept         *)
(*  (289/384, 7541/7680, 367489/368640, ...; the sum is a role-limit).       *)
(*  PROVED at β=1: lower bound 289/384, differences ≤ 2·(1/4)^M, growth.     *)
(*                                                                           *)
(*  INTENDED READING (P4): the gap is the process, not a completed object.   *)
(*  The lattice spacing and the volume do not vary with M;                   *)
(*  the limits a → 0 and L → ∞: horizon.                                     *)
(*  STATUS: 12 Qed, 0 Admitted                                               *)
(*  AXIOMS: none                                                              *)
(* ========================================================================= *)

From Stdlib Require Import QArith QArith.Qabs Lia ZArith.
From Stdlib Require Import Lqa.
Open Scope Q_scope.

From ToS Require Import CauchyReal.
From ToS Require Import SeriesConvergence.
From ToS Require Import gauge.CharacterTransfer.
From ToS Require Import gauge.SpectralGapCorrect.
From ToS Require Import gauge.ProcessMassGap.
From ToS Require Import gauge.GapDecayRate.
From ToS Require Import gauge.SU2TransferMatrix.
From ToS Require Import gauge.YangMillsFinal.

(* ================================================================== *)
(*  Part I: P4 Mass Gap — What It Means                                *)
(* ================================================================== *)

(** The definition: the sequence gap_M (terms 0..M of the series) satisfies
    PMG1-PMG3: a common lower bound, geometric differences, growth.
    P4 reading: the gap is this process; the sum itself is a role-limit. *)

Definition p4_mass_gap_exists (beta : Q) : Prop :=
  has_process_mass_gap (su2_gap_process beta).

(** The sequence gap_M at β = 1 has these three properties *)
Theorem p4_mass_gap_beta_1 : p4_mass_gap_exists 1.
Proof. exact su2_has_process_mass_gap. Qed.

(* ================================================================== *)
(*  Part II: Structural Properties                                     *)
(* ================================================================== *)

(** The gap process is strictly positive at every stage *)
Theorem gap_process_positive : forall M,
  0 < su2_gap_process 1 M.
Proof. exact (pmg_gap_positive _ su2_has_process_mass_gap). Qed.

(** The gap process is monotonically increasing *)
Theorem gap_process_monotone : forall M N,
  (M <= N)%nat -> su2_gap_process 1 M <= su2_gap_process 1 N.
Proof. exact (pmg_monotone_le _ su2_has_process_mass_gap). Qed.

(** The gap has a uniform lower bound *)
Theorem gap_process_lower_bound : forall M,
  289 # 384 <= su2_gap_process 1 M.
Proof. exact pmg1_beta_1. Qed.

(** The gap process converges exponentially *)
Theorem gap_process_cauchy : forall M,
  Qabs (su2_gap_process 1 (S M) - su2_gap_process 1 M) <= 2 * Qpow (1 # 4) M.
Proof. exact pmg2_beta_1. Qed.

(* ================================================================== *)
(*  Part III: Connection to Spectral Gap                               *)
(* ================================================================== *)

(** The first member (M = 0) is nonzero for ALL rational β > 0 *)
Theorem spectral_gap_universal : forall beta,
  0 < beta -> 0 < su2_gap_process beta 0%nat.
Proof. exact pmg_spectral_all_beta. Qed.

(** Concrete spectral gap values *)
Theorem concrete_gaps :
  su2_gap_process 1 0%nat == 289 # 384 /\
  su2_gap_process 1 1%nat == 7541 # 7680 /\
  su2_gap_process 1 2%nat == 367489 # 368640.
Proof.
  split; [exact su2_gap_at_0|].
  split; [exact su2_gap_at_1|].
  exact su2_gap_at_2.
Qed.

(** The gap increases from M=0 to M=1 *)
Theorem gap_increases_01 :
  su2_gap_process 1 0%nat < su2_gap_process 1 1%nat.
Proof. exact su2_gap_increasing_0_1. Qed.

(** The gap increases from M=1 to M=2 *)
Theorem gap_increases_12 :
  su2_gap_process 1 1%nat < su2_gap_process 1 2%nat.
Proof. exact su2_gap_increasing_1_2. Qed.

(* ================================================================== *)
(*  Part IV: Two Readings of Yang-Mills Mass Gap                       *)
(* ================================================================== *)

(** Reading 1 (Standard Millennium Problem):
    - Requires continuum limit a → 0
    - Requires infinite volume limit L → ∞
    - Requires Lorentz-covariant formulation
    - Horizon: the lattice model here does not address these *)

(** Reading 2 (P4/Theory of Systems):
    - Mass gap = a property of a PROCESS of finite stages
    - No completed infinite object needed
    - Proved here for the stages M (terms 0..M of the series) at β = 1
    - For stages = finer or larger lattices: horizon *)

(** Four facts side by side (the last two coincide) *)
Theorem two_readings :
  (* The sequence gap_M at β = 1 has the property *)
  p4_mass_gap_exists 1 /\
  (* In another model (su2_gap_at_k) the gap goes to 0 along the orbit *)
  (forall beta eps, 0 < beta -> beta < 8 -> 0 < eps ->
    exists k : nat, su2_gap_at_k beta k < eps) /\
  (forall beta, 0 < beta -> 0 < spectral_gap 1 beta 0) /\
  (* The previous item once more *)
  (forall beta, 0 < beta -> 0 < spectral_gap 1 beta 0).
Proof.
  split; [exact su2_has_process_mass_gap|].
  split; [exact su2_gap_vanishes|].
  split; [exact spectral_gap_pos_all_rational|].
  exact spectral_gap_pos_all_rational.
Qed.

(* ================================================================== *)
(*  Part V: Integration with Yang-Mills Final                          *)
(* ================================================================== *)

(** Connection: gap_M at β = 1, first terms at rational β, the orbit *)
Theorem yang_mills_with_process :
  (* The sequence gap_M at β=1 *)
  p4_mass_gap_exists 1 /\
  (* Spectral gap for all rational β > 0 *)
  (forall beta, 0 < beta -> 0 < spectral_gap 1 beta 0) /\
  (* RG wall: gap vanishes along orbits *)
  (forall beta eps, 0 < beta -> beta < 8 -> 0 < eps ->
    exists k : nat, su2_gap_at_k beta k < eps) /\
  (* Mass gap positive for β ∈ (0,8) *)
  (forall beta, 0 < beta -> beta < 8 -> 0 < su2_mass_gap beta).
Proof.
  split; [exact su2_has_process_mass_gap|].
  split; [exact spectral_gap_pos_all_rational|].
  split; [exact su2_gap_vanishes|].
  exact su2_mass_gap_positive.
Qed.

(* ================================================================== *)
(*  Part VI: Summary                                                    *)
(* ================================================================== *)

Theorem yang_mills_process_summary :
  (* The sequence gap_M at β=1 has the three properties *)
  p4_mass_gap_exists 1 /\
  (* Gap positive at every stage *)
  (forall M, 0 < su2_gap_process 1 M) /\
  (* Gap monotonically increasing *)
  (forall M, su2_gap_process 1 M <= su2_gap_process 1 (S M)) /\
  (* Gap uniformly bounded below *)
  (forall M, 289 # 384 <= su2_gap_process 1 M) /\
  (* Gap converges exponentially *)
  (forall M, Qabs (su2_gap_process 1 (S M) - su2_gap_process 1 M) <= 2 * Qpow (1 # 4) M) /\
  (* First terms: nonzero at every rational β > 0 *)
  (forall beta, 0 < beta -> 0 < spectral_gap 1 beta 0).
Proof.
  split; [exact su2_has_process_mass_gap|].
  split; [exact gap_process_positive|].
  split; [exact pmg3_beta_1|].
  split; [exact pmg1_beta_1|].
  split; [exact pmg2_beta_1|].
  exact spectral_gap_pos_all_rational.
Qed.

(* ================================================================== *)
(*  CHECKS                                                              *)
(* ================================================================== *)

Check p4_mass_gap_beta_1.
Check gap_process_positive.
Check gap_process_monotone.
Check gap_process_lower_bound.
Check gap_process_cauchy.
Check spectral_gap_universal.
Check concrete_gaps.
Check two_readings.
Check yang_mills_with_process.
Check yang_mills_process_summary.
Print Assumptions yang_mills_process_summary.
