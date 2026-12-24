(** * YangMillsSealed.v — The lattice gap at β = 1 with properties named OS1-5
    Elements: ym_lattice_os_bundle, os1/2/3_verified
    Roles:    capstone connecting the definitions named OS1-3 to the gap number
    Rules:    the names OS1-3 have definitions; two of them hold for every function
    Status:   complete
    STATUS: 11 Qed, 0 Admitted, 0 axioms
    Author: Horsocrates | Date: March 2026
*)

(* ========================================================================= *)
(*        YANG-MILLS SEALED — The lattice gap at β = 1                       *)
(*                                                                           *)
(*  Uses three definitions named after the OS axioms:                        *)
(*    OS1: is_lattice_analytic (each value is a fraction; true of all)       *)
(*    OS2: is_tempered (|G| ≤ C)                                             *)
(*    OS3: is_SO4_invariant (d1 = d2 gives equal values; true of all)        *)
(*                                                                           *)
(*  The OS axioms themselves (analyticity, SO(4), decay): horizon.           *)
(*                                                                           *)
(*  STATUS: 11 Qed, 0 Admitted                                               *)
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
From ToS Require Import gauge.ReflectionPositiveProof.
From ToS Require Import gauge.ClusterProof.
From ToS Require Import gauge.CorrelationProof.
From ToS Require Import gauge.HilbertConstruction.
From ToS Require Import gauge.PhaseB_Synthesis.
From ToS Require Import gauge.FormalAnalytic.
From ToS Require Import gauge.FormalTempered.
From ToS Require Import gauge.FormalSO4.

(* ================================================================== *)
(*  Part I: All OS Axioms with Formal Definitions  (~6 lemmas)        *)
(* ================================================================== *)

(** OS1 by name: each value is a fraction (true of every function Q -> Q) *)
Theorem sealed_os1 : forall J j t_sep,
  is_lattice_analytic (fun beta => full_correlation J t_sep j beta 0).
Proof. exact os1_formal. Qed.

(** OS2 by name: the correlation at β=1 is bounded in t *)
Theorem sealed_os2 : forall J j,
  j = 0%nat \/ j = 1%nat ->
  is_tempered (fun t => full_correlation J t j 1 0).
Proof. exact os2_formal_at_1. Qed.

(** OS3 by name: equal separations give equal values (true of every function) *)
Theorem sealed_os3 : forall J j beta M,
  is_SO4_invariant (fun t => full_correlation J t j beta M).
Proof. exact os3_formal. Qed.

(** OS4 by name: a sum of squares with weights t_j is nonnegative *)
Theorem sealed_os4 : forall beta f,
  0 <= beta -> beta <= 2 ->
  0 <= rp_inner_matrix 1 beta 0 f.
Proof. exact reflection_positivity_from_matrix. Qed.

(** OS5 by name: some power of gap_ratio 1 = 47/336 is below ε *)
Theorem sealed_os5 : forall eps,
  0 < eps ->
  exists N, Qpow (gap_ratio 1) N < eps.
Proof. exact gap_ratio_vanishes_1. Qed.

(* ================================================================== *)
(*  Part II: The Sealed Theorem  (~4 lemmas)                          *)
(* ================================================================== *)

(** Summary at β = 1: the gap number and five properties (first terms, M = 0) *)
Theorem ym_lattice_os_bundle :
  (* For the SU(2) lattice model at β = 1: *)

  (* Mass gap = 289/384 > 0 *)
  (matrix_mass_gap 1 1 0 == 289 # 384) /\
  (0 < matrix_mass_gap 1 1 0) /\

  (* OS1 by name: each value is a fraction *)
  (forall j t_sep,
    is_lattice_analytic (fun beta => full_correlation 1 t_sep j beta 0)) /\

  (* OS2 by name: bounded in t *)
  (forall j, j = 0%nat \/ j = 1%nat ->
    is_tempered (fun t => full_correlation 1 t j 1 0)) /\

  (* OS3 by name: equal separations give equal values *)
  (forall j,
    is_SO4_invariant (fun t => full_correlation 1 t j 1 0)) /\

  (* OS4: reflection positivity *)
  (forall f, 0 <= rp_inner_matrix 1 1 0 f) /\

  (* OS5: cluster property *)
  (forall eps, 0 < eps ->
    exists N, Qpow (gap_ratio 1) N < eps) /\

  (* A record named WightmanQFT with a positive gap number *)
  (exists qft : WightmanQFT, 0 < wqft_gap qft).
Proof.
  refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ _))))))).
  - exact lqft_gap_value_1.
  - exact lqft_strict_gap_1.
  - intros j t_sep. exact (os1_formal 1 j t_sep).
  - intros j Hj. exact (os2_formal_at_1 1 j Hj).
  - intros j. exact (os3_formal 1 j 1 0).
  - intros f. apply reflection_positivity_from_matrix; lra.
  - exact gap_ratio_vanishes_1.
  - exact os_to_wightman_at_1.
Qed.

(* ================================================================== *)
(*  Part III: OS1-3 Formal Verification  (~3 lemmas)                  *)
(* ================================================================== *)

Theorem os1_analytic_verified :
  (* Each value of the correlation is a fraction *)
  forall j t_sep,
    is_lattice_analytic (fun beta => full_correlation 1 t_sep j beta 0).
Proof. intros. apply os1_formal. Qed.

Theorem os2_tempered_verified :
  (* The correlation is bounded in t *)
  forall j, j = 0%nat \/ j = 1%nat ->
    is_tempered (fun t => full_correlation 1 t j 1 0).
Proof. intros. apply os2_formal_at_1. assumption. Qed.

Theorem os3_invariant_verified :
  (* f(d₁)=f(d₂) when d₁=d₂ (true of every function) *)
  forall j,
    is_SO4_invariant (fun t => full_correlation 1 t j 1 0).
Proof. intros. apply os3_formal. Qed.

(* ================================================================== *)
(*  Part IV: Final Status  (~2 lemmas)                                *)
(* ================================================================== *)

(** Final status: the mass gap is the concrete positive rational 289/384
    (June 2026: was `exists gap, gap == 289#384 /\ 0 < gap` — a pinned
    existential about a fresh variable; the content is the value and
    positivity of the ACTUAL matrix mass gap). *)
Theorem final_status :
  matrix_mass_gap 1 1 0 == 289 # 384 /\ 0 < matrix_mass_gap 1 1 0.
Proof.
  split.
  - exact lqft_gap_value_1.
  - exact lqft_strict_gap_1.
Qed.

(** Summary of the properties named OS1-OS5 *)
Theorem ym_lattice_os_summary :
  (* OS1 formal *) (forall J j t_sep,
    is_lattice_analytic (fun beta => full_correlation J t_sep j beta 0)) /\
  (* OS2 formal *) (forall J j, j = 0%nat \/ j = 1%nat ->
    is_tempered (fun t => full_correlation J t j 1 0)) /\
  (* OS3 formal *) (forall J j beta M,
    is_SO4_invariant (fun t => full_correlation J t j beta M)) /\
  (* OS4 *) (forall beta f, 0 <= beta -> beta <= 2 ->
    0 <= rp_inner_matrix 1 beta 0 f) /\
  (* OS5 *) (forall eps, 0 < eps -> exists N, Qpow (gap_ratio 1) N < eps) /\
  (* Wightman *) (exists qft : WightmanQFT, 0 < wqft_gap qft).
Proof.
  refine (conj _ (conj _ (conj _ (conj _ (conj _ _))))).
  - exact os1_formal.
  - exact os2_formal_at_1.
  - exact os3_formal.
  - exact reflection_positivity_from_matrix.
  - exact gap_ratio_vanishes_1.
  - exact os_to_wightman_at_1.
Qed.

(* ================================================================== *)
(*  CHECKS                                                             *)
(* ================================================================== *)

Check sealed_os1. Check sealed_os2. Check sealed_os3.
Check sealed_os4. Check sealed_os5.
Check ym_lattice_os_bundle.
Check os1_analytic_verified. Check os2_tempered_verified. Check os3_invariant_verified.
Check final_status. Check ym_lattice_os_summary.

Print Assumptions ym_lattice_os_bundle.
Print Assumptions ym_lattice_os_summary.