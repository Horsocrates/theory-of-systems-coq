(** * ProcessPMGUnified.v — One Record, Many Domains
    Elements: all PMG variants (Markov, quantum, Schrödinger, essential)
    Roles:    one record of conditions, six example sequences
    Rules:    three sequences satisfy the record, three do not
    Status:   complete
    STATUS: 12 Qed, 0 Admitted, 0 axioms
    Author: Horsocrates | Date: March 2026
*)

(* ========================================================================= *)
(*        PMG UNIFIED — One Record, Many Domains                               *)
(*                                                                           *)
(*  has_process_mass_gap is one Record applied to example sequences:       *)
(*    - Markov chains (1 − λ₂)                                            *)
(*    - Quantum Hamiltonians (E₁ − E₀)                                   *)
(*    - Schrödinger with confinement (gap ≈ ω)                            *)
(*    - Essential spectral gap (a failure example only)                     *)
(*    - Gauge theory: a domain tag only, no example in this file           *)
(*                                                                           *)
(*  Failure examples (the physics is a reading, not a statement):          *)
(*    - Free particle: the sequence 30/(n+1)^2                            *)
(*    - Cycle walk: the sequence 20/(n+1)^2                                *)
(*    - Accumulating spectrum: the sequence 1/(n+2)                        *)
(*                                                                           *)
(*  STATUS: 12 Qed, 0 Admitted                                             *)
(*  AXIOMS: none                                                             *)
(* ========================================================================= *)

From Stdlib Require Import QArith QArith.Qabs Lia ZArith.
From Stdlib Require Import Lqa.

Open Scope Q_scope.

From ToS Require Import process.ProcessCore.
From ToS Require Import process.ProcessArithmetic.
From ToS Require Import process.ProcessBounds.
From ToS Require Import process.ProcessPMGMarkov.
From ToS Require Import process.ProcessPMGQuantum.
From ToS Require Import process.ProcessPMGSchrodinger.
From ToS Require Import process.ProcessPMGEssential.
From ToS Require Import SeriesConvergence.

(* ================================================================== *)
(*  Part I: Universality of PMG  (~5 lemmas)                          *)
(* ================================================================== *)

(** The same conditions are applied to sequences from several domains *)
(** Only the process changes, not the record *)

(** Domain enumeration *)
Inductive PMG_Domain :=
  | Domain_Markov
  | Domain_Quantum
  | Domain_Schrodinger
  | Domain_Essential
  | Domain_Gauge.

(** PMG failure classification *)
Inductive PMG_Failure :=
  | Failure_Massless        (* gap → 0: free particle *)
  | Failure_PhaseTransition  (* gap vanishes at critical point *)
  | Failure_Continuous.      (* continuous spectrum, no isolated ground *)

(** All PMG instances use the same three conditions *)
(** 1. Bounded below: ∃ δ > 0, ∀ n, δ ≤ R(n) *)
(** 2. Cauchy: |R(m) - R(n)| ≤ C·r^min(m,n) *)
(** 3. Monotone decreasing: R(S n) ≤ R(n) *)

Theorem every_const_process_cauchy :
  (* Proved here only: every constant process is Cauchy *)
  (* The record itself is applied to the domains below: *)
  (* Markov: markov_success_example *)
  (* Quantum: quantum_success_example *)
  (* Schrödinger: schrodinger_success_example *)
  (* Essential: only the failure example essential_failure_example *)
  forall q, is_Cauchy (const_process q).
Proof. intros. apply const_is_Cauchy. Qed.

(** The PMG is a process-level criterion, independent of domain *)
Lemma pmg_implies_positive_terms : forall R,
  has_process_mass_gap R ->
  (* PMG only depends on the sequence R, not its physical origin *)
  forall n, 0 < R n.
Proof.
  intros R Hpmg n.
  destruct Hpmg as [delta r C Hdelta Hbound _ _ _ _].
  assert (H := Hbound n). lra.
Qed.

(* ================================================================== *)
(*  Part II: Success Examples  (~5 lemmas)                            *)
(* ================================================================== *)

(** Markov: constant eigenvalue → PMG *)
Theorem markov_success_example :
  has_process_mass_gap (markov_gap (fun _ => 1#2)).
Proof. apply constant_eigenvalue_pmg. lra. Qed.

(** Quantum: harmonic oscillator → PMG *)
Theorem quantum_success_example :
  has_process_mass_gap (quantum_gap ho_ground ho_excited).
Proof. exact ho_has_mass_gap. Qed.

(** Schrödinger: confined particle → PMG *)
Theorem schrodinger_success_example :
  has_process_mass_gap (confined_gap_geo (1#2)).
Proof. apply confined_has_pmg. lra. Qed.

(** PMG success implies positive gap for all n *)
Lemma pmg_positive_all : forall R,
  has_process_mass_gap R -> forall n, 0 < R n.
Proof.
  intros R Hpmg n.
  destruct Hpmg as [delta r C Hdelta Hbound _ _ _ _].
  assert (H := Hbound n). lra.
Qed.

(** PMG success implies convergence *)
Lemma pmg_implies_convergent : forall R,
  has_process_mass_gap R -> is_Cauchy R.
Proof.
  intros R Hpmg. apply pmg_implies_cauchy. exact Hpmg.
Qed.

(* ================================================================== *)
(*  Part III: Failure Examples  (~5 lemmas)                           *)
(* ================================================================== *)

(** Markov: cycle walk → gap → 0 → no PMG *)
Theorem markov_failure_example :
  has_process_mass_gap (fun n => cycle_gap_approx n) -> False.
Proof. exact cycle_no_pmg_infinite. Qed.

(** Schrödinger: free particle → no PMG *)
Theorem schrodinger_failure_example :
  has_process_mass_gap schrodinger_gap_process -> False.
Proof. exact free_particle_no_pmg. Qed.

(** Essential: the sequence 1/(n+2) → no PMG *)
Theorem essential_failure_example :
  has_process_mass_gap vanishing_gap_process -> False.
Proof. exact continuous_spectrum_no_pmg. Qed.

(** Failure theorem: if gap process goes to 0, no PMG *)
Theorem vanishing_gap_no_pmg : forall R,
  (forall delta, 0 < delta -> exists n, R n < delta) ->
  (forall n, 0 < R n) ->
  has_process_mass_gap R -> False.
Proof.
  intros R Hvanish Hpos Hpmg.
  destruct Hpmg as [delta r C Hdelta Hbound _ _ _ _].
  destruct (Hvanish delta Hdelta) as [n Hn].
  assert (H := Hbound n). lra.
Qed.

(** Summary: three sequences satisfy the record, three do not *)
(** Domains: Markov, quantum, Schrödinger, essential; no gauge example *)
(** Massive / massless / critical is a reading, not a statement *)
Theorem pmg_grand_unified :
  (* Three successes *)
  (has_process_mass_gap (markov_gap (fun _ => 1#2)) *
   has_process_mass_gap (quantum_gap ho_ground ho_excited) *
   has_process_mass_gap (confined_gap_geo (1#2))) *
  (* Three failures — proven by contradiction *)
  ((has_process_mass_gap (fun n => cycle_gap_approx n) -> False) /\
   (has_process_mass_gap schrodinger_gap_process -> False) /\
   (has_process_mass_gap vanishing_gap_process -> False)).
Proof.
  split; [split; [split |] |].
  - exact markov_success_example.
  - exact quantum_success_example.
  - exact schrodinger_success_example.
  - repeat split.
    + exact markov_failure_example.
    + exact schrodinger_failure_example.
    + exact essential_failure_example.
Qed.

(* ================================================================== *)
(*  Checks                                                              *)
(* ================================================================== *)

Check PMG_Domain. Check PMG_Failure.
Check every_const_process_cauchy. Check pmg_implies_positive_terms.
Check markov_success_example. Check quantum_success_example.
Check schrodinger_success_example. Check pmg_positive_all. Check pmg_implies_convergent.
Check markov_failure_example. Check schrodinger_failure_example.
Check essential_failure_example. Check vanishing_gap_no_pmg. Check pmg_grand_unified.
