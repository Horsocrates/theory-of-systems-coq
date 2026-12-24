(** * GRProcessComplete.v — Values of GR formulas on a lattice, side by side
    Elements: gr_process_complete, gr_comparison_summary
    Roles:    concrete values for M = 5, ell = 1 (a summary, not a derivation of GR)
    Rules:    deficit angle, typed-in kappa, Schwarzschild factor, precession, 1/(K+1)^2
    Status:   Stdlib (Gap C.3)
    STATUS: 11 Qed, 0 Admitted, 0 new axioms
    Author: Horsocrates | Date: March 2026
*)

From Stdlib Require Import QArith.
From Stdlib Require Import Lia.
From Stdlib Require Import Lqa.
From Stdlib Require Import ZArith.

From ToS Require Import stdlib.EinsteinTensorProcess.
From ToS Require Import stdlib.ContinuumConvergence.

Open Scope Q_scope.

(* ================================================================== *)
(*  REPLICATED DEFINITIONS (from process/ files)                       *)
(* ================================================================== *)

(** Replicated from ProcessKappaDerivation *)
Definition kappa_derived_cc : Q := 1 # 10.

(** Replicated from ProcessPrecession *)
Definition precession_per_orbit_cc (M ell : Q) (k : nat) : Q :=
  6 * (22 # 7) * M / shell_radius ell k.

(** Replicated from ProcessLightDeflection *)
Definition light_deflection_cc (M ell : Q) (k : nat) : Q :=
  4 * M / shell_radius ell k.

(** Replicated from ProcessGWSpeed *)
Definition gw_em_ratio_cc : Q := 1.

(** Replicated from ProcessBlackHole *)
Definition hawking_temperature_cc (M : Q) : Q := 7 # (176 * Qden M).
(* Simplified: T_H = 1/(8πM) ≈ 7/(176M) for integer M *)

(* ================================================================== *)
(*  CONCRETE GR RESULTS                                                *)
(* ================================================================== *)

(** κ = 1/10 (typed in here; see process/ProcessKappaDerivation.v) *)
Lemma kappa_value : kappa_derived_cc == 1 # 10.
Proof. unfold kappa_derived_cc. reflexivity. Qed.

(** Schwarzschild factor at horizon *)
Lemma schwarz_horizon : schwarzschild_factor 5 1 9 == 0.
Proof. unfold schwarzschild_factor, shell_radius. vm_compute. reflexivity. Qed.

(** Schwarzschild at K=14 *)
Lemma schwarz_14 : schwarzschild_factor 5 1 14 == 1 # 3.
Proof. unfold schwarzschild_factor, shell_radius. vm_compute. reflexivity. Qed.

(** Schwarzschild at K=19 *)
Lemma schwarz_19 : schwarzschild_factor 5 1 19 == 1 # 2.
Proof. unfold schwarzschild_factor, shell_radius. vm_compute. reflexivity. Qed.

(** Precession positive at large r *)
Lemma precession_positive : 0 < precession_per_orbit_cc 5 1 999.
Proof. unfold precession_per_orbit_cc, shell_radius. vm_compute. reflexivity. Qed.

(** Light deflection positive *)
Lemma deflection_positive : 0 < light_deflection_cc 5 1 999.
Proof. unfold light_deflection_cc, shell_radius. vm_compute. reflexivity. Qed.

(** The ratio of the speeds is defined as 1 *)
Lemma gw_speed_is_c : gw_em_ratio_cc == 1.
Proof. unfold gw_em_ratio_cc. reflexivity. Qed.

(** The innermost shell (K=0, inside the horizon) at lattice step ell = 1: the factor
    is −9, a finite rational.  The lattice has no point r = 0.  For a smaller step the
    value 1 - 10/ell at this shell is lower without bound, so nothing is proved here
    about the continuum singularity. *)
Lemma no_singularity : schwarzschild_factor 5 1 0 == -9.
Proof. unfold schwarzschild_factor, shell_radius. vm_compute. reflexivity. Qed.

(* ================================================================== *)
(*  CONVERGENCE (from ContinuumConvergence)                            *)
(* ================================================================== *)

Lemma w9_convergence : forall K, convergence_at_K 1 (S K) < convergence_at_K 1 K.
Proof. intro K. apply convergence_decreasing. lra. Qed.

(* ================================================================== *)
(*  GRAND SYNTHESIS                                                    *)
(* ================================================================== *)

(** The nine facts together *)
Theorem gr_process_complete :
  (* Six equilateral triangles at a vertex: zero deficit angle *)
  deficit_angle 6 == 0 /\
  (* κ, typed in *)
  kappa_derived_cc == 1 # 10 /\
  (* Schwarzschild exact *)
  schwarzschild_factor 5 1 14 == 1 # 3 /\
  schwarzschild_factor 5 1 19 == 1 # 2 /\
  (* Precession: 6πM/r *)
  0 < precession_per_orbit_cc 5 1 999 /\
  (* Deflection: 4M/r *)
  0 < light_deflection_cc 5 1 999 /\
  (* ratio of speeds, defined as 1 *)
  gw_em_ratio_cc == 1 /\
  (* The innermost-shell factor at ell = 1 is −9 *)
  schwarzschild_factor 5 1 0 == -9 /\
  (* 1/(K+1)^2 decreases *)
  (forall K, convergence_at_K 1 (S K) < convergence_at_K 1 K).
Proof.
  split; [|split; [|split; [|split; [|split; [|split; [|split; [|split]]]]]]].
  - exact deficit_flat.
  - exact kappa_value.
  - exact schwarz_14.
  - exact schwarz_19.
  - exact precession_positive.
  - exact deflection_positive.
  - exact gw_speed_is_c.
  - exact no_singularity.
  - exact w9_convergence.
Qed.

(** WHAT THE FILE CONTAINS AND WHAT IT DOES NOT:
    TOPIC                IN THIS FILE
    ═══════════════════════════════════════════════════
    Spacetime            a lattice of shells with step ell = 1
    Einstein equation    zero deficit angle for six triangles
    Singularity          one finite value at the innermost shell
    Quantization         not treated
    UV divergence        not treated
    Parameters           M, ell and κ are typed in
    Continuum limit      1/(K+1)² decreases; the limit is a role-limit, not proved
    Derivation of GR     not here
*)

Theorem gr_comparison_summary :
  (* Four of the nine facts *)
  deficit_angle 6 == 0 /\
  kappa_derived_cc == 1 # 10 /\
  schwarzschild_factor 5 1 14 == 1 # 3 /\
  schwarzschild_factor 5 1 0 == -9.
Proof.
  split; [|split; [|split]].
  - exact deficit_flat.
  - exact kappa_value.
  - exact schwarz_14.
  - exact no_singularity.
Qed.

Definition gr_process_complete_count := 15%nat.
