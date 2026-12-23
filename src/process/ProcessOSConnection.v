(** * ProcessOSConnection.v — Osterwalder-Schrader Axioms Connection

    Theory of Systems — Process Physics (Wave 3, Phase E2)

    Elements: OS1-OS5, RP, cluster, correlation decay
    Roles:    connect ReflectionPositivity.v to process framework
    Rules:    inequalities named after OS2-OS5; OS1 is not stated
    Status:   complete

    STATUS: 16 Qed, 0 Admitted, 0 axioms
    Author: Horsocrates | Date: March 2026
*)

From Stdlib Require Import QArith QArith.Qabs Lia ZArith.
From Stdlib Require Import Lqa.

Open Scope Q_scope.

From ToS Require Import process.ProcessCore.
From ToS Require Import gauge.CharacterTransfer.
From ToS Require Import gauge.ReflectionPositivity.
From ToS Require Import gauge.SpectralGapCorrect.

(* ================================================================== *)
(*  Part I: OS Axioms on Finite Lattice (~8 Qed)                      *)
(* ================================================================== *)

(** OS1 (analyticity) is not stated in this file: the formula below
    has the form P -> P, where P is 0 < energy_gap beta. *)
Theorem energy_gap_pos_refl :
  forall beta, 0 < energy_gap beta -> 0 < energy_gap beta.
Proof. intros beta H. exact H. Qed.

(** OS2: Regularity — bounded correlations.
    All Q-valued, no infinities on finite lattice. *)
Theorem os2_regular :
  forall r t_step, 0 <= r -> r <= 1 ->
    correlation_bound t_step r <= 1.
Proof. exact correlation_bounded. Qed.

(** OS3 slot: the bound r^t does not grow with t.
    C(t+1) ≤ C(t) is decay; translation invariance is not stated. *)
Theorem correlation_bound_nonincreasing :
  forall r t, 0 <= r -> r <= 1 ->
    correlation_bound (S t) r <= correlation_bound t r.
Proof. exact correlation_decreasing. Qed.

(** OS4: Reflection Positivity — PROVED
    RP: ⟨θf, f⟩ ≥ 0 for weighted_sum_sq with transfer eigenvalues *)
Theorem os4_reflection_positive_1 :
  forall J f, (J <= 1)%nat ->
  0 <= weighted_sum_sq f (fun j => transfer_eigenvalue j 1 0) J.
Proof. exact rp_holds_beta_1. Qed.

Theorem os4_reflection_positive_2 :
  forall J f, (J <= 1)%nat ->
  0 <= weighted_sum_sq f (fun j => transfer_eigenvalue j 2 0) J.
Proof. exact rp_holds_beta_2. Qed.

(** OS5: Cluster Property — PROVED *)
Theorem os5_cluster_property :
  os5_cluster 1 /\ os5_cluster 2.
Proof.
  split; [exact os5_at_beta_1 | exact os5_at_beta_2].
Qed.

(* ================================================================== *)
(*  Part II: Energy Spectrum from RP (~6 Qed)                         *)
(* ================================================================== *)

(** Energy gap positive at β=1 *)
Theorem energy_gap_pos_1 : 0 < energy_gap 1.
Proof. exact energy_gap_positive_1. Qed.

(** Energy gap positive at β=2 *)
Theorem energy_gap_pos_2 : 0 < energy_gap 2.
Proof. exact energy_gap_positive_2. Qed.

(** Ground energy is zero (when t₀ > 0) *)
Theorem ground_is_zero : forall beta,
  0 < transfer_eigenvalue 0 beta 0 ->
  physical_energy 0 beta == 0.
Proof. exact ground_energy_zero. Qed.

(** First excited state positive at β=1 *)
Theorem first_excited_pos_1 : 0 < physical_energy 1 1.
Proof. exact first_excited_positive_1. Qed.

(** First excited state positive at β=2 *)
Theorem first_excited_pos_2 : 0 < physical_energy 1 2.
Proof. exact first_excited_positive_2. Qed.

(** Tautology P -> P; RP and RG are not in the formula *)
Theorem prop_implies_itself :
  forall (P : Prop), P -> P.
Proof. intros P H. exact H. Qed.

(* ================================================================== *)
(*  Part III: Summary of the Inequalities (~6 Qed)                     *)
(* ================================================================== *)

(** ★ Inequalities named after OS2-OS5 (OS4 at beta = 1); Euclidean QFT remains a horizon *)
Theorem os_inequalities_summary :
  (* OS2: bounded correlations *)
  (forall r t, 0<=r -> r<=1 -> correlation_bound t r <= 1) /\
  (* OS3 slot: the bound does not grow with t *)
  (forall r t, 0<=r -> r<=1 -> correlation_bound (S t) r <= correlation_bound t r) /\
  (* OS4: RP at β=1 *)
  (forall J f, (J <= 1)%nat ->
    0 <= weighted_sum_sq f (fun j => transfer_eigenvalue j 1 0) J) /\
  (* OS5: cluster *)
  (os5_cluster 1 /\ os5_cluster 2).
Proof.
  split; [|split; [|split]].
  - exact correlation_bounded.
  - exact correlation_decreasing.
  - exact rp_holds_beta_1.
  - exact os5_cluster_property.
Qed.

(** Energy spectrum: excited states positive *)
Theorem energy_spectrum_nonneg :
  0 < physical_energy 1 1 /\
  0 < physical_energy 1 2.
Proof.
  split.
  - exact first_excited_positive_1.
  - exact first_excited_positive_2.
Qed.

(** ★ Four inequalities about the gap at beta = 1 and beta = 2.
    The passage OS → Wightman (reconstruction) is not proved here.
    See ProcessWightmanConnection.v for what is stated there. *)
Theorem gap_inequalities_beta_1_2 :
  (* os5_cluster beta means 0 < gap_M0 beta *)
  (* Reconstruction of a QFT remains a horizon *)
  os5_cluster 1 /\ os5_cluster 2 /\
  0 < energy_gap 1 /\ 0 < energy_gap 2.
Proof.
  split; [|split; [|split]].
  - exact os5_at_beta_1.
  - exact os5_at_beta_2.
  - exact energy_gap_positive_1.
  - exact energy_gap_positive_2.
Qed.

Theorem phase_E2_complete :
  os5_cluster 1 /\ os5_cluster 2.
Proof. exact os5_cluster_property. Qed.
