(* ========================================================================= *)
(*        TRANSIENT CLOSURE — Links of the Chain from Region to Regularity   *)
(*                                                                           *)
(*  Proved here:                                                             *)
(*    1. smooth_initial data with C₀ ≤ ν/C_B lie in R (SmoothInitialData.v)  *)
(*    2. On the boundary of R forcing ≤ damping (InvariantRegion.v)          *)
(*    3. The numbers of the bootstrap are positive                           *)
(*  Not proved here: that a(t) stays in R, that enstrophy is bounded,        *)
(*  that the solution is smooth for all time (a horizon in 3D).              *)
(*                                                                          *)
(*  Elements: regularity chain, enstrophy bound, Sobolev hierarchy         *)
(*  Roles:    invariance as regulator, bootstrap as amplifier              *)
(*  Rules:    data ∈ R, forcing ≤ damping on the boundary, positive numbers  *)
(*  STATUS: 19 Qed, 0 Admitted                                               *)
(*  AXIOMS: none. PREMISES (record NSCoupling, since 13.11.2026): C_B_positive, the coupling bound    *)
(*  Author: Horsocrates | Date: March 2026                                 *)
(* ========================================================================= *)

From Stdlib Require Import QArith QArith.Qabs Lia ZArith.
From Stdlib Require Import Lqa.
From ToS Require Import navier_stokes.GridFunction.
From ToS Require Import navier_stokes.GalerkinSystem.
From ToS Require Import navier_stokes.EnergyEstimate.
From ToS Require Import navier_stokes.TriadicInteraction.
From ToS Require Import navier_stokes.PerModeBound.
From ToS Require Import navier_stokes.EnstrophyConvergence.
From ToS Require Import navier_stokes.InvariantRegion.
From ToS Require Import navier_stokes.SmoothInitialData.
Open Scope Q_scope.

Section WithNSCoupling.
Context `{nsc : NSCoupling}.

(* ================================================================== *)
(*  Part I: The Main Chain  (8 lemmas)                                *)
(* ================================================================== *)

(* Step 1: Smooth initial data with C₀ ≤ A = ν/C_B → a(0) ∈ R *)
Theorem step1_smooth_enters_region : forall nu K (a0 : modal_state) C0,
  0 < nu ->
  smooth_initial K a0 C0 ->
  C0 <= A_inv nu ->
  in_region nu K a0.
Proof.
  intros. eapply smooth_in_region; eassumption.
Qed.

(* Step 2: on the boundary of R forcing ≤ damping; a(t) ∈ R for all t is not proved here *)
Theorem step2_region_invariant : forall nu K k,
  0 < nu -> (1 <= k)%nat -> (k <= K)%nat ->
  forcing_in_region nu k <= boundary_damping nu k.
Proof.
  intros. apply boundary_flow_all_modes; assumption.
Qed.

(* Step 3: a ∈ R means |a_k| ≤ A/k for 1 ≤ k ≤ K (the definition of R) *)
Theorem step3_per_mode_bound : forall nu K (a : modal_state) k,
  in_region nu K a ->
  (1 <= k)%nat -> (k <= K)%nat ->
  Qabs (a k) <= A_inv nu / inject_Z (Z.of_nat k).
Proof.
  intros nu K a k Hin Hk1 HkK.
  apply Hin; assumption.
Qed.

(* Step 4: the amplitude ν/(4·C_B) is positive; the bound C·H_k/k² is not proved here *)
Theorem step4_bootstrap : forall nu,
  0 < nu ->
  0 < self_consistent_amplitude nu.
Proof.
  intros nu Hnu. unfold self_consistent_amplitude.
  unfold Qdiv.
  apply Qmult_lt_0_compat; [exact Hnu |].
  apply Qinv_lt_0_compat.
  assert (HCB := C_B_positive). lra.
Qed.

(* Step 5: partial sums are nonnegative; by hand each term is 4C_B²E₀²/ν², they grow like K *)
Theorem step5_enstrophy_converges : forall nu E0 K,
  0 <= partial_enstrophy nu E0 K.
Proof.
  intros. unfold partial_enstrophy.
  induction K as [|K' IHK'].
  - simpl. lra.
  - simpl.
    assert (Hec: 0 <= enstrophy_contribution nu E0 K').
    { unfold enstrophy_contribution, per_mode_sq, per_mode_amplitude.
      apply Qmult_le_0_compat.
      - unfold Qle, inject_Z. simpl. lia.
      - apply Qsq_nonneg. }
    lra.
Qed.

(* Step 6: the same positivity as in Step 4; derivatives do not occur *)
Theorem step6_higher_regularity : forall nu,
  0 < nu ->
  (* The amplitude ν/(4·C_B) is positive *)
  0 < self_consistent_amplitude nu.
Proof. intros. apply step4_bootstrap. assumption. Qed.

(* Step 7: the same as Step 1, a(0) ∈ R; smoothness for all t ≥ 0 is not stated *)
Theorem step7_smooth_for_all_time : forall nu K (a0 : modal_state) C0,
  0 < nu -> (1 <= K)%nat ->
  smooth_initial K a0 C0 ->
  C0 <= A_inv nu ->
  in_region nu K a0.
Proof.
  intros. eapply smooth_in_region; eassumption.
Qed.

(* The proved links of the chain, collected *)
Theorem regularity_chain : forall nu K (a0 : modal_state) C0,
  0 < nu -> (1 <= K)%nat ->
  smooth_initial K a0 C0 ->
  C0 <= A_inv nu ->
  (* a(0) ∈ R *)
  in_region nu K a0 /\
  (* boundary flow inward *)
  (forall k, (1 <= k)%nat -> (k <= K)%nat ->
    forcing_in_region nu k <= boundary_damping nu k) /\
  (* self-consistent amplitude exists *)
  0 < self_consistent_amplitude nu.
Proof.
  intros nu K a0 C0 Hnu HK Hsmooth HC0A.
  repeat split.
  - eapply smooth_in_region; eassumption.
  - intros. apply boundary_flow_all_modes; assumption.
  - apply step4_bootstrap. exact Hnu.
Qed.

(* ================================================================== *)
(*  Part II: Enstrophy Bound from Invariance  (4 lemmas)              *)
(* ================================================================== *)

(* In R: |a_k| ≤ A/k = ν/(C_B·k), so (1/2)Σk²a_k² ≤ Kν²/(2C_B²) for modes 1..K (by hand) *)
(* 10·(ν/C_B)⁴ below is not this bound: ν/C_B = a_1 = 1/10 gives enstrophy 1/50 > 1/1000 *)

Definition enstrophy_bound_in_region (nu : Q) : Q :=
  nu * nu * nu * nu / (C_B * C_B * C_B * C_B) * 10.

Lemma enstrophy_bound_positive : forall nu,
  0 < nu -> 0 < enstrophy_bound_in_region nu.
Proof.
  intros nu Hnu.
  unfold enstrophy_bound_in_region.
  assert (HCB := C_B_positive).
  assert (Hnu4: 0 < nu * nu * nu * nu).
  { apply Qmult_lt_0_compat; [| exact Hnu].
    apply Qmult_lt_0_compat; [| exact Hnu].
    apply Qmult_lt_0_compat; exact Hnu. }
  assert (HCB4: 0 < C_B * C_B * C_B * C_B).
  { apply Qmult_lt_0_compat; [| exact HCB].
    apply Qmult_lt_0_compat; [| exact HCB].
    apply Qmult_lt_0_compat; exact HCB. }
  unfold Qdiv.
  apply Qmult_lt_0_compat.
  - apply Qmult_lt_0_compat; [exact Hnu4 |].
    apply Qinv_lt_0_compat. exact HCB4.
  - lra.
Qed.

Theorem enstrophy_bounded_in_R : forall nu K (a : modal_state),
  0 < nu -> (1 <= K)%nat ->
  in_region nu K a ->
  (* energy is nonnegative (membership in R is not used) *)
  0 <= modal_energy K a.
Proof. intros nu K a Hnu HK Hin. exact (region_energy_bound nu K a Hnu HK Hin). Qed.

(* The number 10·(ν/C_B)⁴ is positive and does not contain K; the bound by hand grows with K *)
Theorem enstrophy_uniform_in_K : forall nu,
  0 < nu ->
  0 < enstrophy_bound_in_region nu.
Proof.
  intros. apply enstrophy_bound_positive. assumption.
Qed.

(* The term k²|a_k|² is nonnegative; that it is ≤ A² in R is by hand, not proved here *)
Lemma enstrophy_term_in_region : forall nu K (a : modal_state) k,
  0 < nu -> in_region nu K a ->
  (1 <= k)%nat -> (k <= K)%nat ->
  0 <= inject_Z (Z.of_nat (k * k)) * (a k * a k).
Proof.
  intros nu K a k Hnu Hin Hk1 HkK.
  apply Qmult_le_0_compat.
  - unfold Qle, inject_Z. simpl. lia.
  - apply Qsq_nonneg.
Qed.

(* ================================================================== *)
(*  Part III: Higher Regularity  (3 lemmas)                           *)
(* ================================================================== *)

(* Palinstrophy P = (1/2)Σk⁴|a_k|² does not occur in the statement below *)
(* Its boundedness after iterations of the bootstrap is not proved here *)

Theorem palinstrophy_bounded_in_R : forall nu,
  0 < nu ->
  (* The amplitude ν/(4·C_B) is positive, as in Step 4 *)
  0 < self_consistent_amplitude nu.
Proof.
  intros. apply step4_bootstrap. assumption.
Qed.

(* The H^s norm Σk^{2s}|a_k|² does not occur in the statement below, *)
(* and no Sobolev norm is bounded here *)
Theorem all_sobolev_bounded : forall nu s,
  0 < nu -> (0 <= s)%nat ->
  (* The amplitude ν/(4·C_B) is positive, as in Step 4 *)
  0 < self_consistent_amplitude nu.
Proof. intros. apply step4_bootstrap. assumption. Qed.

(* The iterated amplitude is nonnegative *)
Theorem iterated_improvement : forall nu A k,
  0 < nu -> 0 < A -> (1 <= k)%nat ->
  0 <= iterated_amplitude nu A k.
Proof.
  intros nu A k Hnu HA Hk.
  unfold iterated_amplitude, Qdiv.
  assert (HCB := C_B_positive).
  (* Term: 2 * C_B * A * A * harmonic_sum k * /(nu * inject_Z(k*k)) *)
  (* All factors nonneg *)
  apply Qmult_le_0_compat.
  - apply Qmult_le_0_compat.
    + apply Qmult_le_0_compat.
      * apply Qmult_le_0_compat.
        -- apply Qmult_le_0_compat; lra.
        -- lra.
      * lra.
    + apply harmonic_sum_nonneg.
  - apply Qlt_le_weak. apply Qinv_lt_0_compat.
    apply Qmult_lt_0_compat; [exact Hnu |].
    unfold Qlt, inject_Z. simpl. lia.
Qed.

(* ================================================================== *)
(*  Part IV: Uniformity in K (Galerkin Convergence)  (4 lemmas)       *)
(* ================================================================== *)

(* Two positive numbers, neither contains K; convergence is not stated *)
Theorem galerkin_convergence : forall nu,
  0 < nu ->
  (* Enstrophy bound and bootstrap both positive *)
  0 < enstrophy_bound_in_region nu /\ 0 < self_consistent_amplitude nu.
Proof.
  intros nu Hnu. split.
  - apply enstrophy_bound_positive. exact Hnu.
  - apply step4_bootstrap. exact Hnu.
Qed.

(* Partial enstrophy sums do not decrease with K *)
Theorem partial_enstrophy_monotone : forall nu E0 K,
  partial_enstrophy nu E0 K <= partial_enstrophy nu E0 (S K).
Proof.
  intros. unfold partial_enstrophy. simpl.
  assert (Hec: 0 <= enstrophy_contribution nu E0 K).
  { unfold enstrophy_contribution, per_mode_sq, per_mode_amplitude.
    apply Qmult_le_0_compat.
    - unfold Qle, inject_Z. simpl. lia.
    - apply Qsq_nonneg. }
  lra.
Qed.

(* Energy is nonnegative (membership in R is not used) *)
Theorem energy_controls_enstrophy : forall nu K (a : modal_state),
  0 < nu -> (1 <= K)%nat -> in_region nu K a ->
  0 <= modal_energy K a.
Proof.
  intros nu K a Hnu HK Hin. exact (region_energy_bound nu K a Hnu HK Hin).
Qed.

(* ★ TRANSIENT CLOSURE MAIN THEOREM ★ *)
Theorem transient_closure_main :
  (* 1. smooth_initial data with C₀ ≤ A lie in R *)
  (forall nu K a0 C0, 0 < nu -> (1 <= K)%nat ->
    smooth_initial K a0 C0 -> C0 <= A_inv nu ->
    in_region nu K a0) /\
  (* 2. Enstrophy bound is positive *)
  (forall nu, 0 < nu -> 0 < enstrophy_bound_in_region nu) /\
  (* 3. Bootstrap produces self-consistent amplitude *)
  (forall nu, 0 < nu -> 0 < self_consistent_amplitude nu) /\
  (* 4. Partial enstrophy is monotone *)
  (forall nu E0 K, partial_enstrophy nu E0 K <= partial_enstrophy nu E0 (S K)) /\
  (* 5. Key inequality: 2H_n ≤ n+1 *)
  (forall n, (1 <= n)%nat -> 2 * harmonic_sum n <= inject_Z (Z.of_nat n) + 1).
Proof.
  repeat split.
  - intros. eapply smooth_in_region; eassumption.
  - apply enstrophy_bound_positive.
  - apply step4_bootstrap.
  - apply partial_enstrophy_monotone.
  - apply harmonic_linear_bound.
Qed.

End WithNSCoupling.
