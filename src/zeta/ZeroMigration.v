(** * ZeroMigration.v — How Zeros of ζ_K Move as K Increases
    Elements: numbers 1/(K+1), partial sums of 1/n and 1/n², pairs σ and 1-σ
    Roles:    1/(K+1) stands for a step size; zeros of ζ_K are not formalized
    Rules:    (σ + (1-σ))/2 = 1/2; partial sums of 1/n² are at most 2
    Status:   complete
    STATUS: 28 Qed, 0 Admitted, 0 axioms
    Author: Horsocrates | Date: March 2026
*)

(* ========================================================================= *)
(*        ZERO MIGRATION — How Zeros Move as K Increases                      *)
(*                                                                            *)
(*  Motivation: a zero ρ^{(K)} of ζ_K moves as K increases.               *)
(*  The zeros themselves are not formalized in this file.                     *)
(*                                                                            *)
(*  Proved:                                                                   *)
(*    1. The numbers 1/(K+1) are positive and do not increase              *)
(*    2. (σ + (1-σ))/2 = 1/2 for every rational σ                           *)
(*    3. The partial sums of 1/n² are at most 2                             *)
(*    4. The deviations of σ and 1-σ from 1/2 add up to 0                   *)
(*                                                                            *)
(*  STATUS: 28 Qed, 0 Admitted                                               *)
(*  AXIOMS: none                                                              *)
(* ========================================================================= *)

From Stdlib Require Import QArith.QArith.
From Stdlib Require Import QArith.Qabs.
From Stdlib Require Import micromega.Lqa.
From Stdlib Require Import micromega.Lia.

From ToS Require Import CauchyReal.
From ToS Require Import SeriesConvergence.
From ToS Require Import zeta.ZetaProcess.
From ToS Require Import zeta.ComplexZeta.
From ToS Require Import zeta.PartialSumZeros.
From ToS Require Import zeta.ZeroCountingProcess.
From ToS Require Import zeta.LogZeta.

Open Scope Q_scope.

(* ================================================================== *)
(*  Part I: Zero Perturbation Theory  (~12 lemmas)                    *)
(* ================================================================== *)

(** ζ_{K+1}(s) = ζ_K(s) + (K+1)^{-s}
    If ρ is a zero of ζ_K: ζ_{K+1}(ρ) = (K+1)^{-ρ} ≠ 0 (usually)
    The zero MOVES: ρ' ≈ ρ − (K+1)^{-ρ}/ζ'_K(ρ)
    Perturbation magnitude ≈ (K+1)^{-Re(ρ)} / |ζ'_K(ρ)| *)

(** The number 1/((K+1)·(1 + log_approx K)); the argument beta is not used *)
Definition perturbation_size (K : nat) (beta : Q) : Q :=
  1 / (inject_Z (Z.of_nat (K + 1)) * (1 + log_approx K)).

(** Alternative: perturbation bound using zeta term directly *)
Definition perturbation_bound (K : nat) : Q :=
  zeta_term 1 K.

(** Perturbation bound is positive *)
Lemma perturbation_bound_pos : forall K,
  0 < perturbation_bound K.
Proof.
  intros K. unfold perturbation_bound. apply zeta_term_pos.
Qed.

(** Perturbation bound is nonneg *)
Lemma perturbation_bound_nonneg : forall K,
  0 <= perturbation_bound K.
Proof.
  intros K. apply Qlt_le_weak. exact (perturbation_bound_pos K).
Qed.

(** Perturbation bound = 1/(K+1) *)
Lemma perturbation_bound_eq : forall K,
  perturbation_bound K == zeta_term 1 K.
Proof.
  intros K. unfold perturbation_bound. reflexivity.
Qed.

(** Perturbation decreases with K *)
Lemma perturbation_decreasing : forall K,
  perturbation_bound (S K) <= perturbation_bound K.
Proof.
  intros K. unfold perturbation_bound, zeta_term, nat_power. simpl.
  unfold Qdiv.
  assert (HSK : 0 < inject_Z (Z.of_nat (S K))) by (unfold Qlt; simpl; lia).
  assert (HSSK : 0 < inject_Z (Z.of_nat (S (S K)))) by (unfold Qlt; simpl; lia).
  assert (Hle : inject_Z (Z.of_nat (S K)) <= inject_Z (Z.of_nat (S (S K))))
    by (unfold Qle; simpl; lia).
  setoid_replace (1 * / (inject_Z (Z.of_nat (S (S K))) * 1))
    with (/ (inject_Z (Z.of_nat (S (S K))))) by (field; lra).
  setoid_replace (1 * / (inject_Z (Z.of_nat (S K)) * 1))
    with (/ (inject_Z (Z.of_nat (S K)))) by (field; lra).
  apply Qinv_le_compat; lra.
Qed.

(** Cumulative perturbation up to level K *)
Definition cumulative_perturbation (K : nat) : Q :=
  zeta_partial 1 K.

(** Cumulative perturbation grows (harmonic series) *)
Lemma cumulative_grows : forall K,
  cumulative_perturbation K <= cumulative_perturbation (S K).
Proof.
  intros K. unfold cumulative_perturbation. apply zeta_partial_increasing.
Qed.

(** Cumulative perturbation is positive *)
Lemma cumulative_positive : forall K,
  0 < cumulative_perturbation K.
Proof.
  intros K. unfold cumulative_perturbation. apply zeta_partial_positive.
Qed.

(** Cumulative perturbation diverges (harmonic series) *)
Lemma cumulative_unbounded : forall M : Q,
  0 < M -> exists K, M < cumulative_perturbation K.
Proof.
  intros M HM. unfold cumulative_perturbation.
  exact (pole_unbounded M HM).
Qed.

(** But each STEP gets smaller *)
Lemma step_size_decreases : forall K,
  zeta_term 1 (S K) <= zeta_term 1 K.
Proof.
  intros K. exact (perturbation_decreasing K).
Qed.

(** Migration displacement at step K *)
Definition inv_succ_term_alias (K : nat) : Q :=
  perturbation_bound K.

(** Migration step is nonneg *)
Lemma migration_step_nonneg : forall K,
  0 <= inv_succ_term_alias K.
Proof.
  intros K. exact (perturbation_bound_nonneg K).
Qed.

(* ================================================================== *)
(*  Part II: Direction of Migration  (~10 lemmas)                     *)
(* ================================================================== *)

(** Heuristic picture, not formalized: the direction of a step depends on the
    phase of (K+1)^{-ρ}/ζ'_K(ρ), so a zero need not move monotonically.
    Nothing is proved here about the average motion of zeros;
    the lemmas below are arithmetic of a number σ and its reflection 1-σ. *)

(** The pairing σ ↦ 1-σ comes from the functional equation of the full ζ.
    A partial sum ζ_K does not satisfy that equation: a zero of ζ_K
    with Re(ρ) = σ need not have a partner at 1-σ. *)

(** Reflected zero: σ ↦ 1 - σ *)
Lemma reflect_involution : forall sigma,
  reflect_sigma (reflect_sigma sigma) == sigma.
Proof.
  intros sigma. unfold reflect_sigma. lra.
Qed.

(** Reflected zero has complementary distance to 1/2 *)
Lemma reflect_distance_symmetric : forall sigma,
  sigma - critical_line == -(reflect_sigma sigma - critical_line).
Proof.
  intros sigma. unfold reflect_sigma, critical_line. lra.
Qed.

(** The average of σ and 1-σ is exactly 1/2 *)
Lemma average_is_half : forall sigma,
  (sigma + reflect_sigma sigma) / 2 == critical_line.
Proof.
  intros sigma. unfold reflect_sigma, critical_line.
  field.
Qed.

(** Migration center: deviation from 1/2 *)
Definition deviation (sigma : Q) : Q := sigma - critical_line.

(** Deviation is anti-symmetric under reflection *)
Lemma deviation_antisymmetric : forall sigma,
  deviation (reflect_sigma sigma) == - deviation sigma.
Proof.
  intros sigma. unfold deviation, reflect_sigma, critical_line. lra.
Qed.

(** Sum of deviations of paired zeros is 0 *)
Lemma paired_deviation_zero : forall sigma,
  deviation sigma + deviation (reflect_sigma sigma) == 0.
Proof.
  intros sigma. unfold deviation, reflect_sigma, critical_line. lra.
Qed.

(** Deviation squared is the same for paired zeros *)
Lemma deviation_sq_symmetric : forall sigma,
  deviation sigma * deviation sigma ==
  deviation (reflect_sigma sigma) * deviation (reflect_sigma sigma).
Proof.
  intros sigma. unfold deviation, reflect_sigma, critical_line. ring.
Qed.

(** Deviation at critical line is 0 *)
Lemma deviation_at_half : deviation critical_line == 0.
Proof. unfold deviation, critical_line. lra. Qed.

(* ================================================================== *)
(*  Part III: Migration Variance  (~10 lemmas)                        *)
(* ================================================================== *)

(** The variance of migration is related to Σ (step_size)².
    Step size ≈ 1/(K+1), so variance ≈ Σ 1/(K+1)² which converges. *)

(** Variance contribution at step K *)
Definition variance_term (K : nat) : Q :=
  perturbation_bound K * perturbation_bound K.

(** Variance term is nonneg *)
Lemma variance_term_nonneg : forall K,
  0 <= variance_term K.
Proof.
  intros K. unfold variance_term.
  apply Qmult_le_0_compat; apply perturbation_bound_nonneg.
Qed.

(** Variance term = (zeta_term 1 K)² *)
Lemma variance_term_eq : forall K,
  variance_term K == zeta_term 1 K * zeta_term 1 K.
Proof.
  intros K. unfold variance_term, perturbation_bound. reflexivity.
Qed.

(** Variance term ≤ perturbation bound (since bound < 1 for K ≥ 1) *)
Lemma variance_le_perturbation : forall K,
  (1 <= K)%nat ->
  variance_term K <= perturbation_bound K.
Proof.
  intros K HK. unfold variance_term.
  assert (Hp := perturbation_bound_pos K).
  assert (Hle : perturbation_bound K <= 1).
  { unfold perturbation_bound, zeta_term. apply zeta_term_le_1. }
  assert (Hmul : perturbation_bound K * perturbation_bound K <=
                 1 * perturbation_bound K).
  { apply Qmult_le_compat_r; lra. }
  lra.
Qed.

(** Cumulative variance up to K *)
Definition cumulative_variance (K : nat) : Q :=
  zeta_partial 2 K.

(** Cumulative variance is bounded (ζ(2) converges) *)
Lemma cumulative_variance_bounded : forall K,
  cumulative_variance K <= 2.
Proof.
  intros K. unfold cumulative_variance.
  apply Qlt_le_weak. apply Qlt_le_trans with (y := 2).
  - exact (zeta_partial_2_strict K).
  - lra.
Qed.

(** Cumulative variance is nonneg *)
Lemma cumulative_variance_nonneg : forall K,
  0 <= cumulative_variance K.
Proof.
  intros K. unfold cumulative_variance.
  apply Qlt_le_weak. apply zeta_partial_positive.
Qed.

(** Cumulative variance increases *)
Lemma cumulative_variance_increasing : forall K,
  cumulative_variance K <= cumulative_variance (S K).
Proof.
  intros K. unfold cumulative_variance. apply zeta_partial_increasing.
Qed.

(** Variance step is nonneg *)
Lemma variance_step_nonneg : forall K,
  0 <= cumulative_variance (S K) - cumulative_variance K.
Proof.
  intros K. unfold cumulative_variance.
  assert (H := zeta_partial_increasing 2 K). lra.
Qed.

(** Variance step ≤ 2 (crude bound from total variance) *)
Lemma variance_step_bounded : forall K,
  cumulative_variance (S K) - cumulative_variance K <= 2.
Proof.
  intros K.
  assert (Hb : cumulative_variance (S K) <= 2) by apply cumulative_variance_bounded.
  assert (Hn : 0 <= cumulative_variance K) by apply cumulative_variance_nonneg.
  lra.
Qed.

(* ================================================================== *)
(*  Part IV: Conditional Convergence  (~8 lemmas)                     *)
(* ================================================================== *)

(** Convergence Re(ρ^{(K)}) → 1/2 for unbiased perturbations is a heuristic
    (law of large numbers); it is neither stated nor proved here. *)

(** The deviations of σ and 1-σ from 1/2 add up to 0 *)
Definition paired_deviations_cancel : Prop :=
  (* no mean value is taken, and K does not occur in the equation *)
  forall (K : nat) (sigma : Q), 0 < sigma -> sigma < 1 ->
    (* deviation of σ plus deviation of 1-σ *)
    deviation sigma + deviation (reflect_sigma sigma) == 0.

(** Holds by arithmetic: (σ - 1/2) + ((1-σ) - 1/2) = 0 *)
Theorem paired_deviations_cancel_holds : paired_deviations_cancel.
Proof.
  intros K sigma Hs0 Hs1. apply paired_deviation_zero.
Qed.

(** Under unbiased migration: centered at 1/2 *)
Theorem unbiased_centered : paired_deviations_cancel ->
  forall sigma, 0 < sigma -> sigma < 1 ->
    (sigma + reflect_sigma sigma) / 2 == critical_line.
Proof.
  intros _ sigma _ _. apply average_is_half.
Qed.

(** The honest gap: is migration truly unbiased for INDIVIDUAL zeros? *)
(** The pairing argument shows average = 1/2 for PAIRS.
    Individual zeros oscillate. The question is convergence of oscillations. *)

(** What we proved: *)
Theorem reflection_and_series_facts :
  (* M1: the numbers 1/(K+1) do not increase *)
  (forall K, perturbation_bound (S K) <= perturbation_bound K) /\
  (* M2: the average of σ and 1-σ is 1/2 *)
  (forall sigma, (sigma + reflect_sigma sigma) / 2 == critical_line) /\
  (* M3: partial sums of 1/n² are at most 2 *)
  (forall K, cumulative_variance K <= 2) /\
  (* M4: the deviations of σ and 1-σ add up to 0 *)
  paired_deviations_cancel.
Proof.
  split; [|split; [|split]].
  - exact perturbation_decreasing.
  - exact average_is_half.
  - exact cumulative_variance_bounded.
  - exact paired_deviations_cancel_holds.
Qed.

(** What we did NOT prove: *)
(** M5: individual zero convergence to 1/2 (equivalent to RH) *)
(** The wall: proving each individual zero converges requires
    either detailed spectral analysis or RH itself *)

(** Migration summary *)
Theorem zero_migration_summary :
  (* Perturbation theory *)
  (forall K, 0 < perturbation_bound K) /\
  (forall K, perturbation_bound (S K) <= perturbation_bound K) /\
  (* Direction *)
  (forall sigma, reflect_sigma (reflect_sigma sigma) == sigma) /\
  (forall sigma, deviation sigma + deviation (reflect_sigma sigma) == 0) /\
  (* Variance *)
  (forall K, 0 <= cumulative_variance K) /\
  (forall K, cumulative_variance K <= 2) /\
  (* Conditional: unbiased → centered *)
  paired_deviations_cancel /\
  (* Computability *)
  (forall K, exists (num : Z) (den : BinNums.positive), perturbation_bound K = num # den).
Proof.
  split; [|split; [|split; [|split; [|split; [|split; [|split]]]]]].
  - exact perturbation_bound_pos.
  - exact perturbation_decreasing.
  - exact reflect_involution.
  - exact paired_deviation_zero.
  - exact cumulative_variance_nonneg.
  - exact cumulative_variance_bounded.
  - exact paired_deviations_cancel_holds.
  - intros K. destruct (perturbation_bound K) as [num den]. exists num, den. reflexivity.
Qed.

(* ================================================================== *)
(*  CHECKS                                                             *)
(* ================================================================== *)

Check perturbation_size.
Check perturbation_bound.
Check perturbation_bound_pos.
Check perturbation_bound_nonneg.
Check perturbation_bound_eq.
Check perturbation_decreasing.
Check cumulative_perturbation.
Check cumulative_grows.
Check cumulative_positive.
Check cumulative_unbounded.
Check step_size_decreases.
Check inv_succ_term_alias.
Check migration_step_nonneg.
Check reflect_involution.
Check reflect_distance_symmetric.
Check average_is_half.
Check deviation.
Check deviation_antisymmetric.
Check paired_deviation_zero.
Check deviation_sq_symmetric.
Check deviation_at_half.
Check variance_term.
Check variance_term_nonneg.
Check variance_term_eq.
Check variance_le_perturbation.
Check cumulative_variance.
Check cumulative_variance_bounded.
Check cumulative_variance_nonneg.
Check cumulative_variance_increasing.
Check variance_step_nonneg.
Check variance_step_bounded.
Check paired_deviations_cancel.
Check paired_deviations_cancel_holds.
Check unbiased_centered.
Check reflection_and_series_facts.
Check zero_migration_summary.

Print Assumptions zero_migration_summary.
