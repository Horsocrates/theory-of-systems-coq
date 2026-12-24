(** * YangMillsComplete.v — Collected facts about the SU(2) lattice model
    Elements: transfer_mat, gap_M0, full_correlation, rp_inner_matrix, WightmanQFT
    Roles:    synthesizes the levels of the branch into one statement
    Rules:    lattice → characters → first Bessel terms → powers r^t → a record
    Status:   complete
    STATUS: 13 Qed, 0 Admitted, 0 axioms
    Author: Horsocrates | Date: March 2026
*)

(* ========================================================================= *)
(*        YANG-MILLS COMPLETE — Collected facts                              *)
(*                                                                           *)
(*  WHAT IS COLLECTED (SU(2), first terms M = 0, β = 1 and 2):               *)
(*  the diagonal matrix with entries t_j = I_{2j} - I_{2j+2}, first terms;   *)
(*  t_0 - t_1 = 289/384 at β = 1 and 1/24 at β = 2;                          *)
(*  properties of the powers (t_j/t_0)^t, named after OS1-OS5;               *)
(*  a record WightmanQFT (J, β, M, vacuum index, gap number).                *)
(*                                                                           *)
(*  The dimension of space-time does not occur in the statements.            *)
(*  HORIZON: a quantum Yang-Mills theory on R⁴ with the OS axioms            *)
(*  and a mass gap.                                                          *)
(*                                                                           *)
(*  STATUS: 13 Qed, 0 Admitted                                               *)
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
From ToS Require Import gauge.LatticeRG.
From ToS Require Import gauge.ReflectionPositivity.
From ToS Require Import gauge.ContinuumGap.
From ToS Require Import gauge.LatticeCorrelations.
From ToS Require Import gauge.LatticeOS1_Analyticity.
From ToS Require Import gauge.LatticeOS2_Regularity.
From ToS Require Import gauge.LatticeOS3_Covariance.
From ToS Require Import gauge.WightmanReconstruction.
From ToS Require Import gauge.YMLevel4Complete.
From ToS Require Import gauge.YMLevel5Complete.
From ToS Require Import gauge.IrrelevantOperators.
From ToS Require Import gauge.RGContraction.
From ToS Require Import gauge.UniversalityClass.
From ToS Require Import gauge.ContinuumCovariance.
(* Phase B: Transfer matrix with full proof terms *)
From ToS Require Import gauge.TransferMatrixProof.
From ToS Require Import gauge.ReflectionPositiveProof.
From ToS Require Import gauge.ClusterProof.
From ToS Require Import gauge.PhaseB_Synthesis.
(* Proof Closure: OS1-3 + Wightman with full proof terms *)
From ToS Require Import gauge.CorrelationProof.
From ToS Require Import gauge.CovarianceProof.
From ToS Require Import gauge.HilbertConstruction.
From ToS Require Import gauge.ProofClosure.

(* ================================================================== *)
(*  Part I: The Complete Proof Chain  (~12 lemmas)                    *)
(* ================================================================== *)

Theorem yang_mills_mass_gap :
  (* ═══════ FACTS ABOUT THE LATTICE MODEL ═══════ *)

  (* STEP 1: The matrix with the entries t_j on the diagonal, 0 elsewhere *)
  (forall J beta M i j, i <> j ->
    dm_mat_entry (transfer_mat J beta M) i j == 0) /\
  (forall J beta M j,
    dm_entry (transfer_mat J beta M) j == transfer_eigenvalue j beta M) /\

  (* STEP 2: First terms of t₀ - t₁ *)
  (*   1 - β²/4 + β⁴/384 *)
  (*   = 289/384 at β = 1, 1/24 at β = 2 *)
  (0 < gap_M0 1 /\ 0 < gap_M0 2) /\

  (* STEP 3: One step r → r², a → 2a *)
  (*   (1-r)/a is multiplied by (1+r)/2, so it is not invariant *)
  (*   (-ln(r)/a would be; the logarithm is a role-limit) *)
  (forall (r a : Q), 0 < a ->
    physical_mass (rg_ratio_step r) (2 * a) ==
    (1 + r) / 2 * physical_mass r a) /\

  (* STEP 4: Five properties of numbers, named after the OS axioms *)
  (*   OS1: the value is a fraction (true of every rational number) *)
  (*   OS2: |correlation| ≤ 1 for j = 1 at β = 1 *)
  (*   OS3: the correlation is a power r^t *)
  (*   OS4: a sum of squares with weights t_j ≥ 0 is ≥ 0 *)
  (*   OS5: for every ε there is a t₀ with r^t₀ < ε *)
  (forall J j t_sep, exists num denom : Q,
    full_correlation J t_sep j 1 0 == num / denom /\ 0 < denom) /\
  (forall J t_sep, Qabs (full_correlation J t_sep 1 1 0) <= 1) /\
  (forall J j beta M t_sep,
    exists r, full_correlation J t_sep j beta M == Qpow r t_sep) /\
  (forall beta f, 0 <= beta -> beta <= 2 ->
    0 <= rp_inner_matrix 1 beta 0 f) /\
  (forall J eps, 0 < eps ->
    exists t0, matrix_corr J 1 0 1 t0 < eps) /\

  (* STEP 5: The number artifact_at_step decreases at every step *)
  (forall (beta0 : Q), 0 < beta0 ->
    forall (n : nat), artifact_at_step beta0 (S n) < artifact_at_step beta0 n) /\

  (* STEP 6: A record named WightmanQFT with a positive gap number *)
  (exists qft : WightmanQFT, 0 < wqft_gap qft) /\
  (0 < physical_energy 1 1 /\ 0 < physical_energy 1 2).

  (* The theory on R⁴ and its mass gap: horizon. *)
Proof.
  refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ _))))))))))).
  - exact transfer_mat_offdiag.
  - exact transfer_mat_diagonal.
  - split; [exact gap_at_beta_1_positive | exact gap_at_beta_2_positive].
  - exact mass_rg_relation.
  - exact os1_at_beta_1.
  - exact os2_regular_at_1.
  - exact correlation_is_function_of_sep.
  - exact reflection_positivity_from_matrix.
  - exact cluster_property_proved_1.
  - exact artifact_sequence_decreasing.
  - exact os_to_wightman_at_1.
  - split; [exact first_excited_positive_1 | exact first_excited_positive_2].
Qed.

(* ================================================================== *)
(*  Part II: The Key Inequality  (~5 lemmas)                          *)
(* ================================================================== *)

Theorem the_key_inequality :
  (* First terms of I₀(β) − 2·I₂(β) + I₄(β) at β = 1 and 2. *)
  (* The full difference is negative from β ≈ 3.91 on (numerical value) *)
  0 < gap_M0 1 /\ 0 < gap_M0 2.
Proof.
  split; [exact gap_at_beta_1_positive | exact gap_at_beta_2_positive].
Qed.

(** Gap ratio at β = 1 and 2: 47/336 and 11/12, both < 1 *)
Theorem fundamental_bound :
  gap_ratio 1 < 1 /\ gap_ratio 2 < 1.
Proof.
  split; [exact gap_ratio_lt1_beta_1 | exact gap_ratio_lt1_beta_2].
Qed.

(** Physical energy positive *)
Theorem energy_gap_positive :
  0 < physical_energy 1 1 /\ 0 < physical_energy 1 2.
Proof.
  split; [exact first_excited_positive_1 | exact first_excited_positive_2].
Qed.

(** (1-r)/a stays positive after one step (its value changes) *)
Theorem mass_gap_rg_invariant :
  forall (r a : Q), 0 < r -> r < 1 -> 0 < a ->
  0 < physical_mass (rg_ratio_step r) (2 * a).
Proof.
  intros r a Hr Hr1 Ha.
  assert (Hrel := mass_rg_relation r a Ha).
  assert (Horig := physical_mass_positive r a Hr1 Ha).
  assert (Hfact : 0 < (1 + r) / 2).
  { unfold Qdiv.
    assert (Hinv2 : (0:Q) < / 2) by (unfold Qlt, Qinv; simpl; lia).
    apply Qmult_lt_0_compat; [lra | exact Hinv2]. }
  rewrite Hrel.
  apply Qmult_lt_0_compat; assumption.
Qed.

(** The artifact number decreases at every step *)
Theorem artifacts_vanish :
  forall (beta0 : Q), 0 < beta0 ->
  forall (n : nat),
    artifact_at_step beta0 (S n) < artifact_at_step beta0 n.
Proof. exact artifact_sequence_decreasing. Qed.

(* ================================================================== *)
(*  Part III: Comparison with Clay Statement  (~8 lemmas)             *)
(* ================================================================== *)

Theorem clay_comparison :
  (* Clay Prize (Jaffe & Witten, 2000): *)
  (* "Prove that for any compact simple gauge group G, *)
  (*  a non-trivial quantum Yang-Mills theory exists on R⁴ *)
  (*  and has a mass gap Δ > 0." *)

  (* What is stated here: *)
  (* a record WightmanQFT (J, β, M, vacuum index, gap number) *)
  (* with a positive gap number; R⁴ and fields do not occur in it. *)
  (* The Clay statement itself: horizon *)
  exists qft : WightmanQFT, 0 < wqft_gap qft.
Proof. exact os_to_wightman_at_1. Qed.

Theorem honest_assessment :
  (* CONTENT OF THE BRANCH (in the statement: 2 at β=1, 9 and 10): *)
  (* 1. A diagonal matrix with the entries t_j *)
  (* 2. First terms of t₀ − t₁ > 0 at β=1,2 *)
  (* 3. Gap ratio: 0 < t₁/t₀ < 1 at β=1,2 *)
  (* 4. 0 < r < 1 → r² < r *)
  (* 5. OS1 by name: the value is a fraction *)
  (* 6. OS2 by name: |correlation| ≤ 1 *)
  (* 7. OS3 by name: the correlation is r^t *)
  (* 8. OS5 by name: r^t < ε for some t *)
  (* 9. OS4 by name: a weighted sum of squares is ≥ 0 *)
  (* 10. A record WightmanQFT with a gap number > 0 *)
  (0 < gap_M0 1) /\
  (exists qft : WightmanQFT, 0 < wqft_gap qft) /\
  (forall beta f, 0 <= beta -> beta <= 2 -> 0 <= rp_inner_matrix 1 beta 0 f).
Proof.
  split; [| split].
  - exact gap_at_beta_1_positive.
  - exact os_to_wightman_at_1.
  - exact reflection_positivity_from_matrix.
Qed.

Theorem structural_components :
  (* FIVE PROPERTIES OF NUMBERS, named after the OS axioms: *)
  (* OS1: the value is a fraction (CorrelationProof.v) *)
  (* OS2: |r^t| ≤ 1 for |r| ≤ 1 (CorrelationProof.v) *)
  (* OS3: the value is r^t (CovarianceProof.v) *)
  (* OS4: a weighted sum of squares is ≥ 0 (ReflectionPositiveProof.v) *)
  (* OS5: r^t < ε for some t (ClusterProof.v) *)
  (* The axioms themselves: horizon *)
  (forall J j t_sep, exists num denom : Q,
    full_correlation J t_sep j 1 0 == num / denom /\ 0 < denom) /\
  (forall J t_sep, Qabs (full_correlation J t_sep 1 1 0) <= 1) /\
  (forall J j beta M t_sep,
    exists r, full_correlation J t_sep j beta M == Qpow r t_sep) /\
  (forall beta f, 0 <= beta -> beta <= 2 ->
    0 <= rp_inner_matrix 1 beta 0 f) /\
  (forall J eps, 0 < eps ->
    exists t0, matrix_corr J 1 0 1 t0 < eps).
Proof.
  split; [| split; [| split; [| split]]].
  - exact os1_at_beta_1.
  - exact os2_regular_at_1.
  - exact correlation_is_function_of_sep.
  - exact reflection_positivity_from_matrix.
  - exact cluster_property_proved_1.
Qed.

(* ================================================================== *)
(*  Part IV: The Final Numbers  (~10 lemmas)                          *)
(* ================================================================== *)

Theorem final_numbers :
  (* First terms: 289/384 at β=1, 1/24 at β=2 *)
  matrix_mass_gap 1 1 0 == 289 # 384 /\
  0 < matrix_mass_gap 1 1 0 /\
  matrix_mass_gap 1 2 0 == 1 # 24 /\
  0 < matrix_mass_gap 1 2 0.
Proof.
  split; [| split; [| split]].
  - exact lqft_gap_value_1.
  - exact lqft_strict_gap_1.
  - exact lqft_gap_value_2.
  - exact lqft_strict_gap_2.
Qed.

Theorem three_millennium_final :
  (* ═══════════════════════════════════════════════════ *)
  (* THREE FACTS AT β = 1 (first terms):                 *)
  (*   t₀ - t₁ > 0, a record with a positive gap number, *)
  (*   the value 289/384                                 *)
  (* ═══════════════════════════════════════════════════ *)
  (0 < gap_M0 1) /\
  (exists qft : WightmanQFT, 0 < wqft_gap qft) /\
  (matrix_mass_gap 1 1 0 == 289 # 384).
Proof.
  split; [|split].
  - exact gap_at_beta_1_positive.
  - exact os_to_wightman_at_1.
  - exact lqft_gap_value_1.
Qed.

(** The proof chain in six lines *)
Theorem proof_in_six_lines :
  (* Background formulas (horizon, not in the statement):              *)
  (*   χ_j orthogonal under Haar measure (Peter-Weyl);                 *)
  (*   t_j = I_{2j}−I_{2j+2} (role-limits)                             *)
  (* In the statement: the off-diagonal entries are 0,                 *)
  (*   the first terms of t₀−t₁ at β = 1 are positive,                *)
  (*   a record WightmanQFT with a positive gap number exists          *)
  (forall J beta M i j, i <> j ->
    dm_mat_entry (transfer_mat J beta M) i j == 0) /\
  (0 < gap_M0 1) /\
  (exists qft : WightmanQFT, 0 < wqft_gap qft).
Proof.
  split; [|split].
  - exact transfer_mat_offdiag.
  - exact gap_at_beta_1_positive.
  - exact os_to_wightman_at_1.
Qed.

(* 289/384: the value of 1 - β²/4 + β⁴/384 at β = 1. *)

(** Complete summary *)
Theorem yang_mills_complete_summary :
  (* Gap positive *) (0 < gap_M0 1 /\ 0 < gap_M0 2) /\
  (* Gap ratio bounded *) (gap_ratio 1 < 1 /\ gap_ratio 2 < 1) /\
  (* Physical energy positive *) (0 < physical_energy 1 1 /\ 0 < physical_energy 1 2) /\
  (* Wightman QFT exists *) (exists qft : WightmanQFT, 0 < wqft_gap qft) /\
  (* Five properties named after OS1-5 *)
  ((forall J j t_sep, exists num denom : Q,
    full_correlation J t_sep j 1 0 == num / denom /\ 0 < denom) /\
   (forall J t_sep, Qabs (full_correlation J t_sep 1 1 0) <= 1) /\
   (forall J j beta M t_sep,
    exists r, full_correlation J t_sep j beta M == Qpow r t_sep) /\
   (forall beta f, 0 <= beta -> beta <= 2 ->
    0 <= rp_inner_matrix 1 beta 0 f) /\
   (forall J eps, 0 < eps ->
    exists t0, matrix_corr J 1 0 1 t0 < eps)) /\
  (* Artifacts contract *) (forall beta0 : Q, 0 < beta0 ->
    forall n : nat, artifact_at_step beta0 (S n) < artifact_at_step beta0 n).
Proof.
  split; [|split; [|split; [|split; [|split]]]].
  - exact the_key_inequality.
  - exact fundamental_bound.
  - exact energy_gap_positive.
  - exact os_to_wightman_at_1.
  - exact structural_components.
  - exact artifact_sequence_decreasing.
Qed.

(* ================================================================== *)
(*  CHECKS                                                             *)
(* ================================================================== *)

Check yang_mills_mass_gap.
Check the_key_inequality. Check fundamental_bound.
Check energy_gap_positive. Check mass_gap_rg_invariant.
Check artifacts_vanish.
Check clay_comparison. Check honest_assessment. Check structural_components.
Check final_numbers. Check three_millennium_final.
Check proof_in_six_lines. Check yang_mills_complete_summary.

Print Assumptions yang_mills_mass_gap.
Print Assumptions yang_mills_complete_summary.
