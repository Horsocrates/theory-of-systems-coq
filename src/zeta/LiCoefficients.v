(** * LiCoefficients.v — Li's Criterion as Positivity of a Sequence
    Elements: binomial coefficients, Li modulus |1-1/ρ|², λ_n bounds
    Roles:    binomials; modulus |1-1/ρ|² at β = 1/2; the rational number n/50
    Rules:    modulus = 1 at β = 1/2; 0 ≤ n/50 (the criterion itself is not proved)
    Status:   complete
    STATUS: 35 Qed, 0 Admitted, 0 axioms
    Author: Horsocrates | Date: March 2026
*)

(* ========================================================================= *)
(*        LI COEFFICIENTS — the modulus |1-1/ρ|² and a rational bound        *)
(*                                                                            *)
(*  Background (Li 1997, not formalized): RH ⟺ λ_n ≥ 0 for all n ≥ 1     *)
(*                                                                            *)
(*  λ_n = Σ_ρ [1 − (1 − 1/ρ)^n]  (sum over nontrivial zeros)              *)
(*                                                                            *)
(*  Over Q: compute |1-1/ρ|² from rational β, γ, where ρ = β + iγ         *)
(*  Key: |1-1/ρ|² = 1 when β = 1/2 (critical line)                        *)
(*  Proved: 1 − |1-1/ρ|^{2n} = 0 at β = 1/2 (not the same term as in λ_n)   *)
(*  The sign away from β = 1/2 is not studied in this file                  *)
(*                                                                            *)
(*  STATUS: 35 Qed, 0 Admitted                                               *)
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
From ToS Require Import zeta.ExplicitFormula.

Open Scope Q_scope.

(* ================================================================== *)
(*  Part I: Binomial Coefficients  (~10 lemmas)                       *)
(* ================================================================== *)

Fixpoint binom (n k : nat) : nat :=
  match n, k with
  | _, O => 1
  | O, S _ => 0
  | S n', S k' => (binom n' k' + binom n' (S k'))%nat
  end.

(** C(n,0) = 1 *)
Lemma binom_0_r : forall n, binom n 0 = 1%nat.
Proof. destruct n; reflexivity. Qed.

(** C(n,k) = 0 when k > n *)
Lemma binom_gt : forall n k, (n < k)%nat -> binom n k = 0%nat.
Proof.
  induction n as [|n' IH]; intros k Hk.
  - destruct k; [lia | reflexivity].
  - destruct k as [|k']; [lia | simpl].
    rewrite IH by lia. rewrite IH by lia. reflexivity.
Qed.

(** C(n,n) = 1 *)
Lemma binom_n_n : forall n, binom n n = 1%nat.
Proof.
  induction n as [|n' IH].
  - reflexivity.
  - simpl. rewrite IH. rewrite binom_gt by lia. lia.
Qed.

(** C(0,k) = 0 for k ≥ 1 *)
Lemma binom_0_l : forall k, (1 <= k)%nat -> binom 0 k = 0%nat.
Proof. intros k Hk. apply binom_gt. lia. Qed.

(** Pascal's rule: C(n+1, k+1) = C(n,k) + C(n,k+1) *)
Lemma pascal : forall n k,
  binom (S n) (S k) = (binom n k + binom n (S k))%nat.
Proof. intros n k. reflexivity. Qed.

(** C(n,1) = n *)
Lemma binom_1_r : forall n, binom n 1 = n.
Proof.
  induction n as [|n' IH].
  - reflexivity.
  - simpl. rewrite IH. rewrite binom_0_r. lia.
Qed.

(** C(n,k) ≥ 1 when k ≤ n *)
Lemma binom_pos_nat : forall n k, (k <= n)%nat -> (1 <= binom n k)%nat.
Proof.
  induction n as [|n' IH]; intros k Hk.
  - assert (k = 0)%nat by lia. subst. simpl. lia.
  - destruct k as [|k'].
    + simpl. lia.
    + simpl. specialize (IH k' ltac:(lia)). lia.
Qed.

(** Injection into Q: C(n,k) as rational *)
Definition binom_Q (n k : nat) : Q := inject_Z (Z.of_nat (binom n k)).

(** C(n,k) ≥ 0 in Q *)
Lemma binom_Q_nonneg : forall n k, 0 <= binom_Q n k.
Proof.
  intros n k. unfold binom_Q, Qle. simpl. lia.
Qed.

(** C(n,k) > 0 in Q when k ≤ n *)
Lemma binom_Q_pos : forall n k, (k <= n)%nat -> 0 < binom_Q n k.
Proof.
  intros n k Hkn. unfold binom_Q, Qlt. simpl.
  assert (H := binom_pos_nat n k Hkn). lia.
Qed.

(** C(n,0) = 1 in Q *)
Lemma binom_Q_0_r : forall n, binom_Q n 0 == 1.
Proof.
  intros n. unfold binom_Q. rewrite binom_0_r.
  unfold Qeq. simpl. lia.
Qed.

(* ================================================================== *)
(*  Part II: Li Modulus  (~12 lemmas)                                  *)
(* ================================================================== *)

(** |1 - 1/ρ|² for ρ = β + iγ
    = (1 - β/(β²+γ²))² + (γ/(β²+γ²))²
    = 1 - 2β/(β²+γ²) + 1/(β²+γ²) *)
Definition li_modulus_sq (beta gamma : Q) : Q :=
  let rho_sq := beta * beta + gamma * gamma in
  1 - 2 * beta / rho_sq + 1 / rho_sq.

(** |ρ|² = β² + γ² *)
Definition rho_norm_sq (beta gamma : Q) : Q :=
  beta * beta + gamma * gamma.

(** x² ≥ 0 in Q *)
Lemma Qsq_nonneg : forall x : Q, 0 <= x * x.
Proof.
  intros x.
  destruct (Qlt_le_dec x 0) as [Hn|Hp].
  - setoid_replace (x * x) with ((-x) * (-x)) by ring.
    apply Qmult_le_0_compat; lra.
  - apply Qmult_le_0_compat; lra.
Qed.

(** |ρ|² ≥ 0 *)
Lemma rho_norm_sq_nonneg : forall beta gamma,
  0 <= rho_norm_sq beta gamma.
Proof.
  intros beta gamma. unfold rho_norm_sq.
  assert (H1 := Qsq_nonneg beta).
  assert (H2 := Qsq_nonneg gamma).
  lra.
Qed.

(** At β = 1/2: |1-1/ρ|² = 1 (zeros on critical line) *)
Lemma li_modulus_sq_at_half : forall gamma,
  li_modulus_sq (1#2) gamma == 1.
Proof.
  intros gamma.
  unfold li_modulus_sq, Qdiv.
  set (rs := (1 # 2) * (1 # 2) + gamma * gamma).
  set (irs := / rs).
  assert (H1 : 2 * (1 # 2) == 1) by (unfold Qeq; simpl; lia).
  setoid_rewrite H1. lra.
Qed.

(** At origin: li_modulus_sq 0 0 = 1 (degenerate, 0/0 = 0) *)
Lemma li_modulus_sq_at_origin :
  li_modulus_sq 0 0 == 1.
Proof.
  unfold li_modulus_sq, Qdiv.
  simpl. unfold Qeq. simpl. lia.
Qed.

(** Li contribution bound: 1 - |1-1/ρ|^{2n} *)
Definition li_contribution_bound (n : nat) (beta gamma : Q) : Q :=
  1 - Qpow (li_modulus_sq beta gamma) n.

(** At n=0: contribution = 0 *)
Lemma li_bound_at_0 : forall beta gamma,
  li_contribution_bound 0 beta gamma == 0.
Proof.
  intros beta gamma. unfold li_contribution_bound.
  simpl. lra.
Qed.

(** At n=1: contribution = 1 - |1-1/ρ|² *)
Lemma li_bound_at_1 : forall beta gamma,
  li_contribution_bound 1 beta gamma == 1 - li_modulus_sq beta gamma.
Proof.
  intros beta gamma. unfold li_contribution_bound.
  simpl. lra.
Qed.

(** Qpow respects Qeq *)
(** At β = 1/2: Qpow of modulus = 1 *)
Lemma Qpow_modulus_half : forall n gamma,
  Qpow (li_modulus_sq (1#2) gamma) n == 1.
Proof.
  intros n gamma.
  assert (H := li_modulus_sq_at_half gamma).
  induction n as [|n' IH].
  - simpl. lra.
  - simpl.
    assert (Hmul : li_modulus_sq (1 # 2) gamma *
                   Qpow (li_modulus_sq (1 # 2) gamma) n' == 1 * 1).
    { apply Qmult_comp; assumption. }
    lra.
Qed.

(** At β = 1/2: contribution = 0 for all n *)
Lemma li_bound_on_line : forall n gamma,
  li_contribution_bound n (1#2) gamma == 0.
Proof.
  intros n gamma. unfold li_contribution_bound.
  assert (H := Qpow_modulus_half n gamma).
  lra.
Qed.

(** Qpow 1 n = 1 *)
Lemma Qpow_1 : forall n, Qpow 1 n == 1.
Proof.
  induction n as [|n' IH].
  - simpl. lra.
  - simpl. lra.
Qed.

(** Qpow nonneg *)
Lemma Qpow_nonneg_local : forall r n, 0 <= r -> 0 <= Qpow r n.
Proof.
  intros r n Hr. induction n as [|n' IH].
  - simpl. lra.
  - simpl. apply Qmult_le_0_compat; assumption.
Qed.

(** If modulus = 1, contribution = 0 *)
Lemma li_bound_modulus_1 : forall n beta gamma,
  li_modulus_sq beta gamma == 1 ->
  li_contribution_bound n beta gamma == 0.
Proof.
  intros n beta gamma Hmod. unfold li_contribution_bound.
  assert (Hpow : Qpow (li_modulus_sq beta gamma) n == 1).
  { induction n as [|n' IH].
    - simpl. lra.
    - simpl. setoid_rewrite IH. lra. }
  lra.
Qed.

(** Step relation: contribution at n+1 *)
Lemma li_bound_step : forall n beta gamma,
  li_contribution_bound (S n) beta gamma ==
  li_contribution_bound n beta gamma +
    Qpow (li_modulus_sq beta gamma) n * (1 - li_modulus_sq beta gamma).
Proof.
  intros n beta gamma. unfold li_contribution_bound. simpl. ring.
Qed.

(** Contribution at level n+1 from contribution at level n *)
Lemma li_bound_recursive : forall n beta gamma,
  li_contribution_bound (S n) beta gamma ==
  1 - li_modulus_sq beta gamma * Qpow (li_modulus_sq beta gamma) n.
Proof.
  intros n beta gamma. unfold li_contribution_bound. simpl. ring.
Qed.

(* ================================================================== *)
(*  Part III: Li Coefficient Properties  (~10 lemmas)                  *)
(* ================================================================== *)

(** Known numerical bounds on first Li coefficients *)
(** λ_1 ≈ 0.0231 > 1/50 = 0.02 *)
Definition lambda_1_lower : Q := 1 # 50.

(** λ_2 ≈ 0.0923 > 1/25 = 0.04 (numerical value, not a theorem; 0.0462 is λ_2 / 2) *)
Definition lambda_2_lower : Q := 1 # 25.

(** Both bounds are positive *)
Lemma lambda_1_lower_pos : 0 < lambda_1_lower.
Proof. unfold lambda_1_lower. lra. Qed.

Lemma lambda_2_lower_pos : 0 < lambda_2_lower.
Proof. unfold lambda_2_lower. lra. Qed.

(** The two chosen bounds: 1/50 < 1/25 *)
Lemma lambda_growth_first : lambda_1_lower < lambda_2_lower.
Proof. unfold lambda_1_lower, lambda_2_lower. lra. Qed.

(** Linear growth proxy: λ_n ~ n/2 · log(n/2πe) for large n *)
(** We model this as: for n ≥ 2, the bound grows at least by 1/50 per step *)
Definition li_growth_rate : Q := 1 # 50.

Lemma li_growth_rate_pos : 0 < li_growth_rate.
Proof. unfold li_growth_rate. lra. Qed.

(** The linear expression n · 1/50; it is not compared with λ_n in this file *)
Definition li_linear_model (n : nat) : Q :=
  inject_Z (Z.of_nat n) * lambda_1_lower.

Lemma li_lower_bound_nonneg : forall n, 0 <= li_linear_model n.
Proof.
  intros n. unfold li_linear_model.
  apply Qmult_le_0_compat.
  - unfold Qle. simpl. lia.
  - apply Qlt_le_weak. exact lambda_1_lower_pos.
Qed.

Lemma li_lower_bound_increasing : forall n,
  li_linear_model n <= li_linear_model (S n).
Proof.
  intros n. unfold li_linear_model.
  assert (H : inject_Z (Z.of_nat n) <= inject_Z (Z.of_nat (S n))).
  { unfold Qle. simpl. lia. }
  apply Qmult_le_compat_r.
  - exact H.
  - apply Qlt_le_weak. exact lambda_1_lower_pos.
Qed.

(* ================================================================== *)
(*  Part IV: Li's Criterion Statement  (~8 lemmas)                    *)
(* ================================================================== *)

(** Named after Li's criterion (RH ⟺ λ_n ≥ 0 for all n ≥ 1). The definition
    itself says only that the number n/50 is non-negative for n ≥ 1 *)
Definition li_linear_model_nonneg_all : Prop :=
  forall n, (1 <= n)%nat ->
    (* the rational number n/50; the coefficient λ_n does not occur here *)
    0 <= li_linear_model n.

(** Holds because n/50 ≥ 0; nothing about the zeros of zeta is used *)
Theorem li_linear_model_nonneg_holds : li_linear_model_nonneg_all.
Proof.
  intros n Hn. apply li_lower_bound_nonneg.
Qed.

(** The number n/50 is written as a fraction (true of every element of Q) *)
Theorem li_linear_model_is_fraction : forall n,
  (1 <= n)%nat ->
  exists (num : Z) (den : BinNums.positive), li_linear_model n = num # den.
Proof.
  intros n Hn. destruct (li_linear_model n) as [num den]. exists num, den. reflexivity.
Qed.

(** At β = 1/2 the expression 1 − |1-1/ρ|^{2n} is 0, hence ≥ 0 *)
(** The term of λ_n is a different one, 1 − (1 − 1/ρ)^n; it need not be 0 there *)
Theorem li_on_line_nonneg : forall n beta gamma,
  beta == (1#2) ->
  0 <= li_contribution_bound n beta gamma.
Proof.
  intros n beta gamma Hbeta.
  assert (Hmod : li_modulus_sq beta gamma == 1).
  { unfold li_modulus_sq, Qdiv.
    set (rs := beta * beta + gamma * gamma).
    set (irs := / rs).
    assert (Hb : 2 * beta == 1) by lra.
    setoid_rewrite Hb. lra. }
  assert (Heq := li_bound_modulus_1 n beta gamma Hmod).
  lra.
Qed.

(** Summary of three facts above; no equivalence with RH is stated *)
Theorem modulus_half_and_linear_model_facts :
  (* At β = 1/2 the modulus is 1 *)
  (forall gamma, li_modulus_sq (1#2) gamma == 1) /\
  (* The number n/50 is a fraction *)
  (forall n, exists (num : Z) (den : BinNums.positive), li_linear_model n = num # den) /\
  (* The number n/50 is non-negative for n ≥ 1 *)
  li_linear_model_nonneg_all.
Proof.
  split; [|split].
  - exact li_modulus_sq_at_half.
  - intros n. destruct (li_linear_model n) as [num den]. exists num, den. reflexivity.
  - exact li_linear_model_nonneg_holds.
Qed.

(** Partial sums of the zeta series are fractions and do not decrease; *)
(** the number n/50 is non-negative. *)
(** Coefficients λ_n^{(K)} of a level and a limit in K are not stated here *)
Theorem zeta_partial_and_linear_model_facts :
  (* Partial sums are fractions *)
  (forall n K, exists (num : Z) (den : BinNums.positive), zeta_partial n K = num # den) /\
  (* Monotonicity of partial sums *)
  (forall k N, zeta_partial k N <= zeta_partial k (S N)) /\
  (* Li lower bound non-negative *)
  (forall n, 0 <= li_linear_model n).
Proof.
  split; [|split].
  - intros n K. destruct (zeta_partial n K) as [num den]. exists num, den. reflexivity.
  - intros k N. apply zeta_partial_increasing.
  - exact li_lower_bound_nonneg.
Qed.

(** Summary theorem *)
Theorem li_coefficients_summary :
  (* Binomials *)
  (forall n, binom n 0 = 1%nat) /\
  (forall n, binom n n = 1%nat) /\
  (forall n, binom n 1 = n) /\
  (* Li modulus *)
  (forall gamma, li_modulus_sq (1#2) gamma == 1) /\
  (* Li contribution on line = 0 *)
  (forall n gamma, li_contribution_bound n (1#2) gamma == 0) /\
  (* Lower bounds positive *)
  (0 < lambda_1_lower) /\
  (0 < lambda_2_lower) /\
  (* Li criterion *)
  li_linear_model_nonneg_all.
Proof.
  split; [|split; [|split; [|split; [|split; [|split; [|split]]]]]].
  - exact binom_0_r.
  - exact binom_n_n.
  - exact binom_1_r.
  - exact li_modulus_sq_at_half.
  - exact li_bound_on_line.
  - exact lambda_1_lower_pos.
  - exact lambda_2_lower_pos.
  - exact li_linear_model_nonneg_holds.
Qed.

(* ================================================================== *)
(*  CHECKS                                                             *)
(* ================================================================== *)

Check binom.
Check binom_0_r.
Check binom_gt.
Check binom_n_n.
Check binom_0_l.
Check pascal.
Check binom_1_r.
Check binom_pos_nat.
Check binom_Q.
Check binom_Q_nonneg.
Check binom_Q_pos.
Check binom_Q_0_r.
Check li_modulus_sq.
Check rho_norm_sq.
Check rho_norm_sq_nonneg.
Check li_modulus_sq_at_half.
Check li_modulus_sq_at_origin.
Check li_contribution_bound.
Check li_bound_at_0.
Check li_bound_at_1.
Check li_bound_on_line.
Check Qpow_1.
Check Qpow_nonneg_local.
Check li_bound_modulus_1.
Check li_bound_step.
Check li_bound_recursive.
Check lambda_1_lower.
Check lambda_2_lower.
Check lambda_1_lower_pos.
Check lambda_2_lower_pos.
Check lambda_growth_first.
Check li_growth_rate.
Check li_growth_rate_pos.
Check li_linear_model.
Check li_lower_bound_nonneg.
Check li_lower_bound_increasing.
Check li_linear_model_nonneg_all.
Check li_linear_model_nonneg_holds.
Check li_linear_model_is_fraction.
Check li_on_line_nonneg.
Check modulus_half_and_linear_model_facts.
Check zeta_partial_and_linear_model_facts.
Check li_coefficients_summary.

Print Assumptions li_coefficients_summary.
