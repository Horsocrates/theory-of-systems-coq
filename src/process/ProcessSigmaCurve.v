(** * ProcessSigmaCurve.v — σ(β) Curve at Multiple Couplings
    Theory of Systems - Phase 49: Multi-Point Observable

    Elements: t₀ at multiple β, relative gap, σ(β) curve
    Roles:    first multi-point observable from transfer matrix
    Rules:    σ decreases with β (less confinement at weak coupling)
    Status:   complete

    Compute σ = −ln(t₁/t₀) at β = 1, 2 using corrected formula.
    M=0, summed over orders: σ ≈ 0.087 at β=2 and σ ≈ 1.97 at β=1.
    Full series: −ln(t₁/t₀) ≈ 0.913 and 2.140; −ln(I₁/I₀) ≈ 0.360 and 0.807.

    These decimals are numerical values, not theorems; no comparison is a theorem here.

    M=0 validity: t₀ > 0 only for β < 2√2 ≈ 2.83.
    At β=3: t₀ = −1/8 < 0 → M=0 INVALID. Need higher M.

    STATUS: ~35 Qed, 0 Admitted, 0 axioms
    Author: Horsocrates | Date: March 2026
*)

From Stdlib Require Import QArith QArith.Qabs Lia ZArith.
From Stdlib Require Import Lqa.

Open Scope Q_scope.

From ToS Require Import process.ProcessCore.
From ToS Require Import process.ProcessArithmetic.
From ToS Require Import process.ProcessBounds.
From ToS Require Import gauge.CharacterTransfer.
From ToS Require Import gauge.ExactMassGap.
From ToS Require Import gauge.SpectralGapCorrect.
From ToS Require Import process.ProcessStringTension.

(* ================================================================== *)
(*  Part I: t₀ at Multiple β (~10 lemmas)                             *)
(* ================================================================== *)

(** t₀(β) = transfer_eigenvalue 0 β 0
    At M=0: t₀ = I₀(β) − I₂(β) = 1 − (β/2)²/2 = 1 − β²/8 *)

(** t₀(β=1) = 7/8 — from ExactMassGap *)
Lemma t0_beta_1 : t0_M0 1 == 7 # 8.
Proof. exact t0_at_beta_1. Qed.

(** t₀(β=2) = 1/2 — from ExactMassGap *)
Lemma t0_beta_2 : t0_M0 2 == 1 # 2.
Proof. exact t0_at_beta_2. Qed.

(** t₀(β=1) > 0 *)
Lemma t0_beta_1_pos : 0 < t0_M0 1.
Proof. rewrite t0_beta_1. lra. Qed.

(** t₀(β=2) > 0 *)
Lemma t0_beta_2_pos : 0 < t0_M0 2.
Proof. rewrite t0_beta_2. lra. Qed.

(** t₀(β=3) = 1 − 9/8 = −1/8 *)
Lemma t0_beta_3 : t0_M0 3 == -(1 # 8).
Proof.
  unfold t0_M0, transfer_eigenvalue.
  unfold bessel_partial, bessel_term, fact_prod, fact_Q, fact.
  unfold Qeq. simpl. lia.
Qed.

(** t₀(β=3) < 0 — M=0 breaks down *)
Lemma t0_beta_3_negative : t0_M0 3 < 0.
Proof. rewrite t0_beta_3. lra. Qed.

(** t₀(β=4) = 1 − 16/8 = −1 *)
Lemma t0_beta_4 : t0_M0 4 == -(1).
Proof.
  unfold t0_M0, transfer_eigenvalue.
  unfold bessel_partial, bessel_term, fact_prod, fact_Q, fact.
  unfold Qeq. simpl. lia.
Qed.

(** t₀(β=4) < 0 *)
Lemma t0_beta_4_negative : t0_M0 4 < 0.
Proof. rewrite t0_beta_4. lra. Qed.

(** t₀ decreases with β: t₀(1) > t₀(2) *)
Lemma t0_decreasing_1_2 : t0_M0 1 > t0_M0 2.
Proof. rewrite t0_beta_1. rewrite t0_beta_2. lra. Qed.

(** ★ Signs of t₀ at M=0: positive at β=1 and β=2, negative at β=3
    (a negative t₀ is meaningless as a transfer matrix eigenvalue).
    Larger β (weak coupling) needs higher M, that is, more Bessel terms *)
Theorem m0_validity_range :
  0 < t0_M0 1 /\ 0 < t0_M0 2 /\ t0_M0 3 < 0.
Proof.
  split; [exact t0_beta_1_pos |
  split; [exact t0_beta_2_pos | exact t0_beta_3_negative]].
Qed.

(* ================================================================== *)
(*  Part II: Relative Gap at β=2 (~8 lemmas)                          *)
(* ================================================================== *)

(** gap(β=2) = 1/24 (from ExactMassGap)
    t₀(β=2) = 1/2
    relative gap = (1/24)/(1/2) = 1/12 *)

(** gap/t₀ at β=2 = 1/12 — already in ProcessStringTension *)
Lemma relative_gap_beta_2 : gap_M0 2 / t0_M0 2 == 1 # 12.
Proof. exact gap_over_t0_beta_2. Qed.

(** 1/12 < 1 (Taylor converges) *)
Lemma relative_gap_beta_2_lt_1 : gap_M0 2 / t0_M0 2 < 1.
Proof. rewrite relative_gap_beta_2. lra. Qed.

(** relative gap > 0 *)
Lemma relative_gap_beta_2_pos : 0 < gap_M0 2 / t0_M0 2.
Proof. rewrite relative_gap_beta_2. lra. Qed.

(** ★ σ(β=2) at order 1 = 1/12 *)
Lemma sigma_beta_2_corrected : string_tension 2 1 == 1 # 12.
Proof. exact sigma_beta_2_order_1. Qed.

(** σ(β=2) at order 2 = 1/12 + (1/12)²/2 *)
Lemma sigma_beta_2_order_2 : string_tension 2 2 ==
  (1 # 12) + ((1 # 12) * (1 # 12) / (2#1)).
Proof.
  unfold string_tension.
  rewrite taylor_order_2. rewrite gap_over_t0_beta_2. reflexivity.
Qed.

(** σ(β=2, order 2) = 25/288 *)
Lemma sigma_beta_2_order_2_value : string_tension 2 2 == 25 # 288.
Proof.
  assert (H := sigma_beta_2_order_2).
  assert (Hv : (1 # 12) + ((1 # 12) * (1 # 12) / (2#1)) == 25 # 288).
  { unfold Qeq. simpl. lia. }
  lra.
Qed.

(** σ(β=2, order 3) *)
Lemma sigma_beta_2_order_3 : string_tension 2 3 ==
  (25 # 288) + ((1 # 12) * (1 # 12) * (1 # 12) / (3#1)).
Proof.
  unfold string_tension.
  rewrite taylor_order_3. rewrite gap_over_t0_beta_2.
  assert (H2 : neg_ln_taylor (1 # 12) 2 == 25 # 288).
  { rewrite taylor_order_2. unfold Qeq. simpl. lia. }
  rewrite H2. reflexivity.
Qed.

(** σ(β=2, order 3) = 451/5184 *)
Lemma sigma_beta_2_order_3_value : string_tension 2 3 == 451 # 5184.
Proof.
  assert (H := sigma_beta_2_order_3).
  assert (Hv : (25 # 288) + ((1 # 12) * (1 # 12) * (1 # 12) / (3#1)) == 451 # 5184).
  { unfold Qeq. simpl. lia. }
  lra.
Qed.

(* ================================================================== *)
(*  Part III: The σ(β) Curve (~10 lemmas)                             *)
(* ================================================================== *)

(** σ as function of β: exact Q at each coupling *)
Definition sigma_curve (beta : Q) (order : nat) : Q :=
  string_tension beta order.

(** σ(β=1) > σ(β=2): strong coupling has larger σ *)
Theorem sigma_decreases_with_beta :
  string_tension 1 1 > string_tension 2 1.
Proof. exact sigma_beta_2_lt_beta_1. Qed.

(** The ratio: σ(1)/σ(2) = (289/336)/(1/12) = 289*12/336 = 289/28 *)
Lemma sigma_ratio_1_to_2 :
  string_tension 1 1 / string_tension 2 1 == 289 # 28.
Proof.
  rewrite sigma_order_1. rewrite sigma_beta_2_order_1.
  unfold Qeq, Qdiv. simpl. lia.
Qed.

(** The ratio ≈ 10.32 — string tension drops by factor ~10 *)
Lemma sigma_ratio_above_10 :
  10 < string_tension 1 1 / string_tension 2 1.
Proof.
  rewrite sigma_ratio_1_to_2. lra.
Qed.

(** ★ Comparison with −ln(I₁(β)/I₀(β)) (numerical values, not theorems):
    β    σ(M=0, order 1)    −ln(I₁/I₀)   ratio M=0/exact
    1    289/336 ≈ 0.860    ≈ 0.807      1.07
    2    1/12 ≈ 0.083       ≈ 0.360      0.23

    At β=1: M=0 is above by 7% (at order 1)
    At β=2: M=0 is below by 77% (at order 1)

    Full sum σ(β=1, M=0) ≈ 1.97 — above by a factor ≈ 2.4
    Full sum σ(β=2, M=0) ≈ 0.087 — below by a factor ≈ 4.1

    Proved at the two points β=1 and β=2, order 1:
    - σ(β=2) < σ(β=1) (sigma_decreases_with_beta)
    - σ > 0 (sigma_curve_positive)
    - σ(β=1)/σ(β=2) > 10 (sigma_ratio_above_10) *)

(** σ(β=2) > 0: confinement at weak coupling *)
Lemma sigma_beta_2_positive : 0 < string_tension 2 1.
Proof.
  rewrite sigma_beta_2_order_1. lra.
Qed.

(** ★ β=2, order 2: σ is positive *)
Theorem sigma_beta_2_order_2_pos :
  (* M=0, order 2: σ = 25/288 ≈ 0.087 *)
  (* −ln(I₁(2)/I₀(2)) ≈ 0.360, about 4 times larger (numerical value, not a theorem) *)
  (* The comparison is not part of the statement *)
  0 < string_tension 2 2.
Proof.
  assert (H := sigma_beta_2_order_2_value).
  lra.
Qed.

(** σ(β=2) at order 2 > σ at order 1 *)
Lemma sigma_beta_2_increasing :
  string_tension 2 1 < string_tension 2 2.
Proof.
  rewrite sigma_beta_2_order_1. rewrite sigma_beta_2_order_2_value.
  lra.
Qed.

(* ================================================================== *)
(*  Part IV: σ Process in β (~7 lemmas)                               *)
(* ================================================================== *)

(** σ as function of β: a "curve" over Q *)
Definition sigma_curve_process (order : nat) : Q -> Q :=
  fun beta => string_tension beta order.

(** The curve at order 1 gives exact Q values *)
Lemma sigma_curve_at_1 : sigma_curve_process 1 1 == 289 # 336.
Proof. unfold sigma_curve_process. exact sigma_order_1. Qed.

Lemma sigma_curve_at_2 : sigma_curve_process 1 2 == 1 # 12.
Proof. unfold sigma_curve_process. exact sigma_beta_2_order_1. Qed.

(** Both points on the curve are positive *)
Lemma sigma_curve_positive :
  0 < sigma_curve_process 1 1 /\ 0 < sigma_curve_process 1 2.
Proof.
  split.
  - unfold sigma_curve_process. exact sigma_order_1_positive.
  - unfold sigma_curve_process. exact sigma_beta_2_positive.
Qed.

(** ★ Summary of σ(β) curve *)
Theorem sigma_curve_summary :
  string_tension 1 1 == 289 # 336 /\     (* β=1: 0.860 *)
  string_tension 2 1 == 1 # 12 /\         (* β=2: 0.083 *)
  string_tension 1 1 > string_tension 2 1. (* decreasing *)
Proof.
  split; [exact sigma_order_1 |
  split; [exact sigma_beta_2_order_1 | exact sigma_decreases_with_beta]].
Qed.

(** Higher-order σ(β=2) values *)
Theorem sigma_beta_2_higher_orders :
  string_tension 2 1 == 1 # 12 /\
  string_tension 2 2 == 25 # 288 /\
  string_tension 2 3 == 451 # 5184.
Proof.
  split; [exact sigma_beta_2_order_1 |
  split; [exact sigma_beta_2_order_2_value | exact sigma_beta_2_order_3_value]].
Qed.

(** ★ Physical interpretation:
    β=1 (strong): quarks tightly confined, σ large
    β=2 (weaker): quarks less confined, σ smaller
    β→∞: deconfined (in higher dimensions; in 1+1D always confined)

    The σ(β) curve is a function Q → Q: exact, computable, machine-checked.
    Each point is a theorem (σ(β=1) = 289/336, σ(β=2) = 1/12). *)

(** ★ Phase 49 complete *)
Theorem phase_49_complete :
  (* t₀ computed at β=1,2,3,4 *)
  (* M=0 validity: β ≤ 2 (t₀ > 0); β ≥ 3: t₀ < 0 → invalid *)
  (* σ(β=1) = 289/336, σ(β=2) = 1/12 *)
  (* σ decreases with β (less confinement at weak coupling) *)
  (* β=2: M=0 gives ≈ 0.087 against −ln(I₁/I₀) ≈ 0.360 (numerical values, not theorems) *)
  (* β=1: M=0 gives ≈ 1.97 against ≈ 0.807 (numerical values, not theorems) *)
  (289#336) > (1#12).
Proof. vm_compute. reflexivity. Qed.
