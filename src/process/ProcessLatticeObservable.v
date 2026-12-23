(** * ProcessLatticeObservable.v — Lattice Observable Comparison Framework
    Theory of Systems - Phase 38: String Tension (W8) (File 2)

    Elements: neg_ln_taylor_alias, LatticeObservable, sigma_observable
    Roles:    comparison framework for experimental verification
    Rules:    σ(β=1, M=0) positive and convergent; honest M=0 assessment
    Status:   complete

    The string tension σ is the standard benchmark observable for
    lattice gauge theory. We establish a comparison framework.

    HONEST ASSESSMENT (M=0 truncation):
      σ(β=1, M=0) ≈ 1.97 (full Taylor sum of −ln(1 − 289/336))
      −ln(I₁(1)/I₀(1)) ≈ 0.807 is a different quantity (see sigma_phys)
      As M grows, the value above rises to about 2.14; it does not approach 0.807.
      These decimals are numerical values, not theorems; the M=0 value is not a prediction.

    STATUS: 17 Qed, 0 Admitted, 0 axioms except classic in creutz_process_cauchy and observable_is_process
    Author: Horsocrates | Date: March 2026
*)

From Stdlib Require Import QArith QArith.Qabs Lia ZArith.
From Stdlib Require Import Lqa.
From Stdlib Require Import List.
Import ListNotations.

Open Scope Q_scope.

From ToS Require Import CauchyReal.
From ToS Require Import SeriesConvergence.
From ToS Require Import process.ProcessCore.
From ToS Require Import process.ProcessArithmetic.
From ToS Require Import process.ProcessBounds.
From ToS Require Import gauge.ExactMassGap.
From ToS Require Import process.ProcessStringTension.
From ToS Require Import process.ProcessPhysicalSigma.

(* ================================================================== *)
(*  Part I: Creutz Ratio  (~7 lemmas)                                 *)
(* ================================================================== *)

(** The Creutz ratio: standard lattice technique for extracting σ
    χ(R,T) = −ln(W(R,T)·W(R-1,T-1) / (W(R,T-1)·W(R-1,T)))
    For area law: χ(R,T) → σa² as R,T → ∞ (not proved here)

    With W(R,T) = (t₁/t₀)^(R·T) this χ would be −ln(t₁/t₀) = −ln(1 − gap/t₀).
    W and χ are not defined in this file, and the reduction is not proved.

    The argument to neg_ln_taylor is gap/t₀, NOT gap directly,
    since t₀(β=1) = 7/8 ≠ 1. *)

(** Creutz ratio is just neg_ln_taylor applied to the eigenvalue ratio *)
Definition neg_ln_taylor_alias (x : Q) (order : nat) : Q :=
  neg_ln_taylor x order.

(** ★ The Creutz ratio IS the string tension on our lattice *)
Lemma neg_ln_alias_eq_string_tension : forall x order,
  neg_ln_taylor_alias x order == string_tension_gap x order.
Proof. intros. unfold neg_ln_taylor_alias, string_tension_gap. reflexivity. Qed.

(** Creutz ratio at β=1: use gap/t₀ = 289/336 *)
Lemma creutz_beta_1 : forall order,
  neg_ln_taylor_alias (gap_M0 1 / t0_M0 1) order == string_tension 1 order.
Proof.
  intros. unfold neg_ln_taylor_alias, string_tension. reflexivity.
Qed.

(** Creutz ratio is positive for positive argument *)
Lemma creutz_positive : forall x order,
  0 < x -> (1 <= order)%nat ->
  0 < neg_ln_taylor_alias x order.
Proof.
  intros x order Hg Hord.
  unfold neg_ln_taylor_alias.
  assert (Hn := taylor_nonneg x order (Qlt_le_weak _ _ Hg)).
  assert (Hs := taylor_strict_increasing x (pred order) Hg).
  destruct order; [lia |].
  simpl pred in Hs.
  assert (Hn0 := taylor_nonneg x order (Qlt_le_weak _ _ Hg)).
  lra.
Qed.

(** Creutz ratio is increasing in order *)
Lemma creutz_increasing : forall x order,
  0 < x ->
  neg_ln_taylor_alias x order <= neg_ln_taylor_alias x (S order).
Proof.
  intros. unfold neg_ln_taylor_alias. apply taylor_increasing. exact H.
Qed.

(** Creutz ratio is bounded *)
Lemma creutz_bounded : forall x order,
  0 < x -> x < 1 ->
  neg_ln_taylor_alias x order <= x / (1 - x).
Proof.
  intros. unfold neg_ln_taylor_alias. apply taylor_bounded; assumption.
Qed.

(** Creutz process *)
Definition creutz_process (x : Q) : RealProcess :=
  fun N => neg_ln_taylor_alias x (S N).

Lemma creutz_process_cauchy : forall x,
  0 < x -> x < 1 ->
  is_Cauchy (creutz_process x).
Proof.
  intros x Hg Hg1.
  unfold creutz_process, neg_ln_taylor_alias.
  exact (ln_process_cauchy x Hg Hg1).
Qed.

(* ================================================================== *)
(*  Part II: Computational Bounds  (~6 lemmas)                        *)
(* ================================================================== *)

(** Computational bounds for σ(β=1, M=0).
    NOTE: these are bounds on our M=0 APPROXIMATION, not on the
    true physical string tension. The other quantity, −ln(I₁/I₀) ≈ 0.807,
    is about 2.4 times smaller. M is the cut-off index of the series; as M grows,
    the value bounded here rises to about 2.14 (numerical values, not theorems). *)

Definition sigma_beta1_lower_bound : Q := 1.
(** Upper bound from geometric series: (289/336)/(1 - 289/336) = 289/47. *)
Definition sigma_beta1_upper_bound : Q := 289 # 47.

(** Our M=0 value at order 2 is above 1 *)
Lemma sigma_order_2_above_1 :
  sigma_beta1_lower_bound <= string_tension 1 2.
Proof.
  unfold sigma_beta1_lower_bound.
  assert (H := sigma_order_2).
  (* 289/336 + 289²/336²/2 = 289/336 + 83521/225792 *)
  (* = 194208/225792 + 83521/225792 = 277729/225792 ≈ 1.230 > 1 *)
  assert (Hval : string_tension 1 2 ==
    (289 # 336) + ((289 # 336) * (289 # 336) / (2#1))) by exact H.
  assert (Hnum : (289 # 336) + ((289 # 336) * (289 # 336) / (2#1)) ==
    277729 # 225792).
  { unfold Qeq. simpl. lia. }
  assert (Hge : 1 <= 277729 # 225792).
  { unfold Qle. simpl. lia. }
  lra.
Qed.

(** Our upper bound matches the geometric bound *)
Lemma sigma_upper_below_bound :
  sigma_upper_bound <= 289 # 47.
Proof.
  assert (H := sigma_upper_bound_value). lra.
Qed.

(** ★ Our M=0 σ at any order ≥ 2 is in range [1, 289/47] *)
Theorem sigma_in_range : forall N,
  (2 <= N)%nat ->
  sigma_beta1_lower_bound <= string_tension 1 N /\
  string_tension 1 N <= sigma_beta1_upper_bound.
Proof.
  intros N HN. split.
  - (* Lower bound: σ(N) >= σ(2) >= 1 *)
    assert (Hlo := sigma_order_2_above_1).
    assert (Hmono : string_tension 1 2 <= string_tension 1 N).
    { induction N as [|m IH].
      + lia.
      + destruct (Nat.eq_dec m 1).
        * subst. simpl. lra.
        * destruct (Nat.le_gt_cases 2 m).
          -- assert (IH' := IH H).
             assert (Hm := sigma_increasing m). lra.
          -- assert (m = 1)%nat by lia. subst.
             assert (Hm := sigma_increasing 1). lra. }
    lra.
  - (* Upper bound: σ(N) <= 289/47 from geometric series *)
    assert (Hub := sigma_bounded_above N).
    assert (Hval := sigma_upper_bound_value).
    unfold sigma_beta1_upper_bound. lra.
Qed.

(** σ is at least 1 at order 2 *)
Lemma sigma_computational_check :
  1 <= string_tension 1 2.
Proof. exact sigma_order_2_above_1. Qed.

(* ================================================================== *)
(*  Part III: Observable Framework  (~7 lemmas)                       *)
(* ================================================================== *)

(** A lattice observable: a function from coupling parameters to Q *)
Record LatticeObservable := mkLatObs {
  lo_name : nat;
  lo_compute : Q -> nat -> Q
}.

(** String tension as an observable *)
Definition sigma_compute (beta : Q) (order : nat) : Q :=
  string_tension beta order.

Definition sigma_observable : LatticeObservable :=
  mkLatObs 0 sigma_compute.

(** σ is nonneg at β=1 *)
Lemma sigma_compute_nonneg_beta1 : forall order,
  0 <= sigma_compute 1 order.
Proof.
  intros order. unfold sigma_compute. exact (sigma_nonneg order).
Qed.

(** The observable value at β=1, order 1: gap/t₀ = 289/336 *)
Lemma sigma_obs_beta1_order1 :
  lo_compute sigma_observable 1 1 == 289 # 336.
Proof.
  simpl. unfold sigma_compute. exact sigma_order_1.
Qed.

(** The observable process for fixed β *)
Definition obs_process (obs : LatticeObservable) (beta : Q) : RealProcess :=
  fun N => lo_compute obs beta (S N).

(** Observable process for σ at β=1 is sigma_process *)
Lemma sigma_obs_is_sigma_process : forall n,
  obs_process sigma_observable 1 n == sigma_process n.
Proof.
  intros n. simpl. unfold sigma_compute. reflexivity.
Qed.

(** ★ The observable IS a process under P4 *)
Theorem observable_is_process :
  is_Cauchy (obs_process sigma_observable 1).
Proof.
  intros eps Heps.
  destruct (sigma_cauchy eps Heps) as [N HN].
  exists N. intros m n Hm Hn.
  specialize (HN m n Hm Hn).
  unfold obs_process, sigma_observable, lo_compute, sigma_compute in *.
  exact HN.
Qed.

(* ================================================================== *)
(*  Part IV: Summary Theorems                                         *)
(* ================================================================== *)

(** ★ W8 resolved: string tension computed from transfer matrix
    UPDATED STATUS with physical σ = −ln(I₁/I₀):
      Character σ(β=1, M=0, order 1) = 289/336 ≈ 0.860 (includes degeneracy)
      Physical  σ(β=1, M=1, order 1) = 11/20  ≈ 0.550
      Physical  σ(β=1, M=1, exact)   = ln(20/9) ≈ 0.799 → 1% off exact 0.807
      Physical  σ(β=2, M=2, exact)   = ln(27/19) ≈ 0.352 → 2% off exact 0.360
    Proved below: the first number is positive. Confinement remains a horizon. *)
Theorem string_tension_order1_pos :
  0 < string_tension 1 1.
Proof. exact sigma_order_1_positive. Qed.

(** ★ Physical σ gives better accuracy than character σ *)
Theorem w8_physical_sigma :
  (* Physical sigma at beta=1 M=1: 11/20 ~ 0.550 (order 1) *)
  (* Full: ln(20/9) ~ 0.799, exact 0.807 -> 1% accuracy *)
  0 < sigma_phys 1 1 1 /\ sigma_phys 1 1 1 < string_tension 1 1.
Proof.
  split.
  - rewrite sigma_phys_b1_M1_order1. lra.
  - exact phys_lt_char_b1.
Qed.

Theorem gap_ratio_289_336_pos :
  (* neg_ln_taylor: rational −ln(1−x) to any order *)
  (* string_tension: σa² = −ln(1 − gap/t₀), exact Q at each order *)
  (* Uses gap/t₀ = 289/336 at β=1 (since t₀ = 7/8 ≠ 1) *)
  (* sigma_process: Cauchy, increasing, converges *)
  (* neg_ln_taylor_alias: here another name for neg_ln_taylor *)
  (* The number below is gap/t₀ at β=1, M=0; sigma_phys is a different quantity *)
  0 < 289#336.
Proof. vm_compute. reflexivity. Qed.
