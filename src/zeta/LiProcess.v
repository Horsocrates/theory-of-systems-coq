(** * LiProcess.v — Li Coefficients at Each Galerkin Level
    Elements: finite lists of rational pairs (β, γ), sums over such a list
    Roles:    a pair contributes 1 − |1−1/ρ|^{2n}, where ρ = β + iγ
    Rules:    if every β = 1/2, the sum is ≥ 0; zeros of ζ_K are not formalized
    Status:   complete
    STATUS: 22 Qed, 0 Admitted, 0 axioms
    Author: Horsocrates | Date: March 2026
*)

(* ========================================================================= *)
(*        LI PROCESS — Li Coefficients at Each Galerkin Level                 *)
(*                                                                            *)
(*  Input: any finite list of rational pairs (β_j, γ_j), ρ_j = β_j + iγ_j  *)
(*  Value of li_process:                                                      *)
(*    Σ_{j=1}^{m} [1 − |1−1/ρ_j|^{2n}]                                  *)
(*                                                                            *)
(*  This is a FINITE sum of COMPUTABLE terms.                                *)
(*  The value is a rational number.                                         *)
(*                                                                            *)
(*  Li's coefficient has a different term, 1 − (1 − 1/ρ)^n. The zeros of    *)
(*  the partial sums ζ_K and RH do not occur in the statements.             *)
(*                                                                            *)
(*  STATUS: 22 Qed, 0 Admitted                                               *)
(*  AXIOMS: none                                                              *)
(* ========================================================================= *)

From Stdlib Require Import QArith.QArith.
From Stdlib Require Import QArith.Qabs.
From Stdlib Require Import micromega.Lqa.
From Stdlib Require Import micromega.Lia.
From Stdlib Require Import Lists.List.
Import ListNotations.

From ToS Require Import CauchyReal.
From ToS Require Import SeriesConvergence.
From ToS Require Import zeta.ZetaProcess.
From ToS Require Import zeta.ComplexZeta.
From ToS Require Import zeta.ExplicitFormula.
From ToS Require Import zeta.LiCoefficients.
From ToS Require Import zeta.ZeroCountingProcess.
From ToS Require Import zeta.PartialSumZeros.

Open Scope Q_scope.

(* ================================================================== *)
(*  Part I: Process Definition  (~12 lemmas)                          *)
(* ================================================================== *)

(** Sum over an arbitrary finite list of pairs (β_j, γ_j): *)
(** li_process n = Σ_j li_contribution_bound n β_j γ_j *)

Definition li_process (n : nat) (zeros : list (Q * Q)) : Q :=
  fold_left (fun acc bg =>
    acc + li_contribution_bound n (fst bg) (snd bg)
  ) zeros 0.

(** Empty zero list gives 0 *)
Lemma li_process_nil : forall n, li_process n [] == 0.
Proof. intros n. unfold li_process. simpl. lra. Qed.

(** Single zero contribution *)
Lemma li_process_single : forall n beta gamma,
  li_process n [(beta, gamma)] == li_contribution_bound n beta gamma.
Proof.
  intros n beta gamma. unfold li_process. simpl. lra.
Qed.

(** At each K: li_process is a specific rational number *)
Lemma li_process_rational : forall n zeros,
  exists (num : Z) (den : BinNums.positive), li_process n zeros = num # den.
Proof.
  intros n zeros. destruct (li_process n zeros) as [num den]. exists num, den. reflexivity.
Qed.

(** li_process at n=0 is always 0 (since each contribution is 0 at n=0) *)
Lemma li_process_at_0 : forall zeros,
  li_process 0 zeros == 0.
Proof.
  intros zeros. unfold li_process.
  assert (Hgen : forall init,
    fold_left (fun acc bg =>
      acc + li_contribution_bound 0 (fst bg) (snd bg)
    ) zeros init == init).
  { induction zeros as [|z zs IH]; intros init.
    - simpl. lra.
    - simpl. rewrite IH. rewrite li_bound_at_0. lra. }
  apply Hgen.
Qed.

(** Adding an on-line zero doesn't change the sum *)
Lemma li_process_add_on_line : forall n gamma zeros,
  li_process n (zeros ++ [((1#2), gamma)]) ==
  li_process n zeros.
Proof.
  intros n gamma zeros. unfold li_process.
  rewrite fold_left_app. simpl.
  assert (H := li_bound_on_line n gamma). lra.
Qed.

(** fold_left preserves nonnegativity for on-line zeros *)
Lemma fold_left_on_line_nonneg : forall n zeros init,
  0 <= init ->
  Forall (fun bg => fst bg == (1#2)) zeros ->
  0 <= fold_left (fun acc bg =>
    acc + li_contribution_bound n (fst bg) (snd bg)
  ) zeros init.
Proof.
  intros n zeros init Hinit Hall.
  revert init Hinit Hall.
  induction zeros as [|z zs IH]; intros init Hinit Hall.
  - simpl. exact Hinit.
  - simpl. apply IH.
    + assert (Hfst : fst z == (1#2)).
      { inversion Hall; assumption. }
      assert (Hcont := li_on_line_nonneg n (fst z) (snd z) Hfst).
      lra.
    + inversion Hall; assumption.
Qed.

(** If all zeros on line: li_process ≥ 0 *)
Theorem li_nonneg_if_on_line : forall n zeros,
  Forall (fun bg => fst bg == (1#2)) zeros ->
  0 <= li_process n zeros.
Proof.
  intros n zeros Hall. unfold li_process.
  apply fold_left_on_line_nonneg; [lra | exact Hall].
Qed.

(* ================================================================== *)
(*  Part II: Parallel with Yang-Mills  (~10 lemmas)                   *)
(* ================================================================== *)

(** Yang-Mills (analogy only):  Riemann (analogy only):
    T_K = transfer matrix        ζ_K = partial sum
    eigenvalues {λ_i^K}          zeros {ρ_j^K}
    gap = λ_0 − λ_1             Li coeff λ_n
    gap > 0 at each K?           λ_n ≥ 0 at each K?
    Proved below: 0 < ζ_K(2)      Proved below: sum ≥ 0 if every β = 1/2 *)

(** For K=1: ζ_1(s) = 1, no zeros → λ_n^{(1)} = 0 ≥ 0 *)
Theorem small_K_li_nonneg_1 : forall n,
  0 <= li_process n [].
Proof.
  intros n. rewrite li_process_nil. lra.
Qed.

(** The parallel structure *)
Definition zeta2_partial_positive (K : nat) : Prop :=
  (* Stand-in for the gap: positivity of a partial sum of 1/n² *)
  0 < zeta_partial 2 K.  (* Proxy: ζ(2) > 0 *)

Definition li_process_nonneg (n : nat) (zeros : list (Q * Q)) : Prop :=
  (* Riemann: λ_n^{(K)} ≥ 0? *)
  0 <= li_process n zeros.

(** Partial sums of 1/n² are positive; no gap occurs in the statement *)
Lemma zeta2_partial_positive_holds : forall K, zeta2_partial_positive K.
Proof.
  intros K. unfold zeta2_partial_positive. apply zeta_partial_positive.
Qed.

(** RH check passes for on-line zeros *)
Lemma rh_check_on_line : forall n zeros,
  Forall (fun bg => fst bg == (1#2)) zeros ->
  li_process_nonneg n zeros.
Proof.
  intros n zeros Hall. unfold li_process_nonneg. apply li_nonneg_if_on_line. exact Hall.
Qed.

(** The partial sums of 1/n² are positive (June 2026: was the dressed-up
    `exists q, _ == q /\ 0 < q`, which is just positivity wrapped in a vacuous
    witness). Decidability and li_process_nonneg do not occur in the statement. *)
Lemma zeta2_partial_positive_direct : forall K,
  0 < zeta_partial 2 K.
Proof.
  intros K. apply zeta_partial_positive.
Qed.
(** The value of li_process is a rational number. Renamed 2026-12-05 from rh_decidable. *)
Lemma li_process_value_rational : forall n zeros,
  exists (num : Z) (den : BinNums.positive), li_process n zeros = num # den.
Proof.
  intros n zeros. exact (li_process_rational n zeros).
Qed.

(* ================================================================== *)
(*  Part III: Convergence Properties  (~10 lemmas)                    *)
(* ================================================================== *)

(** Process monotonicity: zeta partial sums grow *)
Lemma process_zeta_grows : forall k N,
  zeta_partial k N <= zeta_partial k (S N).
Proof.
  intros k N. apply zeta_partial_increasing.
Qed.

(** Process is bounded for k ≥ 2 *)
Lemma process_bounded : forall k N,
  (2 <= k)%nat -> zeta_partial k N <= 2.
Proof.
  intros k N Hk. apply zeta_partial_bounded. exact Hk.
Qed.

(** crude_zero_count K is defined as K, so the statement is K ≤ K *)
Lemma crude_zero_count_le_self : forall K,
  (crude_zero_count K <= K)%nat.
Proof.
  intros K. unfold crude_zero_count. lia.
Qed.

(** Process step: adding one more term *)
Lemma process_step_size : forall K,
  0 < zeta_term 1 (S K).
Proof.
  intros K. apply zeta_term_pos.
Qed.

(** Process step decreases *)
Lemma process_step_decreases : forall K,
  zeta_term 1 (S (S K)) <= zeta_term 1 (S K).
Proof.
  intros K. unfold zeta_term.
  apply Qinv_le_compat.
  - apply nat_power_Sn_pos.
  - unfold nat_power. simpl.
    unfold Qle. simpl. lia.
Qed.

(** Process convergence for k ≥ 2 *)
Lemma process_cauchy : forall k,
  (2 <= k)%nat -> is_cauchy (zeta_process k).
Proof.
  intros k Hk. apply zeta_process_cauchy. exact Hk.
Qed.

(* ================================================================== *)
(*  Part IV: P4 Perspective  (~8 lemmas)                              *)
(* ================================================================== *)

(** P4 PERSPECTIVE:
    Standard: "Is λ_n ≥ 0 for ALL n?" (requires completed infinity)
    P4: "Is λ_n^{(K)} ≥ 0 at every stage?" (process check)
    Each check is FINITE and COMPUTABLE
    Proved below: if every β = 1/2, the sum is ≥ 0. No conclusion about RH. *)

(** Partial sums of the zeta series are fractions; li_process does not occur *)
Theorem zeta_partial_is_fraction : forall n K,
  (1 <= n)%nat -> (1 <= K)%nat ->
  exists (num : Z) (den : BinNums.positive), zeta_partial n K = num # den.
Proof.
  intros n K _ _. destruct (zeta_partial n K) as [num den]. exists num, den. reflexivity.
Qed.

(** For every list with all β = 1/2 the sum is ≥ 0 *)
Definition li_process_nonneg_on_line : Prop :=
  forall n zeros,
    (1 <= n)%nat ->
    Forall (fun bg => fst bg == (1#2)) zeros ->
    0 <= li_process n zeros.

(** P4 Li criterion holds for on-line zeros *)
Theorem li_process_nonneg_on_line_holds : li_process_nonneg_on_line.
Proof.
  intros n zeros Hn Hall. apply li_nonneg_if_on_line. exact Hall.
Qed.

(** P4 determinism: same input → same output *)
Theorem p4_deterministic : forall n zeros q1 q2,
  li_process n zeros == q1 ->
  li_process n zeros == q2 ->
  q1 == q2.
Proof.
  intros n zeros q1 q2 H1 H2. lra.
Qed.

(** Summary theorem *)
Theorem li_process_summary :
  (* Process definition is computable *)
  (forall n zeros, exists (num : Z) (den : BinNums.positive), li_process n zeros = num # den) /\
  (* On-line zeros give nonneg Li *)
  (forall n zeros, Forall (fun bg => fst bg == (1#2)) zeros ->
    0 <= li_process n zeros) /\
  (* Partial sums of 1/n² are positive *)
  (forall K, 0 < zeta_partial 2 K) /\
  (* Process is Cauchy for k ≥ 2 *)
  (forall k, (2 <= k)%nat -> is_cauchy (zeta_process k)) /\
  (* P4 Li criterion *)
  li_process_nonneg_on_line /\
  (* K ≤ K, since crude_zero_count K is K *)
  (forall K, (crude_zero_count K <= K)%nat).
Proof.
  split; [|split; [|split; [|split; [|split]]]].
  - exact li_process_rational.
  - exact li_nonneg_if_on_line.
  - intros K. apply zeta_partial_positive.
  - exact process_cauchy.
  - exact li_process_nonneg_on_line_holds.
  - exact crude_zero_count_le_self.
Qed.

(* ================================================================== *)
(*  CHECKS                                                             *)
(* ================================================================== *)

Check li_process.
Check li_process_nil.
Check li_process_single.
Check li_process_rational.
Check li_process_at_0.
Check li_process_add_on_line.
Check fold_left_on_line_nonneg.
Check li_nonneg_if_on_line.
Check small_K_li_nonneg_1.
Check zeta2_partial_positive.
Check li_process_nonneg.
Check zeta2_partial_positive_holds.
Check rh_check_on_line.
Check zeta2_partial_positive_direct.
Check li_process_value_rational.
Check process_zeta_grows.
Check process_bounded.
Check crude_zero_count_le_self.
Check process_step_size.
Check process_step_decreases.
Check process_cauchy.
Check zeta_partial_is_fraction.
Check li_process_nonneg_on_line.
Check li_process_nonneg_on_line_holds.
Check p4_deterministic.
Check li_process_summary.

Print Assumptions li_process_summary.
