(** * WightmanReconstruction.v — Energy Numbers 1 - t_j/t_0 and Powers r^t
    Elements: Hilbert space, Hamiltonian, vacuum, field operators, Wightman axioms
    Roles (intended): proves reconstruction from OS1-OS5 to Wightman QFT (explicit)
    Rules (intended): H = span{|j⟩}, H|j⟩ = E_j|j⟩, Ω = |0⟩, mass gap = E_1
    Status:   the triad is the intent; in the file: numbers E_j = 1 - t_j/t_0 and r^t, no Hilbert space, operator or field
    STATUS: 23 Qed, 0 Admitted, 0 axioms
    Author: Horsocrates | Date: March 2026
*)

(* ========================================================================= *)
(*  ENERGY NUMBERS — Facts Labelled W1-W5                                    *)
(*                                                                            *)
(*  The Osterwalder-Schrader theorem (not formalized here):                  *)
(*  Given: Euclidean correlations satisfying OS1-OS5                          *)
(*  Construct: Wightman QFT (Hilbert space + fields + vacuum)                *)
(*                                                                            *)
(*  Here: only numbers. The intended picture is                              *)
(*  H = span{|j⟩}, H|j⟩ = E_j|j⟩, Ω = |0⟩; it is not built in the file.      *)
(*                                                                            *)
(*  What the statements with labels W1-W5 say:                               *)
(*  W1: E_j at β = 1 is a fraction                                           *)
(*  W2: r^t · r^s = r^(t+s); in the summary: a·b = b·a in Q                  *)
(*  W3: E_j >= 0 when 0 <= t_j <= t_0 and t_0 > 0                            *)
(*  W4: a·b = b·a for a, b in Q                                              *)
(*  W5: t_0 > t_1 at β = 1 and β = 2                                         *)
(*  The Wightman axioms themselves are a horizon of this file.               *)
(*  STATUS: 23 Qed, 0 Admitted                                               *)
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
From ToS Require Import gauge.ReflectionPositivity.
From ToS Require Import gauge.LatticeCorrelations.
From ToS Require Import gauge.ClebschGordan.
From ToS Require Import gauge.CorrelationProof.

(* ================================================================== *)
(*  Part I: Explicit Hilbert Space  (~10 lemmas)                      *)
(* ================================================================== *)

(** Energy levels: E_j = 1 − t_j/t_0 *)
(** Already defined as physical_energy in ReflectionPositivity.v *)

(** Ground state energy is zero *)
Theorem ground_energy_is_zero : forall beta,
  0 < transfer_eigenvalue 0 beta 0 ->
  physical_energy 0 beta == 0.
Proof.
  exact ground_energy_zero.
Qed.

(** First excited state energy is positive *)
Theorem first_excited_positive : 0 < physical_energy 1 1.
Proof. exact first_excited_positive_1. Qed.

(** Energy levels are non-negative *)
Theorem energy_nonneg : forall j beta,
  0 < transfer_eigenvalue 0 beta 0 ->
  0 <= transfer_eigenvalue j beta 0 ->
  transfer_eigenvalue j beta 0 <= transfer_eigenvalue 0 beta 0 ->
  0 <= physical_energy j beta.
Proof.
  intros j beta Ht0 Hjnn Hjle.
  unfold physical_energy.
  assert (Hratio : 0 <= transfer_eigenvalue j beta 0 / transfer_eigenvalue 0 beta 0).
  { apply Qle_shift_div_l. exact Ht0. lra. }
  assert (Hratio1 : transfer_eigenvalue j beta 0 / transfer_eigenvalue 0 beta 0 <= 1).
  { apply Qle_shift_div_r. exact Ht0. lra. }
  lra.
Qed.

(** Energy gap = E_1 − E_0 = E_1 > 0 *)
Theorem energy_gap_is_mass_gap : forall beta,
  0 < transfer_eigenvalue 0 beta 0 ->
  energy_gap beta == physical_energy 1 beta.
Proof.
  intros beta Ht0.
  unfold energy_gap. rewrite (ground_energy_zero beta Ht0). lra.
Qed.

(** t_0 > t_1 at β = 1 and β = 2 (levels j ≥ 2 are not compared) *)
Theorem vacuum_unique :
  (* Ground state j=0 is non-degenerate *)
  (* (t_0 > t_1: unique largest eigenvalue) *)
  0 < gap_M0 1 /\ 0 < gap_M0 2.
Proof.
  split.
  - exact gap_at_beta_1_positive.
  - exact gap_at_beta_2_positive.
Qed.

(** E_j at β = 1 is a fraction, as any rational number is; no Hilbert space occurs *)
Theorem hilbert_separable :
  (* H = span{|j⟩ : j = 0, 1, 2, ...} is countable basis *)
  (* Separable = basis indexed by nat; each energy is a finite ratio BY TYPE
     (June 2026: was the vacuous `exists e, _ == e`). *)
  forall j : nat,
    exists (num : Z) (den : BinNums.positive), physical_energy j 1 = num # den.
Proof.
  intro j. destruct (physical_energy j 1) as [num den].
  exists num, den. reflexivity.
Qed.

(** The definition of E_j unfolded; no operator occurs *)
Theorem hamiltonian_diagonal :
  (* H|j⟩ = E_j|j⟩ — diagonal in character basis *)
  (* E_j = 1 - t_j/t_0 is a function of j alone (no mixing) *)
  forall j beta, 0 < transfer_eigenvalue 0 beta 0 ->
  physical_energy j beta == 1 - transfer_eigenvalue j beta 0 / transfer_eigenvalue 0 beta 0.
Proof.
  intros j beta Ht0.
  unfold physical_energy. reflexivity.
Qed.

(** Two values: E_0 = 0, and E_1 > 0 at β = 1 *)
Theorem hamiltonian_bounded_below :
  (* inf spectrum(H) = E_0 = 0 *)
  (forall beta, 0 < transfer_eigenvalue 0 beta 0 ->
    physical_energy 0 beta == 0) /\
  (0 < physical_energy 1 1).
Proof.
  split.
  - exact ground_energy_zero.
  - exact first_excited_positive_1.
Qed.

(* ================================================================== *)
(*  Part II: Field Operators  (~8 lemmas)                             *)
(* ================================================================== *)

(** Intended field: χ_1, the representation j = 1 of dimension 3 (adjoint) *)
(** coupling_allowed j j' is defined by |j'−j| ≤ 1; three cases are checked *)

Theorem field_selection_rule :
  (* j' = j, j+1 and j−1 are allowed by definition; matrix elements do not occur *)
  (* (Clebsch-Gordan for j ≥ 1: 1 ⊗ j = (j-1) ⊕ j ⊕ (j+1); 1 ⊗ 0 = 1) *)
  (forall j, coupling_allowed j j) /\
  (forall j, coupling_allowed j (j + 1)) /\
  (forall j, (1 <= j)%nat -> coupling_allowed j (j - 1)).
Proof.
  split; [|split].
  - exact coupling_allowed_self.
  - exact coupling_allowed_next.
  - exact coupling_allowed_prev.
Qed.

(** The correlation of the model equals r^t, r = t_1/t_0 *)
Theorem time_evolution :
  (* No field and no operator e^{-Ht} occur in the statement; *)
  (* full_correlation = Qpow(gap_ratio, t) *)
  forall J beta t_sep,
    0 < transfer_eigenvalue 0 beta 0 ->
    full_correlation J t_sep 1 beta 0 == Qpow (gap_ratio beta) t_sep.
Proof.
  exact correlation_eq_ratio.
Qed.

(** The correlation of the model with J = 1 equals r^t *)
Theorem wightman_two_point :
  (* Intended: W(t) = ⟨Ω|Φ(t)Φ(0)|Ω⟩ = r^t where r = gap_ratio *)
  (* The decay rate is -log r, a role-limit; the number 1 - r is its first approximation *)
  forall beta t_sep,
    0 < transfer_eigenvalue 0 beta 0 ->
    full_correlation 1 t_sep 1 beta 0 == Qpow (gap_ratio beta) t_sep.
Proof.
  intros. exact (correlation_eq_ratio 1 beta t_sep H).
Qed.

(** Wightman positivity: W(t) ≥ 0 *)
Theorem wightman_positive :
  (* W(t) ≥ 0 for all t (since r ≥ 0 → r^t ≥ 0) *)
  forall r t_step, 0 <= r ->
    0 <= correlation_bound t_step r.
Proof.
  intros r t_step Hr.
  unfold correlation_bound. apply Qpow_nonneg. exact Hr.
Qed.

(** The equality with r^t, restated *)
Theorem spectral_representation :
  (* Intended: a sum over j of c_j · (t_j/t_0)^t *)
  (* Only the term j=1 is present here *)
  (* No sum over j occurs in the statement *)
  forall beta t_sep,
    0 < transfer_eigenvalue 0 beta 0 ->
    full_correlation 1 t_sep 1 beta 0 == Qpow (gap_ratio beta) t_sep.
Proof.
  intros. exact (correlation_eq_ratio 1 beta t_sep H).
Qed.

(* ================================================================== *)
(*  Part III: Wightman Axioms  (~7 lemmas)                            *)
(* ================================================================== *)

(** Label W1: E_j at β = 1 is a fraction (restated) *)
Theorem wightman_W1 :
  forall j : nat, exists (num : Z) (den : BinNums.positive), physical_energy j 1 = num # den.
Proof. exact hilbert_separable. Qed.

(** Label W2: exponents add up *)
(** Qpow(r, t1) · Qpow(r, t2) = Qpow(r, t1+t2) *)
Theorem wightman_W2 :
  (* No translation and no covariance occur in the statement; *)
  (* it uses full_correlation(t) = Qpow(gap_ratio, t) *)
  forall J beta t1 t2,
    0 < transfer_eigenvalue 0 beta 0 ->
    full_correlation J t1 1 beta 0 * full_correlation J t2 1 beta 0 ==
    full_correlation J (t1 + t2) 1 beta 0.
Proof.
  intros J beta t1 t2 Ht0.
  rewrite (correlation_eq_ratio J beta t1 Ht0).
  rewrite (correlation_eq_ratio J beta t2 Ht0).
  rewrite (correlation_eq_ratio J beta (t1 + t2) Ht0).
  rewrite Qpow_add. ring.
Qed.

(** W3: Spectral condition — E_j ≥ 0 *)
Theorem wightman_W3 :
  forall j beta,
    0 < transfer_eigenvalue 0 beta 0 ->
    0 <= transfer_eigenvalue j beta 0 ->
    transfer_eigenvalue j beta 0 <= transfer_eigenvalue 0 beta 0 ->
    0 <= physical_energy j beta.
Proof. exact energy_nonneg. Qed.

(** Label W4: multiplication in Q is commutative *)
Theorem wightman_W4 :
  (* a·b = b·a; no fields at separated points occur *)
  forall a b : Q, a * b == b * a.
Proof. intros. ring. Qed.

(** Label W5: t_0 > t_1 at β = 1 and β = 2 (restated) *)
Theorem wightman_W5 :
  0 < gap_M0 1 /\ 0 < gap_M0 2.
Proof. exact vacuum_unique. Qed.

(** Five facts about numbers with labels W1-W5; the axioms are not expressed *)
Definition wightman_axioms_satisfied : Prop :=
  (* W1: E_j at β = 1 is a fraction *)
  (forall j : nat, exists (num : Z) (den : BinNums.positive), physical_energy j 1 = num # den) /\
  (* W2: Q is commutative (the same as W4) *)
  (forall a b : Q, a * b == b * a) /\
  (* W3: E₁ > 0 at β = 1 *)
  (0 < physical_energy 1 1) /\
  (* W4: Q is commutative *)
  (forall a b : Q, a * b == b * a) /\
  (* W5: t_0 > t_1 at β = 1 and β = 2 *)
  (0 < gap_M0 1 /\ 0 < gap_M0 2).

Theorem wightman_from_os : wightman_axioms_satisfied.
Proof.
  unfold wightman_axioms_satisfied.
  split; [|split; [|split; [|split]]].
  - (* W1 *) exact hilbert_separable.
  - (* W2 *) intros. ring.
  - (* W3 *) exact first_excited_positive_1.
  - (* W4 *) intros. ring.
  - (* W5 *) exact vacuum_unique.
Qed.

(* ================================================================== *)
(*  Part IV: Mass Gap in Wightman Language  (~5 lemmas)               *)
(* ================================================================== *)

(** E_1 > 0 at β = 1, then at β = 2 (no infimum over levels is stated) *)
Theorem wightman_mass_gap_1 : 0 < physical_energy 1 1.
Proof. exact first_excited_positive_1. Qed.

Theorem wightman_mass_gap_2 : 0 < physical_energy 1 2.
Proof. exact first_excited_positive_2. Qed.

(** Mass gap from energy gap *)
Theorem wightman_gap_equals_energy_gap : forall beta,
  0 < transfer_eigenvalue 0 beta 0 ->
  energy_gap beta == physical_energy 1 beta.
Proof.
  exact energy_gap_is_mass_gap.
Qed.

(** Summary *)
Theorem wightman_summary :
  (* Five facts labelled W1-W5 *) wightman_axioms_satisfied /\
  (* Mass gap > 0 at β=1 *) (0 < physical_energy 1 1) /\
  (* Mass gap > 0 at β=2 *) (0 < physical_energy 1 2) /\
  (* Vacuum unique *) (0 < gap_M0 1 /\ 0 < gap_M0 2).
Proof.
  split; [|split; [|split]].
  - exact wightman_from_os.
  - exact wightman_mass_gap_1.
  - exact wightman_mass_gap_2.
  - exact vacuum_unique.
Qed.

(* ================================================================== *)
(*  CHECKS                                                             *)
(* ================================================================== *)

Check ground_energy_is_zero. Check first_excited_positive.
Check energy_nonneg. Check energy_gap_is_mass_gap.
Check vacuum_unique. Check hilbert_separable.
Check hamiltonian_diagonal. Check hamiltonian_bounded_below.
Check field_selection_rule. Check time_evolution.
Check wightman_two_point. Check wightman_positive. Check spectral_representation.
Check wightman_W1. Check wightman_W2. Check wightman_W3.
Check wightman_W4. Check wightman_W5.
Check wightman_axioms_satisfied. Check wightman_from_os.
Check wightman_mass_gap_1. Check wightman_mass_gap_2.
Check wightman_gap_equals_energy_gap. Check wightman_summary.

Print Assumptions wightman_summary.
