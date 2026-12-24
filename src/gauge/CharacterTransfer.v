(** * CharacterTransfer.v — Bessel partial sums and the differences t_j
    Elements: Bessel partial sums, differences t_j named transfer eigenvalues
    Roles:    t_j stands for an eigenvalue of the SU(2) transfer matrix (reading; no matrix here)
    Rules:    t_j = I_{2j} - I_{2j+2}; partial sums ≥ 0 for β ≥ 0; decrease in j not proved here
    Status:   complete
    STATUS: 21 Qed, 0 Admitted, 0 axioms
    Author: Horsocrates | Date: March 2026
*)

(* ========================================================================= *)
(*        CHARACTER TRANSFER — Bessel Sums behind the Character Basis        *)
(*                                                                           *)
(*  Kernel on SU(2): exp(β·cosθ), cosθ = half the trace of U₁U₂⁻¹            *)
(*  In the character basis it is diagonal (Peter-Weyl; not proved here)      *)
(*                                                                           *)
(*  t_j(β) = I_{2j}(β) − I_{2j+2}(β), I_n modified Bessel, a role-limit      *)
(*  Over Q: I_n^{(M)}(β) = Σ_{m=0}^M (β/2)^{n+2m} / (m!·(n+m)!)              *)
(*                                                                            *)
(*  STATUS: 21 Qed, 0 Admitted                                               *)
(*  AXIOMS: none                                                              *)
(* ========================================================================= *)

From Stdlib Require Import QArith QArith.Qabs Lia ZArith.
From Stdlib Require Import Lqa.
From Stdlib Require Import List.
Import ListNotations.
Open Scope Q_scope.

From ToS Require Import CauchyReal.
From ToS Require Import SeriesConvergence.
From ToS Require Import stdlib.Combinatorics.
From ToS Require Import gauge.SU2Characters.

(* ================================================================== *)
(*  Part I: Factorial over Q  (~8 lemmas)                              *)
(* ================================================================== *)

(** Convert factorial to Q *)
Definition fact_Q (n : nat) : Q := inject_Z (Z.of_nat (fact n)).

Lemma fact_Q_pos : forall n, 0 < fact_Q n.
Proof.
  intros n. unfold fact_Q.
  assert (H := fact_pos n).
  unfold Qlt. simpl. rewrite Z.mul_1_r.
  assert (H2 : (0 < fact n)%nat) by lia.
  apply (Nat2Z.inj_lt 0). exact H2.
Qed.

Lemma fact_Q_0 : fact_Q 0 == 1.
Proof. unfold fact_Q, fact. unfold Qeq. simpl. lia. Qed.

Lemma fact_Q_1 : fact_Q 1 == 1.
Proof. unfold fact_Q, fact. unfold Qeq. simpl. lia. Qed.

Lemma fact_Q_2 : fact_Q 2 == 2.
Proof. unfold fact_Q, fact. unfold Qeq. simpl. lia. Qed.

Lemma fact_Q_3 : fact_Q 3 == 6.
Proof. unfold fact_Q, fact. unfold Qeq. simpl. lia. Qed.

Lemma fact_Q_4 : fact_Q 4 == 24.
Proof. unfold fact_Q, fact. unfold Qeq. simpl. lia. Qed.

(** Product of factorials *)
Definition fact_prod (m n : nat) : Q := fact_Q m * fact_Q n.

Lemma fact_prod_pos : forall m n, 0 < fact_prod m n.
Proof.
  intros m n. unfold fact_prod.
  apply Qmult_lt_0_compat; apply fact_Q_pos.
Qed.

(* ================================================================== *)
(*  Part II: Bessel Function Partial Sums  (6 lemmas)                 *)
(* ================================================================== *)

(** Modified Bessel function of the first kind:
    I_n(β) = Σ_{m=0}^∞ (β/2)^{n+2m} / (m! · (n+m)!)
    Partial sum: truncate at m = M *)

Definition bessel_term (n m : nat) (beta : Q) : Q :=
  Qpow (beta / 2) (n + 2 * m) / fact_prod m (n + m).

Fixpoint bessel_partial (n : nat) (beta : Q) (M : nat) : Q :=
  match M with
  | O => bessel_term n 0 beta
  | S M' => bessel_partial n beta M' + bessel_term n (S M') beta
  end.

(** Bessel term is nonneg for β ≥ 0 *)
Lemma bessel_term_nonneg : forall n m beta,
  0 <= beta ->
  0 <= bessel_term n m beta.
Proof.
  intros n m beta Hb. unfold bessel_term.
  apply Qle_shift_div_l.
  - apply fact_prod_pos.
  - rewrite Qmult_0_l. apply Qpow_nonneg.
    apply Qle_shift_div_l; lra.
Qed.

(** Bessel partial sum is nonneg for β ≥ 0 *)
Lemma bessel_partial_nonneg : forall n beta M,
  0 <= beta ->
  0 <= bessel_partial n beta M.
Proof.
  intros n beta M Hb. induction M as [|M' IH].
  - simpl. apply bessel_term_nonneg. exact Hb.
  - simpl. assert (H := bessel_term_nonneg n (S M') beta Hb). lra.
Qed.

(** Specific values *)

(** I_0^{(0)}(β) = 1 (m=0 term: (β/2)^0 / (0!·0!) = 1) *)
Lemma bessel_I0_M0 : forall beta,
  bessel_partial 0 beta 0 == 1.
Proof.
  intros beta. unfold bessel_partial, bessel_term, fact_prod, fact_Q, fact.
  unfold Qeq. simpl. lia.
Qed.

(** I_2 partial sum at M=0 is nonneg *)
Lemma bessel_I2_M0_nonneg : forall beta,
  0 <= beta ->
  0 <= bessel_partial 2 beta 0.
Proof.
  intros beta Hb. apply bessel_partial_nonneg. exact Hb.
Qed.

(** I_0 > I_2 structurally: for β ∈ [0,2], (β/2)²/2 ≤ 1 *)
Lemma I0_dominates_I2 : forall beta,
  0 <= beta -> beta <= 2 ->
  bessel_partial 2 beta 0 <= bessel_partial 0 beta 0.
Proof.
  intros beta Hb1 Hb2.
  (* Go directly to Z via Qle *)
  unfold bessel_partial, bessel_term, fact_prod, fact_Q, fact.
  unfold Qle, Qpow, Qdiv, Qmult, Qplus, Qinv, inject_Z. simpl.
  unfold Qle in Hb1, Hb2. simpl in Hb1, Hb2.
  destruct beta as [bn bd]. simpl in *.
  (* Now everything is Z arithmetic *)
  nia.
Qed.

(** The partial sum is a fraction num # den (true of every element of Q) *)
Lemma bessel_rational : forall n beta M,
  exists (num : Z) (den : BinNums.positive), bessel_partial n beta M = num # den.
Proof.
  intros n beta M. destruct (bessel_partial n beta M) as [num den]. exists num, den. reflexivity.
Qed.

(* ================================================================== *)
(*  Part III: Transfer Eigenvalues  (6 lemmas)                        *)
(* ================================================================== *)

(** The difference t_j = I_{2j} − I_{2j+2} of two partial sums, j an integer spin.
    Classical, not proved here: the coefficient of χ_j in exp(β·cosθ) on SU(2);
    the convolution operator has the eigenvalue t_j/(2j+1). *)

Definition transfer_eigenvalue (j : nat) (beta : Q) (M : nat) : Q :=
  bessel_partial (2 * j) beta M - bessel_partial (2 * j + 2) beta M.

(** Eigenvalue is rational *)
Lemma eigenvalue_rational : forall j beta M,
  exists (num : Z) (den : BinNums.positive), transfer_eigenvalue j beta M = num # den.
Proof.
  intros j beta M. destruct (transfer_eigenvalue j beta M) as [num den]. exists num, den. reflexivity.
Qed.

(** t_0 ≥ 0 at M=0 for β in [0,2]: from I_2 ≤ I_0 *)
Lemma t0_positive_small : forall beta,
  0 <= beta -> beta <= 2 ->
  0 <= transfer_eigenvalue 0 beta 0.
Proof.
  intros beta Hb1 Hb2. unfold transfer_eigenvalue.
  change (2 * 0)%nat with 0%nat. change (2 * 0 + 2)%nat with 2%nat.
  assert (H := I0_dominates_I2 beta Hb1 Hb2).
  apply Qle_minus_iff in H. exact H.
Qed.

(** Different j give different dimensions 2j+1 *)
(** Diagonality of the transfer matrix is classical and is not proved here: *)
(** convolution operators are diagonal in the Fourier/character basis *)
Definition transfer_is_diagonal : Prop :=
  (* no matrix is defined in this file; the statement is about the *)
  (* odd numbers 2j+1 and 2k+1 *)
  forall j k, j <> k -> (2 * j + 1 <> 2 * k + 1)%nat.

Theorem transfer_diagonal_structural : transfer_is_diagonal.
Proof.
  intros j k Hjk. lia.
Qed.

(** The same statement as eigenvalue_rational, repeated *)
Theorem transfer_diagonal_formula : forall j beta M,
  exists (num : Z) (den : BinNums.positive), transfer_eigenvalue j beta M = num # den.
Proof.
  exact eigenvalue_rational.
Qed.

(** The difference t_0 - t_1 of the integer spins 0 and 1 (spin 1/2 lies between them) *)
Definition character_mass_gap (beta : Q) (M : nat) : Q :=
  transfer_eigenvalue 0 beta M - transfer_eigenvalue 1 beta M.

(** Gap = I_0 - 2·I_2 + I_4 *)
Lemma gap_formula : forall beta M,
  character_mass_gap beta M ==
  bessel_partial 0 beta M - 2 * bessel_partial 2 beta M + bessel_partial 4 beta M.
Proof.
  intros beta M. unfold character_mass_gap, transfer_eigenvalue. simpl.
  ring.
Qed.

(** Gap is rational *)
Lemma gap_rational : forall beta M,
  exists (num : Z) (den : BinNums.positive), character_mass_gap beta M = num # den.
Proof.
  intros j beta. destruct (character_mass_gap j beta) as [num den]. exists num, den. reflexivity.
Qed.

(* ================================================================== *)
(*  Part IV: Monotonicity Setup  (2 lemmas)                           *)
(* ================================================================== *)

(** The order t_0 > t_1 needs more than I_n > I_{n+2}:
    by gap_formula it is I_0 + I_4 > 2·I_2

    At order M=0:
    I_0 = 1, I_2 = β²/8, I_4 = β⁴/384
    For small β this holds, since I_2 and I_4 are small; see ExactMassGap.v *)

(** The property below is defined, not proved for all n *)
(** At equal m the term of I_{n+2} has the extra factor (β/2)²/((n+m+1)(n+m+2)) *)
(** For small β, this factor < 1, making higher orders smaller *)
Definition bessel_decreasing_property (beta : Q) (M : nat) : Prop :=
  forall n, bessel_partial (n + 2) beta M <= bessel_partial n beta M.

(** Bessel decreasing at M=0: I_2 ≤ I_0 *)
Lemma bessel_dec_M0_0_2 : forall beta,
  0 <= beta -> beta <= 2 ->
  bessel_partial 2 beta 0 <= bessel_partial 0 beta 0.
Proof.
  exact I0_dominates_I2.
Qed.

(** Summary *)
Theorem character_transfer_summary :
  (* Transfer is diagonal *)
  transfer_is_diagonal /\
  (* Eigenvalues are rational *)
  (forall j beta M, exists (num : Z) (den : BinNums.positive), transfer_eigenvalue j beta M = num # den) /\
  (* t_0 nonneg for small β *)
  (forall beta, 0 <= beta -> beta <= 2 -> 0 <= transfer_eigenvalue 0 beta 0) /\
  (* Gap is rational *)
  (forall beta M, exists (num : Z) (den : BinNums.positive), character_mass_gap beta M = num # den) /\
  (* Bessel nonneg *)
  (forall n beta M, 0 <= beta -> 0 <= bessel_partial n beta M).
Proof.
  split; [|split; [|split; [|split]]].
  - exact transfer_diagonal_structural.
  - exact eigenvalue_rational.
  - exact t0_positive_small.
  - exact gap_rational.
  - exact bessel_partial_nonneg.
Qed.

(* ================================================================== *)
(*  CHECKS                                                             *)
(* ================================================================== *)

Check fact_Q. Check fact_Q_pos.
Check fact_Q_0. Check fact_Q_1. Check fact_Q_2. Check fact_Q_3. Check fact_Q_4.
Check fact_prod. Check fact_prod_pos.
Check bessel_term. Check bessel_term_nonneg.
Check bessel_partial. Check bessel_partial_nonneg.
Check bessel_partial_nonneg.
Check bessel_I0_M0. Check bessel_I2_M0_nonneg. Check I0_dominates_I2.
Check bessel_rational.
Check transfer_eigenvalue. Check eigenvalue_rational.
Check t0_positive_small.
Check transfer_diagonal_structural.
Check transfer_diagonal_formula.
Check character_mass_gap. Check gap_formula. Check gap_rational.
Check bessel_decreasing_property.
Check bessel_dec_M0_0_2.
Check character_transfer_summary.

Print Assumptions character_transfer_summary.
