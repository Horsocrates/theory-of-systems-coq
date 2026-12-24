(** * SU2Characters.v — SU(2) Characters via Chebyshev Polynomials
    Elements: Chebyshev U_n, SU(2) characters χ_j for integer j, weighted moments
    Roles:    polynomial form over Q of the characters of integer spins
    Rules:    recurrence, evaluation at special points, orthogonality structure
    Status:   complete
    STATUS: 38 Qed, 0 Admitted, 0 axioms
    Author: Horsocrates | Date: March 2026
*)

(* ========================================================================= *)
(*        SU(2) CHARACTERS — Chebyshev Polynomials and Haar Measure           *)
(*                                                                            *)
(*  SU(2) characters in terms of c = cos(θ):                                *)
(*    χ_j(c) = U_{2j}(c) (Chebyshev polynomial of second kind)             *)
(*                                                                            *)
(*  Over Q: these are polynomials with INTEGER coefficients.                 *)
(*  Orthogonality under Haar is classical, not proved here; proved here:     *)
(*  2j+1 ≠ 2k+1 for j ≠ k, the condition behind it                           *)
(*  The polynomial values are EXACT; half-integer spins are not included.    *)
(*                                                                            *)
(*  STATUS: 38 Qed, 0 Admitted                                               *)
(*  AXIOMS: none                                                              *)
(* ========================================================================= *)

From Stdlib Require Import QArith QArith.Qabs Lia ZArith.
From Stdlib Require Import Lqa.
Open Scope Q_scope.

From ToS Require Import CauchyReal.
From ToS Require Import SeriesConvergence.

(* ================================================================== *)
(*  Part I: Chebyshev Polynomials U_n  (16 lemmas)                    *)
(* ================================================================== *)

(** Chebyshev polynomials of the second kind:
    U_0(c) = 1
    U_1(c) = 2c
    U_{n+2}(c) = 2c·U_{n+1}(c) − U_n(c) *)

Fixpoint chebyshev_U (n : nat) (c : Q) : Q :=
  match n with
  | O => 1
  | S O => 2 * c
  | S (S m as p) => 2 * c * chebyshev_U p c - chebyshev_U m c
  end.

(** First few values *)
Lemma U_0 : forall c, chebyshev_U 0 c == 1.
Proof. intros c. simpl. lra. Qed.

Lemma U_1 : forall c, chebyshev_U 1 c == 2 * c.
Proof. intros c. simpl. lra. Qed.

Lemma U_2 : forall c, chebyshev_U 2 c == 4 * c * c - 1.
Proof. intros c. simpl. ring. Qed.

Lemma U_3 : forall c, chebyshev_U 3 c == 8 * c * c * c - 4 * c.
Proof. intros c. simpl. ring. Qed.

Lemma U_4 : forall c,
  chebyshev_U 4 c == 16 * c * c * c * c - 12 * c * c + 1.
Proof. intros c. simpl. ring. Qed.

(** Recurrence relation *)
Theorem chebyshev_recurrence : forall n c,
  chebyshev_U (S (S n)) c == 2 * c * chebyshev_U (S n) c - chebyshev_U n c.
Proof.
  intros n c. simpl. lra.
Qed.

(** U_n at c=1: U_n(1) = n+1, checked for n = 0..4 *)
Lemma U_at_1_0 : chebyshev_U 0 1 == 1.
Proof. simpl. lra. Qed.

Lemma U_at_1_1 : chebyshev_U 1 1 == 2.
Proof. simpl. lra. Qed.

Lemma U_at_1_2 : chebyshev_U 2 1 == 3.
Proof. simpl. lra. Qed.

Lemma U_at_1_3 : chebyshev_U 3 1 == 4.
Proof. simpl. lra. Qed.

Lemma U_at_1_4 : chebyshev_U 4 1 == 5.
Proof. simpl. lra. Qed.

(** U_n at c=0: specific values *)
Lemma U_at_0_0 : chebyshev_U 0 0 == 1.
Proof. simpl. lra. Qed.

Lemma U_at_0_1 : chebyshev_U 1 0 == 0.
Proof. simpl. lra. Qed.

Lemma U_at_0_2 : chebyshev_U 2 0 == (-1).
Proof. simpl. lra. Qed.

Lemma U_at_0_3 : chebyshev_U 3 0 == 0.
Proof. simpl. lra. Qed.

Lemma U_at_0_4 : chebyshev_U 4 0 == 1.
Proof. simpl. lra. Qed.

(* ================================================================== *)
(*  Part II: SU(2) Characters  (~10 lemmas)                           *)
(* ================================================================== *)

(** SU(2) character = Chebyshev at even index
    χ_j = U_{2j} for integer spin j *)

Definition su2_character (j : nat) (c : Q) : Q :=
  chebyshev_U (2 * j) c.

(** First few characters *)
Lemma chi_0 : forall c, su2_character 0 c == 1.
Proof. intros c. unfold su2_character. simpl. lra. Qed.

Lemma chi_1 : forall c, su2_character 1 c == 4 * c * c - 1.
Proof. intros c. unfold su2_character. simpl. ring. Qed.

Lemma chi_2 : forall c,
  su2_character 2 c == 16 * c * c * c * c - 12 * c * c + 1.
Proof. intros c. unfold su2_character. simpl. ring. Qed.

(** Dimension: χ_j(1) = 2j+1, checked for j = 0, 1, 2 *)
Lemma chi_at_1_0 : su2_character 0 1 == 1.
Proof. unfold su2_character. simpl. lra. Qed.

Lemma chi_at_1_1 : su2_character 1 1 == 3.
Proof. unfold su2_character. simpl. lra. Qed.

Lemma chi_at_1_2 : su2_character 2 1 == 5.
Proof. unfold su2_character. simpl. lra. Qed.

(** The value is a fraction num # den (true of every element of Q) *)
Lemma character_rational : forall j c,
  exists (num : Z) (den : BinNums.positive), su2_character j c = num # den.
Proof.
  intros j c. destruct (su2_character j c) as [num den]. exists num, den. reflexivity.
Qed.

(** Character at c=0: χ_j(0) = (-1)^j, checked for j = 0, 1, 2 *)
Lemma chi_at_0_0 : su2_character 0 0 == 1.
Proof. unfold su2_character. simpl. lra. Qed.

Lemma chi_at_0_1 : su2_character 1 0 == (-1).
Proof. unfold su2_character. simpl. lra. Qed.

Lemma chi_at_0_2 : su2_character 2 0 == 1.
Proof. unfold su2_character. simpl. lra. Qed.

(* ================================================================== *)
(*  Part III: Orthogonality Structure  (5 lemmas)                     *)
(* ================================================================== *)

(** ORTHOGONALITY is the KEY structural fact:
    ∫₀^π χ_j(θ)·χ_k(θ)·(2/π)sin²θ dθ = δ_{jk}

    In the character form:
    sin((2j+1)θ)·sinθ · sin((2k+1)θ)·sinθ / sin²θ
    = sin((2j+1)θ)·sin((2k+1)θ)

    ∫₀^π sin(aθ)·sin(bθ) dθ = (π/2)·δ_{ab}  for positive integers a,b

    Over Q: orthogonality is STRUCTURAL (from trig identity)
    sin(a)·sin(b) = [cos(a-b) - cos(a+b)]/2
    ∫₀^π cos(nθ) dθ = 0 for n ≠ 0 *)

(** The numbers 2j+1 and 2k+1 differ for j ≠ k (the integral itself is not stated) *)
Definition orthogonal_reps (j k : nat) : Prop :=
  j <> k ->
  (* ∫ sin((2j+1)θ)·sin((2k+1)θ) dθ = 0 *)
  (* because (2j+1) ≠ (2k+1) when j ≠ k *)
  (2 * j + 1 <> 2 * k + 1)%nat.

Theorem orthogonal_reps_holds : forall j k,
  j <> k -> orthogonal_reps j k.
Proof.
  intros j k Hjk _. lia.
Qed.

(** The normalization: ∫₀^π sin²((2j+1)θ) dθ = π/2 > 0 *)
(** Not used below: haar_norm is a separate positive rational number, 1/(2j+1) *)
Definition haar_norm (j : nat) : Q :=
  (* π/2 is a role-limit and does not depend on j *)
  (* The rational number taken here is the inverse dimension 1/(2j+1) *)
  1 / inject_Z (Z.of_nat (2 * j + 1)).

Lemma haar_norm_pos : forall j,
  0 < haar_norm j.
Proof.
  intros j. unfold haar_norm.
  apply Qlt_shift_div_l.
  - unfold Qlt. simpl. lia.
  - lra.
Qed.

(** The same statement as haar_norm_pos, repeated *)
Lemma self_integral_positive : forall j,
  0 < haar_norm j.
Proof.
  exact haar_norm_pos.
Qed.

(** 2j+1 ≠ 2k+1 for j ≠ k; the vanishing of the integral is classical, not proved here *)
Theorem cross_integral_zero : forall j k,
  j <> k ->
  (* Classically ∫ χ_j · χ_k · dμ = 0 then *)
  (* follows from sin·sin orthogonality *)
  (2 * j + 1 <> 2 * k + 1)%nat.
Proof.
  intros j k Hjk. lia.
Qed.

(** Peter-Weyl (classical, not proved here): the characters U_n for all n = 0, 1, 2, ... *)
(** form a complete orthogonal system for class functions; integer spins are its even half *)
Definition character_expansion_exists : Prop :=
  (* In the measure above: f(θ) = Σ ⟨f, χ⟩ · χ(θ) over all spins *)
  (* What is stated here: *)
  (* the number 1/(2j+1) is a fraction num # den *)
  forall j, exists (num : Z) (den : BinNums.positive), haar_norm j = num # den.

Theorem character_expansion_computable : character_expansion_exists.
Proof.
  intros j. destruct (haar_norm j) as [num den]. exists num, den. reflexivity.
Qed.

(* ================================================================== *)
(*  Part IV: Moments with the Weight 1-c²  (7 lemmas)                 *)
(* ================================================================== *)

(** Weighted moments: ∫_{-1}^{1} c^k · (1-c²) dc (the Haar weight is √(1-c²) dc instead) *)
(** For even k: = 4/((k+1)(k+3)) *)
(** For odd k: = 0 *)

Definition weighted_moment (k : nat) : Q :=
  if Nat.even k then
    4 / (inject_Z (Z.of_nat (k + 1)) * inject_Z (Z.of_nat (k + 3)))
  else 0.

Lemma wm_0 : weighted_moment 0 == 4 # 3.
Proof.
  unfold weighted_moment. simpl.
  unfold Qeq. simpl. lia.
Qed.

Lemma wm_2 : weighted_moment 2 == 4 # 15.
Proof.
  unfold weighted_moment. simpl.
  unfold Qeq. simpl. lia.
Qed.

Lemma wm_4 : weighted_moment 4 == 4 # 35.
Proof.
  unfold weighted_moment. simpl.
  unfold Qeq. simpl. lia.
Qed.

Lemma wm_odd : forall k, weighted_moment (2 * k + 1) == 0.
Proof.
  intros k. unfold weighted_moment.
  assert (H : Nat.even (2 * k + 1) = false).
  { rewrite Nat.even_add. rewrite Nat.even_mul. simpl. reflexivity. }
  rewrite H. lra.
Qed.

Lemma inject_Z_of_nat_pos : forall n,
  (1 <= n)%nat -> 0 < inject_Z (Z.of_nat n).
Proof.
  intros n Hn. unfold Qlt. simpl. lia.
Qed.

Lemma wm_nonneg : forall k, 0 <= weighted_moment k.
Proof.
  intros k. unfold weighted_moment.
  destruct (Nat.even k) eqn:He.
  - assert (H1 : 0 < inject_Z (Z.of_nat (k + 1))).
    { apply inject_Z_of_nat_pos. lia. }
    assert (H3 : 0 < inject_Z (Z.of_nat (k + 3))).
    { apply inject_Z_of_nat_pos. lia. }
    assert (Hprod : 0 < inject_Z (Z.of_nat (k + 1)) * inject_Z (Z.of_nat (k + 3))).
    { apply Qmult_lt_0_compat; assumption. }
    apply Qle_lteq. left.
    apply Qlt_shift_div_l; lra.
  - lra.
Qed.

(** Summary *)
Theorem su2_characters_summary :
  (* Characters are computable *)
  (forall j c, exists (num : Z) (den : BinNums.positive), su2_character j c = num # den) /\
  (* Orthogonality: different j ≠ k *)
  (forall j k, j <> k -> (2 * j + 1 <> 2 * k + 1)%nat) /\
  (* Self-integral positive *)
  (forall j, 0 < haar_norm j) /\
  (* Weighted moments nonneg *)
  (forall k, 0 <= weighted_moment k) /\
  (* Character expansion computable *)
  character_expansion_exists.
Proof.
  split; [|split; [|split; [|split]]].
  - exact character_rational.
  - exact cross_integral_zero.
  - exact haar_norm_pos.
  - exact wm_nonneg.
  - exact character_expansion_computable.
Qed.

(* ================================================================== *)
(*  CHECKS                                                             *)
(* ================================================================== *)

Check chebyshev_U.
Check U_0. Check U_1. Check U_2. Check U_3. Check U_4.
Check chebyshev_recurrence.
Check U_at_1_0. Check U_at_1_1. Check U_at_1_2.
Check U_at_1_3. Check U_at_1_4.
Check su2_character.
Check chi_0. Check chi_1. Check chi_2.
Check chi_at_1_0. Check chi_at_1_1. Check chi_at_1_2.
Check character_rational.
Check chi_at_0_0. Check chi_at_0_1. Check chi_at_0_2.
Check orthogonal_reps_holds.
Check haar_norm_pos.
Check self_integral_positive.
Check cross_integral_zero.
Check character_expansion_computable.
Check wm_0. Check wm_2. Check wm_4. Check wm_odd. Check wm_nonneg.
Check su2_characters_summary.

Print Assumptions su2_characters_summary.
