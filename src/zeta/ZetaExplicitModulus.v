(** * ZetaExplicitModulus.v — Witnesses of the zeta process: the stage of unboundedness, as ToS System
    Elements: partial sums zeta_partial k N (rational numbers); the stage N; a rational
              bound M; a rational accuracy eps
    Roles:    harmonic_index M — the WITNESS of unboundedness: a written-out stage at which
              the harmonic sum exceeds M (k = 1); zeta_modulus eps (ZetaProcess.v) — the
              MODULUS of convergence (k >= 2); the limit of the process is a role-limit
              and is not built
    Rules:    every doubled block of the harmonic sum adds at least 1/2, hence
              M < H at the stage 2^(2 * numerator of M) - 1; for k >= 2 the tail is bounded
              by the telescoping difference (proved in ZetaProcess.v)
    Status:   complete. No excluded middle: every "exists N" is answered by a number.
    STATUS: 9 Qed, 0 Admitted, 0 axioms
    Author: Horsocrates | Date: December 2026
*)

(* ========================================================================= *)
(*  WHY THIS FILE (audit of Part XIII, step 3, 2026-12-05)                   *)
(*                                                                           *)
(*  Until 2026-12-05 ZetaProcess.v proved zeta_process_cauchy (k >= 2)       *)
(*  through monotone convergence of a bounded sequence, and ComplexZeta.v    *)
(*  proved harmonic_diverges from the failure of the Cauchy property; both   *)
(*  proofs used the law of excluded middle and named no stage.               *)
(*                                                                           *)
(*  Now the stage is written out in both:                                    *)
(*   1. the modulus of convergence zeta_modulus and the theorem              *)
(*      zeta_process_cauchy_explicit live in ZetaProcess.v, and              *)
(*      zeta_process_cauchy is proved from them;                             *)
(*   2. this file gives the witness of unboundedness: harmonic_index M and   *)
(*      harmonic_unbounded_explicit, M < zeta_partial 1 (harmonic_index M)   *)
(*      for every rational M; ComplexZeta.v proves harmonic_diverges and     *)
(*      pole_unbounded from it.                                              *)
(*                                                                           *)
(*  P4 diagnostic: could it be otherwise? The appeal to excluded middle was  *)
(*  not forced by the statements: the telescoping bound and the doubling of  *)
(*  blocks name the stage. The price belonged to the proof, not to the       *)
(*  theorem. The limit itself stays a role-limit.                            *)
(* ========================================================================= *)

From Stdlib Require Import QArith.
From Stdlib Require Import Qabs.
From Stdlib Require Import Lqa.
From Stdlib Require Import Lia.
From Stdlib Require Import ZArith.
From Stdlib Require Import PeanoNat.

From ToS Require Import CauchyReal.
From ToS Require Import SeriesConvergence.
From ToS Require Import zeta.ZetaProcess.

Open Scope Q_scope.

(* ========================================================================= *)
(* SECTION 1: THE MODULUS OF CONVERGENCE (ZetaProcess.v): AN EXAMPLE         *)
(* ========================================================================= *)

(** An example of the modulus: accuracy 1/1000 is reached from stage 1000 on *)
Example zeta_modulus_example : zeta_modulus (1#1000) = 1000%nat.
Proof. reflexivity. Qed.

(* ========================================================================= *)
(* SECTION 2: THE HARMONIC SUMS ARE UNBOUNDED, WITH THE STAGE WRITTEN OUT    *)
(* ========================================================================= *)

(** The stages 0, 1, 3, 7, ... : each next one doubles the number of terms *)
Fixpoint dyadic_index (j : nat) : nat :=
  match j with
  | O => O
  | S j' => (dyadic_index j' + S (dyadic_index j'))%nat
  end.

(** dyadic_index j = 2^j - 1 *)
Lemma dyadic_index_closed : forall j : nat, S (dyadic_index j) = (2 ^ j)%nat.
Proof.
  induction j as [|j IH].
  - reflexivity.
  - cbn [dyadic_index]. rewrite Nat.pow_succ_r'. lia.
Qed.

(** A doubled block adds at least 1/2 *)
Lemma harmonic_block_half : forall N0 : nat,
  (1#2) <= zeta_partial 1 (N0 + S N0) - zeta_partial 1 N0.
Proof.
  intro N0. unfold zeta_partial.
  assert (H := harmonic_block_lower_bound N0 (S N0) (Nat.le_refl _)).
  unfold Qge in H.
  assert (Hhalf : inject_Z (Z.of_nat (S N0)) * / inject_Z (Z.of_nat (2 * S N0)) == (1#2)).
  { rewrite Nat2Z.inj_mul, inject_Z_mult.
    change (inject_Z (Z.of_nat 2)) with 2.
    field. apply inject_Z_Sn_neq_0. }
  apply Qle_trans with (inject_Z (Z.of_nat (S N0)) * / inject_Z (Z.of_nat (2 * S N0))).
  - rewrite Hhalf. apply Qle_refl.
  - exact H.
Qed.

(** At the stage 2^j - 1 the harmonic sum is at least 1 + j/2 *)
Theorem harmonic_at_dyadic : forall j : nat,
  1 + inject_Z (Z.of_nat j) * (1#2) <= zeta_partial 1 (dyadic_index j).
Proof.
  induction j as [|j IH].
  - cbn [dyadic_index]. unfold zeta_partial. cbn [partial_sum].
    assert (H := zeta_term_0_eq_1 1).
    change (inject_Z (Z.of_nat 0)) with 0. lra.
  - cbn [dyadic_index].
    assert (Hb := harmonic_block_half (dyadic_index j)).
    assert (HS : inject_Z (Z.of_nat (S j)) == inject_Z (Z.of_nat j) + 1).
    { rewrite Nat2Z.inj_succ. unfold Z.succ. rewrite inject_Z_plus. reflexivity. }
    rewrite HS. lra.
Qed.

(** Every rational is below 1 + its numerator (taken as a natural number) *)
Lemma Q_lt_succ_num : forall M : Q,
  M < 1 + inject_Z (Z.of_nat (Z.to_nat (Qnum M))).
Proof.
  intros [p q]. cbn [Qnum]. destruct p as [|p|p].
  - unfold Qlt. simpl. lia.
  - rewrite Z2Nat.id by lia. unfold Qlt, Qplus, inject_Z. cbn [Qnum Qden].
    assert (H0 : (0 <= Z.pos p * (Z.pos q - 1))%Z).
    { apply Z.mul_nonneg_nonneg; lia. }
    lia.
  - unfold Qlt. simpl. lia.
Qed.

(** The stage at which the harmonic sum exceeds M *)
Definition harmonic_index (M : Q) : nat :=
  dyadic_index (2 * Z.to_nat (Qnum M)).

(** Unboundedness with the stage written out; no condition on M *)
Theorem harmonic_unbounded_explicit : forall M : Q,
  M < zeta_partial 1 (harmonic_index M).
Proof.
  intro M. unfold harmonic_index.
  assert (H := harmonic_at_dyadic (2 * Z.to_nat (Qnum M))).
  assert (Hn := Q_lt_succ_num M).
  assert (H2 : inject_Z (Z.of_nat (2 * Z.to_nat (Qnum M))) * (1#2)
               == inject_Z (Z.of_nat (Z.to_nat (Qnum M)))).
  { rewrite Nat2Z.inj_mul, inject_Z_mult.
    change (inject_Z (Z.of_nat 2)) with 2. ring. }
  rewrite H2 in H. lra.
Qed.

(** An example of the witness: the harmonic sum exceeds 3 at stage 63 *)
Example harmonic_index_example : harmonic_index 3 = 63%nat.
Proof. reflexivity. Qed.

Corollary harmonic_exceeds_3 : 3 < zeta_partial 1 63.
Proof.
  rewrite <- harmonic_index_example. apply harmonic_unbounded_explicit.
Qed.

(* ========================================================================= *)
(* SECTION 3: BOTH WITNESSES TOGETHER                                        *)
(* ========================================================================= *)

(** Both witnesses together *)
Theorem zeta_process_witnesses :
  (forall k : nat, (2 <= k)%nat -> forall eps : Q, 0 < eps ->
     forall m n : nat, (zeta_modulus eps <= m)%nat -> (zeta_modulus eps <= n)%nat ->
       Qabs (zeta_process k m - zeta_process k n) < eps) /\
  (forall M : Q, M < zeta_partial 1 (harmonic_index M)).
Proof.
  split; [exact zeta_process_cauchy_explicit | exact harmonic_unbounded_explicit].
Qed.
