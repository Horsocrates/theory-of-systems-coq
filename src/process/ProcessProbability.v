(* ========================================================================= *)
(*  PROBABILITY — Rational Probability from Frequency Process               *)
(*                                                                          *)
(*  Connect the frequency process to the Born rule:                         *)
(*  Frequency f(N) stays in [0,1]; f(N) -> |psi|^2 is not proved here.     *)
(*  Concrete examples with Q[i] states.                                     *)
(*                                                                          *)
(*  STATUS: 16 Qed, 0 Admitted                                              *)
(*  AXIOMS: none                                                            *)
(* ========================================================================= *)

From Stdlib Require Import QArith QArith_base Qabs.
From Stdlib Require Import Lqa Lia PeanoNat.
From Stdlib Require Import List.
Import ListNotations.
From ToS Require Import process.ProcessCore process.ProcessBounds.
From ToS Require Import process.ProcessGaussianQ.
From ToS Require Import process.ProcessBornRule.

Open Scope Q_scope.

(* ================================================================== *)
(*  Part I: Convergence and Probability  (~6 lemmas)                   *)
(* ================================================================== *)

(** Convergence: a process approaches a limit *)
Definition converges_to (proc : RealProcess) (limit : Q) : Prop :=
  forall eps, 0 < eps ->
    exists N, forall n, (N <= n)%nat ->
      Qabs (proc n - limit) < eps.

(** Constant process converges to its value *)
Lemma const_converges : forall q,
  converges_to (const_process q) q.
Proof.
  intros q eps Heps. exists 0%nat. intros n _.
  unfold const_process.
  assert (H : q - q == 0) by ring.
  rewrite H. rewrite Qabs_pos; lra.
Qed.

(** If a process converges, its limit is unique (up to Qeq) *)
Lemma convergence_unique : forall proc l1 l2,
  converges_to proc l1 ->
  converges_to proc l2 ->
  Qabs (l1 - l2) <= 0.
Proof.
  intros proc l1 l2 Hc1 Hc2.
  destruct (Qlt_le_dec 0 (Qabs (l1 - l2))) as [Hpos | Hle].
  - (* Contradiction: distance > 0 but process converges to both *)
    assert (Heps : 0 < Qabs (l1 - l2) * (1 # 2)) by lra.
    destruct (Hc1 _ Heps) as [N1 HN1].
    destruct (Hc2 _ Heps) as [N2 HN2].
    set (N := Nat.max N1 N2).
    assert (HN1' := HN1 N (Nat.le_max_l N1 N2)).
    assert (HN2' := HN2 N (Nat.le_max_r N1 N2)).
    assert (Htri : Qabs (l1 - l2) <=
      Qabs (proc N - l2) + Qabs (l1 - proc N)).
    { assert (Heq : l1 - l2 == (proc N - l2) + (l1 - proc N)) by ring.
      rewrite Heq. apply Qabs_triangle. }
    assert (Heq2 : Qabs (l1 - proc N) == Qabs (proc N - l1)).
    { rewrite <- Qabs_opp.
      assert (Hopp : -(l1 - proc N) == proc N - l1) by ring.
      rewrite Hopp. reflexivity. }
    rewrite Heq2 in Htri.
    lra.
  - exact Hle.
Qed.

(** Reading under P4: the frequency process is taken as the probability *)
(** Not the limit (which may not exist in Q) *)
(** The formula below states only the bounds 0 <= f(N) <= 1 *)
(** That f(N) approaches the Born value is not proved here *)

Lemma frequency_process_in_unit_interval : forall s,
  forall N, 0 <= frequency_process s N /\ frequency_process s N <= 1.
Proof.
  intros s N. unfold frequency_process. apply frequency_bounded.
Qed.

(** All-true sequence has frequency 1 for every N *)
Definition all_true_seq : OutcomeSequence := fun _ => true.

Lemma all_true_count : forall N,
  count_true all_true_seq N = N.
Proof.
  induction N as [|k IH].
  - simpl. reflexivity.
  - simpl. rewrite IH. unfold all_true_seq. lia.
Qed.

Lemma all_true_frequency : forall N,
  frequency all_true_seq N == 1.
Proof.
  intros N. unfold frequency.
  rewrite all_true_count.
  unfold Qdiv. rewrite Qmult_inv_r; [reflexivity |].
  intros Habs. unfold Qeq in Habs. simpl in Habs. lia.
Qed.

(* ================================================================== *)
(*  Part II: Q[i] Born Rule Concrete  (~8 lemmas)                     *)
(* ================================================================== *)

(** Concrete example: 2-state system over Q[i] *)
(** Two states: psi1 = 3/5, psi2 = 4i/5 *)
(** |psi1|^2 = 9/25, |psi2|^2 = 16/25. Sum = 1. *)
(** Born rule: P(1) = 9/25, P(2) = 16/25 *)

Definition example_state_1 : Qi := mkQi (3 # 5) 0.
Definition example_state_2 : Qi := mkQi 0 (4 # 5).

Lemma example_norm2_1 :
  qi_norm2 example_state_1 == 9 # 25.
Proof.
  unfold qi_norm2, example_state_1. simpl. ring.
Qed.

Lemma example_norm2_2 :
  qi_norm2 example_state_2 == 16 # 25.
Proof.
  unfold qi_norm2, example_state_2. simpl. ring.
Qed.

Lemma example_normalized :
  qi_norm2 example_state_1 + qi_norm2 example_state_2 == 1.
Proof.
  rewrite example_norm2_1. rewrite example_norm2_2. ring.
Qed.

Lemma example_orthogonal :
  qi_orthogonal example_state_1 example_state_2.
Proof.
  unfold qi_orthogonal, qi_inner_product, example_state_1, example_state_2.
  simpl. ring.
Qed.

Lemma example_born_1 :
  qi_probability [example_state_1; example_state_2] 0 == 9 # 25.
Proof.
  unfold qi_probability. simpl. apply example_norm2_1.
Qed.

Lemma example_born_2 :
  qi_probability [example_state_1; example_state_2] 1 == 16 # 25.
Proof.
  unfold qi_probability. simpl. apply example_norm2_2.
Qed.

(** Additivity check: |psi1 + psi2|^2 = |psi1|^2 + |psi2|^2 *)
Lemma example_additivity :
  qi_norm2 (qi_add example_state_1 example_state_2) ==
  qi_norm2 example_state_1 + qi_norm2 example_state_2.
Proof.
  apply norm2_additive_orthogonal. apply example_orthogonal.
Qed.

(** Combined state has norm^2 = 1 *)
Lemma example_combined_normalized :
  qi_norm2 (qi_add example_state_1 example_state_2) == 1.
Proof.
  rewrite example_additivity. apply example_normalized.
Qed.

(* ================================================================== *)
(*  Part III: Derivation Strength  (~8 lemmas)                         *)
(* ================================================================== *)

(** Three facts next to the Born rule; the rule itself is not derived here: *)
Theorem norm2_additivity_and_frequency_bounds :
  (* L3 (A \/ ~A) is a motivation; the proof uses no axiom *)
  (* P4 -> frequency is a process f(N) = k/N in Q *)
  (* Q[i] -> states have norm^2 in Q *)
  (* Additivity -> norm^2 is additive for orthogonal states *)
  (* P = |psi|^2 is the definition of qi_probability *)
  (*                                                    *)
  (* That only |psi|^2 is additive (uniqueness) is not proved: horizon *)
  (* (Q[i] from Phase 34) *)
  (* The frequency part states only the bounds 0 and 1 *)
  (forall z w, qi_orthogonal z w ->
    qi_norm2 (qi_add z w) == qi_norm2 z + qi_norm2 w) /\
  (qi_norm2 example_state_1 + qi_norm2 example_state_2 == 1) /\
  (forall s, in_interval 0 1 (frequency_process s)).
Proof.
  split; [| split].
  - apply norm2_additive_orthogonal.
  - apply example_normalized.
  - apply frequency_process_in_interval.
Qed.

Theorem norm2_nonneg_and_orthogonal_additive :
  (* Standard QM: POSTULATE P = |psi|^2 (Born's rule, 1926) *)
  (* Gleason's theorem: P = |psi|^2 from non-contextuality + dim >= 3 *)
  (* Here: norm^2 is non-negative and additive for orthogonal Q[i] states *)
  (*                                                    *)
  (* What this statement does not contain: *)
  (* - uniqueness of |psi|^2 among additive rules *)
  (* - a replacement for the condition dim >= 3 *)
  (* - a use of the axiom classic: the proof needs no axiom *)
  (forall z, 0 <= qi_norm2 z) /\
  (forall z w, qi_orthogonal z w ->
    qi_norm2 (qi_add z w) == qi_norm2 z + qi_norm2 w).
Proof.
  split.
  - apply qi_norm2_nonneg.
  - apply norm2_additive_orthogonal.
Qed.

Theorem phase_45_complete :
  (* Born values of the example; P = |psi|^2 by definition *)
  (* The limit of the frequency process is not part of this statement *)
  (* Norm^2 additive for orthogonal Q[i] states; uniqueness not proved *)
  (* Concrete: P(3/5) = 9/25, P(4i/5) = 16/25, sum = 1 *)
  (qi_probability [example_state_1; example_state_2] 0 == 9 # 25) /\
  (qi_probability [example_state_1; example_state_2] 1 == 16 # 25) /\
  (qi_norm2 example_state_1 + qi_norm2 example_state_2 == 1) /\
  (forall z w, qi_orthogonal z w ->
    qi_norm2 (qi_add z w) == qi_norm2 z + qi_norm2 w).
Proof.
  split; [| split; [| split]].
  - apply example_born_1.
  - apply example_born_2.
  - apply example_normalized.
  - apply norm2_additive_orthogonal.
Qed.
