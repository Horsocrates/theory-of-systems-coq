(** * BitsUncertainty.v — the uncertainty principle for bits: a place and a frequency together cost at
      least k questions

    WHAT IS PROVED
      ProcessWalshUncertainty.v: for a signal on 2^k points that is not zero, the number of places s
      and the number of Walsh frequencies t obey 2^k <= s * t.  Read in questions with two answers:
        questions_for_place_and_frequency   to name a place of the support takes log2_up s questions,
                                to name a frequency log2_up t, and together not fewer than k;
        uncertainty_of_the_measure   the same for the measure of information lg (LogarithmProcess.v)
                                at every stage: k <= lg s + lg t + 1/2^n;
        the_bound_is_reached    a signal at one place: 0 + k;  a constant signal: k + 0.

    E/R/R
      Rules    the transform of Walsh; the count of the questions
      Roles    "place" and "frequency": two descriptions of one signal
      Elements rational signals on 2^k points, the two supports, the numbers of questions

    STATUS: 5 Qed, 0 Admitted, 0 axioms
    Author: Horsocrates (audit of the tome, Part XVII) | Date: December 2026 *)

From Stdlib Require Import PeanoNat ZArith QArith Lqa Lia.
From ToS Require Import information.ShannonUniqueness.
From ToS Require Import information.LogarithmProcess.
From ToS Require Import process.ProcessCore.
From ToS Require Import process.ProcessArithmetic.
From ToS Require Import process.ProcessFubiniGeneral.
From ToS Require Import process.ProcessL2CauchySchwarz.
From ToS Require Import process.ProcessCompactSpectral.
From ToS Require Import process.ProcessSelfAdjointSpectral.
From ToS Require Import process.ProcessL2BesselGeneral.
From ToS Require Import process.ProcessPositionMomentum.
From ToS Require Import process.ProcessWalshHadamard.
From ToS Require Import process.ProcessWalshUncertainty.
Open Scope Q_scope.

Lemma pow2_is : forall k, pow2 k = (2 ^ k)%nat.
Proof. induction k as [| k IH]; [ reflexivity | ]. rewrite Nat.pow_succ_r', <- IH. simpl. lia. Qed.

(** The places and the frequencies where the signal is not zero. *)
Definition places (k : nat) (f : nat -> Q) : nat := support_count f (pow2 k).
Definition frequencies (k : nat) (f : nat -> Q) : nat := support_count (walsh_transform k f) (pow2 k).

Lemma both_are_there : forall k f, 0 < seq_inner f f (pow2 k) -> (0 < places k f /\ 0 < frequencies k f)%nat.
Proof.
  intros k f H. pose proof (walsh_donoho_stark_uncertainty k f H) as U. rewrite pow2_is in U at 1.
  assert (0 < 2 ^ k)%nat by (apply Nat.neq_0_lt_0, Nat.pow_nonzero; lia).
  unfold places, frequencies. split; nia.
Qed.

(** A NAME OF A PLACE AND A NAME OF A FREQUENCY cost together at least k questions. *)
Theorem questions_for_place_and_frequency : forall k f, 0 < seq_inner f f (pow2 k) ->
  (k <= Nat.log2_up (places k f) + Nat.log2_up (frequencies k f))%nat.
Proof.
  intros k f H. pose proof (walsh_donoho_stark_uncertainty k f H) as U.
  fold (places k f) (frequencies k f) in U. rewrite pow2_is in U at 1.
  apply Nat.log2_up_le_mono in U. rewrite Nat.log2_up_pow2 in U by lia.
  eapply Nat.le_trans; [ exact U | ]. apply Nat.log2_up_mul_above; lia.
Qed.

(** THE SAME FOR THE MEASURE OF INFORMATION, at every stage n. *)
Theorem uncertainty_of_the_measure : forall k f, 0 < seq_inner f f (pow2 k) -> forall n,
  qn k <= lg (places k f) n + lg (frequencies k f) n + 1 / qn (width n).
Proof.
  intros k f H n. destruct (both_are_there k f H) as [P1 P2].
  pose proof (walsh_donoho_stark_uncertainty k f H) as U.
  fold (places k f) (frequencies k f) in U. rewrite pow2_is in U at 1.
  destruct (lg_additive (places k f) (frequencies k f) n P1 P2) as [_ A].
  pose proof (lg_le _ _ n U) as B. rewrite lg_power_of_two in B. lra.
Qed.

(** THE BOUND IS REACHED on both sides. *)
Theorem the_bound_is_reached : forall k,
  (Nat.log2_up (places k (ket 0)) = 0 /\ Nat.log2_up (frequencies k (ket 0)) = k /\
   Nat.log2_up (places k dc_one) = k /\ Nat.log2_up (frequencies k dc_one) = 0)%nat.
Proof.
  intro k. destruct (walsh_uncertainty_sharp_dirac k) as [A1 [A2 _]]. destruct (walsh_uncertainty_sharp_dc k) as [B1 [B2 _]].
  unfold places, frequencies. rewrite A1, A2, B1, B2, pow2_is, Nat.log2_up_pow2 by lia.
  split; [ reflexivity | split; [ reflexivity | split; reflexivity ] ].
Qed.
