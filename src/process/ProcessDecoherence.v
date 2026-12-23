(** * ProcessDecoherence.v — Decoherence from P4

    Theory of Systems — Process Physics (Wave 5, Phase G2)

    Elements: remaining_coherence_factor, coherence_at, coherence_process
    Roles:    n_env = size of environment, 1/(n_env+1) = strength (by definition)
    Rules:    larger n_env → smaller strength, below 1/100 at n_env = 999
    Status:   complete

    STATUS: 13 Qed, 0 Admitted, 0 axioms
    Author: Horsocrates | Date: March 2026
*)

From Stdlib Require Import QArith QArith.Qabs Lia ZArith.
From Stdlib Require Import Lqa.

Open Scope Q_scope.

From ToS Require Import process.ProcessCore.

(* ================================================================== *)
(*  Part I: Decoherence Strength (~7 Qed)                             *)
(* ================================================================== *)

(** Off-diagonal suppression: ∝ 1/(n_env+1) *)
Definition remaining_coherence_factor (n_env : nat) : Q :=
  1 / inject_Z (Z.of_nat (S n_env)).

Lemma decoherence_1 : remaining_coherence_factor 0 == 1.
Proof. unfold remaining_coherence_factor. simpl. field. Qed.

Lemma decoherence_2 : remaining_coherence_factor 1 == 1 # 2.
Proof. unfold remaining_coherence_factor. simpl. unfold Qeq. simpl. lia. Qed.

Lemma decoherence_10 : remaining_coherence_factor 9 == 1 # 10.
Proof. unfold remaining_coherence_factor. simpl. unfold Qeq. simpl. lia. Qed.

(** More environment → less coherence *)
Lemma decoherence_decreases : forall n,
  remaining_coherence_factor (S n) < remaining_coherence_factor n.
Proof.
  intros n. unfold remaining_coherence_factor, Qdiv, Qlt, Qinv, Qmult, Qnum, Qden.
  simpl. lia.
Qed.

(** Decoherence positive *)
Lemma decoherence_pos : forall n,
  0 < remaining_coherence_factor n.
Proof.
  intros n. unfold remaining_coherence_factor, Qdiv, Qlt, Qinv, Qmult, Qnum, Qden.
  simpl. lia.
Qed.

(** Decoherence bounded by 1 *)
Lemma decoherence_le_1 : forall n,
  remaining_coherence_factor n <= 1.
Proof.
  intros n. unfold remaining_coherence_factor, Qdiv, Qle, Qinv, Qmult, Qnum, Qden.
  simpl. lia.
Qed.

(* ================================================================== *)
(*  Part II: Coherence Process (~7 Qed)                               *)
(* ================================================================== *)

(** Coherence at step n: (1/(n_env+1))^step *)
Definition coherence_at (n_env step : nat) : Q :=
  Qpower (remaining_coherence_factor n_env) (Z.of_nat step).

Lemma coherence_at_0 : forall n_env,
  coherence_at n_env 0 == 1.
Proof. intros. unfold coherence_at. simpl. reflexivity. Qed.

Lemma coherence_at_1 : forall n_env,
  coherence_at n_env 1 == remaining_coherence_factor n_env.
Proof.
  intros. unfold coherence_at. simpl. ring.
Qed.

(** Coherence process *)
Definition coherence_process (n_env : nat) : RealProcess :=
  fun step => remaining_coherence_factor n_env.

(** Process positive *)
Lemma coherence_process_pos : forall n_env step,
  0 < coherence_process n_env step.
Proof. intros. unfold coherence_process. apply decoherence_pos. Qed.

(** More environment → smaller coherence *)
Lemma coherence_decreases_with_env : forall n step,
  coherence_process (S n) step < coherence_process n step.
Proof.
  intros. unfold coherence_process. apply decoherence_decreases.
Qed.

(* ================================================================== *)
(*  Part III: Connection to Measurement (~6 Qed)                      *)
(* ================================================================== *)

(** Reading (horizon, not proved here): decoherence + L3 = measurement *)
(** Decoherence: the off-diagonal factor is taken as 1/(n_env+1) *)
(** L3: definite outcome (excluded middle) *)
(** Proved below: the factor at n_env = 999 is below 1/100 *)

(** Large environment → near-zero coherence *)
Lemma large_env_decoherence :
  remaining_coherence_factor 999 < 1 # 100.
Proof.
  unfold remaining_coherence_factor. unfold Qlt. simpl. lia.
Qed.

(** Classical limit: large environment → small coherence *)
(** For any eps > 0, there exists n such that 1/(n+1) < eps.
    We prove concrete instances instead. *)
Lemma classical_limit_concrete :
  remaining_coherence_factor 999 < 1#100.
Proof.
  unfold remaining_coherence_factor, Qdiv, Qlt, Qinv, Qmult, Qnum, Qden. simpl. lia.
Qed.

(* ================================================================== *)
(*  Part IV: Summary                                                    *)
(* ================================================================== *)

Theorem phase_G2_complete :
  (* More environment → less coherence *)
  (forall n, remaining_coherence_factor (S n) < remaining_coherence_factor n) /\
  (* Coherence bounded *)
  (forall n, remaining_coherence_factor n <= 1) /\
  (* Large environment → small coherence *)
  remaining_coherence_factor 999 < 1#100.
Proof.
  split; [|split].
  - exact decoherence_decreases.
  - exact decoherence_le_1.
  - exact classical_limit_concrete.
Qed.
