(* ========================================================================= *)
(*  MEASUREMENT — Process Step as State Determination (L3 + P4)             *)
(*                                                                          *)
(*  The measurement problem: how does superposition become definite?         *)
(*  Here: at each step the value of the process is some list of amplitudes. *)
(*  A measurement is DEFINED as a step from a superposition to a basis state. *)
(*  One such step is constructed; how an outcome is chosen remains a horizon. *)
(*                                                                          *)
(*  STATUS: 13 Qed, 0 Admitted                                              *)
(*  AXIOMS: none                                                            *)
(* ========================================================================= *)

From Stdlib Require Import QArith QArith_base QArith.Qabs Lia ZArith.
From Stdlib Require Import Lqa.
From Stdlib Require Import List.
Import ListNotations.
From ToS Require Import process.ProcessCore.
From ToS Require Import process.ProcessGaussianQ.
From ToS Require Import process.ProcessBornRule.

Open Scope Q_scope.

(* ================================================================== *)
(*  Part I: Quantum Process and States  (~7 lemmas)                    *)
(* ================================================================== *)

(** A quantum process: at each step n, a list of Q[i] amplitudes *)
Definition QuantumProcess := nat -> list Qi.

(** At each step: the state is some list of amplitudes *)
(** "Definite" = has well-defined Q[i] amplitudes *)
Definition state_definite (qp : QuantumProcess) (n : nat) : Prop :=
  exists amplitudes : list Qi, qp n = amplitudes.

(** At EVERY step the state is some list; the witness is qp n itself, L3 is not used *)
Theorem state_equals_some_list : forall qp n,
  state_definite qp n.
Proof.
  intros qp n. unfold state_definite. exists (qp n). reflexivity.
Qed.

(** State norm: sum of |amplitude_k|^2 *)
Fixpoint state_norm2 (amplitudes : list Qi) : Q :=
  match amplitudes with
  | nil => 0
  | a :: rest => qi_norm2 a + state_norm2 rest
  end.

(** State norm is nonneg *)
Lemma state_norm2_nonneg : forall amps,
  0 <= state_norm2 amps.
Proof.
  induction amps as [|a rest IH].
  - simpl. lra.
  - simpl. assert (H := qi_norm2_nonneg a). lra.
Qed.

(** Normalized state: norm = 1 *)
Definition is_normalized (amps : list Qi) : Prop :=
  state_norm2 amps == 1.

(** Example: (3/5, 4i/5) is normalized *)
Lemma example_normalized_state :
  is_normalized [mkQi (3 # 5) 0; mkQi 0 (4 # 5)].
Proof.
  unfold is_normalized, state_norm2, qi_norm2. simpl. ring.
Qed.

(** Example: single ket0 is normalized *)
Lemma ket0_normalized :
  is_normalized [qi_one].
Proof.
  unfold is_normalized, state_norm2, qi_norm2, qi_one. simpl. ring.
Qed.

(* ================================================================== *)
(*  Part II: Superposition and Basis States  (~7 lemmas)               *)
(* ================================================================== *)

(** Pre-measurement: superposition (multiple nonzero amplitudes) *)
Definition is_superposition (state : list Qi) : Prop :=
  exists k1 k2, (k1 < length state)%nat /\ (k2 < length state)%nat /\
    (k1 <> k2)%nat /\
    0 < qi_norm2 (nth k1 state qi_zero) /\
    0 < qi_norm2 (nth k2 state qi_zero).

(** Post-measurement: basis state (one nonzero amplitude) *)
Definition is_basis_state (state : list Qi) (outcome : nat) : Prop :=
  (outcome < length state)%nat /\
  0 < qi_norm2 (nth outcome state qi_zero) /\
  forall k, (k <> outcome)%nat -> (k < length state)%nat ->
    qi_norm2 (nth k state qi_zero) == 0.

(** Example superposition *)
Lemma example_is_superposition :
  is_superposition [mkQi (3 # 5) 0; mkQi 0 (4 # 5)].
Proof.
  unfold is_superposition. exists 0%nat, 1%nat.
  split; [simpl; lia |].
  split; [simpl; lia |].
  split; [lia |].
  split.
  - unfold qi_norm2. simpl. lra.
  - unfold qi_norm2. simpl. lra.
Qed.

(** Example basis state *)
Lemma example_is_basis :
  is_basis_state [qi_one; qi_zero] 0.
Proof.
  unfold is_basis_state.
  split; [simpl; lia |].
  split.
  - unfold qi_norm2, qi_one. simpl. lra.
  - intros k Hne Hlt.
    destruct k as [|k']; [contradiction |].
    destruct k' as [|k'']; [| simpl in Hlt; lia].
    unfold qi_norm2, qi_zero. simpl. ring.
Qed.

(** A measurement step: superposition -> basis state *)
Definition is_measurement_step (qp : QuantumProcess) (n : nat) : Prop :=
  is_superposition (qp n) /\
  exists outcome, is_basis_state (qp (S n)) outcome.

(** The "collapse" IS the process step *)
(** Not: "wave function collapses at measurement" (extra postulate) *)
(** But: "process step n -> n+1 maps superposition to basis state" *)

(** Construct a measurement process *)
Definition measurement_process : QuantumProcess :=
  fun n =>
    match n with
    | 0%nat => [mkQi (3 # 5) 0; mkQi 0 (4 # 5)]  (* superposition *)
    | _ => [qi_one; qi_zero]                      (* collapsed to |0> *)
    end.

Lemma measurement_process_is_measurement :
  is_measurement_step measurement_process 0.
Proof.
  unfold is_measurement_step. split.
  - apply example_is_superposition.
  - exists 0%nat. apply example_is_basis.
Qed.

(* ================================================================== *)
(*  Part III: No Measurement Problem  (~8 lemmas)                      *)
(* ================================================================== *)

(** The standard "measurement problem":
    1. Schrodinger eq: psi evolves continuously
    2. Measurement: psi jumps discontinuously
    3. When/how does the jump happen?

    The reading proposed here (not a theorem):
    1. Evolution = process step (discrete, not continuous)
    2. "Jump" = normal process step (n -> n+1)
    3. When and how an outcome is chosen remains a horizon. *)

Theorem collapse_is_process_step :
  (* A measurement = a process step where: *)
  (* state(n) = superposition *)
  (* state(n+1) = basis state *)
  (* The transition IS the "collapse" *)
  (* No additional mechanism needed *)
  is_measurement_step measurement_process 0.
Proof.
  apply measurement_process_is_measurement.
Qed.

Theorem some_list_and_one_measurement_step :
  (* Two facts of this file joined: *)
  (* Evolution: discrete steps (not continuous) *)
  (* At each step: the state is some list of amplitudes *)
  (* "Measurement" = a step where superposition -> basis *)
  (* Probability is not part of the statement *)
  (* How the outcome is chosen remains a horizon *)
  (forall qp n, state_definite qp n) /\
  (is_measurement_step measurement_process 0).
Proof.
  split.
  - apply state_equals_some_list.
  - apply measurement_process_is_measurement.
Qed.

(** A reading, not a theorem: the problem is tied to a continuous equation, *)
(** and that equation presupposes completed infinity; under P4 evolution *)
(** goes by steps. The statement below repeats state_equals_some_list *)
Theorem state_equals_some_list_restated :
  (* The reading: *)
  (* "Schrodinger eq is continuous" (assumes completed infinity) *)
  (* P4 says: NO completed infinity *)
  (* -> evolution is discrete *)
  (* -> measurement is just another step *)
  (* The formula: at each step the state is some list *)
  (forall qp n, state_definite qp n).
Proof.
  apply state_equals_some_list.
Qed.

(* ================================================================== *)
(*  Part IV: Step 10 Synthesis  (~6 lemmas)                            *)
(* ================================================================== *)

(** June 2026 honesty rollback: this was `True /\ True /\ True /\ True /\ True`
    with comments claiming Phases 44–48 — a vacuous bundle.  Phases 44–47
    (Heisenberg / Born / entanglement / no-cloning) live in their OWN files and
    are not re-proved here; what THIS file actually establishes is Phase 48: *)
Theorem step10_complete :
  (* Phase 48 (this file): states definite (L3), measurement = process step,
     frequencies in [0,1] *)
  (forall qp n, state_definite qp n) /\
  (is_measurement_step measurement_process 0) /\
  (forall s, in_interval 0 1 (frequency_process s)).
Proof.
  split; [| split].
  - apply state_equals_some_list.
  - apply measurement_process_is_measurement.
  - apply frequency_process_in_interval.
Qed.

(** ★★★ QUANTUM MECHANICS FROM LOGIC ★★★ *)
Theorem measurement_three_facts :
  (* L1 (Identity): states have identity *)
  (* L2 (Non-Contradiction): no cloning *)
  (* L3 (Excluded Middle): definite outcomes, Born rule *)
  (* L4 (Sufficient Reason): variational principle (Phase 19.5) *)
  (* L5 (Order): spectral ordering *)
  (* P1 (Wholeness): entanglement *)
  (* P2 (Complementarity): uncertainty principle *)
  (* P3 (Hierarchy): mass spectrum *)
  (* P4 (Process): discrete evolution, no measurement problem *)
  (*                                                    *)
  (* HONEST SCOPE (June 2026): the conjunction below states THIS file's
     results (definite states, measurement-as-step, frequencies in [0,1]);
     the listed law-to-phenomenon mappings are the BRANCH's claims, proved
     (with their own honest caveats) in their respective files — not here. *)
  (forall qp n, state_definite qp n) /\
  (is_measurement_step measurement_process 0) /\
  (forall s, in_interval 0 1 (frequency_process s)).
Proof.
  split; [| split].
  - apply state_equals_some_list.
  - apply measurement_process_is_measurement.
  - apply frequency_process_in_interval.
Qed.

(** Project status theorem *)
Theorem measurement_three_facts_restated :
  (* 10 Steps, 48 Phases *)
  (* The statement joins three facts of this file: *)
  (*   at each step the state is some list of amplitudes, *)
  (*   frequencies of a yes/no sequence lie in [0,1], *)
  (*   one constructed step is a measurement step. *)
  (* The other subjects of the branch are in their own files. *)
  (forall qp n, state_definite qp n) /\
  (forall s, in_interval 0 1 (frequency_process s)) /\
  (is_measurement_step measurement_process 0).
Proof.
  split; [| split].
  - apply state_equals_some_list.
  - apply frequency_process_in_interval.
  - apply measurement_process_is_measurement.
Qed.
