(** * Oscillation.v — A Discrete Oscillator: Values of a Recurrence
    Elements: oscillator, energy, period
    Roles:    L2 (deviation real) + L3 (state determinate) + L5 (inertia) → oscillation
    Rules:    delta(t+1) = (2-k)*delta(t) - delta(t-1), period for k=1,2,3
    STATUS:   14 Qed, 0 Admitted, 0 new axioms; the triad is the intent, the formula is given
    Author:   Horsocrates | Date: April 2026

    INTENDED READING (a horizon; not derived in this file):
    L2: delta != 0 is a distinction; the parameter k > 0 acts as a restoring force
    L3: the state at each step is determinate (the recurrence is a function)
    L5: steps come in order; inertia: the value at t+1 depends on those at t and t-1

    Discrete harmonic oscillator:
      delta(t+1) = (2-k) * delta(t) - delta(t-1)
    For 0 < k < 4: bounded, oscillatory. k >= 4, start 1, 0: alternating, growing (not proved here).
    k=2: period 4. k=1: period 6. k=3: period 3 (first values checked below).
*)

From Stdlib Require Import QArith Lia ZArith.
From Stdlib Require Import Lqa.
Open Scope Q_scope.

(* ================================================================ *)
(*  DISCRETE HARMONIC OSCILLATOR                                     *)
(* ================================================================ *)

Fixpoint oscillator (k d0 d1 : Q) (steps : nat) : Q :=
  match steps with
  | O => d0
  | S O => d1
  | S (S n as m) =>
    let prev := oscillator k d0 d1 n in
    let curr := oscillator k d0 d1 m in
    (2 - k) * curr - prev
  end.

(** Energy = kinetic + potential *)
Definition energy (k d_curr d_prev : Q) : Q :=
  (d_curr - d_prev) * (d_curr - d_prev) / 2 +
  k * d_curr * d_curr / 2.

(* ================================================================ *)
(*  k=2: PERIOD 4                                                    *)
(*  delta: 1, 0, -1, 0, 1, 0, -1, 0, ...                           *)
(* ================================================================ *)

Lemma osc_k2_period4 :
  oscillator 2 1 0 0 == 1 /\
  oscillator 2 1 0 1 == 0 /\
  oscillator 2 1 0 2 == -(1) /\
  oscillator 2 1 0 3 == 0 /\
  oscillator 2 1 0 4 == 1.
Proof.
  repeat split; vm_compute; reflexivity.
Qed.

(* ================================================================ *)
(*  k=1: SLOWER OSCILLATION                                          *)
(* ================================================================ *)

Lemma osc_k1_values :
  oscillator 1 1 1 0 == 1 /\
  oscillator 1 1 1 1 == 1 /\
  oscillator 1 1 1 2 == 0 /\
  oscillator 1 1 1 3 == -(1).
Proof.
  repeat split; vm_compute; reflexivity.
Qed.

(* ================================================================ *)
(*  VALUES OF THE QUANTITY energy (IT CHANGES)                      *)
(* ================================================================ *)

(** Energy at t=0: E = (1-0)^2/2 + 2*1^2/2 = 1/2 + 1 = 3/2 *)
Lemma energy_t0 : energy 2 1 0 == 3 # 2.
Proof. unfold energy. vm_compute. reflexivity. Qed.

(** Energy at t=1: E = (0-1)^2/2 + 2*0^2/2 = 1/2 *)
Lemma energy_t1 : energy 2 0 1 == 1 # 2.
Proof. unfold energy. vm_compute. reflexivity. Qed.

(** The quantity v^2/2 + k*x^2/2 with v = x(t) - x(t-1) changes from step
    to step: 3/2, then 1/2. A quantity that is conserved by the recurrence is
    (delta(t+1) - delta(t))^2 + k * delta(t) * delta(t+1)
    (for k=2 and start 1, 0 it equals 1); it is not defined in this file. *)
Lemma energy_redistributes :
  energy 2 1 0 > energy 2 0 1.
Proof. unfold energy. vm_compute. reflexivity. Qed.

(* ================================================================ *)
(*  ZERO CROSSING = OVERSHOOT                                        *)
(* ================================================================ *)

(** For k = 2 and start 1, 0 the value at step 2 is negative *)
Lemma zero_crossing : oscillator 2 1 0 2 < 0.
Proof. vm_compute. reflexivity. Qed.

(* ================================================================ *)
(*  SILENCE = NO DISTINCTION                                         *)
(* ================================================================ *)

Lemma silence_is_no_distinction :
  oscillator 2 0 0 0 == 0 /\
  oscillator 2 0 0 1 == 0 /\
  oscillator 2 0 0 4 == 0.
Proof. repeat split; vm_compute; reflexivity. Qed.

(* ================================================================ *)
(*  k=3: FAST OSCILLATION (period 3)                                 *)
(* ================================================================ *)

Lemma osc_k3_values :
  oscillator 3 1 0 0 == 1 /\
  oscillator 3 1 0 1 == 0 /\
  oscillator 3 1 0 2 == -(1) /\
  oscillator 3 1 0 3 == 1.
Proof. repeat split; vm_compute; reflexivity. Qed.

(* ================================================================ *)
(*  k=4: ALTERNATING, GROWING (1, 0, -1, 2, -3, ...)                *)
(* ================================================================ *)

(** k=4: (2-4)*x - prev = -2x - prev. Check actual values: *)
Lemma overdamped_k4_0 : oscillator 4 1 0 0 == 1.
Proof. vm_compute. reflexivity. Qed.

Lemma overdamped_k4_1 : oscillator 4 1 0 1 == 0.
Proof. vm_compute. reflexivity. Qed.

Lemma overdamped_k4_2 : oscillator 4 1 0 2 == -(1).
Proof. vm_compute. reflexivity. Qed.

(* ================================================================ *)
(*  ENERGY IS POSITIVE                                               *)
(* ================================================================ *)

Lemma energy_positive_k2 : 0 < energy 2 1 0.
Proof. vm_compute. reflexivity. Qed.

Lemma energy_zero_silence : energy 2 0 0 == 0.
Proof. vm_compute. reflexivity. Qed.

(* ================================================================ *)
(*  SYNTHESIS                                                        *)
(* ================================================================ *)

Theorem oscillation_synthesis :
  (* k=2 period 4 *)
  oscillator 2 1 0 4 == 1 /\
  (* k=1 crosses zero *)
  oscillator 1 1 1 2 == 0 /\
  (* Energy at t=0 *)
  energy 2 1 0 == 3 # 2 /\
  (* Zero crossing *)
  oscillator 2 1 0 2 < 0 /\
  (* Silence *)
  oscillator 2 0 0 4 == 0 /\
  (* Energy positive *)
  0 < energy 2 1 0.
Proof.
  split; [vm_compute; reflexivity |
  split; [vm_compute; reflexivity |
  split; [exact energy_t0 |
  split; [exact zero_crossing |
  split; [vm_compute; reflexivity |
  exact energy_positive_k2]]]]].
Qed.
