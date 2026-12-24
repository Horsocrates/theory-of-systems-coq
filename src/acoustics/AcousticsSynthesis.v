(** * AcousticsSynthesis.v — Five aspects of sound: values of the formulas
    Elements: AcousticSystem, Timbre, values from five neighbouring files
    Roles:    L1-L5 + P4 → oscillation → propagation → spectrum → harmony → loudness
    Rules:    the arrows are the intended reading; the formulas are definitions
    STATUS:   8 Qed, 0 Admitted, 0 new axioms
    Author:   Horsocrates | Date: April 2026

    THE READING (the arrows are not theorems):
    A = exists
    -> L2: deviation (restoring force)
    -> L3: state determinate
    -> L5: transition takes time (inertia -> overshoot)
    -> L2+L3+L5: oscillation
    -> + coupling (graph edges): propagation = wave = sound
    -> + P4 (finite graph): discrete spectrum = modes
    -> + L1 (identity return): harmony = consonance
    -> + square of the amplitude (put in): loudness

    In the file: values of the formulas at chosen numbers.
    A derivation of the formulas from the laws: horizon.
*)

From Stdlib Require Import QArith Lia ZArith List.
From Stdlib Require Import Lqa.
Import ListNotations.
Open Scope Q_scope.

From ToS Require Import acoustics.Oscillation.
From ToS Require Import acoustics.WavePropagation.
From ToS Require Import acoustics.SoundSpectrum.
From ToS Require Import acoustics.Harmony.
From ToS Require Import acoustics.Loudness.

(* ================================================================ *)
(*  ACOUSTIC SYSTEM                                                  *)
(* ================================================================ *)

Record AcousticSystem := mkAS {
  as_graph_size : nat;
  as_coupling : Q;
  as_n_modes : nat;
  as_fundamental : Q;
}.

Definition make_acoustic (N : nat) (c_sq : Q) : AcousticSystem :=
  mkAS N c_sq N (2 * c_sq).

(* ================================================================ *)
(*  TIMBRE = SPECTRAL FINGERPRINT                                    *)
(* ================================================================ *)

Definition Timbre := list Q.

Definition flute_timbre : Timbre := [0; 1; 1 # 10; 1 # 100; 0].
Definition string_timbre : Timbre := [0; 1; 4 # 5; 3 # 5; 2 # 5].

Definition different_timbre (t1 t2 : Timbre) : Prop :=
  exists k, nth k t1 0 <> nth k t2 0.

Lemma timbre_distinguishes : different_timbre flute_timbre string_timbre.
Proof.
  exists 2%nat. unfold flute_timbre, string_timbre.
  simpl. discriminate.
Qed.

Lemma modes_equal_vertices :
  as_n_modes (make_acoustic 64 (1 # 4)) = 64%nat.
Proof. reflexivity. Qed.

(* ================================================================ *)
(*  FIVE ASPECTS OF SOUND                                           *)
(* ================================================================ *)

(** Aspect 1: Oscillation (two values at k = 2) *)
Theorem aspect_oscillation :
  oscillator 2 1 0 4 == 1 /\
  oscillator 2 1 0 2 < 0.
Proof.
  split; [vm_compute; reflexivity | exact zero_crossing].
Qed.

(** Aspect 2: Propagation (one step from an impulse at vertex 0) *)
Theorem aspect_propagation :
  wave_step (1 # 4) 4 zero_field impulse 1 > 0 /\
  wave_step (1 # 4) 4 zero_field impulse 2 == 0.
Proof.
  split; [exact impulse_propagates | exact wavefront_causal].
Qed.

(** Aspect 3: Spectrum (4 modes; the least nonzero omega^2 is 2) *)
Theorem aspect_spectrum :
  n_modes 4 = 4%nat /\
  find_fundamental omega_sq_4 == 2.
Proof.
  split; [reflexivity | exact fundamental_chain4].
Qed.

(** Aspect 4: Harmony (1/2 > 1/6; the least common multiple of 2 and 1) *)
Theorem aspect_harmony :
  consonance 2 1 > consonance 3 2 /\
  combined_period_factor 2 1 = 2%nat.
Proof.
  split; [exact octave_most_consonant | exact octave_period].
Qed.

(** Aspect 5: Loudness (a^2 and 1/r^2, both by definition) *)
Theorem aspect_loudness :
  sound_energy 2 == 4 * sound_energy 1 /\
  inverse_square 1 2 == 1 # 4.
Proof.
  split; [exact double_amplitude_quadruple_energy | exact inverse_square_r2].
Qed.

(* ================================================================ *)
(*  GRAND SYNTHESIS                                                  *)
(* ================================================================ *)

Theorem sound_from_first_principles :
  (* 1. Oscillation: k=2, the values at steps 4 and 2 are 1 and -1 *)
  oscillator 2 1 0 4 == 1 /\
  oscillator 2 1 0 2 < 0 /\
  (* 2. Propagation: impulse travels, wavefront causal *)
  wave_step (1 # 4) 4 zero_field impulse 1 > 0 /\
  wave_step (1 # 4) 4 zero_field impulse 2 == 0 /\
  (* 3. Spectrum: 4 modes, least nonzero omega^2 = 2 *)
  n_modes 4 = 4%nat /\
  find_fundamental omega_sq_4 == 2 /\
  (* 4. Harmony: octave > fifth; lcm(45,32) = 1440 (tritone) *)
  consonance 2 1 > consonance 3 2 /\
  combined_period_factor 45 32 = 1440%nat /\
  (* 5. Loudness: E = A^2, inverse square *)
  sound_energy 2 == 4 * sound_energy 1 /\
  inverse_square 1 2 == 1 # 4.
Proof.
  split; [vm_compute; reflexivity |
  split; [exact zero_crossing |
  split; [exact impulse_propagates |
  split; [exact wavefront_causal |
  split; [reflexivity |
  split; [exact fundamental_chain4 |
  split; [exact octave_most_consonant |
  split; [exact tritone_period |
  split; [exact double_amplitude_quadruple_energy |
  exact inverse_square_r2]]]]]]]]].
Qed.

(**
  THE READING OF THIS SUMMARY:
  sound = propagation of repeating acts of distinction.

  ASPECT         READ WITH      FILE
  Oscillation    L2+L3+L5       Oscillation.v
  Propagation    + coupling     WavePropagation.v
  Spectrum       + P4           SoundSpectrum.v
  Harmony        L1             Harmony.v
  Loudness       square         Loudness.v
  Synthesis      all            this file

  Sound in air is a vibration of pressure.
  The reading adds what repeats and across what it is passed on:
  a graph of coupled vertices.
*)
