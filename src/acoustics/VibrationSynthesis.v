(** * VibrationSynthesis.v — One step of a wave on one vertex is next_state
    Elements: vibration-wave connection, phonon, compression, thermal
    Roles:    ONE concept (L1-L5 tension) → acoustics, QFT, thermo, compression
    Rules:    one vertex and zero damping: theorems; the others: examples (reading)
    STATUS:   11 Qed, 0 Admitted, 0 new axioms
    Author:   Horsocrates | Date: April 2026

    THE READING (only the second line has a theorem below):
    Vibration = L1-L5 tension.
    Wave = vibration + coupling (no neighbours: vibration).
    Sound = wave + perception.
    Phonon = vibration mode with an occupation number.
    Particle = phonon on distinction graph.
    Compression = mode selection.
    Thermal equilibrium = distributed tension.
    Vacuum = irreducible tension (Casimir).
*)

From Stdlib Require Import QArith Qabs Lia ZArith List.
From Stdlib Require Import Lqa.
Import ListNotations.
Open Scope Q_scope.

From ToS Require Import acoustics.VibrationCore.
From ToS Require Import acoustics.DampingAndDissipation.
From ToS Require Import acoustics.HierarchyTheorem.
From ToS Require Import acoustics.WavePropagation.
From ToS Require Import acoustics.Oscillation.
From ToS Require Import acoustics.SoundSpectrum.

(* ================================================================ *)
(*  1. VIBRATION = WAVE EQUATION FOR SINGLE VERTEX                   *)
(* ================================================================ *)

(** Wave equation with no neighbors = vibration equation *)
Lemma vibration_wave_connection :
  forall k d0 d1,
    wave_step (k / 2) 1 (fun _ => d0) (fun _ => d1) 0 ==
    next_state k d0 d1.
Proof.
  intros k d0 d1.
  unfold wave_step, next_state. simpl.
  field.
Qed.

(* ================================================================ *)
(*  2. PHONON ENERGY = FREQUENCY TIMES NUMBER                       *)
(* ================================================================ *)

(** Number of phonon modes = number of graph vertices *)
Lemma phonon_modes_finite : n_modes 64 = 64%nat.
Proof. reflexivity. Qed.

(** Phonon energy: E_k = omega_k * n_k *)
Definition phonon_energy (omega n_phonon : Q) : Q := omega * n_phonon.

Lemma zero_phonons_zero_energy : forall omega, phonon_energy omega 0 == 0.
Proof. intro. unfold phonon_energy. ring. Qed.

Lemma one_phonon_energy : phonon_energy 2 1 == 2.
Proof. unfold phonon_energy. ring. Qed.

(* ================================================================ *)
(*  3. COMPRESSION = MODE SELECTION                                  *)
(* ================================================================ *)

(** Spectral energy with truncation: keep 1 of 4 modes *)
Lemma truncated_energy :
  spectral_energy (0::1::0::0::nil) omega_sq_4 == 2.
Proof. vm_compute. reflexivity. Qed.

Lemma full_energy :
  spectral_energy (1::1::1::1::nil) omega_sq_4 == 8.
Proof. vm_compute. reflexivity. Qed.

(** Compression = choosing which tensions to keep *)
Lemma compression_loses_energy :
  spectral_energy (0::1::0::0::nil) omega_sq_4 <
  spectral_energy (1::1::1::1::nil) omega_sq_4.
Proof. vm_compute. reflexivity. Qed.

(* ================================================================ *)
(*  4. HALF-SUM OVER THE LIST OF SQUARED FREQUENCIES                *)
(* ================================================================ *)

(** Half of the sum of a list; below it is applied to the SQUARES omega^2 *)
Definition zero_point_energy (omegas : list Q) : Q :=
  fold_left (fun acc w => acc + w / 2) omegas 0.

Lemma zpe_chain4 : zero_point_energy omega_sq_4 == 4.
Proof. vm_compute. reflexivity. Qed.

(** The half-sum is > 0 (with the frequencies it is 1 + sqrt 2, a role-limit) *)
Lemma vacuum_not_silent : 0 < zero_point_energy omega_sq_4.
Proof. rewrite zpe_chain4. lra. Qed.

(* ================================================================ *)
(*  5. ZERO DAMPING AND ONE DAMPED STEP                             *)
(* ================================================================ *)

Lemma damping_connects :
  (* Zero damping: the two formulas coincide *)
  (forall k d0 d1, damped_next k 0 d0 d1 == next_state k d0 d1) /\
  (* One damped step gives -1/10 (without damping the same step gives 0) *)
  Qabs (damped_next 2 (1#10) 0 1) < 1.
Proof.
  split; [exact undamped_is_standard | exact damped_decreasing].
Qed.

(* ================================================================ *)
(*  GRAND SYNTHESIS                                                  *)
(* ================================================================ *)

Theorem vibration_grand_synthesis :
  (* 1. Vibration = single-vertex wave equation *)
  (forall k d0 d1,
    wave_step (k/2) 1 (fun _ => d0) (fun _ => d1) 0 == next_state k d0 d1) /\
  (* 2. n_modes 64 = 64 (by definition) *)
  n_modes 64 = 64%nat /\
  (* 3. Compression loses energy (mode selection) *)
  spectral_energy [0;1;0;0] omega_sq_4 < spectral_energy [1;1;1;1] omega_sq_4 /\
  (* 4. The half-sum of omega^2 is positive *)
  0 < zero_point_energy omega_sq_4 /\
  (* 5. Zero damping gives next_state; one damped step *)
  (forall k d0 d1, damped_next k 0 d0 d1 == next_state k d0 d1) /\
  Qabs (damped_next 2 (1#10) 0 1) < 1.
Proof.
  split; [exact vibration_wave_connection |
  split; [reflexivity |
  split; [exact compression_loses_energy |
  split; [exact vacuum_not_silent |
  split; [exact undamped_is_standard |
  exact damped_decreasing]]]]].
Qed.

(**
  EXAMPLES FROM SIX DOMAINS (one word, no common object yet):

  DOMAIN              EXAMPLE                   FILE
  Acoustics           wave on graph             WavePropagation.v
  Quantum field       frequency times number    this file
  Thermodynamics      half-sum of the list      this file (zpe)
  Data compression    mode selection            this file
  Vacuum physics      half-sum is positive      this file (vacuum_not_silent)
  Music theory        frequency ratios          Harmony.v

  Intended reading: vibration = L1-L5 tension.
  A common object with these six as cases: horizon.
*)
