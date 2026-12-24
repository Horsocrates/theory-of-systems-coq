(** * SoundSpectrum.v — A typed-in spectrum for the cycle of four vertices
    Elements: modes, squared eigenfrequencies, spectral energy
    Roles:    P4 (finite graph) → finite modes → quantized frequency
    Rules:    n_modes N := N (by definition), omega_k^2 is a typed-in list
    STATUS:   9 Qed, 0 Admitted, 0 new axioms
    Author:   Horsocrates | Date: April 2026

    NORMAL MODES:
    Cycle of 4 vertices: four values omega^2 = 0, 2, 4, 2 are typed in.
    Each mode = one pure tone; the file keeps its squared frequency.
    The expansion of a sound over the modes is not stated here.
    P4: finite graph → finite modes → DISCRETE spectrum (intended reading).
*)

From Stdlib Require Import QArith Lia ZArith List.
From Stdlib Require Import Lqa.
Import ListNotations.
Open Scope Q_scope.

(* ================================================================ *)
(*  EIGENFREQUENCIES ON CHAIN                                        *)
(* ================================================================ *)

(** For C_4: Laplacian eigenvalues {0, 2, 4, 2} = omega^2 *)
Definition omega_sq_4 : list Q := [0; 2; 4; 2].

Definition n_modes (N : nat) : nat := N.

Lemma four_modes : n_modes 4 = 4%nat.
Proof. reflexivity. Qed.

(** Fundamental = smallest nonzero omega^2 *)
Definition qlt_bool (a b : Q) : bool :=
  match Qcompare a b with Lt => true | _ => false end.

Definition qeq_bool (a b : Q) : bool :=
  match Qcompare a b with Eq => true | _ => false end.

Fixpoint find_fundamental (l : list Q) : Q :=
  match l with
  | nil => 0
  | x :: xs =>
    let f := find_fundamental xs in
    if qlt_bool 0 x then
      if qeq_bool f 0 then x
      else if qlt_bool x f then x else f
    else f
  end.

Lemma fundamental_chain4 : find_fundamental omega_sq_4 == 2.
Proof. vm_compute. reflexivity. Qed.

(** Largest value of omega^2 in the list *)
Fixpoint find_max (l : list Q) : Q :=
  match l with
  | nil => 0
  | x :: xs => let m := find_max xs in if qlt_bool m x then x else m
  end.

Lemma max_freq_chain4 : find_max omega_sq_4 == 4.
Proof. vm_compute. reflexivity. Qed.

(* ================================================================ *)
(*  SPECTRAL ENERGY                                                  *)
(* ================================================================ *)

(** Sum of A_k^2 * w_k; below the list w is omega_sq_4, that is omega^2 *)
Fixpoint spectral_energy_aux (amps omegas : list Q) : Q :=
  match amps, omegas with
  | a :: as_, w :: ws => a * a * w + spectral_energy_aux as_ ws
  | _, _ => 0
  end.

Definition spectral_energy (amps omegas : list Q) : Q :=
  spectral_energy_aux amps omegas.

(** Amplitudes 1, 1, 1, 1: the sum of omega^2 is 8 *)
Lemma spectral_energy_equal_amps :
  spectral_energy [1; 1; 1; 1] omega_sq_4 == 8.
Proof. vm_compute. reflexivity. Qed.

(** Amplitudes 0, 0, 0, 0: the sum is 0 *)
Lemma spectral_energy_silent :
  spectral_energy [0; 0; 0; 0] omega_sq_4 == 0.
Proof. vm_compute. reflexivity. Qed.

(** Single mode active: A^2 * omega^2 = 9 * 2 *)
Lemma single_mode_energy :
  spectral_energy [0; 3; 0; 0] omega_sq_4 == 18.
Proof. vm_compute. reflexivity. Qed.

(* ================================================================ *)
(*  P4: FINITE GRAPH → FINITE SPECTRUM                               *)
(* ================================================================ *)

Lemma spectrum_size : length omega_sq_4 = 4%nat.
Proof. reflexivity. Qed.

Lemma modes_eq_vertices : n_modes 4 = length omega_sq_4.
Proof. reflexivity. Qed.

(* ================================================================ *)
(*  SYNTHESIS                                                        *)
(* ================================================================ *)

Theorem sound_spectrum_synthesis :
  (* 4 vertices → 4 modes *)
  n_modes 4 = 4%nat /\
  (* Smallest positive omega^2 is 2 (omega = sqrt 2 is a role-limit) *)
  find_fundamental omega_sq_4 == 2 /\
  (* Largest omega^2 is 4 *)
  find_max omega_sq_4 == 4 /\
  (* Energy with equal amplitudes *)
  spectral_energy [1; 1; 1; 1] omega_sq_4 == 8 /\
  (* Silence = no energy *)
  spectral_energy [0; 0; 0; 0] omega_sq_4 == 0.
Proof.
  split; [reflexivity |
  split; [exact fundamental_chain4 |
  split; [exact max_freq_chain4 |
  split; [exact spectral_energy_equal_amps |
  exact spectral_energy_silent]]]].
Qed.
