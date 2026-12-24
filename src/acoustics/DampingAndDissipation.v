(** * DampingAndDissipation.v — Damped recurrence and shares of coupling
    Elements: damped_next, energy_radiated, damping_from_coupling
    Roles:    coupling to environment → energy leaks → amplitude decays
    Rules:    damping = wave emission (reading); in the file: γ is given
    STATUS:   13 Qed, 0 Admitted, 0 new axioms
    Author:   Horsocrates | Date: April 2026

    INTENDED READING: damping is vibration becoming a wave.
    Undamped: L1-L5 tension stays LOCAL (the oscillation does not fade).
    Damped: energy flows OUT to coupled neighbors; silence = tension over all DOF.
    In the file: a recurrence with a given γ, and the share k_env/(k_internal + k_env).
    No lemma links the share to γ; no wave occurs.
*)

From Stdlib Require Import QArith Qabs Lia ZArith.
From Stdlib Require Import Lqa.
Open Scope Q_scope.

From ToS Require Import acoustics.VibrationCore.

(* ================================================================ *)
(*  DAMPED OSCILLATOR                                                *)
(* ================================================================ *)

Definition damped_next (k gamma d_prev d_curr : Q) : Q :=
  (2 - k - gamma) * d_curr - (1 - gamma) * d_prev.

Definition energy_radiated (E_initial E_remaining : Q) : Q :=
  E_initial - E_remaining.

Definition damping_from_coupling (k_internal k_env : Q) : Q :=
  k_env / (k_internal + k_env).

(* ================================================================ *)
(*  ZERO DAMPING = STANDARD OSCILLATOR                              *)
(* ================================================================ *)

(** gamma=0 reduces to standard oscillator *)
Lemma undamped_is_standard : forall k d0 d1,
  damped_next k 0 d0 d1 == next_state k d0 d1.
Proof. intros. unfold damped_next, next_state. ring. Qed.

Lemma undamped_k2_period :
  damped_next 2 0 0 1 == 0 /\
  damped_next 2 0 1 0 == -(1).
Proof. unfold damped_next. split; ring. Qed.

(* ================================================================ *)
(*  DAMPED VALUES                                                   *)
(* ================================================================ *)

(** γ = 1/10, k = 2: the next value is -1/10 (with γ = 0 it is 0) *)
Lemma damped_decreasing :
  let g := 1 # 10 in
  let d1 := damped_next 2 g 0 1 in
  Qabs d1 < 1.
Proof.
  unfold damped_next. vm_compute. reflexivity.
Qed.

(** Concrete damped values for gamma=1/4 *)
Lemma damped_g14_d1 : damped_next 2 (1#4) 0 1 == -(1#4).
Proof. unfold damped_next. vm_compute. reflexivity. Qed.

Lemma damped_g14_d2 : damped_next 2 (1#4) 1 (-(1#4)) == -(11#16).
Proof. unfold damped_next. vm_compute. reflexivity. Qed.

(** Heavy damping gamma=1/2 *)
Lemma damped_g12_d1 : damped_next 2 (1#2) 0 1 == -(1#2).
Proof. unfold damped_next. vm_compute. reflexivity. Qed.

(* ================================================================ *)
(*  DAMPING FROM COUPLING                                            *)
(* ================================================================ *)

Lemma damping_weak_coupling :
  damping_from_coupling 2 (1 # 10) == 1 # 21.
Proof. unfold damping_from_coupling. vm_compute. reflexivity. Qed.

Lemma damping_equal_coupling :
  damping_from_coupling 1 1 == 1 # 2.
Proof. unfold damping_from_coupling. vm_compute. reflexivity. Qed.

Lemma damping_strong_coupling :
  damping_from_coupling 1 9 == 9 # 10.
Proof. unfold damping_from_coupling. vm_compute. reflexivity. Qed.

(** The share grows from 1/2 to 9/10 when k_env grows from 1 to 9 *)
Lemma stronger_coupling_more_damping :
  damping_from_coupling 1 1 < damping_from_coupling 1 9.
Proof. unfold damping_from_coupling. vm_compute. reflexivity. Qed.

(* ================================================================ *)
(*  ENERGY ACCOUNTING                                                *)
(* ================================================================ *)

(** Radiated energy = initial - remaining *)
Lemma energy_accounting :
  energy_radiated 10 3 == 7.
Proof. unfold energy_radiated. ring. Qed.

Lemma no_damping_no_radiation :
  energy_radiated 10 10 == 0.
Proof. unfold energy_radiated. ring. Qed.

(* ================================================================ *)
(*  SYNTHESIS                                                        *)
(* ================================================================ *)

Theorem damping_synthesis :
  (* Undamped = standard oscillator *)
  (forall k d0 d1, damped_next k 0 d0 d1 == next_state k d0 d1) /\
  (* One damped value has modulus below 1 *)
  Qabs (damped_next 2 (1#10) 0 1) < 1 /\
  (* The share of k_env grows from 1/2 to 9/10 *)
  damping_from_coupling 1 1 < damping_from_coupling 1 9 /\
  (* No damping → no radiation *)
  energy_radiated 10 10 == 0.
Proof.
  split; [exact undamped_is_standard |
  split; [exact damped_decreasing |
  split; [exact stronger_coupling_more_damping |
  exact no_damping_no_radiation]]].
Qed.
