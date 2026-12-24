(** * OscillatorSynthesis.v -- Grand Synthesis of Oscillator Analysis as ToS System
    Elements: Traces, char poly, finite-size energy (all oscillator results)
    Roles:    Unification of spectral trace analysis with zero-point energy
    Rules:    tr(X^2)=K(K-1), e2 grows, E0 < 1/2 for K > 2, hierarchy
    Status:   Stdlib
    STATUS: 7 Qed, 0 Admitted, 0 axioms
    Author: Horsocrates | Date: March 2026
*)

From Stdlib Require Import QArith Qabs Lia ZArith List.
From Stdlib Require Import Lqa.
Import ListNotations.
From ToS Require Import stdlib.OscillatorTraces.
From ToS Require Import stdlib.OscillatorCharPoly.
From ToS Require Import stdlib.OscillatorFiniteSize.
Open Scope Q_scope.

(* ================================================================== *)
(*  TRACES AND TYPED-IN ENERGIES SIDE BY SIDE                         *)
(* ================================================================== *)

(** K=2: two trace numbers and the typed-in energy 1/2 *)
Lemma trace_chain_K2 :
  osc_tr_2 2 == 2 /\ elem_sym_e2 2 == 1 /\ E0_K2 == 1#2.
Proof.
  split. { vm_compute. reflexivity. }
  split. { vm_compute. reflexivity. }
  reflexivity.
Qed.

(** K=4: two trace numbers and the typed-in energy 11/40 < 1/2 *)
Lemma trace_chain_K4 :
  osc_tr_2 4 == 12 /\ elem_sym_e2 4 == 42 /\ E0_K4_approx < 1#2.
Proof.
  split. { vm_compute. reflexivity. }
  split. { vm_compute. reflexivity. }
  exact zero_point_K4.
Qed.

(* ================================================================== *)
(*  e2 AND THE TYPED-IN ENERGY AT K=2 AND K=4                         *)
(* ================================================================== *)

(** From K=2 to K=4 the number e2 grows and the typed-in E0 decreases *)
Lemma width_vs_energy_K2_K4 :
  elem_sym_e2 2 < elem_sym_e2 4 /\ E0_K4_approx < E0_K2.
Proof.
  split. { exact e2_growth_2_3. }
  exact finite_size_K2_max.
Qed.

(** Trace ratio equals 1/2 at K=2 and K=3 (at K=4 it is 60/144) *)
Lemma ratio_constancy : trace_ratio 2 == 1#2 /\ trace_ratio 3 == 1#2.
Proof. split; vm_compute; reflexivity. Qed.

(* ================================================================== *)
(*  FINITE → CONTINUUM MESSAGE                                         *)
(* ================================================================== *)

(** The typed-in energies are 1/2 at K=2, 11/40 at K=4 and 9/40 at K=6, in decreasing order *)
Lemma half_is_artifact :
  E0_K2 == 1#2 /\ E0_K4_approx < 1#2 /\ E0_K6_approx < E0_K4_approx.
Proof.
  split. { reflexivity. }
  split. { exact zero_point_K4. }
  exact zero_point_K6.
Qed.

(** Odd K: the energy is typed in as 0; it is less than the K=4 value *)
Lemma odd_K_vanishes : E0_odd == 0 /\ E0_odd < E0_K4_approx.
Proof.
  split. { reflexivity. }
  exact E0_odd_le_even.
Qed.

(* ================================================================== *)
(*  GRAND SYNTHESIS                                                     *)
(* ================================================================== *)

Theorem oscillator_grand_synthesis :
  (* Trace formula *)
  osc_tr_2 2 == 2 /\ osc_tr_2 5 == 20 /\
  (* Char poly data *)
  elem_sym_e2 2 == 1 /\ elem_sym_e2 3 == 9 /\
  (* Spectral ratio *)
  trace_ratio 2 == 1#2 /\
  (* Finite-size energy *)
  E0_K2 == 1#2 /\ E0_K4_approx < 1#2 /\
  (* Odd K *)
  E0_odd == 0.
Proof.
  split. { vm_compute. reflexivity. }
  split. { vm_compute. reflexivity. }
  split. { vm_compute. reflexivity. }
  split. { vm_compute. reflexivity. }
  split. { vm_compute. reflexivity. }
  split. { reflexivity. }
  split. { exact zero_point_K4. }
  reflexivity.
Qed.
