(** * SecondLaw.v — One step of energy exchange between two modes
    Elements: coupled_step, active_modes, energy_variance_simple
    Roles:    coupling between modes → amplitude flows high→low (one step)
    Rules:    the rule of flow is given; the second law itself: horizon
    STATUS:   9 Qed, 0 Admitted, 0 new axioms
    Author:   Horsocrates | Date: April 2026


    INTENDED READING: coupling moves energy from high to low amplitude,
    until the amplitudes are equal; equal amplitudes = equilibrium.
    In the file: the rule coupled_step is GIVEN, one step is computed.

    From (2, 0) with coupling 1/4 it gives (9/5, 1); the sum of squares changes.
*)

From Stdlib Require Import QArith Qabs Lia ZArith List.
From Stdlib Require Import Lqa.
Import ListNotations.
Open Scope Q_scope.

From ToS Require Import thermal.ThermalFromModes.

(* ================================================================ *)
(*  COUPLED ENERGY FLOW                                              *)
(* ================================================================ *)

(** Simple 2-mode coupling: energy flows from high to low *)
Definition coupled_step (A1 A2 coupling : Q) : Q * Q :=
  let flow := coupling * (A1 * A1 - A2 * A2) in
  (A1 - flow / (2 * A1 + 1), A2 + flow / (2 * A2 + 1)).

(** Uncoupled: no change *)
Lemma uncoupled_no_flow :
  let '(a, b) := coupled_step 2 0 0 in a == 2 /\ b == 0.
Proof. unfold coupled_step. vm_compute. split; reflexivity. Qed.

(** Coupled: energy flows from high to low *)
Lemma coupled_flow :
  let '(A1', A2') := coupled_step 2 0 (1#4) in
  A1' < 2 /\ A2' > 0.
Proof.
  unfold coupled_step. vm_compute. split; reflexivity.
Qed.

(** Gap decreases after coupling *)
Lemma gap_decreases :
  let '(A1', A2') := coupled_step 2 0 (1#4) in
  A1' - A2' < 2 - 0.
Proof. unfold coupled_step. vm_compute. reflexivity. Qed.

(* ================================================================ *)
(*  COUNT OF ACTIVE MODES                                           *)
(* ================================================================ *)

(** Before coupling: [2, 0] → 1 active mode *)
Lemma before_coupling_entropy :
  active_modes ((2:Q) :: (0:Q) :: nil) (1#10) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

(** The typed-in state (3/2, 1/2) has 2 active modes, as has (9/5, 1) *)
Lemma after_coupling_entropy :
  active_modes (Qmake 3 2 :: Qmake 1 2 :: nil) (1#10) = 2%nat.
Proof. vm_compute. reflexivity. Qed.

Lemma entropy_increases :
  (active_modes ((2:Q) :: (0:Q) :: nil) (1#10) < active_modes (Qmake 3 2 :: Qmake 1 2 :: nil) (1#10))%nat.
Proof. vm_compute. lia. Qed.

(* ================================================================ *)
(*  EQUAL AMPLITUDES                                                *)
(* ================================================================ *)

Lemma equilibrium_zero_variance :
  energy_variance_simple [1; 1; 1; 1] == 0.
Proof. exact thermal_low_variance. Qed.

(** At equilibrium: no net flow (gap = 0) *)
Lemma equilibrium_no_flow :
  let '(A1', A2') := coupled_step 1 1 (1#4) in
  A1' == A2'.
Proof. unfold coupled_step. vm_compute. reflexivity. Qed.

(* ================================================================ *)
(*  SYNTHESIS                                                        *)
(* ================================================================ *)

Theorem second_law_synthesis :
  (* Coupling creates flow *)
  (let '(A1', A2') := coupled_step 2 0 (1#4) in A1' < 2) /\
  (* Gap decreases *)
  (let '(A1', A2') := coupled_step 2 0 (1#4) in A1' - A2' < 2) /\
  (* More active modes in the second state: 1 < 2 *)
  (active_modes ((2:Q) :: (0:Q) :: nil) (1#10) < active_modes (Qmake 3 2 :: Qmake 1 2 :: nil) (1#10))%nat /\
  (* Equilibrium: zero variance *)
  energy_variance_simple [1; 1; 1; 1] == 0 /\
  (* Equilibrium: no net flow *)
  (let '(A1', A2') := coupled_step 1 1 (1#4) in A1' == A2').
Proof.
  split; [vm_compute; reflexivity |
  split; [vm_compute; reflexivity |
  split; [exact entropy_increases |
  split; [exact equilibrium_zero_variance |
  vm_compute; reflexivity]]]].
Qed.
