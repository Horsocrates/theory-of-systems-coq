(** * EdgeStates.v — inequalities between given band numbers
    Elements: bulk_energy_max = 3, bulk_energy_min = -1, edge_eigenvalue = 0
    Roles:    Given numbers; no operator and no spectrum is built here
    Rules:    -1 < 0 < 3; width 4; the bulk-boundary correspondence is a horizon
    Status:   Stdlib — Six Directions Phase 2, Section E6
    STATUS: 10 Qed, 0 Admitted, 0 new axioms
    Author: Horsocrates | Date: March 2026
*)

From Stdlib Require Import QArith Qabs.
From Stdlib Require Import Lqa.
Open Scope Q_scope.

(* ================================================================== *)
(*  PART I: BULK ENERGY BOUNDS FROM d_z                                *)
(*  For m=1: d_z ranges from -1 (at M point) to 3 (at Gamma)         *)
(* ================================================================== *)

Definition bulk_energy_max : Q := 3.
Definition bulk_energy_min : Q := -(1).

Lemma bulk_energy_max_positive : 0 < bulk_energy_max.
Proof. unfold bulk_energy_max. lra. Qed.

Lemma bulk_energy_min_negative : bulk_energy_min < 0.
Proof. unfold bulk_energy_min. lra. Qed.

(* The width of the interval of d_z values, from bulk_energy_min to bulk_energy_max *)
Definition bulk_gap_width : Q := bulk_energy_max - bulk_energy_min.

Lemma bulk_gap_width_eq : bulk_gap_width == 4.
Proof.
  unfold bulk_gap_width, bulk_energy_max, bulk_energy_min.
  ring.
Qed.

(* ================================================================== *)
(*  PART II: EDGE STATE                                                 *)
(*  edge_eigenvalue is set to 0 by definition; 0 lies between -1 and 3 *)
(* ================================================================== *)

Definition edge_eigenvalue : Q := 0.

Lemma edge_in_gap_lower : bulk_energy_min < edge_eigenvalue.
Proof. unfold bulk_energy_min, edge_eigenvalue. lra. Qed.

Lemma edge_in_gap_upper : edge_eigenvalue < bulk_energy_max.
Proof. unfold bulk_energy_max, edge_eigenvalue. lra. Qed.

(* ================================================================== *)
(*  PART III: TWO PAIRS OF ENTERED COUNTS                               *)
(*  Both sides are entered by hand; the correspondence is a horizon    *)
(*  For m=1 both counts are set to 1                                  *)
(* ================================================================== *)

Definition edge_count_m1 : nat := 1%nat.
Definition chern_abs_m1 : nat := 1%nat.

Lemma entered_counts_m1_equal : edge_count_m1 = chern_abs_m1.
Proof. reflexivity. Qed.

(* For m=3 both counts are set to 0 *)
Definition edge_count_m3 : nat := 0%nat.
Definition chern_abs_m3 : nat := 0%nat.

Lemma entered_counts_m3_equal : edge_count_m3 = chern_abs_m3.
Proof. reflexivity. Qed.

(* ================================================================== *)
(*  PART IV: GAP PROTECTION                                             *)
(*  gap_open tests the sign of a number; protection is not stated      *)
(* ================================================================== *)

Definition gap_open (gap : Q) : bool :=
  match Qnum gap with
  | Zpos _ => true
  | _ => false
  end.

Lemma gap_open_4 : gap_open 4 = true.
Proof. reflexivity. Qed.

Lemma gap_closed_0 : gap_open 0 = false.
Proof. reflexivity. Qed.

(* ================================================================== *)
(*  SYNTHESIS                                                           *)
(* ================================================================== *)

Theorem edge_states_synthesis :
  bulk_gap_width == 4 /\
  bulk_energy_min < edge_eigenvalue /\
  edge_eigenvalue < bulk_energy_max /\
  edge_count_m1 = chern_abs_m1 /\
  edge_count_m3 = chern_abs_m3.
Proof.
  split; [exact bulk_gap_width_eq|].
  split; [exact edge_in_gap_lower|].
  split; [exact edge_in_gap_upper|].
  split; [exact entered_counts_m1_equal|].
  exact entered_counts_m3_equal.
Qed.
