(** * BerryPhase.v -- Product of overlaps around a loop of four given states
    Elements: ground states gs_0..gs_3, overlaps, Berry product
    Roles:    product of inner products around the loop; no argument or phase is defined
    Rules:    the product is -1, its square is 1; the spinor reading is not proved here
    Status:   Stdlib
    STATUS: 13 Qed, 0 Admitted, 0 axioms
    Author: Horsocrates | Date: March 2026
*)

From Stdlib Require Import QArith Qabs Lia ZArith List.
From Stdlib Require Import Lqa.
Import ListNotations.
From ToS Require Import stdlib.ProcessHilbert.
Open Scope Q_scope.

(* ================================================================== *)
(*  PART I: GROUND STATES AT FOUR PARAMETER VALUES                     *)
(* ================================================================== *)

(* Four states given by lists; no Hamiltonian is defined in this file *)
Definition gs_0 : PState := [0; 1].     (* |down> *)
Definition gs_1 : PState := [1; -(1)].  (* |+> - |-> *)
Definition gs_2 : PState := [1; 0].     (* |up> *)
Definition gs_3 : PState := [1; 1].     (* |+> + |-> *)

(* ================================================================== *)
(*  PART II: OVERLAPS (inner products)                                  *)
(* ================================================================== *)

Lemma overlap_01 : inner gs_0 gs_1 == -(1).
Proof. vm_compute. reflexivity. Qed.

Lemma overlap_12 : inner gs_1 gs_2 == 1.
Proof. vm_compute. reflexivity. Qed.

Lemma overlap_23 : inner gs_2 gs_3 == 1.
Proof. vm_compute. reflexivity. Qed.

Lemma overlap_30 : inner gs_3 gs_0 == 1.
Proof. vm_compute. reflexivity. Qed.

(* ================================================================== *)
(*  PART III: BERRY PRODUCT = product of overlaps around cycle          *)
(* ================================================================== *)

Definition berry_product : Q :=
  inner gs_0 gs_1 * inner gs_1 gs_2 * inner gs_2 gs_3 * inner gs_3 gs_0.

Lemma berry_product_eq : berry_product == -(1).
Proof. vm_compute. reflexivity. Qed.

(* The argument of -1, the phase pi, is not defined in this file *)
(* The product of overlaps around the loop is -1 *)

(* ================================================================== *)
(*  PART IV: THE SQUARE OF THE PRODUCT IS +1                          *)
(* ================================================================== *)

Definition double_cycle : Q := berry_product * berry_product.

Lemma double_cycle_eq : double_cycle == 1.
Proof. vm_compute. reflexivity. Qed.

(* Going around the loop twice restores the original sign *)
(* The formula squares -1; a reading as a rotation by an angle is a horizon *)

(* ================================================================== *)
(*  PART V: NORM COMPUTATIONS                                          *)
(* ================================================================== *)

Lemma norm_gs_0 : norm_sq gs_0 == 1.
Proof. vm_compute. reflexivity. Qed.

Lemma norm_gs_1 : norm_sq gs_1 == 2.
Proof. vm_compute. reflexivity. Qed.

Lemma norm_gs_2 : norm_sq gs_2 == 1.
Proof. vm_compute. reflexivity. Qed.

Lemma norm_gs_3 : norm_sq gs_3 == 2.
Proof. vm_compute. reflexivity. Qed.

(* ================================================================== *)
(*  PART VI: ORTHOGONALITY                                              *)
(* ================================================================== *)

Lemma gs_02_orthogonal : inner gs_0 gs_2 == 0.
Proof. vm_compute. reflexivity. Qed.

Lemma gs_13_inner : inner gs_1 gs_3 == 0.
Proof. vm_compute. reflexivity. Qed.

(* gs_0 ⊥ gs_2 and gs_1 ⊥ gs_3: antipodal states are orthogonal *)

(* ================================================================== *)
(*  SYNTHESIS                                                           *)
(* ================================================================== *)

Theorem berry_phase_synthesis :
  (* Overlaps *)
  inner gs_0 gs_1 == -(1) /\
  inner gs_1 gs_2 == 1 /\
  inner gs_2 gs_3 == 1 /\
  inner gs_3 gs_0 == 1 /\
  (* Berry product = -1 *)
  berry_product == -(1) /\
  (* The square of the product is +1 *)
  double_cycle == 1.
Proof.
  repeat split; vm_compute; reflexivity.
Qed.
