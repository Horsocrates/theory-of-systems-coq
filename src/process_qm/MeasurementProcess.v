(** * MeasurementProcess.v — The list with a single 1 at place k, named post-measurement
    Elements: post_measurement, inner_product, min_uncertainty
    Roles:    post_measurement N k = the state of N places with 1 at place k
    Rules:    the state before the measurement does not enter the definition
    STATUS:   12 Qed, 0 Admitted, 0 new axioms
    Author:   Horsocrates | Date: April 2026
*)

From Stdlib Require Import QArith Qabs Lia ZArith List.
From Stdlib Require Import Lqa.
Import ListNotations.
Open Scope Q_scope.

From ToS Require Import process_qm.QuantumFromVibration.

(* ================================================================ *)
(*  POST-MEASUREMENT STATE                                           *)
(* ================================================================ *)

(** The state named after a measurement of mode k: 1 at place k, 0 elsewhere *)
Definition post_measurement (N k : nat) : QState :=
  List.map (fun i => if (i =? k)%nat then 1 else 0) (List.seq 0 N).

Lemma post_meas_0 : post_measurement 4 0 = [1; 0; 0; 0].
Proof. vm_compute. reflexivity. Qed.

Lemma post_meas_2 : post_measurement 4 2 = [0; 0; 1; 0].
Proof. vm_compute. reflexivity. Qed.

Lemma post_meas_normalized : is_normalized (post_measurement 4 0).
Proof. unfold is_normalized, norm_sq. vm_compute. reflexivity. Qed.

(** Post-measurement, N = 4 and k = 2: probability 1 at place 2 *)
Lemma post_meas_certain :
  measurement_probability (post_measurement 4 2) 2 == 1.
Proof. vm_compute. reflexivity. Qed.

(** Post-measurement, N = 4 and k = 2: probability 0 at place 0 *)
Lemma post_meas_zero_other :
  measurement_probability (post_measurement 4 2) 0 == 0.
Proof. vm_compute. reflexivity. Qed.

(* ================================================================ *)
(*  INNER PRODUCT OVER Q (EXACT)                                     *)
(* ================================================================ *)

Fixpoint inner_product (psi phi : QState) : Q :=
  match psi, phi with
  | a :: as_, b :: bs => a * b + inner_product as_ bs
  | _, _ => 0
  end.

Lemma ip_self_ground : inner_product ground_state ground_state == 1.
Proof. vm_compute. reflexivity. Qed.

Lemma ip_orthogonal : inner_product ground_state mode1_state == 0.
Proof. vm_compute. reflexivity. Qed.

Lemma ip_exact : inner_product [1; 2; 3; 4] [5; 6; 7; 8] == 70.
Proof. vm_compute. reflexivity. Qed.

(* ================================================================ *)
(*  UNCERTAINTY FROM FINITE N                                        *)
(* ================================================================ *)

(** The number 1/(2N), named minimal uncertainty; at N = 4 it is 1/8 *)
Definition min_uncertainty (N : nat) : Q :=
  1 / inject_Z (Z.of_nat (2 * N)).

Lemma uncertainty_N4 : min_uncertainty 4 == 1 # 8.
Proof. unfold min_uncertainty. vm_compute. reflexivity. Qed.

Lemma uncertainty_N8 : min_uncertainty 8 == 1 # 16.
Proof. unfold min_uncertainty. vm_compute. reflexivity. Qed.

(** One comparison: 1/16 at N = 8 is below 1/8 at N = 4 *)
Lemma finer_less_uncertainty :
  min_uncertainty 8 < min_uncertainty 4.
Proof. vm_compute. reflexivity. Qed.

(* ================================================================ *)
(*  SYNTHESIS                                                        *)
(* ================================================================ *)

Theorem measurement_synthesis :
  (* Post-measurement state is pure mode *)
  measurement_probability (post_measurement 4 2) 2 == 1 /\
  measurement_probability (post_measurement 4 2) 0 == 0 /\
  (* Orthogonal modes give ip = 0 *)
  inner_product ground_state mode1_state == 0 /\
  (* One comparison: N = 8 and N = 4 *)
  min_uncertainty 8 < min_uncertainty 4.
Proof.
  split; [exact post_meas_certain |
  split; [exact post_meas_zero_other |
  split; [exact ip_orthogonal |
  exact finer_less_uncertainty]]].
Qed.
