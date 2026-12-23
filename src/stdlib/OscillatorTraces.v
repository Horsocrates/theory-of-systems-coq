(** * OscillatorTraces.v -- A Formula and a Table Named after Matrix Traces
    Elements: osc_tr_2, osc_tr_4 (named after tr(X^2) and tr(X^4))
    Roles:    osc_tr_2 K = K(K-1) and the table osc_tr_4 are set by definition
    Rules:    values at K=2,3,4,5,6,10 and K=2..5; the matrix X is not defined here
    Status:   Stdlib
    STATUS: 15 Qed, 0 Admitted, 0 axioms
    Author: Horsocrates | Date: March 2026
*)

From Stdlib Require Import QArith Qabs Lia ZArith List.
From Stdlib Require Import Lqa.
Import ListNotations.
Open Scope Q_scope.

(* ================================================================== *)
(*  TRACE OF X^2 (ADJACENCY MATRIX SQUARED)                            *)
(*  Set to K(K-1); twice the edges of the open chain would be 2(K-1)  *)
(* ================================================================== *)

Definition osc_tr_2 (K : nat) : Q := inject_Z (Z.of_nat (K * (K - 1))).

(* ================================================================== *)
(*  TRACE OF X^4: LOOKUP TABLE                                        *)
(*  K = 2..10: tr(X^4) for X = a + a^T, numerical value, not a theorem *)
(* ================================================================== *)

Definition osc_tr_4 (K : nat) : Q :=
  match K with
  | O => 0 | S O => 0 | S (S O) => 2 | S (S (S O)) => 18
  | S (S (S (S O))) => 60 | S (S (S (S (S O)))) => 140
  | S (S (S (S (S (S O))))) => 270
  | S (S (S (S (S (S (S O)))))) => 462
  | S (S (S (S (S (S (S (S O))))))) => 728
  | S (S (S (S (S (S (S (S (S O)))))))) => 1080
  | S (S (S (S (S (S (S (S (S (S O))))))))) => 1530
  | _ => 0
  end.

(* ================================================================== *)
(*  tr(X^2) = K(K-1) CONCRETE VERIFICATION                            *)
(* ================================================================== *)

Lemma tr2_K2 : osc_tr_2 2 == 2.
Proof. vm_compute. reflexivity. Qed.

Lemma tr2_K3 : osc_tr_2 3 == 6.
Proof. vm_compute. reflexivity. Qed.

Lemma tr2_K4 : osc_tr_2 4 == 12.
Proof. vm_compute. reflexivity. Qed.

Lemma tr2_K5 : osc_tr_2 5 == 20.
Proof. vm_compute. reflexivity. Qed.

Lemma tr2_K6 : osc_tr_2 6 == 30.
Proof. vm_compute. reflexivity. Qed.

Lemma tr2_K10 : osc_tr_2 10 == 90.
Proof. vm_compute. reflexivity. Qed.

(* ================================================================== *)
(*  tr(X^4) CONCRETE VALUES                                           *)
(* ================================================================== *)

Lemma tr4_K2 : osc_tr_4 2 == 2.
Proof. vm_compute. reflexivity. Qed.

Lemma tr4_K3 : osc_tr_4 3 == 18.
Proof. vm_compute. reflexivity. Qed.

Lemma tr4_K4 : osc_tr_4 4 == 60.
Proof. vm_compute. reflexivity. Qed.

Lemma tr4_K5 : osc_tr_4 5 == 140.
Proof. vm_compute. reflexivity. Qed.

(* ================================================================== *)
(*  tr(X^4) GROWTH                                                     *)
(* ================================================================== *)

Lemma tr4_growth_3_4 : osc_tr_4 3 < osc_tr_4 4.
Proof.
  change (osc_tr_4 3) with (18 : Q).
  change (osc_tr_4 4) with (60 : Q).
  unfold Qlt. simpl. lia.
Qed.

Lemma tr4_growth_4_5 : osc_tr_4 4 < osc_tr_4 5.
Proof.
  change (osc_tr_4 4) with (60 : Q).
  change (osc_tr_4 5) with (140 : Q).
  unfold Qlt. simpl. lia.
Qed.

(* ================================================================== *)
(*  RATIO: tr(X^4) / tr(X^2)^2 for spectral width                     *)
(* ================================================================== *)

Definition trace_ratio (K : nat) : Q :=
  osc_tr_4 K / (osc_tr_2 K * osc_tr_2 K).

Lemma ratio_K2 : trace_ratio 2 == 1#2.
Proof. vm_compute. reflexivity. Qed.

Lemma ratio_K3 : trace_ratio 3 == 1#2.
Proof. vm_compute. reflexivity. Qed.

(* ================================================================== *)
(*  SYNTHESIS                                                           *)
(* ================================================================== *)

Theorem oscillator_traces_synthesis :
  (* osc_tr_2 K = K(K-1): values at K = 2, 3, 5, 10 *)
  osc_tr_2 2 == 2 /\
  osc_tr_2 3 == 6 /\
  osc_tr_2 5 == 20 /\
  osc_tr_2 10 == 90 /\
  (* tr(X^4) concrete values *)
  osc_tr_4 3 == 18 /\
  osc_tr_4 5 == 140 /\
  (* Ratio = 1/2 at K = 2 *)
  trace_ratio 2 == 1#2.
Proof.
  repeat split; vm_compute; reflexivity.
Qed.
