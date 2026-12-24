(** * ThermodynamicComparison.v — Three typed-in lattice fractions and their bounds
    Elements: plaquette_local, comparison_summary
    Roles:    finite-M values; outside numbers occur in comments only
    Rules:    each value > 0; plaquette_b1_M3 and gap_b1 are < 1; beta=1 below beta=2
    Status:   Stdlib
    STATUS: 7 Qed, 0 Admitted, 0 new axioms
    Author: Horsocrates | Date: March 2026
*)

From Stdlib Require Import QArith Lia ZArith.
From Stdlib Require Import Lqa.
From ToS Require Import stdlib.ExactPartitionFunction.

Open Scope Q_scope.

(* ================================================================== *)
(*  COMPARISON TABLE (all exact Q values)                              *)
(* ================================================================== *)

(** Replicate plaquette and gap values locally *)

(** beta=1, M=3: plaquette = 10417/23336 = 0.44639; full series I1/I0 = 0.44639 *)
Definition plaquette_b1_M3 : Q := 10417 # 23336.

(** beta=2, M=2: plaquette = 19/27 = 0.7037; full series I1/I0 = 0.6978 *)
Definition plaquette_b2_M2 : Q := 19 # 27.

(** Gap at beta=1, M=0: 289/384 = 0.7526; the full series give about 0.997 *)
Definition gap_b1 : Q := 289 # 384.

(** Plaquette is positive and < 1 *)
Lemma plaquette_b1_pos : 0 < plaquette_b1_M3.
Proof. unfold plaquette_b1_M3. lra. Qed.

Lemma plaquette_b1_lt1 : plaquette_b1_M3 < 1.
Proof. unfold plaquette_b1_M3. lra. Qed.

Lemma plaquette_b2_pos : 0 < plaquette_b2_M2.
Proof. unfold plaquette_b2_M2. lra. Qed.

(** Two values compared: beta=1 (M=3) below beta=2 (M=2); larger beta is colder *)
Theorem plaquette_monotone :
  plaquette_b1_M3 < plaquette_b2_M2.
Proof. unfold plaquette_b1_M3, plaquette_b2_M2. lra. Qed.

(** Gap is positive *)
Lemma gap_b1_pos : 0 < gap_b1.
Proof. unfold gap_b1. lra. Qed.

(** Gap < 1 (sublinear) *)
Lemma gap_b1_lt1 : gap_b1 < 1.
Proof. unfold gap_b1. lra. Qed.

(** COMPARISON WITH THE FULL BESSEL SERIES (numerical values, not theorems):

  Observable        file (exact Q)   full series   Deviation
  ----------------------------------------------------------------
  <P>(beta=1,M=3)  10417/23336      0.44639       0.0004%
  <P>(beta=2,M=2)  19/27            0.69777       0.85%
  gap(beta=1,M=0)  289/384          0.9973        25%
  sigma(beta=1,M=5): no lemma about it in this file

  The fractions are typed in; the lemmas give their bounds.
  The deviations shrink with larger M and are not estimated here. *)

Theorem comparison_summary :
  plaquette_b1_M3 == 10417 # 23336 /\
  plaquette_b2_M2 == 19 # 27 /\
  gap_b1 == 289 # 384 /\
  plaquette_b1_M3 < plaquette_b2_M2.
Proof.
  split; [|split; [|split]].
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - exact plaquette_monotone.
Qed.
