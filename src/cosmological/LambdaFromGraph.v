(** * LambdaFromGraph.v — Average vacuum energy per mode
    Elements: vacuum_density, density for N=2,4,8
    Roles:    vacuum energy distributed over modes → finite density
    Rules:    E/N = 1/2 for the pairs (1,2), (2,4), (4,8)
    STATUS:   11 Qed, 0 Admitted, 0 new axioms
    Author:   Horsocrates | Date: April 2026

    THE COSMOLOGICAL CONSTANT PROBLEM (background): the estimated vacuum energy
    per VOLUME exceeds the observed one by ~10^120 (numerical value, not a theorem).
    INTENDED READING: on a graph the energy is distributed over the modes.
    In the file: the average PER MODE, E/N; it stays 1/2 when E and N double.
    The energy per volume, and the constant itself: horizon.
*)

From Stdlib Require Import QArith Qabs Lia ZArith List.
From Stdlib Require Import Lqa.
Import ListNotations.
Open Scope Q_scope.

(* ================================================================ *)
(*  VACUUM DENSITY                                                   *)
(* ================================================================ *)

(** Vacuum energy density: total vacuum energy divided by number of modes *)
Definition vacuum_density (E_vac : Q) (N : nat) : Q :=
  E_vac / inject_Z (Z.of_nat N).

(** Concrete densities for CasimirFromGraph-like values:
    N=2: E_vac=1, N=4: E_vac=2, N=8: E_vac=4
    All give density = 1/2 *)

Lemma density_2 : vacuum_density 1 2 == 1#2.
Proof. vm_compute. reflexivity. Qed.

Lemma density_4 : vacuum_density 2 4 == 1#2.
Proof. vm_compute. reflexivity. Qed.

Lemma density_8 : vacuum_density 4 8 == 1#2.
Proof. vm_compute. reflexivity. Qed.

(* ================================================================ *)
(*  DENSITY BOUNDED                                                  *)
(* ================================================================ *)

(** The density for E = 1, N = 2 is positive *)
Lemma density_positive_concrete :
  0 < vacuum_density 1 2.
Proof. vm_compute. reflexivity. Qed.

(** Density bounded above: concrete check for our examples *)
Lemma density_bounded_2 :
  vacuum_density 1 2 <= 1.
Proof. vm_compute. discriminate. Qed.

Lemma density_bounded_4 :
  vacuum_density 2 4 <= 1.
Proof. vm_compute. discriminate. Qed.

Lemma density_bounded_8 :
  vacuum_density 4 8 <= 1.
Proof. vm_compute. discriminate. Qed.

(* ================================================================ *)
(*  THREE EQUAL DENSITIES                                           *)
(* ================================================================ *)

(** All three densities are equal to 1/2 *)
Lemma density_converges :
  vacuum_density 1 2 == vacuum_density 2 4 /\
  vacuum_density 2 4 == vacuum_density 4 8.
Proof. vm_compute. split; reflexivity. Qed.

(* ================================================================ *)
(*  THE AVERAGE PER MODE DOES NOT CHANGE                            *)
(* ================================================================ *)

(** The total E doubles together with N, so the average per mode is the same.
    (For a fixed volume the energy per volume doubles too: horizon.) *)
Lemma no_vacuum_catastrophe :
  (* E_vac doubles when N doubles, but density stays the same *)
  vacuum_density 1 2 == vacuum_density 2 4 /\
  vacuum_density 2 4 == vacuum_density 4 8 /\
  vacuum_density 4 8 == 1#2.
Proof. vm_compute. split; [| split]; reflexivity. Qed.

(** Two of the values above, read through P4 *)
Lemma P4_resolves :
  (* P4 reading: only finitely many modes are actual at each stage,
     so the energy of each stage is a finite number. *)
  0 < vacuum_density 1 2 /\
  vacuum_density 4 8 == 1#2.
Proof. vm_compute. split; reflexivity. Qed.

(* ================================================================ *)
(*  SYNTHESIS                                                        *)
(* ================================================================ *)

Theorem lambda_from_graph_synthesis :
  (* Density = E_vac / N *)
  vacuum_density 1 2 == 1#2 /\
  (* The three densities are equal *)
  vacuum_density 1 2 == vacuum_density 2 4 /\
  vacuum_density 2 4 == vacuum_density 4 8 /\
  (* The density at N = 8 is at most 1 *)
  vacuum_density 4 8 <= 1 /\
  (* The density at N = 2 is positive *)
  0 < vacuum_density 1 2.
Proof.
  split; [exact density_2 |
  split; [vm_compute; reflexivity |
  split; [vm_compute; reflexivity |
  split; [exact density_bounded_8 |
  exact density_positive_concrete]]]].
Qed.
