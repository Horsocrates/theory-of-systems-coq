(** * ExpandingGraph.v -- Expanding graph: densities for a growing N
    Elements: hubble, matter_density_cosm, vacuum_density_cosm, total_density_cosm
    Roles:    expansion = vertex addition; matter dilutes, vacuum constant (put in as 1/2)
    Rules:    vacuum above matter at N = 100, matter above vacuum at N = 2 (M = 10)
    STATUS:   10 Qed, 0 Admitted, 0 axioms
    Author:   Horsocrates | Date: April 2026
*)

From Stdlib Require Import QArith Qabs Lia ZArith List PeanoNat.
From Stdlib Require Import Lqa.
Import ListNotations.
Open Scope Q_scope.

(* ================================================================ *)
(*  DEFINITIONS                                                      *)
(* ================================================================ *)

Definition hubble (N_curr N_next : nat) : Q :=
  (inject_Z (Z.of_nat N_next) - inject_Z (Z.of_nat N_curr))
  / inject_Z (Z.of_nat N_curr).

Definition matter_density_cosm (M N : nat) : Q :=
  inject_Z (Z.of_nat M) / inject_Z (Z.of_nat N).

Definition vacuum_density_cosm : Q := 1 # 2.

Definition total_density_cosm (M N : nat) : Q :=
  matter_density_cosm M N + vacuum_density_cosm.

(* ================================================================ *)
(*  THEOREM 1: Expansion from 100 to 110 vertices is positive       *)
(* ================================================================ *)

Theorem expansion_positive :
  hubble 100%nat 110%nat > 0.
Proof.
  unfold hubble. simpl. vm_compute. reflexivity.
Qed.

(* ================================================================ *)
(*  THEOREM 2: Matter density 10/N is smaller at N=200 than at 100  *)
(* ================================================================ *)

Theorem matter_dilutes :
  matter_density_cosm 10%nat 100%nat > matter_density_cosm 10%nat 200%nat.
Proof.
  unfold matter_density_cosm. simpl. vm_compute. reflexivity.
Qed.

(* ================================================================ *)
(*  THEOREM 3: Vacuum density is 1/2 by definition                  *)
(* ================================================================ *)

Theorem vacuum_constant :
  vacuum_density_cosm == 1 # 2.
Proof.
  unfold vacuum_density_cosm. reflexivity.
Qed.

(* ================================================================ *)
(*  THEOREM 4: At N=100 (M=10) the vacuum density is the larger one *)
(* ================================================================ *)

Theorem dark_energy_dominates_late :
  matter_density_cosm 10%nat 100%nat < vacuum_density_cosm.
Proof.
  unfold matter_density_cosm, vacuum_density_cosm. simpl.
  vm_compute. reflexivity.
Qed.

(* ================================================================ *)
(*  THEOREM 5: At N=2 (M=10) the matter density is the larger one   *)
(* ================================================================ *)

Theorem matter_dominates_early :
  matter_density_cosm 10%nat 2%nat > vacuum_density_cosm.
Proof.
  unfold matter_density_cosm, vacuum_density_cosm. simpl.
  vm_compute. reflexivity.
Qed.

(* ================================================================ *)
(*  THEOREM 6: Hubble parameter for concrete expansion               *)
(* ================================================================ *)

Theorem hubble_concrete :
  hubble 100%nat 110%nat == 1 # 10.
Proof.
  unfold hubble. simpl. vm_compute. reflexivity.
Qed.

(* ================================================================ *)
(*  THEOREM 7: Total density at N=100                                *)
(* ================================================================ *)

Theorem total_density_100 :
  total_density_cosm 10%nat 100%nat == 6 # 10.
Proof.
  unfold total_density_cosm, matter_density_cosm, vacuum_density_cosm.
  simpl. vm_compute. reflexivity.
Qed.

(* ================================================================ *)
(*  THEOREM 8: Total density at N=2                                  *)
(* ================================================================ *)

Theorem total_density_2 :
  total_density_cosm 10%nat 2%nat == 11 # 2.
Proof.
  unfold total_density_cosm, matter_density_cosm, vacuum_density_cosm.
  simpl. vm_compute. reflexivity.
Qed.

(* ================================================================ *)
(*  THEOREM 9: Vacuum fraction: 5/6 at N=100, 1/11 at N=2           *)
(* ================================================================ *)

Theorem vacuum_fraction_grows :
  vacuum_density_cosm / total_density_cosm 10%nat 100%nat >
  vacuum_density_cosm / total_density_cosm 10%nat 2%nat.
Proof.
  unfold vacuum_density_cosm, total_density_cosm, matter_density_cosm.
  simpl. vm_compute. reflexivity.
Qed.

(* ================================================================ *)
(*  SYNTHESIS                                                        *)
(* ================================================================ *)

Theorem expanding_graph_synthesis :
  (* Expansion positive *)
  hubble 100%nat 110%nat > 0 /\
  (* Matter dilutes *)
  matter_density_cosm 10%nat 100%nat > matter_density_cosm 10%nat 200%nat /\
  (* Vacuum constant *)
  vacuum_density_cosm == 1 # 2 /\
  (* Dark energy dominates late *)
  matter_density_cosm 10%nat 100%nat < vacuum_density_cosm /\
  (* Matter dominates early *)
  matter_density_cosm 10%nat 2%nat > vacuum_density_cosm.
Proof.
  split. { exact expansion_positive. }
  split. { exact matter_dilutes. }
  split. { exact vacuum_constant. }
  split. { exact dark_energy_dominates_late. }
  exact matter_dominates_early.
Qed.
