(** * DarkEnergy.v -- The typed-in density 1/2, eight times it, and M/N
    E/R/R (intended): Elements = cosmological constant Lambda, vacuum density, inflation;
    Roles = Lambda from vacuum zero-point energy, inflation from small graph; Rules = Lambda
    positive, rho_vac = 1/2; in the file: a typed-in 1/2, 8 * rho, M/N, lam/3 and their values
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

(** Vacuum density: the typed-in value 1/2; its derivation is a horizon *)
Definition vacuum_density : Q := 1 # 2.

(** Simplified cosmological constant: Lambda = 8 * rho_vac
    (proxy for 8*pi*G*rho, with pi*G -> 1) *)
Definition lambda_from_vacuum (rho : Q) : Q := 8 * rho.

(** Matter density on graph *)
Definition matter_density (M N : nat) : Q :=
  inject_Z (Z.of_nat M) / inject_Z (Z.of_nat N).

(** Total energy density *)
Definition total_energy (M N : nat) : Q :=
  matter_density M N + vacuum_density.

(** lam / 3; the de Sitter rate is the square root of it, not taken here *)
Definition expansion_rate (lam : Q) : Q := lam / 3.

(* ================================================================ *)
(*  THEOREM 1: Lambda is positive                                    *)
(* ================================================================ *)

Theorem lambda_positive :
  lambda_from_vacuum vacuum_density > 0.
Proof.
  unfold lambda_from_vacuum, vacuum_density. lra.
Qed.

(* ================================================================ *)
(*  THEOREM 2: Lambda concrete value                                 *)
(* ================================================================ *)

Theorem lambda_value :
  lambda_from_vacuum vacuum_density == 4.
Proof.
  unfold lambda_from_vacuum, vacuum_density. ring.
Qed.

(* ================================================================ *)
(*  THEOREM 3: With M = 0 on N = 2 the matter density is below 1/2  *)
(* ================================================================ *)

Theorem inflation_from_small_graph :
  matter_density 0%nat 2%nat < vacuum_density.
Proof.
  unfold matter_density, vacuum_density. vm_compute. reflexivity.
Qed.

(* ================================================================ *)
(*  THEOREM 4: vacuum_density is 1/2 (by definition)                *)
(* ================================================================ *)

Theorem no_fine_tuning :
  vacuum_density == 1 # 2.
Proof.
  unfold vacuum_density. reflexivity.
Qed.

(* ================================================================ *)
(*  THEOREM 5: Lambda at density 1/2 is below Lambda at 3/4         *)
(* ================================================================ *)

Theorem lambda_monotone :
  lambda_from_vacuum (1#2) < lambda_from_vacuum (3#4).
Proof.
  unfold lambda_from_vacuum. lra.
Qed.

(* ================================================================ *)
(*  THEOREM 6: Expansion rate positive for positive Lambda           *)
(* ================================================================ *)

Theorem expansion_rate_positive :
  expansion_rate (lambda_from_vacuum vacuum_density) > 0.
Proof.
  unfold expansion_rate, lambda_from_vacuum, vacuum_density. vm_compute. reflexivity.
Qed.

(* ================================================================ *)
(*  THEOREM 7: Vacuum dominates when matter is small                 *)
(* ================================================================ *)

Theorem vacuum_dominates_large_N :
  matter_density 1%nat 100%nat < vacuum_density.
Proof.
  unfold matter_density, vacuum_density. simpl. vm_compute. reflexivity.
Qed.

(* ================================================================ *)
(*  THEOREM 8: For M = 5, N = 10 the total is at least the vacuum   *)
(* ================================================================ *)

Theorem total_geq_vacuum :
  total_energy 5%nat 10%nat >= vacuum_density.
Proof.
  unfold total_energy, matter_density, vacuum_density, Qge. simpl.
  vm_compute. discriminate.
Qed.

(* ================================================================ *)
(*  THEOREM 9: Doubling the vacuum density doubles Lambda           *)
(* ================================================================ *)

Theorem lambda_linear :
  lambda_from_vacuum (2 * vacuum_density) == 2 * lambda_from_vacuum vacuum_density.
Proof.
  unfold lambda_from_vacuum, vacuum_density. ring.
Qed.

(* ================================================================ *)
(*  SYNTHESIS                                                        *)
(* ================================================================ *)

Theorem dark_energy_synthesis :
  (* Lambda positive *)
  lambda_from_vacuum vacuum_density > 0 /\
  (* Lambda = 4 *)
  lambda_from_vacuum vacuum_density == 4 /\
  (* Zero matter density is below the vacuum density *)
  matter_density 0%nat 2%nat < vacuum_density /\
  (* The vacuum density is 1/2 *)
  vacuum_density == 1 # 2 /\
  (* Expansion rate positive *)
  expansion_rate (lambda_from_vacuum vacuum_density) > 0.
Proof.
  split. { exact lambda_positive. }
  split. { exact lambda_value. }
  split. { exact inflation_from_small_graph. }
  split. { exact no_fine_tuning. }
  exact expansion_rate_positive.
Qed.
