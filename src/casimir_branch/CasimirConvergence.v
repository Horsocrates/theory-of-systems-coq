(** * CasimirConvergence.v — sum of omega^2/4 per vertex: 1/2 on C2, C4 and C8
    Elements: energy_density, vacuum_energy_sq at N = 2, 4, 8
    STATUS:   10 Qed, 0 Admitted, 0 new axioms
    Author:   Horsocrates | Date: April 2026
*)

From Stdlib Require Import QArith Qabs Lia ZArith List.
From Stdlib Require Import Lqa.
Import ListNotations.
Open Scope Q_scope.

From ToS Require Import casimir_branch.CasimirFromGraph.

(* ================================================================ *)
(*  ENERGY DENSITY: E_vac / N                                        *)
(* ================================================================ *)

Definition energy_density (E_vac : Q) (N : nat) : Q :=
  E_vac / inject_Z (Z.of_nat N).

Lemma density_C2 : energy_density (vacuum_energy_sq omega_sq_C2) 2%nat == 1 # 2.
Proof. unfold energy_density. vm_compute. reflexivity. Qed.

Lemma density_C4 : energy_density (vacuum_energy_sq omega_sq_C4) 4%nat == 1 # 2.
Proof. unfold energy_density. vm_compute. reflexivity. Qed.

Lemma density_C8 : energy_density (vacuum_energy_sq omega_sq_C8_approx) 8%nat == 1 # 2.
Proof. unfold energy_density. vm_compute. reflexivity. Qed.

(** Three equal fractions (with omega itself: 0.5, 0.604, 0.628 -> 2/pi) *)
Lemma density_converges :
  energy_density 1 2%nat == energy_density 2 4%nat /\
  energy_density 2 4%nat == energy_density 4 8%nat.
Proof. unfold energy_density. vm_compute. split; reflexivity. Qed.

(* ================================================================ *)
(*  P4: PROCESS VIEW                                                 *)
(* ================================================================ *)

(** Three stages N = 2, 4, 8 *)
(** At each N: exact finite Q value *)
(** A rule for every N is not written here; the limit is a role-limit *)

Lemma process_N2 : vacuum_energy_sq omega_sq_C2 == 1.
Proof. exact E_vac_C2. Qed.

Lemma process_N4 : vacuum_energy_sq omega_sq_C4 == 2.
Proof. exact E_vac_C4. Qed.

Lemma process_N8 : vacuum_energy_sq omega_sq_C8_approx == 4.
Proof. exact E_vac_C8. Qed.

(** From N = 2 to N = 4 the sum doubles (it is N/2 in the three cases) *)
Lemma linear_growth :
  vacuum_energy_sq omega_sq_C4 == 2 * vacuum_energy_sq omega_sq_C2.
Proof. vm_compute. reflexivity. Qed.

(** The number 1/120 (the value of zeta(-3)) is positive. *)
(** Its connection with the sums above: horizon *)
Lemma casimir_coefficient : (1 # 120) > 0.
Proof. vm_compute. reflexivity. Qed.

(* ================================================================ *)
(*  SYNTHESIS                                                        *)
(* ================================================================ *)

Theorem casimir_convergence_synthesis :
  (* The density is 1/2 for C2, C4, C8 *)
  energy_density (vacuum_energy_sq omega_sq_C2) 2%nat == 1 # 2 /\
  energy_density (vacuum_energy_sq omega_sq_C4) 4%nat == 1 # 2 /\
  energy_density (vacuum_energy_sq omega_sq_C8_approx) 8%nat == 1 # 2 /\
  (* Linear growth *)
  vacuum_energy_sq omega_sq_C4 == 2 * vacuum_energy_sq omega_sq_C2 /\
  (* The value for C4 is positive *)
  0 < vacuum_energy_sq omega_sq_C4.
Proof.
  split; [exact density_C2 |
  split; [exact density_C4 |
  split; [exact density_C8 |
  split; [exact linear_growth |
  exact vacuum_positive_C4]]]].
Qed.
